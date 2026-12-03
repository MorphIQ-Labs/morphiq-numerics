"""One declared energy-reduction cell, retaining every native sample.

Uses bench_fast's calibration, sampling constants and paired confidence rule.
Screening is explicitly not qualification; no run overwrites another attempt.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import selectors
import shutil
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/bench_fast"))
from protocol import calibrate, MINIMUM_NS, PROCESSES, ROUNDS, T9_ONE_SIDED_95
from python_pin import require_pinned_python

LENGTHS = (0, 1, 2, 7, 8, 9, 31, 32, 33, 256, 4096)
BATCH_OPERATIONS = ("batch-sum", "batch-dot", "batch-squares", "batch-maximum", "batch-complex")

def source_files(root):
    """Capture shared arithmetic/dispatch and future fast kernels as well."""
    paths = [
        root / "Cargo.toml", root / "Cargo.lock", root / "rust-toolchain.toml",
        root / "crates/reference/Cargo.toml",
        root / "crates/reference/src/bin/bench-energies.rs",
        root / "scripts/bench_fast/protocol.py",
        root / "scripts/bench_fast/python_pin.py",
    ]
    for crate in ("morphiq-numerics", "morphiq-numerics-arch"):
        paths.append(root / "crates" / crate / "Cargo.toml")
        paths.extend((root / "crates" / crate / "src").rglob("*.rs"))
    paths.extend((root / "crates/reference/src/bin/bench_energies").rglob("*.rs"))
    paths.extend((root / "scripts/bench_energy").glob("*.py"))
    return sorted(set(paths))


def cell_arguments(args):
    batch = args.operation in BATCH_OPERATIONS
    if args.operation == "distance" and args.layout != "split":
        raise ValueError("distance accepts split layout only")
    if batch != (args.layout in ("row-major", "column-major")):
        raise ValueError("batch operations require row-major/column-major; single reductions require split/pairs/typed")
    if not batch and args.rows != 1:
        raise ValueError("--rows applies only to batch operations")
    if (batch and args.population == "near") or (not batch and args.population == "mixed"):
        raise ValueError("use mixed for cancelling batch rows, near for near-equal single reductions")
    cell = [args.operation, args.layout, str(args.length), args.population, args.mode]
    if batch:
        cell.append(str(args.rows))
    return cell


def upper_ratio(pairs):
    """One paired log ratio per independent process; exactly the shared rule."""
    if len(pairs) != PROCESSES:
        raise ValueError("qualification needs ten independent process pairs")
    if any(not math.isfinite(x) or x <= 0 for pair in pairs for x in pair):
        raise ValueError("timings must be finite and positive")
    logs = [math.log(candidate / reference) for candidate, reference in pairs]
    return math.exp(statistics.mean(logs) +
                    T9_ONE_SIDED_95 * statistics.stdev(logs) / math.sqrt(PROCESSES))


class Worker:
    def __init__(self, binary, cell, output):
        self.log = output.open("xb")
        self.process = subprocess.Popen([str(binary), *cell], stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.selector = selectors.DefaultSelector()
        self.selector.register(self.process.stdout, selectors.EVENT_READ)
        self.pending = b""
        try:
            while self.line() != "ENERGY ready":
                pass
        except BaseException:
            self.close()
            raise

    def line(self):
        deadline = time.monotonic() + 120
        while b"\n" not in self.pending:
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not self.selector.select(remaining):
                raise RuntimeError("native worker timed out")
            chunk = os.read(self.process.stdout.fileno(), 65536)
            if not chunk:
                raise RuntimeError("native worker exited before its response")
            self.log.write(chunk)
            self.log.flush()
            self.pending += chunk
        line, self.pending = self.pending.split(b"\n", 1)
        return line.decode().strip()

    def measure(self, method, count):
        self.process.stdin.write(f"{method} {count}\n".encode())
        self.process.stdin.flush()
        fields = self.line().split()
        if len(fields) != 5 or fields[:2] != ["ENERGY", "sample"] or int(fields[2]) != count:
            raise ValueError(f"invalid native response: {fields}")
        int(fields[4], 16)
        return int(fields[3])

    def close(self):
        try:
            if self.process.poll() is None:
                try:
                    self.process.stdin.write(b"quit\n")
                    self.process.stdin.flush()
                    self.process.wait(timeout=5)
                except (BrokenPipeError, subprocess.TimeoutExpired):
                    self.process.kill()
                    self.process.wait()
            if self.process.returncode != 0:
                raise RuntimeError(f"native worker exited with {self.process.returncode}")
        finally:
            self.process.stdin.close()
            self.process.stdout.close()
            self.selector.close()
            self.log.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--operation", choices=("distance", "complex", *BATCH_OPERATIONS), required=True)
    parser.add_argument("--layout", choices=("split", "pairs", "typed", "row-major", "column-major"), default="split")
    parser.add_argument("--length", type=int, choices=LENGTHS, required=True)
    parser.add_argument("--rows", type=int, choices=(0, 1, 2, 3, 4, 7, 8, 9, 32), default=1)
    parser.add_argument("--population", choices=("ordinary", "near", "mixed"), default="ordinary")
    parser.add_argument("--mode", choices=("throughput", "chain"), default="throughput")
    parser.add_argument("--against", choices=("scalar", "composition"), default="scalar")
    parser.add_argument("--screen", action="store_true", help="five paired rounds; NOT qualification")
    parser.add_argument("--host-notes", type=Path, required=True)
    args = parser.parse_args()
    require_pinned_python()
    try:
        cell = cell_arguments(args)
    except ValueError as error:
        parser.error(str(error))
    binary = args.binary.resolve(strict=True)
    notes = args.host_notes.read_text()
    if not notes.strip():
        parser.error("host notes must record conditions and unavailable telemetry")
    out = args.out.resolve()
    out.relative_to(ROOT / "target")
    out.mkdir(parents=True, exist_ok=False)
    identity = hashlib.sha256(binary.read_bytes()).hexdigest()
    frozen_binary = out / "worker"
    shutil.copy2(binary, frozen_binary)
    # Include newly added workload/kernel sources, not only git's tracked diff.
    source_paths = source_files(ROOT)
    source_hashes = {}
    for source in source_paths:
        destination = out / "sources" / source.relative_to(ROOT)
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, destination)
        source_hashes[source.relative_to(ROOT).as_posix()] = hashlib.sha256(
            destination.read_bytes()).hexdigest()
    metadata = dict(cell=cell, against=args.against, screening=args.screen,
                    binary=str(binary), binary_sha256=identity, host=platform.platform(),
                    source_sha256=source_hashes,
                    machine=platform.machine(), python=platform.python_version(),
                    host_notes=notes, load_before=os.getloadavg(), started=time.time(),
                    head=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
                    diff=subprocess.check_output(["git", "diff", "--binary", "HEAD"], cwd=ROOT, text=True))
    (out / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    samples = (out / "samples.jsonl").open("x")

    def record(**row):
        samples.write(json.dumps(row) + "\n")
        samples.flush()

    methods = ("candidate", args.against)
    worker = None
    try:
        worker = Worker(frozen_binary, cell, out / "calibration.log")
        counts = {}
        for method in methods:
            counts[method] = calibrate(
                lambda count: worker.measure(method, count),
                lambda kind, count, elapsed: record(process="calibration", method=method,
                                                    kind=kind, count=count, elapsed_ns=elapsed))
        worker.close()
        worker = None
        process_pairs = []
        all_ratios = []
        for process in range(1 if args.screen else PROCESSES):
            worker = Worker(frozen_binary, cell, out / f"process-{process}.log")
            per_method = {method: [] for method in methods}
            for rep in range(5 if args.screen else ROUNDS):
                order = methods if (process + rep) % 2 == 0 else methods[::-1]
                current = {}
                for method in order:
                    for kind, count in (("warmup", max(1, counts[method] // 2)), ("timed", counts[method])):
                        elapsed = worker.measure(method, count)
                        record(process=process, round=rep, method=method, kind=kind,
                               count=count, elapsed_ns=elapsed)
                        if kind == "timed":
                            if elapsed < MINIMUM_NS:
                                raise ValueError("sample below the shared minimum duration")
                            current[method] = elapsed / count
                            per_method[method].append(elapsed / count)
                all_ratios.append(current["candidate"] / current[args.against])
            # Mean log ratios over rounds, then one independent value/process.
            process_pairs.append(tuple(math.exp(statistics.mean(map(math.log, per_method[m])))
                                       for m in methods))
            worker.close()
            worker = None
        if hashlib.sha256(frozen_binary.read_bytes()).hexdigest() != identity:
            raise ValueError("native binary changed during the attempt")
        upper = None if args.screen else upper_ratio(process_pairs)
        result = dict(screening=args.screen, ratios=all_ratios,
                      median_ratio=statistics.median(all_ratios),
                      min_ratio=min(all_ratios), max_ratio=max(all_ratios),
                      upper_95=upper, qualified=upper is not None and upper <= 1.0,
                      load_after=os.getloadavg())
        (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps(result, indent=2))
        if not args.screen and not result["qualified"]:
            raise SystemExit(1)
    except BaseException as error:
        (out / "failure.txt").write_text(f"{type(error).__name__}: {error}\n")
        raise
    finally:
        if worker is not None:
            worker.close()
        samples.close()


if __name__ == "__main__":
    main()
