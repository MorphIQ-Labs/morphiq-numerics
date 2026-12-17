"""F32 native controller: original-input preflight, unchanged timing protocol.

Screens use five alternating paired rounds in one process and NEVER qualify.
Qualification uses the existing ten-process/two-round one-sided rule.
The old ordered-energy runner and its bit-equality checks are untouched.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import selectors
import shutil
import statistics
import subprocess
import time

import f32_oracle as oracle
from run import upper_ratio, require_pinned_python
from protocol import calibrate, MINIMUM_NS, TARGET_NS, PROCESSES, ROUNDS

ROOT = Path(__file__).resolve().parents[2]


class Worker:
    def __init__(self, binary, operation, banks, log, cpu=None):
        self.log = log.open("xb")
        pin = None if cpu is None else (lambda: os.sched_setaffinity(0, {cpu}))
        self.process = subprocess.Popen([str(binary), operation, str(banks)],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            preexec_fn=pin)
        if cpu is not None and os.sched_getaffinity(self.process.pid) != {cpu}:
            self.process.kill()
            raise RuntimeError("worker is not pinned to the declared CPU")
        self.selector = selectors.DefaultSelector()
        self.selector.register(self.process.stdout, selectors.EVENT_READ)
        self.pending = b""

    def send(self, command):
        self.process.stdin.write((command+"\n").encode())
        self.process.stdin.flush()

    def line(self):
        deadline = time.monotonic()+120
        while b"\n" not in self.pending:
            left = deadline-time.monotonic()
            if left <= 0 or not self.selector.select(left):
                raise RuntimeError("native worker timeout; retain attempt")
            chunk = os.read(self.process.stdout.fileno(), 65536)
            if not chunk:
                raise RuntimeError("native worker exited")
            self.log.write(chunk)
            self.log.flush()
            self.pending += chunk
        line, self.pending = self.pending.split(b"\n", 1)
        return json.loads(line)

    def observe(self, method):
        self.send("observe "+method)
        rows = [self.line() for _ in range(8)]
        assert self.line() == {"observed": 8}
        assert [r["bank"] for r in rows] == list(range(8))
        return rows

    def measure(self, method, count, mode):
        self.send(f"sample {method} {count} {mode}")
        row = self.line()
        assert row["iterations"] == count and row["elapsed_ns"] >= 0
        int(row["checksum"], 16)
        return row["elapsed_ns"]

    def close(self):
        try:
            self.process.stdin.close()
            try:
                code = self.process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()
                raise RuntimeError("worker did not exit")
            if code:
                raise RuntimeError(f"worker exit {code}")
        finally:
            self.process.stdout.close()
            self.selector.close()
            self.log.close()


def preflight(manifest, operation, observations, against, backend="VORTEXM4"):
    coverage = []
    for b, rows in enumerate(manifest["banks"]):
        expected, reference_fields = [], []
        row_flags = []
        for row in rows:
            x, y = list(map(oracle.value, row["x"])), list(map(oracle.value, row["y"]))
            _, owners, flags, selected, targets, _ = oracle.model(x, y)
            fields = ["D", "E"] if operation == "distance" else ["C"]
            for field in fields:
                expected.append(oracle.bits(selected[field]))
                reference_fields.append((field, targets[field], owners[field], flags[field]))
            row_flags.append({f: flags[f] for f in fields})
        if observations["candidate"][b]["bits"] != expected:
            raise ValueError("candidate worker differs from the specified sequence/selection")
        actual_ref = observations[against][b]["bits"]
        if len(actual_ref) != len(expected):
            raise ValueError("reference omitted an output")
        common = []
        for word, (field, target, owner, certified) in zip(actual_ref, reference_fields):
            result = oracle.value(word)
            if against == "ordered":
                if word != oracle.bits(owner):
                    raise ValueError("ordered control differs from its owner")
                common.append("ordered-control")
                continue
            if target is None or not math.isfinite(result):
                # Nonfinite inputs retain the matched original-NaN/created-NaN
                # semantics in the native wrapper; finite overflow boundaries
                # with unlike classifications remain explicit diagnostics.
                if target is None and word != oracle.bits(owner):
                    raise ValueError("native exceptional wrapper lost owner semantics")
                common.append("matched-special-values" if target is None else
                              "outside-common-finite-hypotheses")
                continue
            if field == "C":
                ref = "flat_C" if manifest["layout"] == "pairs" else (
                    "strided_C" if manifest["layout"] == "strided"
                    or (manifest["layout"] == "column-major" and manifest["rows"] > 1) else "split_C")
            else:
                ref = field
            bound = oracle.reference_budget(ref, manifest["n"], target, backend)
            if abs(oracle.Q(result)-target) > bound:
                raise ValueError("native reference violated its admitted bound")
            if result == 0.0 and word != "0000000000000000":
                raise ValueError("native reference did not preserve positive-zero energy")
            h, extra, _ = oracle.reference_depths(ref, manifest["n"], backend)
            own = oracle.height(manifest["n"]) if certified else manifest["n"]
            own_extra = {"D": 2, "E": 0, "C": 1}[field]
            own_amplification = own if field == "C" else max(0, own-1)
            comparable = manifest["n"] == 0 or (
                own+own_extra <= h+extra and own_amplification <= max(0, h-1))
            common.append("finite-comparable-budget" if comparable else
                          "outside-comparative-fallback-domain")
        if observations["candidate"][b]["selector"] != observations[against][b]["selector"]:
            raise ValueError("dependent latency would visit different logical inputs")
        coverage.append(dict(bank=b, certificates=row_flags, reference_domains=common))
    return coverage


def visits(count, observations, mode):
    if mode == "throughput":
        return [count//8+int(i < count % 8) for i in range(8)]
    seen, sequence = {}, []
    i = index = 0
    while i < count and (i % 8, index) not in seen:
        seen[(i % 8, index)] = i
        sequence.append(index)
        index = (i+1+observations[index]["selector"]) & 7
        i += 1
    if i == count:
        return [sequence.count(b) for b in range(8)]
    start = seen[(i % 8, index)]
    cycle = sequence[start:]
    repeats, rest = divmod(count-start, len(cycle))
    return [sequence[:start].count(b)+repeats*cycle.count(b)+cycle[:rest].count(b)
            for b in range(8)]


def main():
    require_pinned_python()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", type=Path, required=True)
    p.add_argument("--banks", type=Path, required=True)
    p.add_argument("--operation", choices=["distance", "complex", "complex-vector"], required=True)
    p.add_argument("--mode", choices=["throughput", "chain"], required=True)
    p.add_argument("--against", choices=["native", "ordered"], default="native")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--host-notes", type=Path, required=True)
    p.add_argument("--screen", action="store_true")
    p.add_argument("--screen-processes", type=int, default=1,
                   help="fresh worker processes in a screen (x86 screens use 5)")
    p.add_argument("--screen-rounds", type=int, default=5,
                   help="alternating pairs per screen process (x86 screens use 1)")
    p.add_argument("--observe-only", action="store_true")
    p.add_argument("--cpu", type=int, help="pin the native worker to this CPU")
    args = p.parse_args()
    if not args.screen and (args.screen_processes, args.screen_rounds) != (1, 5):
        p.error("the screen shape applies only to --screen")
    if args.screen_processes < 1 or args.screen_rounds < 1:
        p.error("a screen needs at least one process and one round")
    out = args.out.resolve()
    if not out.is_relative_to(ROOT/"target"):
        p.error("new attempts must remain under target/")
    out.mkdir(parents=True, exist_ok=False)
    build = json.loads((args.build/"build.json").read_text())
    manifest = json.loads((args.banks/"banks.json").read_text())
    binary, data = args.build.resolve()/"worker", args.banks.resolve()/"banks.bin"
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == build["binary_sha256"]
    assert hashlib.sha256(data.read_bytes()).hexdigest() == manifest["sha256"]
    for name, expected in build["sources"].items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    if args.operation == "distance" and (manifest["rows"] != 1 or manifest["layout"] != "split"):
        p.error("distance requires one split row")
    if args.operation == "complex-vector" and (manifest["rows"] != 1 or manifest["layout"] != "pairs"):
        p.error("complex-vector requires one native-pair vector")
    if args.mode == "chain" and args.operation == "complex" and manifest["rows"] == 0:
        p.error("no output dependency exists for a zero-row batch")
    shutil.copy2(args.host_notes, out/"host.txt")
    shutil.copy2(args.build/"build.json", out/"build.json")
    shutil.copy2(args.banks/"banks.json", out/"banks.json")
    sources = {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in [
        "scripts/bench_energy/f32_run.py", "scripts/bench_energy/f32_oracle.py",
        "scripts/bench_fast/protocol.py", "scripts/bench_energy/run.py"]}
    (out/"controller.json").write_text(json.dumps(sources, indent=2)+"\n")
    attempts, process_pairs, states, observations, coverage = [], [], [], [], []
    processes = (args.screen_processes if args.screen
                 else 1 if args.observe_only else PROCESSES)
    rounds = args.screen_rounds if args.screen else ROUNDS
    try:
        for process in range(processes):
            worker = Worker(binary, args.operation, data, out/f"worker-{process}.log", args.cpu)
            try:
                worker.send("state")
                state = worker.line()
                assert Path(state["library"]).resolve(strict=True) == Path(
                    build["reference_runtime"]["library"]).resolve(strict=True), "unexpected loaded reference path"
                assert hashlib.sha256(Path(state["library"]).read_bytes()).hexdigest() == build["reference_runtime"]["sha256"]
                backend = build.get("reference_core", "VORTEXM4")
                assert state["backend"] == backend, "loaded reference backend differs from the admitted one"
                if "expected_lanes" in build:
                    assert state["lanes"] == build["expected_lanes"], "dispatcher selected a different lane backend"
                states.append(state)
                obs = {m: worker.observe(m) for m in ["candidate", args.against]}
                cov = preflight(manifest, args.operation, obs, args.against, backend)
                observations.append(obs)
                coverage.append(cov)
                if args.observe_only:
                    continue
                def record(kind, method, count, ns, round_number=None):
                    row = dict(process=process, kind=kind, method=method, iterations=count,
                               elapsed_ns=ns, ns_per_call=ns/count, round=round_number)
                    attempts.append(row)
                    with (out/"samples.jsonl").open("a") as f:
                        f.write(json.dumps(row)+"\n")
                counts = {}
                for method in ["candidate", args.against]:
                    counts[method] = calibrate(
                        lambda n, m=method: worker.measure(m, n, args.mode),
                        lambda kind, n, ns, m=method: record(kind, m, n, ns),
                        target_ns=TARGET_NS)
                # Identical call count AND bank trace for both paired methods.
                count = max(counts.values())
                paired = {"candidate": [], args.against: []}
                for r in range(rounds):
                    order = ["candidate", args.against] if (process+r) % 2 == 0 else [args.against, "candidate"]
                    for method in order:
                        ns = worker.measure(method, count, args.mode)
                        record("measurement", method, count, ns, r)
                        if ns < MINIMUM_NS:
                            raise ValueError("measurement below the required minimum; no retry")
                        paired[method].append(ns/count)
                process_pairs.append([statistics.median(paired["candidate"]),
                                      statistics.median(paired[args.against])])
                (out/f"visits-{process}.json").write_text(json.dumps(
                    dict(iterations=count, visits=visits(count, obs["candidate"], args.mode)))+"\n")
            finally:
                worker.close()
        upper = None if args.screen or args.observe_only else upper_ratio(process_pairs)
        ratio = statistics.median([a/b for a, b in process_pairs]) if process_pairs else None
        comparable = all(domain in ["finite-comparable-budget", "matched-special-values"]
                         for process_coverage in coverage for bank in process_coverage
                         for domain in bank["reference_domains"])
        summary = dict(schema="f32-native-v1", revision=build["revision"],
            operation=args.operation, mode=args.mode, against=args.against,
            screen=args.screen, observe_only=args.observe_only, features=build["features"],
            processes=processes, rounds=rounds, cpu=args.cpu, process_pairs=process_pairs,
            median_ratio=ratio, upper_95=upper, comparable_domain=comparable,
            qualified=upper is not None and upper <= 1 and comparable,
            screen_supports_continuation=bool(args.screen and ratio is not None and ratio <= 1),
            states=states, observations=observations, coverage=coverage,
            reference_domain_note="unmatched finite-overflow classifications are diagnostic, never qualification evidence")
        (out/"summary.json").write_text(json.dumps(summary, indent=2)+"\n")
        print(json.dumps({k: summary[k] for k in ["operation", "mode", "features", "median_ratio",
              "upper_95", "qualified", "screen_supports_continuation"]}))
    except BaseException as error:
        (out/"failed.json").write_text(json.dumps(dict(error=str(error), process_pairs=process_pairs,
            states=states, observations=observations, coverage=coverage), indent=2)+"\n")
        raise


if __name__ == "__main__":
    main()
