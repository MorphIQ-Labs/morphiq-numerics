"""Audit one retained ordered-energy timing attempt, without running timings.

Exit 0: consistent qualified evidence; 1: consistent screen or failed cost
decision; 2: incomplete/inconsistent evidence. This does not certify native
hardware, build provenance, numerical correctness, or full-matrix coverage.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import statistics
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench_energy.run import MINIMUM_NS, PROCESSES, ROUNDS, calibrate, upper_ratio
from scripts.bench_fast.python_pin import require_pinned_python


def positive_integer(value):
    return type(value) is int and value > 0


def replay_calibration(records, methods):
    """Feed retained observations through the same bounded calibration rule."""
    records = iter(records)
    counts = {}
    for method in methods:
        sample = None

        def measure(count):
            nonlocal sample
            sample = next(records, None)
            if sample is None or sample["method"] != method or sample["count"] != count:
                raise ValueError("missing or inconsistent calibration sample")
            return sample["elapsed_ns"]

        def record(kind, count, elapsed):
            if sample["kind"] != kind:
                raise ValueError("calibration sample order disagrees with the protocol")

        counts[method] = calibrate(measure, record)
    if next(records, None) is not None:
        raise ValueError("unexpected extra calibration samples")
    return counts


def verify_attempt(directory, expected_head=None):
    directory = Path(directory)
    metadata = json.loads((directory / "metadata.json").read_text())
    result = json.loads((directory / "result.json").read_text())
    screening = metadata["screening"]
    if type(screening) is not bool or result["screening"] is not screening:
        raise ValueError("screening classifications disagree")
    if expected_head is not None and metadata["head"] != expected_head:
        raise ValueError("attempt belongs to a different source revision")
    reference = metadata["against"]
    if reference not in ("scalar", "composition"):
        raise ValueError("unsupported ordered comparator")
    binary = directory / "worker"
    if binary.is_symlink() or hashlib.sha256(binary.read_bytes()).hexdigest() != metadata["binary_sha256"]:
        raise ValueError("frozen worker does not match its recorded hash")

    hashes = metadata.get("source_sha256")
    if hashes is not None:
        if not isinstance(hashes, dict) or not hashes:
            raise ValueError("empty or malformed source hash manifest")
        source_root = (directory / "sources").resolve()
        source_root.relative_to(directory.resolve())
        for name, expected in hashes.items():
            relative = PurePosixPath(name)
            if relative.is_absolute() or ".." in relative.parts:
                raise ValueError("source manifest path escapes the snapshot")
            source = source_root.joinpath(*relative.parts).resolve()
            source.relative_to(source_root)
            if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
                raise ValueError(f"source snapshot hash mismatch: {name}")

    methods = ("candidate", reference)
    processes, rounds = (1, 5) if screening else (PROCESSES, ROUNDS)
    rows = []
    calibration = []
    measurements_started = False
    with (directory / "samples.jsonl").open() as samples:
        for line in samples:
            row = json.loads(line)
            if row["method"] not in methods:
                raise ValueError("unexpected measured method")
            if not positive_integer(row["count"]):
                raise ValueError("iteration counts must be positive integers")
            if type(row["elapsed_ns"]) is not int or row["elapsed_ns"] < 0:
                raise ValueError("durations must be nonnegative integers")
            if row["process"] == "calibration":
                if measurements_started:
                    raise ValueError("calibration appears after measurements")
                if row["kind"] not in (
                    "calibration-warmup", "calibration-pilot", "calibration-confirmation"
                ):
                    raise ValueError("unknown calibration record")
                calibration.append(row)
            else:
                measurements_started = True
                if type(row["process"]) is not int or type(row["round"]) is not int:
                    raise ValueError("process and round identities must be integers")
                rows.append(row)
    counts = replay_calibration(calibration, methods)

    expected_keys = [
        (process, rep, method, kind)
        for process in range(processes)
        for rep in range(rounds)
        for method in (methods if (process + rep) % 2 == 0 else methods[::-1])
        for kind in ("warmup", "timed")
    ]
    keys = [(r["process"], r["round"], r["method"], r["kind"]) for r in rows]
    if keys != expected_keys:
        raise ValueError("missing, duplicate, reordered or unexpected samples")
    times = {}
    for row in rows:
        method = row["method"]
        if row["kind"] == "timed":
            if row["elapsed_ns"] < MINIMUM_NS:
                raise ValueError("sample below the minimum duration")
            if row["count"] != counts[method]:
                raise ValueError("measured count does not follow calibration")
            times[row["process"], row["round"], method] = row["elapsed_ns"] / row["count"]
    for row in rows:
        if row["kind"] == "warmup" and row["count"] != max(1, counts[row["method"]] // 2):
            raise ValueError("warmup does not match the measured iteration count")
    ratios = []
    pairs = []
    for process in range(processes):
        ratios.extend(times[process, rep, "candidate"] / times[process, rep, reference]
                      for rep in range(rounds))
        pairs.append(tuple(math.exp(statistics.mean(
            math.log(times[process, rep, method]) for rep in range(rounds)
        )) for method in methods))
    upper = None if screening else upper_ratio(pairs)
    qualified = upper is not None and upper <= 1.0
    calculated = dict(ratios=ratios, median_ratio=statistics.median(ratios),
                      min_ratio=min(ratios), max_ratio=max(ratios), upper_95=upper)
    if type(result["qualified"]) is not bool or result["qualified"] is not qualified:
        raise ValueError("stored qualification decision disagrees with the samples")
    # These values are replayed using the pinned interpreter and shared protocol;
    # no numeric tolerance changes the confidence threshold or reconciles a pass.
    for name, value in calculated.items():
        if result[name] != value:
            raise ValueError(f"stored {name} disagrees with the samples")
    failure = directory / "failure.txt"
    if failure.exists() and (qualified or screening or failure.read_text().strip() != "SystemExit: 1"):
        raise ValueError("attempt contains an operational failure")
    return dict(evidence_consistent=True, qualified=qualified, screening=screening,
                head=metadata["head"], cell=metadata["cell"], against=reference,
                source_hashes_verified=hashes is not None, process_pairs=pairs,
                absolute_cost_statistic="median of per-process geometric means, ns/call",
                candidate_median_ns=statistics.median([v[0] for v in pairs]),
                reference_median_ns=statistics.median([v[1] for v in pairs]),
                **calculated)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("attempt", type=Path)
    parser.add_argument("--expected-head", help="require this exact recorded Git commit")
    args = parser.parse_args()
    require_pinned_python()
    try:
        report = verify_attempt(args.attempt, args.expected_head)
    except (OSError, ValueError, KeyError, TypeError, OverflowError, RuntimeError) as error:
        print(json.dumps(dict(evidence_consistent=False, error=str(error))))
        return 2
    print(json.dumps(report, indent=2))
    return 0 if report["qualified"] else 1


if __name__ == "__main__":
    sys.exit(main())
