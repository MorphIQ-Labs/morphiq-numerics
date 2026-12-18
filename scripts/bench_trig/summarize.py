"""Validate a full native_performance_trig log and score the bulk comparisons."""

import argparse
import csv
import math
import statistics
from collections import defaultdict
from itertools import product
from pathlib import Path

FUNCTIONS = ("sin", "cos", "tan", "sincos")
BANKS = ("common", "turn", "large", "boundary", "screened", "mixed", "fallback")
BULK = (256, 4096, 65536)
LENGTHS = (*range(1, 18), 32, 64, *BULK)
ROUNDS = set(range(1, 12))


def read(lines, backends):
    if not backends or not set(backends) <= {"neon", "sse2", "avx2", "avx512"}:
        raise ValueError("specify the expected vector backends")
    times = defaultdict(dict)
    paths = defaultdict(dict)
    completed = False
    for line in lines:
        if line.startswith("test result: ok. 1 passed; 0 failed;"):
            completed = True
        if line.startswith("time,"):
            _, fn, bank, size, mode, number, elapsed, per_call = line.strip().split(",")
            key = fn, bank, int(size), mode
            n = int(number)
            value = float(elapsed)
            if n in times[key] or not all(math.isfinite(t) and t > 0 for t in (value, float(per_call))):
                raise ValueError(f"duplicate or invalid timing: {line.strip()}")
            times[key][n] = value
        elif line.startswith("path,"):
            _, fn, bank, label, count, total = line.strip().split(",")
            counts = paths[fn, bank]
            if label in counts or int(total) != 4096 or not 0 < int(count) <= 4096:
                raise ValueError(f"duplicate or invalid path: {line.strip()}")
            counts[label] = int(count)
    if not completed:
        raise ValueError("missing successful single-test completion")
    groups = set(product(FUNCTIONS, BANKS))
    if set(paths) != groups:
        raise ValueError("incomplete or unexpected workload coverage")
    for (fn, bank), counts in paths.items():
        labels = set(counts) - {"distinct_arguments"}
        if sum(counts[k] for k in labels) != 4096:
            raise ValueError(f"{fn}/{bank}: incomplete path counts")
        accurate = {
            "sin": {"accurate"},
            "cos": {"accurate"},
            "tan": {"accurate", "division_accurate"},
            "sincos": {"sin_accurate", "cos_accurate", "both_accurate"},
        }[fn]
        if not labels <= accurate | {"screen", "fast"}:
            raise ValueError(f"{fn}/{bank}: unexpected path")
        if bank == "fallback" and not labels <= accurate:
            raise ValueError(f"{fn}: non-fallback input in fallback pool")
        if bank == "screened" and labels != {"screen"}:
            raise ValueError(f"{fn}: unscreened input in screened pool")
    expected = set(product(FUNCTIONS, BANKS, LENGTHS, ("scalar", "dispatch", *backends)))
    expected.update(product(FUNCTIONS, BANKS, (1,), ("chain", "chain_identity")))
    if set(times) != expected:
        raise ValueError(f"missing or unexpected timing cell: {min(set(times) ^ expected)}")
    for key, values in times.items():
        if values.keys() != ROUNDS:
            raise ValueError(f"{key}: expected rounds 1–11")
    return {k: statistics.quantiles(v.values(), method="inclusive") for k, v in times.items()}


def report(stats, output):
    writer = csv.writer(output)
    writer.writerow(("function", "bank", "length", "mode", "q1_ns", "median_ns", "q3_ns", "bulk"))
    passed = required = 0
    for key, (q1, median, q3) in sorted(stats.items()):
        fn, bank, size, mode = key
        verdict = ""
        if mode == "dispatch" and bank in ("common", "turn") and size in BULK:
            required += 1
            scalar = stats[fn, bank, size, "scalar"][0]
            verdict = "pass" if q3 < scalar else "miss"
            passed += verdict == "pass"
            print(f"{fn} {bank} {size}: dispatch Q3 {q3:.5f}, scalar Q1 {scalar:.5f}: {verdict}")
        writer.writerow((*key, q1, median, q3, verdict))
    print(f"{passed}/{required} required comparisons passed; {len(stats)} timing cells")
    return passed == required


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--backends", required=True, help="comma-separated vector backends")
    args = parser.parse_args()
    with args.log.open() as log:
        stats = read(log, args.backends.split(","))
    with args.output.open("x", newline="") as output:
        raise SystemExit(0 if report(stats, output) else 1)
