"""Compare paired --roots workers. Raw rounds go to stdout, summaries to stderr."""

import argparse
import csv
from statistics import median, quantiles
import subprocess
import sys

PASSES = 8
ROUNDS = 21
CALLS = 4096 * PASSES
BANKS = [f"{pool}_{mode}" for pool in (
    "asin_domain", "asin_complement", "asin_series", "asinh_series", "asinh_middle",
    "asinh_large", "asinh_signed", "atan2_unit", "atan2_far",
) for mode in ("scalar", "slice")] + [
    "normal_pair", "fast_pair", "fast_pair_slice", "interval", "standard_error", "public_sqrt",
]


def sample(worker):
    output = subprocess.check_output([worker, "--roots", str(PASSES)], text=True)
    rows = list(csv.reader(output.splitlines()))
    if [name for name, _ in rows] != BANKS:
        raise ValueError("missing or unexpected caller")
    values = [int(ns) for _, ns in rows]
    if min(values) <= 0:
        raise ValueError("nonpositive time")
    return values


def score(rounds):
    if len(rounds) != ROUNDS:
        raise ValueError("incomplete paired rounds")
    for name, samples in zip(BANKS, zip(*rounds, strict=True), strict=True):
        columns = list(zip(*samples, strict=True))
        values = []
        inspect = False
        for series in columns:
            q1, mid, q3 = quantiles(series, method="inclusive")
            drift = median(series[-5:]) / median(series[:5]) - 1
            inspect |= (q3 - q1) / mid > 0.10 or abs(drift) > 0.05
            values.extend((q1, mid, q3))
        yield [name, *[f"{v:.5f}" for v in values], int(inspect)]


def compare(baseline, candidate, raw, summary, *, early_return=False):
    if baseline == candidate:
        raise ValueError("supply two distinct workers")
    order = baseline, candidate, candidate, baseline
    for worker in order:
        sample(worker)
    rounds = []
    raw.writerow(["round", "position", "bank", "values", "elapsed_ns"])
    for rnd in range(1, ROUNDS + 1):
        samples = []
        for pos, worker in enumerate(order):
            samples.append(sample(worker))
            for name, ns in zip(BANKS, samples[-1], strict=True):
                raw.writerow([rnd, pos, name, CALLS, ns])
        sys.stdout.flush()
        rounds.append([((a + d) / (2 * CALLS), (b + c) / (2 * CALLS), (a + d) / (b + c))
                       for a, b, c, d in zip(*samples, strict=True)])
    arms = ("release", "early_return") if early_return else ("integer", "hardware")
    summary.writerow(["bank", *[f"{arm}_{q}" for arm in (*arms, "ratio")
                               for q in ("q1", "median", "q3")], "inspect"])
    summary.writerows(score(rounds))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--early-return", action="store_true",
                        help="label the two hardware workers release and early_return")
    parser.add_argument("baseline", help="integer worker, or release hardware with --early-return")
    parser.add_argument("candidate", help="hardware worker, or updated asin with --early-return")
    args = parser.parse_args()
    compare(args.baseline, args.candidate, csv.writer(sys.stdout), csv.writer(sys.stderr),
            early_return=args.early_return)
