"""Validate and summarize one bench-batched --inverse CSV."""
import csv
import sys
from itertools import product
from statistics import median, quantiles

BANKS = ("asin_domain", "asin_complement", "asin_series", "asinh_series",
         "asinh_middle", "asinh_large", "asinh_signed", "atan2_unit", "atan2_far")
LENGTHS = (*range(1, 18), 256, 4096)


def paired(rows):
    samples = {}
    for bank, length, rnd, pos, count, ns in rows:
        key = bank, int(length), int(rnd), int(pos)
        if key in samples or min(int(ns), int(count)) <= 0:
            raise ValueError(f"duplicate or invalid sample {key}")
        samples[key] = int(count), int(ns)
    if samples.keys() != set(product(BANKS, LENGTHS, range(1, 12), range(4))):
        raise ValueError("missing or unexpected sample")
    for bank, n in product(BANKS, LENGTHS):
        count = samples[bank, n, 1, 0][0]
        if count % (4096 // n * n):
            raise ValueError("incomplete input pass")
        rounds = []
        for rnd in range(1, 12):
            abba = [samples[bank, n, rnd, i] for i in range(4)]
            if any(c != count for c, _ in abba):
                raise ValueError("inconsistent work")
            a, b, c, d = (ns for _, ns in abba)
            rounds.append(((a + d) / (2 * count), (b + c) / (2 * count), (a + d) / (b + c)))
        yield bank, n, zip(*rounds)


def report(rows, out):
    out.writerow(["bank", "n", *[f"{arm}_{q}" for arm in ("scalar", "slice", "ratio")
                                 for q in ("q1", "median", "q3")], "inspect"])
    for bank, n, series in paired(rows):
        values = []
        inspect = False
        for times in series:
            low, mid, high = quantiles(times, method="inclusive")
            drift = median(times[-3:]) / median(times[:3]) - 1
            inspect |= (high - low) / mid > 0.10 or abs(drift) > 0.05
            values.extend(f"{v:.5f}" for v in (low, mid, high))
        out.writerow([bank, n, *values, int(inspect)])


if __name__ == "__main__":
    report(csv.reader(sys.stdin), csv.writer(sys.stdout, lineterminator="\n"))
