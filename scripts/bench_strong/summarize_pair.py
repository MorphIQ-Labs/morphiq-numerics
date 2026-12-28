"""Summarize one complete paired run. Ratios below one favor the candidate."""
import csv
from pathlib import Path
from statistics import median, quantiles
import sys

CELLS = {"log_norm_cdf": 48, "erfcx": 22, "ln": 26, "expm1": 19, "exp": 22}


def summarize(rows, expected):
    cells = {}
    for bank, interface, rnd, build, ns, passes, size in rows:
        rnd, build, ns, passes, size = map(int, (rnd, build, ns, passes, size))
        key = bank, interface
        work, pairs = cells.setdefault(key, ((passes, size), {}))
        if work != (passes, size) or min(ns, passes, size) <= 0:
            raise ValueError(f"inconsistent work or invalid time for {key}")
        # The workers alternate which build runs first, including warm-up.
        index, pos = divmod(len(pairs), 2)
        if rnd != index or build != (index + pos) % 2 or rnd > 11:
            raise ValueError(f"unexpected sample for {key} at {rnd}/{build}")
        pairs[rnd, build] = ns / (passes * size)
    if len(cells) != expected:
        raise ValueError(f"expected {expected} cells, got {len(cells)}")
    for (bank, interface), ((_, size), pairs) in cells.items():
        if len(pairs) != 24:
            raise ValueError(f"incomplete rounds for {bank} {interface}")
        base, new = ([pairs[r, b] for r in range(1, 12)] for b in range(2))
        q1, ratio, q3 = quantiles([y / x for x, y in zip(base, new, strict=True)])
        values = median(base), median(new), q1, ratio, q3, 100 * (q3 - q1) / ratio
        yield [bank, interface, size, *(f"{x:.6f}" for x in values)]


def report(root, output):
    results = []
    for suite, count in CELLS.items():
        with (root / f"{suite}.csv").open(newline="") as raw:
            for row in summarize(csv.reader(raw), count):
                results.append([suite, *row])
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow("suite bank interface values base_ns new_ns q1 ratio q3 iqr_pct".split())
    writer.writerows(results)


if __name__ == "__main__":
    report(Path(sys.argv[1]), sys.stdout)
