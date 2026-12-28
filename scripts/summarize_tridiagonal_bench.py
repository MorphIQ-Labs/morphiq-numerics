#!/usr/bin/env python3
"""Summarize retained ABBA samples under issue #152's tridiagonal protocol.

Usage: summarize_tridiagonal_bench.py raw.csv > summary.json
Each supplied cell must contain 21 complete ABBA rounds in measurement
order. Check the set of cells against the chosen campaign separately.
Intervals are the order-statistic interval
for the median of 21 independent paired ratios (coverage 97.34%); host drift
or serial dependence can invalidate that independence assumption.
"""
import csv
import json
from math import comb
import statistics as stats
import sys


def read_samples(source):
    """Validate before reporting. Control drift depends on chronological order."""
    groups = {}
    reader = csv.DictReader(source)
    fields = {'kind', 'n', 'rhs', 'pair', 'method', 'round', 'position', 'calls', 'elapsed_ns'}
    header = reader.fieldnames or []
    if not fields.issubset(header) or len(set(header)) != len(header):
        raise SystemExit('missing or duplicate tridiagonal CSV columns')
    for row in reader:
        try:
            if None in row or None in row.values():
                raise ValueError('wrong number of fields')
            kind, n, rhs, pair = row['kind'], int(row['n']), int(row['rhs']), row['pair']
            a, b = pair.split(':')
            if not kind or n < 0 or rhs < 0 or not a or not b or a == b:
                raise ValueError('invalid cell')
            values = groups.setdefault((kind, n, rhs, pair), [])
            r, p = divmod(len(values), 4)
            method = (a, b, b, a)[p]
            if (int(row['round']), int(row['position']), row['method']) != (r, p, method):
                raise ValueError(f'expected round {r} position {p} method {method}')
            calls, elapsed = int(row['calls']), int(row['elapsed_ns'])
            if calls <= 0 or elapsed <= 0:
                raise ValueError('calls and elapsed_ns must be positive')
            values.append(elapsed / calls)
        except ValueError as error:
            raise SystemExit(f'invalid sample on line {reader.line_num}: {error}') from error
    if not groups:
        raise SystemExit('no tridiagonal samples')
    for key, values in groups.items():
        if len(values) != 21 * 4:
            raise SystemExit(f'{key} expected 21 ABBA rounds, got {len(values)} samples')
    return groups


with open(sys.argv[1], newline='') as source:
    groups = read_samples(source)

result = []
for (kind, n, rhs, pair), rows in groups.items():
    methods = pair.split(':')
    samples = {method: [] for method in methods}
    ratios = []
    for start in range(0, len(rows), 4):
        a1, b1, b2, a2 = rows[start:start + 4]
        samples[methods[0]].extend((a1, a2))
        samples[methods[1]].extend((b1, b2))
        ratios.append(stats.mean((a1, a2)) / stats.mean((b1, b2)))
    record = dict(kind=kind, n=n, rhs=rhs, pair=pair, methods={})
    unstable = False
    for method, values in samples.items():
        q1, _, q3 = stats.quantiles(values, n=4, method='inclusive')
        median = stats.median(values)
        relative_iqr = (q3-q1)/median
        drift = stats.median(values[-10:])/stats.median(values[:10])-1
        record['methods'][method] = dict(median_ns=median, q1_ns=q1, q3_ns=q3,
                                         relative_iqr=relative_iqr, last_first_drift=drift)
        unstable |= relative_iqr > 0.10
        if method == 'copy_control':
            unstable |= abs(drift) > 0.05
    ordered = sorted(ratios)
    record.update(ratio_median=stats.median(ratios), ratio_interval=[ordered[5], ordered[15]],
                  interval_coverage=1-2*sum(comb(21, k) for k in range(6))/2**21,
                  unstable=unstable)
    result.append(record)
json.dump(result, sys.stdout, indent=2)
print()
