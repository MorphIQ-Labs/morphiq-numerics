#!/usr/bin/env python3
"""Paired natural-spline tridiagonal timings, one process per measurement (#377).

Usage: bench_tridiagonal_splines.py RUST_BINARY [CPU] > raw.csv
RUST_BINARY is bench-tridiagonal built with --features simd,std. CPU, when
given, pins every run with taskset (Linux); macOS cannot pin. Summarize with
scripts/summarize_tridiagonal_bench.py.

`bench-tridiagonal --splines` times every cell in one process, where buffer
placement left by earlier kinds measurably changed some cells (#377). Each
measurement here is a fresh `--one` process, so A and B see the same
deterministic allocation sequence. The protocol is otherwise the same:
calibration to about 10 ms, one ABBA warm-up round, then 21 retained ABBA
rounds, every sample written. Process launch is outside each elapsed interval.
"""
import csv
import subprocess
import sys

rust = sys.argv[1]
cpu = sys.argv[2] if len(sys.argv) > 2 else None
writer = csv.writer(sys.stdout)
writer.writerow(['kind', 'n', 'rhs', 'pair', 'method', 'round', 'position', 'calls', 'elapsed_ns'])

PAIRS = [('fresh', 'legacy'), ('combined', 'legacy'), ('combined', 'fresh'),
         ('reused', 'legacy'), ('admit', 'copy_control'),
         ('fresh_batched', 'reused'), ('fresh_batched', 'legacy')]


def run(method, n, kind, rhs, calls):
    args = [rust, '--one', str(n), kind, method, str(calls), str(rhs)]
    if cpu is not None:
        args = ['taskset', '-c', cpu, *args]
    return int(subprocess.check_output(args))


for n in [1, 3, 17, 64, 401, 4096]:
    for kind in ['spline-uniform', 'spline-irregular', 'spline-graded']:
        for rhs in [1, 2, 8]:
            for a, b in PAIRS:
                counts = {m: max(1, 160_000_000 // max(1, run(m, n, kind, rhs, 16))) for m in (a, b)}
                for method in [a, b, b, a]:
                    run(method, n, kind, rhs, counts[method])
                for round_number in range(21):
                    for position, method in enumerate([a, b, b, a]):
                        elapsed = run(method, n, kind, rhs, counts[method])
                        writer.writerow([kind, n, rhs, f'{a}:{b}', method, round_number,
                                         position, counts[method], elapsed])
                sys.stdout.flush()
