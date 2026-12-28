#!/usr/bin/env python3
"""Paired native LAPACK diagnostic timings; build instructions in issue #219.

Usage: bench_tridiagonal_lapack.py RUST_BINARY LAPACK_BINARY [CPU] > raw.csv
Specify CPU to pin both processes with taskset on Linux. Omit it on macOS.
Run bench_tridiagonal_interfaces.py separately for ABI and copy controls.
Reference LAPACK 3.12.1 is a different-contract comparator. Factor timings
include copying immutable input coefficients; solve timings include RHS copy.
No process-launch or fixture setup time is inside a returned elapsed interval.
Before timing, report the maximum observed componentwise relative residual
of each LAPACK solution to stderr. This diagnostic is not a forward error bound.
"""
import argparse
import csv
from fractions import Fraction
import os
from pathlib import Path
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("rust")
parser.add_argument("lapack")
parser.add_argument("cpu", nargs="?", type=int)
args = parser.parse_args()
rust, lapack = args.rust, args.lapack
affinity = [] if args.cpu is None else ["taskset", "-c", str(args.cpu)]
env = dict(os.environ)
env.pop('TRIDIAGONAL_DUMP', None)
env['LD_LIBRARY_PATH'] = str(Path(lapack).resolve().parent / 'native-libs')
writer = csv.writer(sys.stdout)
writer.writerow(['kind', 'n', 'rhs', 'pair', 'method', 'round', 'position', 'calls', 'elapsed_ns'])


def run(method, n, kind, rhs, calls):
    if method.startswith('lapack_'):
        args = [lapack, str(n), kind, method.removeprefix('lapack_'), 'fortran', str(calls), str(rhs)]
    else:
        args = [rust, '--one', str(n), kind, method, str(calls), str(rhs)]
    return int(subprocess.check_output([*affinity, *args], env=env))


def check_residual(n, kind):
    args = [lapack, str(n), kind, 'solve', 'fortran', '1', '1']
    lines = subprocess.check_output(args, env=dict(env, TRIDIAGONAL_DUMP='1'), text=True).splitlines()
    if len(lines) != n + 1:
        raise ValueError('incomplete LAPACK solution dump')
    x = [Fraction(float.fromhex(line)) for line in lines[1:]]
    diagonal = 2 + Fraction(1, 2**50) if kind == 'near' else 4
    worst = Fraction(0)
    for i in range(n):
        upper = 1 if kind == 'mixed' and i % 2 == 0 else -1
        terms = [diagonal * x[i], -(i % 13)]
        if i:
            terms.append(-x[i - 1])
        if i + 1 < n:
            terms.append(upper * x[i + 1])
        scale = sum(map(abs, terms))
        if scale:
            worst = max(worst, abs(sum(terms)) / scale)
    print(kind, n, 'max |Ax-b|/(|A||x|+|b|)', float(worst), file=sys.stderr)


for n in [1, 3, 17, 401, 4096]:
    for kind in ['ordinary', 'mixed', 'near']:
        check_residual(n, kind)
        for a, b, rhs in [('factor', 'lapack_factor', 1), ('solve', 'lapack_solve', 1),
                          *[('reused', 'lapack_group', k) for k in [1, 8, 64]],
                          ('admit', 'copy_control', 1)]:
            counts = {method: max(1, 160_000_000 // max(1, run(method, n, kind, rhs, 16)))
                      for method in [a, b]}
            for method in [a, b, b, a]:
                run(method, n, kind, rhs, counts[method])
            for round_number in range(21):
                for position, method in enumerate([a, b, b, a]):
                    elapsed = run(method, n, kind, rhs, counts[method])
                    writer.writerow([kind, n, rhs, a+':'+b, method, round_number, position, counts[method], elapsed])
                sys.stdout.flush()
