#!/usr/bin/env python3
"""Fresh-process tridiagonal measurements for checked domains (#152).

taskset -c 2 python3 scripts/bench_tridiagonal_domains.py BINARY sign > sign.csv
python3 scripts/summarize_tridiagonal_bench.py sign.csv > sign.json

Use Rust 1.97.1 release with simd,std and x86-64-v3 on x86. Retain all
attempts. Repeat an unstable family/order once using --kind and --order.
All refusal rows are cost diagnostics, never successful solves.
The reuse campaign repeats one RHS sequentially with fixed coefficients.
Its group size is a reuse count, independent of SIMD width.
"""

import argparse
import csv
from pathlib import Path
import subprocess
import sys

from bench_tridiagonal_pairs import measure_pair

ORDERS = (0, 1, 3, 17, 401, 4096)
REUSE_ORDERS = (401, 4096, 8192)
WIDTHS = (1, 2, 3, 4, 7, 8, 9, 17, 64)
KINDS = {
    "unpivoted": ("unpivoted",),
    "reuse": ("unpivoted-reuse",),
    "sign": ("sign", "sign-intersection", "sign-alternating", "sign-triangular",
             "sign-subnormal", "sign-large"),
    "refusal": ("sign-refusal",),
}


def pairs(kind, n):
    if kind == "sign-refusal":
        # Copy is one n-element vector and does not depend on batch width.
        yield "shape", "copy_control", 1
        if n >= 2:
            yield "same_sign", "nonfinite", 1
        for rhs in WIDTHS:
            yield "range", "nonfinite", rhs
        return
    yield "admit", "copy_control", 1
    if kind == "unpivoted-reuse":
        for rhs in (1, 8, 64, 128, 256):
            yield "total", "legacy", rhs
        return
    if kind == "unpivoted":
        yield "total", "legacy", 1
        yield "factor", "factor_only", 1
        yield "minimum", "solve", 1
        yield "residual", "solve", 1
        return
    yield "factor", "solve", 1
    yield "certify", "solve", 1
    yield "certified", "solve", 1
    if kind == "sign-intersection":
        for method in ("admit", "factor", "solve", "certify"):
            yield method, "dominant_" + method, 1
    for rhs in WIDTHS:
        yield "batch", "solve", rhs
    for rhs in (1, 8, 64):
        # The historical recurrence rejects tiny pivots.
        yield "reused", "solve" if kind == "sign-subnormal" else "legacy", rhs


def run(binary, n, kind, rhs, method, calls):
    mode = "--sign-one"
    if kind in ("unpivoted", "unpivoted-reuse"):
        mode = "--unpivoted-one"
        kind = "unpivoted"
    elif method.startswith("dominant_"):
        mode = "--one"
        method = method.removeprefix("dominant_")
    args = [binary, mode, str(n), kind, method, str(calls), str(rhs)]
    return int(subprocess.check_output(args))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("campaign", choices=KINDS)
    parser.add_argument("--order", type=int)
    parser.add_argument("--kind")
    args = parser.parse_args()
    kinds = KINDS[args.campaign]
    orders = REUSE_ORDERS if args.campaign == "reuse" else ORDERS
    if args.order is not None and args.order not in orders:
        parser.error("order outside the requested campaign")
    if args.kind is not None and args.kind not in kinds:
        parser.error("kind outside the requested campaign")
    if args.order == 0 and args.campaign == "refusal":
        parser.error("refusal witnesses require a nonempty system")
    binary = args.binary.resolve()
    writer = csv.writer(sys.stdout)
    writer.writerow("kind n rhs pair method round position calls elapsed_ns".split())
    for n in orders if args.order is None else (args.order,):
        if n == 0 and args.campaign == "refusal":
            continue
        for kind in kinds if args.kind is None else (args.kind,):
            for a, b, rhs in pairs(kind, n):
                def sample(index, calls):
                    return run(binary, n, kind, rhs, (a, b)[index], calls)

                measure_pair(writer, kind, n, rhs, (a, b), sample)


if __name__ == "__main__":
    main()
