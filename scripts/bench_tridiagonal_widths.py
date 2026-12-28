#!/usr/bin/env python3
"""Compare tridiagonal batch dispatch with an AVX2 ceiling on an AVX-512 host.

Build bench-tridiagonal twice with Rust 1.97.1, --release --locked and
RUSTFLAGS="-C target-cpu=x86-64-v3", in separate target directories.
Use --features simd,std for NATIVE and --features simd for AVX2. Verify
the actual instruction widths separately. This compares build products,
including any code layout differences. No packing is timed.

taskset -c 2 python3 scripts/bench_tridiagonal_widths.py NATIVE AVX2 > widths.csv
python3 scripts/summarize_tridiagonal_bench.py widths.csv > widths.json

Like the spline comparison, use a fresh --one process per sample so earlier
cells cannot change buffer placement. Child processes inherit CPU affinity.
"""

import argparse
import csv
from pathlib import Path
import subprocess
import sys


def pair(writer, kind, n, rhs, left, right):
    """Each side specifies a binary, its --one method and a CSV label."""
    sides = (left, right)
    label = f"{left[2]}:{right[2]}"

    def sample(index, calls):
        binary, method, _ = sides[index]
        return int(subprocess.check_output([
            binary, "--one", str(n), "ordinary", method, str(calls), str(rhs)
        ]))

    # Calibrate 16 calls to approximately 10 ms per side, as in --batches.
    counts = [max(1, 160_000_000 // max(1, sample(i, 16))) for i in (0, 1)]
    order = (0, 1, 1, 0)
    for i in order:
        sample(i, counts[i])
    for r in range(21):
        for position, i in enumerate(order):
            elapsed = sample(i, counts[i])
            writer.writerow((kind, n, rhs, label, sides[i][2], r, position, counts[i], elapsed))
    sys.stdout.flush()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("avx2", type=Path)
    args = parser.parse_args()
    native, avx2 = args.native.resolve(), args.avx2.resolve()
    if native.read_bytes() == avx2.read_bytes():
        parser.error("provide distinct simd,std and simd builds")

    writer = csv.writer(sys.stdout)
    writer.writerow("kind n rhs pair method round position calls elapsed_ns".split())
    for n in (1, 3, 17, 401, 4096):
        for rhs in (8, 9, 17, 64):
            pair(writer, "ordinary", n, rhs,
                 (native, "batched", "native"), (avx2, "batched", "avx2"))
        for name, binary in (("native", native), ("avx2", avx2)):
            pair(writer, f"ordinary-{name}", n, 1,
                 (binary, "admit", "admit"), (binary, "copy_control", "copy_control"))


if __name__ == "__main__":
    main()
