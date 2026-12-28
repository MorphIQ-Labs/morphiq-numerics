#!/usr/bin/env python3
"""Isolate C-to-Fortran interface and buffer copy costs for #152.

sh scripts/build_tridiagonal_lapack.sh target/lapack
taskset -c 2 python3 scripts/bench_tridiagonal_interfaces.py target/lapack > interfaces.csv
python3 scripts/summarize_tridiagonal_bench.py interfaces.csv > interfaces.json

Omit taskset where affinity is unavailable. Both controls use the ordinary
layout. Byte counts and call signatures depend only on order and RHS count.
The ABI side includes the loop, external call, INFO store and status check.
The copy side retains three coefficient copies per factor and one vector per
solve. These are diagnostic costs, not values to subtract from solver times.
"""

import argparse
import csv
import os
from pathlib import Path
import subprocess
import sys

from bench_tridiagonal_pairs import measure_pair


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--order", type=int, choices=(1, 3, 17, 401, 4096))
    args = parser.parse_args()
    directory = args.directory.resolve()
    env = dict(os.environ, LD_LIBRARY_PATH=str(directory / "native-libs"))
    env.pop("TRIDIAGONAL_DUMP", None)
    writer = csv.writer(sys.stdout)
    writer.writerow("kind n rhs pair method round position calls elapsed_ns".split())
    for n in (1, 3, 17, 401, 4096):
        if args.order is not None and args.order != n:
            continue
        for phase, rhs in (("factor", 1), ("solve", 1), ("group", 1), ("group", 8), ("group", 64)):
            def sample(side, calls):
                tag = ("abi", "copy")[side]
                return int(subprocess.check_output([
                    directory / f"bench-lapack-{tag}", str(n), "ordinary", phase,
                    tag, str(calls), str(rhs),
                ], env=env))

            measure_pair(writer, phase, n, rhs, ("abi", "copy_control"), sample)


if __name__ == "__main__":
    main()
