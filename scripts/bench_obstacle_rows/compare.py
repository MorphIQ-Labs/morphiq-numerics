"""Check separate output observations before timing each pair of binaries."""

import csv
from pathlib import Path
import subprocess
import sys


def campaign(args):
    if args == ['interior']:
        return 'interior', (3, 9, 10, 17, 18, 19, 26, 126, 401, 1557)
    if args and args != ['inline']:
        raise SystemExit('expected inline or interior')
    return 'inline', (3, 126, 401, 1557)


def compare(writer, root, n, mode, candidate):
    from bench_tridiagonal_pairs import measure_pair

    sides = [candidate, 'original']

    def output(side, calls):
        return subprocess.check_output([root / sides[side], str(n), mode, str(calls)])

    bits = output(0, 0)
    if bits != output(1, 0):
        raise SystemExit(f'outputs differ for {mode} at order {n}')
    (root / f'{mode}-{n}.bits').write_bytes(bits)
    measure_pair(writer, mode, n, 1, sides, lambda side, calls: int(output(side, calls)))


if __name__ == '__main__':
    writer = csv.writer(sys.stdout)
    writer.writerow('kind n rhs pair method round position calls elapsed_ns'.split())
    candidate, orders = campaign(sys.argv[2:])
    for n in orders:
        for mode in ['free', 'mixed', 'contact', 'refusal', 'policy', 'solve']:
            compare(writer, Path(sys.argv[1]), n, mode, candidate)
