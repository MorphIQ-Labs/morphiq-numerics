"""Inspect complementarity of the reported binary64 solutions in exact arithmetic."""

import ast
from fractions import Fraction
from pathlib import Path
import struct
import sys


def inspect(root, n, mode):
    status, bits = (root / f'{mode}-{n}.bits').read_text().strip().split(' [')
    x = [Fraction(struct.unpack('>d', word.to_bytes(8, 'big'))[0])
         for word in ast.literal_eval('[' + bits)]
    if len(x) != n:
        raise ValueError('unexpected solution length')
    leading = mode in ('policy', 'refusal')
    metrics = []
    for i, value in enumerate(x):
        contact = mode == 'contact' or (mode == 'mixed' and i >= n // 2) or (leading and i == 0)
        floor = 1 if contact else -1
        rhs = 0 if leading else 4 - (i != 0) - (i != n - 1) - contact
        residual = 4 * value - (x[i-1] if i else 0) - (x[i+1] if i+1 < n else 0) - rhs
        if value < floor:
            raise ValueError('solution below obstacle')
        metrics.append(min(value - floor, residual))
    expected = {'refusal': 'Err(NotComplementary(1))', 'policy': 'Ok(1)'}
    if status != expected.get(mode, 'Ok(0)'):
        raise ValueError(status)
    if mode == 'refusal' and metrics != [0, -1] + [0] * (n - 2):
        raise ValueError('incorrect refusal witness')
    error = None if leading else max(abs(v - 1) for v in x)
    print(n, mode, status, 'max absolute residual', max(map(abs, metrics)),
          'max absolute error against unit solution', error)


if __name__ == '__main__':
    from compare import campaign
    _, orders = campaign(sys.argv[2:])
    for n in orders:
        for mode in ('free', 'mixed', 'contact', 'refusal', 'policy', 'solve'):
            inspect(Path(sys.argv[1]), n, mode)
