"""Check bench-norm-inv --sweep output against directed MPFR root brackets."""
from collections import Counter
import math
import struct
import sys

import gmpy2 as g


def bracket(p, x, down, up):
    """Bound Q(midpoint) from both sides; no inverse seed required."""
    q = min(p, 1-p)
    x = abs(x)
    for side in (0.0, math.inf):
        mid = (g.mpfr(x)+math.nextafter(x, side))/2
        if side == 0:
            # Decreasing erfc: an upper argument gives a lower probability.
            with up:
                high = mid/down.sqrt(g.mpfr(2))
            if down.erfc(high) <= 2*q:
                return False
        else:
            with down:
                low = mid/up.sqrt(g.mpfr(2))
            if up.erfc(low) >= 2*q:
                return False
    return True


def check(data):
    if len(data) != 400_000 * 24:
        raise ValueError("expected exactly 400000 triples")
    down = g.context(precision=192, round=g.RoundDown)
    up = g.context(precision=192, round=g.RoundUp)
    g.get_context().precision = 192
    counts = [Counter(), Counter()]
    for p, x, y in struct.iter_unpack("<ddd", data):
        if not (0 < p < 1 and p != 0.5 and math.isfinite(x) and math.isfinite(y)
                and (x > 0) == (p > 0.5) == (y > 0)):
            raise ValueError(f"invalid triple {p}, {x}, {y}")
        for root in (x, math.nextafter(x, -math.inf), math.nextafter(x, math.inf)):
            if bracket(p, root, down, up):
                break
        else:
            raise ValueError(f"no adjacent bracket: {p.hex()}")
        bits = lambda z: struct.unpack("<Q", struct.pack("<d", z))[0]
        for i, value in enumerate((x, y)):
            error = abs(bits(value)-bits(root))
            if error > (1 if i == 0 else 4 if abs(p-0.5) <= 0.425 else 8):
                raise ValueError(f"{p.hex()} tier {i}: {error} ULP")
            counts[i][error] += 1
    print(g.version(), g.mpfr_version(), "strong, fast:", counts)


if __name__ == "__main__":
    check(sys.stdin.buffer.read())
