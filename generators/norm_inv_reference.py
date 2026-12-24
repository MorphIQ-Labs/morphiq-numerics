#!/usr/bin/env python3
"""Independent quantile oracle: bisect erfc on the binary64 lattice.

No approximation coefficients, logarithm reduction or inverse seed. Verify
both rounding midpoints at doubled precision. mpmath 1.4.1, 160/320 bits.
"""
import math
from pathlib import Path
import sys

from mpmath import mp
from oracle import from_bits, to_bits

OUTPUT = Path(__file__).resolve().parents[1] / "crates/reference/fixtures/norm_inv.txt"


def root(p):
    q = mp.mpf(min(p, 1-p))
    lo, hi = to_bits(2.0**-54), to_bits(39.0)
    s = mp.sqrt(2)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mp.erfc(from_bits(mid)/s) > 2*q:
            lo = mid
        else:
            hi = mid
    x = (mp.mpf(from_bits(lo))+from_bits(hi))/2
    result = from_bits(hi if mp.erfc(x/s) > 2*q else lo)
    with mp.workprec(320):
        for direction in (-1, 1):
            y = (mp.mpf(result)+from_bits(to_bits(result)+direction))/2
            gap = 2*q-mp.erfc(y/mp.sqrt(2))
            assert direction*gap > q*mp.mpf(2)**-240
    return -result if p < 0.5 else result


def inputs():
    # Central regression cases from a 400,000-word MPFR screen. Preserve
    # the reproducible input positions, never the other evaluator's answers.
    witnesses = {
        6799, 28373, 34270, 46101, 48405, 49233, 57723, 62499, 65449,
        68883, 88974, 89095, 97001, 101909, 103229, 105391, 113159, 113874,
        114967, 120722, 123611, 147909, 169817, 170733, 171127, 181870,
        205358, 209362, 209414, 216321, 224811, 230921, 232405, 235345,
        235853, 237829, 243090, 246751, 258227, 264423, 296535, 309751,
        327349, 327431, 340753, 358393, 360583, 380683, 384181, 386011,
        395962, 396061, 399258,
    }
    seed = 1
    for i in range(max(witnesses)+1):
        seed = (6364136223846793005*seed+1) % 2**64
        if i in witnesses:
            yield ((seed >> 11)+0.5)*2.0**-53
    for e in range(-1074, 0):
        yield 2.0**e
    for i in range(8, 33):
        for p in (i/64, 1-i/64):
            yield from (math.nextafter(p, 0), p, math.nextafter(p, 1))
    for i in range(137):
        edge = (16+i % 16)*2.0**(i//16-3)
        for x in (mp.exp(-edge), 1-mp.exp(-edge)):
            p = float(x)
            yield from (math.nextafter(p, 0), p, math.nextafter(p, 1))
    for e in range(2, 54):
        yield 1-2.0**-e
    seed = 1
    for _ in range(512):
        seed = (6364136223846793005*seed+1) % 2**64
        yield (seed >> 11)*2.0**-53


if __name__ == "__main__":
    mp.prec = 160
    data = "".join(f"{to_bits(p):016x} {to_bits(root(p)):016x}\n"
                   for p in sorted(set(inputs())) if 0 < p < 1 and p != 0.5)
    if sys.argv[1:] == ["--check"]:
        if OUTPUT.read_text() != data:
            sys.exit(f"stale {OUTPUT}")
    elif not sys.argv[1:]:
        OUTPUT.write_text(data)
    else:
        sys.exit("usage: norm_inv_reference.py [--check]")
