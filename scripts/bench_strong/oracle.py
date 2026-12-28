"""Verify each positive erfcx output against a directed MPFR enclosure."""
import csv
import struct
import sys
from collections import Counter, defaultdict

import gmpy2 as g


def rounded(bits):
    x, = struct.unpack(">d", bytes.fromhex(bits))
    bounds = []
    for direction in (g.RoundDown, g.RoundUp):
        with g.context(precision=192, round=direction):
            t = g.mpfr(x)
            # All factors are positive. Only the square is rounded before exp.
            b = g.exp(t*t) * g.erfc(t)
        with g.context(precision=53, round=g.RoundToNearest):
            bounds.append(struct.pack(">d", float(b)))
    if bounds[0] != bounds[1]:
        raise ValueError(f"undecided point {bits}")
    return int.from_bytes(bounds[0], "big")


counts = defaultdict(Counter)
print(g.version(), g.mpfr_version())
with open(sys.argv[1]) as inp:
    for row in csv.reader(inp):
        if row[0] != "bits":
            continue
        _, bank, x, strong, risk, strong_slice, risk_slice = row
        ref = rounded(x)
        for name, y in zip(("strong", "risk", "strong_slice", "risk_slice"),
                           (strong, risk, strong_slice, risk_slice), strict=True):
            counts[bank, name][abs(int(y, 16) - ref)] += 1
expected = {(b, m) for b in ("pricing", "reflection", "asymptotic", "table")
            for m in ("strong", "risk", "strong_slice", "risk_slice")}
if set(counts) != expected or any(c.total() != 4096 for c in counts.values()):
    raise ValueError("incomplete sample")
for key, c in counts.items():
    print(*key, "differing", c.total()-c[0], "max steps", max(c))
