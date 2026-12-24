#!/usr/bin/env python3
"""Generate local normal quantile polynomials from Q(P(t)) = g(t).

mpmath 1.4.1, 512 bits. The log-tail recurrence loses roughly log2(y)
bits per coefficient from cancellation. Check the resulting polynomial,
not convergence of the recurrence (docs/norm_inv.md).
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

from mpmath import iv, mp
from oracle import to_bits

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "crates/morphiq-numerics/src/quantile/tables.rs"
MODEL = ROOT / "formal/normal/QuantileTable.v"
WITNESSES = ROOT / "formal/normal/QuantileWitnesses.v"
RADIUS = 1+F(1, 2**45)


def cells():
    for i in range(8, 30):
        yield (2*i + 1)/128, 1/128, False
    yield 0.5, 1/32, False
    for i in range(136):
        h = 2.0**(i//16 - 4)
        yield (33 + 2*(i % 16))*h, h, True


def coefficients(mid, h, tail):
    mid, h = mp.mpf(mid), mp.mpf(h)
    b = h if tail else 0
    q = mp.exp(-mid) if tail else mid
    # Newton in log probability: never subtract an exponentially small
    # number from one, even in the generator.
    x = mp.sqrt(-2*mp.log(q))
    if q == 0.5:
        x = mp.mpf(0)
    else:
        for _ in range(12):
            c = mp.erfc(x/mp.sqrt(2))/2
            x += mp.log(c/q)*c*mp.sqrt(2*mp.pi)*mp.exp(x*x/2)
    a = [x, h*(q if tail else 1)*mp.sqrt(2*mp.pi)*mp.exp(x*x/2)]
    square = []
    for n in range(18):
        square.append(sum((j+1)*a[j+1]*(n-j+1)*a[n-j+1] for j in range(n+1)))
        a.append((sum(a[j]*square[n-j] for j in range(n+1))
                  - b*(n+1)*a[n+1])/((n+1)*(n+2)))
    # Exact dyadics for the residual and rounding checks. No assumption
    # about the accuracy of the Newton iteration enters those checks.
    return [F(int(mp.nint(v*2**256)), 2**256) for v in a]


def convolve(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i+j] += x*y
    return r


def interval(x):
    return iv.mpf(x.numerator)/x.denominator


def density(x):
    return iv.exp(-x*x/2)/iv.sqrt(2*iv.pi)


def survival(x):
    """Enclose Q(x) without calling the generator's erfc or inverse."""
    if x < 4:
        # Integrate the alternating exponential series from 0 to x.
        # From n=8 the magnitudes decrease; bracket by successive sums.
        term = total = x
        for n in range(1, 129):
            term = -term*x*x/(2*n)
            prev, total = total, total+term/(2*n+1)
        return 0.5-iv.mpf([prev.a, total.b])/iv.sqrt(2*iv.pi)
    # Laplace's continued fraction for the Mills ratio. Positive partial
    # numerators make successive convergents alternate about the limit.
    r = iv.mpf([0, 257])/x
    for n in range(256, 0, -1):
        r = n/(x+r)
    return density(x)/(x+r)


def check_residual(a, mid, h, tail):
    # Cover both the rounded and true log coordinate at cell boundaries.
    radius = RADIUS if tail else F(1)
    d = [i*a[i] for i in range(1, len(a))]
    low = d[0] - sum(abs(v)*radius**i for i, v in enumerate(d) if i)
    assert low > 0
    r = [-v for v in convolve(a, convolve(d, d))]
    for i, v in enumerate(d):
        if i:
            r[i-1] += i*v
        if tail:
            r[i] += F(h)*v
    scale = h*(iv.exp(-mid) if tail else 1)
    ratio = density(interval(a[0]))*interval(d[0])/scale
    assert abs(ratio-1) < 2.0**-100
    assert sum(abs(v)*radius**i for i, v in enumerate(r))*2**66 < low
    if tail:
        # Integrate from the small-probability end, not the midpoint:
        # the largest log cell spans many orders of magnitude.
        end = sum(v*radius**i for i, v in enumerate(a))
        assert abs(survival(interval(end))*iv.exp(mid+h*interval(radius))-1) < 2.0**-66
    else:
        assert abs(survival(interval(a[0]))-mid) < 2.0**-100


def project(a):
    """Discard T_12 and higher in the exact Chebyshev expansion."""
    # t^i = 2^(1-i) sum_j binom(i,j) T_(i-2j), with half weight at zero.
    cheb = [F(0)]*len(a)
    for i, v in enumerate(a):
        for j in range(i//2+1):
            n = i-2*j
            cheb[n] += v*comb(i, j)*(1 if n == 0 else 2)/2**i
    p = [F(0)]*12
    last, current = [0, 1], [1]  # T_{-1} = T_1 = t
    for w in cheb[:12]:
        for i, c in enumerate(current):
            p[i] += c*w
        nxt = [0]+[2*c for c in current]
        for i, c in enumerate(last):
            nxt[i] -= c
        last, current = current, nxt
    return p


def discarded(a, p, median):
    # Re-expand the *difference*, so even a bug in project() is caught.
    # Odd T_n obeys |T_n(t)| <= n |t| by the multiple-angle identity.
    error = [F(0)]*len(a)
    for i, v in enumerate(a):
        residual = v - (F(p[i]) if i < len(p) else 0)
        for j in range(i//2+1):
            n = i-2*j
            error[n] += residual*comb(i, j)*(1 if n == 0 else 2)/2**i
    if median:
        assert not any(error[::2])
    return sum(abs(c)*(i if median else 1) for i, c in enumerate(error))


def check_evaluation(a, high, low, mid, h, tail):
    """Absolute errors before final rounding, relative to a root lower bound."""
    u = F(1, 2**53)

    median = mid == 0.5
    if median:
        assert a[0] == 0 and all(x == 0 for x in a[::2])
    k = int(median)
    floor = a[k] - sum(abs(v)*RADIUS**i for i, v in enumerate(a) if i > k)
    assert floor > F(1, 16)
    if tail:
        assert floor > F(101, 100)
        assert mid/h <= 63
    else:
        assert sum(map(abs, a)) < F(6, 5)
    hi = list(map(F, high))
    lo = list(map(F, low))
    assert F(1, 64) <= hi[1] <= 1
    assert all(not v or F(1, 2**160) <= abs(v) <= 64 for v in hi + lo)
    assert abs(hi[0]) + abs(hi[1]) < 64
    # Expansion of the actual shared binary64 evaluation tree, counting
    # repeated rounded powers once per factor. Exclude the last addition.
    depths = [1-k, 2-k, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15]
    rest_error = sum(abs(v)*((1+u)**n-1) for v, n in zip(hi[2:], depths[2:], strict=True))
    fast = discarded(a, hi, median) + rest_error
    fast += sum(abs(v)*((1+u)**n-1) for v, n in zip(hi[:2], depths[:2], strict=True))
    strong = discarded(a, [hi[0]+lo[0], hi[1]+lo[1], *hi[2:]], median) + rest_error
    # TwoProd + TwoSum: exact leading linear term including both residuals.
    # Bound each residual and the five additions/products of the correction.
    rest = sum(map(abs, hi[2:]))
    leading = abs(hi[0])+abs(hi[1])
    corrections = sum(map(abs, lo)) + 4*u*leading
    strong += ((1+u)**6-1)*corrections + u*(rest+rest_error)
    if tail:
        # Evaluate P at t_hi. The strong linear correction recovers
        # a1*t_lo; bound the remaining variation by the derivative of
        # P-a1*t on the slightly enlarged interval.
        scale = F(mid+h)*(1+4*u)/F(h)
        assert 2*u*scale < RADIUS-1
        higher = sum(i*abs(a[i])*RADIUS**(i-1) for i in range(2, len(a)))
        fast += (scale*u+F(1, 2**65)/F(h))*(abs(a[1])+higher)
        strong += scale*(F(1, 2**64)*abs(a[1])+2*u*(higher+abs(a[1]-hi[1])))
        strong += 12*u*u*scale*abs(hi[1])
    assert fast < F(7, 2)*u*floor, (mid, float(fast/u/floor))
    assert strong < u*floor/4, (mid, float(strong/u/floor))
    # Root discrepancy of the unprojected polynomial, from integrating
    # the residual (docs/norm_inv.md). For the median divide by |t|.
    root = F(1, 2**63) if tail else 8*(F(h)/2**64 + (0 if median else F(1, 2**100)))
    # Even the smallest nonzero median coordinate is >= 2^-49. Cover
    # gradual-underflow absolute terms separately from relative rounding.
    root += F(1, 2**900)
    assert fast+root <= F(15, 4)*u*(floor-root)
    assert strong+root <= u*(floor-root)/2


def anchor_proofs(anchors):
    """Partition the independent interval proofs for bounded compiler memory."""
    files = {}
    imports = []
    cases = []
    first = 0
    for last in (32, 52, 68, 80, 90, 99, 129, 159):
        name = f"QuantileAnchorRows{first:03}"
        imports.append(name)
        lines = ["(* Generated by generators/norm_inv.py. *)",
                 "From Coq Require Import Reals ZArith Lia.",
                 "From Interval Require Import Tactic.",
                 "Require Import QuantileAnchors.", ""]
        for i in range(first, last):
            if anchors[i]:
                lines.extend([f"Lemma anchor_{i} : qanchor {i}.",
                              f"Proof. qanchor_start {i}%nat. {anchors[i]}. Qed.", ""])
            proof = f"anchor_{i}" if anchors[i] else "qanchor_median"
            cases.append(f"  destruct i as [|i]; [exact {proof}|].")
        files[MODEL.with_name(name+".v")] = "\n".join(lines)
        first = last
    lines = ["(* Generated by generators/norm_inv.py. *)",
             "From Coq Require Import Lia.",
             "Require Import QuantileAnchors"] + ["  "+name for name in imports]
    lines[-1] += "."
    lines += ["", "Theorem quantile_anchors i : (i < 159)%nat -> qanchor i.",
              "Proof. intro I."] + cases + ["  lia.", "Qed.", ""]
    files[MODEL.with_name("QuantileAnchorTable.v")] = "\n".join(lines)
    return files


def anchor_method(a, mid, tail):
    if mid == 0.5:
        return None
    # Select work only. Coq proves the enclosure and the truncation bound.
    x = sum(v*RADIUS**i for i, v in enumerate(a)) if tail else a[0]
    if x >= 10:
        return "qanchor_mills"
    if x <= 2:
        n, prec = 42, 155
    elif x <= 4:
        n, prec = 75, 165
    elif x <= 6:
        n, prec = 115, 190
    elif x <= 8:
        n, prec = 170, 230
    else:
        n, prec = 235, 290
    return f"qanchor_series {n}%nat {prec}%positive"


def generate():
    # Root bracketing and the derivative floor used by the transfer proof.
    # Adjacent to the median use phi <= 1/2; for the smallest subnormal
    # use Q(39) < phi(39)/39 (Mills' inequality).
    assert density(iv.mpf(0)) < 0.5
    assert density(iv.mpf(6)/5) > 0.125
    assert survival(iv.mpf(6)/5) < 0.125
    assert survival(iv.mpf(1)) > iv.exp(-2+2.0**-48)
    assert density(iv.mpf(39))/39 < iv.mpf(2)**-1074
    assert iv.log(8) > 2+2.0**-48 and 1074*iv.log(2) < 745-2.0**-40
    coq = ["(* Generated by generators/norm_inv.py. Raw binary64 words: mid,",
           "   scale, twelve leading words, two corrections. *)",
           "From Coq Require Import ZArith List.", "Import ListNotations.",
           "Local Open Scope Z_scope.", "Definition quantile_cells : list (list Z) := ["]
    anchors = []
    witnesses = []
    rows = []
    lines = ["// Generated by generators/norm_inv.py; see docs/norm_inv.md.",
             "use super::Cell;", "", "#[rustfmt::skip]",
             "pub(super) static CELLS: [Cell; 159] = ["]
    for mid, h, tail in cells():
        a = coefficients(mid, h, tail)
        check_residual(a, mid, h, tail)
        anchors.append(anchor_method(a, mid, tail))
        witnesses.append("  [" + "; ".join(str(int(v*2**256)) for v in a) + "]")
        p = project(a)
        high = [float(v) for v in p]
        low = [float(v-F(w)) for v, w in zip(p[:2], high[:2])]
        check_evaluation(a, high, low, mid, h, tail)
        rows.append("  [" + "; ".join(str(to_bits(x)) for x in [mid, 1/h, *high, *low]) + "]")
        lines.append(f"    Cell {{ mid: {mid!r}, scale: {1/h!r}, hi: [")
        for i in range(0, len(high), 4):
            lines.append("        " + ", ".join(map(repr, high[i:i+4])) + ",")
        lines.append("    ], lo: [" + ", ".join(map(repr, low)) + "] },")
    return {**anchor_proofs(anchors),
            OUTPUT: "\n".join(lines + ["];", ""]),
            WITNESSES: ("(* Generated by generators/norm_inv.py. Degree-19 coefficients in units of 2^-256. *)\n"
                        "From Coq Require Import ZArith List.\nImport ListNotations.\n"
                        "Local Open Scope Z_scope.\nDefinition quantile_witnesses : list (list Z) := [\n"
                        + ";\n".join(witnesses) + "\n].\n"),
            MODEL: "\n".join(coq) + "\n" + ";\n".join(rows) + "\n].\n"}


if __name__ == "__main__":
    if not __debug__:
        sys.exit("norm_inv requires assertion checks; do not run with -O")
    mp.prec = 512
    iv.prec = 320
    if sys.argv[1:] not in ([], ["--check"]):
        sys.exit("usage: norm_inv.py [--check]")
    for path, result in generate().items():
        if sys.argv[1:]:
            if path.read_text() != result:
                sys.exit(f"stale {path}")
        else:
            path.write_text(result)
