"""Admit an x86 OpenBLAS core's self-dot graphs before any x86 comparison.

Replays the disassembled operation sequences of the pinned single-threaded
build (66d8c04a; kernel/ddot_k.o, kernel/zdotc_k.o) for the core the build
selected natively with IEEE binary64 `+`, `*` and `math.fma` in this
process, whose MXCSR is checked for round-to-nearest without FTZ/DAZ. Every
replayed result must equal the loaded library's bits, and every replayed
rounding-path depth must equal the closed forms used for comparison budgets in
f32_oracle.py. Never runs timings.
"""
import argparse
import ctypes as ct
import hashlib
import json
import math
from pathlib import Path
import platform

import f32_oracle as oracle
from f32_run import ROOT, require_pinned_python


class V:
    """A binary64 value and the longest rounding path from any product to it.
    `paths` is False for an exact constant zero that carries no product."""
    __slots__ = ("v", "d", "paths")

    def __init__(self, v, d=0, paths=False):
        self.v, self.d, self.paths = v, d, paths


ZERO = V(0.0)


def add(a, b):
    if not a.paths:  # 0 + b and a + 0 are exact here: no rounding node
        return V(a.v+b.v, b.d, b.paths)
    if not b.paths:
        return V(a.v+b.v, a.d, True)
    return V(a.v+b.v, max(a.d, b.d)+1, True)


def mul(a, b):
    return V(a*b, 1, True)


def ieee_fma(a, b, c):
    """math.fma, with IEEE default results where it raises instead."""
    try:
        return math.fma(a, b, c)
    except OverflowError:  # finite operands, rounded result overflows
        return math.inf if oracle.Q(a)*oracle.Q(b)+oracle.Q(c) > 0 else -math.inf
    except ValueError:  # invalid: inf*0 or inf-inf
        return math.nan


def fma(a, b, c):
    return V(ieee_fma(a, b, c.v), max(1, c.d+1) if c.paths else 1, True)


# The C remainder loops (`acc += x*y`) are fused only where the core's compile
# flags enable FMA: SKYLAKEX builds with -march=skylake-avx512, ZEN with only
# -mavx2, so its remainders round the product and the addition separately.
# The inline-assembly microkernels use FMA on both.
FUSED_TAIL = {"SKYLAKEX": True, "ZEN": False}
TAIL = {"fused": True}


def tail(a, b, acc):
    return fma(a, b, acc) if TAIL["fused"] else add(acc, mul(a, b))


def ddot_unit(v):
    m = len(v)
    n1 = m & ~15
    dot = ZERO
    if n1:
        n32 = n1 & ~31
        lanes = [ZERO]*32  # four zmm accumulators of eight lanes
        for i in range(0, n32, 32):
            lanes = [fma(v[i+j], v[i+j], lanes[j]) for j in range(32)]
        if n32:  # vextractf64x4 + vaddpd: low half plus high half
            acc = [[add(lanes[8*k+l], lanes[8*k+4+l]) for l in range(4)] for k in range(4)]
        else:
            acc = [[ZERO]*4 for _ in range(4)]
        for i in range(n32, n1, 16):
            acc = [[fma(v[i+4*k+l], v[i+4*k+l], acc[k][l]) for l in range(4)] for k in range(4)]
        s = [add(add(add(acc[1][l], acc[0][l]), acc[2][l]), acc[3][l]) for l in range(4)]
        half = [add(s[0], s[2]), add(s[1], s[3])]  # vextractf128 + vaddpd
        dot = add(half[0], half[1])  # vhaddpd; overwrites the zero result
    for i in range(n1, m):
        dot = tail(v[i], v[i], dot)
    return dot


def ddot_unit_haswell(v):
    m = len(v)
    n1 = m & ~15
    dot = ZERO
    if n1:
        acc = [[ZERO]*4 for _ in range(4)]  # ymm4..ymm7
        for i in range(0, n1, 16):
            acc = [[fma(v[i+4*k+l], v[i+4*k+l], acc[k][l]) for l in range(4)] for k in range(4)]
        # vextractf128 + vaddpd per accumulator: [low half + high half]
        folded = [[add(acc[k][l], acc[k][l+2]) for l in range(2)] for k in range(4)]
        a = [add(folded[0][l], folded[1][l]) for l in range(2)]
        b = [add(folded[2][l], folded[3][l]) for l in range(2)]
        c = [add(a[l], b[l]) for l in range(2)]
        dot = add(c[0], c[1])  # vhaddpd, stored over the zero result
    for i in range(n1, m):
        dot = tail(v[i], v[i], dot)
    return dot


UNIT = {"SKYLAKEX": ddot_unit, "ZEN": ddot_unit_haswell}


def ddot_strided(v):
    m = len(v)
    n1 = m & ~3
    temp1 = temp2 = ZERO
    for i in range(0, n1, 4):
        m1, m2, m3, m4 = (mul(v[i+k], v[i+k]) for k in range(4))
        temp1 = add(temp1, add(m1, m3))
        temp2 = add(temp2, add(m2, m4))
    for i in range(n1, m):
        temp1 = tail(v[i], v[i], temp1)
    return add(temp2, temp1)


def zdotc_real(pairs):
    """Real part of the conjugate self-dot, including real + 0*imag."""
    n = len(pairs)
    n1 = n & ~7
    dot = [ZERO]*4  # re*re, im*im, re*im, im*re
    if n1:
        main = [[ZERO]*4 for _ in range(4)]   # ymm0..3: [re,im,re,im] squares
        cross = [[ZERO]*4 for _ in range(4)]  # ymm4..7: [re*im, im*re, ...]
        for i in range(0, n1, 8):
            for k in range(4):
                for l in range(4):
                    re, im = pairs[i+2*k+l//2]
                    a, b = (re, re) if l % 2 == 0 else (im, im)
                    main[k][l] = fma(a, b, main[k][l])
                    a, b = (re, im) if l % 2 == 0 else (im, re)
                    cross[k][l] = fma(a, b, cross[k][l])

        def merge(acc):
            low = [add(acc[1][l], acc[0][l]) for l in range(4)]
            high = [add(acc[3][l], acc[2][l]) for l in range(4)]
            s = [add(high[l], low[l]) for l in range(4)]
            return [add(s[2], s[0]), add(s[3], s[1])]
        dot[0], dot[1] = merge(main)
        dot[2], dot[3] = merge(cross)
    for i in range(n1, n):
        re, im = pairs[i]
        dot = [tail(re, re, dot[0]), tail(im, im, dot[1]), tail(re, im, dot[2]), tail(im, re, dot[3])]
    real = add(dot[1], dot[0])
    imaginary = dot[2].v-dot[3].v
    return V(0.0*imaginary+real.v, real.d, real.paths)


class Library:
    def __init__(self, runtime_path, fenv):
        runtime = json.loads(runtime_path.read_text())
        assert runtime["source_pin"] == "66d8c04a4bf3ca06164204c765e59f0339307634"
        assert runtime["backend"] in UNIT, "no replay graph for this core"
        self.backend = runtime["backend"]
        TAIL["fused"] = FUSED_TAIL[self.backend]
        path = Path(runtime["library"])
        assert hashlib.sha256(path.read_bytes()).hexdigest() == runtime["sha256"]
        self.lib = ct.CDLL(str(path))
        p = ct.POINTER(ct.c_double)
        self.lib.cblas_ddot.argtypes = [ct.c_int, p, ct.c_int, p, ct.c_int]
        self.lib.cblas_ddot.restype = ct.c_double
        self.lib.cblas_zdotc_sub.argtypes = [ct.c_int, ct.c_void_p, ct.c_int,
                                            ct.c_void_p, ct.c_int, ct.c_void_p]
        self.lib.openblas_get_corename.restype = ct.c_char_p
        self.lib.openblas_get_num_threads.restype = ct.c_int
        assert self.lib.openblas_get_corename() == self.backend.encode()
        assert self.lib.openblas_get_num_threads() == 1
        env = ct.CDLL(str(fenv.resolve()))
        env.admission_mxcsr.restype = ct.c_uint32
        assert env.admission_mxcsr() & oracle.MXCSR_CONTROL_MASK == oracle.MXCSR_REQUIRED
        self.runtime = runtime

    def dot(self, values, stride):
        data = (ct.c_double*max(1, len(values)*stride))()
        for i, v in enumerate(values):
            data[i*stride] = v
        return self.lib.cblas_ddot(len(values), data, stride, data, stride)

    def zdotc(self, pairs):
        data = (ct.c_double*max(2, 2*len(pairs)))(*[v for p in pairs for v in p])
        z = (ct.c_double*2)()
        self.lib.cblas_zdotc_sub(len(pairs), data, 1, data, 1, z)
        return z[0]


STRIDES = (2, 3, 7, 8, 9, 32)  # pair/strided components and column-major rows


def check_vector(library, values, record):
    n = len(values)
    unit = UNIT[library.backend](values)
    expected = [("unit", unit, library.dot(values, 1), oracle.X86_UNIT[library.backend](n))]
    strided = ddot_strided(values)
    for stride in STRIDES:
        expected.append((f"stride{stride}", strided, library.dot(values, stride),
                         oracle.skylakex_strided(n)))
    for name, model, actual, depth in expected:
        record(name, n, model, actual, depth)


def main():
    require_pinned_python()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--inputs", type=Path, required=True, help="f32_oracle.py prepare output")
    p.add_argument("--reference-runtime", type=Path, required=True)
    p.add_argument("--fenv", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    if platform.machine() != "x86_64":
        p.error("x86 reference graphs are admitted on their native x86-64 host only")
    out = args.out.resolve()
    if not out.is_relative_to(ROOT/"target"):
        p.error("new artifacts must remain under target/")
    out.mkdir(parents=True, exist_ok=False)
    library = Library(args.reference_runtime, args.fenv)
    counts, mismatches = {}, []

    def record(name, n, model, actual, depth):
        key = name
        counts[key] = counts.get(key, 0)+1
        same = oracle.bits(model.v) == oracle.bits(actual) or (math.isnan(model.v) and math.isnan(actual))
        if not same or (model.paths and model.d != depth):
            mismatches.append(dict(expression=name, n=n, model=oracle.bits(model.v),
                                   library=oracle.bits(actual), model_depth=model.d, formula=depth))

    # Closed forms against the replayed graph over every length up to 600 and
    # the matrix lengths, with generic finite values (depth is value-free).
    for n in list(range(0, 601))+[4095, 4096, 4097, 8191, 8192]:
        values = [1.0+i/1024 for i in range(n)]
        if n:
            for name, model, depth in [("unit", UNIT[library.backend](values),
                                        oracle.X86_UNIT[library.backend](n)),
                                       ("strided", ddot_strided(values), oracle.skylakex_strided(n)),
                                       ("conjugate", zdotc_real(list(zip(values, values))),
                                        oracle.skylakex_conjugate(n))]:
                if model.d != depth:
                    mismatches.append(dict(expression=name, n=n, model_depth=model.d, formula=depth,
                                           kind="closed-form"))
    for line in (args.inputs/"cases.jsonl").open():
        case = json.loads(line)
        x, y = list(map(oracle.value, case["x"])), list(map(oracle.value, case["y"]))
        delta = [a-b for a, b in zip(x, y)]
        for values in (x, y, delta, [v for pair in zip(x, y) for v in pair]):
            check_vector(library, values, record)
        pairs = list(zip(x, y))
        record("conjugate", len(pairs), zdotc_real(pairs), library.zdotc(pairs),
               oracle.skylakex_conjugate(len(pairs)))
    summary = dict(schema="f32-x86-reference-admission-v1", backend=library.backend,
                   fused_remainders=TAIL["fused"],
                   reference_runtime=library.runtime, inputs_manifest=json.loads(
                       (args.inputs/"manifest.json").read_text()),
                   checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   comparisons=counts, mismatches=mismatches, admitted=not mismatches)
    (out/"summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps(dict(comparisons=sum(counts.values()), by_expression=counts,
                          mismatches=len(mismatches), admitted=not mismatches)))
    if mismatches:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
