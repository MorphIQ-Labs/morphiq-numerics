"""Original-input exact oracle for F32-SR-BOUND-v1; never runs timings.

The old F16 admission runner and its empirical-max decisions are untouched.
This path checks the published piecewise bounds and the specified operation
sequence separately. Reference-relative differences are evidence for review,
not automatic acceptance or the old every-maximum rejection rule.
"""
import argparse
import ctypes as ct
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import platform
import struct

ROOT = Path(__file__).resolve().parents[2]
FROZEN_SHA = "eb3a3b92cfe1f65959a916aa045461e37ea0ee44dfdf152ee57c842aa468165b"
REVISION = "F32-SR-BOUND-v1"
MAX_LENGTH = 2**58 - 256
LAMBDA = Q(1, 2**1075)


def bits(x):
    return struct.pack(">d", x).hex()


def value(word):
    return struct.unpack(">d", bytes.fromhex(word))[0]


def encoded(q):
    return [str(q.numerator), str(q.denominator)]


def display(q):
    try:
        return float(q)
    except OverflowError:
        return "outside binary64 display range"


def rounded(q):
    try:
        return float(q)
    except OverflowError:
        return -math.inf if q < 0 else math.inf


def add(a, b):
    return rounded(Q(a)+Q(b)) if math.isfinite(a) and math.isfinite(b) else a+b


def square(a):
    return rounded(Q(a)**2) if math.isfinite(a) else a*a


def subtract(a, b):
    return rounded(Q(a)-Q(b)) if math.isfinite(a) and math.isfinite(b) else a-b


def height(n):
    if n == 0:
        return 0
    return 1+(n-1).bit_length() if n < 32 else (n+31)//32+5


def gamma(k):
    ku = k*Q(1, 2**53)
    if ku >= 1:
        raise ValueError("gamma outside its proved hypothesis")
    return ku/(1-ku)


def allowance(n, field, target, certified):
    h = height(n) if certified else n
    extra = {"D": 2, "E": 0, "C": 1}[field]
    m = 2*n if field == "C" else n
    depth = h+extra
    amplification = h if field == "C" else max(0, h-1)
    return gamma(depth)*target + m*LAMBDA*(1+gamma(amplification))


def target_ulp(q):
    if q == 0:
        return Q(1, 2**1074)
    q = abs(q)
    e = q.numerator.bit_length()-q.denominator.bit_length()
    if q < Q(2)**e:
        e -= 1
    return Q(2)**max(-1074, e-52)


def tree(terms):
    partials = [0.0]*32
    for i, term in enumerate(terms):
        partials[i % 32] = add(partials[i % 32], term)
    for stride in [1, 2, 4, 8, 16]:
        for i in range(0, 32, 2*stride):
            partials[i] = add(partials[i], partials[i+stride])
    return partials[0]


def ordered(terms, original_pairs):
    if not terms:
        return 0.0
    result = terms[0]
    for term in terms[1:]:
        result = add(result, term)
    if math.isnan(result):
        for pair in original_pairs:
            for original in pair:
                if math.isnan(original):
                    return original
        return value("7ff8000000000000")
    return result


def model(x, y):
    delta = [subtract(a, b) for a, b in zip(x, y)]
    terms = {
        "D": [square(d) for d in delta],
        "E": [square(b) for b in y],
        "C": [add(square(a), square(b)) for a, b in zip(x, y)],
    }
    raw = {k: tree(v) for k, v in terms.items()}
    owners = {
        "D": ordered(terms["D"], zip(x, y)),
        "E": ordered(terms["E"], ((b,) for b in y)),
        "C": ordered(terms["C"], zip(x, y)),
    }
    certified = {k: len(y) <= MAX_LENGTH and math.isfinite(v) for k, v in raw.items()}
    selected = {k: raw[k] if certified[k] else owners[k] for k in raw}
    # Truth comes from original encodings, NOT rounded terms/differences.
    y_finite = all(map(math.isfinite, y))
    both_finite = y_finite and all(map(math.isfinite, x))
    targets = {
        "E": sum((Q(b)**2 for b in y), Q(0)) if y_finite else None,
        "D": sum(((Q(a)-Q(b))**2 for a, b in zip(x, y)), Q(0)) if both_finite else None,
        "C": sum((Q(a)**2+Q(b)**2 for a, b in zip(x, y)), Q(0)) if both_finite else None,
    }
    return raw, owners, certified, selected, targets, delta


def same_raw(a, b):
    # Raw NaN payload propagation is not the public contract. Final payloads
    # are compared by bits after the ordered owner's restoration.
    return (math.isnan(a) and math.isnan(b)) or bits(a) == bits(b)


def error_record(result, target, budget, reference=None):
    error = abs(Q(result)-target)
    row = dict(absolute=encoded(error), relative=encoded(error/abs(target)) if target else None,
               ulp=encoded(error/target_ulp(target)), budget=encoded(budget),
               bound_pass=error <= budget)
    if reference is not None and math.isfinite(reference):
        ref_error = abs(Q(reference)-target)
        row["reference_error"] = encoded(ref_error)
        row["reference_closer"] = ref_error < error
        row["accuracy_review"] = "required" if ref_error < error else "profile-evidence"
    return row


def prepare(corpus, out):
    data = corpus.read_bytes()
    if hashlib.sha256(data).hexdigest() != FROZEN_SHA:
        raise ValueError("frozen corpus hash mismatch")
    cases = [json.loads(line) for line in data.splitlines()]
    assert len(cases) == 3162 and [c["case"] for c in cases] == list(range(3162))
    n = 4096
    cases.append(dict(case=len(cases), region="certificate-boundary", n=n,
        witness="overflow-certified-D-ordered-E",
        x=["5ff0000000000000"]+["5e30000000000001"]*(n-1),
        y=["5fefffffffffffff"]+["5e30000000000000"]*(n-1)))
    y = ["3ff0000000000000"]*16+["3e44000000000000"]*4080
    x = y.copy()
    x[0] = "fff000000000007b"
    cases.append(dict(case=len(cases), region="certificate-boundary", n=n,
        witness="x-snan-certified-E", x=x, y=y))
    out.mkdir(parents=True, exist_ok=True)
    with (out/"cases.jsonl").open("x") as records, (out/"input.txt").open("x") as transport:
        for c in cases:
            records.write(json.dumps(c, separators=(",", ":"))+"\n")
            words = [str(c["case"]), str(c["n"])]
            words.extend(w for pair in zip(c["x"], c["y"]) for w in pair)
            transport.write(" ".join(words)+"\n")
    manifest = dict(revision=REVISION, frozen_sha256=FROZEN_SHA, frozen_cases=3162,
                    cases=len(cases), additional_witnesses=2,
                    files={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                           for p in [out/"cases.jsonl", out/"input.txt"]})
    with (out/"manifest.json").open("x") as f:
        json.dump(manifest, f, indent=2)


MXCSR_CONTROL_MASK = 0xffc0
MXCSR_REQUIRED = 0x1f80  # round-to-nearest, all exceptions masked, FTZ/DAZ off


class NativeReferences:
    def __init__(self, runtime_path, fenv):
        runtime = json.loads(runtime_path.read_text())
        assert runtime["source_pin"] == "66d8c04a4bf3ca06164204c765e59f0339307634"
        library = Path(runtime["library"])
        assert hashlib.sha256(library.read_bytes()).hexdigest() == runtime["sha256"]
        self.backend = runtime.get("backend", "VORTEXM4")
        if self.backend not in ADMITTED_BACKENDS:
            raise ValueError("no admitted reference graph for backend "+self.backend)
        self.lib = ct.CDLL(str(library))
        p = ct.POINTER(ct.c_double)
        self.lib.cblas_ddot.argtypes = [ct.c_int, p, ct.c_int, p, ct.c_int]
        self.lib.cblas_ddot.restype = ct.c_double
        self.lib.cblas_zdotc_sub.argtypes = [ct.c_int, ct.c_void_p, ct.c_int,
                                            ct.c_void_p, ct.c_int, ct.c_void_p]
        self.lib.cblas_zdotc_sub.restype = None
        self.lib.openblas_get_corename.restype = ct.c_char_p
        self.lib.openblas_get_num_threads.restype = ct.c_int
        assert self.lib.openblas_get_corename() == self.backend.encode()
        assert self.lib.openblas_get_num_threads() == 1
        self.env = ct.CDLL(str(fenv.resolve()))
        if platform.machine() == "x86_64":
            self.env.admission_mxcsr.restype = ct.c_uint32
            assert self.env.admission_mxcsr() & MXCSR_CONTROL_MASK == MXCSR_REQUIRED
        else:
            self.env.admission_fpcr.restype = ct.c_uint64
            assert self.env.admission_fpcr() == 0
        self.runtime = runtime

    @staticmethod
    def array(values, stride=1):
        data = [0.0]*max(1, len(values)*stride)
        for i, v in enumerate(values):
            data[i*stride] = v
        return (ct.c_double*len(data))(*data)

    def dot(self, values, stride=1):
        data = self.array(values, stride)
        return self.lib.cblas_ddot(len(values), data, stride, data, stride)

    def observe(self, x, y, delta):
        flat = [v for pair in zip(x, y) for v in pair]
        data = self.array(flat)
        z = (ct.c_double*2)()
        self.lib.cblas_zdotc_sub(len(x), data, 1, data, 1, z)
        return dict(flat_C=self.dot(flat), split_C=add(self.dot(x), self.dot(y)),
                    strided_C=add(self.dot(x, 2), self.dot(y, 3)),
                    conjugate_C=z[0], D=self.dot(delta), E=self.dot(y),
                    strided_E=self.dot(y, 3))


COMPARISONS = {"flat_C": "C", "split_C": "C", "strided_C": "C",
               "conjugate_C": "C", "D": "D", "E": "E", "strided_E": "E"}


def skylakex_unit(m):
    """OpenBLAS 66d8c04a SKYLAKEX ddot, unit stride (kernel/ddot_k.o, clang -O2
    -march=skylake-avx512): 32 FMA lanes over m//32 blocks, a 512->256 fold, an
    optional 16-wide FMA step, ((a0+a1)+a2)+a3, a 128-bit fold, hadd, then a
    serial FMA tail over m mod 16. Below 16 only the serial FMA tail runs."""
    if m < 16:
        return m
    blocks, sixteen, tail = m//32, int(m % 32 >= 16), m % 16
    return blocks+(1 if blocks else 0)+sixteen+5+tail


def haswell_unit(m):
    """OpenBLAS 66d8c04a ZEN ddot, unit stride (ddot_microk_haswell-2.c): 16 FMA
    lanes over m//16 blocks, a 128-bit fold per accumulator, two pair merges, a
    final merge and hadd, then the serial tail over m mod 16. ZEN builds its C
    with -mavx2 only, so its tails round product and sum separately; a
    product added onto +0 is exact, so the depths equal the fused case."""
    return m if m < 16 else m//16+4+m % 16


def skylakex_strided(m):
    """The same ddot at a nonunit stride: separately rounded products, pair sums
    m1+m3 and m2+m4 into two accumulators per four elements (the first
    block's addition onto +0 is exact), a serial FMA tail into the first, then
    one final addition (exact when the second is still +0, below four)."""
    return m if m < 4 else m//4+m % 4+2


def skylakex_conjugate(n):
    """Real part of zdotc (HASWELL microkernel, shared by SKYLAKEX): 16 FMA lanes
    per 8-complex block, two merge levels, a 128-bit fold, a serial FMA tail
    per output component, then re+im; real+0*imag is exact when imag is finite."""
    return n+1 if n < 8 else n//8+4+n % 8


# x86 cores whose graphs f32_x86_reference.py has replayed bit for bit on
# their native hosts. Both use the same ddot.c/zdot.c code and HASWELL zdot
# microkernel; the unit-stride ddot microkernel and remainder fusion differ,
# the latter without changing any depth.
X86_UNIT = {"SKYLAKEX": skylakex_unit, "ZEN": haswell_unit}
ADMITTED_BACKENDS = ("VORTEXM4", *X86_UNIT)


def reference_depths(name, n, backend="VORTEXM4"):
    if backend in X86_UNIT:
        unit = X86_UNIT[backend]
        if name == "D":
            return unit(n), 2, n
        if name == "flat_C":
            return unit(2*n), 0, 2*n
        if name == "split_C":
            return unit(n)+1, 0, 2*n
        if name == "strided_C":
            return skylakex_strided(n)+1, 0, 2*n
        if name == "conjugate_C":
            return skylakex_conjugate(n), 0, 2*n
        if name in ("E", "strided_E"):
            return (skylakex_strided(n) if name == "strided_E" else unit(n)), 0, n
        raise ValueError("unknown reference expression")
    if backend != "VORTEXM4":
        raise ValueError("no admitted reference graph for backend "+backend)

    def hd(m):
        return m if m < 32 else 2*(m//32)+4+m % 32
    if name == "D":
        h, extra, m = hd(n), 2, n
    elif name == "flat_C":
        h, extra, m = hd(2*n), 0, 2*n
    elif name == "split_C":
        h, extra, m = hd(n)+1, 0, 2*n
    elif name == "strided_C":
        h, extra, m = n+1, 0, 2*n
    elif name == "conjugate_C":
        h, extra, m = (2*n if n < 8 else 2*(n//8)+3+2*(n % 8)), 0, 2*n
    else:
        h, extra, m = (n if name == "strided_E" else hd(n)), 0, n
    return h, extra, m


def reference_budget(name, n, target, backend="VORTEXM4"):
    h, extra, m = reference_depths(name, n, backend)
    return gamma(h+extra)*target+m*LAMBDA*(1+gamma(max(0, h-1)))


def check(inputs, observations, out, native, implementation_revision=REVISION):
    manifest = json.loads((inputs/"manifest.json").read_text())
    assert manifest["revision"] == REVISION and manifest["frozen_sha256"] == FROZEN_SHA
    for name, expected in manifest["files"].items():
        assert hashlib.sha256((inputs/name).read_bytes()).hexdigest() == expected
    rows = {}
    for line in observations.read_text().splitlines():
        if line.startswith("#"):
            continue
        w = line.split()
        assert len(w) == 13 and int(w[0]) not in rows
        rows[int(w[0])] = (int(w[1]), list(map(value, w[2:])))
    assert set(rows) == set(range(manifest["cases"]))
    out.mkdir(parents=True, exist_ok=True)
    failures, profiles, coverage = [], {}, {}
    closer_count = 0
    with (out/"checks.jsonl").open("x") as checked, (out/"reference-closer.jsonl").open("x") as closer:
        for line in (inputs/"cases.jsonl").open():
            c = json.loads(line)
            x, y = list(map(value, c["x"])), list(map(value, c["y"]))
            n, a = rows[c["case"]]
            assert n == c["n"] == len(x) == len(y)
            raw, owners, flags, selected, targets, delta = model(x, y)
            actual_raw = dict(zip(["D", "E", "C"], a[:3]))
            actual = dict(D=a[3], E=a[4], C=a[5])
            actual_owners = dict(zip(["D", "E", "C"], a[8:]))
            bad = []
            for field in raw:
                if not same_raw(actual_raw[field], raw[field]):
                    bad.append(field+"-raw-sequence")
                if bits(actual[field]) != bits(selected[field]):
                    bad.append(field+"-selection-bits")
                if bits(actual_owners[field]) != bits(owners[field]):
                    bad.append(field+"-ordered-owner-bits")
            if not (bits(a[5]) == bits(a[6]) == bits(a[7])):
                bad.append("C-layout-bits")
            errors = {}
            for field, target in targets.items():
                key = f"{c['region']}/{field}/{'fast' if flags[field] else 'ordered'}"
                coverage[key] = coverage.get(key, 0)+1
                if target is None or not math.isfinite(actual[field]):
                    errors[field] = dict(status="outside-finite-quantitative-hypotheses")
                    continue
                budget = allowance(n, field, target, flags[field])
                errors[field] = error_record(actual[field], target, budget)
                if not errors[field]["bound_pass"]:
                    bad.append(field+"-bound")
            refs = native.observe(x, y, delta)
            ref_records = {}
            for name, field in COMPARISONS.items():
                t, av, rv = targets[field], actual[field], refs[name]
                if t is None or not math.isfinite(av) or not math.isfinite(rv):
                    ref_records[name] = dict(status="outside-common-finite-hypotheses")
                    continue
                rb = reference_budget(name, n, t, native.backend)
                re = abs(Q(rv)-t)
                if re > rb:
                    bad.append(name+"-reference-bound")
                ae = abs(Q(av)-t)
                ref_records[name] = dict(reference_error=encoded(re), reference_budget=encoded(rb),
                    reference_bound_pass=re <= rb, reference_closer=re < ae,
                    candidate_region="fast" if flags[field] else "ordered")
                if re < ae:
                    closer_count += 1
                    closer.write(json.dumps(dict(case=c["case"], region=c["region"], n=n,
                        comparison=name, actual=bits(av), reference=bits(rv),
                        error=encoded(ae), reference_error=encoded(re),
                        certified=flags[field], acceptance="explicit-review-required"))+"\n")
                key = f"{c['region']}/{n}/{name}/{'fast' if flags[field] else 'ordered'}"
                profile = profiles.setdefault(key, dict(count=0, candidate={}, reference={}))
                profile["count"] += 1
                for side, error in [("candidate", ae), ("reference", re)]:
                    metrics = dict(absolute=error, ulp=error/target_ulp(t))
                    if t:
                        metrics["relative"] = error/abs(t)
                    for metric, e in metrics.items():
                        old = profile[side].get(metric)
                        if old is None or e > Q(*map(int, old["exact"])):
                            profile[side][metric] = dict(exact=encoded(e), display=display(e), case=c["case"])
            row = dict(case=c["case"], region=c["region"], n=n, certified=flags,
                       actual={k: bits(v) for k, v in actual.items()}, errors=errors,
                       references={k: bits(v) for k, v in refs.items()},
                       reference_errors=ref_records, failures=bad)
            checked.write(json.dumps(row)+"\n")
            failures.extend(dict(case=c["case"], reason=reason) for reason in bad)
    summary = dict(revision=REVISION, implementation_revision=implementation_revision,
                   policy="piecewise-proved-bound-and-explicit-regression-review",
                   cases=manifest["cases"], hard_checks_pass=not failures, failures=failures,
                   reference_closer_count=closer_count, accuracy_review="pending",
                   qualified=False, coverage=coverage, profiles=profiles,
                   input_manifest=manifest, observations_sha256=hashlib.sha256(observations.read_bytes()).hexdigest(),
                   reference_runtime=native.runtime)
    with (out/"summary.json").open("x") as f:
        json.dump(summary, f, indent=2)
    print(json.dumps({k: summary[k] for k in ["revision", "implementation_revision", "cases", "hard_checks_pass",
                                             "reference_closer_count", "accuracy_review", "qualified"]}))
    if failures:
        raise SystemExit(1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("prepare")
    p.add_argument("--corpus", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p = sub.add_parser("check")
    p.add_argument("--inputs", type=Path, required=True)
    p.add_argument("--observations", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--reference-runtime", type=Path, required=True)
    p.add_argument("--fenv", type=Path, required=True)
    p.add_argument("--implementation-revision", default=REVISION)
    args = parser.parse_args()
    if platform.python_version() != (ROOT/".cargo/python-version").read_text().strip():
        parser.error("use the exact pinned Python")
    if not args.out.resolve().is_relative_to(ROOT/"target"):
        parser.error("new artifacts must remain under this checkout's target/")
    if args.command == "prepare":
        prepare(args.corpus, args.out)
    else:
        check(args.inputs, args.observations, args.out,
              NativeReferences(args.reference_runtime, args.fenv), args.implementation_revision)


if __name__ == "__main__":
    main()
