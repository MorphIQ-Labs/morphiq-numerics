"""Untimed broader F16-CFMA-v1 model feasibility, using frozen exact inputs."""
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
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--work-dir", type=Path, required=True)
args = parser.parse_args()
HERE = args.work_dir.resolve()
if not HERE.is_relative_to(ROOT / "target"):
    parser.error("--work-dir must be under this checkout's target/")
if platform.python_version() != (ROOT / ".cargo/python-version").read_text().strip():
    parser.error("use the exact interpreter in .cargo/python-version")
manifest = json.loads((HERE / "corpus-manifest.json").read_text())
assert manifest["sha256"] == "eb3a3b92cfe1f65959a916aa045461e37ea0ee44dfdf152ee57c842aa468165b"
assert hashlib.sha256((HERE / "corpus.jsonl").read_bytes()).hexdigest() == manifest["sha256"]
runtime = json.loads((HERE / "recovery-manifest.json").read_text())
assert runtime["source_pin"] == "66d8c04a4bf3ca06164204c765e59f0339307634"
assert runtime["openblas_get_corename"] == "VORTEXM4"
library = Path(runtime["library"])
assert hashlib.sha256(library.read_bytes()).hexdigest() == runtime["sha256"]
lib = ct.CDLL(str(library))
P = ct.POINTER(ct.c_double)
lib.cblas_ddot.argtypes = [ct.c_int, P, ct.c_int, P, ct.c_int]
lib.cblas_ddot.restype = ct.c_double
lib.cblas_zdotc_sub.argtypes = [ct.c_int, ct.c_void_p, ct.c_int,
                               ct.c_void_p, ct.c_int, ct.c_void_p]
lib.cblas_zdotc_sub.restype = None
lib.openblas_get_corename.argtypes = []
lib.openblas_get_corename.restype = ct.c_char_p
lib.openblas_get_num_threads.argtypes = []
lib.openblas_get_num_threads.restype = ct.c_int
assert lib.openblas_get_corename() == b"VORTEXM4"
assert lib.openblas_get_num_threads() == 1
env = ct.CDLL(str((HERE / "reconstructed-singleton/fenv.dylib").resolve()))
env.admission_fpcr.restype = ct.c_uint64
env.admission_fpcr.argtypes = []
assert env.admission_fpcr() == 0


def bits(x):
    return struct.pack(">d", x).hex()


def value(word):
    return struct.unpack(">d", bytes.fromhex(word))[0]


def encoded(q):
    return [str(q.numerator), str(q.denominator)]


def rounded(q):
    try:
        return float(q)
    except OverflowError:
        return math.inf if q >= 0 else -math.inf


def array(values, stride=1):
    storage = [0.0] * max(1, len(values)*stride)
    for i, v in enumerate(values):
        storage[i*stride] = v
    return (ct.c_double * len(storage))(*storage)


def dot(values, stride=1):
    data = array(values, stride)
    return lib.cblas_ddot(len(values), data, stride, data, stride)


def references(x, y, delta):
    flat = [v for pair in zip(x, y) for v in pair]
    data = array(flat)
    result = (ct.c_double * 2)()
    lib.cblas_zdotc_sub(len(x), data, 1, data, 1, result)
    return {
        "flat_C": dot(flat),
        "split_C": dot(x)+dot(y),
        "strided_split_C": dot(x, 2)+dot(y, 3),
        "conjugate_C": result[0],
        "conjugate_imaginary": result[1],
        "distance_D": dot(delta),
        "reference_E": dot(y),
        "strided_reference_E": dot(y, 3),
    }


def merge(partials):
    values = list(partials)
    for stride in [1, 2, 4, 8]:
        for i in range(0, 16, 2*stride):
            values[i] = values[i] + values[i+stride]
    return values[0]


def model_and_targets(x, y):
    c, d, e = ([0.0]*16 for _ in range(3))
    truth = dict(C=Q(0), D=Q(0), E=Q(0))
    delta = []
    for i, (a, b) in enumerate(zip(x, y)):
        qa, qb = Q(a), Q(b)
        qa2, qb2 = qa*qa, qb*qb
        difference = rounded(qa-qb)
        delta.append(difference)
        a2, b2 = rounded(qa2), rounded(qb2)
        ct = rounded(qb2+Q(a2)) if math.isfinite(a2) else math.inf
        dt = rounded(Q(difference)**2) if math.isfinite(difference) else math.inf
        residue = i % 16
        c[residue] = c[residue] + ct
        d[residue] = d[residue] + dt
        e[residue] = e[residue] + b2
        truth["C"] += qa2+qb2
        truth["D"] += (qa-qb)**2
        truth["E"] += qb2
    return dict(C=merge(c), D=merge(d), E=merge(e)), truth, delta


comparisons = {
    "pair_C": ("C", "flat_C"),
    "split_C": ("C", "split_C"),
    "strided_split_C": ("C", "strided_split_C"),
    "conjugate_C_additional": ("C", "conjugate_C"),
    "distance_D": ("D", "distance_D"),
    "reference_E": ("E", "reference_E"),
    "strided_reference_E": ("E", "strided_reference_E"),
}
assert model_and_targets([3.0], [4.0])[0] == dict(C=25.0, D=1.0, E=16.0)
assert model_and_targets([1.0]*17, [2.0]*17)[0] == dict(C=85.0, D=17.0, E=68.0)
assert bits(model_and_targets([2.0**-100], [1.5+2.0**-26])[0]["C"]) == "4002000006000001"
cells = {}
classification_failures = []
closer_count = 0
with (HERE / "observations.jsonl").open("x") as output, \
        (HERE / "reference-closer.jsonl").open("x") as closer:
    for line in (HERE / "corpus.jsonl").open():
        case = json.loads(line)
        x, y = list(map(value, case["x"])), list(map(value, case["y"]))
        if not all(map(math.isfinite, x+y)):
            output.write(json.dumps(dict(case=case["case"], region=case["region"],
                witness=case.get("witness"), status="nonfinite-strong-boundary-input-frozen",
                note="Model-only boundary input; no production fallback was exercised"))+"\n")
            continue
        model, targets, delta = model_and_targets(x, y)
        refs = references(x, y, delta)
        row = dict(case=case["case"], region=case["region"], n=case["n"],
                   model={k:bits(v) for k,v in model.items()},
                   reference={k:bits(v) for k,v in refs.items()},
                   target={k:encoded(v) for k,v in targets.items()}, errors={})
        for name, (field, reference) in comparisons.items():
            key = (case["region"], case["n"], name)
            cell = cells.setdefault(key, dict(cases=0, comparable=0,
                model={m:[None,None] for m in ["absolute","relative","ulp"]},
                reference={m:[None,None] for m in ["absolute","relative","ulp"]}))
            cell["cases"] += 1
            a, b = model[field], refs[reference]
            if not math.isfinite(a) or not math.isfinite(b):
                row["errors"][name] = dict(status="nonfinite-result", model=bits(a), reference=bits(b))
                if case["region"] != "witness":
                    classification_failures.append(dict(case=case["case"], comparison=name,
                        model=bits(a), reference=bits(b), reason="unexpected nonfinite required-cell result"))
                continue
            t = targets[field]
            round_t = rounded(t)
            if not math.isfinite(round_t):
                row["errors"][name] = dict(status="exact-target-outside-binary64-finite-range")
                continue
            cell["comparable"] += 1
            spacing = Q(math.ulp(round_t))
            measures = {}
            for side, result in [("model",a),("reference",b)]:
                error = abs(Q(result)-t)
                measures[side] = dict(absolute=error, relative=error/t if t else None, ulp=error/spacing)
                for metric, measurement in measures[side].items():
                    if measurement is None:
                        continue
                    maximum = cell[side][metric][0]
                    if maximum is None or measurement > maximum:
                        cell[side][metric] = [measurement, case["case"]]
            if t == 0 and bits(a) != "0000000000000000":
                classification_failures.append(dict(case=case["case"], comparison=name,
                    model=bits(a), reason="zero target did not produce positive zero"))
            if measures["reference"]["absolute"] < measures["model"]["absolute"]:
                closer.write(json.dumps(dict(case=case["case"], comparison=name,
                    model_error=encoded(measures["model"]["absolute"]),
                    reference_error=encoded(measures["reference"]["absolute"])))+"\n")
                closer_count += 1
            row["errors"][name] = {
                side:{m:encoded(v) if v is not None else None for m,v in metrics.items()}
                for side,metrics in measures.items()}
        output.write(json.dumps(row)+"\n")
        output.flush()
        if case["case"] % 200 == 0:
            print("observed case",case["case"],case["region"],case["n"],flush=True)

summary, failures = [], []
for (region,n,name),cell in cells.items():
    row = dict(region=region,n=n,comparison=name,cases=cell["cases"],
               comparable=cell["comparable"], metrics={})
    for metric in ["absolute","relative","ulp"]:
        m,r = cell["model"][metric],cell["reference"][metric]
        result = dict(model=encoded(m[0]) if m[0] is not None else None,
                      reference=encoded(r[0]) if r[0] is not None else None,
                      model_case=m[1],reference_case=r[1],
                      model_display=float(m[0]) if m[0] is not None else None,
                      reference_display=float(r[0]) if r[0] is not None else None,
                      passed=m[0] <= r[0] if m[0] is not None and r[0] is not None else None)
        row["metrics"][metric] = result
        if result["passed"] is False and region != "witness":
            failures.append(dict(region=region,n=n,comparison=name,metric=metric,**result))
    summary.append(row)
for filename,data in [("summary.json",summary),("failures.json",failures),
                      ("classification-failures.json",classification_failures)]:
    with (HERE / filename).open("x") as file:
        file.write(json.dumps(data,indent=2)+"\n")
print("Completed cells:",len(summary),"; failing metric cells:",len(failures),
      "; classifications:",len(classification_failures),"; reference-closer records:",closer_count)
required_failures=[f for f in failures if f["comparison"]!="conjugate_C_additional"]
print("Required (non-additional) failing metric cells:",len(required_failures))
print("FEASIBILITY:",not required_failures and not classification_failures)
raise SystemExit(1 if required_failures or classification_failures else 0)
