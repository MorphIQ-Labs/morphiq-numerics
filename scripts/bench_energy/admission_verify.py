"""Independent exact-step verification of retained decisive model witnesses.

No native observations are rerun. Residue folds are built separately and the
merge is recursive, unlike the single traversal/iterative merge in preflight.
"""
import argparse
from fractions import Fraction as Q
import json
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
chosen = {2130:("C","pair_C"), 2722:("C","split_C"), 2743:("E","reference_E")}
inputs = {r["case"]:r for line in (HERE/"corpus.jsonl").open()
          if (r:=json.loads(line))["case"] in chosen}
observed = {r["case"]:r for line in (HERE/"observations.jsonl").open()
            if (r:=json.loads(line))["case"] in chosen}
summary = json.loads((HERE/"summary.json").read_text())


def bits(x):
    return struct.pack(">d", x).hex()


def decode(word):
    return Q(struct.unpack(">d",bytes.fromhex(word))[0])


def rn(q):
    return Q(float(q))


def balanced(values):
    if len(values)==1:
        return values[0]
    half=len(values)//2
    return rn(balanced(values[:half])+balanced(values[half:]))


def evaluate(terms):
    partials=[]
    for residue in range(16):
        subtotal=Q(0)
        for term in terms[residue::16]:
            subtotal=rn(subtotal+term)
        partials.append(subtotal)
    return balanced(partials)


checks=[]
for index,(field,comparison) in chosen.items():
    case=inputs[index]
    x,y=list(map(decode,case["x"])),list(map(decode,case["y"]))
    terms=dict(C=[rn(b*b+rn(a*a)) for a,b in zip(x,y)],
               D=[rn(rn(a-b)**2) for a,b in zip(x,y)],
               E=[rn(b*b) for b in y])
    results={name:bits(float(evaluate(values))) for name,values in terms.items()}
    assert results==observed[index]["model"],(index,results,observed[index]["model"])
    cell=next(r for r in summary if r["region"]==case["region"] and
              r["n"]==case["n"] and r["comparison"]==comparison)
    m=observed[index]["errors"][comparison]["model"]["ulp"]
    r=cell["metrics"]["ulp"]["reference"]
    error,reference_max=Q(int(m[0]),int(m[1])),Q(int(r[0]),int(r[1]))
    assert error>reference_max
    checks.append(dict(case=index,region=case["region"],n=case["n"],field=field,
                       comparison=comparison,verified_model_bits=results,
                       model_error_ulp=str(error),reference_corpus_max_ulp=str(reference_max),
                       input=case))
    print(index,comparison,results[field],"model error",float(error),
          "> reference maximum",float(reference_max))
with (HERE/"independent-witness-checks.json").open("x") as file:
    file.write(json.dumps(checks,indent=2)+"\n")
