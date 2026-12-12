"""Freeze native F32 banks from the unchanged accuracy corpus; no timings."""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import struct

from f32_oracle import ROOT, FROZEN_SHA

LAYOUTS = {"split": 0, "pairs": 1, "column-major": 2, "strided": 3}


def prepare(corpus, out, n, rows, layout, population):
    data = corpus.read_bytes()
    assert hashlib.sha256(data).hexdigest() == FROZEN_SHA
    records = [json.loads(line) for line in data.splitlines()]
    region = population if population in ["ordinary", "near", "dynamic", "underflow"] else "ordinary"
    supplemental = n == 257
    if supplemental and (population not in ("ordinary", "near") or layout != "strided" or rows != 3):
        raise ValueError("prefix-v1 is declared only for strided 3x257 ordinary/near")
    source_length = 4096 if supplemental else n
    pool = [c for c in records if c["region"] == region and c["n"] == source_length]
    assert pool and 0 <= rows <= 32 and n <= 4096
    banks = []
    for b in range(8):
        logical = []
        for r in range(rows):
            old = pool[(8*r+b) % len(pool)]
            x, y = old["x"][:n], old["y"][:n]
            if population in ["nan-heavy", "mixed-fallback"] and (population == "nan-heavy" or b == 0):
                assert n
                where = [0, n//2, n-1][(b+r) % 3]
                x[where] = "fff0000000000042"
                y[where] = "7ff8000000001234"
            if population == "overflow-entry":
                assert n == 4096
                x = ["5ff0000000000000"]+["5e30000000000001"]*(n-1)
                y = ["5fefffffffffffff"]+["5e30000000000000"]*(n-1)
            record = dict(source_case=old["case"], x=x, y=y)
            if supplemental:
                record.update(source_length=4096, target_length=257, derivation="prefix-v1")
            logical.append(record)
        banks.append(logical)
    out.mkdir(parents=True, exist_ok=False)
    with (out/"banks.bin").open("xb") as f:
        f.write(b"F32BANK1"+struct.pack("<QQQ", rows, n, LAYOUTS[layout]))
        for bank in banks:
            for row in bank:
                for x, y in zip(row["x"], row["y"]):
                    f.write(struct.pack("<QQ", int(x, 16), int(y, 16)))
    manifest = dict(schema="f32-banks-v1", corpus_sha256=FROZEN_SHA, n=n, rows=rows,
                    layout=layout, population=population, banks=banks,
                    constructors="inside both native call boundaries",
                    packing="none inside timed methods; genuine input representations",
                    sha256=hashlib.sha256((out/"banks.bin").read_bytes()).hexdigest())
    if supplemental:
        manifest["input_derivation"] = dict(
            method="prefix-v1", source_length=4096, target_length=257,
            source_corpus_sha256=FROZEN_SHA,
            generator_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            logical_inputs_sha256=hashlib.sha256(
                json.dumps(banks, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
            status="new supplemental synthetic inputs; not original 257 corpus records",
        )
    with (out/"banks.json").open("x") as f:
        json.dump(manifest, f, separators=(",", ":"))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--corpus", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--length", type=int, required=True)
    p.add_argument("--rows", type=int, default=1)
    p.add_argument("--layout", choices=LAYOUTS, required=True)
    p.add_argument("--population", choices=["ordinary", "near", "dynamic", "underflow",
                                          "nan-heavy", "mixed-fallback", "overflow-entry"], required=True)
    a = p.parse_args()
    if platform.python_version() != (ROOT/".cargo/python-version").read_text().strip():
        p.error("use pinned Python")
    if not a.out.resolve().is_relative_to(ROOT/"target"):
        p.error("artifacts must remain under target/")
    prepare(a.corpus, a.out, a.length, a.rows, a.layout, a.population)


if __name__ == "__main__":
    main()
