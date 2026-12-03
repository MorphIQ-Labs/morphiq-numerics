"""Reproduce the frozen F16-CFMA-v1 admission inputs; never run timings."""
import argparse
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
HERE.mkdir(parents=True, exist_ok=True)
MASK = (1 << 64) - 1
state = 0x0378_0016_2027_0002


def word():
    global state
    state ^= (state << 13) & MASK
    state &= MASK
    state ^= state >> 7
    state &= MASK
    state ^= (state << 17) & MASK
    state &= MASK
    return state


def value(exponent=None):
    w = word()
    biased = 1022 + ((w >> 52) & 1) if exponent is None else 1023 + exponent
    encoding = (w & (1 << 63)) | (biased << 52) | (w & ((1 << 52)-1))
    return struct.unpack(">d", encoding.to_bytes(8, "big"))[0]


def bits(x):
    return struct.pack(">d", x).hex()


def number(encoding):
    return struct.unpack(">d", bytes.fromhex(encoding))[0]


inventory = {}
count = 0
with (HERE / "corpus.jsonl").open("x") as output:
    def emit(region, bank, x, y, **extra):
        global count
        assert len(x) == len(y)
        record = dict(case=count, region=region, bank=bank, n=len(x),
                      x=list(map(bits, x)), y=list(map(bits, y)), **extra)
        output.write(json.dumps(record, separators=(",", ":")) + "\n")
        inventory[f"{region}/{len(x)}"] = inventory.get(f"{region}/{len(x)}", 0) + 1
        count += 1

    for n in [0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 256, 4096]:
        for bank in range(64):
            emit("ordinary", bank, [value() for _ in range(n)], [value() for _ in range(n)])
        for bank in range(64):
            y = [value() for _ in range(n)]
            emit("near", bank, [math.nextafter(v, math.inf) for v in y], y)
        for bank in range(16):
            exponents = [-500, -27, 0, 27, 500]
            x = [value(exponents[(i+bank) % 5]) for i in range(n)]
            y = [value(exponents[(2*i+bank+1) % 5]) for i in range(n)]
            emit("dynamic", bank, x, y)
            emit("dynamic-reversed", bank, list(reversed(x)), list(reversed(y)))
            emit("dynamic-rotated", bank, x[1:]+x[:1], y[1:]+y[:1])
        for bank in range(16):
            exponents = [-538, -537, -530, -512, -510]
            emit("underflow", bank, [value(exponents[(i+bank) % 5]) for i in range(n)],
                 [value(exponents[(2*i+bank+1) % 5]) for i in range(n)])
        emit("zeros", 0, [-0.0 if i % 2 else 0.0 for i in range(n)],
             [0.0 if i % 2 else -0.0 for i in range(n)])

    # Same original seed and interleaved component generation as the retained
    # 256-case singleton corpus. The complete generated corpus hash below binds
    # these encodings, without requiring an old native-observation archive.
    state = 0x0378_0016_2027_0001
    for bank in range(256):
        emit("frozen-singleton", bank, [value()], [value()])

    snan, qnan = number("fff0000000000042"), number("7ff8000000001234")
    witnesses = [
        ("q128-midpoint", [2.0**-100], [1.5+2.0**-26]),
        ("below-overflow", [math.nextafter(2.0**512, 0.0)], [0.0]),
        ("at-overflow", [2.0**512], [0.0]),
        ("equal-huge", [1e308]*8, [1e308]*8),
        ("first-signaling", [snan, 1.0], [qnan, 2.0]),
        ("earlier-imaginary", [1.0, snan], [qnan, 2.0]),
        ("infinity", [math.inf], [0.0]),
        ("equal-infinities", [math.inf], [math.inf]),
        ("independent-reference", [snan], [3.0]),
        ("rounding-pairs", [1.0, 1.0], [1.0, 2.0**27]),
        ("row-origin", [3.0, 0.0, 5.0], [4.0, 0.0, 12.0]),
    ]
    for bank, (name, x, y) in enumerate(witnesses):
        emit("witness", bank, x, y, witness=name)

manifest = dict(revision="F16-CFMA-v1", seed="0378001620270002", cases=count,
                python=platform.python_version(), inventory=inventory,
                sha256=hashlib.sha256((HERE / "corpus.jsonl").read_bytes()).hexdigest())
if manifest["sha256"] != "eb3a3b92cfe1f65959a916aa045461e37ea0ee44dfdf152ee57c842aa468165b":
    raise ValueError("generated input encodings differ from the frozen corpus; retain and investigate")
(HERE / "corpus-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({k:v for k,v in manifest.items() if k != "inventory"}, indent=2))
