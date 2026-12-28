"""Compare the strong elementary C ABI with a separately built CORE-MATH function."""
import ctypes as C
from collections import defaultdict
from pathlib import Path
import struct
import sys

root = Path(sys.argv[1]).resolve()
timer = C.CDLL(str(root / "timer.so"))
primitive = sys.argv[3]
reference = {"ln": "log", "expm1": "expm1", "exp": "exp"}[primitive]
core = C.CDLL(str(root / f"libcore{reference}.so"))
cr = getattr(core, "cr_" + reference)
product = C.CDLL(str(root / (sys.argv[2] + ".so")))
scalar = getattr(product, "control_" + primitive)
packet = getattr(product, "control_" + primitive + "_slice")
banks = defaultdict(list)
for line in (root / (sys.argv[2] + ".words")).read_text().splitlines():
    name, word = line.split()
    banks[name].append(struct.unpack(">d", bytes.fromhex(word))[0])

expected_banks = {"ln": {"common", "ratios", "broad", "subnormal", "close_to_one"},
                  "expm1": {"common", "small", "domain"},
                  "exp": {"common", "broad"}}
if set(banks) != {f"{primitive}/{name}" for name in expected_banks[primitive]}:
    raise ValueError("missing or unexpected input banks")

double_ptr = C.POINTER(C.c_double)
for measure in [timer.measure1, timer.measure_chain1, timer.measure_packet]:
    measure.argtypes = [C.c_void_p, double_ptr, double_ptr, C.c_size_t, C.c_uint64]
    measure.restype = C.c_uint64

for name, xs in banks.items():
    n = len(xs)
    if n != 4096:
        raise ValueError(name)
    array = C.c_double * n
    x = array(*xs)
    y = array()
    timer.measure1(cr, x, y, n, 1)
    expected = bytes(y)
    for measure, fn in [(timer.measure1, scalar),
                        (timer.measure_packet, packet)]:
        y = array()
        measure(fn, x, y, n, 1)
        if bytes(y) != expected:
            raise ValueError((name, fn.__name__))

    for mode, measure, candidate in [
        ("scalar", timer.measure1, scalar),
        ("chain", timer.measure_chain1, scalar),
        ("slice", timer.measure_packet, packet),
    ]:
        calls = [(timer.measure1 if mode == "slice" else measure, cr),
                 (measure, candidate)]
        for r in range(12):
            for j in range(2):
                m = (r + j) % 2
                run, fn = calls[m]
                ns = run(fn, x, y, n, 64)
                print(name, mode, r, m, ns, 64, n, sep=",")
