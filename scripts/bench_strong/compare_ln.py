"""Compare the strong ln C ABI with a separately built CORE-MATH cr_log."""
import ctypes as C
from collections import defaultdict
from pathlib import Path
import struct
import sys

root = Path(sys.argv[1]).resolve()
timer = C.CDLL(str(root / "timer.so"))
core = C.CDLL(str(root / "libcorelog.so"))
product = C.CDLL(str(root / (sys.argv[2] + ".so")))
banks = defaultdict(list)
for line in (root / (sys.argv[2] + ".words")).read_text().splitlines():
    name, word = line.split()
    banks[name].append(struct.unpack(">d", bytes.fromhex(word))[0])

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
    timer.measure1(core.cr_log, x, y, n, 1)
    expected = bytes(y)
    for measure, fn in [(timer.measure1, product.control_ln),
                        (timer.measure_packet, product.control_ln_slice)]:
        y = array()
        measure(fn, x, y, n, 1)
        if bytes(y) != expected:
            raise ValueError((name, fn.__name__))

    for mode, measure, candidate in [
        ("scalar", timer.measure1, product.control_ln),
        ("chain", timer.measure_chain1, product.control_ln),
        ("slice", timer.measure_packet, product.control_ln_slice),
    ]:
        calls = [(timer.measure1 if mode == "slice" else measure, core.cr_log),
                 (measure, candidate)]
        for r in range(12):
            for j in range(2):
                m = (r + j) % 2
                run, fn = calls[m]
                ns = run(fn, x, y, n, 64)
                print(name, mode, r, m, ns, 64, n, sep=",")
