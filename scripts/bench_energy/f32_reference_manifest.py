"""Record a natively built OpenBLAS reference runtime; never runs timings.

Writes `recovery-manifest.json` (source pin, library path and SHA-256, the
core the build selected, its configuration and kernel-object hashes) and
checks the FP environment probe, for f32_x86_reference.py and the builder.
"""
import argparse
import ctypes as ct
import hashlib
import json
from pathlib import Path
import subprocess

from f32_run import ROOT, require_pinned_python

PIN = "66d8c04a4bf3ca06164204c765e59f0339307634"


def main():
    require_pinned_python()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, required=True, help="the built OpenBLAS checkout")
    p.add_argument("--fenv", type=Path, required=True, help="admission_fenv.c built as a shared object")
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    out = args.out.resolve()
    if not out.is_relative_to(ROOT/"target"):
        p.error("new artifacts must remain under target/")
    src = args.source.resolve()
    libs = sorted(f for f in src.glob("libopenblas_*-r*.so") if not f.is_symlink())
    if len(libs) != 1:
        p.error(f"expected one built shared library, found {libs}")
    lib = libs[0]
    blas = ct.CDLL(str(lib))
    blas.openblas_get_corename.restype = ct.c_char_p
    blas.openblas_get_config.restype = ct.c_char_p
    blas.openblas_get_num_threads.restype = ct.c_int
    blas.openblas_get_parallel.restype = ct.c_int
    env = ct.CDLL(str(args.fenv.resolve()))
    env.admission_mxcsr.restype = ct.c_uint32
    manifest = dict(
        source_pin=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=src, text=True).strip(),
        source_url="https://github.com/OpenMathLib/OpenBLAS.git",
        library=str(lib), sha256=hashlib.sha256(lib.read_bytes()).hexdigest(),
        backend=blas.openblas_get_corename().decode(), config=blas.openblas_get_config().decode(),
        threads=blas.openblas_get_num_threads(), parallel=blas.openblas_get_parallel(),
        build_command="make CC=clang HOSTCC=clang NOFORTRAN=1 NO_LAPACK=1 USE_THREAD=0 NO_AFFINITY=1 shared",
        target_override=None,
        compiler=subprocess.check_output(["clang", "--version"], text=True).splitlines()[0],
        kernel_objects={n: hashlib.sha256((src/"kernel"/n).read_bytes()).hexdigest()
                        for n in ("ddot_k.o", "zdotc_k.o")},
        makefile_conf=(src/"Makefile.conf").read_text(), probe_mxcsr=hex(env.admission_mxcsr()))
    if manifest["source_pin"] != PIN:
        p.error("the reference must be built from the pinned OpenBLAS revision")
    if manifest["threads"] != 1 or manifest["parallel"] != 0:
        p.error("the reference must be single-threaded")
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open("x") as f:
        json.dump(manifest, f, indent=2)
        f.write("\n")
    print(json.dumps({k: manifest[k] for k in ("sha256", "backend", "config", "threads", "probe_mxcsr")}))


if __name__ == "__main__":
    main()
