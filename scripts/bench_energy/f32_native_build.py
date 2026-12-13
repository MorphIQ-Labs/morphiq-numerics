"""Build one F32 native worker (ARM or x86) with its exact safe Rust/C bridge."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]

# Approved native products (issue #378, comment 7426385604): release features,
# Rust target CPU (None: the toolchain default), and the lane backend the
# existing dispatcher must actually select. A product never forces a backend.
PRODUCT_SPECS = {
    "arm-default-neon": dict(machine="arm64", features="default", target_cpu=None, lanes="neon"),
    "arm-simd-std-neon": dict(machine="arm64", features="simd,std", target_cpu=None, lanes="neon"),
    "x86-v3-default-avx2": dict(machine="x86_64", features="default", target_cpu="x86-64-v3", lanes="avx2"),
    "x86-v3-simd-std-avx2": dict(machine="x86_64", features="simd,std", target_cpu="x86-64-v3", lanes="avx2"),
    "x86-v4-default-avx512": dict(machine="x86_64", features="default", target_cpu="x86-64-v4", lanes="avx512"),
    "x86-v3-simd-std-avx512": dict(machine="x86_64", features="simd,std", target_cpu="x86-64-v3", lanes="avx512"),
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--reference-runtime", type=Path, required=True)
    p.add_argument("--features", choices=["default", "simd,std"])
    p.add_argument("--product", choices=sorted(PRODUCT_SPECS))
    p.add_argument("--implementation-revision", default="F32-SR-BOUND-v1")
    args = p.parse_args()
    if platform.python_version() != (ROOT/".cargo/python-version").read_text().strip():
        p.error("use the exact pinned Python")
    if not (ROOT/"crates/morphiq-numerics/src/fast/reduce.rs").is_file():
        p.error("apply the experimental f32_candidate.patch in a clean attached worktree before building; see F32-REPLAY.md")
    machine = {"aarch64": "arm64"}.get(platform.machine(), platform.machine())
    spec = PRODUCT_SPECS.get(args.product)
    if spec is None:
        # The original ARM invocation: features only, no target override.
        if machine != "arm64" or args.features is None:
            p.error("x86 builds require --product; ARM builds require --features or --product")
        spec = dict(machine="arm64", features=args.features, target_cpu=None, lanes="neon")
    elif args.features not in (None, spec["features"]):
        p.error("--features disagrees with the product's declared features")
    if spec["machine"] != machine:
        p.error(f"product {args.product} is not native to this {machine} host")
    features, target_cpu = spec["features"], spec["target_cpu"]
    if target_cpu and (os.environ.get("RUSTFLAGS") or os.environ.get("CARGO_ENCODED_RUSTFLAGS")):
        p.error("unset ambient RUSTFLAGS; the product's target flags are set explicitly")
    out = args.out.resolve()
    if not out.is_relative_to(ROOT/"target"):
        p.error("build output must be under target/")
    out.mkdir(parents=True, exist_ok=False)
    runtime = json.loads(args.reference_runtime.read_text())
    library = Path(runtime["library"])
    assert runtime["source_pin"] == "66d8c04a4bf3ca06164204c765e59f0339307634"
    assert hashlib.sha256(library.read_bytes()).hexdigest() == runtime["sha256"]
    reference_core = runtime.get("backend", "VORTEXM4")
    if not re.fullmatch(r"[A-Z0-9]+", reference_core):
        p.error("reference backend name is not a plain OpenBLAS core name")
    commands = []

    def run(command, label, env=None):
        commands.append(command)
        with (out/(label+".log")).open("x") as log:
            subprocess.run(command, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)

    env = dict(os.environ, CARGO_TARGET_DIR=str(out/"cargo"))
    rust_target = []
    if target_cpu:
        env["CARGO_ENCODED_RUSTFLAGS"] = "-Ctarget-cpu="+target_cpu
        rust_target = ["-C", "target-cpu="+target_cpu]
    command = ["cargo", "build", "--release", "--locked", "-p", "morphiq-numerics", "--lib"]
    if features != "default":
        command += ["--features", features]
    run(command, "cargo", env)
    library_rust = out/"cargo/release/libmorphiq_numerics.rlib"
    arch_rust = sorted((out/"cargo").rglob("libmorphiq_numerics_arch-*.rlib"))
    assert len(arch_rust) == 1, arch_rust
    dependency_dirs = sorted({str(f.parent) for f in (out/"cargo").rglob("*.rlib")})
    command = ["rustc", "--edition=2024", "--crate-name", "f32_native_wrapper",
               "--crate-type", "staticlib", "-O", "-C", "link-dead-code=yes", *rust_target,
               "--emit=asm,link", "--print=native-static-libs",
               "--extern", f"morphiq_numerics={library_rust}",
               "--extern", f"morphiq_numerics_arch={arch_rust[0]}"]
    for directory in dependency_dirs:
        command += ["-L", "dependency="+directory]
    command += ["scripts/bench_energy/f32_native_wrapper.rs", "--out-dir", str(out)]
    run(command, "rust-wrapper")
    assembly = (out/"f32_native_wrapper.s").read_text()
    signatures = {
        "bench_f32_layout": "layout_t {}(void)",
        "bench_lane_backend": "void {}(backend_t *)",
        "bench_f32_pair": "void {}(const bank_t *, output_t *)",
        "bench_ordered_pair": "void {}(const bank_t *, output_t *)",
        "bench_f32_complex": "void {}(const bank_t *, output_t *)",
        "bench_f32_complex_vector": "void {}(const bank_t *, output_t *)",
        "bench_ordered_complex": "void {}(const bank_t *, output_t *)",
    }
    symbols = {}
    with (out/"f32_symbols.h").open("x") as header:
        for name, signature in signatures.items():
            matches = re.findall(r"^\s*\.globl\s+(\S*"+name+r")\s*$", assembly, re.M)
            assert len(matches) == 1, (name, matches)
            symbols[name] = matches[0]
            header.write(f'extern {signature.format(name)} __asm__("{matches[0]}");\n')
    # The reference wrapper (difference materialization, NaN restoration) uses
    # the product's own target CPU, so the reference is not built for a weaker ISA.
    c_target = ["-march="+target_cpu] if target_cpu else []
    # Linux needs the staticlib's native dependencies (and libm for fenv)
    # named on the link line; take exactly the list rustc reports.
    native_libs = []
    if machine != "arm64":
        notes = re.findall(r"native-static-libs: (.*)$", (out/"rust-wrapper.log").read_text(), re.M)
        assert len(notes) == 1, notes
        native_libs = notes[0].split()
    run(["clang", "-O3", "-fno-fast-math", "-ffp-contract=off", *c_target,
         f'-DREFERENCE_CORE="{reference_core}"',
         "-I", str(out), "scripts/bench_energy/f32_native.c",
         str(out/"libf32_native_wrapper.a"), str(library),
         *native_libs, "-Wl,-rpath,"+str(library.parent), "-o", str(out/"worker")], "native-link")
    if machine == "arm64":
        run(["otool", "-L", str(out/"worker")], "linked-libraries")
        disassembler = None
    else:
        run(["readelf", "-d", "-W", str(out/"worker")], "linked-dynamic")
        run(["ldd", str(out/"worker")], "linked-libraries")
        disassembler = ["objdump", "-d", "-C", "--no-show-raw-insn", "-M", "intel", str(out/"worker")]
        run(disassembler, "linked-disassembly")
    sources = ["scripts/bench_energy/f32_native.c", "scripts/bench_energy/f32_native_wrapper.rs",
               "scripts/bench_energy/f32_native_build.py", "Cargo.toml", "Cargo.lock",
               "rust-toolchain.toml", ".cargo/python-version"]
    sources += [str(f.relative_to(ROOT)) for directory in
                ["crates/morphiq-numerics/src", "crates/morphiq-numerics-arch/src"]
                for f in sorted((ROOT/directory).rglob("*.rs"))]
    sources += ["crates/morphiq-numerics/Cargo.toml", "crates/morphiq-numerics-arch/Cargo.toml"]
    source_hashes = {f: hashlib.sha256((ROOT/f).read_bytes()).hexdigest() for f in sources}
    (out/"source.patch").write_bytes(subprocess.check_output(["git", "diff", "--binary"], cwd=ROOT))
    tools = {name: subprocess.check_output(command, text=True).splitlines()[0] for name, command in
             dict(clang=["clang", "--version"], cargo=["cargo", "--version"]).items()}
    if disassembler:
        tools["objdump"] = subprocess.check_output(["objdump", "--version"], text=True).splitlines()[0]
    record = dict(revision=args.implementation_revision, product=args.product, features=features,
        target_cpu=target_cpu, expected_lanes=spec["lanes"], reference_core=reference_core,
        commands=commands, tools=tools,
        head=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        platform=platform.platform(), machine=platform.machine(), rustc=subprocess.check_output(
            ["rustc", "--version", "--verbose"], text=True), reference_runtime=runtime,
        binary_sha256=hashlib.sha256((out/"worker").read_bytes()).hexdigest(),
        rustflags=os.environ.get("RUSTFLAGS"), encoded_rustflags=env.get("CARGO_ENCODED_RUSTFLAGS"),
        symbols=symbols, sources=source_hashes,
        boundary="same C-ABI pointer call; valid initialized Bank/Output references; constructors included",
        unsafe_rust=False, native_timing_run=False)
    with (out/"build.json").open("x") as f:
        json.dump(record, f, indent=2)
    # Untracked sources must be in the receipt too, not only in git diff.
    for relative in sources:
        dest = out/"sources"/relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes((ROOT/relative).read_bytes())
    print(out/"worker")


if __name__ == "__main__":
    main()
