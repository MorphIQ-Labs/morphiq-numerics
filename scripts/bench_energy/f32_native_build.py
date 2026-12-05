"""Build the single F32 native ARM worker with its exact safe Rust/C bridge."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--reference-runtime", type=Path, required=True)
    p.add_argument("--features", choices=["default", "simd,std"], required=True)
    p.add_argument("--implementation-revision", default="F32-SR-BOUND-v1")
    args = p.parse_args()
    if platform.python_version() != (ROOT/".cargo/python-version").read_text().strip():
        p.error("use the exact pinned Python")
    if not (ROOT/"crates/morphiq-numerics/src/fast/reduce.rs").is_file():
        p.error("apply the experimental f32_candidate.patch in a clean attached worktree before building; see F32-REPLAY.md")
    out = args.out.resolve()
    if not out.is_relative_to(ROOT/"target"):
        p.error("build output must be under target/")
    out.mkdir(parents=True, exist_ok=False)
    runtime = json.loads(args.reference_runtime.read_text())
    library = Path(runtime["library"])
    assert runtime["source_pin"] == "66d8c04a4bf3ca06164204c765e59f0339307634"
    assert hashlib.sha256(library.read_bytes()).hexdigest() == runtime["sha256"]
    commands = []

    def run(command, label, env=None):
        commands.append(command)
        with (out/(label+".log")).open("x") as log:
            subprocess.run(command, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)

    env = dict(os.environ, CARGO_TARGET_DIR=str(out/"cargo"))
    command = ["cargo", "build", "--release", "--locked", "-p", "morphiq-numerics", "--lib"]
    if args.features != "default":
        command += ["--features", args.features]
    run(command, "cargo", env)
    library_rust = out/"cargo/release/libmorphiq_numerics.rlib"
    dependency_dirs = sorted({str(f.parent) for f in (out/"cargo").rglob("*.rlib")})
    command = ["rustc", "--edition=2024", "--crate-name", "f32_native_wrapper",
               "--crate-type", "staticlib", "-O", "-C", "link-dead-code=yes",
               "--emit=asm,link", "--extern", f"morphiq_numerics={library_rust}"]
    for directory in dependency_dirs:
        command += ["-L", "dependency="+directory]
    command += ["scripts/bench_energy/f32_native_wrapper.rs", "--out-dir", str(out)]
    run(command, "rust-wrapper")
    assembly = (out/"f32_native_wrapper.s").read_text()
    signatures = {
        "bench_f32_layout": "layout_t {}(void)",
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
    run(["clang", "-O3", "-fno-fast-math", "-ffp-contract=off",
         "-I", str(out), "scripts/bench_energy/f32_native.c",
         str(out/"libf32_native_wrapper.a"), str(library),
         "-Wl,-rpath,"+str(library.parent), "-o", str(out/"worker")], "native-link")
    run(["otool", "-L", str(out/"worker")], "linked-libraries")
    sources = ["scripts/bench_energy/f32_native.c", "scripts/bench_energy/f32_native_wrapper.rs",
               "scripts/bench_energy/f32_native_build.py", "Cargo.toml", "Cargo.lock",
               "rust-toolchain.toml", ".cargo/python-version"]
    sources += [str(f.relative_to(ROOT)) for directory in
                ["crates/morphiq-numerics/src", "crates/morphiq-numerics-arch/src"]
                for f in sorted((ROOT/directory).rglob("*.rs"))]
    sources += ["crates/morphiq-numerics/Cargo.toml", "crates/morphiq-numerics-arch/Cargo.toml"]
    source_hashes = {f: hashlib.sha256((ROOT/f).read_bytes()).hexdigest() for f in sources}
    (out/"source.patch").write_bytes(subprocess.check_output(["git", "diff", "--binary"], cwd=ROOT))
    record = dict(revision=args.implementation_revision, features=args.features, commands=commands,
        head=subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        platform=platform.platform(), machine=platform.machine(), rustc=subprocess.check_output(
            ["rustc", "--version", "--verbose"], text=True), reference_runtime=runtime,
        binary_sha256=hashlib.sha256((out/"worker").read_bytes()).hexdigest(),
        rustflags=os.environ.get("RUSTFLAGS"), encoded_rustflags=os.environ.get("CARGO_ENCODED_RUSTFLAGS"),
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
