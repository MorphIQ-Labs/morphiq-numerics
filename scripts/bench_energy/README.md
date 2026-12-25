# Native ordered-energy comparison

`bench-energies` is the native Rust-call workload worker. `run.py` uses the
existing `bench_fast` calibration, process/round counts, minimum duration and
one-sided paired-log confidence rule. It does not run timings in CI.

The candidate is the public API including validation/dispatch. `scalar`
implements the same separately rounded, ordered arithmetic and NaN policy.
`composition` materializes differences or complex terms into preallocated
scratch and calls the existing public reductions, restoring original-input
NaN precedence. Scratch allocation is outside timings; its memory passes
are inside. No weaker-contract implementation is treated as a parity gate.

Inputs are eight exact dyadic synthetic banks, fixed by the worker source.
`ordinary` uses bounded components; `near` pairs adjacent binary64 values.
`split`, `pairs` and `typed` exercise separate slices, native pair arrays,
and a safe adapter over a consumer-like struct. The kernel does not allocate;
these adapters do not collect. Caller-owned input/scratch allocations occur
before the timer, not in a hidden kernel path.

`throughput` rotates independent banks. `chain` selects the next bank from
the previous result's bits, providing a real result-to-input-address dependency
without leaving the declared population. Observations compare all methods
bit for bit outside timing. Oracle tests are separate from these comparisons.

## Run

Build once, finish other builds/tests, and record CPU/ISA, OS/toolchain,
features/flags, power/thermal state, contention and unavailable telemetry in
`target/energy-host.txt`. Retain the source revision, including new files,
and compiler command with every attempt. The runner copies the binary and
workload/kernel sources, and records the binary hash, tracked diff, host notes,
load, observations, calibration and every sample. Commit before final
qualification. Do not rerun an unchanged failing attempt until it passes.

```sh
cargo build --release --locked -p morphiq-numerics-reference \
  --features simd,std --bin bench-energies
cargo test --locked -p morphiq-numerics-reference --all-features \
  --test energy_reductions --bin bench-energies
python3.15 -m unittest discover -s scripts/bench_energy

# One cell. Each attempt directory must be new and under target/.
python3.15 scripts/bench_energy/run.py \
  --binary target/release/bench-energies --out target/energy-arm-distance-256 \
  --host-notes target/energy-host.txt --operation distance --layout split \
  --length 256 --population ordinary --mode throughput --against scalar
```

The interpreter must match `.cargo/python-version` exactly. On native x86,
build with `RUSTFLAGS='-C target-cpu=x86-64-v3'` or the selected later target
and record the actual runtime backend. Emulation is correctness evidence,
not a native timing product. This worker measures public runtime dispatch;
it does not force lower backends on a machine supporting a wider backend.
Backend-specific qualification therefore requires the appropriate build/host
or an explicitly qualified forced-backend harness.

Repeat required cells over lengths `8,32,256,4096`, both populations, both
modes, distance/split and complex/{split,pairs,typed}, versus both references.
The declared per-cell upper time ratio is `1.0`; every required cell on each
required native product must pass. Other inventory lengths cover empty,
singleton, short and tail diagnostics. Extreme/nonfinite/underflow behavior
is covered by the independent reference tests and determinism corpus, not
represented as ordinary timing populations by this worker.

`--screen` retains calibration and, by default, five paired rounds in one
fresh process; `--screen-processes` and `--screen-rounds` set another shape,
such as the x86 screens' five processes of one pair.
It always reports `qualified: false`, even for a large measured gain.
Screening selects candidates and exposes costs; it is not a substitute for
the ten-process qualification or for absent hardware cells.

### Audit retained evidence without rerunning timings

```sh
python3.15 scripts/bench_energy/verify.py target/energy-arm-distance-256 \
  --expected-head "$(git rev-parse HEAD)"
```

The verifier reconstructs the existing paired confidence decision from the
raw samples, checks the complete alternating process/round inventory,
calibrated counts and minimum durations, and verifies the saved worker hash.
New runs also hash the frozen sources, including shared hardware/arithmetic,
fast kernels and Cargo manifests. Older attempts without source hashes are
reported explicitly as such, not upgraded to source-hash-verified evidence.
Candidate and reference absolute costs are reported alongside ratios so a
slower comparator cannot be mistaken for a candidate speedup.

Exit status is 0 for consistent qualified evidence, 1 for a consistent screen
or failed cost decision, and 2 for incomplete or inconsistent evidence.
A screen never becomes qualification, and the confidence cutoff stays 1.0.
No timing is performed, no attempt is overwritten, and no historical result
is changed. Missing records must be recovered or reported unavailable, not
replaced by a favorable rerun.

This is an integrity check, not a build receipt or proof of numerical
correctness, native hardware provenance, environmental stability or full
workload coverage. Source snapshots do not themselves prove which sources
were compiled into a supplied executable. Those obligations and the issue's
declared matrix remain separate gates.

### Fixed-group tail regression screen

`tails.rs` compares public `fast::reduce` calls against the same contract in
`v0.1.1` (`0dfdb16`), not against the ordered worker above. Use the pinned
Rust toolchain on native ARM64 or an FMA-enabled native x86 product (add
its target flags to every rustc invocation). From the repository root:

```sh
set -eu
mkdir -p target
out=target/tail-screen
mkdir "$out"
git diff --exit-code v0.1.1 -- crates/morphiq-numerics-arch/src
git archive v0.1.1 crates/morphiq-numerics/src | tar xf - -C "$out"
build() {
  rustc --edition=2024 --cfg 'feature="std"' --cfg 'feature="simd"' \
    -Ccodegen-units=1 -Copt-level=3 -Cembed-bitcode=yes -L "$out" --out-dir "$out" "$@"
}
build --crate-type rlib --crate-name morphiq_numerics_arch crates/morphiq-numerics-arch/src/lib.rs
for lib in baseline candidate; do
  src=.
  if test "$lib" = baseline; then src=$out; fi
  build --crate-type rlib --crate-name "$lib" \
    --extern morphiq_numerics_arch="$out/libmorphiq_numerics_arch.rlib" \
    "$src/crates/morphiq-numerics/src/lib.rs"
done
build -Clto --extern baseline="$out/libbaseline.rlib" \
  --extern candidate="$out/libcandidate.rlib" scripts/bench_energy/tails.rs
"$out/tails" --measure > "$out/results.csv"
```

Retain host notes as above, source identities, binaries and all CSV rows.
Inspect `llvm-objdump --disassemble --demangle --no-show-raw-insn` on the
worker and on the consumer build separately. Check for variable-length
copies, scalarized residue updates, spills and changes to contraction.
The worker checks both outputs on all eight banks before timing; this is a
parity check, not an oracle. Each cell warms both methods once and records
20 alternating pairs, with independent banks and a result-dependent bank
index measured separately. Report median times and paired ratio quartiles
per cell. Screen for gains on short tails and the 256-element distance
merge and investigate any median paired regression above 10%, including
neighbors and exceptional inputs. Treat quartiles straddling parity as
inconclusive. This diagnostic selects schedules only; it cannot establish
native competitor parity, consumer latency or release acceptance.

## Independent row batches

The same worker/controller supports `batch-sum`, `batch-dot`, `batch-squares`,
`batch-maximum` and `batch-complex`. `--length` is the column count;
`--rows` selects 0,1,2,3,4,7,8,9,32 independent outputs. Use `--layout row-major`
or `--layout column-major`. These are naturally stored inputs, not a timed
transpose disguised as a free operation. Complex rows use two component
views; dot rows share one vector. `mixed` selects mixed-sign/cancelling real
rows for these batch workloads.

```sh
python3.15 scripts/bench_energy/run.py \
  --binary target/release/bench-energies --out target/batch-arm-sum-column-32x256 \
  --host-notes target/energy-host.txt --operation batch-sum --layout column-major \
  --rows 32 --length 256 --population ordinary --mode throughput --against scalar
```

Views are constructed once and reused outside timings. Output/vector/secondary
shape checks in each public call remain timed. The `scalar` reference is
independent per-row public calls for contiguous rows and complex iterators;
column-strided real rows use a direct ordered scalar recurrence with the same
NaN semantics. `composition` explicitly gathers each row into preallocated
row-sized scratch before calling the scalar API. Its gather/memory passes are
timed, not its scratch allocation. It is a separate comparison, not a substitute
for the direct-layout reference. No candidate packs inputs.

The proposed required throughput cells are rows 8/32, columns 32/256/4096,
both populations and both storage orders, for all five operations on each
native performance product. Every required paired upper ratio must be <= 1.0.
Short/empty/remainder batches are mandatory diagnostics; dependent-address
latency is measured separately with `--mode chain`. Screening remains explicitly
unqualified, and neither a subset nor unavailable x86 cells constitute full
qualification.

Scope decisions and run outcomes belong in #378, not in timing snapshots
committed to the repository. These workloads do not establish consumer
end-to-end speedups or complete x86 backend coverage.

## Fixed-design accuracy admission replay

The separate `admission_generate.py`, `admission_preflight.py` and
`admission_verify.py` tools reproduce the frozen F16-CFMA-v1 mathematical
model check. They are **untimed**, not production kernels or qualification.
They do not replace this worker's ordered-comparator bit checks.

Run with the exact interpreter in `.cargo/python-version`, using a fresh
directory under this checkout's ignored `target/`:

```sh
python3.15 scripts/bench_energy/admission_generate.py --work-dir target/admission-replay
```

The generator reproduces 3,162 fixed inputs, including the original 256
singletons, and rejects any deviation from the frozen corpus hash. It needs
no native library. Existing output files are not overwritten.

For native observations, prepare the commit-pinned OpenBLAS reference
`66d8c04a4bf3ca06164204c765e59f0339307634` (BSD-3-Clause, unreleased):

```sh
make -j2 CC=clang HOSTCC=clang NOFORTRAN=1 NO_LAPACK=1 USE_THREAD=0 NO_AFFINITY=1 shared
```

Record fresh source, compiler, host, binary identity, thread/backend and FPU
evidence in the attempt's `recovery-manifest.json`. Required fields include
`library` (the absolute library path), `sha256`, `source_pin`, and
`openblas_get_corename` (`VORTEXM4`). The observer verifies the binary hash and
actual runtime backend/thread count. A new binary's identity must not overwrite
historical attribution. Provide `reconstructed-singleton/fenv.dylib` exporting
`uint64_t admission_fpcr(void)` which reads the current aarch64 FPCR without
changing it; the observer requires zero. These reference-specific boundaries
are intentionally not a general competitor framework or an x86 benchmark.

```sh
mkdir -p target/admission-replay/reconstructed-singleton
clang -O2 -dynamiclib scripts/bench_energy/admission_fenv.c \
  -o target/admission-replay/reconstructed-singleton/fenv.dylib
python3.15 scripts/bench_energy/admission_preflight.py --work-dir target/admission-replay
python3.15 scripts/bench_energy/admission_verify.py --work-dir target/admission-replay
python3.15 -m unittest discover -s scripts/bench_energy
```

The model uses `RN(im² + RN(re²))`, rounded squared differences, and rounded
reference squares, then sixteen fixed logical residues and an adjacent balanced
merge. Truth is exact rational arithmetic on original binary64 encodings.
Maximum absolute, relative (positive targets only) and target-ULP errors are
compared independently by region, length, output and layout against native
flattened/split dots and complete difference/reference compositions.
Conjugate self-dot is additional, not the sole energy reference.

The observer retains every observation and reference-closer record, and exits
nonzero when a required finite accuracy cell fails. Nonfinite boundary inputs
are retained but are not counted as exercising a production fallback.
Python materialization/FFI overhead is never reported as native speed.
The verifier independently rounds each step with exact rationals and checks
the retained decisive witnesses; it does not rerun native observations.
Decisions and all success/failure claims remain in #378, not in this procedure.
