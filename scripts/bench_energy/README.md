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

`--screen` retains calibration and five paired rounds in one fresh process.
It always reports `qualified: false`, even for a large measured gain.
Screening selects candidates and exposes costs; it is not a substitute for
the ten-process qualification or for absent hardware cells.

This harness covers the retained single-reduction primitives. It does not
claim a batch API, batch-layout qualification, consumer end-to-end speedup,
or complete x86 backend coverage. Scope decisions and run outcomes belong
in #378, not in timing snapshots committed to the repository.
