# Fixed-group energy evaluation tooling

These tools replay a separately identified bound-based mathematical and native
evaluation. They do not alter the old F16 admission runner or its results.
Decision records and outcomes belong to [issue #378](https://github.com/MorphIQ-Labs/morphiq-numerics/issues/378).

The numerical tree contains the draft `fast::reduce` surface, including the
borrowed `complex_energy(&[[f64;2]])` scalar entry. Neither source presence nor
the historical snapshots below establish native qualification or merge readiness.
The original experimental source snapshot is `f32_candidate.patch`, based on
`2b3f3e9584024fbe69515abdf5dc3c66d8e49c44`. The patch includes implementation,
tests, mathematical models and incomplete integration work; it is **not a
qualified production change or a completed assurance receipt**.

## Source and tool identity

Use a clean, attached worktree based on the recorded revision. Preserve any
existing work before applying the snapshot:

```sh
git apply --check scripts/bench_energy/f32_candidate.patch
git apply scripts/bench_energy/f32_candidate.patch
```

The distinct access-rule implementation snapshot is `f32_access_v2.patch`,
based on the same numerical sources (with replay-tool commit
`06c866a8dcde5a3d0688e97132b67ccc16e8f943`). Apply that patch **instead of** the
first patch to replay its source. It keeps the same mathematical grouping and
selectors; its checked-span/chunk mapping and tests are part of the snapshot.
Pass `--implementation-revision F32-SR-BOUND-ACCESS-v2` to the native builder
and independent oracle checker so observations are attributed separately.
Neither snapshot is a qualified API in the current numerical tree.

`f32_access_v3.patch` is a third, separate implementation snapshot based on
replay-support commit `b451dfaed206e4b1826cf7be2a3354c88bcf33ae`. It corrects
logical-block admission at minimal storage endings without changing arithmetic
or selectors. Apply it instead of the other source patches and use
`--implementation-revision F32-SR-BOUND-ACCESS-v3`. Its actual component-partition
helper tests and updated access proofs are included; it is not a qualified
production change.

`f32_firstterm_v4.patch` is a separate first-term-initialization source snapshot
based on replay-support commit `9d40da1fd304e50a5cbe18e8b7c174067e1e24a4`.
It includes the seeded-bucket/public-bit-equivalence model and focused tests.
Apply it instead of the other snapshots and use
`--implementation-revision F32-SR-FIRSTTERM-v4`. D/E is affected by this
initialization change and must be checked and measured, not treated as an
unchanged control. The snapshot is not a qualified production API.

Do not infer that a patch applied to a newer baseline has the old build or
timing identity. New builds/runs need new receipts. The numerical design is
fixed: 32 logical residues, separately rounded terms/additions, adjacent
balanced merge and independent per-output selection.

Use the exact Python in `.cargo/python-version` and Rust in
`rust-toolchain.toml`. Keep new tool installations, caches, binaries and data
under ignored `target/`. The formal sources use the pinned Coq image/packages.
Any full source-binding/extraction/audit work must run before claiming a
production guarantee; mathematical model checks alone are not that gate.

## Untimed accuracy

Generate the unchanged original corpus using the existing generator:

```sh
python3.15 scripts/bench_energy/admission_generate.py --work-dir target/f32-original
python3.15 scripts/bench_energy/f32_oracle.py prepare \
  --corpus target/f32-original/corpus.jsonl --out target/f32-input

MORPHIQ_FAST_REDUCE_INPUT="$PWD/target/f32-input/input.txt" \
MORPHIQ_FAST_REDUCE_OUTPUT="$PWD/target/f32-observations.txt" \
cargo test --release --locked -p morphiq-numerics --lib \
  fast::reduce::tests::write_fast_reduction_observations -- --ignored
```

The original corpus SHA-256 is
`eb3a3b92cfe1f65959a916aa045461e37ea0ee44dfdf152ee57c842aa468165b`.
The new transport appends only the two declared certificate witnesses; it does
not overwrite or relabel the original corpus.

The checker requires an independently built, identity-recorded reference and
the existing FPCR probe. Supply the own-build `recovery-manifest.json` format
used by the admission tools; it includes `source_pin`, `library` and `sha256`.
The loader verifies the actual library and VORTEXM4 single-threaded backend.

```sh
python3.15 scripts/bench_energy/f32_oracle.py check \
  --inputs target/f32-input --observations target/f32-observations.txt \
  --out target/f32-oracle \
  --reference-runtime target/REFERENCE/recovery-manifest.json \
  --fenv target/REFERENCE/fenv.dylib
python3.15 -m unittest discover -s scripts/bench_energy -p 'test_f32*.py'
```

Accuracy truth is exact rational arithmetic on original binary64 encodings.
Exact-step sequence/selector checks are separate. Every applicable piecewise
bound is checked. Absolute, relative-where-defined and exact-target-ULP errors
and all reference-closer differences are retained. Passing the bound does not
automatically approve those differences; the output requires explicit review.
A finite ordered fallback is not assigned the fast budget.

## Native ARM boundary

The selected reference is single-threaded OpenBLAS
`66d8c04a4bf3ca06164204c765e59f0339307634`, VORTEXM4. Build from that immutable
source using the recorded native Clang configuration:

```sh
make -j2 CC=clang HOSTCC=clang NOFORTRAN=1 NO_LAPACK=1 \
  USE_THREAD=0 NO_AFFINITY=1 shared
```

Record actual config, backend, ABI, compiler commands and binary SHA-256;
do not substitute a generic backend. Native x86 is a separate product, not
established by this ARM worker or cross-codegen.

```sh
python3.15 scripts/bench_energy/f32_native_build.py \
  --out target/f32-native-default --features default \
  --reference-runtime target/REFERENCE/recovery-manifest.json
python3.15 scripts/bench_energy/f32_banks.py \
  --corpus target/f32-original/corpus.jsonl --out target/f32-banks \
  --length 4096 --rows 1 --layout split --population ordinary
```

The C driver owns fully initialized objects and passes valid, nonaliasing
references into the `forbid(unsafe_code)` Rust bridge. Runtime ABI validation
precedes calls. A fixed non-inlined gateway plus `link-dead-code=yes` retains
discoverable mangled symbols; these flags belong to the bridge, not a
numerical inline-hint experiment. The actual numerical crate is a separately
built release product. No public FFI surface or architecture dependency change
is introduced.

View constructors, public shape/certificate checks and both D/E outputs are
inside timings. The bridge builds both views inline in its gateway frame
(`Bank::views` is `#[inline(always)]`): returned out of line, the two views
crossed memory and were reloaded with wider loads, a store-forwarding stall
that no caller constructing views in place incurs. Workers built before this
bridge revision carry the earlier `f32_native_wrapper.rs` hash in their
receipts and are not comparable with workers built after it. The reference's difference materialization and both native
self-dots are timed; scratch allocation is not. Genuine pair C uses flattened
self-dot; split/strided/column C uses direct component self-dots, with no free
packing. NaN restoration work is included in the reference wrapper.

Validate and inspect the actual linked product before timing:

```sh
python3.15 scripts/bench_energy/f32_run.py \
  --build target/f32-native-default --banks target/f32-banks \
  --operation distance --mode throughput --out target/f32-preflight \
  --host-notes target/host.txt --observe-only
```

Capture `llvm-objdump --disassemble --demangle` output for the linked worker,
not just generic library assembly. Verify the public calls and dependent
address chain. There is no profiling or allocation instrumentation in timings.

## Native x86 boundary

Each x86 product is a separate native build of the same bridge. Its declared
features, Rust target CPU and required lane backend come from
`f32_native_build.py --product`. The admitted reference is the pinned OpenBLAS
built from source with the same recorded configuration and **no target
override**. Its core name, library hash and build configuration go into the
runtime manifest's `backend`, `sha256` and `config` fields:

```sh
make -j8 CC=clang HOSTCC=clang NOFORTRAN=1 NO_LAPACK=1 \
  USE_THREAD=0 NO_AFFINITY=1 shared
clang -O2 -shared -fPIC scripts/bench_energy/admission_fenv.c -o target/REFERENCE/fenv.so
python3.15 scripts/bench_energy/f32_reference_manifest.py --source OPENBLAS_CHECKOUT \
  --fenv target/REFERENCE/fenv.so --out target/REFERENCE/recovery-manifest.json
python3.15 scripts/bench_energy/f32_oracle.py prepare \
  --corpus target/f32-original/corpus.jsonl --out target/f32-input
python3.15 scripts/bench_energy/f32_x86_reference.py --inputs target/f32-input \
  --reference-runtime target/REFERENCE/recovery-manifest.json \
  --fenv target/REFERENCE/fenv.so --out target/x86-reference-admission
python3.15 scripts/bench_energy/f32_native_build.py \
  --product x86-v4-default-avx512 --out target/x86-build-v4 \
  --reference-runtime target/REFERENCE/recovery-manifest.json
```

`f32_x86_reference.py` admits a reference core only when the reference
replays bit for bit. It replays the disassembled self-dot sequences with
IEEE `+`, `*` and `fma`, compares every result with the loaded library over
the whole oracle corpus and the strides the layouts use, and checks each
rounding-path depth against the closed forms `f32_oracle.py` uses for that
core's comparison budgets. A core without an admitted graph is refused; the
ARM VORTEXM4 envelope is never applied to it. Two cores are replayed:
SKYLAKEX, on an AVX-512F host, and ZEN, on an AMD AVX2+FMA host without
AVX-512F. They share `ddot.c`, `zdot.c` and the HASWELL `zdot` microkernel.
ZEN uses the HASWELL `ddot` microkernel and builds its C with only `-mavx2`,
so its remainder loops round each product and sum separately where SKYLAKEX
fuses them. The replay models that per core; the depths are the same.

The C driver requires the MXCSR control bits `0x1f80`: round-to-nearest, all
exceptions masked, FTZ and DAZ off. It reports the object that defines
`cblas_ddot` (`dlsym(RTLD_NEXT)`), not the executable's PLT stub. A
`bench_lane_backend` gateway reports the backend the library's own
`dispatch` selects in that process, and the runner requires it to equal the
product's declared backend. Nothing forces a backend: the runtime-AVX2 product
needs a native host without AVX-512F, such as an AMD Milan VM. The reference wrapper is compiled with the
product's own `-march`.

`f32_product_run.py --product-build PRODUCT=DIR` runs the untimed preflight
over every supplied x86 product. Each x86 product then has its own screen and
confidence stages (`x86-per-product-screen-v2`, recorded in every receipt):

- **Screen:** each cell runs five fresh worker processes with one alternating
  pair each, and decides on the median of the five per-process ratios. On x86
  the cost of a kernel can depend on the process's memory layout while rounds
  within one process agree, so one process cannot resolve a small margin.
  This supersedes the one-process `v1` shape prospectively; `v1` attempts are
  final and are not valid prerequisites. The cells run first from the
  original thirty-cell map's cells of the product's build, in original
  order: the 16 `default` cells for a default product, the
  14 `simd` cells for a `simd,std` product. Then the product's remaining
  required cells, then its measurable diagnostics, in generated order. The
  mapped original cells 19/20 keep their nonblocking unmatched-overflow role.
  The stopping rule and the 2-hour cap per product are unchanged.
- **Confidence:** the product's 184 required cells, with the unchanged rule
  and a 4-hour cap.

A stage names its product with `--product` and supplies only that product's
build. Its prerequisite must carry the same worker identity, and a confidence
stage needs that product's completed screen. `--cpu N` pins every native worker
to one CPU and checks the affinity after each spawn; on the x86 host that is
the isolated perf core:

```sh
python3.15 scripts/bench_energy/f32_product_run.py \
  --inventory target/f32-products/inventory.json \
  --product-build x86-v4-default-avx512=target/x86-build-v4 \
  --product x86-v4-default-avx512 --cpu 2 --host-notes target/x86-host.txt \
  --out target/x86-screen-v4 --stage screen --prerequisite target/x86-preflight/receipt.json
```

## Timing protocol and interpretation

### Borrowed scalar product and prospective matrix

`complex-vector` measures `fast::reduce::complex_energy(&[[f64;2]])`;
`complex` retains the checked row entry, including its one-row diagnostics.
The scalar gateway validates the bank, performs checked flat slicing and safe
pair-chunk borrowing inside timing, then stores/consumes the result through
the same C boundary. No preconstructed adapter, packing or comparator change.

`f32_matrix.py` reproduces the approved prospective v2 enumeration (issue #378,
comment 7426465175), SHA-256
`43ecfcce0bd03d3d0e4eb454697c18a7f8e1959977976c166d73b9598c891ce1`.
It is not historical performance evidence. Each declared native product has
184 required cells, 73 measurable diagnostics and three explicitly
non-applicable zero-output chain records. Those records remain visible and
are never timed or called passing.

```sh
python3.15 scripts/bench_energy/f32_products.py \
  --corpus target/f32-original/corpus.jsonl \
  --prior-screen-inventory target/PRIOR/screen-inventory.json \
  --out target/borrowed-products-inputs
```

The materializer preserves the original thirty screen shapes/bank hashes,
changing only native-pair standalone cells 5/6 to the scalar entry. The former
row-entry costs remain diagnostics, not renamed passes. It emits the complete
six-product matrix and disjoint ARM screen schedules; actual x86 host/backend/
reference admission is still required before x86 timing.

The prospective `fast-borrowed-stopping-v2` policy (issue #378,
comment 7458414103) records original initial cells 19/20 as measured,
nonblocking unmatched-overflow diagnostics. Only their slower cost medians
are nonblocking; numerical, preflight and protocol failures still stop.
Required comparable cells, including matched fallback costs and unexpected
required-domain failures, keep their unchanged gates. The materialized inventory
and stage receipts carry the exact policy identity; old-policy receipts are
not accepted as new prerequisites. Historical failures retain their old rules.

The four required strided 3×257 cells per product use the approved `prefix-v1`
supplement: first 257 encodings from original ordinary/near 4096-element
records, with unchanged record order and bank/row case selection. Manifest
fields record source case/length, generator hash and derived bank/input hashes.
These are new supplemental inputs, not original length-257 corpus records.
The original oracle corpus is unchanged. Native preflight checks actual
257-element targets, graph/owner results and reference budgets independently.

Freeze inventory/decision rules in the issue before running. Notify other
participants and finish all local builds/proofs/profiles before the window.
Use the existing native calibration: 600 ms target, 250 ms minimum; every
pilot, confirmation and measured duration is retained. The two methods use
the same calibrated iteration count and logical bank trace.

```sh
python3.15 scripts/bench_energy/f32_run.py \
  --build target/f32-native-default --banks target/f32-banks \
  --operation distance --mode throughput --out target/f32-screen \
  --host-notes target/host.txt --screen
```

ARM screens use one process and five alternating pairs; x86 screens use five
processes of one pair each (above). Both always report
`qualified: false`. They support continuation only when the median ratio is
at most 1.0, under the predeclared stopping rule. No retries-to-pass or outlier
filtering are permitted. The prospective borrowed-product runner applies
the explicitly recorded 19/20 diagnostic role exception above; the historical
`f32_inventory.py` replay runner retains its original stopping rule.

`f32_inventory.py prepare` freezes the versioned 30-cell inventory and exact
bank hashes under a study directory; `run` consumes it serially and stops on
the first slower median or protocol failure. Both take `--study` and
`--implementation-revision`; preparation additionally takes `--corpus`.
The two ordered control obligations remain explicit after candidate cells.
An unrun cell or control is not passed or exempted by this early stop.

Without `--screen`, the controller uses ten independent processes and two
alternating rounds each. The existing one-sided 95% paired upper ratio must
be <=1.0 for each required cell. A statistical cell result is not build
assurance or final matrix completion. Unmatched domains, diagnostic ordered
controls and finite-overflow classifications are not qualifying comparisons.
Missing required cells remain unestablished.

Dependent mode consumes every output and uses output sign bits plus the loop
counter for the next bank address. This is checked in native code, and every
bank's selector must match between methods. Exact visits are reported:
synthetic mixed-fallback bank frequency is not silently described as a
production frequency or assumed identical under every dependent trace.

No benchmark rebuild/run imports old timing evidence onto new sources.

### Complete ARM product stages

Use `f32_products.py` to materialize the approved matrix, then freeze its input
and worker identities before invoking `f32_product_run.py`. For example, with
the inventory at `target/borrowed-products/inventory.json` and both release
build directories already prepared:

```sh
python3.15 scripts/bench_energy/f32_product_run.py \
  --inventory target/borrowed-products/inventory.json \
  --build-default target/borrowed-default --build-simd target/borrowed-simd \
  --host-notes target/host.txt --out target/borrowed-preflight --stage preflight

python3.15 scripts/bench_energy/f32_product_run.py \
  --inventory target/borrowed-products/inventory.json \
  --build-default target/borrowed-default --build-simd target/borrowed-simd \
  --host-notes target/host.txt --out target/borrowed-screen --stage screen \
  --prerequisite target/borrowed-preflight/receipt.json

python3.15 scripts/bench_energy/f32_product_run.py \
  --inventory target/borrowed-products/inventory.json \
  --build-default target/borrowed-default --build-simd target/borrowed-simd \
  --host-notes target/host.txt --out target/borrowed-confidence-default \
  --stage confidence --product arm-default-neon \
  --prerequisite target/borrowed-screen/receipt.json
```

The runner validates the actual complete matrix and initial-screen mapping,
not just an authority-hash label. It checks selected bank bytes, transport
dimensions, manifest geometry and supplemental provenance before invoking a
worker. A preceding-stage `completed` flag is insufficient: exact ordered
coverage, matching inputs/workers, protocol fields and successful required
decisions are checked too. An empty or truncated stage cannot qualify.
Summary decisions are recomputed from their process pairs using the existing
confidence rule; this is not a replacement for retained raw-sample review,
build provenance, numerical assurance or environmental stability evidence.

Each output directory is new. Failures and incomplete/capped stages remain
retained; do not resume or retry failed stages to seek a pass. Confidence needs every
required cell for that product. These stage commands accept only the two ARM
products: x86 needs its declared native host/backend/reference admission and
separate runner preparation, not a silently empty ARM schedule.

## Reference provenance

OpenBLAS source was consulted only for the selected arithmetic reference graphs:
`kernel/arm64/{dot.c,dot_kernel_asimd.c,zdot_thunderx2t99.c}` and
`kernel/x86_64/{ddot.c,ddot_microk_haswell-2.c,ddot_microk_skylakex-2.c,zdot.c,zdot_microk_haswell-2.c}`,
at the immutable pin above. No runtime OpenBLAS implementation is copied into
the candidate. Source archives and their original per-file notices belong with
raw evidence. The root BSD-3-Clause notice is in `F32-OPENBLAS-NOTICE.txt`.
