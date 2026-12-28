# Strong scalar stages, elementary functions and mixed erfcx slices

On Linux use an isolated core with its SMT sibling offline. Record CPU,
frequency policy, temperature, throttling, host load, OS, compiler, flags,
source revisions and binary hashes alongside every attempt under `target/`.
These diagnostics rank experiments. They establish neither a speed target nor
an accuracy bound.

## Native Apple Silicon integration comparison

Run from a clean checkout in one native Bash session with Git, Xcode
Command Line Tools, the repository Rust toolchain and Python 3.10 or later.
Set `base` to the full baseline commit named in the handoff. Both that commit
and HEAD must be available locally. Use AC power with Low Power Mode off.
Stop other builds and benchmarks. macOS chooses core placement.

### Build and compare bits

The two release builds use `simd,std`, default native target flags and
distinct Rust metadata to link them into the same process. The drivers
use Rust 2024 and `-O`. The build script archives committed Cargo inputs
and crates, keeping the same driver for both revisions. Run the public
digest and require NEON and scalar in the candidate's lane tests.

~~~bash
set -euo pipefail
test "$(uname -s)/$(uname -m)" = Darwin/arm64
test "$(sysctl -in sysctl.proc_translated || true)" != 1
rustc -vV | grep '^host: aarch64-apple-darwin$'
python3 -c 'import sys; assert sys.version_info >= (3, 10)'
test -z "$(git status --porcelain)"
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
mkdir -p target
run=$(mktemp -d "$PWD/target/strong-arm.XXXXXXXX")
echo "Retain $run"
out="$run/workers"
python3 -B -m unittest discover -s scripts/bench_strong
bash scripts/bench_strong/build_pair.sh "$base" "$out" > "$run/build.log" 2>&1
cat "$out/revisions.txt" "$out/compiler.txt"
export MORPHIQ_REQUIRE_BACKENDS=neon,scalar
cargo test --locked --release -p morphiq-numerics --all-features --lib \
    > "$run/tests.log" 2>&1
cargo test --locked -p morphiq-numerics-reference --test determinism --features simd,std \
    > "$run/digest.log" 2>&1
for suite in log_norm_cdf ln expm1 exp; do
    "$out/elementary" "$suite" --check > "$out/$suite.bits"
done
"$out/erfcx" --check > "$out/erfcx.bits"
(cd "$out" && shasum -a 256 elementary erfcx *.bits) | tee "$run/hashes.txt"
~~~

Each preflight compares the two revisions bit for bit. It dumps the
deterministic inputs, scalar and slice outputs and final chain results
in hexadecimal. Match all five `.bits` hashes against the handoff before
timing. Executable hashes identify the local binaries and vary by host.
Preserve the logs and stop on any mismatch.

### Collect stage counts and inspect code

Run this separately from the paired timings. The candidate's native
tests check scalar, public dispatch and forced NEON bits. Keep the
`path` rows, including accurate-path counts, and report the selected
workloads. These tests also exercise independent lane controls. Their
one-round times do not enter the paired comparison. Inspect the actual
callers for the reduction, spills, retries and short-slice remainders.

~~~bash
export MORPHIQ_LANES_BENCH_ROUNDS=1 MORPHIQ_LANES_BENCH_MS=1
export MORPHIQ_LANES_BENCH_LENGTHS=1,8,13,4096
export MORPHIQ_LANES_BENCH_FUNCTIONS=log_norm_cdf,erfcx,ln,exp,expm1
export MORPHIQ_LANES_BENCH_WORKLOADS=tiny,tiny_mixed,central,ordinary,negative_ordinary,negative_tail,positive_tail,mixed,pricing,table,common,ratios,broad,small,domain
cargo test --locked --release -p morphiq-numerics --all-features --lib -- \
    --exact --ignored --nocapture --test-threads=1 \
    lanes::tests::bench::native_performance_normal \
    {erfcx,ln,exp,expm1}::tests::native_performance > "$run/stages.log" 2>&1
for suite in log_norm_cdf erfcx ln exp expm1; do
    grep "^path,$suite," "$run/stages.log" > "$run/$suite.paths"
done
for worker in elementary erfcx; do
    xcrun otool -tvV "$out/$worker" > "$run/$worker.asm"
done
~~~

### Time the paired builds

Record the host, cache sizes, power state and load. Let the host cool.
Record frequency, temperature, thermal warnings and contention before
and after, explicitly identifying unavailable telemetry.

~~~bash
{
    sw_vers
    uname -srm
    sysctl -n machdep.cpu.brand_string
    sysctl -a | grep -E '^hw\.(perflevel[0-9]+\.)?l[123].*cachesize' || echo 'Cache sizes unavailable'
} > "$run/host.txt"
record_conditions() {
    date -u
    uptime
    pmset -g batt
    pmset -g therm || echo 'Thermal status unavailable'
}
measure_strong_pair() {
    local attempt="$run/$1" suite
    mkdir "$attempt"
    record_conditions > "$attempt/before.txt"
    for suite in log_norm_cdf ln expm1 exp; do
        "$out/elementary" "$suite" > "$attempt/$suite.csv"
    done
    "$out/erfcx" > "$attempt/erfcx.csv"
    record_conditions > "$attempt/after.txt"
    python3 scripts/bench_strong/summarize_pair.py "$attempt" > "$attempt/summary.csv"
    cat "$attempt/summary.csv"
}
measure_strong_pair first
~~~

The drivers check bits again before each cell. Round zero warms up.
Eleven measured rounds alternate baseline and candidate order. The report
gives median ns/value for each build, then the quartiles of paired
candidate/baseline ratios and their relative IQR in percent. A ratio below
one favors the candidate. Use Python's exclusive quartiles. For short
slices, multiply the difference in ns/value by the length to get ns/call.
For erfcx the interface column gives the slice length and the values
column gives the number processed per pass. Log-CDF uses the eight named
native pools, four passes of 4,096 for scalar, chain and full slices, and
floor(16,384 / length) passes over each short prefix. The chain feeds
the previous result's low bit into the next argument.

For the ARM integration screen, use these primary comparisons.

- For central and ordinary negative log-CDF, seek a reduction of at
  least 5% on each full scalar, slice and chain workload.
- For scalar ln on common and ratio inputs and scalar expm1 on common
  inputs, seek a reduction of at least 10% on each. Flag any increase
  above 5% on the corresponding chains.
- For exp, review full common and broad slices and their short prefixes
  for extra cost on two-lane NEON. The v4 speed target applies only to
  x86. The erfcx grouping path is x86-only, so treat its ARM rows as
  unchanged controls.

Investigate any other increase above both 5% and 0.5 ns/value, using
2 ns/call in place of 0.5 ns/value for lengths 1, 8 and 13. Review each
primary independently. A missed target stays open for attribution before
integration. Report every cell. Flag relative IQR above 5% as inconclusive. If a
primary cell is inconclusive or the host throttles, inspect conditions,
then use `measure_strong_pair repeat` once for the complete matrix.
Retain both attempts separately, including slower controls. Keep all
raw outputs under the ignored run directory through review. The paired
results describe the combined change on the measured host. They cannot
attribute a cost to an individual commit or establish consumer parity.

## Public calls and scalar stages

From the repository root, set `cpu` to the isolated logical CPU. These commands
use Bash, jq and Linux perf. The counter names and port groupings target the
i9-10920X. The public comparison requires all listed backends on that host.

```sh
set -euo pipefail
cpu=2
out=$(mktemp -d "$PWD/target/strong.XXXXXXXX")
export MORPHIQ_REQUIRE_BACKENDS=avx512,avx2,sse2,scalar
export MORPHIQ_LANES_BENCH_WORKLOADS=pricing,reflection,table,asymptotic,positive_common,ratios,common,broad,control
export MORPHIQ_LANES_BENCH_FUNCTIONS=erfcx,exp,expm1,ln,ln_1p
export MORPHIQ_LANES_BENCH_LENGTHS=1,8,13,4096 MORPHIQ_LANES_BENCH_ROUNDS=11 MORPHIQ_LANES_BENCH_MS=2
for isa in v3 v4; do
  RUSTFLAGS="-C target-cpu=x86-64-$isa" cargo test --locked --release \
    -p morphiq-numerics --all-features --lib --no-run --message-format=json \
    > "$out/$isa.jsonl"
  cp "$(jq -r 'select(.executable!=null)|.executable' "$out/$isa.jsonl")" "$out/$isa"
  "$out/$isa" --test-threads=3 > "$out/$isa.preflight"
  taskset -c "$cpu" "$out/$isa" {erfcx,exp,expm1,ln}::tests::native_performance \
    --exact --ignored --nocapture --test-threads=1 > "$out/$isa.csv"
done
python3 scripts/bench_strong/counters.py "$out/v3" "$cpu" "$out/counters"
nm -S -C "$out/v3" | grep 'bench::stages::measure::'
```

Inspect each selected loop and its callees with `objdump -C -d` using the
address and size from nm. Check both products for wrapper inlining and spills.
The public harness checks scalar, classifier and lane results before timing.
Report medians and quartiles per mode and length, keeping the dependent chain
separate from throughput.

The counter driver rotates 25 cases over five rounds. Each process measures
one prefix over the same 4,096 inputs as its public workload. The sorted case
permutes the pricing bank. Counters include process setup, eight warm-up
passes and 2,048 measured passes. Time covers only the measured passes.
Use the first group for cycles and time. Report counts per input for each
group and reject multiplexed counters. Only interpret directional differences
with interquartile range at most 5% of median time or cycles. Prefixes
materialize different outputs and cannot be subtracted. In particular,
`ln/reduce` materializes the entire reduction even where the unit shortcut
would apply. L1 misses include the input stream and stack traffic.

## Black-box erfcx comparison

Use a clean, separate Risk v0.43.4 checkout from before its migration to
this library. Set `risk` to its absolute path outside the numerics workspace.
The private comparator is only needed for this optional experiment.

```sh
test "$(git -C "$risk" rev-parse HEAD)" = ab6b5761b1f7e2feae9e26a87a67bc1dde9bb11b
test -z "$(git -C "$risk" status --porcelain)"
mkdir -p "$out/consumer/src"
cp scripts/bench_strong/erfcx.rs "$out/consumer/src/main.rs"
cat > "$out/consumer/Cargo.toml" <<TOML
[package]
name="strong-erfcx-diagnostic"
version="0.0.0"
edition="2024"
[workspace]
[dependencies]
morphiq-risk={path="$risk/crates/morphiq-risk"}
morphiq-numerics={path="$PWD/crates/morphiq-numerics",features=["std","simd"]}
[profile.release]
codegen-units=1
lto="fat"
TOML
RUSTFLAGS="-C target-cpu=x86-64-v3" cargo build --release --manifest-path "$out/consumer/Cargo.toml"
taskset -c "$cpu" "$out/consumer/target/release/strong-erfcx-diagnostic" > "$out/risk.csv"
uv run --no-project --python 3.12 --with gmpy2==2.2.1 python scripts/bench_strong/oracle.py "$out/risk.csv"
```

Keep the generated lockfile. Use each library's automatic slice dispatch.
Round zero warms up. Report rounds 1 through 11, rotating modes and dividing
elapsed nanoseconds by passes times pool size. The packed experiment includes
classification into three regions, stack buffers, full and partial public
slice calls and restoration of input order. Check every packed and dispatched
result against the strong scalar bits. MPFR encloses exp(x²) erfc(x) with
directed rounding and requires both endpoints to round to the same binary64.
Report unequal results and maximum distance in representable steps separately
for each API. Only consider selective packing for further testing if the mixed
median improves by over 15% with relative interquartile range at most 5%.
Use the three homogeneous banks to assess unconditional packing overhead.

## Paired public erfcx slices

Use two clean checkouts and link the public functions into one process.
Set `base` to the absolute path of the baseline checkout and run from the
candidate root. The pre-grouping baseline is `8a74912`. Use a fresh output
directory. Record both revisions, flags, binary hashes and host conditions.
This comparison uses the library's release profile and needs no Risk checkout.

```sh
set -euo pipefail
cpu=2
out=$(mktemp -d "$PWD/target/paired.XXXXXXXX")
for product in avx2 v3 v4; do
  isa=$product
  features=simd,std
  if [[ $product == avx2 ]]; then isa=v3; features=simd; fi
  args=()
  for mode in base final; do
    root=$PWD
    if [[ $mode == base ]]; then root=$base; fi
    dir="$out/$mode-$product"
    RUSTFLAGS="-C target-cpu=x86-64-$isa -C metadata=$mode" \
      cargo build --locked --release -p morphiq-numerics --features "$features" \
        --manifest-path "$root/Cargo.toml" --target-dir "$dir" \
        --message-format=json > "$dir.jsonl"
    arch=$(jq -r 'select(.target.name=="morphiq_numerics_arch")|.filenames[0]' "$dir.jsonl")
    args+=(-L "$(dirname "$arch")")
  done
  rustc --edition 2024 -O -C target-cpu=x86-64-$isa \
    --extern before="$out/base-$product/release/libmorphiq_numerics.rlib" \
    --extern after="$out/final-$product/release/libmorphiq_numerics.rlib" \
    "${args[@]}" scripts/bench_strong/paired_erfcx.rs -o "$out/$product.bin"
  sha256sum "$out/$product.bin"
  taskset -c "$cpu" "$out/$product.bin" > "$out/$product.csv"
done
```

The v3 build without std restricts the widest backend to AVX2. Runtime
detection in the two std builds can select AVX-512. Each bank uses the seed
and generator from the native harness. The driver checks all outputs against
the original scalar bits before timing. CSV fields are bank, length, round,
mode (0 baseline, 1 candidate), nanoseconds, passes and inputs per pass.
Discard warm-up round zero, pair each of the remaining 11 rounds, and report
median candidate/baseline and relative interquartile range of those ratios.
Spread above 5% is inconclusive.

Require a reduction above 15% on each 4,096-element pricing and four-region
interleaved bank. Allow up to 5% or 0.5 ns/value on the four uniform regions,
128-word clusters and one outlier per 64 words. At lengths 1, 8, 13 and 64,
allow up to 5% or 2 ns/call. Use the remaining lengths, special values,
subnormal outputs and random bit patterns as diagnostics. The separate
`native_performance` fallback bank exercises inputs requiring refinement.

## Paired strong ln, expm1 and exp

Use the paired build above with `paired_elementary.rs` in place of
`paired_erfcx.rs`. Set `primitive` to `ln`, `expm1` or `exp` and pass
`"$primitive"` to each binary as its only argument.
Keep the two metadata strings distinct, including when reusing a baseline
build. Compare to the parent of the relevant kernel change. The output
columns are bank, interface, round, build, nanoseconds, passes and inputs per pass.
Each bank has 4,096 words. The driver checks every scalar and slice output
and the final dependent result against the baseline before timing. The chain
XORs the preceding output's low bit into the next input. The close-to-one
bank spans 1 ± 2^-48 and intentionally stresses refinement.

Use the same paired ratios, rounds and 5% spread rule as for erfcx.

For ln, require at least 10% less median scalar time on **each** of common
and ratios on both std builds. Allow 5% for chain latency. Flag costs above both 5% and
0.5 ns/value on broad ln, common slices and the ln_1p and broad exp controls.
Inspect the other consumers and the AVX2-only build separately. Check both
`ln` and `ln_slice` with `nm -S -C` and `objdump -C -d` for duplicated
scalar retries, stack traffic and calls before the first rounding decision.
Use the public harness above with functions `ln` and workloads
`common,ratios,close_to_one,subnormal,fallback` for short lengths and
stage frequencies.

For expm1, require at least 10% less median scalar time on the discount
bank [−30, 0) on both std builds. Allow 5% extra chain time. Flag costs
above both 5% and 0.5 ns/value on the small, domain and mixed banks,
common slices, exp and ln_1p controls. Inspect `expm1` and `expm1_slice`
for spills, stage calls, repeated scalar retries and subnormal power
construction. Use the native harness with function `expm1` and workloads
`common,small,domain,mixed,screened,fallback,fallback_small`.

For exp, compare 4,096-element discount and broad slices on the same
AVX-512 host. Require at least 15% less median paired time on each v4
bank and a v4 cost no more than 5% or 0.25 ns/value above v3. Flag costs
above both 5% and 0.5 ns/value for v3 and AVX2 discount and broad slices,
all unit, domain and mixed slices, and scalar controls. The short slice
modes use prefixes of each bank. At lengths 1, 8 and 13 allow 5% or
2 ns **per call**, computing time as nanoseconds divided by passes.
Inspect length 64, screened and subnormal banks separately. The native
harness adds a forced fallback bank. Run it with function `exp` and workloads
`common,broad,unit,domain,mixed,subnormal,screened,fallback`. Check exp2
and expm1 slices on the same discount inputs for changes to shared code.

If forcing a narrow backend across the entire slice shows a cost, measure
the public cascade separately. For a second paired run, replace the
`[1, 8, 13, 64]` length list with `1..=17` in a copy of the driver. Apply
the short-slice rule above to each prefix. On an AVX-512 host with runtime
detection, a slice uses at most one four-lane and one two-lane chunk.
On an AVX2-only build, four-lane throughput matters across the whole slice.

### Comparable scalar reference

On Linux x86-64, set `core` to the clean CORE-MATH checkout pinned in
[the reference procedure](../bench_fast/README.md). Keep the same build
directory and CPU as the paired run. Use the existing C ABI wrapper and
timer so both scalar implementations are called through function pointers.
Also run this section with `primitive=exp` for the discount and broad
controls.

```sh
test "$(git -C "$core" rev-parse HEAD)" = c7100a07428584639defdd64409e3621884c362b
test -z "$(git -C "$core" status --porcelain)"
ref="$out/ref-$primitive"
mkdir "$ref"
wrapper=scripts/bench_fast/x86/ln-wrapper/src/lib.rs
case "$primitive" in
  ln) name=log ;;
  exp) name=exp; wrapper=scripts/bench_fast/x86/matrix-wrapper/src/lib.rs ;;
  expm1)
    name=expm1
    # Reuse just the strong scalar and slice C ABI adapters for this function.
    sed -n '/fn control_ln(/p; /fn control_ln_slice(/p' "$wrapper" | \
      sed 's/ln/expm1/g' > "$ref/wrapper.rs"
    wrapper="$ref/wrapper.rs" ;;
  *) exit 1 ;;
esac
cc -O3 -march=native -fPIC -shared -frounding-math -ffp-contract=off \
  "$core/src/binary64/$name/$name.c" -lm -o "$ref/libcore$name.so"
cc -O3 -march=native -fPIC -shared -DNO_SLEEF \
  scripts/bench_fast/x86/native-matrix.c -o "$ref/timer.so"
for isa in v3 v4; do
  a="$out/base-$isa/release"
  b="$out/final-$isa/release"
  rustc --edition 2024 -O -C target-cpu=x86-64-$isa \
    --extern morphiq_numerics="$b/libmorphiq_numerics.rlib" \
    -L "$(dirname "$(find "$b" -name 'libmorphiq_numerics_arch*.rlib')")" \
    --crate-type=cdylib "$wrapper" -o "$ref/$isa.so"
  rustc --edition 2024 -O -C target-cpu=x86-64-$isa \
    --extern before="$a/libmorphiq_numerics.rlib" \
    -L "$(dirname "$(find "$a" -name 'libmorphiq_numerics_arch*.rlib')")" \
    -A dead_code --cfg emit_inputs scripts/bench_strong/paired_elementary.rs -o "$ref/$isa-bank"
  "$ref/$isa-bank" "$primitive" > "$ref/$isa.words"
  taskset -c "$cpu" python3 scripts/bench_strong/compare_elementary.py "$ref" "$isa" "$primitive" > "$ref/$isa.csv"
done
cmp "$ref/v3.words" "$ref/v4.words"
sha256sum "$ref"/*.so "$ref"/*.words
```

Here build 0 is correctly rounded scalar `cr_log`, `cr_expm1` or `cr_exp`. Build 1
uses the corresponding strong scalar or slice API. Both interfaces must
match the sampled reference outputs before timing. This is a benchmark
precondition. The whole-domain expm1 contract remains the bound in
[expm1.md](../../docs/expm1.md). Special-value behavior and
floating-point flags are outside this comparison. The timer's dependency
adds `previous - previous` to each input. Its 100 warm-up passes precede
each 64-pass sample. Use the same paired analysis within this interface.
The slice comparison uses a scalar reference loop and cannot establish
vector competitor parity.

### Fixed-work exp slice counters

Use the exp reference section's `v3.words` input and strong wrappers.
For each revision, compile one counter executable per ISA from the
repository root. Use a fresh output directory per revision. The driver
calls the benchmark's C ABI wrapper once per 4,096-element slice. The
wrapper is in a separate shared library. Use the same build flags and
host settings as in the reference experiment above.

```sh
for isa in v3 v4; do
  cc -std=c11 -O3 -Wall -Wextra scripts/bench_strong/profile_exp.c \
    "$ref/$isa.so" -o "$ref/$isa.prof"
done
for round in {1..5}; do
  order="v3 v4"
  if ((round % 2 == 0)); then order="v4 v3"; fi
  for bank in common broad; do
    for isa in $order; do
      path="$ref/$isa-$bank-$round"
      awk -v n="exp/$bank" '$1==n {print $2}' "$ref/v3.words" | \
        taskset -c "$cpu" perf stat --no-big-num -x ';' \
        -e cycles:u,instructions:u,branches:u,branch-misses:u,ld_blocks.store_forward:u \
        -- "$ref/$isa.prof" > "$path.bits" 2> "$path.stat"
      cmp "$path.bits" "$ref/v3-$bank-1.bits"
    done
  done
done
```

Compare the output words to the same bank on the baseline as well.
Normalize user-mode counts by 8,192 × 4,096. They include process startup
and input conversion. Reject multiplexed counts. Report median and
interquartile range and treat spread over 5% as inconclusive. Use the
paired harness for timing decisions. Inspect `exp_slice` and any separate
`avx512_run` chunk loop in both shared libraries with `nm -SC` and
`objdump -C -d`. Look for a wide vector load immediately following narrower
stores to the same stack region. The blocked-load event is specific to
the i9-10920X measurement setup.
