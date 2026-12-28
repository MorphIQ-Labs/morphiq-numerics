# Strong scalar stages and mixed erfcx slices

Run locally on an isolated core with its SMT sibling offline. Record CPU,
frequency policy, temperature, throttling, host load, OS, compiler, flags,
source revisions and binary hashes alongside every attempt under `target/`.
These diagnostics rank experiments. They establish neither a speed target nor
an accuracy bound.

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
