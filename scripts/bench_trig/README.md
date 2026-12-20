# Native trigonometric batching

Measure `sin`, `cos`, `tan` and `sincos` against loops of the corresponding
strong scalar calls. One `sincos` element means **both** outputs of one
input, not two separate scalar calls. This compares batching costs within the
same numerical contract. It is not a comparison with external libraries.

## Run one product

Use a clean checkout of the declared SHA on an otherwise idle native host.
Record CPU, OS, toolchain, flags, power/frequency, affinity, thermal state
and competing load before and after. Stop builds and profiling before timing.
Keep each product and failed attempt in a fresh directory under `target/`.
Do not run products concurrently or use CI or emulation for timings.

Select **one** configuration. Use both x86 products separately on an AVX-512F
host. `std` allows runtime dispatch, so v3 does not cap the available ISA.
The forced modes show each backend independently.

```sh
# Apple Silicon
product=arm; backends=neon; export RUSTFLAGS=''
# Linux x86-64, select one instead:
# product=v3; backends=avx512,avx2,sse2; export RUSTFLAGS='-C target-cpu=x86-64-v3'
# product=v4; backends=avx512,avx2,sse2; export RUSTFLAGS='-C target-cpu=x86-64-v4'
```

From the repository root, with the pinned Rust toolchain and Python from
`.cargo/python-version`:

```sh
set -eu
test -z "$(git status --porcelain)"
unset CARGO_ENCODED_RUSTFLAGS MORPHIQ_LANES_BENCH_FUNCTIONS MORPHIQ_LANES_BENCH_WORKLOADS
unset MORPHIQ_LANES_BENCH_ROUNDS MORPHIQ_LANES_BENCH_LENGTHS MORPHIQ_LANES_BENCH_MS
export MORPHIQ_REQUIRE_BACKENDS="$backends,scalar"
mkdir -p target
out=$(mktemp -d "target/trig-$product.XXXXXXXX")
echo "$out"
{ git rev-parse HEAD; rustc -Vv; uname -sm; echo "$RUSTFLAGS"; } > "$out/build.txt"
cargo test --release --locked -p morphiq-numerics --all-features --lib \
  --no-run --message-format=json > "$out/build.jsonl"
exe=$(python3 -c 'import json,sys
exe, = [r["executable"] for r in map(json.loads, sys.stdin)
        if r.get("executable") and r["target"]["name"] == "morphiq_numerics"]
print(exe)' < "$out/build.jsonl")
"$exe" trig::lanes::tests --test-threads=1 > "$out/preflight.log" 2>&1
"$exe" trig::lanes::tests::native_performance_trig --exact --ignored \
  --nocapture --test-threads=1 > "$out/run.log" 2>&1
python3 scripts/bench_trig/summarize.py "$out/run.log" "$out/cells.csv" \
  --backends "$backends"
```

Use the same CPU placement for all measurements of a product (e.g. prefix
the timed invocation with `taskset -c 2` on Linux). Keep the raw logs.
The summary rejects missing cells, rounds or backend coverage, and writes
the full per-cell CSV even when the bulk decision fails. A successful Rust
test establishes completion and bit checks, **not** a speedup.

## Protocol and interpretation

The lane harness seeds each function and workload independently. All modes
use the same inputs. `common` spans ±π/4, `turn` spans ±π, `large` samples
signed finite encodings of magnitude at least 2^53, `boundary` visits the
neighbors of ±π/4, ±π/2 and ±π, and `screened` covers tiny and exceptional
inputs. `mixed` interleaves those regimes. `fallback` selects accurate-path
inputs from `turn` outside timing. These stress banks are not representative
input frequencies.

For lengths 1–17, 32, 64, 256, 4096 and 65536 the harness checks output bits
before timing scalar loops, public slice dispatch and forced whole packets
with scalar remainders. Short lengths sweep whole calls from a 4096-input
pool. `path` rows classify that pool, not the remainders or the feedback
chain. `screen` and accurate-path labels mean the vector result cannot be
used; `sincos` needs both decisions. `distinct_arguments`, if emitted,
describes fallback search coverage, not a path. The scalar `chain` toggles
the next input's low bit using the preceding result (XOR for a pair);
`chain_identity` measures the feedback loop alone.

After one discarded warm-up, retain all 11 rotated rounds (2 ms target
minimum per sample). For each product require dispatch Q3 **strictly below**
scalar Q1 for each function on `common` and `turn` at 256, 4096 and 65536:
24 comparisons, no aggregation. Use inclusive quartiles. Report medians
and spread for all cells, latency separately, and investigate material
slowdowns including short or adversarial workloads. Overlap is inconclusive.
