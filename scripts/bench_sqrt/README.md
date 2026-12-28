# Measuring internal square-root routing

The experiment isolates `exact::sqrt` in the v0.1.4 library. Both timed
builds enable `simd,std` with identical ISA flags. The integer build
changes the expression inside the supported-target branch to call the
existing integer implementation. The separate `simd` build exercises
the library without `std` for correctness only. It can change runtime
dispatch and is unsuitable as the timing control.

## Native run

Use the repository Rust toolchain and Python 3.10 or later. Pick `v3`
or `v4` on a compatible native x86-64 CPU, or `arm` on native AArch64.
On a v4-capable host run both x86 products separately. A v3 target still
permits AVX-512F runtime dispatch. Record the commit, flags, CPU, caches,
OS, compiler, load, core and sibling placement, frequency limits and samples,
power state, temperatures and throttle counters. Keep output, including
unsuccessful attempts, under ignored `target/` through review.

~~~sh
set -eu
mkdir -p target
out=target/sqrt-v3
sh scripts/bench_sqrt/build.sh v3 "$out"
python3 -B -m unittest discover -s scripts/bench_sqrt
sha256sum "$out"/{hardware,integer,nostd} "$out"/*.bits
# Linux example with isolated CPU 2 and its sibling offline
taskset -c 2 python3 scripts/bench_sqrt/compare.py "$out/integer" "$out/hardware" \
    > "$out/raw.csv" 2> "$out/summary.csv"
~~~

Use a new output directory each time. On macOS omit `taskset`, record
the lack of affinity and use `shasum -a 256`. The build script takes
the release from Git, overlays this checkout's `bench-batched` sources
and builds in a disposable directory. `--roots 0` checks the committed
digest and dumps all outputs, including the second word of each pair
and both interval endpoints. All three dumps must match before timing.

## Work and scoring

The nine inverse pools reuse the original `bench-batched` words and
[argument distributions](../../crates/reference/measurements/asin-asinh-atan2-x86/README.md).
Each has a scalar loop and a single slice call per pass. The other callers
use two successive 4,096-word blocks from `SplitMix64` seeded with 217.
The first two pairs are (zero, maximum) and (maximum, zero). Strong and
fast normal draws use the same words. Interval inputs sort two finite
nonnegative encodings from each pair, with explicit zero, subnormal,
minimum normal and maximum finite endpoints in the first two rows.
The public square-root control uses the upper endpoints. Standard error
uses prebuilt two-sample states from the open uniforms. Its central
estimate uses public `sqrt`, and its enclosure uses `checked_sqrt`.

Run one discarded integer/hardware/hardware/integer sequence, then 21
such rounds. Each process warms each caller once and measures eight
passes of 4,096 results. One result means one scalar, output pair,
interval or estimate. The timer includes the full caller and output stores.
Input generation, allocation, state construction, digest, process startup
and formatting stay outside the timer. Run profiling separately.

Average each arm within the round. Summarize ns/result and integer/hardware
ratios by their medians and inclusive quartiles (6th and 16th ordered
samples). Inspect any arm or ratio with IQR above 10% of its median or
absolute drift above 5% between first and last five-round medians. Repeat
the full matrix once if more than 10% of cells flag, frequency drifts or
throttle counts advance. Report all attempts and slower controls. These
are descriptive results with no timing or parity gate.

## Routing checks

On Linux use `objdump -Cd` on the three binaries and inspect the scalar,
lane, interval, normal-pair and moments bodies. On x86 look for `sqrtsd`,
`sqrtpd` and their VEX/EVEX encodings. On AArch64 look for `fsqrt`.
The fast scalar pair inlines into the benchmark. The public integer root
remains linked even in the hardware binary. A separate GDB run shows the
first call to its out-of-line symbol on x86. Inlining can hide other calls.

~~~sh
for bin in "$out"/{hardware,integer,nostd}; do
    objdump -Cd "$bin" > "$bin.asm"
    symbol=$(nm "$bin" | awk '$3 ~ /morphiq_numerics4sqrt4sqrt$/ {print $3}')
    test -n "$symbol"
    gdb -nx -q -batch -ex "break $symbol" -ex 'run --roots 1' -ex 'bt 4' "$bin"
done
~~~

For a separate cross-target code-generation check, use
`cargo rustc --release --locked -p morphiq-numerics --lib --target aarch64-unknown-linux-gnu --features simd,std -- --emit=asm`
and repeat with `--features simd`. Inspect the resulting library assembly
under each target directory. Native timing requires a native host.
