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

~~~bash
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

## Early-return comparison

The default procedure above compares root implementations in the pinned
release. To measure the `asin` lane change, keep the hardware root enabled
on both sides. The optional mode builds v0.1.4 and then overlays only
`crates/morphiq-numerics/src/asin/lanes.rs` from the current checkout. The
[recorded results](../../docs/sqrt.md#early-return-for-direct-asin-lanes)
used Git blob `93ab562644ee6e1bad76529083c8de148223f4ec`. Record the blob
when repeating on another revision. Use the same native host requirements,
output checks and sampling procedure as above.

~~~bash
set -eu
mkdir -p target
out=target/asin-v3
git hash-object crates/morphiq-numerics/src/asin/lanes.rs
sh scripts/bench_sqrt/build.sh v3 "$out" --early-return
taskset -c 2 python3 scripts/bench_sqrt/compare.py --early-return \
    "$out/hardware" "$out/early-return" > "$out/raw.csv" 2> "$out/summary.csv"
~~~

Substitute `v4` or `arm` and a fresh directory for each additional product.
Omit `taskset` on macOS. The order is release, early return, early return,
release. The ratio is release time divided by early-return time. Inspect
the all-direct branch around the root and division in both binaries.
The three `asin` slice rows exercise a mixed domain, the complement and
the series. The other 21 rows control for unrelated changes in the build.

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

~~~bash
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

## Link layout diagnostic

The i9 v3 review separately tested whether the `fast_pair_slice` control
was sensitive to placement. Use the exact candidate checkout and GNU
assembler on x86-64 Linux. The commands below insert an unused section
ahead of the code for this experiment only. Inspect the addresses before
timing. The zero-byte control must reproduce the ordinary candidate text.
In the recorded build the original `bulk_pairs` offset was 16 modulo 64
and the candidate offset was 0. The 16-byte shift restored that offset.
The shift can affect other code as well.

~~~bash
set -eu
out=target/asin-v3
diag="$PWD/$out/layout"
mkdir "$diag"
unset CARGO_ENCODED_RUSTFLAGS
export RUSTFLAGS='-C target-cpu=x86-64-v3'
for pad in 0 16 32 48; do
    printf '.section .text.layout_pad,"axR",@progbits\n.space %s, 0\n.section .note.GNU-stack,"",@progbits\n' "$pad" |
        as -o "$diag/pad-$pad.o" -
    printf '#!/bin/sh\nexec cc "%s/pad-%s.o" "$@"\n' "$diag" "$pad" > "$diag/link-$pad"
    chmod +x "$diag/link-$pad"
    cargo +1.101.0 rustc --locked --release --target-dir "$diag/build" \
        -p morphiq-numerics-reference --features simd,std --bin bench-batched -- \
        -C linker-flavor=gcc -C "linker=$diag/link-$pad"
    cp "$diag/build/release/bench-batched" "$diag/pad-$pad"
    "$diag/pad-$pad" --roots 0 > "$diag/pad-$pad.bits"
    cmp "$diag/pad-$pad.bits" "$out/hardware.bits"
done
objcopy -O binary --only-section=.text "$out/early-return" "$diag/candidate.text"
objcopy -O binary --only-section=.text "$diag/pad-0" "$diag/control.text"
cmp "$diag/candidate.text" "$diag/control.text"
for bin in "$out/hardware" "$out/early-return" "$diag"/pad-? "$diag"/pad-??; do
    echo "$bin"
    nm -SC "$bin" | grep '::fast::random::bulk_pairs$'
    objdump -Cd "$bin" > "$bin.asm"
done
~~~

Check the disassembly, ignoring absolute addresses and relocation offsets.
If the offsets match the recorded setup, run the separate diagnostic. Keep
the primary measurements and all controls.

~~~bash
taskset -c 2 python3 scripts/bench_sqrt/compare.py --early-return \
    "$out/early-return" "$diag/pad-16" > "$diag/raw.csv" 2> "$diag/summary.csv"
~~~

For this diagnostic only, `release` labels the unpadded candidate and
`early_return` labels the relinked candidate. Both use the early return.
