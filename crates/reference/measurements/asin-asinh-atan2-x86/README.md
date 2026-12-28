# Native inverse functions on the Core i9-10920X

The public slice calls and their same-build scalar loops returned the same
bits on all nine 4,096-element pools. With runtime dispatch, the median
scalar/slice time ratio was 1.68–6.20 at 4,096 elements. One-element slices
cost 1.9–3.1 ns more per call. The figures describe steady-state throughput
on this host. External implementations and dependent latency are outside
this comparison.

## Inputs and paths

The pools are the existing `bench-batched` rows, in their original random
stream order. `atan2` uses two separate contiguous arrays in (y, x) order,
one output per pair. The series draws use 10⁻⁷ + 0.0078 U with U in [0, 1).
The middle and large `asinh` ranges use uniform binary exponents in
[−7, 28) and [28, 1018). The signed row uses [−8, 8). The two `atan2`
rows draw independently from [−1, 1) or with uniform binary exponents in
[−60, 60). The `asin` domain and complement use [−1, 1) and 0.71 + 0.29 U.

The accurate column counts entries to the final Q256 path per 4,096 values
or pairs, measured separately with GDB 18.1. Scalar and batched counts
agreed across all builds. Screened lanes and scalar remainders count only
if they reach Q256. The two time columns are medians in ns/value for
the runtime-dispatched build. Ratios are paired medians [Q1, Q3]. A ratio
above one favors the slice.

| Pool | Accurate | Scalar | Slice | Dispatch | SSE2 | AVX2+FMA | AVX-512F |
|---|---:|---:|---:|---:|---:|---:|---:|
| asin_domain | 9 | 59.64 | 29.29 | 2.039 [2.034, 2.043] | 1.064 [1.063, 1.066] | 1.295 [1.294, 1.296] | 1.416 [1.408, 1.419] |
| asin_complement | 23 | 106.79 | 47.11 | 2.265 [2.261, 2.267] | 1.109 [1.108, 1.110] | 1.292 [1.291, 1.293] | 1.377 [1.371, 1.389] |
| asin_series | 10 | 24.88 | 14.82 | 1.682 [1.680, 1.687] | 0.982 [0.982, 0.982] | 1.456 [1.454, 1.457] | 1.800 [1.784, 1.816] |
| asinh_series | 6 | 24.14 | 14.37 | 1.680 [1.679, 1.682] | 1.226 [1.226, 1.226] | 1.510 [1.502, 1.519] | 1.848 [1.840, 1.859] |
| asinh_middle | 3 | 131.96 | 25.15 | 5.256 [5.236, 5.287] | 1.158 [1.156, 1.158] | 1.571 [1.569, 1.593] | 1.675 [1.672, 1.677] |
| asinh_large | 6 | 112.05 | 28.33 | 3.959 [3.948, 3.963] | 1.692 [1.692, 1.693] | 3.012 [2.986, 3.044] | 4.210 [4.194, 4.212] |
| asinh_signed | 1 | 128.60 | 20.81 | 6.197 [6.138, 6.208] | 1.157 [1.155, 1.159] | 1.575 [1.570, 1.580] | 1.678 [1.676, 1.680] |
| atan2_unit | 10 | 87.81 | 31.19 | 2.816 [2.815, 2.820] | 1.546 [1.545, 1.546] | 2.432 [2.422, 2.452] | 3.150 [3.147, 3.156] |
| atan2_far | 5 | 50.13 | 22.27 | 2.245 [2.237, 2.257] | 1.035 [1.035, 1.036] | 1.919 [1.910, 1.927] | 2.551 [2.543, 2.560] |

## Length and build effects

- At 256 and 4,096, only SSE2 `asin_series` favored the scalar loop
  (ratios 0.981 and 0.982). SSE2 is a diagnostic target.
- With runtime dispatch, the upper quartile was below one at length 1 for
  every pool, at 3 for `asin_series`, and at 2 and 3 for `atan2_far`.
  For lengths 4–17 the lower quartile exceeded one in every pool.
- The first three builds below cap the widest available backend by omitting
  `std`. A 4,096-element call uses whole chunks of that width. Short
  calls still cascade to narrower widths, then a scalar remainder. Enabling
  `std` in the fourth build allows AVX-512F at runtime and enables hardware
  square root. The integer square root remains active without `std`.
  Disassembly confirmed square-root instructions in the dispatched
  `asin` and `asinh` paths. Comparing across columns cannot isolate the
  cost of either square root or vector width.

The ranges below give the smallest and largest paired median across the
nine pools for each length. Each endpoint comes from one pool. The
ranges describe workload variation, separate from the quartiles above.

| Length | Dispatch | SSE2 | AVX2+FMA | AVX-512F |
|---:|---:|---:|---:|---:|
| 1 | 0.929–0.980 | 0.932–0.999 | 0.900–1.000 | 0.861–0.994 |
| 2 | 0.953–1.998 | 0.900–1.598 | 0.951–1.770 | 0.952–1.795 |
| 3 | 0.951–1.501 | 0.891–1.351 | 0.933–1.426 | 0.898–1.422 |
| 4 | 1.305–3.687 | 0.949–1.644 | 1.268–2.768 | 1.278–2.890 |
| 5 | 1.209–2.412 | 0.924–1.467 | 1.206–2.063 | 1.142–2.122 |
| 6 | 1.221–2.976 | 0.956–1.660 | 1.211–2.403 | 1.202–2.484 |
| 7 | 1.172–2.335 | 0.941–1.524 | 1.170–2.012 | 1.148–2.052 |
| 8 | 1.511–5.529 | 0.963–1.670 | 1.276–2.887 | 1.376–4.017 |
| 9 | 1.372–3.605 | 0.991–1.561 | 1.240–2.389 | 1.321–2.915 |
| 10 | 1.374–4.025 | 1.000–1.673 | 1.240–2.611 | 1.319–3.150 |
| 11 | 1.326–3.176 | 0.987–1.586 | 1.212–2.308 | 1.283–2.664 |
| 12 | 1.488–4.648 | 0.999–1.682 | 1.281–2.938 | 1.349–3.473 |
| 13 | 1.422–3.637 | 0.986–1.603 | 1.252–2.563 | 1.306–2.939 |
| 14 | 1.383–3.940 | 0.996–1.683 | 1.254–2.723 | 1.314–3.109 |
| 15 | 1.321–3.309 | 0.986–1.614 | 1.232–2.446 | 1.271–2.730 |
| 16 | 1.599–5.815 | 0.992–1.684 | 1.283–2.956 | 1.377–4.101 |
| 17 | 1.548–4.462 | 0.985–1.621 | 1.260–2.651 | 1.348–3.389 |
| 256 | 1.675–6.200 | 0.981–1.691 | 1.291–3.030 | 1.383–4.201 |
| 4096 | 1.680–6.197 | 0.982–1.692 | 1.292–3.012 | 1.377–4.210 |

## Reproduction

Measured 2026-12-28 on library revision `05487767081e03c13908ee90ce21b390409085eb`
(v0.1.4) with the accompanying benchmark. Rust 1.101.0, release, one codegen
unit, Fedora 45 Linux 7.3.9, Intel Core i9-10920X (Cascade Lake, microcode
0x5003901), 32 KiB L1D and 1 MiB L2 per core, 19.25 MiB shared L3. Isolated
CPU 2 with sibling 14 offline, performance governor, min/max 3 GHz, turbo
permitted. One-second samples reported 3 GHz, package 68–83 °C and one-minute
load 17.18–19.41. Core and package throttle counts stayed at 0 and 71.
Other cores were busy. The timed workers ran sequentially, after the benchmark builds and path counts.

Use a native x86-64-v4 host. Record source, compiler, CPU topology,
affinity, power settings, frequency, temperatures, throttling and load.
Keep raw observations and failed attempts under `target/` through review.

~~~sh
set -eu
unset CARGO_ENCODED_RUSTFLAGS
mkdir -p target
out=$(mktemp -d target/inverse.XXXXXXXX)
here=$PWD/crates/reference/measurements/asin-asinh-atan2-x86
python3 -B -m unittest discover -s "$here"
for spec in 'sse2 x86-64 simd' 'avx2 x86-64-v3 simd' 'avx512 x86-64-v4 simd' 'dispatch x86-64-v3 simd,std'; do
    set -- $spec
    RUSTFLAGS="-C target-cpu=$2" cargo build --release --locked --target-dir "$out/$1" \
        -p morphiq-numerics-reference --bin bench-batched --features "$3"
    bin="$out/$1/release/bench-batched"
    "$bin" --inverse-bits > "$out/$1.bits"
    cmp "$out/sse2.bits" "$out/$1.bits"
    objdump -Cd "$bin" > "$out/$1.asm"
done
(cd "$out" && sh "$here/paths.sh")
sha256sum "$out"/*.bits "$out"/*/release/bench-batched
for mode in sse2 avx2 avx512 dispatch; do
    taskset -c 2 "$out/$mode/release/bench-batched" --inverse > "$out/$mode.csv"
    python3 "$here/summarize.py" < "$out/$mode.csv" > "$out/$mode.summary"
done
~~~

The four bit dumps shared SHA-256
`b801b3ec4b28dfd3f0e6f4f49a5b0d173cde35edbaa0f1ef46cacac753bd9d72`.
The timing mode checks scalar equality at each length before timing. The
input arrays and output start at offsets 0, 1,024 and 2,048 modulo 4,096
to keep placement constant. Each pass uses the longest prefix divisible
by the length (1–17, 256 or 4,096), with no partial call. After warmup
and calibration to about 1 ms on the slower arm, 11 rounds run scalar,
slice, slice, scalar with equal work. Each CSV row records pool, length,
round, zero-based position, total elements and elapsed nanoseconds.

Average each arm within a round and compute the scalar/slice ratio before
taking medians and inclusive quartiles. Inspect any arm or ratio with
IQR above 10% of its median or drift over 5% between the first and last
three-round medians. Repeat the full matrix once if throttling occurs or
more than 10% of cells need inspection. None of 684 cells triggered inspection.
No equivalence threshold or timing gate follows from these observations.
