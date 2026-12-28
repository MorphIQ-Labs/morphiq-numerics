# `sqrt`

`morphiq_numerics::elementary::sqrt` (`crates/morphiq-numerics/src/sqrt.rs`) is
IEEE 754's `squareRoot` (§5.4.1) in binary64, rounded to nearest with ties to
even. The crate is `no_std` and never calls a platform library, so it computes
the root in integer arithmetic.

## Specification

| Input | Result |
|---|---|
| NaN, `−∞`, any `x < 0` | NaN |
| `±0` | `±0` |
| `+∞` | `+∞` |
| finite `x > 0` | `RN(√x)` |

## Derivation

1. **Normalize.** Finite `x > 0` is `m·2^e` with `2^52 ≤ m < 2^53`; a subnormal
   is shifted into that range. If `e` is odd, `m` doubles and `e` drops by one,
   so `e` is even and `2^52 ≤ m < 2^54`.
2. **Integer root.** `R = m·2^54` lies in `[2^106, 2^108)`. The binary
   digit-by-digit method gives `s = ⌊√R⌋` and the remainder `R − s²` exactly,
   in `u128`. `s` lies in `[2^53, 2^54)`, so `√x = (√R)·2^((e − 54)/2)` has
   `s`'s 54 bits as its leading bits.
3. **Round.** The top 53 bits of `s` are kept. The last bit of `s` is the
   rounding bit, and a nonzero remainder is the sticky bit. A tie would need
   `s` odd with `s² = R`, but `R` is even, so there are no ties; the rule is
   implemented whole anyway. A carry to `2^53` moves to the next binade.
4. **Range.** `√(2^−1074) = 2^−537` and `√(2^1024) = 2^512`, so the result is
   always normal and finite.

## Hardware

The integer derivation above is the reference and the whole implementation of the
public `sqrt`, which is a `const fn`. Inside the crate, kernels that take a square
root through `exact::sqrt` supply a finite nonnegative argument. This includes
`asin`'s complement, `asinh`'s logarithmic form and their lanes, the strong and
fast normal-pair radii, and both endpoints of `FiniteInterval::checked_sqrt`.
The internal helper uses the hardware instruction when
`std` is on and the target has one (x86-64 `sqrtsd`, aarch64 `fsqrt`, WebAssembly
`f64.sqrt`), and this module otherwise.

This costs the determinism claim nothing, and the rule is general: IEEE 754
requires `squareRoot` (§5.4.1), `fusedMultiplyAdd` and the other operations of §5
to be correctly rounded, so every conforming implementation returns the same bits.
Only the transcendental functions differ between platforms, and those the crate
never takes from one. An operation the standard fixes may therefore run on
hardware where the build has it, with the integer or error-free-transform
implementation as the reference and the fallback; one the standard does not fix may
not. A NaN's sign and payload are not fixed by the standard, so the hardware path
is for arguments that are never NaN.

### Survey

Every operation IEEE 754 §5 fixes, against what the crate does in software:

| Operation | In the crate | Disposition |
|---|---|---|
| `+ − × ÷` | the platform's | nothing to change |
| `squareRoot` | the integer root; now `exact::sqrt` in `asin`, `asinh`, their lanes, strong and fast `normal_pair` and `FiniteInterval::checked_sqrt` | hardware where the build has it; the public `sqrt` stays the `const fn` integer root |
| `fusedMultiplyAdd` | Dekker's product in `eft::two_prod`; `eft::two_prod_d` (hardware on aarch64 and FMA builds) in `asin`, `asinh`, `atan2`, `erfcx`, the normal functions | each further site needs its own proof that its arguments are in `two_prod`'s domain (§2 of [lanes.md](lanes.md)); about 15 modules still call the public `two_prod` or `DoubleWord::mul`/`mul_f64`/`product`, listed by `grep two_prod`, and are the next candidates |
| `roundToIntegralTiesToEven` | the `1.5·2^52` shifter in `exp`, `exp2`, `expm1`, `trig`, `erfcx`, the normal functions, `asin` and `atan2` | kept: x86-64 has no baseline instruction (`roundsd` is SSE4.1), the lane backends have no such operation, and the shifter is two additions on every target with the same bits |
| `scaleB`, `copySign`, `abs`, `negate` | powers of two built from their bits; bit operations | no baseline hardware instruction, or already one operation |
| `nextUp`, `nextDown`, `logB` | bit operations in `ulp` | exact and trivial; `core` has `next_up`/`next_down` |
| conversions to and from integers | `as` | native |
| `remainder`, `minNum`, `maxNum` | not used | |

No other operation the standard fixes is implemented in software. Everything else in
the crate that is not a binary64 operation (`Q128`, `Q256`, the Coq-checked integer
limbs) is not one IEEE 754 defines.

Checked by `exact::tests`, which compares the hardware root with the integer one
on 800,000 encodings (every binade, the neighbourhood of exact squares, subnormals,
infinity), and by the determinism digest, whose value is the same with and without
the hardware path on aarch64 and x86-64
([determinism.md](determinism.md)).

### Native caller measurements

On an Intel Core i9-10920X the hardware route reduced the median time of
every measured caller that used it. The interval took about 10 ns for both
endpoints, down from 311–312 ns. The strong normal pair gained less than
the fast pair because the rest of the strong computation costs more.
`Moments2::standard_error` uses the hardware route for its interval and
still calls public `sqrt` for the central estimate.

The [paired experiment](../scripts/bench_sqrt/README.md) compared v0.1.4
(`05487767081e03c13908ee90ce21b390409085eb`) against an integer-only
substitution in the internal helper. Each pair used Rust 1.101.0 release,
one codegen unit, `simd,std`, and the same target CPU (x86-64-v3 or
x86-64-v4). Both allow AVX-512F runtime dispatch on this host. Each row
uses 4,096 elements, including one output pair per normal draw. The signed
`asinh` pool draws from [−8, 8). The other inverse pools match the
[native inverse-function comparison](../crates/reference/measurements/asin-asinh-atan2-x86/README.md).

Fedora 45, Linux 7.3.9, microcode 0x5003901, 32 KiB L1D and 1 MiB L2 per
core, 19.25 MiB shared L3. CPU 2 was isolated with sibling 14 offline,
performance governor, min/max 3 GHz and turbo permitted. One-second samples
showed 3 GHz, package 77–83 °C, one-minute load 47.51–48.90 and no new
core or package throttling. Other cores were busy. No cell triggered the
procedure's spread or drift checks.

Each time is a median in ns/result over 21 paired rounds. The last column
gives the median integer/hardware ratio and its inclusive quartiles.
Ratios below one favor the integer build. Controls include both series,
large `asinh`, `atan2` and the public root. Their variation includes a
0.6% higher public-root time on v4 and about 5% lower scalar `asin` series
time on both products. Those paths do not call the internal root on these
inputs, so their differences cannot establish a hardware-root benefit.

#### x86-64-v3

| Caller and pool | Integer | Hardware | Paired ratio [Q1, Q3] |
|---|---:|---:|---:|
| `asin_domain_scalar` | 103.19 | 59.66 | 1.731 [1.723, 1.736] |
| `asin_domain_slice` | 75.16 | 28.71 | 2.619 [2.612, 2.621] |
| `asin_complement_scalar` | 263.09 | 107.11 | 2.456 [2.454, 2.462] |
| `asin_complement_slice` | 200.78 | 46.47 | 4.318 [4.310, 4.322] |
| `asin_series_scalar` | 26.95 | 25.58 | 1.056 [1.053, 1.060] |
| `asin_series_slice` | 15.27 | 15.28 | 1.000 [0.995, 1.003] |
| `asinh_series_scalar` | 24.64 | 24.23 | 1.018 [1.013, 1.021] |
| `asinh_series_slice` | 14.65 | 14.60 | 1.004 [1.001, 1.010] |
| `asinh_middle_scalar` | 279.42 | 130.63 | 2.137 [2.135, 2.151] |
| `asinh_middle_slice` | 175.58 | 22.10 | 7.944 [7.936, 7.957] |
| `asinh_large_scalar` | 111.68 | 110.76 | 1.008 [1.006, 1.010] |
| `asinh_large_slice` | 27.41 | 27.32 | 1.004 [1.003, 1.006] |
| `asinh_signed_scalar` | 277.38 | 126.04 | 2.200 [2.198, 2.206] |
| `asinh_signed_slice` | 171.05 | 18.39 | 9.294 [9.283, 9.332] |
| `atan2_unit_scalar` | 87.30 | 87.37 | 1.001 [0.996, 1.010] |
| `atan2_unit_slice` | 30.12 | 29.98 | 1.005 [1.001, 1.006] |
| `atan2_far_scalar` | 50.09 | 49.70 | 1.007 [1.002, 1.013] |
| `atan2_far_slice` | 22.41 | 22.47 | 0.998 [0.997, 1.001] |
| `normal_pair` | 480.38 | 327.33 | 1.468 [1.467, 1.469] |
| `fast_pair` | 179.70 | 20.06 | 8.955 [8.937, 8.989] |
| `fast_pair_slice` | 179.66 | 19.33 | 9.300 [9.268, 9.321] |
| `interval` | 311.65 | 9.96 | 31.292 [31.114, 31.327] |
| `standard_error` | 701.55 | 386.63 | 1.815 [1.814, 1.818] |
| `public_sqrt` | 153.99 | 154.02 | 0.997 [0.994, 1.003] |

#### x86-64-v4

| Caller and pool | Integer | Hardware | Paired ratio [Q1, Q3] |
|---|---:|---:|---:|
| `asin_domain_scalar` | 98.62 | 55.37 | 1.783 [1.776, 1.785] |
| `asin_domain_slice` | 72.25 | 26.57 | 2.721 [2.713, 2.730] |
| `asin_complement_scalar` | 255.63 | 98.50 | 2.595 [2.588, 2.609] |
| `asin_complement_slice` | 194.91 | 40.60 | 4.798 [4.790, 4.806] |
| `asin_series_scalar` | 23.40 | 22.29 | 1.050 [1.045, 1.056] |
| `asin_series_slice` | 12.81 | 12.61 | 1.014 [1.009, 1.018] |
| `asinh_series_scalar` | 21.82 | 21.21 | 1.031 [1.022, 1.039] |
| `asinh_series_slice` | 11.94 | 11.83 | 1.009 [1.003, 1.012] |
| `asinh_middle_scalar` | 277.28 | 128.28 | 2.162 [2.158, 2.168] |
| `asinh_middle_slice` | 174.70 | 20.83 | 8.394 [8.365, 8.422] |
| `asinh_large_scalar` | 108.26 | 107.22 | 1.009 [1.008, 1.013] |
| `asinh_large_slice` | 24.65 | 24.61 | 1.002 [1.001, 1.004] |
| `asinh_signed_scalar` | 275.87 | 124.39 | 2.216 [2.213, 2.220] |
| `asinh_signed_slice` | 171.27 | 18.06 | 9.494 [9.468, 9.511] |
| `atan2_unit_scalar` | 82.12 | 82.08 | 1.001 [0.997, 1.005] |
| `atan2_unit_slice` | 27.97 | 27.85 | 1.005 [1.002, 1.006] |
| `atan2_far_scalar` | 47.99 | 47.96 | 1.001 [0.997, 1.004] |
| `atan2_far_slice` | 21.96 | 21.81 | 1.007 [0.999, 1.010] |
| `normal_pair` | 464.19 | 311.47 | 1.491 [1.487, 1.493] |
| `fast_pair` | 174.00 | 11.11 | 15.657 [15.522, 15.723] |
| `fast_pair_slice` | 172.13 | 11.13 | 15.475 [15.368, 15.545] |
| `interval` | 311.37 | 9.98 | 31.193 [31.140, 31.298] |
| `standard_error` | 714.36 | 386.07 | 1.851 [1.849, 1.855] |
| `public_sqrt` | 152.89 | 153.80 | 0.994 [0.990, 0.997] |

All 24 output sets and the committed determinism digest matched across
the four timed builds and three `simd` builds without `std` (x86-64, v3,
v4). Hardware builds emitted square-root instructions at the internal
callers. The integer variants and the three builds without `std` emitted
none. AArch64 library assembly contained `fsqrt` with `simd,std` and none
with `simd` alone. These timings cover only the Intel host. The
[older M1 Pro results](../crates/reference/measurements/asin-asinh-atan2-m1pro/README.md)
predate the internal hardware route.

## Proof

The derivation is machine-checked in Coq (`formal/binary64`, run by
`scripts/check_formal.sh`):

- **`Isqrt.v`**: `isqrt_correct`. The transcribed digit-by-digit loop, with its
  starting-bit search, returns `⌊√r⌋` and `r − ⌊√r⌋²` for every
  `0 < r < 2^128`. The loop invariant: before the digit of weight `4^k`, the
  root register holds `y·4^(k+1)` and the remainder `r − y²·4^(k+1)`, for
  `y = ⌊√(r / 4^(k+1))⌋`.
- **`SqrtRound.v`**: `round_sqrt`. For `2^52 ≤ m < 2^54` and even `e`, rounding
  `√(m·2^e)` to nearest-even gives step 3's significand at exponent
  `(e − 54)/2 + 1`.
- **`SqrtAlgorithm.v`**: `sqrt_rs_ieee`. The transcription of `sqrt.rs`
  (`sqrt_rs`: normalize, root, round, assemble) equals Flocq's correctly
  rounded `b64_sqrt` at `mode_NE` for every binary64 input. The special
  values are taken from `b64_sqrt` in the transcription, and the cross-check
  compares the Rust code with them.
- **`IEEE64Sqrt.v`**: `sqrt_ieee`. `b64_sqrt` is the binary64 rounding of `√x`,
  finite exactly for finite `x ≥ 0`.

All four are in the axiom audit, which requires exactly the classical axioms of
`formal/axioms.expected`.

## Checked by

- **Cross-check:** `scripts/check_formal.sh` extracts the transcription
  `sqrt_rs` to OCaml and compares it with the Rust `sqrt` bit for bit on the
  cross-check corpus: 4,000 arbitrary encodings (both signs, subnormals,
  infinities, NaNs) and 4,000 positive arguments. That ties the proved
  transcription to the code that ships.
- **Exact rounding tests** (`src/sqrt/tests.rs`): `(r − ulp/2)² < x < (r + ulp/2)²`
  in exact arithmetic on 100,000 random encodings and on 120,000 arguments next
  to `y²` and `y·next_up(y)`, where the root lies just beside a binary64
  number or a midpoint; exact squares return their root; special values.
- **Binding:** `formal/binding.sha256` covers `sqrt.rs` and the proofs, so a
  change to either fails until the proofs are rerun.
- **Determinism digest:** the `sqrt` section on every target.

## Assurance

Labels and the assumptions every proof makes: [assurance.md](assurance.md).

| Guarantee | Level | Theorem or evidence | Assumes |
| --- | --- | --- | --- |
| nearest binary64 to `√x`, finite exactly for `x ≥ 0` | proved | `SqrtAlgorithm.sqrt_rs_ieee`, `IEEE64Sqrt.sqrt_ieee` | — |
| NaN, `−0`, negative and infinite arguments | proved of the model, compared | the model takes Flocq's `b64_sqrt` there | — |
