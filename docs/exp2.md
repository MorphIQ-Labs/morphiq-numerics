# `exp2`: correctly rounded radix-2 exponential

`morphiq_numerics::elementary::exp2` (`crates/morphiq-numerics/src/exp2/`)
follows this derivation. Its first two stages share `exp`'s 512-entry table
and polynomial kernels. An exact dyadic reduction replaces `exp`'s reduction.
Undecided arguments and the range edges use the 128-entry double-word and
`Q128` fallback described in §2–§4.

`exp2(x)` returns `2^x` rounded to nearest, ties to even, for every binary64
`x`, subnormal results included. `2^n` is exact for every integer `n` where it
is representable.

## Sources

- **[LM]** V. Lefèvre, J.-M. Muller, "Worst cases for correct rounding of the
  elementary functions in double precision", revised 2003: Property 3 and
  Table 6.
- **[exp]** [exp.md](exp.md) §8: the table `2^(j/128)`, the fast value, the
  rounding test and the `Q128` accurate path of `exp`'s fallback.

## 1. Specification

| Input | Result | Why |
|---|---|---|
| NaN | NaN | |
| `x ≥ 1024` | `+∞` | the least `x` whose result rounds to `+∞` (*generated*) |
| `x ≤ −1075` | `+0` | the greatest `x` whose result rounds to `+0` (*generated*) |
| `x` between `−0x1.71547652b82fep−54` and `0x1.71547652b82fdp−53` | `1` | `2^x` rounds to 1 there (*generated*) |
| otherwise | `RN(2^x)` | §2–§4 |

`generators/exp2_reference.py` derives the thresholds by bisection with the
interval oracle. Its fixture `crates/reference/fixtures/exp2.json` is the test
reference.

**Accuracy needed.** [LM] Property 3: an approximation within mantissa
distance `2^−113` of `2^x` rounds correctly, over the whole range. Relative
error below `2^−114` suffices ([LM] footnote 10).

## 2. Reduction and stages

### 2.1. The 512-entry stages

For `2^−55 ≤ |x| < 1016`, let `n = RN_int(512x)`, `j = n mod 512`,
`k = n >> 9`, and `d = x − n/512`. Multiplication by 512 and subtraction
are exact; `|d| ≤ 2^−10`, and `d` is zero or at least `2^−62` in magnitude.
Thus `2^x = 2^k · 2^(j/512) · exp(d ln 2)`.

Stage A evaluates [exp.md](exp.md) §5 at `RN(d·LN2_HI)`. Its absolute
unscaled error is at most `302·2^−69 + 2^−63`; the second term covers replacing
`ln 2` by its leading word. The interval-test budget is `2^−59`.

Stage B uses the compensated product and a split on the `2^−40` grid:

```
(p, e) = two_prod(d, LN2_HI)
rl = RN(e + RN(d·LN2_LO))
rh = RN(RN(p + 6144) − 6144)
rt = RN((p − rh) + rl)
```

The product's error-free-transform domain and the exact subtraction `p − rh`
are proved. `|rh| ≤ 0.000678`, `|rt| ≤ 2^−40`, and
`|rh + rt − d ln 2| ≤ 2^−93`, meeting the shared stage B's reduction contract.
Its error is at most `209·2^−78`, with interval-test budget `2^−70`.
Both stages use [exp.md](exp.md) §7's test and exact normal scaling.

`formal/exp/Exp2Stages.v::exp2_stages_ok` proves the screened binary64
computation end to end: every accepted value is `RN(2^x)`. The reduction,
product, constants and shared exponential evaluations are dependencies of
that theorem, rather than assumptions about the inputs to a certificate.
The old reduction below is reached only if both stages decline or the
argument lies outside the screen.

### 2.2. Fallback reduction

`n = RN_int(128·x)`, computed as `(128·x + S) − S` with `S = 1.5·2^52`.
`128·x` is exact, and `|n| ≤ 137,600`. Then:
- `j = n mod 128` and `k = (n − j)/128`;
- `r = x − n/128`, so `|r| ≤ 1/256`.

`r` is exact: `n/128` is exact, and for `n ≠ 0` the subtraction is exact by
Sterbenz's lemma, since `x` and `n/128` are within a factor of 2. For `n = 0`,
`r = x`. So `2^x = 2^k · 2^(j/128) · e^(r·ln 2)`, with `|r·ln 2| ≤ 0.0027076`.
That's within [exp] §8.1's range for its reduced argument, `|r| ≤ 0.0027077`.

## 3. Fast path

`r·ln 2` as a double-word:
```
(p, e) = two_prod(r, LN2_HI)           exact
(r_hi, r_lo) = two_sum(p, RN(e + RN(r·LN2_LO)))
```
- `LN2_HI` is `RN(ln 2)`, and `LN2_LO = RN(ln 2 − LN2_HI)`. Together they're
  within `2^−109.9` of `ln 2` relatively (*generated*:
  `generators/radix_constants.py`).
- The error against the exact `r·ln 2` is below `2^−113` (*certified*:
  `formal/exp2/reduction.g`, proves `2^−114.57`). That's [exp]'s reduction
  budget.
- `|r_lo| ≤ 2^−62`.
- `two_prod`'s domain holds: `r` is `0` or at least `2^−60` in magnitude.
  For `n ≠ 0`, `|x| ≥ 2^−8`, so `x` and `n/128` lie on the `2^−60` grid;
  for `n = 0`, `r = x`, and the entry screen excludes `|x| < 2^−55`.
  The predecessor of `1/128` attains `r = −2^−60`.

Then [exp] §8.2's fast path at `(r_hi, r_lo)` and `j` gives `Y`, within
`ε₁ = 2^−69` of `2^(j/128 + r)` (`formal/exp/fast.g`). [exp] §8.3's rounding test
returns `y_hi·2^k` for `k ≥ −1021`.

## 4. Accurate path

`r·ln 2` in `Q128`: `r` converts exactly, and the product with `ln 2` (*generated*,
relative error below `2^−129.4`) is truncated. So its absolute error is below
`2^−126·|r| ≤ 2^−134`. Then [exp] §8.4's series, table product and scaling give
`2^x`.
- The series and product contribute below `2^−124`, as in [exp].
- The argument's error, `2^−134`, contributes below `2^−133.9`.

The total relative error is below `2^−123.9`, against `2^−114` needed (§1), so
rounding once rounds `2^x` correctly. `2^n` for an integer `n` gives `r = 0`,
`j = 0` and an exact result on both paths.

## 5. Certificates, generators and tests

| Artifact | Establishes |
|---|---|
| `generators/radix_constants.py` | `LN2_HI`, `LN2_LO`, `ln 2` in `Q128`, with their errors (`src/exp2/tables.rs`) |
| `formal/exp/Exp2Constants.v`, `Exp2Reduction.v`, `Exp2Product.v`, `Exp2Stages.v` | binary64 stages, generated constants and end-to-end rounding theorem |
| `formal/exp/Exp2FallbackReduction.v`, `Exp2FallbackAccurate.v` | exact fallback reduction and `1097·2^−134` relative error of its Q128 result |
| `formal/exp/Exp2FallbackProduct.v`, `Exp2FallbackFast.v`, `Exp2Fallback.v` | double-word reduction, fast-path rounding test, and final Q128 rounding |
| `formal/exp/Exp2Range.v`, `Exp2ThresholdConstants.v`, `Exp2Thresholds.v`, `Exp2.v` | generated entry thresholds, overflow and underflow, rounding to one, and the composed public-entry theorem |
| `generators/radix_certificates.py` | writes `formal/exp2/reduction.g` from those errors |
| `formal/exp2/reduction.g` (Gappa 1.4.1) | the reduction, within `2^−113` |
| `generators/exp2_reference.py` | the fixture: [LM] Table 6, thresholds, integers, special values, random arguments, and 1,200 values to 192 bits; generated Coq threshold encodings |

Every certificate's Coq proof is also built, with each rewriting hint proved, by the formal job ([exp.md](exp.md), gates).

The binding `formal/exp2/binding.sha256` covers this document, the constants,
the certificate and the source.

**Checked by:**
- `crates/reference/tests/exp2.rs`: all 4,049 fixture cases, bit for bit.
- `src/exp2/tests.rs`:
  - every unrounded result within its bound, against the 192-bit values;
  - both stage error bounds against the independent 192-bit values, and
    table-boundary/midpoint neighbors across the exponent range;
  - the stages against the accurate path on 2^20 arguments: 8 fall through
    both stages on the fixed-seed uniform sample over `(−1016, 1016)`;
  - the fallback fast path alone against the accurate path on 2^20 arguments. It
    sends `2^−15` of them to the accurate path, as `exp` does.
- The extracted binary64 stage transcription against the Rust stage result,
  including the screen edges and arbitrary encodings, in the internal cross-check.
- The determinism digest's `exp2` section on every target.

`exp2_fallback_accurate_bound` proves the unrounded Q128 bound for every
finite binary64 `x` with `2^−55 ≤ |x| ≤ 1075`. It composes the exact reduction,
the generated Q128 `ln 2` bound, Q128 multiplication and `ExpAccurate.accurate_bound`.
The theorem does not assume the reduction's table index or scale: both are
computed from the input. Its transcription is extracted and compared bit for
bit with Rust's actual fallback, including both signs, every table index,
nearest-integer ties, entry thresholds and finite inputs outside that proof
domain. The formal gate audits its axioms and binds the source and proof files.
`exp2_fallback_fast_ok` composes the exact reduction, the double-word product
bound, the shared `ExpFast.fast_reduced_ok` evaluation and
`fast_decide_scaled_ok` rounding/scaling theorem. The accurate path rounds once
through `Q128.to_f64_ok`; `exp2_fallback_ok` combines both paths.

`exp2_entry_finite` composes the public comparisons, binary64 stages and fallback.
Its explicit hypothesis is [LM]'s worst-case midpoint separation, expressed as
`midpoint_far (exp (x·ln 2)) (2^−113)` for `−1075 < x < 1024`; the published
worst-case search is not re-proved in Coq or introduced as an axiom. Subject to
that hypothesis, every finite input below 1024 returns a finite result equal
to `RN(2^x)`. Inputs at or above 1024 return positive infinity, with exact
`2^x ≥ 2^1024`. The threshold proof handles the underflow tie at −1075 and the
exclusive upper boundary of the interval rounding to one, using its binary64
predecessor. Separate entry theorems fix the positive zero below underflow,
positive results above it, signed-zero inputs, infinities and NaN preservation.

The internal cross-check extracts the entire entry, the fallback double-word
value and its optional fast result, as well as the unrounded Q128 fallback.
It compares them bit for bit against Rust on all fixture inputs, arbitrary
encodings, both one-screen boundaries, subnormal results, every reduction
index and selected fast-test rejections. The formal gate audits the composed
theorems and binds all source and proof files.

## Batched evaluation

`elementary::exp2_slice` returns the scalar function's bits for every
element. With `simd`, both 512-entry stages run in lanes, including the
compensated stage B reduction. Screened and undecided arguments use the
scalar fallback. The operation sequence, FMA domain, backend equivalence
tests and same-host measurements are documented in [lanes.md](lanes.md).
The scalar proof coverage and numerical contract above are unchanged.

## Assurance

Labels and the assumptions every proof makes: [assurance.md](assurance.md).

| Guarantee | Level | Theorem or evidence | Assumes |
| --- | --- | --- | --- |
| nearest binary64 to `2^x`, `+∞` for `x ≥ 1024` | proved, cited | `Exp2.exp2_entry_finite` | [LM] distance `2^−113` |
| `2^n` exact for integer `n` where representable | proved, cited | the row above | the same |
| `+0` for `x ≤ −1075` | proved | `Exp2.exp2_entry_zero`, `ExpPublished.exp2_entry_positive_zero` | — |
| NaN, `±∞`, `±0` | proved | `Exp2.exp2_entry_nan`, `exp2_entry_infinities`, `exp2_entry_signed_zeros` | — |
| slices return the scalar bits | proved (driver segmentation tested) | `LaneExp2.exp2_slice_ok` | — |
