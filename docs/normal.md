# Standard-normal density and distribution

This document covers five scalar functions in `normal` and their matching
`_slice` functions. The module also exports [`erfcx` and `erfcx_slice`](erfcx.md)
and the scalar [`log_norm_pdf`](log_norm_pdf.md).

| Function | Exact real target |
|---|---|
| `norm_pdf(x)` | `φ(x) = exp(-x²/2) / sqrt(2π)` |
| `norm_cdf(x)` | `Φ(x) = 1/2 + integral_0^x φ(t) dt` |
| `norm_ccdf(x)` | `Φ(-x)` |
| `norm_cdf_centered(x)` | `integral_0^x φ(t) dt` |
| `log_norm_cdf(x)` | `ln(Φ(x))` |

The centered function retains small differences from one half. The CCDF
retains small upper-tail probabilities. Log-CDF retains negative-tail
information after the probability itself would underflow, and small negative
logarithms after the CDF itself would round to one.

The probability identities follow by substituting `t=x/sqrt(2)` in the
[error-function definitions, DLMF §7.2](https://dlmf.nist.gov/7.2).

## Numerical contract

A fast result is returned only when its computed error bound fits one
binary64 rounding cell. Ordinary compositions compare the rounded interval
endpoints; the negative far tail tests the distance to the nearer midpoint.
The accepted result is correctly rounded,
nearest with ties to even. Otherwise the original binary64 argument enters
an integer-significand Q256 composition. No whole-domain correct-rounding
claim is made: there is no established worst-case separation result for these
compositions in this repository.

For a finite input whose result does not overflow, the returned value
has the form `f(x)*(1+d)+a`, with the uniform bounds
`abs(d) <= 2^-53 + 2^-111` and `abs(a) <= 2^-1075`.
The absolute term includes gradual underflow. Tighter fallback bounds are:

| Composition | Relative error before final rounding | Bound on `abs(d)` after rounding |
|---|---|---|
| PDF, regular Q256 path | `2^-237` | `2^-53 + 2^-236` |
| Centered CDF, `abs(x) <= 1/2` | `2^-247` | `2^-53 + 2^-246` |
| CDF, `abs(x) <= 1/2` | `2^-246` | `2^-53 + 2^-245` |
| Negative CDF tail, or reflected CCDF tail | `2^-115` | `2^-53 + 2^-114` |
| Outer CDF and centered CDF complements | `2^-112` | `2^-53 + 2^-111` |
| Log-CDF, `abs(x) <= 1/2` | `2^-229` | `2^-53 + 2^-228` |
| Positive and negative outer log-CDF | `2^-112` | `2^-53 + 2^-111` |

`NormalPublicEntry.normal_public_contract` and
`normal_ccdf_public_contract` compose the actual scalar dispatch, fast
acceptance, Q256 fallback, saturation and nonfinite cases. For the CDF,
`NormalCdfRn.norm_cdf_rn` keeps the single final rounding: on every finite input
the result is `RN(Z)` with `abs(Z - Phi(x)) <= 2^-112 Phi(x)`.

Every row has the additional absolute term `abs(a) <= 2^-1075`. The far-tail
Q256 composition has the tighter pre-rounding bound `2^-222` for
`23 <= abs(x) <= 38.6`. Tiny PDF inputs and the saturation screens have
separate rounding proofs.

NaN encodings are returned unchanged. Both signed zeros give the same PDF,
CDF and CCDF values; centered CDF preserves the zero sign, and log-CDF gives
correctly rounded `-ln(2)`.

| Input | PDF | CDF | CCDF | Centered CDF | Log-CDF |
|---|---|---|---|---|---|
| `-infinity` | `+0` | `+0` | `1` | `-1/2` | `-infinity` |
| `+infinity` | `+0` | `1` | `+0` | `+1/2` | `-0` |

Underflowed centered results retain the input sign; underflowed log-CDF
results are negative zero. Slice functions require equal input and output
lengths, accept empty slices, and return exactly the scalar bits.

## Generated constants and boundaries

`generators/normal_constants.py` generates the double-word and Q256 constants,
the degree-12 fast central coefficients, degree-40 accurate central
coefficients and saturation encodings. Independent 600- and 1000-bit
calculations must agree. `ln sqrt(2π)` is generated as a double word for the
density's first stage and the normalized far log-CDF composition; the accurate
paths don't use it. The constant and threshold certificates check the encoded
dyadics against their mathematical definitions.

| Least nonnegative input reaching the screen | Encoding |
|---|---|
| PDF rounds to zero | `40434a429ac2a6bc` |
| Negative CDF tail rounds to zero; positive log-CDF rounds to `-0` | `40433e21dc3f3bd8` |
| CDF rounds to one | `402095b059d67c4d` |
| Centered CDF rounds to one half | `4020bfafe7a91e68` |
| Magnitude at which negative log-CDF overflows | `5ff6a09e667f3bcd` |

The thresholds follow from half-ulp midpoint equations, with adjacent-input
checks and monotonicity. PDF uses `φ(x)=2^-1075`; CDF-to-one uses
`Φ(-x)=2^-54`; centered-to-half uses `Φ(-x)=2^-55`. The logarithmic underflow
screen separately bounds `-ln(1-q)` at the tail-zero neighbors. Negative
log-CDF overflow includes its logarithmic correction rather than deciding
from a rounded binary64 square.

## The density's first stage

For `2^-33 <= abs(x) <= 37`, the density first tries a lean stage that
decides about 99.2% of arguments (measured over 12 million uniform arguments
on six ranges). It writes

```
φ(x) = exp(-x²/2 - ln sqrt(2π)),
```

forms `h + l = -x²/2` exactly (`two_prod`), subtracts the generated
`ln sqrt(2π)` double word with a TwoSum on the high words and one rounded
addition of the low words, and evaluates exp's stage A at the resulting
double-word argument `s + se` ([exp.md](exp.md) §5a). `|s| < 704` and
`|se| <= 2^-42`. The argument is within `2^-95` of `-x²/2 - ln sqrt(2π)`:
the low words' two roundings (`2^-97`, `2^-96`) and the constant's
certified `2^-105`. Stage A's result is then within
`23·2^-65 + 2^-92` of `φ(x)/2^k`, and the rounding test of
[exp.md](exp.md) §7 takes `E = 1.75·2^-61`, which covers that and the
test's own `2^-63`. A result it returns is `RN(φ(x))`
(`NormalDensityFirst.normal_density_first_ok`); every other argument
continues to the fast composition below, and the public model
(`NormalPublicModel.normal_regular64`) tries the stages in the code's
order.

Because both stages return only `RN(φ(x))` when they return, the first
stage changes no result. It removes the double-word exponential's stage B
and the double-word multiplication by `1/sqrt(2π)` from the common path.

The SIMD kernel runs the same stage in every lane (`lanes::density_first`),
with the scalar operation sequence and rounding test. A lane it does not decide
takes the scalar function, so the lanes have no second density stage. That is
proved lane by lane (`LaneNormalPdf.pf_lane`, `pf_entry`; [lanes.md](lanes.md)).

The fast composition behind the first stage keeps the explicit product by
`1/sqrt(2π)`. Only the arguments the first stage leaves undecided reach it.
Folding the constant there would save one double-word product on under 1% of
calls, and would need its own error bound: the shifted argument's low word
is bounded by `2^-42`, beyond the `2^-44` that the double-word exponential's
theorem assumes. The finite tail beyond `abs(x) = 37` keeps the product for the same
reason; its Gaussian words also serve the CDF tail.

## The CDF family's tail first stage

For `1/2 < abs(x) <= 36`, CDF, CCDF (through CDF at `-x`) and the centered
CDF first try a lean stage on the tail `q = Φ(-a)`, `a = abs(x)`, written as

```
q = exp(-a²/2) erfcx(a/sqrt(2)) / 2.
```

`exp(-a²/2)` comes from exp's stage A at the exact double word `-a²/2`
([exp.md](exp.md) §5a) instead of stage B. The fast scaled erfcx below is
multiplied in by one exact `two_prod` of the high words and binary64 cross
terms, without a double-word product or renormalizing additions, and the
`1/2` joins the power-of-two scale. The words `qh + ql` are within
`33·2^-64` of `q` relatively (`NormalTailFirst.normal_tail_first_parts_ok`):
stage A's `23·2^-65`, erfcx's `2^-66`, the cross terms' roundings and the
scaling. CDF for `x < 0` tests `qh + ql` directly. CDF for `x > 0` and the
centered CDF form `1 - q` and `±(1/2 - q)` with an exact Fast2Sum and one
rounded subtraction. Each test takes the guard `RN(qh·2^-58)`, and the
complements add `2^-100` to cover the test's own roundings near one. The
test's scale follows `qh`'s binade, so the first stage is limited to
`abs(x) <= 36`, where `q >= 2^-960`. A result it returns is the correctly
rounded target (`NormalTailFirst.normal_tail_first_ok`); between 96% and
99.6% of tail arguments are decided (12 million uniform arguments over three
ranges), and the rest continue to the fast composition below.

## The CDF family's central first stage

For `2^-33 <= abs(x) <= 1/2`, CDF, CCDF and the centered CDF first try a
lean stage on `C(x) = Φ(x) - 1/2`, written with the central series of the
fast composition below as

```
C(x) = φ(0)·x·(1 + E(x²)),   E(z) = c1·z + z²·(c2 + z·(c3 + z·T(z))),
```

where `T` is the fast composition's degree-8 tail polynomial. Only three
quantities are carried as double words: the exact square `zh + zl = x²`
(`two_prod`), `c1·x²` (`e1h` by an exact `two_prod` of `c1`'s high word and
`zh`, `e1l` gathering its error and the cross terms) and `φ(0)·x`
(`dh` exact by `two_prod`, `dl` its error plus the constant's low word
times `x`). The rest of `E` (`e2`, at most `0.0016`) is binary64: Gappa
certifies `|e1h + e1l + e2 - E(x²)| <= 2^-60` absolutely
(`formal/normal/center_first.g`). The product `dh·e1h` is exact
(`two_prod`), the remaining cross terms are summed in binary64, and two
Fast2Sums renormalize. The words `ch + cl` are within `3.2·2^-60` of `C(x)`
relatively (`NormalCenterFirst.normal_center_first_parts_ok`): the
certificate's `2^-60`, the roundings of the remainder and the dropped
`dl·(e1l + e2)` (about `1.9·2^-60`), and the series' own truncation.

The centered CDF tests `ch + cl` directly. CDF adds `1/2` with an exact
Fast2Sum (`abs(ch) <= 0.21`) and one rounded addition of the low words.
Both take the guard `RN(abs(ch)·2^-58)`. A result it returns is the
correctly rounded target (`NormalCenterFirst.normal_center_first_ok`);
about 99.1% of CDF and 95.5% of centered-CDF arguments are decided (16
million uniform arguments over four ranges), and the rest continue to the
fast composition below.

The NEON, SSE2, AVX2 and AVX-512 kernels evaluate both first stages with the
scalar words and endpoint tests. A chunk whose lanes are all in this region
runs the central stage alone. Otherwise lanes with `2^-33 <= abs(x) <= 36`
below the saturation threshold run the stage of their region, each region's
kernel seeing a safe substitute in the other lanes; a chunk in one region
runs only that kernel. An undecided lane continues at the scalar fast
composition, without repeating the first stage, and every other lane takes
the scalar function. A chunk with one such lane, or a two-lane chunk split
between the regions, is scalar throughout. A chunk wholly in
`2^-450 <= abs(x) < 2^-33` evaluates the fast composition's linear term and
rounding test on lanes (`lanes::small`, `LaneNormalCdfTop.sm_lane`). Lane tests compare the words and
every acceptance decision with the scalar stages before checking public
results; the proof is `LaneNormalTailFirst.cs_lane` ([lanes.md](lanes.md)).

## Fast compositions

For `abs(x) <= 37`, the Gaussian factor retains both words of `-x²/2`,
evaluates the shared double-word exponential, and carries its binary scale
separately. Density multiplies the generated `1/sqrt(2π)` double word before
scaling. For `abs(x) < 2^-33`, the density rounds directly to its generated
high word.

On `abs(x) <= 1/2`, the centered integral is

```
φ(0) x sum_n>=0 (-x²/2)^n / (n! (2n+1)).
```

This is the [erf power series, DLMF 7.6.1](https://dlmf.nist.gov/7.6.E1),
with the same change of variable. The fast degree-12 polynomial uses double-word coefficients and products in
the low degrees and binary64 arithmetic in the small high-degree tail.
Below `2^-33` it uses the linear term. Non-PDF inputs below `2^-450` enter
Q256 so the double-word cross products stay inside their proved domain.
CDF adds one half in double-word arithmetic. Central log-CDF takes the
logarithm of this unrounded sum.

For positive `a > 1/2`, the tail is

```
q = Φ(-a) = exp(-a²/2) erfcx(a/sqrt(2)) / 2.
```

Argument reduction retains the low word of `a/sqrt(2)`. With
`F(z)=erfcx(z)`, its correction uses
`F'(z)=2z F(z)-2/sqrt(π)` and a bounded second-order remainder.
The derivative follows from the product rule and the
[erf derivative, DLMF 7.10.1](https://dlmf.nist.gov/7.10.E1). The final
scaling proof includes underflow of the trailing word. CDF and centered CDF
form their complements in double-word arithmetic.

Negative log-CDF uses `-a²/2 + ln(F(a/sqrt(2))) - ln(2)` directly.

The central probability and the corrected negative-tail factor through
`a = 37` both have words `h,l` with `1/1024 <= h <= 7/8` and
`abs(l) <= 2^-53`. For each, the reciprocal logarithm stage evaluates
`ln(h)` with absolute error at most `2^-65` (`normal_log_high_ieee` in `NormalLogDw.v`).
TwoSum normalizes its words exactly before adding `RN(l/h)`.
`NormalLogDw.v` bounds the division, logarithmic remainder and addition
together by `2^-83`. The central CDF lies in `[1/4,3/4]`, so the magnitude
of its logarithm is at least `0.287`. This converts the absolute error,
including the input perturbation, to the relative bound used by the
central decision (`NormalLogCentralFast.v`). The negative outer composition
retains its separate factor bound (`NormalLogErfcx.v`).

Positive log-CDF uses the existing `ln_1p` stage on `-q.hi`, corrected by
`-q.lo/(1-q.hi)`. When `q.hi < 2^-54`, it instead evaluates
`-q.hi - q.lo - q.hi²/2`; its proof includes underflow of the square.

The ordinary guard is `RN(abs(high)*2^-64)`; the log-CDF guard is
`RN(abs(high)*2^-62)`. The proofs account for guard rounding, both rounded
low-word endpoints and the final additions. `NormalFastDispatch.v` joins the
actual branch comparisons to the component acceptance theorems and the
common Gaussian targets.

### Negative far tail

For `x < -37`, write `a = -x` and `u = 1/a²`. The normalized Mills integral
`J` from the positive erfcx derivation gives

```text
ln Φ(-a) = -a²/2 - ln(a) - ln(2π)/2 + ln J(2u).
```

`NormalLogMillsIdentity.v` proves this identity. For `37 < a < 2^45`,
the square is exact in double-word arithmetic. The existing reciprocal
logarithm stage supplies `ln(a)`, and a degree-eight polynomial supplies `-ln J(2u)`.
Its coefficients follow by equating coefficients in `S' = (ln S)' S`, where
`S(u) = sum (-1)^n (2n-1)!! u^n` is the Mills asymptotic series.
`generators/normal_constants.py` derives them with exact rational arithmetic;
`generators/normal_log_tail.py` emits their proof encodings and evaluation
certificate. No external approximation coefficients are used.

The positive-real [erfc asymptotic remainder, DLMF 7.12.1](https://dlmf.nist.gov/7.12.i),
is bounded by the first omitted term. `NormalLogTailApprox.v` instantiates
the existing improper-integral remainder theorem and bounds the logarithmic
remainder. Sollya independently certifies the logarithmic polynomial fit.
Gappa includes reciprocal rounding, the squared reciprocal, rounded
coefficients, and every Horner multiplication and addition.
`NormalLogTailPolynomial.v` connects that certificate to the binary64
operations: the correction's absolute error is at most `2^-60`.
`NormalLogReciprocalStage.v` bounds that logarithm expansion by `2^-65`
absolutely and proves its normalization. `NormalLogTailModerate.v` composes
the logarithm, constant, correction and
exact square, proving relative error at most `2^-67` before the rounding test.

For `2^45 <= a < LOG_OVERFLOW`, first form `r = a * 2^-480` exactly, then
the exact double-word product `r * (-r/2)`. The logarithmic correction has
magnitude at most 1028, already proved in `NormalLogOverflow.v`; omitting it
in this scaled candidate remains within relative error `2^-67`.
`NormalLogTailSquare.v` proves the product's error-free-transform domain,
including its smallest scaled operands. `NormalLogTailHuge.v` and
`NormalLogTailScale.v` prove that the accepted high word can be multiplied
by `2^480` twice, exactly, without overflow or double rounding.

The normalized moderate candidate has proved relative error at most `2^-69`
and uses the nearest-midpoint test with guard `2^-68`. The huge branch uses
its original `2^-66` guard. The moderate bound retains the reciprocal stage’s
absolute `2^-65` logarithm error through normalization and reconstruction.

On `37 <= a < 64`, a table first stage precedes the normalized moderate
candidate. `normal_log_table.py` generates 27 degree-seven Taylor rows for
`ln(a) + ln(2*pi)/2 + P(1/a²)`, where `P` is the same eight-term Mills
correction. Half-integer centers and a bit-extracted index give an exact
residual in `[-1/2, 1/2]`. Each row is checked by Sollya and Coq to absolute
error `3*2^-52`; `log_table.g` bounds rounded Horner evaluation by
`9*2^-54`. The generated binary64 encodings are proved to have those values.
`NormalLogTableCorrection.v` composes the index, reduction and row proofs.

The first stage uses FastTwoSum to subtract the correction from the exact
half-square's high word and then adds its trailing word. `NormalLogFirst.v`
includes the Mills remainder and reconstruction, proving absolute error
`11*2^-53`. The rounded-endpoint test uses `6*2^-52`, including its own
rounding error. `NormalLogTailStages.v` proves that an undecided first stage
falls through to the normalized candidate; `a = 64` uses that candidate
directly. SIMD gathers the same coefficients and performs the same operation
sequence, sending only unresolved lanes to the second candidate.
An undecided input still enters the original Q256 composition.

## Finite underflow bands

For `37 < abs(x) < 39`, density and tail probabilities reuse the Gaussian
and scaled-erfcx mantissas. Their reduction and evaluation proofs cover
this wider interval. The public saturation screens run first, so only the
finite unsaturated PDF, negative CDF, positive CCDF and positive log-CDF
bands reach the candidate. Centered CDF and positive CDF are already
saturated there.

The candidate scales both mantissa words by `2^(k+600)`. This keeps the
leading word normal until the final grid test. `NormalFiniteScale.v`
bounds trailing-word underflow and proves the scaled expansion remains
normalized. If its high word is at least `1.5 * 2^-422`, the relative
rounding test uses guard `2^-65`; multiplication by `2^-600` is then exact.

Below that split, let `c = abs(RN(h * 2^-600))`. The binary64 subnormal
spacing is `2^-1074`, hence its half-spacing on the scaled grid is
`2^-475`. The rounded residual `(h - c * 2^600) + l` selects `c` or its
adjacent encoding. Acceptance requires the recomputed distance plus
`RN(h * 2^-65 + 2^-520)` to be strictly below `2^-475`. The absolute term
covers residual arithmetic even at zero. `NormalUnderflowCandidate.v`
and `NormalFiniteRound.v` prove this test, including zero and the normal
boundary; rejected inputs use Q256.

For positive log-CDF, the same accepted tail magnitude rounds
`-ln(1-q)`: `NormalFiniteLog.v` bounds its difference from `q` by `2q²`,
with `q <= 2^-980`, inside the shared guard. Negation produces the
negative result, including negative zero. `NormalFiniteDensity.v` and
`NormalFiniteTail.v` compose these bounds with the evaluated mantissas,
and `NormalFastDispatch.v` connects the accepted candidates to the
public function targets.

## Accurate compositions

Q256 evaluates the same identities from the original input. The central
integral uses generated degree-40 coefficients. Extended erfcx lookup
repairs a predecessor-cell crossing caused by a rounded lookup argument and
caps the table lookup immediately below 16; larger arguments use the proved
asymptotic kernel.

The normalized logarithm uses the atanh series
([DLMF 4.6.4](https://dlmf.nist.gov/4.6.E4)) with at most 100 terms.
The log-complement series ([DLMF 4.6.1](https://dlmf.nist.gov/4.6.E1))
uses at most 299 terms. Their proofs include the
actual early stopping conditions, generated reciprocals, accumulated
rounding and final conversion to binary64. Large negative log-CDF uses the
integer exponent of Q256, avoiding an overflowing binary64 square.

## SIMD and validation

The `simd` feature evaluates the same operation sequence per lane through
NEON, SSE2, AVX2+FMA and AVX-512F. Hardware FMA is restricted to the existing
proved error-free product. Saturated homogeneous vectors skip polynomial
work. Inactive lanes are replaced by safe arguments; rejected or inactive
lanes use the scalar path. Short or mixed two-lane batches can use scalar
evaluation when vector setup would not amortize.

Negative far-tail lanes use their own mask and both tail branches above.
A mixed batch keeps the ordinary lanes on their vector kernel; only rejected
far-tail lanes enter Q256. Every backend uses the scalar sequence, including
the reciprocal and the two exact scaling multiplications. The finite
underflow candidates use the same scalar scaling, adjacent-encoding
selection and rounding test on every backend. Mixed chunks keep other
eligible lanes on their own vector paths.

`generators/normal_reference.py` produces independent mpmath witnesses,
including threshold neighbors, hard rounding cases, subnormals, signed zeros
and payload NaNs. Tests compare result bits and both intermediate SIMD
words. Extracted Coq models compare reduction words, Q256 significands,
guards, decisions and entry-point outputs with Rust. Public scalar and slice
results also enter the cross-target determinism digest.

The ignored `normal_local_performance` benchmark measures scalar and SIMD
paths on the same host and reports fallback counts for central, ordinary,
tail, underflow, overflow and mixed workloads. Select a workload with
`MORPHIQ_NORMAL_BENCH_WORKLOAD` and a length from 1 to 1024 with
`MORPHIQ_NORMAL_BENCH_LENGTH`. The dependent scalar chain reports serialized
latency including lookup/index overhead, alongside an identity-chain overhead
measurement. The chain's data-dependent inputs differ from the uniform
throughput corpus, whose accurate-path count is reported separately.
The kernels allocate no memory: the library does not import `alloc`, and
benchmark buffers are allocated before timing. Timings are evidence for that
host and workload, never CI speed assertions.

Native Apple M1 Pro measurements, raw repetitions, source hashes and
reproduction commands are in
[`measurements/normal-m1pro`](../crates/reference/measurements/normal-m1pro/README.md).
The public scalar wrappers and their shared dispatch helpers expose their
fixed operation to consumer optimization with `#[inline]`; the
[separate consumer comparison](../crates/reference/measurements/normal-m1pro/consumer-inlining/README.md)
records the effect across the crate boundary.

## Assurance

Labels and the assumptions every proof makes: [assurance.md](assurance.md).

| Guarantee | Level | Theorem or evidence | Assumes |
| --- | --- | --- | --- |
| `f(1 + d) + a` bounds for the five distribution functions | proved | `NormalPublicEntry.normal_public_contract`, `normal_ccdf_public_contract` | — |
| CDF is `RN(Z)`, `abs(Z − Φ) ≤ 2^−112 Φ` | proved | `NormalCdfRn.norm_cdf_rn` | — |
| NaN unchanged, values at `±0` and `±∞` | proved | `NormalPublicSpecial.normal_entry_nan`, `normal_ccdf_nan`, `normal_entry_zero`, `normal_entry_positive_infinity`, `normal_entry_negative_infinity` | — |
| signs of zero results: PDF, CDF, CCDF never `−0`; centered keeps the input sign; log-CDF `−0` | proved | `NormalZeroSigns.normal_zero_sign` and its corollaries | — |
| slices return the scalar bits | proved (driver segmentation tested) | `LaneNormalPdfTop.norm_pdf_slice_ok`, `LaneNormalCdfKernel.norm_cdf_slice_ok`, `norm_ccdf_slice_ok`, `LaneNormalCdfTop.norm_cdf_centered_slice_ok`, `LaneNormalLogCdf.log_norm_cdf_slice_ok` | — |
