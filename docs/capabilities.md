# Capabilities and contracts

What this version of `morphiq-numerics` provides, the guarantee each function
carries, and how that guarantee is established. It describes the source tree it
sits in: read the copy at the release tag you pin, not the one on `main`. A
function not listed here is not provided.

The public API is what `crates/morphiq-numerics/src/lib.rs` exports, and each
row links the document that derives its contract. The levels **proved**,
**cited**, **computed** and **tested**, and what every proof assumes, are
defined in [assurance.md](assurance.md). In short:

- **proved**: a Coq theorem about the stated model. A proof of an arithmetic
  bound does not by itself verify the Rust implementation;
- **cited**: a published result taken as a stated hypothesis, chiefly the
  worst-case searches behind every correct-rounding claim;
- **computed**: an exhaustive computation over every affected input;
- **tested**: tests only.

Here `u = 2^−53`, "ulp" is the unit in the last place of the exact result, and
"correctly rounded" means the nearest binary64, ties to even.

## What holds for every function

- **The same bits on every target** and with every feature, checked by the
  determinism digest ([determinism.md](determinism.md)).
- **Elementwise slices return the scalar function's bits.** The
  [lane proofs](lanes.md) cover segmentation into chunks; that the Rust
  drivers implement the segmentation is tested. Row reductions instead
  preserve the specified reduction order within each row.
- **No platform math library, no allocation, `no_std`,** and no `unsafe`
  outside the required first-party `morphiq-numerics-arch` crate ([arch.md](arch.md)).
- **Tested, not proved, everywhere:** panics on mismatched lengths, which error
  and index an invalid input reports, and that buffers are unchanged on failure,
  unless a row says otherwise.

## `elementary`

Each function but `sqrt` has a `_slice` form; `atan2_slice` takes two inputs
and `sincos_slice` writes two outputs.

| Function | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `exp`, `exp2` ([exp.md](exp.md), [exp2.md](exp2.md)) | correctly rounded for every input | proved, cited | rests on the published worst cases |
| `ln`, `log2` ([ln.md](ln.md), [log2.md](log2.md)) | correctly rounded for every input | proved, cited | the same |
| `expm1` ([expm1.md](expm1.md)) | within `(1/2 + 2^−65)` ulp; correctly rounded where its rounding test decides | proved | correct rounding is not claimed everywhere |
| `ln_1p` ([ln.md](ln.md)) | within `(1/2 + 2^−70)` ulp; correctly rounded where its test decides | proved | the same |
| `log10` ([log2.md](log2.md)) | within `(1/2 + 2^−69)` ulp; correctly rounded where its test decides | proved | the same |
| `sin`, `cos`, `sincos` ([sin_cos.md](sin_cos.md)) | within `(1/2 + 2^−144)` ulp for every finite input; correctly rounded on the domains the document lists | proved; the correct-rounding domains proved, cited | outside those domains only the ulp bound is claimed |
| `tan` ([sin_cos.md](sin_cos.md)) | within `(1/2 + 2^−142)` ulp; correctly rounded on its listed domain | proved; proved, cited | the same |
| `asin`, `asinh` ([asin.md](asin.md), [asinh.md](asinh.md)) | correctly rounded on the whole domain | proved, cited | rests on the completeness of CORE-MATH's worst-case lists |
| `atan2` ([atan2.md](atan2.md)) | within `(1/2 + 2^−137)` ulp; correctly rounded for tiny ratios, where its test decides, and on CORE-MATH's list | proved; the list computed, cited | no worst-case search covers the two-argument domain |
| `sqrt` ([sqrt.md](sqrt.md)) | correctly rounded | proved | no slice form |

## `normal`

Each function but `log_norm_pdf` has a `_slice` form.

| Function | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `erfcx` ([erfcx.md](erfcx.md)) | `erfcx(x)(1 + d) + a` with `\|d\| ≤ 2^−53 + 2^−122` and the per-domain `a` of its table | proved | not claimed correctly rounded |
| `norm_pdf`, `norm_cdf`, `norm_ccdf`, `norm_cdf_centered`, `log_norm_cdf` ([normal.md](normal.md)) | `f(x)(1 + d) + a` with the per-function, per-domain bounds of the document; the CDF is the rounding of a value within `2^−112` of `Φ`, relatively | proved | not claimed correctly rounded |
| `log_norm_pdf` ([log_norm_pdf.md](log_norm_pdf.md)) | correctly rounded outside `[2^−27, 2^500]` and where its test decides; within `(1/2 + 2^−50)` ulp otherwise | proved | no slice form |

## `fast`: explicit bounded approximations

Separate contracts from the functions above; a `fast` function and its strong
counterpart need not return the same bits. The elementary, normal and random
functions in this table each have a `_slice` form.

| Function | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `fast::elementary::exp` ([fast.md](fast.md)) | relative error at most `2^−51` for `\|x\| < 704`; `elementary::exp`'s result elsewhere | proved | |
| `fast::elementary::exp_coarse` | relative error at most `2^−38` on the same domain | proved | |
| `fast::elementary::ln` ([fast_ln.md](fast_ln.md)) | absolute error at most `2^−53 \|ln x\| + 2^−65` for finite positive `x`; `elementary::ln`'s bits elsewhere | proved | |
| `fast::normal::erfcx` ([fast.md](fast.md)) | relative error at most `2^−51` for `−0.5 ≤ x < 16`, apart from `\|x\| < 2^−33`; the strong result elsewhere | proved | |
| `fast::normal::norm_cdf` ([fast_cdf.md](fast_cdf.md)) | absolute error at most `2^−49`, and relative `2^−48` for negative inputs, on the accelerated domain; the strong result elsewhere | proved | |
| `fast::normal::log_norm_cdf` ([fast_log_cdf.md](fast_log_cdf.md)) | absolute error at most `2^−51 \|ln Φ(x)\| + 2^−48` on the same domain; the strong result elsewhere | proved | |
| `fast::random::normal_pair` ([fast_random.md](fast_random.md)) | each component within `2^−38` of `random::normal_pair`, with its sign and zeros | proved, cited, computed | `normal_pair_slice` is a scalar loop, tested |

### `fast::reduce`

[Fast energy reductions](fast-reductions.md) select a bound independently
for each output and row. A finite tree root within the length limit certifies
the fast absolute bound. An ordered fallback has only its own bound, even
when the returned value is finite. These APIs can use SIMD without `simd`.

| Function | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `distance_energy` | squared distance and reference energy in `fast::reduce::EnergyPair`; reference energy depends only on `y` for valid shapes | proved | equal lengths; reference energy need not match ordered `sum_squares(y)` bit for bit |
| `complex_energy`, `complex_energy_rows_into` | fixed 32-residue tree for borrowed pairs or each row of checked component views | proved | the [absolute bounds](fast-reductions.md#bounds-by-selected-domain) account for product underflow; no uniform relative bound |
| [`complex_energy_fused`](fast-reductions.md#opt-in-fused-complex-energy) | opt-in fused square-adds with the same piecewise absolute error budget, not necessarily the same bits | arithmetic bound proved; implementation and selection tested | multiples of 32 from 64 through 1024 pairs with no nonzero component of magnitude ≤ `2^−511` in the first four pairs; otherwise calls `complex_energy` |

## `random`

| Capability | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `SplitMix64`, `Xoshiro256PlusPlus` ([random.md](random.md)) | the published generators' sequences | tested | against an independent implementation |
| seeding and `from_state` | never the all-zero state | proved | |
| `jump`, `long_jump` | advance by `2^128` and `2^192` steps | proved | period and non-overlap are cited |
| `unit_closed_open`, `unit_open` | exact, in range, `unit_open` symmetric | proved | |
| `normal_pair`, `next_normal_pair` | the specified Box–Muller bits | proved, cited, computed | rests on the `sin`, `cos`, `ln` worst cases and an exhaustive small-angle check |

## `eft`, `double_word`, `ulp`

| Capability | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `eft::two_sum`, `fast_two_sum`, `two_prod` ([double-word.md](double-word.md)) | exact on their stated domains | proved | nothing is claimed outside the domain, apart from the NaN rule |
| `DoubleWord` arithmetic, unchecked | the relative bounds of the document on its stated ranges | proved | the caller owns the range |
| `DoubleWord::checked_*`, `from_parts` | the same bounds, or a typed refusal | proved | |
| `DoubleWord::exp_split` | relative error at most `16u²` with a separate binary exponent; `None` outside its domain | proved | the argument must be a double word |
| NaN result words of `eft` and `DoubleWord` | the first NaN operand word, else the canonical quiet NaN | proved | |
| `ulp::ulp`, `ordered_bits`, `ulps_between` ([ulp.md](ulp.md)) | the binade's spacing; an order-preserving encoding; the count between two values | proved | |

## `reduce`

| Capability | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `sum`, `dot`, `sum_squares` ([reduce.md](reduce.md)) | the ordered recurrence's bound | proved | a finite result and the stated `n·u` conditions |
| `sum2`, `dot2`, `sum_squares2` | the compensated bounds | proved | the same, with the product conditions for `dot2` |
| `max_abs` | exact | proved | |
| `distance_energy`, `complex_energy` ([ordered energies](energy-reductions.md)) | left-to-right sums with absolute error bounds; `reduce::EnergyPair` includes the exact bits of `sum_squares(y)` | proved | bounds require finite inputs, a finite result for that output and `(n+2)u < 1`; complex terms pair real and imaginary squares before accumulation |
| `RowBatch`, `sum_rows_into`, `dot_rows_into`, `sum_squares_rows_into`, `max_abs_rows_into`, `complex_energy_rows_into` ([row batches](reduction-batches.md)) | each logical row matches its ordered scalar call bit for bit, including NaN precedence | row contracts and access bounds proved; Rust validation tested | nonnegative strides; dot shares one vector; invalid shapes return `ReductionError::Shape` before any output write |
| NaN results | the first input NaN, else the canonical quiet NaN | proved | |
| `Moments2` ([moments.md](moments.md)) | each statistic within its returned radius; refusals are sound | proved | success is not promised |

## `log_space`

| Capability | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `log_sum_exp`, `log_sum_exp_pairs` ([log_space.md](log_space.md)) | the document's bound for up to `2^20 + 1` finite elements; never overflows at any length | proved, cited | no accuracy bound beyond that length |
| `log_diff_exp` | the document's bound and special values | proved, cited | |
| `log_sum_exp_and_normalize`, `normalize_log_weights` ([log_normalize.md](log_normalize.md)) | normalized logs within the returned radius, or a typed refusal | proved, cited | `normalize_log_weights` takes at most `MAX_NORMALIZE_TERMS` entries |

## `interval`

| Capability | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `FiniteInterval` arithmetic, `checked_sqrt`, `checked_square` ([interval.md](interval.md)) | the result encloses the exact one, or a typed refusal | proved | finite intervals only |
| `checked_exp`, `checked_ln` | the same | proved, cited | rests on the `exp` and `ln` worst cases |

## `bivariate_normal`

| Capability | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `bivariate_norm_cdf`, `BivariateNormal::cdf` and their slice forms ([bivariate_normal.md](bivariate_normal.md)) | within `absolute_error_bound(rho)` of the exact probability, at most `3.721e-16` | proved, cited | an absolute bound only: no relative bound, so small probabilities carry few correct digits |
| the `_bounded` forms | the value with that bound | proved | |
| special values and the sign of zero | NaN and infinite thresholds, invalid correlations; never `−0` | proved | |

The classical analysis the bounds rest on (Plackett's identity, the
Gauss–Legendre remainder and the truncation bounds) is cited, as its document
lists.

## `linalg::tridiagonal`

| Capability | Guarantee | Level | Limits |
| --- | --- | --- | --- |
| `DominantTridiagonal`, `SignTridiagonal`, `UnpivotedTridiagonal` admission and factorization ([tridiagonal.md](tridiagonal.md)) | sound admission; in the sign domain factorization refuses only on overflow | proved | no pivoting: a matrix outside the admitted domains is refused, not solved |
| `solve_into`, `solve_many_into`, `factor_solve_into` | the fixed-order Thomas recurrence's bits; batched columns equal the scalar solve | proved | the solution is not claimed correctly rounded |
| `certify`, `certify_residual` | an enclosure of the residual, and for dominant matrices of the solution error | proved | can refuse a finite candidate |
| `solve_obstacle_into` | an admitted result is the exact solution of the problem with each right-hand side moved by at most `2τ` | proved | solves contact sets that are a final interval of rows; refuses others; can refuse a near-contact row on an ill-conditioned matrix |
| `solve_obstacle_policy_into` | a returned result carries the same `2τ` guarantee, for any contact set | proved | returns a result or `Range` under the [exact-solution margins or row-local witness conditions](tridiagonal.md#policy-iteration); elsewhere success is tested; at most `max(64, 6n + 1)` policy solves; no batched form |

## What is not established

- **Performance.** No timing claim is made by this document. Same-host
  qualification against comparable implementations is tracked on the
  repository's issues and is not part of a contract here.
- **Compilation.** The proofs are about a transcription of the Rust. Its
  correspondence to the compiled code is checked by comparison on a corpus and
  by source binding, not by a verified compiler.
- **Correct rounding beyond the stated domains.** Where a row gives an ulp
  bound, that bound is the claim.
