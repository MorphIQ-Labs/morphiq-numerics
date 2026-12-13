# `sin`, `cos`, `sincos` and `tan`

`morphiq_numerics::elementary::{sin, cos, sincos, tan}` (`crates/morphiq-numerics/src/trig/`)
follow this derivation:
- an exact Payne–Hanek reduction, sized by a closest-approach bound derived
  here;
- a table-driven double-word fast path;
- the rounding test;
- an accurate path in `Q256`, a 256-bit significand type with `Q128`'s contract.

Every bound is certified (§7).

- **Correctly rounded** wherever [LM]'s worst cases reach, and wherever the
  rounding test decides. [LM]'s worst cases reach `sin` for
  `|x| ≤ 1.4422·2^−26` and `2^−24 ≤ |x| ≤ 2 + 4675/8192`, and `cos` for
  `|x| ≤ 12867/8192`.
- **Otherwise** within `(1/2 + 2^−144)` ulp.
- **`sincos(x)`** returns exactly `(sin(x), cos(x))`.
- **`tan`** is a quotient of the same `sin r` and `cos r`, with its own claims
  (§8).

## Sources

- **[LM]** V. Lefèvre, J.-M. Muller, "Worst cases for correct rounding of the
  elementary functions in double precision", revised 2003: Table 2 (small
  arguments), Table 8 and Property 5 (`sin`), Table 10 (`cos`), Table 12
  (`tan`).
- **[PH]** M. H. Payne, R. N. Hanek, "Radian reduction for trigonometric
  functions", *SIGNUM Newsletter* 18(1), 1983: the reduction's structure, keeping
  only the bits of `2/π` that matter.
- **[K]** A. Ya. Khinchin, *Continued Fractions*, Theorem 17: best approximations,
  for the closest-approach bound.
- **[DW]** [double-word.md](double-word.md): the double-word operations' proved
  bounds.
- **[ln]** [ln.md](ln.md) §5: the rounding test.

## 1. Specification

| Input | `sin` | `cos` |
|---|---|---|
| NaN, `±∞` | NaN | NaN |
| `\|x\| ≤ 0x1.7137449123ef6p−26` | `x`, exactly ([LM] Table 2's `1.4422·2^−26`; *generated*) | — |
| `\|x\| < 2^−25` | — | `1 − k·2^−53`, by four *generated* thresholds |
| otherwise | §3–§6 | §3–§6 |

**`cos` for small arguments.**
- For `|x| < 2^−25`, `cos x` lies within `2^−51` below 1. Its correctly rounded
  value is `1 − k·2^−53`, with `k` a non-decreasing step function of `|x|`
  ([LM] §2.3).
- `generators/sin_cos_reference.py` finds each step's last argument by bisection
  with the interval oracle (*generated*). The function compares `|x|` against
  the four thresholds.
- `cos` is monotone there, so the thresholds decide every argument exactly.

`generators/sin_cos_reference.py` writes the fixture
`crates/reference/fixtures/sin_cos.json`.

## 2. Accuracy needed

- **`sin`** on `2^−24 ≤ |x| ≤ 2 + 4675/8192`: mantissa distance `2^−126` ([LM]
  Property 5), so relative error below `2^−127`.
- **`cos`** on `2^−25 ≤ |x| ≤ 12867/8192`: `2^−142` ([LM] §6), so relative error
  below `2^−143`.
- **Elsewhere** there are no published worst cases, so the claim is a proved
  bound (§6).

Both requirements are past `Q128`'s reach, about `2^−123`, so the accurate path
uses `Q256` (§5).

## 3. Reduction

`|x| = k·π/2 + r`, `|r| ≤ π/4`. Then `sin`, `cos` is one of `±sin r` or `±cos r`,
by `k mod 4`, with `sin`'s sign from `x`.

**The closest approach** (*generated*: `generators/trig_reduction.py`).
- For `x = m·2^E` with `2^52 ≤ m < 2^53`, the quantity `x·(2/π) − k` equals
  `m·α_E` minus an integer, where `α_E = frac(2^E·2/π)`.
- Let `q_n` be the largest continued-fraction denominator of `α_E` below `2^53`.
  By best approximation [K], `‖m·α_E‖ ≥ ‖q_n·α_E‖` for every such `m`.
- The minimum over every exponent with `x ≥ π/4` is `2^−61.54`, at
  `x = 6381956970095103·2^797`. That is the classic worst case, derived here
  rather than cited.

**Certified separation.** `TrigSeparation.v` proves a determinant-one
rational-bracket lemma: if the two denominators sum to at least `2^53`,
every smaller positive denominator has distance at least the smaller of the
two endpoint residuals. The proof expands the numerator/denominator pair
in the integer basis supplied by the determinant; it does not assume a
continued-fraction search is correct. `TrigSeparationData.v` checks exact
integer witnesses against the certified 1,408-bit `2/π` enclosure for every
exponent from −53 through 972. The final exponent covers twice the largest
binary64 input, needed for half-integer quadrant boundaries.

`TrigClosest.v` connects those checks to every finite binary64 `x ≥ π/4`:
`|x·(2/π) − k| ≥ 2^−62` and `|x·(2/π) − (k+1/2)| ≥ 2^−63` for every integer
`k`. These conservative bounds suffice for the selected truncation budget;
the exact generated minimum above is not a premise of either theorem.
`trig_truncation_relative` proves that an absolute truncation error below
`2^−262` implies a relative error below `2^−200`. That theorem is an interface
to the window analysis.

`TrigWindow.v` transcribes the table-word extraction and checks all 1,025
supported exponents: the five limbs equal the integer prefix modulo `2^317`,
and every executed table access and shift is in range. The proved limb
multiply/carry routine establishes the exact six-limb product for every
binary64 significand and the absence of `u128` overflow.
`TrigWindowError.v` proves that the full prefix's absolute error is below
`2^−262`, that discarded high bits add only multiples of four, and that
truncation preserves a nearest-integer decision satisfying its stated interval.
The executable reduction transcription is compared with the actual Rust
quadrant and `Q256` remainder on the reduction fixtures, every binade's
significand extremes, carry boundaries at all 64 table-word alignments,
threshold neighbors and seeded finite inputs. This checks transcription
agreement. `TrigFraction.v` proves the quadrant extraction, half-bit decision
and masked two's-complement magnitude. `TrigCentered.v` lifts them back to the
full input scale and establishes the nearest integer and nonzero fraction.
`TrigReconstruct.v` composes the proved `Q256::from_limbs` truncation, certified
`π/2` and `Q256` multiplication bounds. `TrigReduction.v` connects the actual
binary64 field decoding and the small-argument cutoff: for every finite
nonnegative input, `trig_reduce_correct` establishes the quadrant modulo four,
a valid `Q256` remainder with magnitude at most `π/4`, and relative error at
most `2^−199` against `x − k·π/2`. The two adjacent binary64 encodings around
`π/4` are certified; an input above the stored cutoff therefore lies in the
large branch's proved domain.

**Payne–Hanek** ([PH]), in integer arithmetic.
- Bits of `2/π` of weight above `2^(1−E)` add only multiples of 4 to `x·(2/π)`,
  so they are skipped.
- The window down to weight `2^−(E+F)`, `F = 315`, is multiplied exactly by `m`.
  The truncation errs by less than `2^(53−F)`, which is `2^−200` relative to the
  closest approach. That is how `F` is chosen.
- `2/π` is stored to 1,408 bits. `formal/trig/TrigConstants.v` proves that
  the integer assembled from those limbs is exactly `floor((2/π)·2^1408)`.
  CoqInterval encloses `2/π` strictly between the adjacent grid points.
  The same module proves that the four `HALF_PI` limbs, in their specified
  order, approximate `π/2` within half a `Q256` significand unit and within
  `2^−255` relatively. The constant proofs feed the separation, window and reconstruction
  theorems above.
- The product's integer part gives `k mod 4`. Its 315-bit fraction `f` is
  rounded to the nearest multiple, so `f ∈ [−1/2, 1/2)`, and `r = f·π/2` in
  `Q256`.
- `r` is within `2^−199` of the exact `r`, relatively, by the composed Coq
  reduction theorem. Independent 2,400-bit references also check 607 arguments,
  including the closest approach and the largest binary64.
- Below `π/4`, `r = x` exactly.

## 4. Fast path

**Decision 1: a table at `a = i/64`, `i = 0..50`, and short polynomials in
`t = r − a`, `|t| ≤ 1/128`.**
1. From `Q256`'s `r`: `r_hi = RN(r)` and `r_lo = RN(r − r_hi)`, both relative to
   `|r|`. Their error against `r` is below `2^−106` relatively; its effect on the
   value enters as `2^−104`.
2. `i = RN_int(64·r_hi)`, and `t = (r_hi − i/64) + r_lo` exactly. The difference
   is exact by Sterbenz's lemma for `i ≥ 1`, and `t = r` for `i = 0`.
3. `sin t = t + t³·Ps(t²)` and `cos t − 1 = −t²/2 + t⁴·Pc(t²)`:
   - `Ps` and `Pc` have degree 2 in `t²`, with binary64 coefficients from Sollya's
     `fpminimax`. Each is fitted to its tail's series and bounded against it,
     plus the remainder, since the tails have removable singularities. Both are
     within `2^−54` relatively (*generated*: `generators/trig_poly.sollya`).
     `formal/trig/TrigPolynomial.v` independently proves the analytic tail
     models used by the certificates, with their outward-rounded allowance
     `518·2^-63`, for every real `|t| <= 0.0078126`, including zero and both
     signs. Coq's alternating-series enclosures and CoqInterval bounds on the
     stored coefficients establish this allowance without assuming a sampled
     error or the Sollya result.
   - The tails are evaluated in binary64, within `2^−50` (*certified*:
     `formal/trig/sin_tail.g`, `cos_tail.g`).
     `TrigTail.v` connects these certificates to an executable IEEE64
     transcription of each rounded multiplication and addition for
     `2^-60 <= |t_hi| <= 0.0078126`. Its finite-evaluation theorem also covers
     smaller residuals, but the relative-error theorem does not extend below
     `2^-60`. The extracted `trig_tail` operation is checked against a Rust
     transcription of the same scalar expressions, including tiny residuals
     and intermediate words; the complete double-word fast path has separate
     composition obligations.
   - The results are assembled as double-words: `sin t` within `2^−65` (proves
     `2^−66.06`) and `cos t − 1` within `2^−65` (proves `2^−66.83`)
     (*certified*: `sin_t.g`, `cos_t.g`).
     `TrigResidualCertificate.v` derives each certificate's analytic input
     from `TrigPolynomial.v`. `TrigSinResidual.v` and `TrigCosResidual.v`
     prove the executable double-word assembly on the regular domain
     `2^-60 <= |t_hi| <= 0.0078126`, with `|t_lo| <= 2^-53 |t_hi|` and
     `|t_hi + t_lo| <= 0.0078126`. Sine takes a normalized input;
     cosine additionally requires the low word on the `2^-320` grid to
     establish its cross-product rounding model, handling zero separately.
     `TrigCosSquare.v` proves the square's error-free product and exact
     negative-half scaling of both words. Both outputs are finite,
     normalized double-words with the stated `2^-65` relative bound.
     The extracted residual check includes intermediate square words and
     both output words. These theorems take the reduction/grid properties
     as premises. `TrigQSplit.v`, `TrigInput.v` and `TrigInputContract.v`
     discharge them for a valid Q256 remainder with magnitude between
     `2^-64` and `0.785399`. The actual split differs from that remainder by
     at most `2^-105` relatively. The proof follows limb addition to retain
     the `2^-320` grid through cancellation, checks the nearest-even table
     index in `0..=50`, proves exact table subtraction, and derives the
     normalized TwoSum residual and its low-word bound. Both remainder
     signs are covered. The extracted check compares the split, sign,
     index, subtraction and residual words. Public entry composition must
     establish the Q256 remainder domain required by the full fast theorem.
   - **Below `|t| = 2^−60`,** `t` is `r_lo` alone, since `r_hi` equals the table
     point, and `t⁴` may underflow. A tail is then only known to lie within
     `[0, 3]` times its value, and the bounds still hold (*certified*:
     `sin_t_tiny.g`, `cos_t_tiny.g`).
     `TrigTinyTail.v` proves this factor for the actual rounded tails down to
     `|t_hi| = 2^-320`. It accounts for both cosine-tail roundings together,
     including zero and subnormal results. `TrigTinyResidual.v` derives the
     tiny certificates' premises and proves the same `2^-65` assembly bounds;
     `TrigZeroResidual.v` proves exact zero outputs at a zero residual.
     `TrigResidual.v` combines zero, tiny and regular cases into finite,
     normalized residual contracts, with the input magnitude, normalization
     and grid premises supplied by `TrigInputContract.v` on its stated Q256
     domain. `TrigFast.v` connects these residual contracts to table
     reconstruction; public entry composition remains a separate obligation.
   - `t` is 0 or at least `2^−317` in magnitude, since it's a difference on
     `Q256`'s grid. Before emitting or checking certificates,
     `generators/trig_certificates.py` consumes `trig_reduction.derive()` and
     requires `d_min·(π/2)·(1 − 2^−199) ≥ 2^−62`, allowing for §3's stated
     reduction error. That floor gives the 256-bit grid spacing
     `2^(−62−255) = 2^−317`; the certificate's `T_MIN` is derived from it,
     widened down by three bits to `2^−320`. A smaller closest approach fails
     generation even if the reduction generator adapts its window. This is a
     high-precision generator consistency check, not a Coq proof of the
     closest approach or the reduction bound.
4. `sin(a + t) = S + (S·(cos t − 1) + C·sin t)` and
   `cos(a + t) = C + (C·(cos t − 1) − S·sin t)`:
   - `S` and `C` are the table's double-words (*generated*, within `2^−107.1`).
     `formal/trig/TrigTables.v` certifies every stored word's finite encoding
     and every row's relative error against `sin(i/64)` and `cos(i/64)` with
     CoqInterval. Its `953·2^-117` allowance is generated by the same outward
     widening used by the Gappa certificates. `TrigTable.v` then proves that
     the actual TwoSum operation preserves these values and bounds in finite,
     normalized double-words. The extraction corpus checks all 51 stored rows
     and their double-word construction against Rust. `TrigReconstruction.v`
     composes them with the residuals and the actual IEEE reconstruction.
   - They are combined with double-word `mul` and `add`/`sub` [DW].
     The trig multiplication allowance is `9u²`, proved by
     `TrigMultiply.trig_mul_ieee`, including gradual underflow in either
     cross product. Its inputs are finite normalized double-words, each word
     at most `2^508` in magnitude, with a high-word product equal to zero or
     at least `2^-900` in magnitude. It proves finite, normalized outputs and
     the absolute bound `|computed - exact| <= 9u² |exact|`, including exact
     zero products. `TrigOperandBounds.v` derives these premises for the reconstruction:
     each table head is zero or has magnitude at least `2^-8`, each residual
     head is zero or has magnitude at least `2^-645`, and every word has
     magnitude at most 4. The residual result follows from its normalized
     input floor `2^-320`, the proved relative error and analytic lower bounds
     on `|sin t|` and `|cos t - 1|`. Table row zero and zero residuals are
     included. `TrigProducts.v` then proves finite normalized results and
     `9u²` error factors for all four actual table/residual multiplications.
     Extraction compares their eight output words across all 51 table rows.

     For `p = |x_hi y_hi| >= 2^-900`, the binary64 half-subnormal rounding
     allowance satisfies `2^-1075 <= u³ p`. Each rounded cross product has
     error at most `1.1u² p`; their sum and the correction sum contribute
     at most `2.2u² p` and `3.3u² p`. The omitted low-word product is at most
     `u² p`, giving `8.7u² p` in total. The exact full product has magnitude
     at least `0.99p`, and `8.7/0.99 < 9`. The correction is smaller than the
     rounded head, so Fast2Sum is exact and establishes normalization.
     The generator uses this allowance in both reconstruction certificates;
     their public `2^-62` relative bound is unchanged. The usual [DW]
     `5u²` theorem retains its normal-or-zero cross-product premises.
     The extraction corpus includes actual table/residual products, zero,
     both signs, and the high-product and cross-product boundary regions.
   - The relative errors use each term's ratio to the result. The generator
     encloses these ratios over every table interval.
     `TrigReconstructionRatios.v` independently proves the certificate's
     sine and cosine term budgets from `a = 0` or `1/64 <= a <= 50/64` and
     `|t| <= 0.0078126`, including row zero without division by its sine.
     `TrigSplitAnalytic.v` propagates the `2^-105` split error to a `2^-104`
     relative effect on sine and cosine for `|r| <= 0.785399`.
     `TrigReconstructionCertificate.v` connects these allowances to the
     existing Gappa certificates. `TrigReconstructionModel.v` composes the
     analytic references and bounded arithmetic-error factors to the stated
     `2^-62` bounds. The sine model requires a nonzero reference remainder;
     the cosine model includes zero. `TrigProducts.v` derives the multiplication
     factors. `TrigAdd.v` proves the existing `776·2^-114` addition allowance
     together with normalization under bounded cancellation, including exact
     zero. `TrigCancellation.v` derives the head-word cancellation bounds
     from the analytic product sizes and their proved errors; `TrigInner.v`
     and `TrigOuter.v` apply them to the actual additions and subtraction.
     `TrigReconstruction.v` composes all these operations with the analytic
     model, with no arithmetic-error-factor premises remaining.
   - `sin` and `cos` are each within `2^−62` (*certified*: `fast_sin.g`, `fast_cos.g`).

`TrigFast.v` connects the signed Q256 split, index conversion, residuals,
reconstruction and sine sign restoration. For a valid Q256 remainder with
`2^-64 <= |r| <= 0.785399`, its actual fast transcription returns finite,
normalized sine and cosine double-words within `2^-62` relatively of `sin r`
and `cos r`. The integer-index conversion reuses the proved binary64 decoder
from `AsinSegment.v`. The extracted full-path comparison covers both signs,
table points and halfway-index ties, nearby inputs, fine Q256 low bits and
actual Payne–Hanek remainders across the normal input binades. Additional zero
and smaller cases check transcription agreement only.

`TrigFast.trig_fast_composed` also accounts for the actual `2^-199` relative
Payne–Hanek reduction error. The Q256 split and reduction together fit a
`(3/2)·2^-105` relative argument envelope; `TrigSplitAnalytic.v` proves that
this still fits the existing `2^-104` sine/cosine analytic allowance. The
reconstruction certificates, total `2^-62` bound and runtime `EPS` are unchanged.
`TrigFastDomain.v` derives the kernel domain for finite nonnegative binary64
inputs at least `2^-63`, using the proved integer-separation bound for large
arguments and exact small reduction. `TrigFastSelection.v` then establishes
the selected result's finite, normalized double-word and `2^-62` error against
the original signed argument, for both functions and every quadrant.

`TrigFastDecision.v` binds the actual `EPS` bits and rounding test: every accepted
result in this domain is correctly rounded. When it rejects, the actual finish
path uses the accurate result and retains the proved `(1/2 + 2^-145)` ULP bound,
inside the published `(1/2 + 2^-144)` contract. The extracted comparison checks
the selected words, decision and final result, including both acceptance and
fallback for sine and cosine.

`TrigScreenConstants.v` independently certifies the generated small-input
thresholds and their immediately following binary64 values. `TrigSinScreen.v`
proves the identity screen throughout its domain, including subnormals and
both signs. `TrigCosScreen.v` proves each of the five cosine rounding cells,
the discrete next-float gaps, and the actual comparisons, integer cast,
multiplication and subtraction used to select and return the result.

`TrigEntry.v` composes those screens with the finish path for every finite
binary64 input and preserves the `(1/2 + 2^-145)` ULP bound. It also proves
signed-zero behavior, NaN results for non-finite inputs, and the equality of
`sincos(x)` with the two scalar entries. Its negative flag follows the runtime
`x < 0` comparison. The public-entry extraction checks the five sine/cosine/sincos/tangent words
across both signs, every binade, small-input step boundaries, exceptional
encodings and independent fixture arguments.

`TrigCorrectRounding.v` connects the correctly-rounded domains to the public
entries. `TrigSinLM` and `TrigCosLM` retain [LM]'s midpoint-distance results as
explicit hypotheses on the stated argument domains, using mantissa distances
`2^-126` and `2^-142`. The small-input screen proofs and accepted fast decisions
need no such hypothesis. The tangent entry is proved separately in §8. These scalar entry theorems
retain their numerical qualifications under the matching lane evaluation
described in [lanes.md](lanes.md#trigonometric-slices). Lane equivalence is
proved over a Coq model of the lane kernel (`formal/trig/LaneTrig.v`,
`sin_lanes_ok`, `cos_lanes_ok`, `sincos_lanes_ok`, `tan_lanes_ok`) and also
checked by intermediate-word tests and the cross-target digest.

## 5. Accurate path

**Decision 2: `Q256`, `Q128`'s contract at 256 bits.**
- Multiplication is truncated, with relative error in `[−2^−255, 0]`.
- Addition errs by at most `2^−254·max(|a|, |b|)`.
- Conversion from and rounding to binary64 are exact.
- The contract is proved in Coq: `formal/q/Q256.v` proves that a transcription
  of `q256.rs` computes it, limb arithmetic included (`formal/q/Limbs.v`,
  `Digits64.v`, `Shifts.v`, `LimbScan.v`), and that `from_limbs` truncates
  with relative error in `[−2^−255, 0]`. The formal job compares the
  transcription with `q256.rs` bit for bit on the internal cross-check corpus.
  `src/q256/tests.rs` also checks the contract in exact big-integer arithmetic.

`sin r = r·H_1` and `cos r = G_1`, in `s = r²`:
- `H_n = 1 − (s/((2n)(2n+1)))·H_(n+1)` and `G_n = 1 − (s/((2n−1)(2n)))·G_(n+1)`,
  each starting from 1.
- The degrees, 22 and 23, are the least whose first omitted term is at most
  `2^−210` relatively (*generated*: `generators/trig_constants.py`, with the
  factors in `Q256`).
- Each level's error is bounded from the next (*certified*:
  `formal/trig/sin_level_*.g`, `cos_level_*.g`).
- End to end, with the truncation, the product and the reduction's `2^−199`
  through the mean value theorem, each result is within `2^−198` of the true
  value relatively (*certified*: `accurate_sin.g`, `accurate_cos.g`).
  `formal/asin/AsinSinCos.v::q_sin_cos_error_strong` proves the shared
  executable series has relative error at most `2^−200` before reduction
  error. `formal/trig/TrigAccurate.v` extends it to both signs, including
  zero, and composes it with `TrigReduction.trig_reduce_correct` to prove
  the `2^−198` bound for the reduced sine and cosine before quadrant
  selection and final binary64 rounding. The composition uses
  `|sin r| ≥ 0.89|r|`, `cos r ≥ 0.69` on `|r| ≤ 0.7854` and the
  one-Lipschitz bounds of sine and cosine. The shared generated factors are
  bound through `AsinTables.v` and `generators/asin_constants.py`; the internal
  cross-check compares this same transcription with actual Rust series
  outputs on signed full-precision reduction remainders.

`formal/trig/TrigQuadrant.v` proves the actual quadrant/sign selection and
composes it with the reduction and series bounds. `TrigRounding.v` proves the
accurate value converts to finite binary64 with one nearest-even rounding and
error at most `(1/2 + 2^−145)` ULP of the exact sine or cosine, within the
published `(1/2 + 2^−144)` allowance. The shared
`formal/binary64/RelativeUlp.v` theorem measures ULP at the exact result,
including binade crossings, zero and subnormal results. This accurate-path
bound does not by itself establish the public entry's screens or fast decision,
or the separate worst-case qualification for correct rounding.

The internal extraction corpus exercises all 16 quadrant/sign/function choices,
forced accurate results and their final binary64 conversions, including
reduction-boundary neighbors, tiny arguments, large arguments and seeded inputs.

## 6. Rounding test and claims

**Decision 3: `ε₁ = 2^−62`** in [ln] §5's test, with `EPS = 2^−62·(1 + 2^−50)`.
- An accepted strict comparison places the error interval inside one rounding
  cell; the fast decision needs no midpoint-distance hypothesis.
- At that `ε₁` the test sends about one argument in 2^8.4 to the accurate path
  (measured: `3.0·10^−3` for each function; the analytic rate is at most `2^−8`).

**Claims:**
- Where [LM] covers the argument (§2), the accurate path's `2^−198` is far
  inside the requirement, so the result is correctly rounded.
- Elsewhere, when the test passes, the result is `RN(f(x))`. Otherwise it is
  within `(1/2 + 2^−144)` ulp. It is correctly rounded unless `f(x)` lies within
  mantissa distance `2^−197` of a breakpoint, which no published search excludes.
- `sin` on `1.4422·2^−26 < |x| < 2^−24` is in that case: [LM] covers neither
  side of it with a worst case.

`sincos` reduces once and finishes each value with the same code `sin` and `cos`
use, so its pair is theirs bit for bit.

## 7. Certificates, generators and tests

| Artifact | Establishes |
|---|---|
| `generators/trig_reduction.py` | the closest approach, `F`, `2/π` to 1,408 bits and `π/2` in `Q256` (`src/trig/reduction.rs`) |
| `formal/trig/TrigConstants.v` | generated limb encodings, certified `2/π` table bits and `π/2` rounding/relative bounds |
| `generators/trig_separation.py`, `formal/trig/TrigSeparationData.v` | reproducible rational witnesses and their exact integer checks for 1,026 exponents |
| `formal/trig/TrigSeparation.v`, `formal/trig/TrigClosest.v` | bracket sufficiency, binary64 separation from integers and half-integers, conditional relative truncation budget |
| `formal/trig/TrigWindow.v`, `formal/trig/TrigWindowError.v` | exact bit window and product, access/shift and carry bounds, prefix truncation and quadrant congruence |
| `formal/trig/TrigFraction.v`, `formal/trig/TrigCentered.v` | limb quadrant/fraction decisions, signed magnitude and nearest integer at the full scale |
| `formal/trig/TrigReconstruct.v`, `formal/trig/TrigReduction.v` | Q256 conversion and product bounds, actual binary64 decoding/cutoff, full reduction error and remainder range |
| `generators/trig_poly.sollya` (Sollya 8.0) | `Ps`, `Pc` and their bounds, in `generators/trig_poly.out` |
| `generators/trig_constants.py` | `src/trig/tables.rs`: the table, the polynomials, the series factors and degrees; the enclosed ratios |
| `generators/trig_certificates.py` | writes every certificate in `formal/trig` (61) |
| `formal/trig/*.g` (Gappa 1.4.1, at 400 bits) | §4's tails, compositions and fast results; §5's levels and accurate results; §8's reciprocal and `tan` results |
| `generators/sin_cos_reference.py` | the fixture: [LM] Tables 8 and 10, the small-argument thresholds, arguments near `k·π/2`, random arguments in every binade, 1,200 values to 256 bits, and 607 reductions |
| `generators/tan_reference.py` | `tan`'s fixture: [LM] Table 12, the small-argument threshold, arguments near `k·π/2`, random arguments in every binade, and 1,200 values to 256 bits |

Every certificate's Coq proof is also built, with each rewriting hint proved, by the formal job ([exp.md](exp.md), gates).

The binding `formal/trig/binding.sha256` covers this document, the Sollya script
and output, the generated tables and every certificate. It also covers the
source: `trig/mod.rs` and `q256.rs`.

**Checked by:**
- `crates/reference/tests/sin_cos.rs`: 4,066 cases, bit for bit, for `sin`,
  `cos` and both halves of `sincos`.
- `crates/reference/tests/tan.rs`: 4,046 cases, bit for bit, for `tan`.
- `src/trig/tests.rs`:
  - the reduction against its references;
  - every unrounded result within its bound;
  - the fast paths against the accurate paths, with the rates above.
- `src/q256/tests.rs`: `Q256`'s contract and `recip`'s bound.
- The determinism digest's `sin_cos` and `tan` sections on every target.

## 8. `tan`

| Input | `tan` |
|---|---|
| NaN, `±∞` | NaN |
| `\|x\| ≤ 0x1.d12ed0af1a27ep−27` | `x`, exactly ([LM] Table 2's `1.817·2^−27`; *generated*) |
| otherwise | below |

**The threshold.** `RN(tan x) = x` while `x³/3` stays under half an ulp of `x`.
That holds for every `x < 2^−27`. It fails inside `[2^−27, 2^−26)` and holds
again on `[2^−26, 1.1447·2^−26)`, where the ulp doubles. So the set is not an
interval, and `generators/tan_reference.py` bisects for its first edge inside
`[2^−27, 2^−26)` (*generated*). Arguments in the second stretch take the
general path, which returns `x` there too.

`TrigTanScreenConstants.v` certifies the exact threshold encoding and the
strict half-ULP inequalities at it and the immediately following binary64
value. `TrigTanScreen.v` proves correct rounding throughout the identity
screen, including subnormals and both signs, using Taylor bounds for the
smallest inputs and monotonicity of `tan(x) - x` through the endpoint.

**Reduction.** `tan` has period `π`, so with §3's `|x| = k·π/2 + r`, `tan |x|` is
`tan r` for even `k` and `−cot r = −cos r/sin r` for odd `k`. `tan` is odd, so
the sign comes from `x`. `sin r` and `cos r` are §4's and §5's, each relative to
the exact `r`'s value, so their quotient is relative to `tan r` or `cot r`
directly, with the reduction's error already inside. `|r| ≥ 2^−62` past `π/4`
(§3), so the quotient stays far inside binary64's range.

**Fast path.** `N.checked_div(D)` divides §4's double-words, `N` and `D` in the
quadrant's order. The division is within `15u² + 56u³` [DW], so the quotient is
within `2^−60` (*certified*: `formal/trig/fast_tan.g`). `checked_div` refuses
operands outside its theorem's domain, and those arguments go to the accurate
path; none of the 1,200 precise arguments does.

`TrigFastQuotient.v` and `TrigTanFast.v` prove the selected checked quotient's
`2^-60` error bound, including the actual quadrant and argument-sign handling.
`TrigTanFastValue.v` composes it with binary64 reduction for magnitudes at least
`2^-63`, below the public small-input cutoff, and proves every accepted
`EPS_TAN` rounding decision correctly rounded. `CheckedDivision.v` supplies
the checked operation's domain and finite-word bounds; `RoundingDecisionDomain.v`
derives the decision's magnitude domain from the reference value's separation
from zero. The decision itself establishes pair normalization. The extracted
fast quotient and decision are compared with Rust across binades, quadrant and
screen boundaries, reduction witnesses and independent fixture arguments, with
both decision outcomes covered. The small-input screen is proved separately
above. `TrigTanEntry.v` composes the actual finite guard, identity screen,
checked fast quotient, rounding decision and accurate fallback. Every finite
input returns a finite result within `(1/2 + 2^-143)` ULP; signed zeros are
preserved and non-finite inputs return NaN. The extraction compares the public
Rust entry bit for bit, including cutoff neighbors and the independent tangent
fixtures.

`TrigTanCorrectRounding.v` connects the public entry to correct rounding.
`TrigTanLM` retains [LM] page 18's mantissa-distance bound `2^-122` on
`2^-25 <= |x| <= atan(2)` as an explicit hypothesis. The screen and accepted
fast decisions need no such hypothesis. The general fallback theorem accepts
any established midpoint distance greater than `2^-195` (at most `1/2`);
it does not claim a worst-case result outside the published domain.

**Decision 4: `Q256::recip`, by Newton's iteration.**
- For `|c| >= 2^-1022` with finite `RN(c)`, `y_0 = RN(1/RN(c))`
  is within `647*2^-60` relatively (*certified*: `recip_0.g`). The
  reciprocal can be subnormal: its exact magnitude exceeds `2^-1024`,
  so the absolute half-ulp `2^-1075` fits a `2^-51` relative bound.
  The initial rounding of c has relative error at most `2^-53`.
- Each step computes `y ← y + y·(1 − c·y)` in `Q256`, which squares the error
  and adds `Q256`'s roundings.
- Three steps reach `2^−252.66` (*certified*: `recip_1.g` to `recip_3.g`, each
  from the last's bound). `src/q256/tests.rs` checks `|c·y − 1| ≤ 2^−252`
  exactly.

`formal/trig/TrigReciprocal.v::q_reciprocal_full_contract` proves the
`2^-252` relative bound for the actual three-step transcription on this full
domain, with either sign. It derives the finite conversion's rounding relation,
bounds the possibly subnormal seed, and reuses the signed Newton theorem in
`ErfcxAccurateNewton`. The exact-integer tests cover all 2,046 normal-input
binades, full Q256 significands and the finite-conversion boundary. The
extracted `asin_recip` operation is shared by the asin and trig cross-check
corpora and is compared with the actual Rust `Q256::recip` output.

**Accurate path.** `N.mul(D.recip())` from §5's values is within `2^−196`
(*certified*: `accurate_tan.g`). The composed executable proof is
`formal/trig/TrigTanAccurate.v::trig_tan_accurate_value_correct`:
`TrigTanDomain.v` establishes the selected denominator's reciprocal domain,
including remainders near poles, and `TrigTanQuotient.v` propagates the series,
reciprocal and multiplication errors. The proof includes the actual odd/even
quadrant choice and original argument sign. `TrigTanRounding.v` proves finite
conversion and a final `(1/2 + 2^-143)` ULP bound measured at the exact result,
including subnormals and crossed binades, within the published
`(1/2 + 2^-142)` budget. These accurate-path theorems are distinct from the
fast-path decision and the worst-case qualification for correct rounding.

**Decision 5: `ε₁ = 2^−60`** in [ln] §5's test, with
`EPS = 2^−60·(1 + 2^−50)`. `tan x` is transcendental for rational `x ≠ 0`
(Lindemann), so it is never a breakpoint. The test sends about one argument in
2^6.5 to the accurate path (measured: `1.09·10^−2`; the analytic rate is at most
`2^−6`).

**Claims:**
- Correctly rounded for `|x| ≤ 1.817·2^−27`, by the threshold.
- Correctly rounded for `2^−25 ≤ |x| ≤ arctan 2`. [LM] Table 12's worst cases
  need relative error below `2^−123`, and the accurate path's `2^−196` is far
  inside.
- Elsewhere, when the test passes, the result is `RN(tan x)`. Otherwise it is
  within `(1/2 + 2^−142)` ulp, and correctly rounded unless `tan x` lies within
  mantissa distance `2^−195` of a breakpoint.
- `1.817·2^−27 < |x| < 2^−25` is in that last case: [LM] covers neither side of
  it with a worst case.

## Assurance

Labels and the assumptions every proof makes: [assurance.md](assurance.md).

| Guarantee | Level | Theorem or evidence | Assumes |
| --- | --- | --- | --- |
| `sin`, `cos` within `(1/2 + 2^−144)` ulp for every finite `x` | proved | `TrigEntry.trig_sin_entry_ulp`, `trig_cos_entry_ulp` | — |
| `sin`, `cos` correctly rounded on the covered domains | proved, cited | `TrigCorrectRounding.trig_sin_entry_correct`, `trig_cos_entry_correct` | `TrigSinLM`, `TrigCosLM` ([LM]) |
| `tan` within `(1/2 + 2^−142)` ulp | proved | `TrigTanEntry.trig_tan_entry_ulp` | — |
| `tan` correctly rounded on its covered domain | proved, cited | `TrigTanCorrectRounding.trig_tan_entry_correct` | `TrigTanLM` ([LM]) |
| `sincos` is `(sin, cos)`; non-finite and zero arguments | proved | `TrigEntry.trig_sincos_entry_pair`, `trig_entry_nonfinite`, `trig_entry_zeros`, `TrigTanEntry.trig_tan_entry_nonfinite`, `trig_tan_entry_zeros` | — |
| slices return the scalar bits | proved (driver segmentation tested) | `LaneTrig.sin_slice_ok`, `cos_slice_ok`, `sincos_slice_ok`, `tan_slice_ok` | — |
