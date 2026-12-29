# Batched functions and lane evaluation

`morphiq_numerics::elementary::{exp_slice, exp2_slice, expm1_slice, ln_slice, ln_1p_slice, log2_slice, log10_slice, sin_slice, cos_slice, sincos_slice, tan_slice, asin_slice, asinh_slice, atan2_slice}` (and the bivariate normal's slice forms, below) apply
[`exp`](exp.md), [`exp2`](exp2.md), [`expm1`](expm1.md), [`ln` and `ln_1p`](ln.md) to every element of a slice. The
lane kernels are `crates/morphiq-numerics/src/lanes/`, `exp/lanes.rs`, `exp2/lanes.rs`, `expm1/lanes.rs` and
`ln/lanes.rs`, `log2/lanes.rs` and `trig/lanes.rs`; the SIMD backends are the `morphiq-numerics-arch` crate
([arch.md](arch.md)).

`morphiq_numerics::normal::erfcx_slice` uses the same backends and cascade.
Its table, reciprocal and reflection kernels are in `erfcx/lanes.rs`;
[erfcx.md](erfcx.md) states their operation sequences and current assurance
limits. As with the elementary slices, its numerical contract is inherited
from its scalar function.

The normal-family `norm_pdf_slice`, `norm_cdf_slice`, `norm_ccdf_slice`,
`norm_cdf_centered_slice` and `log_norm_cdf_slice` also use every backend.
Their shared compositions, saturation shortcuts and scalar fallback rules
are described in [normal.md](normal.md). Both intermediate words and final
results are compared lane by lane with the scalar kernels.

## 1. Contract

`f_slice(x, out)` sets `out[i]` to `f(x[i])`, bit for bit, for every `i`, on
every target, with or without the `simd` feature. It panics if `x` and `out`
have different lengths, as `reduce::dot` does. So the batched functions add
no claim of their own: each inherits its scalar function's (correct rounding
for `exp`, `exp2`, `ln` and `log2`; correct rounding where its rounding test decides, and
`(1/2 + 2^−70)` ulp otherwise for `ln_1p`, `(1/2 + 2^−69)` ulp otherwise for `log10`,
or `(1/2 + 2^−65)` ulp otherwise for `expm1`).

- **Without `simd`** each loops its scalar function.
- **With `simd`** each runs in lanes ([arch.md](arch.md)). Every lane performs
  the scalar function's first stage operation for operation: its
  special-argument screen, its argument reduction, its evaluation and its
  rounding test (§4, §5); for `ln` that is the reciprocal stage, for
  `exp` and `exp2` their stages, for `expm1` its small polynomial or stages,
  for `ln_1p` stage H. A lane the screen sends elsewhere,
  or the rounding test doesn't decide, calls the scalar function from that
  point on (for `ln_1p`, from stage B).
- **The backend cascade.** The slice runs through the backends the CPU has,
  widest first: AVX-512F, AVX2 and SSE2 on x86-64, and NEON on aarch64. Each
  backend takes as many whole chunks of its own width as remain. So a slice
  or a remainder of at least two elements still runs in lanes: seven
  elements on AVX-512F run as one AVX2 chunk, one SSE2 chunk and one scalar
  call. Only a last single element, or a target with no lane backend, is
  left to the scalar function. Every backend returns the scalar bits, so the
  order in which they share a slice changes nothing.
- **Within the crate,** `log_space::log_sum_exp` evaluates its terms'
  exponentials with `exp_slice`, and `log_space::log_sum_exp_pairs` its pairs'
  exponentials and logarithms with `exp_slice` and `ln_1p_slice`, so they
  return the same bits too ([log_space.md](log_space.md), decision 7).
- **The `std` feature** turns on runtime CPU detection. It changes which
  backend runs, so speed, never a result. The library stays `no_std`.

**Why the bits are the scalar function's, by construction.** IEEE 754 fixes
each binary64 operation's result, and every lane operation is that operation
([arch.md](arch.md), "the floating-point environment"). A lane that performs the
scalar stage's operations on the same argument therefore computes the
same values, word for word, and the same rounding test on them. If the
test passes, the scalar function's stage passes it too and returns the
same value; if not, the lane continues where the scalar function does. The one operation that
differs between backends is `two_prod`'s error term, which §2 shows is the
same bits wherever a kernel uses it. The computations written differently are
`ln`'s and `ln_1p` stage H's equality tests, which §3
shows are the same value, and `exp`'s test
and scaling, which §4 shows return the same bits.

This doesn't rest on correct rounding. (It would follow from it too for `exp`
and `ln`: two correctly rounded evaluations agree whatever their operations.
But `ln_1p` isn't proved correctly rounded everywhere, and agreement
operation for operation is what the tests check.)

## 2. The error-free product: FMA or Dekker, the same bits

`eft::two_prod(a, b)` returns `p = RN(a·b)` and `e`, computed by Dekker's
split and Veltkamp's product. On its domain `D` — `a·b = 0` or
`|a·b| ≥ 2^−969`, with `|a| ≤ 2^e_a`, `|b| ≤ 2^e_b`, `e_a, e_b ≤ 994`,
`e_a + e_b ≤ 1020` — `p + e = a·b` exactly
([double-word.md](double-word.md): `two_prod_exact`,
`formal/two-prod/TwoProdBinary64.v`, Flocq's `Dekker` theorem; overflow
excluded by `two_prod_ieee`, `formal/binary64/IEEE64Eft.v`).

On a backend with a hardware fused multiply-add (NEON, AVX2 with FMA,
AVX-512F, and SSE2 in a build that targets `fma`) the lane `two_prod` computes
`e' = RN(a·b − p)`, one fused operation (`mul_add(a, b, −p)`). On the scalar
backend and SSE2 without `fma`, which have none, it performs Dekker's
operations as `eft.rs` writes them. **On `D`,
`e' = e` bit for bit:**

1. **A nonzero error.** `e` is a binary64 number equal to `a·b − p`, so
   `a·b − p` is representable, and rounding it returns it: `e' = a·b − p = e`.
   (The FMA rounds the exact `a·b − p` once; it has no intermediate rounding to
   go wrong.)
2. **A zero error.** Then both are `+0`.
   - *FMA.* Under round-to-nearest an exact zero sum of operands of opposite
     sign is `+0` (IEEE 754-2019 §6.3). If `a·b ≠ 0`, the sum `a·b + (−p)` is
     such a sum. If `a·b = 0`, `p` is a zero with the product's sign, so `−p`
     has the opposite sign, and the sum is again `+0`.
   - *Dekker.* `e` is a chain of rounded sums, and a rounded sum is `−0` only
     when both addends are `−0`. Its first term, `a_h·b_h − p`, is `−0` only
     if `a_h·b_h = −0` and `p = +0`. On `D`, `p = +0` means `a·b = 0` with
     `a` and `b` of the same sign. The split's head of `±0` is `+0`, so if
     `a = ±0`, `a_h·b_h = −0` needs `b < 0`, hence `a = −0`, and then
     `a_t = −0` makes the third term `a_t·b_h = +0`, so the third partial sum
     is `+0`. The case `b = ±0` is symmetric, through the second term. So `e`
     is never `−0` on `D`.

`exp2` stage B uses `two_prod(d, LN2_HI)`. The screen gives
`2^−55 ≤ |x| < 1016`; reduction leaves `d = x − n/512` exactly.
If `n = 0`, a nonzero `d` is at least `2^−55`. Otherwise the smallest
nonzero distance occurs beside `1/512`, whose lower neighbour is `2^−62`
away. Hence `d = 0` or `2^−62 ≤ |d| ≤ 2^−10`, and `1/2 < LN2_HI < 1`:
the product is zero or at least `2^−63`, safely in `D`.
`expm1`'s small polynomial uses `two_prod(x, x)` for
`2^−54 ≤ |x| < 2^−5`, so the product is at least `2^−108`, also in `D`.
Both kernels substitute in-domain placeholders for inactive lanes before
these operations. NaNs, infinities and tiny inputs therefore never enter
the fused product outside its proved domain.

`exp`, `ln` and `ln_1p` need no `two_prod`: their products that must be
exact are exact by construction with plain multiplications.

**Scalar kernels.** The same equality lets scalar kernels use the fused error
term. `eft::two_prod_d` computes `RN(a·b − p)` with one fused multiply-add
when `std` is enabled and the build targets x86 FMA (`target_feature = "fma"`)
or aarch64 NEON (`target_feature = "neon"`, which includes binary64 FMA), and runs
Dekker's operations otherwise. It is crate-private, and every call names the
proof that keeps its arguments in `D`: the normal family's exact half square
(`NormalGaussianKernel.normal_half_square_exact` and the negative log-tail
table's `NormalLogFirst.normal_log_first_square`), its scaled argument
`a/√2` (`DoubleWord::mul_f64_d`, `NormalFastScaledArgument`) and its CDF first
stages' products (`NormalTailFirst`, `NormalCenterFirst`), and erfcx's products, reciprocal, square,
quotient and reflection square (`ErfcxProduct`, `ErfcxReciprocal`,
`ErfcxSquare`, `ErfcxQuotient`, `ErfcxReflectionSquare`). The public
`eft::two_prod` and `DoubleWord`'s operations stay Dekker's on every build,
since their callers' arguments are unconstrained. `scripts/check_fma.sh`
builds with FMA, runs the tests and the determinism digest, and requires both
cross-check corpora byte-identical to a Dekker build's. On x86 the baseline
explicitly disables FMA; on aarch64 it disables `std`, keeping the same
arithmetic API while selecting Dekker. The ARM test jobs run this gate as
well as the x86 FMA job.

**Proved.** `formal/binary64/LaneTwoProd.v` proves it: on Dekker's domain the
fused error term `RN(a·b − p)` and `two_prod64`'s error are the same word, a
zero's sign included (`two_prod_fma`, with `two_prod_zero_error`: the error is
never `−0`).

The test `lane_two_prod_is_efts_two_prod` compares the lane product with
`eft::two_prod` bit for bit: on random encodings without FMA, and on `D`, with
zeros of both signs, with it.

`exp`'s lane kernel uses no `two_prod`: its stages' only product that must be
exact, stage B's `A·r_h`, is exact as a plain product ([exp.md](exp.md) §6),
so no backend uses a fused multiply-add for `exp`.

## 3. The interval rounding test

`ln`'s reciprocal stage and `ln_1p`'s stage H test `lb == ub`, where
`lb = s + (lo − eps)` and `ub = s + (lo + eps)`. The lanes perform the
same additions and compare with `le` both ways. That is `==` for every
pair of non-NaN operands, signed zeros included (IEEE 754-2019 §5.11).
The stages' finite bounds exclude NaNs on every lane they try.

## 4. `exp`

Per lane, as `exp` and `Stages::of` write them ([exp.md](exp.md) §3–§7):
1. **The screen** in lanes: `|x| < 704`, as an ordered comparison of `|x|`
   with 704. It holds exactly where `exp`'s comparison of encodings does: both
   are false for NaN. Lanes that fail it go to `exp`.
2. **The reduction** in lanes: `n = (x·INV_N + S) − S` and `r1 = x − n·S_L1`.
   Per lane, as `Stages::of` computes them: `n` as an integer from `t`'s
   encoding, `j = n & 511`, `k = n >> 9`, the table pair `T_j` (no gather)
   and `2^k` from its encoding.
3. **Stage A** in lanes, as `Stages::a_value` computes it, and its test.
4. **Stage B** in lanes, as `Stages::b_value` computes it, the mask of
   `T_j`'s low 32 bits included, and its test, when a lane in the chunk is
   undecided by stage A; a select takes stage B's result on those lanes.
5. **The scaling** by `2^k` in lanes.
6. **Scalar completion.** A full decision mask returns the scaled vector
   directly. Every in-range bit is then set (`LaneStaged.lanes_mask_bit`).
   Otherwise the kernel passes the input and result vectors to the cold
   path (§7), which replaces only lanes with a clear decision bit. This
   keeps per-lane array access out of the common loop. The selection is
   the one proved by `LaneExp.exp_lanes_ok`.

**The test and the scaling, written differently, return the same bits.**
`exp`'s test compares `low = RN(y + RN(l − E))` with `high = RN(y + RN(l + E))`
as numbers; the lanes compare their encodings. On every lane past the screen
both are positive normal numbers (`y + l` lies near `[1, 2]`), and two such
numbers are equal exactly when their encodings are. `exp` scales by adding `k`
to the exponent field; the lanes multiply by `2^k`. The product is exact and
normal (`|k| ≤ 1016`), so it is the same number, with the same encoding.

### `exp2`

The screen and reduction reproduce `exp2::stages`: `2^−55 ≤ |x| < 1016`,
`t = x·512 + S`, `n = t − S`, `d = x − n/512`. The shared table loader
uses the low nine integer bits for `j` and the rest for `k`. Stage A uses
`d·LN2_HI`; stage B compensates that product (§2), then splits it into
`rh` and `rt`. Both call the same lane polynomial evaluators as `exp`.
Their tests use `exp2`'s own bounds, `2^−59` and `2^−70`. Scaling is exact
on the screened normal-result domain, as for `exp`. Screened or undecided
lanes call scalar `exp2`, including every subnormal-result input.

### `expm1`

Inputs with `|x| < 2^−54` return `x` directly, preserving signed zero.
For `2^−54 ≤ |x| < 1/32`, the kernel evaluates `small_fast`'s polynomial,
exact square and double-word additions in the scalar order. Its rounding
test is `ln::decide_with`: the ulp comes from the leading word's exponent,
and the gap is halved at powers of two before the final half-gap comparison.
All evaluated leading words and ulps are normal on this domain.

For `|x| ≥ 1/32`, `|x| < 704`, `x > −37`, the kernel shares `exp`'s
reduction and both stages, then reproduces `expm1::stages::parts`:
`two_sum(h, −2^−k)`, the low-word addition and the subtraction error bound.
Since `−54 ≤ k ≤ 1016`, both `2^k` and `2^−k` are normal; subtracting
`bits(2^k)` from `2046·2^52` constructs `2^−k` exactly.
The interval test uses numerical equality (§3), followed by the same
power-of-two product as the scalar stage. Small and general evaluations
run only when the chunk contains an eligible lane, and stage B only when
stage A leaves an eligible lane undecided. All remaining lanes call scalar
`expm1`, including the Q128 accurate paths.

These are operation-for-operation SIMD transcriptions of the scalar
kernels. The scalar Coq theorems and certificates retain their stated
coverage. **For `exp`, `exp2`, `expm1`, `ln`, `ln_1p`, `log2`, `log10`, `asinh`, `asin`, `atan2`, `erfcx`, `sin`, `cos`, `sincos`, `tan` and the standard normal density the lane equivalence is proved, as it is for the tridiagonal solver's batched column kernel:** `formal/exp/LaneExp.v`,
`LaneExp2.v` and `LaneExpm1.v` transcribe the lane kernels over the lane model of
`formal/binary64/LaneModel.v` and prove that, on every lane of every chunk
width, they return `exp_entry` and `exp2_entry` of that lane's argument
(`exp_lanes_ok`, `exp2_lanes_ok`, `expm1_lanes_ok`): the screen is the scalar screen
(`flt_abs_bits`, `active_iff`), each stage's words are the scalar stage's, the
test on encodings is the scalar test on numbers and the product by `2^k` is
the scalar exponent addition (`LaneDecide.decide_const_lane`, `scale_by_pow2`),
and `LaneStaged.staged_spec` and `merged_spec` state what a chunk holds in terms of each
lane's own words; the relative rounding test of `expm1`'s small branch is the scalar
`decide_with` (`LaneRelative.lane_relative_eq`). `exp2`'s error-free product is proved the same word on a
backend with a fused multiply-add and on one without (§2,
`LaneTwoProd.two_prod_fma`).
`formal/ln/LaneLn.v`, `LaneLnFallback.v` and `LaneLnTop.v` do the same for `ln`
(`ln_lanes_ok`): the subnormal scaling, the integer normalization, the
packed-table gather and the reciprocal stage give each lane the words of the scalar
`ln_stage` (`ll_stage_ok`, `ll_stage_decide`; the fused residual is the split
reduction's, `LnExactFma.v`); the shared double-word fallback gives each lane
`lf_ln_fast_value` (`ll_fb_ln_ok`, with `LaneTwoProd` for its products); and the lane
relative test is the scalar `decide_with` on the fallback's high word
(`fb_accept`). Whether the fallback or the scalar function finishes an undecided
lane depends only on how many lanes are open, and the theorem holds for each.
`formal/ln/LaneLn1p.v` does the same for `ln_1p` (`ln1p_lanes_ok`): stage H's float
screen is the scalar bit screen on every encoding (`l1_mask_iff`, `screen_complete`);
its split, table loads, polynomial and interval test give each lane the words of
`stage_h_parts` and decide it exactly when `stage_h` does (`l1_stage_ok`,
`l1_stage_decide`); stage B and the special values stay scalar; and the
double-word fallback gives each lane `lf_ln1p_fast_value` (`l1_fb_ok`, on top of
`ll_fb_ln_ok` and the polynomial of `LnFastPoly`), whose relative test is the scalar
`decide_with` (`ln1p_accept`). The accurate path is one shared function, `ln_1p_accurate`.
`formal/ln/LaneLogRadix.v` does the same for `log2` and `log10` (`log2_lanes_ok`,
`log10_lanes_ok`): the screen is the scalar special-value screen on every active
lane (`rx_active_facts`); `ln`'s double-word fallback gives each lane `lf_ln_fast_value`
(`log10`) or `lf_ln_y` and the exponent (`log2`, `ll_ly_ok`); `mul_dw` is the scalar
`mul64` because the grids of `LogRadixGrid.v` put every `two_prod` operand in its proved
domain (`vmul_dw_lane`); the `log2` exponent is added exactly where it is nonzero
(`rx_value2_lane`, `rx_fe_zero`); and the relative test is the scalar `decide_with`
wherever the value is bounded (`radix_accept`). A lane not accepted takes the scalar
function's word, so the theorem needs no further case.
`formal/asinh/LaneAsinh.v` does the same for `asinh` (`asinh_lanes_ok`): the screen is
`asinh`'s on every live lane (`ah_live_facts`, `ah_classes`); the series, the logarithm of
`x + sqrt (x^2 + 1)` (four stages, each lane's words the scalar's, `ah_log_lane`, with the
square roots the scalar function per lane and every `two_prod` in its proved domain) and the
large form give each lane `asinh_fast` (`ah_y_lane`); the relative test is the scalar
rounding test on the fast value's high word (`radix_accept` with `asinh_fast_ok`); and the
sign is or'd into the encoding (`land_pos`). A lane not accepted takes the scalar function's word.
`formal/asin/LaneAsin.v` does the same for `asin` (`asin_lanes_ok`): the screen is `asin`'s on
every live lane (`live_word_asin`); `Reduced::of` on lanes gives each lane the scalar
`asin_reduced` (`as_reduce_direct`, `as_reduce_comp`, whose square root is the scalar function per
lane and whose `two_prod` is in its proved domain), the series gives each lane `asin_series`
(`as_series_lane`: the small branch where `i = 0`, otherwise the table row the lane gathers, with
`th*c_hi` in `two_prod`'s domain from `t_split` and the table's slopes in `[1, 2]`), and
`Reduced::fast` gives each lane `asin_fast` (`as_fast_comp`, `as_fast_direct`); the relative test is
the scalar rounding test on the high word (`fast_facts`, `lane_relative_eq`); and the sign is or'd
into the encoding. A lane not accepted takes the scalar function's word.
`formal/atan2/LaneAtan2.v` does the same for `atan2` (`atan2_lanes_ok`): the screen selects the lanes whose
larger magnitude is in `[2^-100, 2^900]` and whose ratio is at least `2^-898` (so the scalar function's
tiny-ratio path is never the one a lane would take, and the angle's leading word is at least `2^-900`,
`live_core`, `yh_lower`); the exponent-field scale is `2^-e` exactly and the double-word ratio is
`atan2_ratio` (`at_scale_value`, `at_ratio_lane`, with `two_prod`'s product in its proved domain);
the series is `atan2_series` (`at_series_lane`, as `asin`'s with 64 rows whose leading slopes are in
`[1/2, 1]`); the four forms are `atan2_post`'s (`at_angle_lane`, with `mul_f64_64` for `pi`); the relative
test is the scalar rounding test on the angle's high word; and the sign of `y` is or'd into the encoding.
`formal/trig/LaneTrig.v` does the same for `sin`, `cos`, `sincos` and `tan` (`sin_lanes_ok`,
`cos_lanes_ok`, `sincos_lanes_ok`, `tan_lanes_ok`). The reduction and the split of its remainder into
`(hi, lo)` are the scalar integer reduction's, one lane at a time, so each lane's input is
`trig_q_split q` of the scalar remainder; `fast_pair` on lanes is then the scalar `trig_fast`
(`tr_fast_lane`): the table index and residual are `trig_table_residual`, the polynomials are
`trig_sin_residual` and `trig_cos_residual` (`tr_sin_t_lane`, `tr_cos_m1_lane`), the four double-word
products are `trig_mul_dw` (`vmul_dw_lane`) and the sums are the scalar's `add64`. The only operations
that need a domain are the error-free products, and each is in its proved domain: the square of the
residual (`tr_core_lane`) and the table-times-residual products (`vmul_dw_lane`, the operands' proved
readiness, which gives `two_prod`'s product the same bits on a backend with a fused multiply-add and on
one without). The quadrant and sign selection are `trig_fast_selected`'s (`tr_selected_lane`,
`sel_cos_odd`); the relative test is the scalar rounding test on the selected value's high word
(`tr_dec_ok`, `lane_relative_eq`), so an accepted lane holds `trig_finish`'s word (`tr_acc_ok`), and any
other lane takes the scalar function. `tan` adds the checked double-word division: its admission is the
scalar's in the scalar's order (`tn_ok`, `tn_divide_of_ok`), its arithmetic is `div64` (`tn_div_lane`,
with the product of the divisor and the leading quotient proved far from underflow, `tn_domain`), and the
exact-zero screen is `checked_admit` (`tn_acc`). The pair kernel's two decisions are both required before
either word is taken (`tr_pair_ok`).
`formal/erfcx/LaneErfcx.v` does the same for `erfcx` (`erfcx_lanes_ok`): a chunk whose lanes all lie in
one region runs that region's kernel and a mixed chunk sends each lane to its region, so every lane's
word is `erfcx_entry64` of its argument. The table stage is the scalar `table_eval64` on each lane
(`LaneErfcxTable.v`: each lane gathers its row and reduced argument with the scalar `t_reduce`, and
every later operation is the scalar's in its order); the middle tail is the scalar `middle64`
(`LaneErfcxMiddle.v`, with `two_prod` in its proved domain for the four error-free products); the large
tail is `tail64` below the scaling limit and `scaled_quotient64` above it (`LaneErfcxTail.v`), and its
final test is the scalar rounding test, or, at and above the subnormal boundary, the scalar
`subnormal_candidate64` and `subnormal_accept64` (`LaneErfcxYb.v`: the one-unit adjustments by the
residual are exclusive, and the encoding arithmetic stays inside the subnormal range); the negative
branch is `reflection_value64` (`LaneErfcxReflect.v`: the exponential stage is `reflection_exp64` on the
lane's square, the table value at `-x` is subtracted for `k <= 104`, and the scale is `2^-(k+1)`), with
its final scaling `erfcx_scale_normal64`. The relative test is the scalar `decide_with` on the high
word (`LaneErfcxRegions.v`), and a lane it does not accept takes the scalar function's accurate path.
A mixed two-lane chunk takes the scalar function, and in a wider mixed chunk a region with one lane
does too; a region with several lanes runs its kernel on the chunk with the other lanes replaced,
which leaves each of its lanes' arguments unchanged (`mixed_ok`).
`formal/normal/LaneNormalPdfTop.v` does the same for the standard normal density (`pt_out_ok`): every
lane's word is `normal_entry64 NormalPdf` of its argument. A chunk whose lanes are all below `2^-33`
holds the density at zero and one whose lanes are all at or beyond the zero threshold holds zero
(`entry_pdf_small`, `entry_pdf_zero`). The regular path (`LaneNormalPdf.v`) is the scalar first stage on
each active lane ([normal.md](normal.md), the density's first stage): the exact half square
(`half_square_lane`, `two_prod` in its proved domain), the `two_sum` with `-ln sqrt(2π)`, and exp's stage A at
the double-word argument with the table pair and `2^k` (`pf_lane`). The lane compares encodings and multiplies
by `2^k` where the scalar test compares numbers and adds `k` to the exponent field; on these words the two agree
(`decide_const_lane`). So a lane the test decides holds the scalar first stage's value, which the scalar entry
returns (`pf_entry`), and every other lane takes the scalar function. Beyond `|x| = 37` and below the zero
threshold, `LaneNormalFinite.v` transcribes
`finite_tail::lanes::decide` and proves each lane is `normal_finite_density64` (`ft_lane`): the mantissa is the
shared exponential stage, `reflection_exp64` (`rf_exp_lane_wide`, on the finite tail's `|s| < 762`), the
normalising `two_sum` and the product by the density constant (`np_mant`); the candidate
words scaled by `2^(k+600)` (`ft_scaled_lane`), the normal-grid test as the scalar `decide_with`
(`ft_normal_branch`) and the underflow grid's one-unit adjustments and acceptance as the scalar
`normal_underflow_fast64` (`ft_under_branch`); a lane it does not accept takes the scalar accurate path.

`formal/normal/LaneNormalCdfKernel.v` and `LaneNormalCdfTop.v` do the same for `cdf`, its complement and
`centered` (`ck_out_ok`, `ct_out_ok`): every lane's word is `normal_entry64` of its argument. The central
first stage is `center_first_parts` in every lane (`cf_parts_lane`, `LaneNormalFirst.v`) and the outer first
stage is `tail_first_parts` (`tf_parts_lane`, `LaneNormalTailFirst.v`: the exact half square, exponential stage
A, the scaled `erfcx`, one exact product and the scale). Each lane's rounding test is the scalar interval
decision on the same words, so a lane decides exactly when the scalar first stage does and holds its value
(`cs_lane`). A chunk whose lanes all lie in `[2^-33, 1/2]` runs the central stage alone. Otherwise the
screened path (`cs_out`) runs the stages on the lanes in `[2^-33, 36]` below the saturation threshold, with
a substitute argument in every other lane; an undecided lane takes the scalar function's later stages, and
a screened-out lane the scalar function. One screened lane, or a two-lane chunk split between the regions,
takes the scalar function throughout, except that a chunk wholly in `[2^-450, 2^-33)` forms the linear term
`normal_center_small64` and the fast dispatch's rounding test in every lane (`sm_lane`). Beyond `|x| = 37` the finite tail is
`normal_finite_tail64` (`ft_tail_lane`) and a lane it rejects takes the accurate path as the scalar entry
does (`entry_cdf_far`); the saturated chunks are the scalar special values (`entry_cdf_one`,
`entry_cdf_zero`, `entry_cent_sat`, `sat_half`).

`formal/normal/LaneNormalLogCdf.v` does the same for `log_cdf` (`lk_out_ok`): every lane's word is
`normal_entry64 NormalLogCdf` of its argument. The regular path's three candidates are the scalar fast
words (`central_log_lane`, `neg_log_lane`, `pos_log_lane`). The central CDF and the negative tail's
scaled `erfcx` factor (`nt_e_lane`) share the normalized reciprocal logarithm and low-word
correction (`lr_ln_lane` from `ll_normal_parts_eq` and `ll_stage_ok`). The negative tail also combines the exact half
square and `ln 2`. The positive tail uses `log_complement`, whose regular branch is stage B of `ln_1p`
on the lane (`stage_b_value_ok`, `formal/ln/LaneLnStageB.v`: the small branch and the table branch, each the
scalar `stage_b_parts` words). The log guard `2^-62` is the scalar decision `normal_log_decide64`
(`rl_decided_scalar`), so a lane its test accepts holds the word the scalar fast dispatch returns
(`reg_log_lane`, `entry_log_dispatch`). Below `-37` the far tail is `formal/normal/LaneNormalLogTail.v`: the
first stage's table correction and exact half square (`first_lane`, with the `ln` interval test
`ll_decide_ok`), the moderate candidate (`direct_lane` for the reciprocal logarithm stage, `moderate_lane`) and
the huge candidate scaled by `2^-480` (`second_lane`), each accepted by the same relative test as the scalar
`decide_with` (`lane_relative_eq`); a lane is accepted exactly when the scalar far dispatch decides
(`decide_lane`), and a lane it rejects takes the accurate path as the entry does (`entry_log_far_neg`).
The positive finite tail negates `normal_finite_tail64` (`ft_tail_lane`, `entry_log_finite_pos`), and the
saturated chunks are the scalar special values (`entry_log_zero`, `entry_log_inf`).

The `fast` namespace's lane kernels have the same proofs against its scalar models
([fast.md](fast.md)); they have no rounding test, so each is a transcription.
`formal/fast/LaneFastExp.v` gives each lane `fast_exp_entry64` (`lfe_cubic_lane`) and
`fast_exp_quadratic64` (`lfe_coarse_lane`) for every input word: the gathered table word plus the
shifted reduction index is the scalar model's scaled high word (`lfe_scaled_lane`).
`LaneFastLn.v` gives each lane of `bounded_positive` and `bounded_normal` `fast_ln_regular64`
(`lfl_positive_lane`, on `ll_stage_ok`). A chunk of either slice engine holds the public entry's
word in every lane, the scalar packets included (`lfe_exp_out_ok`, `lfe_coarse_out_ok`,
`lfl_general_out_ok`, `lfl_normal_out_ok`; `bounded_normal_pair` and `bounded_normal_quad` run
`bounded_normal`'s operations on two and four chunks, which the model takes as one wider chunk).
`LaneFastCdf.v` does it for `norm_cdf` (`lfc_out_ok`): the body and outer rows, the far tail,
saturation and the strong fallback give each lane `fast_cdf_saturated_split64`, with the half
square's `two_prod` in its proved domain. `LaneFastLogCdf.v` does it for `log_norm_cdf`
(`llc_out_ok`): each lane's word is `fast_logcdf_entry64`, the table lanes being the scalar table
evaluation (`llc_table_lane`). `fast::erfcx_slice` and `normal_pair_slice` run the scalar function
per element. The proofs model one chunk; which chunk width and backend take which elements is
tested, as for the strong slices.

`formal/ln/LaneTridiagonal.v` does the same for the tridiagonal solver's batched column kernel, which is
a batch operation rather than a function of one word: a chunk of `w` right-hand-side columns
runs the scalar forward and backward recurrence in lockstep, one column per lane. The chunk
returns its columns exactly when every column's scalar solve succeeds, and then each lane's
column is the scalar solve's (`lane_solve_some`); a refusal is a column whose scalar solve
refuses (`lane_solve_none`, always `Range`). The store test `|v| <= f64::MAX` is the scalar
`is_finite` on every word, including NaN and the infinities (`fle_max_finb`, from the largest
finite number's value and `finite_le_max`). The cascade of widths and the scalar finish run the
same recurrence per column, so the batch succeeds exactly when every column does.
The model's operations are the vendors' instructions, assumed
([arch.md](arch.md), "What the proofs assume"); the formal gate compares the
extracted model with the Rust kernel on every backend of the corpus host,
chunk by chunk.

The obstacle solver also checks independent interior rows in lanes.
The [row check](tridiagonal.md#independent-interior-rows) uses a scalar replay
for uncertain lanes. `TridiagonalObstacle.obstacle_replay` covers the ordered
filter in the scalar model. Backend tests cover its implementation.

The slice forms are proved above the chunk theorems: under every segmentation
of a slice into chunks, padded tails and scalar elements, each output is the
scalar function of its input (`formal/binary64/LaneDriver.v`, `drive_ok`, and a
`*_slice_ok` theorem in each kernel's file; `tridiagonal_batch_ok` for the
solver's batch, which can also refuse). That a Rust driver is such a
segmentation — that it writes each output from its own input — is not proved:
the formal job compares the public slice functions with the extracted driver,
and the tests run every short length at several offsets
([assurance.md](assurance.md)).

## 5. `ln` and `ln_1p`

**`ln`:**
1. **The screen** per lane: NaN, `x ≤ 0`, `+∞` and `1` go to `ln`.
2. **The reduction** returns exactly `Reduced::of`'s significand and exponent.
   A packet of normal inputs skips subnormal scaling. Otherwise a subnormal
   `x` is scaled by `2^54`, selected per lane. For the resulting normal
   encoding `b`, let `u = b - OFF`, wrapping modulo `2^64`. Clearing the low
   52 bits of `u` and subtracting it from `b` constructs the same `y` as the
   scalar exponent-1022/1023 choice. The exponent before scaling correction is
   `((u + 1024*2^52) mod 2^64) >> 52`, less 1024. Its biased value is in
   `[2, 2048]`; embedding it below the encoding of `2^52` and subtracting
   `2^52+1024` (or `2^52+1078` after scaling) gives the exact integer exponent
   in binary64. `LnNormalized.fused_normalization` proves the integer identity.
3. **The reciprocal reduction:** the 512-entry table index and loads are per
   lane. The normalized `y` already lies in `[0x1.6ap-1, 0x1.6ap0)`, so
   `LnNormalized.reduced_stage_exponent_zero` permits removing the shared
   stage's second exponent extraction and reciprocal scaling. A lossless
   8 KiB layout packs the reciprocal into the log high word's ten unused low
   bits, retaining the log low word. SIMD masking and shifting recover the
   original words. The flat pair layout scales the cell index in lanes before
   extracting scalar indices, allowing eight-byte indexed loads without a
   separate shift for each lane. `packed_pair_index` proves both word indices
   remain in the 1024-word layout. Constant assertions and `LnNormalized.packed_tables_lossless`
   check every generated entry. `gather_pair_wrapped` bounds both words inside
   the arch crate. AVX-512 narrows masked indices before extraction and loads
   each adjacent pair in one 128-bit operation, then transposes the pair words.
   The general reciprocal stage retains its
   original layout and exponent handling. Masking the low ten significand bits
   produces `hh`; the lanes form
   `hl = h − hh` and `z = (hh·rs − 1) + hl·rs`, exactly as `stages::reduce`.
   Normalized ln on a backend with hardware FMA computes `fma(y,rs,-1)`
   instead. `LnExactFma.reduced_fma_identical` proves the exact same residual
   bits, including positive zero; the non-FMA and general stages retain the
   split. The polynomial and reconstruction operation order is unchanged.
4. **The reconstruction** computes `E·L1`, `E·L0`, the degree-six polynomial,
   `(s, lo)` and `eps`, operation for operation as `ln::stage::parts`.
5. **The interval test** in lanes (§3), followed by the shared double-word
   fallback below. The word-for-word test checks all three values
   `(s, lo, eps)`, including each reciprocal-table boundary and its neighbours.

**`ln_1p`:** stage H ([ln.md](ln.md) §7), as `ln::stages::stage_h_parts`
writes it.
1. **The screen** per lane: lanes outside `2^−46 ≤ |x|`, `−1 < x < 2^53`
   (NaN included) go to `ln_1p` past stage H (stage B, then the fallback),
   and compute stage H on the placeholder 1, whose result is discarded.
2. **The split** in lanes: `s0 = 1 + x`, `l = x − (s0 − 1)`.
3. **The index** per lane, from `s0`'s encoding: `u = bits(s0) − OFF`,
   `E = u >> 52` (arithmetic), `i` the next 9 bits; `R[i]·2^−E` as the
   encoding `bits(R[i]) − (E << 52)`; the table loads of `TH`, `TL` and
   `(E·L1, RN(E·L0))`. No gather instruction is used.
4. **The evaluation** in lanes: `hh` (`s0` with its low 10 bits cleared, by a
   mask), `hl = s0 − hh`, `z = (hh·rs − 1) + hl·rs`, the table sums, `l·rs`,
   the polynomial by Estrin's scheme, `s`, Fast2Sum's `e1`, `lo` and `eps`,
   each operation as the scalar stage writes it.
5. **The test** in lanes (§3); lanes it doesn't decide go to `ln_1p` past
   stage H.

### Shared logarithm fallback

When at least two eligible lanes remain, `ln/lanes/fallback.rs` evaluates
the shared degree-nine polynomial and reconstruction in lanes. It uses
`lanes::add_dw`, `add_f64` and `decide_relative`, also used by the small
`expm1` path. Every addition and multiplication follows the scalar order;
only the error term of `two_prod` uses hardware FMA on eligible backends (§2).

`ln` screens special lanes before evaluating the fallback. `ln_1p` tries
scalar stage B, then groups the remaining finite inputs. Its small branch
uses `(x, 0)` directly; its general branch splits `1 + x`, evaluates `ln h`,
and adds `l/h`, including subnormal quotients. Inactive lanes use finite
placeholders. A single pending lane uses scalar completion; rejected
fallback decisions use the scalar Q128 accurate path.

The word tests compare both fallback words and each rounding decision,
including accepted and rejected cases. Separate tests repeat actual
undecided arguments across lanes and mix them with decided and special
arguments. The scalar fallback and public-entry proofs are in `docs/ln.md`;
intermediate-word tests and the cross-target digest check lane equivalence.

### `log2` and `log10`

Both radix kernels reuse the shared `ln` reduction, table reconstruction and
polynomial. `log10` scales the full fast `ln x`; `log2` scales `ln y` and adds
the exact integer exponent only where it is nonzero. The reciprocal pairs
use the scalar `DoubleWord::sum` sequence, and the shared lane multiplication
preserves every subsequent rounding. The scalar proof establishes the product
underflow conditions from grids `2^-623` and `2^-109` ([log2.md](log2.md)).

NaNs, negative inputs, signed zeros, infinity and one are screened before
reduction. Their inactive lanes receive `2`, keeping the evaluated logarithm
nonzero; the original inputs go to the scalar entry for their specified result.
The same relative rounding test decides ordinary lanes, and undecided lanes
use the scalar entry. The public slices use the existing backend cascade and
scalar remainder. No accuracy flag or separate numerical contract is introduced.

## `asin`

`asin_slice` (`asin/lanes.rs`) runs `asin`'s whole fast path in lanes: the
screen (a NaN, `|x| ≥ 1` and `|x| < ASIN_IS_X` are the scalar function's own
results), `Reduced::of` (the complement's `u = (1 − x)/2`, `s = √u`, the
`two_prod` residual and `two_sum`), `series` (the shifter index, the small
series and the 45-segment table branch, both computed on every lane and
selected by whether the index is zero), `Reduced::fast` (`2·series` as
`mul_f64` rounds it, then `π/2 − δ`) and the rounding test at
`EPS = 2^-62(1 + 2^-50)`. Table rows are read a lane at a time, as `ln`'s
are. `√u` is the scalar `sqrt`, per lane, exactly as `Reduced::of` calls it.
When no lane takes the complement, the reduction returns `(x, 0)` before the root
and the division. The selects would discard both, so the bits are the same.
A lane the screen or the test doesn't settle calls `asin` itself, from the
start. Every operation is the scalar operation in the scalar order, with
`two_prod` as §2 states, on its domain: the arguments are `s` (at least
`2^-27`), `t_hi` (zero or at least `2^-900`: `docs/asin.md` §4) and `2`.

## `asinh`

`asinh_slice` (`asinh/lanes.rs`) runs `asinh`'s fast path in lanes: the screen
(a NaN, `±0`, `±∞` and `|x|` up to the threshold are the scalar function's own
results), the series below `2^-7`, the logarithm of `x + √(x² + 1)` (the exact
square, the double-word `u`, `√u` and its Newton correction, `v`, then `ln`'s
double-word fast value through the shared fallback of §5 and `RN(v_lo/v_hi)`),
the large form `ln x + ln 2 + 1/(4x²)` from `2^28`, and the rounding test at
`EPS = 2^-63(1 + 2^-50)`. Each region runs only if some live lane is in it and
is selected by mask. `√u` is the scalar `sqrt`, per lane. A lane the screen or
the test doesn't settle calls `asinh` itself.

## `atan2`

`atan2_slice` (`atan2/lanes.rs`) takes paired arguments (`y[i]`, `x[i]`) through
the `Kernel2` form of the framework (`lanes::map2`, the same backend cascade). Each
lane runs `atan2`'s fast path: the screen (NaNs, zeros, infinities, and the pairs
whose larger magnitude is outside `[2^-100, 2^900]` or whose ratio is below `2^-898`
are the scalar function's), the smaller-over-larger ratio scaled by the exact power
of two read from the larger's exponent field, the double-word quotient with
`two_prod`'s residual, `atan t`'s table and series (as `asin`'s, with 64 rows), the
four forms (each only if some lane takes it), and the rounding test at
`EPS = 2^-62(1 + 2^-50)`. A lane the screen or the test doesn't settle calls `atan2`.

## `bivariate_normal`

`BivariateNormal::cdf_slice` and `bivariate_norm_cdf_slice`
(`bivariate_normal/lanes.rs`) take pairs, or triples with a correlation per
lane, through the same backend cascade; the kernel carries per-lane tables, so
it is a function of a context and not a `Kernel2`. The low-correlation node
loop runs in lanes with the scalar operation order, on the library's lane
`exp` and `norm_cdf`; the high-correlation series, the closed-form
correlations, NaN and saturated pairs, and any lane whose result is NaN call
the scalar evaluator. That every lane of a chunk holds the scalar word is
proved in `formal/bivariate/BvnLanes.v`; the argument, what the proof assumes
and the checks are in [bivariate_normal.md](bivariate_normal.md) section 12.

## 6. Checked by

- **Bit equality on every backend** (`src/lanes/tests.rs`): each kernel
  against its scalar function, on every backend the CPU has, from the widest
  down to the scalar backend, each run through the backend's `vectorize` as the
  library runs it. The corpora:
  - every binary64 in the function's reference fixture (`exp.json`,
    `exp2.json`, `expm1.json`, `ln.json`), arguments and results alike;
  - special values and their neighbours, and every threshold and branch edge
    of [exp.md](exp.md) §1 and [ln.md](ln.md) §7;
  - random encodings; for `exp` the whole domain, `[−30, 0]`, ties of `x/L`
    and every binade near zero; for `ln` every positive encoding, `[0.5, 2)`,
    the neighbourhood of 1 and the subnormals; for `ln_1p` `e^d` for
    `d ∈ [−30, 0]`, `z²/4` for `z ∈ [−6, 6]`, `[−1, 2^60]` log-uniform, every
    magnitude, the neighbourhoods of −1, `2^−7` and `2^53`, and stage H's
    table intervals' edges at every exponent of its range.

  `MORPHIQ_LANE_CASES` sets each random section's size (default 2^18, about
  0.8 to 2.4 million arguments per function); every remainder and lane
  position is covered by slices of every length from 0 to 17 at eight
  offsets.
- **The fast values word for word** (`exp/lanes/tests.rs`,
  `exp2/lanes/tests.rs`, `expm1/lanes/tests.rs`, `ln/lanes/tests.rs`): on the same corpora, every lane the scalar function
  would try its fast path on has the scalar fast value's bits: for `exp`, both
  stages' `(y, l)` on every lane past the screen, stage B's on every lane and
  not only those stage A leaves; for `ln`, `(s, lo, eps)`; for `ln_1p`,
  stage H's `(s, lo, eps)` on every lane it tries. `exp2` checks both stage
  words and decisions; `expm1` checks both subtraction triples and decisions,
  and the small polynomial's two words and decision. Rejected fast tests
  occur in these corpora and are counted. The new slice APIs also run directly
  against their independent reference fixtures with and without SIMD.
  This shows the kernels transcribe the scalar operations, which the final
  results alone could not: a different but accurate sequence would usually
  round alike.
- **Every cascade** (`every_lanes_cascade_returns_the_scalar_bits`): each
  subset of the CPU's lane backends, widest first, forced in turn, then the
  scalar function. It runs on slices of every length from 0 to 17 at eight
  offsets, and on 4,000 arguments of each function's corpus. On AVX-512F
  hosts that is all eight cascades of AVX-512F, AVX2 and SSE2. The
  `simd (avx512, sde)` job runs it.
  The cascade's width tests and counters decide only which backend runs
  which elements, and so speed, never bits. A mutant that skips a backend
  or recomputes elements by the scalar function survives these tests by
  design.
- **The public functions** on the dispatched backend, for every length from 0
  to 17 and a long slice, and their length check.
- **The error-free product** (§2).
- **The determinism digest's `exp_slice`, `exp2_slice`, `expm1_slice`, `ln_slice` and `ln_1p_slice`
  sections** ([determinism.md](determinism.md)), with and without `simd`.

- **No lane operation out of line** (`scripts/check_lane_codegen.sh`, in the
  `simd (avx512, sde)` job): the release library's disassembly has no call
  from a non-test function to an AVX2 or AVX-512F helper, other than the
  store and load at `lanes::cold` and the scalar-only
  `ln::lanes::finish_ln_1p` prefix, which enter and leave the wrapper (§7).
  An out-of-line operation still returns the scalar bits, so only the code
  shows it.
- **No unrequested gather** (the same script): only the kernels that contain
  bounded exp's lookup may hold a hardware gather, in the default and the
  `x86-64-v4` build. Other per-lane table reads go through
  `morphiq_numerics_arch::read_lane` ([arch.md](arch.md)).

**Backends in CI.** `MORPHIQ_REQUIRE_BACKENDS` fails the run when a listed
backend is absent, so each job states what it exercised: the `test` job
requires `avx2` and `sse2` on its x86-64 hosts and `neon` on its aarch64
hosts; the `simd (avx512, sde)` job runs the lane and arch tests under Intel's
Software Development Emulator (pinned in `.cargo/sde-version` and
`.cargo/sde-sha256`), requiring `avx512`.

## 7. Performance

The kernels are `O(n)` in the slice length and allocate nothing; each chunk of
`LANES` elements uses fixed-size arrays on the stack. The per-lane scalar
parts are the screens, the table indices and the table loads; no gather
instruction is used. Lanes sent to the scalar function cost a scalar
evaluation on top: about `2^−16.9` of `exp`'s arguments, 81 of 1,048,576
(`7.72·10^-5`) of `ln`'s mixed positive-encoding/near-one test corpus and, for `ln_1p`, the `2^−8.6` to `2^−16.7` that stage H leaves to stage B
([exp.md](exp.md) §7, [ln.md](ln.md) §7, §9), plus the screened ones. `exp`'s
stage B runs on a chunk only when stage A leaves one of its lanes undecided,
about one argument in 2^7.3.

The cascade adds at most one detection check and one feature-enabled call per
backend. On aarch64 it has one backend, NEON, so the NEON figures below are
unaffected. On x86-64 it lets a slice shorter than the widest chunk, such as
a two-element batch on AVX2 or AVX-512F, run on SSE2's two lanes instead of
the scalar function. Measured on one i9-10920X, a two-element slice beats the
scalar loop for every function, and a one-element slice costs 2.1–2.8 ns
more than a scalar call
([native x86 measurements](../crates/reference/measurements/lanes-x86-i9-10920x-cold-paths/README.md)).

`crates/reference/src/bin/bench-batched.rs` times a loop of the scalar
function against the batched one, as the median over 31 rounds of the time per
element on 4,096 arguments:

```sh
cargo run --release --locked -p morphiq-numerics-reference --features simd,std --bin bench-batched
```

Measured on one Apple M1 Pro (NEON, 2 lanes), `--release`, Rust 1.97.1, with
the 1-minute load average between 2.5 and 2.8 and no other benchmark or build
running; two consecutive runs agreed within 0.1 ns (2026-10-12):

| Function | Arguments | Scalar loop (ns) | Batched, NEON (ns) | Speed-up |
|---|---|---|---|---|
| `exp` | `[−30, 0]` | 3.94 | 2.25 | 1.75× |
| `exp` | `[−745, 709]` | 9.32 | 7.37 | 1.26× |
| `ln` | `[0.5, 2)` | 6.45 | 4.97 | 1.30× |
| `ln` | positive encodings | 6.47 | 4.96 | 1.30× |
| `ln_1p` | `e^d`, `d ∈ [−30, 0]` | 4.53 | 3.37 | 1.35× |
| `ln_1p` | `z²/4`, `z ∈ [−6, 6]` | 4.42 | 3.29 | 1.34× |
| `ln_1p` | `[−1, 2^60]`, log-uniform | 5.46 | 4.22 | 1.29× |

`exp` on its whole domain gains less: the arguments beyond `exp`'s screen
(`|x| ≥ 704`, 3.2% of these), among them every subnormal result, go to `exp`
itself, whose fallback takes its accurate path for the subnormal ones.
`ln_1p`'s scalar loop is now stage H, about 4.5 ns, so batching it gains less
than it did over the double-word path. On log-uniform arguments, the lanes
stage H screens out (`|x|` below `2^−46` or from `2^53`) take stage B or the
fallback, so they gain least.

For `asin`, `asinh` and `atan2`, the [original M1 Pro run](../crates/reference/measurements/asin-asinh-atan2-m1pro/README.md)
predates hardware square-root routing. The [paired native measurements](sqrt.md#native-caller-measurements)
cover both the routing change and the later `asin` early return on the M1 Pro
and the i9-10920X. In v0.1.4 on an [Intel i9-10920X](../crates/reference/measurements/asin-asinh-atan2-x86/README.md)
the dispatched v3 build with `simd,std` reached 1.68–6.20× scalar throughput
over the nine 4,096-element workloads. One-element calls cost more than
their scalar loops. The SSE2, AVX2+FMA and AVX-512F builds with `simd`
alone use the integer square root, so each has its own scalar control.

The earlier native x86 run on one Intel i9-10920X (Cascade Lake) measured
SSE2, AVX2 and AVX-512F alone and through the cascade on its own workloads
([measurements](../crates/reference/measurements/lanes-x86-i9-10920x-cold-paths/README.md)).
For the arguments above, the dispatched batch there takes 3.3 ns (`exp`
`[−30, 0)`), 3.1 ns (`ln` `[0.5, 2)`) and 3.2 ns (`ln_1p` `e^d`), against
6.0, 9.1 and 8.3 ns for the scalar loop
([after #162](../crates/reference/measurements/lanes-x86-i9-10920x-cold-paths/README.md)). Those figures describe that host only. Timing on a
CI runner is not evidence.

**Uncommon paths and lane masks.** Two rules keep a kernel's operations in
lanes, and the native x86 measurements are what found them (#162):

- **An uncommon vector path runs through `lanes::cold`.** That is an
  `#[inline(never)]` function that re-enters `Simd::vectorize`, so the path
  stays out of the common chunk's code but is compiled with the backend's
  features. A function outside that wrapper cannot inline an AVX2 or AVX-512F
  helper. `ln`'s and `ln_1p`'s fallbacks once made 200–300 helper calls per
  chunk that way and ran 2–3× slower than scalar, while SSE2, which is enabled
  for the whole x86-64 target, was unaffected. The hot side passes and
  receives vectors: passing the chunk's arrays kept them in memory and slowed
  `ln_1p`'s common path by about 10%. On AVX2 and AVX-512F, `ln_1p` handles scalar stage B and
  special values before entering the wrapper; only two or more unresolved
  lanes require vector re-entry. NEON and SSE2 already have baseline target
  features, so their scalar prefix remains inside the same cold wrapper.
  Scalar completion helpers borrow one mutable output array; they do not
  return successive array copies. This keeps the output buffer in place
  across stage B, special-value completion and the single unresolved lane.
- **A lane mask is computed in lanes.** That is either a comparison, as in
  `ln`'s screen, or `mask_from`, which delegates to the backend
  `mask_from_bits`: AVX-512F already represents its mask as bits and uses
  them directly; other backends test each lane's bit of a broadcast integer. Storing one word per lane and reloading them as a vector stalls
  store forwarding on every chunk.

Together these took `ln` `[0.5, 2)` from 7.2 to 3.1 ns per argument on the
i9-10920X, `ln` near 1 from 172 to 36 ns, `ln_1p` beyond `2^1020` from 185 to
27 ns, and `expm1` 4–10% faster.

A same-host run of the previous `ln` implementation (commit `e053de4`,
load 2.15) measured 29.81/29.76 ns for the two scalar workloads and
14.86/14.91 ns for their NEON batches. The reciprocal stage therefore
improves scalar throughput about 4.6× and batched throughput about 3.0×.

The exponential slice additions were measured on the same M1 Pro with the
same command and methodology (2026-10-12, Rust 1.97.1). Two consecutive runs,
with no concurrent build or benchmark, gave:

| Function | Arguments | Scalar loop (ns) | Batched, NEON (ns) | Speed-up |
|---|---|---|---|---|
| `exp2` | `[−30, 0]` | 5.05–5.15 | 3.20–3.21 | 1.57–1.61× |
| `exp2` | `[−1075, 1024]` | 9.29–9.32 | 7.28–7.41 | 1.25–1.28× |
| `expm1` | `[−30, 0]` | 7.33–7.51 | 4.45–4.48 | 1.65–1.67× |
| `expm1` | `[−1/32, 1/32]` | 11.13–11.28 | 6.14–6.20 | 1.81–1.82× |
| `expm1` | `[−37.4, 709]` | 8.20–8.21 | 5.15–5.17 | 1.59× |

Before extracting the shared lane evaluators, the same host measured `exp`
batches at 2.32/7.44 ns for its two ranges; afterwards, 2.34–2.35/7.51–7.58 ns.
Wide domains gain less because screened inputs still use scalar fallbacks.
The scalar accurate-path rates remain those measured in [exp2.md](exp2.md)
and [expm1.md](expm1.md); SIMD makes the same decisions per argument. On the
i9-10920X, `exp2` `[−30, 0)` and `expm1` `[−30, 0)` batch at 2.8 and 3.6 ns,
against 8.4 and 11.2 ns scalar
([measurements](../crates/reference/measurements/lanes-x86-i9-10920x-cold-paths/README.md)).

The shared logarithm fallback was measured on the same M1 Pro and toolchain
(2026-10-12), with other builds paused during timing. The benchmark includes
arguments close enough to one to reject `ln`'s first stage, and arguments
above `ln_1p`'s stage-B screen. Two runs of each version gave:

| Function | Arguments | Previous batch, `490a7cf` (ns) | Shared fallback batch (ns) |
|---|---|---|---|
| `ln` | `[0.5, 2)` | 5.02–5.06 | 5.03 |
| `ln` | positive encodings | 5.02–5.05 | 5.02–5.04 |
| `ln` | `1 ± 2^−47` | 51.98–52.27 | 43.41–43.77 |
| `ln_1p` | `[2^1020, MAX]` | 38.16–38.32 | 29.58–29.65 |
| `ln_1p` | `e^d`, `d ∈ [−30, 0]` | 3.40–3.42 | 3.39–3.40 |
| `ln_1p` | `z²/4`, `z ∈ [−6, 6]` | 3.31–3.33 | 3.30 |
| `ln_1p` | `[−1, 2^60]`, log-uniform | 4.43–4.45 | 4.29–4.30 |

The two fallback-heavy batches improve about 1.19× and 1.29×. Their new
scalar-loop timings are 49.29–49.42 ns and 33.72–33.74 ns, respectively.
Ordinary `ln` scalar timing also improves, from 6.52–6.58 ns to
6.01–6.08 ns, after extracting its fallback completion. The dispatch keeps
the decided mask through the common branch and computes the pending mask
only when needed; adding mask work to every batch measurably slowed the
common `ln_1p` workloads. These are local NEON measurements. On the
i9-10920X the dispatched batches take 36.5 ns (`ln` near 1) and 27.3 ns
(`ln_1p` beyond `2^1020`), against 86.9 and 96.8 ns scalar.

The seeded scalar pass-rate tests send 81 of 1,048,576 `ln` inputs past the
reciprocal stage (0.0077%). Exercising the double-word fallbacks directly,
`ln` rejects 1,502 of 1,048,576 decisions (0.1432%) and `ln_1p` rejects
761 of 550,857 (0.1381%). These latter rates describe the fallback itself,
not the fraction of public calls reaching Q128 after the earlier stages.
Lane decisions are identical to those scalar decisions.


## Trigonometric slices

`sin_slice`, `cos_slice`, `sincos_slice` and `tan_slice` preserve their scalar
contracts and bits. The `trig/lanes.rs` kernels reuse the scalar integer
Payne–Hanek reduction and Q256 split per active lane. Special values and
small-input screens use the scalar entries. Inactive lanes evaluate the
ordinary argument 0.5, so no invalid argument reaches reduction or indexing.

The polynomial, table normalization and double-word reconstruction preserve
`trig::fast`'s operation order. The table index remains the rounded integer
in `[0, 50]`; the lane loads use the same generated table. The leading products
satisfy `two_prod`'s domain. Cross-product underflow uses the bound established
by `TrigMultiply.v`, rather than assuming all cross products are normal.
Hardware FMA is used only for the exact product error, as in §2.

Tangent selects its numerator, denominator and sign in the scalar quadrant
order. The scalar and lane division share the operand-validation boundary
(normalized finite words, nonzero divisor, and the proved exponent span).
Only admitted operands reach the lane division; rejected lanes divide 1 by 1
and are masked out. DWDivDW2's two divisions and every multiplication and
normalization use the scalar operation order, including exact-zero admission.
The decision screens leading magnitudes below `2^-900` or non-finite values
before constructing the ulp. `RoundingDecisionDomain.v` proves that the scalar
tangent decision cannot accept a result below that magnitude; the sine/cosine
bounds also keep accepted leading words in this range.

A sine/cosine packet shares one reduction and reconstruction for both outputs.
Its widest-first cascade covers SIMD remainders with narrower backends and
leaves only a final single element to scalar `sincos`. Undecided lanes retain
the scalar accurate fallback. There are no heap allocations.

Intermediate-word tests compare the unselected sine/cosine pair, selected
words, tangent admission and rounding decisions before fallback. Independent
fixtures cover the public slices, and the `trig_slices` digest section covers
all input binades, varying lengths and mixed exceptional lanes. Native timing
and fallback-frequency qualification are separate from these correctness
checks; no speedup is implied by enabling the lane implementation.
