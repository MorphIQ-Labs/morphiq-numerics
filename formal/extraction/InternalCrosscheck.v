(** The proved Q128 and Q256 transcriptions (formal/q), rounding tests
    (formal/binary64/RoundingTest.v), exp's stages (formal/exp/ExpStageReduction.v,
    ExpStageA.v, ExpStageB.v, with formal/binary64/RoundingConstant.v), exp's
    fallback reduction, fast value, accurate path and small-argument path
    (formal/exp/ExpReduction.v, ExpFast.v, ExpAccurate.v, ExpSmall.v), ln's
    reduction and accurate paths (formal/ln/LnReduction.v, LnAccurate.v), and
    ln_1p's screens and stages H and B (formal/ln/Ln1pScreen.v, Ln1pStageH.v,
    Ln1pStageB.v), and asin's reduction, series, fast path, accurate path and
    entry (formal/asin/AsinKernel.v), and asinh's fast path, exponential, accurate
    path and entry (formal/asinh/AsinhKernel.v), and atan2's entry, fast path
    and accurate path (formal/atan2/Atan2Kernel.v), extracted to OCaml
    so formal/extraction/internaldriver.ml can run them on the internal
    cross-check corpus and compare with the Rust code bit for bit. A value
    travels as its sign, its exponent and its significand's 64-bit limbs, least
    significant first. *)

From Coq Require Import ZArith List Extraction ExtrOcamlBasic.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From Q Require Import Limbs Digits64 Q128 Q256 Q256Real.
From Binary64 Require Import IEEE64 RoundingTest.
Require ExpReduction ExpFast ExpAccurate ExpSmall LnReduction LnAccurate Ln1pScreen ExpStageReduction ExpStageA ExpStageB Ln1pStageH Ln1pStageB.
Require Exp2Stages Expm1Stages Exp2FallbackReduction Exp2FallbackAccurate Exp2FallbackFast Exp2.
Require ExpEntry.
Require LogNormPdf.
Require LogDiffExp.
Require LogSumExp.
Require LogNormalize.
Require IntervalOps.
Require Expm1GeneralReduction Expm1GeneralFast Expm1GeneralAccurate Expm1SmallFast Expm1SmallAccurate Expm1.
Require LnFastValue Ln1pFast LnFastDecision LnEntry.
Require Quantile.
Require LogRadixAccurate LogRadixRounding LogRadixFast LogRadixEntry.
Require TrigWindow.
Require ErfcxReciprocal ErfcxSquare ErfcxMiddlePolynomial ErfcxProduct ErfcxMiddleValue ErfcxQuotient ErfcxQuotientScale ErfcxTailCorrection ErfcxTailValue ErfcxTableSplit ErfcxTableProducts ErfcxTableData ErfcxTableReduction ErfcxTableEntry.
Require ErfcxReflectionExp ErfcxReflectionSubtract ErfcxReflectionFast.
Require ErfcxMiddleFast ErfcxTailFast ErfcxAccurateProduct ErfcxAccurateExponential.
Require NormalGaussianKernel NormalDensityFast NormalDensityDecision NormalFastDecision NormalAccurateGaussian NormalAccurateDensity
  NormalAccurateCenter NormalAccurateCentralCdf NormalErfcxAsymptotic
  NormalScaledArgument NormalAccurateTail NormalTableLookup NormalExtendedTable
  NormalExtendedErfcx NormalAccurateTailFull NormalLogSeries NormalComplementSeries
  NormalAccurateOuter NormalAccurateLogPositive NormalAccurateLogCentral NormalAccurateLogNegative.
Require NormalCenterSmall NormalCenterSmallDecision NormalDensityFirst NormalTailFirst NormalCenterFirst.
Require NormalCenterFastSquare.
Require NormalCenterFastPolynomial.
Require NormalCenterFastValue NormalCenterFastDecision.
Require NormalCenterCentral NormalCdfCentralFast.
Require NormalLogDw NormalLogCentralFast NormalLogDecision.
Require NormalFastScaledArgument NormalErfcxFastScaled.
Require NormalTailFast NormalTailDecision.
Require NormalOuterSigned.
Require NormalLogTailModerate NormalLogTailHuge NormalComparisons NormalLogFirst NormalLogTailStages.
Require NormalFiniteDensity NormalFiniteTail NormalFiniteScale NormalDensityMantissa NormalTailFastMantissa.
Require NormalLogNegativeFast.
Import ListNotations.

Definition limbs (k : nat) (x : Z) : list Z := map (fun i => dig x (Z.of_nat i)) (seq 0 k).

Definition q128_in (n : bool) (e : Z) (l : list Z) : q128 := Q128.Q n (Limbs.v l) e.
Definition q128_out (x : q128) : bool * Z * list Z := (Q128.neg x, Q128.e x, limbs 2 (Q128.m x)).
Definition q256_in (n : bool) (e : Z) (l : list Z) : q256 := Q256.Q n l e.
Definition q256_out (x : q256) : bool * Z * list Z := (Q256.neg x, Q256.e x, Q256.m x).
Require TrigQuadrant.
Definition x_trig_select k negative cosine := TrigQuadrant.trig_selection k negative cosine.
Definition x_trig_accurate bits negative cosine :=
  let q:=TrigQuadrant.trig_accurate64 bits negative cosine in
  (q256_out q,bits_of_b64 (Q256.to_f64 q)).
Require TrigTanDomain TrigTanAccurate.
Definition x_trig_tan_parts bits negative :=
  let '(k,q):=TrigWindow.trig_reduce64 bits in
  let '(s,c):=AsinKernel.q_sin_cos q in
  (q256_out (TrigTanDomain.trig_tan_num k s c),
   q256_out (TrigTanDomain.trig_tan_den k s c),xorb (Z.odd k) negative).
Definition x_trig_tan_accurate bits negative :=
  let q:=TrigTanAccurate.trig_tan_accurate64 bits negative in
  (q256_out q,bits_of_b64 (Q256.to_f64 q)).
Require TrigEntry TrigTanEntry.
Definition x_trig_entry bits :=
 let x:=b64_of_bits bits in
 let '(s,c):=TrigEntry.trig_sincos_entry x in
 map bits_of_b64 [TrigEntry.trig_sin_entry x;TrigEntry.trig_cos_entry x;s;c;TrigTanEntry.trig_tan_entry x].

Require TrigFastSelection TrigFastDecision.
Definition x_trig_finish bits negative cosine :=
 let '(h,l):=TrigFastSelection.trig_fast64 bits negative cosine in
 (bits_of_b64 h,bits_of_b64 l,
  option_map bits_of_b64 (TrigFastDecision.trig_fast_decision bits negative cosine),
  bits_of_b64 (TrigFastDecision.trig_finish bits negative cosine)).

Require TrigFast.
Definition x_trig_fastq n e limbs :=
 let '((sh,sl),(ch,cl)):=TrigFast.trig_fast (q256_in n e limbs) in
 map bits_of_b64 [sh;sl;ch;cl].

Require TrigQSplit TrigInput TrigInputContract.
Definition x_trig_input n e limbs :=
  let r:=q256_in n e limbs in
  let '(h,l):=TrigQSplit.trig_q_split r in
  let '(negative,(i,(th,tl))):=TrigInputContract.trig_input r in
  let ah:=TrigInputContract.trig_flip negative h in
  let al:=TrigInputContract.trig_flip negative l in
  let x:=IEEE64.fsub ah (IEEE64.fmul i TrigInput.trig_inv64) in
  [bits_of_b64 h;bits_of_b64 l;if negative then 1%Z else 0%Z;
   bits_of_b64 ah;bits_of_b64 al;bits_of_b64 i;bits_of_b64 x;bits_of_b64 th;bits_of_b64 tl].

Require TrigProducts.
Definition x_trig_products i h l :=
 let '(scm,csn,ccm,ssn):=TrigProducts.trig_reconstruction_products (Z.to_nat i) (b64_of_bits h) (b64_of_bits l) in
 map bits_of_b64 [fst scm;snd scm;fst csn;snd csn;fst ccm;snd ccm;fst ssn;snd ssn].

Require TrigMultiply.
Definition x_trig_mul xh xl yh yl :=
  let '(h,l):=IEEE64Mul.mul64 (b64_of_bits xh) (b64_of_bits xl) (b64_of_bits yh) (b64_of_bits yl) in
  [bits_of_b64 h;bits_of_b64 l].

Require TrigSinResidual TrigCosSquare TrigCosResidual.
Definition x_trig_residual h l :=
  let th:=b64_of_bits h in let tl:=b64_of_bits l in
  let '(uh,ul):=IEEE64Mul.two_prod64 th th in
  let '(qh,ql):=TrigCosSquare.trig_cos_square th in
  let '(sh,sl):=TrigSinResidual.trig_sin_residual th tl in
  let '(ch,cl):=TrigCosResidual.trig_cos_residual th tl in
  map bits_of_b64 [uh;ul;qh;ql;sh;sl;ch;cl].

Require TrigTail.
Definition x_trig_tail bits :=
  let '(u,ps,pc,st,ct):=TrigTail.trig_tail_eval (b64_of_bits bits) in
  map bits_of_b64 [u;ps;pc;st;ct].

Require TrigTables TrigTable.
Definition x_trig_table i :=
  let '((sh,sl),(ch,cl)):=TrigTables.trig_table_entry (Z.to_nat i) in
  let '((snh,snl),(cnh,cnl)):=TrigTable.trig_table_dw (Z.to_nat i) in
  map bits_of_b64 [sh;sl;ch;cl;snh;snl;cnh;cnl].
Definition x_trig_reduce bits :=
  let '(quadrant,remainder):=TrigWindow.trig_reduce64 bits in
  (quadrant,q256_out remainder).

Require Import NormalLogPositiveFast.
Require Import NormalPublicModel NormalFastDispatch.
Definition x_normal_entry_pdf x := bits_of_b64 (normal_entry64 NormalPdf (b64_of_bits x)).
Definition x_normal_entry_cdf x := bits_of_b64 (normal_entry64 NormalCdf (b64_of_bits x)).
Definition x_normal_entry_ccdf x := bits_of_b64 (normal_ccdf_entry64 (b64_of_bits x)).
Definition x_normal_entry_center x := bits_of_b64 (normal_entry64 NormalCentered (b64_of_bits x)).
Definition x_normal_entry_log x := bits_of_b64 (normal_entry64 NormalLogCdf (b64_of_bits x)).
Definition x_normal_accurate_gaussian x := q256_out (NormalAccurateGaussian.normal_q_gaussian_regular (b64_of_bits x)).
Definition x_normal_accurate_density x := q256_out (NormalAccurateDensity.normal_q_density_regular (b64_of_bits x)).
Definition x_normal_accurate_center x := q256_out (NormalAccurateCenter.normal_q_center (b64_of_bits x)).
Definition x_normal_accurate_central_cdf x := q256_out (NormalAccurateCentralCdf.normal_q_central_cdf (b64_of_bits x)).
Definition x_normal_gaussian x :=
  let '(h,l,k) := NormalGaussianKernel.normal_gaussian64 (b64_of_bits x) in
  (k,map bits_of_b64 [h;l]).
Definition x_normal_density_fast x :=
  let '(h,l,k) := NormalDensityFast.normal_density_fast64 (b64_of_bits x) in
  let e:=NormalDensityDecision.normal_density_guard64 h in
  (map bits_of_b64 [h;l;e],option_map bits_of_b64 (NormalFastDecision.normal_interval_decide64 h l e)).
Definition x_normal_density_first x :=
  let '(s,se,y,l,_) := NormalDensityFirst.normal_density_first_parts64 (b64_of_bits x) in
  (map bits_of_b64 [s;se;y;l],option_map bits_of_b64 (NormalDensityFirst.normal_density_first64 (b64_of_bits x))).
Definition x_normal_tail_first op x :=
  let '(qh,ql) := NormalTailFirst.normal_tail_first_parts64 (b64_of_bits x) in
  (map bits_of_b64 [qh;ql],option_map bits_of_b64 (NormalTailFirst.normal_tail_first64 op (b64_of_bits x))).
Definition x_normal_tail_first_cdf x := x_normal_tail_first NormalCdf x.
Definition x_normal_tail_first_center x := x_normal_tail_first NormalCentered x.
Definition x_normal_center_first op x :=
  let '(ch,cl) := NormalCenterFirst.normal_center_first_parts64 (b64_of_bits x) in
  (map bits_of_b64 [ch;cl],option_map bits_of_b64 (NormalCenterFirst.normal_center_first64 op (b64_of_bits x))).
Definition x_normal_center_first_cdf x := x_normal_center_first NormalCdf x.
Definition x_normal_center_first_center x := x_normal_center_first NormalCentered x.
Definition x_normal_center_small x :=
  let '(h,l) := NormalCenterSmall.normal_center_small64 (b64_of_bits x) in
  let e:=NormalDensityDecision.normal_density_guard64 (b64_abs h) in
  (map bits_of_b64 [h;l;e],option_map bits_of_b64 (NormalCenterSmallDecision.normal_center_small_decide64 (b64_of_bits x))).
Definition x_normal_center_tail x :=
  let '(h,l,t) := NormalCenterFastSquare.normal_center_square_tail64 (b64_of_bits x) in
  map bits_of_b64 [h;l;t].
Definition x_normal_center_shape x :=
  let '(h,l) := NormalCenterFastPolynomial.normal_center_shape64 (b64_of_bits x) in
  map bits_of_b64 [h;l].
Definition x_normal_center_fast x :=
  let '(h,l) := NormalCenterFastValue.normal_center_regular64 (b64_of_bits x) in
  let e:=NormalDensityDecision.normal_density_guard64 (b64_abs h) in
  (map bits_of_b64 [h;l;e],option_map bits_of_b64 (NormalCenterFastDecision.normal_center_regular_decide64 (b64_of_bits x))).
Definition x_normal_center_central x :=
  let '(h,l) := NormalCenterCentral.normal_center_central64 (b64_of_bits x) in
  let e:=NormalDensityDecision.normal_density_guard64 (b64_abs h) in
  (map bits_of_b64 [h;l;e],option_map bits_of_b64 (NormalCenterCentral.normal_center_central_decide64 (b64_of_bits x))).
Definition x_normal_cdf_central x :=
  let '(h,l) := NormalCdfCentralFast.normal_cdf_central_fast64 (b64_of_bits x) in
  let e:=NormalDensityDecision.normal_density_guard64 (b64_abs h) in
  (map bits_of_b64 [h;l;e],option_map bits_of_b64 (NormalCdfCentralFast.normal_cdf_central_decide64 (b64_of_bits x))).
Definition x_normal_log_central x :=
  let '(h,l) := NormalLogCentralFast.normal_log_central_fast64 (b64_of_bits x) in
  let e:=NormalLogDecision.normal_log_guard64 h in
  (map bits_of_b64 [h;l;e],option_map bits_of_b64 (NormalLogDecision.normal_log_central_decide64 (b64_of_bits x))).
Definition x_normal_fast_scaled_argument x :=
  let '(h,l) := NormalFastScaledArgument.normal_fast_scaled_argument64 (b64_of_bits x) in
  map bits_of_b64 [h;l].
Definition x_normal_erfcx_fast_scaled x :=
  let '(h,l) := NormalErfcxFastScaled.normal_erfcx_fast_scaled64 (b64_of_bits x) in
  map bits_of_b64 [h;l].
Definition x_normal_tail_fast x :=
  let '(h,l,k) := NormalTailFast.normal_tail_fast64 (b64_of_bits x) in
  let e:=NormalDensityDecision.normal_density_guard64 (b64_abs h) in
  (map bits_of_b64 [h;l;e],option_map bits_of_b64 (NormalTailDecision.normal_tail_decide64 (b64_of_bits x))).
Definition x_normal_outer_complement negative c x :=
  let '(h,l) := NormalOuterSigned.normal_outer_signed_fast64 negative c (b64_of_bits x) in
  let e:=NormalDensityDecision.normal_density_guard64 (b64_abs h) in
  (map bits_of_b64 [h;l;e],option_map bits_of_b64 (NormalOuterSigned.normal_outer_signed_decide64 negative c (b64_of_bits x))).
Definition x_normal_outer_cdf x := x_normal_outer_complement false (ErfcxDecision.erfcx_pow2 0) x.
Definition x_normal_outer_center_positive x := x_normal_outer_complement false (ErfcxDecision.erfcx_pow2 (-1)) x.
Definition x_normal_outer_center_negative x := x_normal_outer_complement true (ErfcxDecision.erfcx_pow2 (-1)) x.
Definition x_normal_log_negative x :=
  let '(h,l) := NormalLogNegativeFast.normal_log_negative_fast64 (b64_of_bits x) in
  let e:=NormalLogDecision.normal_log_guard64 h in
  (map bits_of_b64 [h;l;e],option_map bits_of_b64 (NormalLogNegativeFast.normal_log_negative_decide64 (b64_of_bits x))).
Definition x_normal_finite_density x :=
  let a:=b64_of_bits x in
  let '(h,l,k):=NormalDensityMantissa.normal_density_mantissa64 a in
  let '(sh,sl):=NormalFiniteScale.normal_finite_scaled64 h l (k+600) in
  (map bits_of_b64 [sh;sl],option_map bits_of_b64 (NormalFiniteDensity.normal_finite_density64 a)).
Definition x_normal_finite_tail x :=
  let a:=b64_of_bits x in
  let '(h,l,k):=NormalTailFastMantissa.normal_tail_fast_mantissa64 a in
  let '(sh,sl):=NormalFiniteScale.normal_finite_scaled64 h l (k+600) in
  (map bits_of_b64 [sh;sl],option_map bits_of_b64 (NormalFiniteTail.normal_finite_tail64 a)).
Definition x_normal_log_first x :=
  let a:=b64_of_bits x in
  let '(h,l):=NormalLogFirst.normal_log_first64 a in
  (map bits_of_b64 [h;l],option_map bits_of_b64 (NormalLogFirst.normal_log_first_decide64 a)).
Definition x_normal_log_far_tail x :=
  let a:=b64_of_bits x in
  if NormalComparisons.normal_lt a (ErfcxDecision.erfcx_pow2 45)then
    let '(h,l):=NormalLogTailModerate.normal_log_tail_moderate64 a in
    (map bits_of_b64 [h;l;ErfcxDecision.erfcx_pow2 0],
      option_map bits_of_b64 (NormalLogTailStages.normal_log_tail_stages64 a))
  else
    let '(h,l):=NormalLogTailHuge.normal_log_tail_huge64 a in
    (map bits_of_b64 [h;l;ErfcxDecision.erfcx_pow2 480],
      option_map bits_of_b64 (NormalLogTailHuge.normal_log_tail_huge_decide64 a)).
Definition x_normal_log_positive x :=
  let '(h,l,_) := NormalLogPositiveFast.normal_log_positive_fast64 (b64_of_bits x) in
  let e:=NormalLogDecision.normal_log_guard64 h in
  (map bits_of_b64 [h;l;e],option_map bits_of_b64 (NormalLogPositiveFast.normal_log_positive_decide64 (b64_of_bits x))).
Definition x_normal_erfcx_asym n e l := q256_out (NormalErfcxAsymptotic.normal_q_erfcx_asymptotic (q256_in n e l)).
Definition x_normal_scaled_argument x := q256_out (NormalScaledArgument.normal_q_scaled_argument (b64_of_bits x)).
Definition x_normal_accurate_tail_asym x := q256_out (NormalAccurateTail.normal_q_tail_asym (b64_of_bits x)).
Definition x_normal_erfcx_small_table n e l := q256_out (NormalTableLookup.normal_q_erfcx_small_table (q256_in n e l)).
Definition x_normal_erfcx_extended_table n e l := q256_out (NormalExtendedTable.normal_q_erfcx_extended_table (q256_in n e l)).
Definition x_normal_erfcx_positive n e l := q256_out (NormalExtendedErfcx.normal_q_erfcx_positive (q256_in n e l)).
Definition x_normal_accurate_tail x := q256_out (NormalAccurateTailFull.normal_q_tail (b64_of_bits x)).
Definition x_normal_logarithm n e l := q256_out (NormalLogSeries.normal_q_logarithm (q256_in n e l)).
Definition x_normal_log_complement n e l := q256_out (NormalComplementSeries.normal_q_log_complement (q256_in n e l)).
Definition x_normal_accurate_outer_cdf x := q256_out (NormalAccurateOuter.normal_q_outer_complement ErfcxAccurateTerms.q_one (b64_of_bits x)).
Definition x_normal_accurate_outer_center x := q256_out (NormalAccurateOuter.normal_q_outer_complement ErfcxAccurateSquare.q_half (b64_of_bits x)).
Definition x_normal_accurate_log_positive x := q256_out (NormalAccurateLogPositive.normal_q_log_cdf_positive (b64_of_bits x)).
Definition x_normal_accurate_log_central x := q256_out (NormalAccurateLogCentral.normal_q_log_cdf_central (b64_of_bits x)).
Definition x_normal_accurate_log_negative x := q256_out (NormalAccurateLogNegative.normal_q_log_cdf_negative (b64_of_bits x)).

Definition x_q128_mul n1 e1 l1 n2 e2 l2 := q128_out (Q128.mul (q128_in n1 e1 l1) (q128_in n2 e2 l2)).
Definition x_q128_add n1 e1 l1 n2 e2 l2 := q128_out (Q128.add (q128_in n1 e1 l1) (q128_in n2 e2 l2)).
Definition x_q128_to_f64 n e l := bits_of_b64 (Q128.to_f64 (q128_in n e l)).
Definition x_q128_from_f64 bits := q128_out (Q128.from_f64 bits).
Definition x_q256_mul n1 e1 l1 n2 e2 l2 := q256_out (Q256.mul (q256_in n1 e1 l1) (q256_in n2 e2 l2)).
Definition x_q256_add n1 e1 l1 n2 e2 l2 := q256_out (Q256.add (q256_in n1 e1 l1) (q256_in n2 e2 l2)).
Definition x_q256_to_f64 n e l := bits_of_b64 (Q256.to_f64 (q256_in n e l)).
Definition x_q256_from_f64 bits := q256_out (Q256.from_f64 bits).
Definition x_q256_from_limbs n e l := q256_out (Q256.from_limbs n l e).
Definition x_q256_top n e l := Q256Real.top (q256_in n e l).
Definition x_q256_mul_pow2 n e l power := q256_out (Q256Real.mul_pow2 (q256_in n e l) power).

(** The rounding tests (RoundingTest.v), on binary64 encodings. *)
Definition opt_bits (o : option f64) : option Z := match o with Some v => Some (bits_of_b64 v) | None => None end.
Definition x_decide_with hi lo eps := opt_bits (decide_with (b64_of_bits hi) (b64_of_bits lo) (b64_of_bits eps)).
Definition x_decide_scaled hi lo eps k := opt_bits (decide_scaled (b64_of_bits hi) (b64_of_bits lo) (b64_of_bits eps) k).

(** exp's stages: [Stages::of]'s [n], [r1], [j] and [k]; stage A's and stage
    B's values and their tests' outcomes. *)
Definition x_stage x :=
  let xb := b64_of_bits x in
  let '(n, j, k, r1) := ExpStageReduction.stage_of xb in
  let '(ya, la) := ExpStageA.stage_a_value n r1 (Z.to_nat j) in
  let '(yb, lb) := ExpStageB.stage_b_value n r1 (Z.to_nat j) in
  (map bits_of_b64 [n; r1], j, k, map bits_of_b64 [ya; la], opt_bits (ExpStageA.stage_a xb),
   map bits_of_b64 [yb; lb], opt_bits (ExpStageB.stage_b xb)).

(** exp's reduction (ExpReduction.v): [n], [r1], [p2], [e2], [r_hi], [r_lo]. *)
Definition x_reduce x :=
  let '(n, r1, p2, e2, rh, rl) := ExpReduction.reduce (b64_of_bits x) in
  map bits_of_b64 [n; r1; p2; e2; rh; rl].

(** exp's fast value (ExpFast.v): [(y_hi, y_lo)] for [(r_hi, r_lo)] and [j]. *)
Definition x_fast rh rl j :=
  let '(yh, yl) := ExpFast.fast_at (b64_of_bits rh) (b64_of_bits rl) (Z.to_nat j) in
  map bits_of_b64 [yh; yl].

(** exp's accurate path (ExpAccurate.v): the 128-bit value at [x]'s reduced
    argument, for the table index and scale the Rust code computed. *)
Definition x_accurate x j k :=
  let '(n, r1, p2, e2, _, _) := ExpReduction.reduce (b64_of_bits x) in
  q128_out (ExpAccurate.accurate_at (ExpAccurate.acc_r n r1 p2 e2) (Z.to_nat j) k).

(** exp's small-argument path (ExpSmall.v): [h], [w] and the result. *)
Definition x_small x :=
  let '(h, w) := ExpSmall.small_parts (b64_of_bits x) in
  (bits_of_b64 h, q128_out w, bits_of_b64 (ExpSmall.small (b64_of_bits x))).

(** ln's reduction (LnReduction.v): [E], [i], [y], [R[i]], the double-word [z]
    and [z] in Q128. *)
Definition x_ln_reduce x :=
  let '(e, i, y, r) := LnReduction.reduce (b64_of_bits x) in
  let '(zh, zl) := LnReduction.reduce_z y r in
  (e, Z.of_nat i, map bits_of_b64 [y; r; zh; zl], q128_out (LnReduction.z_exact y r)).

(** ln's and ln_1p's accurate values (LnAccurate.v): the 128-bit values their
    accurate paths round. *)
Definition x_ln_accurate x := q128_out (LnAccurate.ln_acc (b64_of_bits x)).
Definition x_log2_accurate x := q128_out (LogRadixAccurate.log2_acc (b64_of_bits x)).
Definition x_log10_accurate x := q128_out (LogRadixAccurate.log10_acc (b64_of_bits x)).
Definition x_log2_accurate_result x := bits_of_b64 (LogRadixRounding.log2_accurate_result (b64_of_bits x)).
Definition x_log10_accurate_result x := bits_of_b64 (LogRadixRounding.log10_accurate_result (b64_of_bits x)).
Definition x_log2_fast x :=
  let xb := b64_of_bits x in
  let '(h,l) := LogRadixFast.log2_fast_value xb in
  (map bits_of_b64 [h;l], opt_bits (LogRadixFast.log2_fast xb)).
Definition x_log10_fast x :=
  let xb := b64_of_bits x in
  let '(h,l) := LogRadixFast.log10_fast_value xb in
  (map bits_of_b64 [h;l], opt_bits (LogRadixFast.log10_fast xb)).
Definition x_log2_entry x := bits_of_b64 (LogRadixEntry.log2_entry (b64_of_bits x)).
Definition x_log10_entry x := bits_of_b64 (LogRadixEntry.log10_entry (b64_of_bits x)).
Definition x_ln_1p_accurate x := q128_out (LnAccurate.ln_1p_acc (b64_of_bits x)).

(** ln_1p's stages (Ln1pStageH.v, Ln1pStageB.v): [s], [lo], [eps] and the
    test's result. *)
Definition x_ln1p_h x :=
  let '(s, lo, eps) := Ln1pStageH.stage_h_parts (b64_of_bits x) in
  (map bits_of_b64 [s; lo; eps], opt_bits (Ln1pStageH.stage_h (b64_of_bits x))).
Definition x_ln1p_b x :=
  let '(s, lo, eps) := Ln1pStageB.stage_b_parts (b64_of_bits x) in
  (map bits_of_b64 [s; lo; eps], opt_bits (Ln1pStageB.stage_b (b64_of_bits x))).

(** ln_1p's screens (Ln1pScreen.v): stage H's, then stage B's. *)
Definition x_ln1p_screens x := (Ln1pScreen.h_screen (b64_of_bits x), Ln1pScreen.b_screen (b64_of_bits x)).

(** The full screens, stages, rounding decisions and scaling of exp2/expm1. *)
Definition x_exp2_stages x := opt_bits (Exp2Stages.exp2_stages (b64_of_bits x)).
Definition x_expm1_stages x := opt_bits (Expm1Stages.expm1_stages (b64_of_bits x)).

(** The fallback's own table index/scale and exact residual, followed by
    the Q128 value: no reduction metadata is supplied by the Rust oracle. *)
Definition x_exp2_fallback x :=
 let xb := b64_of_bits x in
 let '(_,j,k,d) := Exp2FallbackReduction.exp2_fallback_reduce xb in
 (j, k, bits_of_b64 d, q128_out (Exp2FallbackAccurate.exp2_fallback_accurate xb)).

Definition x_exp2_fast x :=
 let xb := b64_of_bits x in
 let '(_,j,k,d) := Exp2FallbackReduction.exp2_fallback_reduce xb in
 let '(yh,yl) := Exp2FallbackFast.exp2_fast_value d (Z.to_nat j) in
 (map bits_of_b64 [yh; yl], opt_bits (Exp2FallbackFast.exp2_fallback_fast xb)).
Definition x_exp2_entry x := bits_of_b64 (Exp2.exp2_entry (b64_of_bits x)).

(** exp's public entry and its fallback (ExpEntry.v). *)
Definition x_exp_entry x := bits_of_b64 (ExpEntry.exp_entry (b64_of_bits x)).
Definition x_exp_fallback x := bits_of_b64 (ExpEntry.exp_fallback (b64_of_bits x)).

(** log_norm_pdf (LogNormPdf.v). *)
Definition x_log_norm_pdf x := bits_of_b64 (LogNormPdf.log_norm_pdf (b64_of_bits x)).

(** log_diff_exp (LogDiffExp.v). *)
Definition x_log_diff_exp a b :=
  bits_of_b64 (LogDiffExp.log_diff_exp (b64_of_bits a) (b64_of_bits b)).

(** log_sum_exp, and a pair's log-sum with its refusal code and index, or its
    normalized pair (LogSumExp.v). *)
Definition x_log_sum_exp x :=
  bits_of_b64 (LogSumExp.log_sum_exp (Coq.Lists.List.map b64_of_bits x)).
Definition x_log_sum_exp_normalize a b :=
  let '(sum, outcome) := LogSumExp.and_normalize (b64_of_bits a) (b64_of_bits b) in
  let words := match outcome with
    | inr (p, q) => (0%Z, bits_of_b64 p, bits_of_b64 q)
    | inl (LogSumExp.InvalidWeight i) => (1%Z, Z.of_nat i, 0%Z)
    | inl LogSumExp.ZeroMass => (2%Z, 0%Z, 0%Z)
    | inl (LogSumExp.Unrepresentable i) => (3%Z, Z.of_nat i, 0%Z)
    end in
  (bits_of_b64 sum, words).

(** normalize_log_weights: the refusal code and index, or the log total, the
    radius and the entries (LogNormalize.v). *)
Definition x_log_normalize outputs x :=
  match LogNormalize.normalize (Coq.Lists.List.map b64_of_bits x) (Z.to_nat outputs) with
  | inl LogNormalize.LengthMismatch => (1 :: 0 :: nil)%Z
  | inl LogNormalize.NoMass => (2 :: 0 :: nil)%Z
  | inl (LogNormalize.Invalid i) => (3 :: Z.of_nat i :: nil)%Z
  | inl LogNormalize.TooManyFiniteTerms => (4 :: 0 :: nil)%Z
  | inl (LogNormalize.NotRepresentable i) => (5 :: Z.of_nat i :: nil)%Z
  | inr (entries, total, radius) =>
      (0%Z :: bits_of_b64 total :: bits_of_b64 radius :: Coq.Lists.List.map bits_of_b64 entries)%list
  end.

(** FiniteInterval (IntervalOps.v): operation [op] on [[al, au]] and
    [[bl, bu]]; the refusal code, or zero and the two endpoints. *)
Definition x_interval_words (r : IntervalOps.outcome) :=
  match r with
  | inr r => (0 :: bits_of_b64 (IntervalOps.lo r) :: bits_of_b64 (IntervalOps.hi r) :: nil)%Z
  | inl IntervalOps.InvalidBounds => (1 :: 0 :: 0 :: nil)%Z
  | inl IntervalOps.Domain => (2 :: 0 :: 0 :: nil)%Z
  | inl IntervalOps.Range => (3 :: 0 :: 0 :: nil)%Z
  end.
Definition x_interval op al au bl bu :=
  let a := IntervalOps.Iv (b64_of_bits al) (b64_of_bits au) in
  let b := IntervalOps.Iv (b64_of_bits bl) (b64_of_bits bu) in
  x_interval_words
    match op with
    | 0%Z => IntervalOps.it_new (b64_of_bits al) (b64_of_bits au)
    | 1%Z => IntervalOps.it_add a b
    | 2%Z => IntervalOps.it_sub a b
    | 3%Z => IntervalOps.it_mul a b
    | 4%Z => IntervalOps.it_div a b
    | 5%Z => IntervalOps.it_square a
    | 6%Z => IntervalOps.it_ln a
    | 7%Z => IntervalOps.it_exp a
    | 8%Z => IntervalOps.it_sqrt a
    | 9%Z => inr (IntervalOps.it_negated a)
    | 10%Z => inr (IntervalOps.it_abs a)
    | _ => inr (IntervalOps.it_maximum a b)
    end.
Definition x_interval_contains al au v :=
  if IntervalOps.it_contains (IntervalOps.Iv (b64_of_bits al) (b64_of_bits au)) (b64_of_bits v)
  then 1%Z else 0%Z.

Definition x_expm1_general x :=
 let xb := b64_of_bits x in
 let '(j,k,_,_,_,_,_,_) := Expm1GeneralReduction.em_reduce xb in
 let '(h,l) := Expm1GeneralFast.em_general_fast_value xb in
 let q := Expm1GeneralAccurate.em_general_accurate xb in
 (j, k, map bits_of_b64 [h;l], opt_bits (Expm1GeneralFast.em_general_fast xb),
  q128_out q, bits_of_b64 (Q128.to_f64 q)).

Definition x_expm1_small x :=
 let xb := b64_of_bits x in
 let '(h,l) := Expm1SmallFast.em_small_fast_value xb in
 let q := Expm1SmallAccurate.em_small_accurate xb in
 (map bits_of_b64 [h;l], opt_bits (Expm1SmallFast.em_small_fast xb),
  q128_out q, bits_of_b64 (Q128.to_f64 q)).

Definition x_expm1_entry x := bits_of_b64 (Expm1.expm1_entry (b64_of_bits x)).

Definition x_ln_fast x :=
 let xb := b64_of_bits x in
 let '(h,l) := LnFastValue.lf_ln_fast_value xb in
 (map bits_of_b64 [h;l], opt_bits (LnFastDecision.lf_ln_fast xb)).
Definition x_ln1p_fast x :=
 let xb := b64_of_bits x in
 let '(h,l) := Ln1pFast.lf_ln1p_fast_value xb in
 (map bits_of_b64 [h;l], opt_bits (LnFastDecision.lf_ln1p_fast xb)).
Definition x_ln_entry x := bits_of_b64 (LnEntry.ln_entry (b64_of_bits x)).
Definition x_ln1p_entry x := bits_of_b64 (LnEntry.ln1p_entry (b64_of_bits x)).

Definition x_erfcx_reciprocal x :=
 let '(h,l) := ErfcxReciprocal.reciprocal64 (b64_of_bits x) in
 map bits_of_b64 [h;l].

Definition x_erfcx_reciprocal_square x :=
 let '(h,l) := ErfcxSquare.reciprocal_square64 (b64_of_bits x) in
 map bits_of_b64 [h;l].

Definition x_erfcx_reciprocal_correction x :=
 let '(h,l) := ErfcxMiddlePolynomial.reciprocal_correction64 (b64_of_bits x) in
 map bits_of_b64 [h;l].

Definition x_erfcx_product ah al bh bl :=
 let '(h,l) := ErfcxProduct.product64 (b64_of_bits ah) (b64_of_bits al) (b64_of_bits bh) (b64_of_bits bl) in
 map bits_of_b64 [h;l].

Definition x_erfcx_middle x :=
 let '(h,l) := ErfcxMiddleValue.middle64 (b64_of_bits x) in
 map bits_of_b64 [h;l].

Definition x_erfcx_quotient x :=
 let '(h,l) := ErfcxQuotient.quotient64 (b64_of_bits x) in map bits_of_b64 [h;l].
Definition x_erfcx_scaled_quotient x :=
 let '(h,l) := ErfcxQuotientScale.scaled_quotient64 (b64_of_bits x) in map bits_of_b64 [h;l].

Definition x_erfcx_tail_correction x :=
 [bits_of_b64 (ErfcxTailCorrection.tail_correction64 (b64_of_bits x))].
Definition x_erfcx_tail x :=
 let '(h,l) := ErfcxTailValue.tail64 (b64_of_bits x) in map bits_of_b64 [h;l].

Definition x_erfcx_table_split x e :=
 let '(h,l) := ErfcxTableSplit.table_split64 (b64_of_bits x) e in
 map bits_of_b64 [h;l;IEEE64.fmul h h].

Definition x_erfcx_table_value x :=
 let '(h,l) := ErfcxTableEntry.table_eval64 (b64_of_bits x) in map bits_of_b64 [h;l].

Definition x_erfcx_table_reduce x :=
 let '(i,c,h,e) := ErfcxTableReduction.table_reduce64 (b64_of_bits x) in
 (i,e,map bits_of_b64 [c;h]).

Definition x_erfcx_table_leading i x :=
 let '(a1,b1,a2h,b2,p1,sq,p2) := ErfcxTableProducts.table_leading64 (Z.to_nat i) (b64_of_bits x) in
 map bits_of_b64 [a1;b1;a2h;b2;p1;sq;p2].

Definition x_erfcx_reflection_square x :=
 let '(s,se) := IEEE64Mul.two_prod64 (b64_of_bits x) (b64_of_bits x) in
 map bits_of_b64 [s;se].

Definition x_erfcx_reflection_exp s se :=
 let '(h,l,k) := ErfcxReflectionExp.reflection_exp64 (b64_of_bits s) (b64_of_bits se) in
 (k,map bits_of_b64 [h;l]).

Definition x_erfcx_reflection_value x :=
 let '(h,l,k) := ErfcxReflectionSubtract.reflection_value64 (b64_of_bits x) in
 (k,map bits_of_b64 [h;l]).

Definition x_erfcx_reflection_fast x :=
 match ErfcxReflectionFast.reflection_fast64 (b64_of_bits x) with
 | Some y => Some (bits_of_b64 y) | None => None
 end.

Require ErfcxTableFast ErfcxAccurateTaylorEntry ErfcxAccurateReflectionEntry ErfcxPublicModel.
Definition x_erfcx_entry x := bits_of_b64 (ErfcxPublicModel.erfcx_entry64 (b64_of_bits x)).
Definition x_erfcx_accurate_negative x := q256_out (ErfcxAccurateReflectionEntry.q_negative (b64_of_bits x)).
Definition x_erfcx_accurate_taylor x := q256_out (ErfcxAccurateTaylorEntry.q_taylor (b64_of_bits x)).

Definition x_erfcx_accurate_exp s se := q256_out (ErfcxAccurateExponential.q_reflection_exponential (b64_of_bits s) (b64_of_bits se)).

Definition x_erfcx_accurate_tail x := q256_out (ErfcxAccurateProduct.q_asym (b64_of_bits x)).

Definition x_erfcx_table_fast x :=
 match ErfcxTableFast.table_fast64 (b64_of_bits x) with
 | Some y => Some (bits_of_b64 y) | None => None
 end.
Require ErfcxScaledFast.
Definition x_erfcx_tail_scaled_fast x :=
 match ErfcxScaledFast.tail_scaled_fast64 (b64_of_bits x) with
 | Some y => Some (bits_of_b64 y) | None => None
 end.
Require ErfcxSubnormalFast.
Definition x_erfcx_tail_subnormal_fast x :=
 match ErfcxSubnormalFast.tail_subnormal_fast64 (b64_of_bits x) with
 | Some y => Some (bits_of_b64 y) | None => None
 end.
Definition x_erfcx_middle_fast x :=
 match ErfcxMiddleFast.middle_fast64 (b64_of_bits x) with
 | Some y => Some (bits_of_b64 y) | None => None
 end.
Definition x_erfcx_tail_unscaled_fast x :=
 match ErfcxTailFast.tail_unscaled_fast64 (b64_of_bits x) with
 | Some y => Some (bits_of_b64 y) | None => None
 end.

(* asin begin: asin's transcription (formal/asin/AsinKernel.v) *)
Require AsinKernel.
Definition x_asin_entry x := bits_of_b64 (AsinKernel.asin_entry (b64_of_bits x)).
Definition x_asin_reduced x :=
  let '(d, (zh, zl)) := AsinKernel.asin_reduced (b64_of_bits x) in
  (d, map bits_of_b64 [zh; zl]).
Definition x_asin_series zh zl :=
  let '(h, l) := AsinKernel.asin_series (b64_of_bits zh) (b64_of_bits zl) in
  map bits_of_b64 [h; l].
Definition x_asin_fast x :=
  let '((yh, yl), (sh, sl)) := AsinKernel.asin_fast (AsinKernel.asin_reduced (b64_of_bits x)) in
  (map bits_of_b64 [yh; yl; sh; sl], opt_bits (AsinKernel.asin_decide (yh, yl))).
Definition x_asin_accurate d x sh sl :=
  q256_out (AsinKernel.asin_accurate_value d (b64_of_bits x) (b64_of_bits sh, b64_of_bits sl)).
Definition x_trig_series n e l :=
  let '(s,c) := AsinKernel.q_sin_cos (q256_in n e l) in
  (q256_out s,q256_out c).
Definition x_asin_sincos sh sl :=
  let '(s, c) := AsinKernel.q_sin_cos (AsinKernel.asin_start (b64_of_bits sh, b64_of_bits sl)) in
  (q256_out s, q256_out c).
Definition x_asin_recip n e l := q256_out (AsinKernel.q_recip (q256_in n e l)).
(* asin end *)

(* asinh begin: asinh's transcription (formal/asinh/AsinhKernel.v) *)
Require AsinhKernel.
Definition x_asinh_entry x := bits_of_b64 (AsinhKernel.asinh_entry (b64_of_bits x)).
Definition x_asinh_fast x :=
  let y := AsinhKernel.asinh_fast (b64_of_bits x) in
  (map bits_of_b64 [fst y; snd y], opt_bits (AsinhKernel.asinh_decide y)).
Definition x_asinh_exp n e l :=
  let '(m, k) := AsinhKernel.asinh_exp (q256_in n e l) in (q256_out m, k).
Definition x_asinh_accurate x yh yl :=
  q256_out (AsinhKernel.asinh_accurate_value (b64_of_bits x) (b64_of_bits yh, b64_of_bits yl)).
(* asinh end *)

(* atan2 begin: atan2's transcription (formal/atan2/Atan2Kernel.v) *)
Require Atan2Kernel.
Definition x_atan2_entry y x := bits_of_b64 (Atan2Kernel.atan2_entry (b64_of_bits y) (b64_of_bits x)).
Definition x_atan2_fast n d f :=
  let '(y, phi) := Atan2Kernel.atan2_fast (b64_of_bits n) (b64_of_bits d) (Atan2Kernel.form_of_z f) in
  (map bits_of_b64 [fst y; snd y; fst phi; snd phi], opt_bits (Atan2Kernel.atan2_decide y)).
Definition x_atan2_accurate n d f ph pl :=
  q256_out (Atan2Kernel.atan2_accurate_value (b64_of_bits n) (b64_of_bits d) (Atan2Kernel.form_of_z f)
    (b64_of_bits ph, b64_of_bits pl)).
(* atan2 end *)

Require FastExp FastExpQuadratic FastErfcx FastCdf FastCdfFar.
Require FastLn FastLogCdf FastRandom.
Definition x_fast_random u phi :=
 let '(c,s):=FastRandom.bm_pair64 (b64_of_bits u) (b64_of_bits phi) in
 map bits_of_b64 [c;s].
Definition x_fast_ln x := bits_of_b64 (FastLn.fast_ln_public64 (b64_of_bits x)).
Definition x_quantile fast :=
  Quantile.quantile_entry fast FastLn.fast_ln_public64 LnFastValue.lf_ln_fast_value.
Definition x_fast_exp x fallback := bits_of_b64
  (FastExp.fast_exp_public64 (b64_of_bits x) (b64_of_bits fallback)).
Definition x_fast_exp_coarse x fallback := bits_of_b64
  (FastExpQuadratic.fast_exp_coarse_public64 (b64_of_bits x) (b64_of_bits fallback)).
Definition x_fast_erfcx x := bits_of_b64 (FastErfcx.fast_erfcx_entry64 (b64_of_bits x)).
Definition x_fast_normal x := bits_of_b64 (FastCdfFar.fast_cdf_saturated_split64 (b64_of_bits x)).
Definition x_fast_log_cdf x := bits_of_b64 (FastLogCdf.fast_logcdf_entry64 (b64_of_bits x)).

From Binary64 Require Import CheckedQuotientRange.
Definition x_quotient_range (bits:list Z) : bool * list Z :=
 let words:=map b64_of_bits bits in
 (checked_quotient_range words,map checked_word_exponent words).

From Binary64 Require Import CheckedDivision.
Definition x_checked_div xh xl yh yl : option(Z*Z) :=
 match checked_divide (b64_of_bits xh) (b64_of_bits xl) (b64_of_bits yh) (b64_of_bits yl) with
 | Some(h,l)=>Some(bits_of_b64 h,bits_of_b64 l)
 | None=>None
 end.

(* checked operations and moments *)
From Binary64 Require CheckedOps.
Require Moments2Ops.
Definition x_check_code (e : CheckedOps.co_error) : Z :=
 match e with
 | CheckedOps.InvalidOperand => 10
 | CheckedOps.DivisionByZero => 11
 | CheckedOps.Outside CheckedOps.Magnitude => 12
 | CheckedOps.Outside CheckedOps.ProductUnderflow => 13
 | CheckedOps.Outside CheckedOps.QuotientRange => 14
 | CheckedOps.Outside CheckedOps.ZeroResult => 15
 end%Z.
Definition x_checked_op (op a b c d : Z) : list Z :=
 let a := b64_of_bits a in let b := b64_of_bits b in
 let c := b64_of_bits c in let d := b64_of_bits d in
 let r :=
  match op with
  | 0 => CheckedOps.co_sum a b
  | 1 => CheckedOps.co_product a b
  | 2 => CheckedOps.co_add_f64 a b c
  | 3 => CheckedOps.co_add a b c d
  | 4 => CheckedOps.co_sub a b c d
  | 5 => CheckedOps.co_mul_f64 a b c
  | 6 => CheckedOps.co_mul a b c d
  | 7 => CheckedOps.co_div_f64 a b c
  | _ => CheckedOps.co_div a b c d
  end%Z in
 match r with
 | inl e => [x_check_code e; 0; 0]%Z
 | inr (h, l) => [0%Z; bits_of_b64 h; bits_of_b64 l]
 end.
Definition x_mo_code {A} (r : Moments2Ops.res A) : Z :=
 match r with
 | inr _ => 0
 | inl Moments2Ops.NonFiniteSample => 1
 | inl Moments2Ops.CountOverflow => 2
 | inl Moments2Ops.Empty => 3
 | inl Moments2Ops.InsufficientSamples => 4
 | inl Moments2Ops.MomentRange => 5
 | inl (Moments2Ops.Arithmetic e) => x_check_code e
 end%Z.
(* A refused operation keeps the accumulator it was applied to. *)
Definition x_mo_keep (m : Moments2Ops.moments)
  (r : Moments2Ops.res Moments2Ops.moments) : Moments2Ops.moments :=
 match r with inr m' => m' | inl _ => m end.
Fixpoint x_mo_build (m : Moments2Ops.moments) (xs : list Z)
  : list Z * Moments2Ops.moments :=
 match xs with
 | [] => ([], m)
 | x :: rest =>
   let r := Moments2Ops.mo_push m (b64_of_bits x) in
   let '(codes, last) := x_mo_build (x_mo_keep m r) rest in
   (x_mo_code r :: codes, last)
 end.
Fixpoint x_mo_double (k : nat) (m : Moments2Ops.moments)
  : list Z * Moments2Ops.moments :=
 match k with
 | O => ([], m)
 | S k =>
   let r := Moments2Ops.mo_merge m m in
   let '(codes, last) := x_mo_double k (x_mo_keep m r) in
   (x_mo_code r :: codes, last)
 end.
Definition x_mo_words (m : Moments2Ops.moments) : list Z :=
 let word b := [bits_of_b64 (fst (Moments2Ops.bv b)); bits_of_b64 (snd (Moments2Ops.bv b));
                bits_of_b64 (Moments2Ops.be b)] in
 [Moments2Ops.cnt m; bits_of_b64 (Moments2Ops.anchor m)]
 ++ word (Moments2Ops.sm m) ++ word (Moments2Ops.sq m).
Definition x_mo_readout (r : Moments2Ops.res Moments2Ops.estimate) : list Z :=
 x_mo_code r ::
 match r with
 | inr e => [bits_of_b64 (Moments2Ops.ev e); bits_of_b64 (Moments2Ops.ee e)]
 | inl _ => [0; 0]%Z
 end.
Definition x_mo_all (m : Moments2Ops.moments) : list Z :=
 x_mo_words m ++ x_mo_readout (Moments2Ops.mo_mean m)
 ++ x_mo_readout (Moments2Ops.mo_variance m)
 ++ x_mo_readout (Moments2Ops.mo_standard_error m).
Definition x_moments (k : Z) (xs ys : list Z) : list Z :=
 let '(ca, a) := x_mo_build Moments2Ops.mo_new xs in
 let '(cb, b0) := x_mo_build Moments2Ops.mo_new ys in
 let '(cd, b) := x_mo_double (Z.to_nat k) b0 in
 let r := Moments2Ops.mo_merge a b in
 ca ++ cb ++ cd ++ x_mo_all a ++ x_mo_all b
 ++ (x_mo_code r :: x_mo_all (x_mo_keep a r)).

(* units in the last place *)
From Binary64 Require UlpOps.
Definition x_ulp (a b : Z) : list Z :=
 [UlpOps.u_ulp a; (UlpOps.u_ordered a mod 2 ^ 64)%Z]
 ++ match UlpOps.u_ulps_between a b with
    | Some d => [1; d]%Z
    | None => [0; 0]%Z
    end.

(* NaN rule of the public eft and DoubleWord operations *)
From Binary64 Require EftNan.
Definition x_eft_public (op a b c d : Z) : list Z :=
 let a := b64_of_bits a in let b := b64_of_bits b in
 let c := b64_of_bits c in let d := b64_of_bits d in
 let '(h, l) :=
  match op with
  | 0 => EftNan.ef_two_sum a b
  | 1 => EftNan.ef_fast_two_sum a b
  | 2 => EftNan.ef_two_prod a b
  | 3 => EftNan.ef_two_sum a b
  | 4 => EftNan.ef_two_prod a b
  | 5 => EftNan.ef_add_f64 a b c
  | 6 => EftNan.ef_mul_f64 a b c
  | 7 => EftNan.ef_div_f64 a b c
  | 8 => EftNan.ef_add a b c d
  | 9 => EftNan.ef_sub a b c d
  | 10 => EftNan.ef_mul a b c d
  | _ => EftNan.ef_div a b c d
  end%Z in
 [bits_of_b64 h; bits_of_b64 l].

(* random streams and unit uniforms *)
From Binary64 Require RandomStreams.
Definition x_state (s : RandomStreams.state) : list Z :=
 [RandomStreams.s0 s; RandomStreams.s1 s; RandomStreams.s2 s; RandomStreams.s3 s].
Definition x_splitmix (x : Z) : list Z :=
 let '(next, out) := RandomStreams.rs_splitmix x in
 [next; out; bits_of_b64 (RandomStreams.rs_closed_open out);
  bits_of_b64 (RandomStreams.rs_open out)] ++ x_state (RandomStreams.rs_new x).
Definition x_xoshiro (a b c d : Z) : list Z :=
 let s := RandomStreams.State a b c d in
 [match RandomStreams.rs_from_state s with Some _ => 1 | None => 0 end%Z]
 ++ (let '(out, next) := RandomStreams.rs_next s in out :: x_state next)
 ++ x_state (RandomStreams.rs_jump s) ++ x_state (RandomStreams.rs_long_jump s).

(* the tridiagonal solver *)
Require TridiagonalOps.
Definition x_td_code {A} (r : TridiagonalOps.res A) : list Z :=
 match r with
 | inr _ => [0; 0]
 | inl TridiagonalOps.TdShape => [1; 0]
 | inl TridiagonalOps.TdNonFinite => [2; 0]
 | inl (TridiagonalOps.TdNotDominant i) => [3; Z.of_nat i]
 | inl (TridiagonalOps.TdNonPositiveDiagonal i) => [4; Z.of_nat i]
 | inl (TridiagonalOps.TdSameSignLink i) => [5; Z.of_nat i]
 | inl (TridiagonalOps.TdZeroPivot i) => [6; Z.of_nat i]
 | inl TridiagonalOps.TdRange => [7; 0]
 | inl (TridiagonalOps.TdNotComplementary i) => [8; Z.of_nat i]
 end%Z.
Definition x_td_bits (l : list IEEE64.f64) : list Z := map bits_of_b64 l.
Definition x_tridiagonal (n : Z) (ws : list Z) : list Z :=
 let n := Z.to_nat n in
 let off := (n - 1)%nat in
 let v := map b64_of_bits ws in
 let lower := firstn off v in let v := skipn off v in
 let diag := firstn n v in let v := skipn n v in
 let upper := firstn off v in let v := skipn off v in
 let rhs := firstn n v in let obstacle := skipn n v in
 let a := TridiagonalOps.Mat lower diag upper in
 let dom := TridiagonalOps.dominant_new a in
 let admitted :=
  x_td_code dom ++ [match dom with inr m => bits_of_b64 m | inl _ => 0%Z end]
  ++ x_td_code (TridiagonalOps.sign_new a)
  ++ x_td_code (TridiagonalOps.unpivoted_new a) in
 let factored := TridiagonalOps.factor a in
 let candidate :=
  match factored with
  | inr (p, c) => match TridiagonalOps.solve a p c rhs with inr x => x | inl _ => rhs end
  | inl _ => rhs
  end in
 let general :=
  match TridiagonalOps.unpivoted_new a with
  | inl _ => []
  | inr _ =>
    x_td_code factored ++
    match factored with
    | inl _ => []
    | inr (p, c) =>
      let solved := TridiagonalOps.solve a p c rhs in
      x_td_bits p ++ x_td_bits c ++ x_td_code solved
      ++ match solved with inr x => x_td_bits x | inl _ => [] end
      ++ match TridiagonalOps.min_abs_pivot p with
         | Some m => [1%Z; bits_of_b64 m] | None => [0; 0]%Z end
      ++ match TridiagonalOps.solve_obstacle a p c rhs obstacle with
         | inl e => x_td_code (@inl _ unit e)
         | inr (x, verdict) =>
           match verdict with
           | inr _ => [0; 0]%Z ++ x_td_bits x
           | inl (TridiagonalOps.TdNotComplementary _) => [0; 0]%Z ++ x_td_bits x
           | inl _ => []
           end ++ x_td_code verdict
         end
      ++ (let policy := TridiagonalOps.solve_obstacle_policy a p c rhs obstacle in
          x_td_code policy
          ++ match policy with inr (x, k) => Z.of_nat k :: x_td_bits x | inl _ => [] end)
      ++ let r := TridiagonalOps.certify_residual a rhs candidate in
         x_td_code r ++ [match r with inr q => bits_of_b64 q | inl _ => 0%Z end]
    end
  end in
 let certificate :=
  match dom, factored with
  | inr m, inr _ =>
    let r := TridiagonalOps.certify a m rhs candidate in
    x_td_code r ++
    match r with inr (q, e) => [bits_of_b64 q; bits_of_b64 e] | inl _ => [0; 0]%Z end
  | _, _ => []
  end in
 let combined := TridiagonalOps.factor_solve a rhs in
 admitted ++ general ++ certificate ++ x_td_code combined
 ++ match combined with
    | inr (m, p, c, x) => bits_of_b64 m :: x_td_bits p ++ x_td_bits c ++ x_td_bits x
    | inl _ => []
    end.

Require NormalPairStrong.
Definition x_normal_pair (w1 w2 : Z) : list Z :=
 let '(c, s) := NormalPairStrong.np_pair w1 w2 in [bits_of_b64 c; bits_of_b64 s].

Require TrigTanFastValue.
Definition x_trig_tan_fast bits negative : option(Z*Z) * option Z :=
 match TrigTanFastValue.trig_tan_fast64 bits negative with
 | Some(h,l)=>(Some(bits_of_b64 h,bits_of_b64 l),
    match decide_with h l TrigTanFastValue.trig_tan_eps with
    | Some y=>Some(bits_of_b64 y)|None=>None end)
 | None=>(None,None)
 end.

(** The lane kernels (formal/binary64/LaneModel.v, formal/exp/LaneExp.v): one chunk's
    arguments, and the words each lane holds. *)
Require LaneModel LaneExp LaneExp2 LaneExpm1 LaneLnTop LaneLn1p LaneLogRadix LaneAsinh LaneAsin LaneAtan2 LaneTridiagonal LaneErfcx LaneNormalPdfTop LaneNormalCdfTop LaneNormalCdfKernel LaneNormalLogCdf LaneTrig LaneFastExp LaneFastLn LaneFastCdf LaneFastLogCdf.
Require BvnKernel BvnLanes.
Definition lane_vec (xs : list Z) : LaneModel.vec := fun i => b64_of_bits (nth i xs 0%Z).
Definition x_lanes_exp (xs : list Z) : list Z :=
 let v := LaneExp.exp_lanes (length xs) (lane_vec xs) in
 map (fun i => bits_of_b64 (v i)) (seq 0 (length xs)).
(** [exp2]'s lane kernel, on a backend that forms the error-free product by a
    fused operation ([fma] = 1) or by Dekker's operations. *)
Definition x_lanes_expm1 (fma : Z) (xs : list Z) : list Z :=
 let v := LaneExpm1.expm1_lanes (length xs) (Z.eqb fma 1) (lane_vec xs) in
 map (fun i => bits_of_b64 (v i)) (seq 0 (length xs)).
(** [ln]'s lane kernel; a lane the vector fallback finishes ([vp]) and one the
    scalar function finishes agree, and the model runs the fallback. *)
Definition x_lanes_ln (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneLnTop.ln_out (Z.eqb fma 1) true (lane_vec xs) i)) (seq 0 (length xs)).
(** [ln_1p]'s lane kernel, run with the vector fallback. *)
Definition x_lanes_ln1p (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneLn1p.ln1p_out (Z.eqb fma 1) true (lane_vec xs) i)) (seq 0 (length xs)).
(** The tridiagonal lane kernel on a chunk of [w] columns: the lower, pivot and
    normalized upper words, then the right-hand side's rows; the solved rows, or
    nothing where the kernel refuses. *)
Definition x_lanes_tridiag (w n : Z) (ws : list Z) : list Z :=
 let w := Z.to_nat w in let n := Z.to_nat n in
 let v := map b64_of_bits ws in
 let lower := firstn (n - 1) v in let v := skipn (n - 1) v in
 let pivots := firstn n v in let v := skipn n v in
 let upper := firstn (n - 1) v in let v := skipn (n - 1) v in
 let rows := map (fun r => fun j => nth (r * w + j) v TridiagonalOps.zero) (seq 0 n) in
 match LaneTridiagonal.lane_solve w lower pivots upper rows with
 | None => []
 | Some xs => flat_map (fun x => map (fun j => bits_of_b64 (x j)) (seq 0 w)) xs
 end.
(** [atan2]'s lane kernel: a chunk's [y] words, then its [x] words. *)
Definition x_lanes_atan2 (fma : Z) (ws : list Z) : list Z :=
 let w := Nat.div (length ws) 2 in
 let ys := firstn w ws in let xs := skipn w ws in
 map (fun i => bits_of_b64 (LaneAtan2.atan2_out (Z.eqb fma 1) (lane_vec ys) (lane_vec xs) i)) (seq 0 w).
(** The trigonometric lane kernels ([sin], [cos], [tan] and the paired cascade). *)
Definition x_lanes_sin (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneTrig.tr_out (Z.eqb fma 1) LaneTrig.act_sin (lane_vec xs) false TrigEntry.trig_sin_entry i)) (seq 0 (length xs)).
Definition x_lanes_cos (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneTrig.tr_out (Z.eqb fma 1) LaneTrig.act_cos (lane_vec xs) true TrigEntry.trig_cos_entry i)) (seq 0 (length xs)).
Definition x_lanes_tan (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneTrig.tn_out_x (Z.eqb fma 1) LaneTrig.act_tan (lane_vec xs) TrigTanEntry.trig_tan_entry i)) (seq 0 (length xs)).
(** The pair kernel returns the sines of a chunk, then its cosines. *)
Definition x_lanes_sincos (fma : Z) (xs : list Z) : list Z :=
 let r := map (fun i => LaneTrig.tr_pair_out (Z.eqb fma 1) LaneTrig.act_pair (lane_vec xs) i) (seq 0 (length xs)) in
 map (fun p => bits_of_b64 (fst p)) r ++ map (fun p => bits_of_b64 (snd p)) r.
(** [erfcx]'s lane kernel: the chunk's width is the number of words. *)
Definition x_lanes_erfcx (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneErfcx.erfcx_out (length xs) (Z.eqb fma 1) (lane_vec xs) i)) (seq 0 (length xs)).
(** [asin]'s lane kernel. *)
Definition x_lanes_normal_pdf (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneNormalPdfTop.pt_out (Z.eqb fma 1) (length xs) (lane_vec xs) i)) (seq 0 (length xs)).

From Binary64 Require Import IEEE64Add.
(** The cdf family's lane kernels: [cdf], its complement (the argument negated
    except NaN) and [centered]. *)
Definition ccdf_arg (xs : list Z) : LaneModel.vec :=
 fun i => let v := lane_vec xs i in if is_nan 53 1024 v then v else fneg v.
Definition x_lanes_normal_cdf (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneNormalCdfKernel.ck_out (Z.eqb fma 1) (length xs) (Nat.eqb (length xs) 2) (lane_vec xs) i)) (seq 0 (length xs)).
Definition x_lanes_normal_ccdf (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneNormalCdfKernel.ck_out (Z.eqb fma 1) (length xs) (Nat.eqb (length xs) 2) (ccdf_arg xs) i)) (seq 0 (length xs)).
Definition x_lanes_normal_centered (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneNormalCdfTop.ct_out (Z.eqb fma 1) (length xs) (Nat.eqb (length xs) 2) (lane_vec xs) i)) (seq 0 (length xs)).
Definition x_lanes_normal_log_cdf (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneNormalLogCdf.lk_out (Z.eqb fma 1) (length xs) (Nat.eqb (length xs) 2) (lane_vec xs) i)) (seq 0 (length xs)).

(** The [fast] namespace's lane kernels. *)
Definition x_lanes_fast_exp (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneFastExp.lfe_exp_out ExpEntry.exp_entry (length xs) (lane_vec xs) i)) (seq 0 (length xs)).
Definition x_lanes_fast_exp_coarse (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneFastExp.lfe_coarse_out ExpEntry.exp_entry (length xs) (lane_vec xs) i)) (seq 0 (length xs)).
Definition x_lanes_fast_ln (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneFastLn.lfl_general_out (Z.eqb fma 1) (length xs) (lane_vec xs) i)) (seq 0 (length xs)).
Definition x_lanes_fast_ln_normal (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneFastLn.lfl_normal_out (Z.eqb fma 1) (length xs) (lane_vec xs) i)) (seq 0 (length xs)).
Definition x_lanes_fast_cdf (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneFastCdf.lfc_out (Z.eqb fma 1) (length xs) (lane_vec xs) i)) (seq 0 (length xs)).
Definition x_lanes_fast_log_cdf (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneFastLogCdf.llc_out (Z.eqb fma 1) (length xs) (lane_vec xs) i)) (seq 0 (length xs)).

(** The bivariate normal's lane kernel with the scalar library the Rust calls
    build its tables and serve its fallbacks. *)
Definition bvn_library : BvnKernel.lib :=
  BvnKernel.mk_lib ExpEntry.exp_entry TrigEntry.trig_sin_entry AsinKernel.asin_entry
    (NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf).
Definition bvn_table_of (rho : Binary64.IEEE64.f64) : BvnKernel.table :=
  match BvnKernel.build_table bvn_library rho with
  | Some t => t
  | None => BvnKernel.mk_table rho BvnKernel.Independent BvnKernel.k0 []
  end.
(** A chunk at one correlation: the correlation, then the [x] and [y] words. *)
Definition x_lanes_bvn_one (fma : Z) (ws : list Z) : list Z :=
 let w := Nat.div (length ws - 1) 2 in
 let t := bvn_table_of (b64_of_bits (nth 0 ws 0%Z)) in
 let xs := firstn w (skipn 1 ws) in let ys := skipn (1 + w) ws in
 let v := BvnLanes.bv_out (Z.eqb fma 1) w (fun _ => t) (lane_vec xs) (lane_vec ys) bvn_library in
 map (fun i => bits_of_b64 (v i)) (seq 0 w).
(** A chunk with a correlation per lane: the correlations, then [x] and [y]. *)
Definition x_lanes_bvn_each (fma : Z) (ws : list Z) : list Z :=
 let w := Nat.div (length ws) 3 in
 let rhos := firstn w ws in let xs := firstn w (skipn w ws) in let ys := skipn (w + w) ws in
 let v := BvnLanes.bv_each bvn_library (lane_vec rhos) (Z.eqb fma 1) w
   (bvn_table_of BvnKernel.k0) (lane_vec xs) (lane_vec ys) in
 map (fun i => bits_of_b64 (v i)) (seq 0 w).

Definition x_lanes_asin (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneAsin.asin_out (Z.eqb fma 1) (lane_vec xs) i)) (seq 0 (length xs)).
(** [asinh]'s lane kernel. *)
Definition x_lanes_asinh (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneAsinh.asinh_out (Z.eqb fma 1) (lane_vec xs) i)) (seq 0 (length xs)).
(** [log2]'s and [log10]'s lane kernels. *)
Definition x_lanes_log2 (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneLogRadix.log2_out (Z.eqb fma 1) (lane_vec xs) i)) (seq 0 (length xs)).
Definition x_lanes_log10 (fma : Z) (xs : list Z) : list Z :=
 map (fun i => bits_of_b64 (LaneLogRadix.log10_out (Z.eqb fma 1) (lane_vec xs) i)) (seq 0 (length xs)).
Definition x_lanes_exp2 (fma : Z) (xs : list Z) : list Z :=
 let v := LaneExp2.exp2_lanes (length xs) (Z.eqb fma 1) (lane_vec xs) in
 map (fun i => bits_of_b64 (v i)) (seq 0 (length xs)).

(** The public slice functions: the slice driver ([formal/binary64/LaneDriver.v])
    over the lane kernels, in the cascade of the widest CPU. *)
From Binary64 Require LaneDriver.
Require FastRandomPair.
Require ExpEntry Exp2 Expm1 LnEntry LogRadixEntry TrigEntry TrigTanEntry AsinKernel AsinhKernel Atan2Kernel
  ErfcxPublicModel NormalFastDispatch NormalPublicModel FastExp FastExpQuadratic FastLn FastCdfFar FastLogCdf.
Definition x_fast_normal_pair (w1 w2 : Z) : list Z :=
 let '(c, s) := FastRandomPair.fr_pair w1 w2 in [bits_of_b64 c; bits_of_b64 s].

Definition slice_zero : f64 := b64_of_bits 0.
Definition slice_drive {A B} (f : A -> B) (pad : A) (kernel : nat -> (nat -> A) -> nat -> B)
  (xs : list A) : list B :=
  LaneDriver.drive f pad kernel (LaneDriver.cascade [8; 4; 2]%nat (length xs)) xs.
Definition slice_words (f : f64 -> f64) (kernel : nat -> LaneModel.vec -> nat -> f64) (xs : list Z) : list Z :=
  map bits_of_b64 (slice_drive f slice_zero kernel (map b64_of_bits xs)).

(** [which] numbers the functions in the order of the driver's names. *)
Definition x_slice (which : Z) (ws : list Z) : list Z :=
 let strong := ExpEntry.exp_entry in
 match which with
 | 0 => slice_words ExpEntry.exp_entry (fun w x => LaneExp.exp_lanes w x) ws
 | 1 => slice_words Exp2.exp2_entry (fun w x => LaneExp2.exp2_lanes w true x) ws
 | 2 => slice_words Expm1.expm1_entry (fun w x => LaneExpm1.expm1_lanes w true x) ws
 | 3 => slice_words LnEntry.ln_entry (fun _ x => LaneLnTop.ln_out true true x) ws
 | 4 => slice_words LnEntry.ln1p_entry (fun _ x => LaneLn1p.ln1p_out true true x) ws
 | 5 => slice_words LogRadixEntry.log2_entry (fun _ x => LaneLogRadix.log2_out true x) ws
 | 6 => slice_words LogRadixEntry.log10_entry (fun _ x => LaneLogRadix.log10_out true x) ws
 | 7 => slice_words TrigEntry.trig_sin_entry
          (fun _ x => LaneTrig.tr_out true LaneTrig.act_sin x false TrigEntry.trig_sin_entry) ws
 | 8 => slice_words TrigEntry.trig_cos_entry
          (fun _ x => LaneTrig.tr_out true LaneTrig.act_cos x true TrigEntry.trig_cos_entry) ws
 | 9 => slice_words TrigTanEntry.trig_tan_entry
          (fun _ x => LaneTrig.tn_out_x true LaneTrig.act_tan x TrigTanEntry.trig_tan_entry) ws
 | 10 => slice_words AsinKernel.asin_entry (fun _ x => LaneAsin.asin_out true x) ws
 | 11 => slice_words AsinhKernel.asinh_entry (fun _ x => LaneAsinh.asinh_out true x) ws
 | 12 => slice_words ErfcxPublicModel.erfcx_entry64 (fun w x => LaneErfcx.erfcx_out w true x) ws
 | 13 => slice_words (NormalPublicModel.normal_entry64 NormalFastDispatch.NormalPdf)
           (fun w x => LaneNormalPdfTop.pt_out true w x) ws
 | 14 => slice_words (NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf)
           (fun w x => LaneNormalCdfKernel.ck_out true w (Nat.eqb w 2) x) ws
 | 15 => slice_words NormalPublicModel.normal_ccdf_entry64
           (fun w x => LaneNormalCdfKernel.ck_out true w (Nat.eqb w 2)
              (fun i => if is_nan 53 1024 (x i) then x i else fneg (x i))) ws
 | 16 => slice_words (NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCentered)
           (fun w x => LaneNormalCdfTop.ct_out true w (Nat.eqb w 2) x) ws
 | 17 => slice_words (NormalPublicModel.normal_entry64 NormalFastDispatch.NormalLogCdf)
           (fun w x => LaneNormalLogCdf.lk_out true w (Nat.eqb w 2) x) ws
 | 18 => slice_words (fun v => FastExp.fast_exp_public64 v (strong v))
           (fun w x => LaneFastExp.lfe_exp_out strong w x) ws
 | 19 => slice_words (fun v => FastExpQuadratic.fast_exp_coarse_public64 v (strong v))
           (fun w x => LaneFastExp.lfe_coarse_out strong w x) ws
 | 20 => slice_words FastLn.fast_ln_public64 (fun w x => LaneFastLn.lfl_general_out true w x) ws
 | 21 => slice_words FastCdfFar.fast_cdf_saturated_split64 (fun w x => LaneFastCdf.lfc_out true w x) ws
 | 22 => slice_words FastLogCdf.fast_logcdf_entry64 (fun w x => LaneFastLogCdf.llc_out true w x) ws
 | 23 => (* atan2: the y words, then the x words *)
     let n := Nat.div (length ws) 2 in
     let v := map b64_of_bits ws in
     map bits_of_b64
       (slice_drive (fun p => Atan2Kernel.atan2_entry (fst p) (snd p)) (slice_zero, slice_zero)
          (fun _ q => LaneAtan2.atan2_out true (fun i => fst (q i)) (fun i => snd (q i)))
          (combine (firstn n v) (skipn n v)))
 | 24 => (* sincos: the sines, then the cosines *)
     let r := slice_drive TrigEntry.trig_sincos_entry slice_zero
                (fun _ x => LaneTrig.tr_pair_out true LaneTrig.act_pair x) (map b64_of_bits ws) in
     map (fun p => bits_of_b64 (fst p)) r ++ map (fun p => bits_of_b64 (snd p)) r
 | 25 => (* a correlation per element: the rho words, the x words, the y words *)
     let n := Nat.div (length ws) 3 in
     let v := map b64_of_bits ws in
     let rho := firstn n v in let x := firstn n (skipn n v) in let y := skipn (n + n) v in
     match BvnKernel.build_table bvn_library slice_zero with
     | None => []
     | Some independent =>
         map bits_of_b64
           (slice_drive (fun t => BvnKernel.bivariate_norm_cdf bvn_library (fst (fst t)) (snd (fst t)) (snd t))
              ((slice_zero, slice_zero), slice_zero)
              (fun w q => BvnLanes.bv_each bvn_library (fun i => snd (q i)) true w independent
                            (fun i => fst (fst (q i))) (fun i => snd (fst (q i))))
              (combine (combine x y) rho))
     end
 | 26 => (* one shared correlation: rho, the x words, the y words *)
     match ws with
     | [] => []
     | r :: rest =>
         let n := Nat.div (length rest) 2 in
         let v := map b64_of_bits rest in
         match BvnKernel.build_table bvn_library (b64_of_bits r) with
         | None => []
         | Some table =>
             map bits_of_b64
               (slice_drive (fun p => BvnKernel.cdf bvn_library table (fst p) (snd p)) (slice_zero, slice_zero)
                  (fun w q => BvnLanes.bv_out true w (fun _ => table) (fun i => fst (q i)) (fun i => snd (q i))
                                bvn_library)
                  (combine (firstn n v) (skipn n v)))
         end
     end
 | _ => []
 end%Z.

(** The double-word constructor's admission and the bivariate functions'
    returned error bounds. *)
From Binary64 Require FromParts.
Require BvnErrorKernel.
Definition x_from_parts (hi lo : Z) : list Z :=
 match FromParts.from_parts64 (b64_of_bits hi) (b64_of_bits lo) with
 | Some (h, l) => [1; bits_of_b64 h; bits_of_b64 l]
 | None => [0; 0; 0]
 end%Z.
Definition x_bound_bvn (rho : Z) : Z := bits_of_b64 (BvnErrorKernel.absolute_error_bound (b64_of_bits rho)).
Definition x_absolute_bound_bvn : Z := bits_of_b64 BvnErrorKernel.kabsolute_bound.
Definition x_bounded_bvn (x y rho : Z) : list Z :=
 let '(v, e) := BvnErrorKernel.bivariate_norm_cdf_bounded bvn_library
                  (b64_of_bits x) (b64_of_bits y) (b64_of_bits rho) in
 [bits_of_b64 v; bits_of_b64 e].

(** [vshare] is the identity; the extracted evaluation computes each shared lane
    once (docs/lanes.md). *)
Extract Constant LaneTrig.memo_red => "let tbl = Hashtbl.create 997 in fun f b -> match Hashtbl.find_opt tbl b with Some r -> r | None -> let r = f b in Hashtbl.add tbl b r; r".
Extract Constant LaneInt.vshare => "fun v -> let tbl = Hashtbl.create 8 in fun i -> match Hashtbl.find_opt tbl i with Some r -> r | None -> let r = v i in Hashtbl.add tbl i r; r".

Extraction "internalcrosscheck.ml" x_from_parts x_bound_bvn x_absolute_bound_bvn x_bounded_bvn x_slice x_fast_normal_pair x_trig_tan_fast x_checked_div x_quotient_range x_trig_entry x_trig_finish x_trig_fastq x_trig_products x_trig_mul x_trig_input x_trig_residual x_trig_tail x_trig_table x_trig_tan_parts x_trig_tan_accurate x_trig_select x_trig_accurate x_trig_series x_trig_reduce x_log2_fast x_log10_fast x_log2_entry x_log10_entry x_log2_accurate_result x_log10_accurate_result x_log2_accurate x_log10_accurate x_fast_random x_fast_ln x_fast_log_cdf x_fast_exp x_fast_exp_coarse x_fast_erfcx x_fast_normal x_atan2_entry x_atan2_fast x_atan2_accurate x_asinh_entry x_asinh_fast x_asinh_exp x_asinh_accurate x_asin_entry x_asin_reduced x_asin_series x_asin_fast x_asin_accurate x_asin_sincos x_asin_recip x_normal_entry_pdf x_normal_entry_cdf x_normal_entry_ccdf x_normal_entry_center x_normal_entry_log x_normal_log_positive x_normal_log_negative x_normal_outer_cdf x_normal_outer_center_positive x_normal_outer_center_negative x_normal_tail_fast x_normal_fast_scaled_argument x_normal_erfcx_fast_scaled x_normal_log_central x_normal_center_central x_normal_cdf_central x_normal_center_fast x_normal_center_shape x_normal_center_tail x_normal_center_small x_normal_density_fast x_normal_density_first x_normal_tail_first_cdf x_normal_tail_first_center x_normal_center_first_cdf x_normal_center_first_center x_normal_accurate_outer_cdf x_normal_accurate_outer_center x_normal_accurate_log_positive x_normal_accurate_log_central x_normal_accurate_log_negative x_normal_log_complement x_normal_logarithm x_normal_erfcx_positive x_normal_accurate_tail x_normal_erfcx_extended_table x_normal_erfcx_small_table x_normal_scaled_argument x_normal_accurate_tail_asym x_normal_erfcx_asym x_normal_accurate_gaussian x_normal_accurate_density x_normal_accurate_center x_normal_accurate_central_cdf x_normal_gaussian x_erfcx_entry x_erfcx_accurate_negative x_erfcx_accurate_taylor x_erfcx_accurate_exp x_erfcx_accurate_tail x_erfcx_table_fast x_erfcx_tail_scaled_fast x_erfcx_tail_subnormal_fast x_erfcx_middle_fast x_erfcx_tail_unscaled_fast x_erfcx_reflection_fast x_erfcx_reflection_value x_erfcx_reflection_square x_erfcx_reflection_exp x_erfcx_table_value x_erfcx_table_reduce x_erfcx_table_leading x_erfcx_table_split x_erfcx_tail x_erfcx_tail_correction x_erfcx_quotient x_erfcx_scaled_quotient x_erfcx_middle x_erfcx_product x_erfcx_reciprocal_correction x_erfcx_reciprocal_square x_erfcx_reciprocal x_ln_fast x_ln1p_fast x_ln_entry x_ln1p_entry x_expm1_entry x_expm1_small x_expm1_general x_exp2_fast x_exp2_entry x_exp_entry x_exp_fallback x_lanes_exp x_lanes_exp2 x_lanes_expm1 x_lanes_ln x_lanes_ln1p x_lanes_log2 x_lanes_log10 x_lanes_erfcx x_lanes_normal_pdf x_lanes_normal_cdf x_lanes_normal_ccdf x_lanes_normal_centered x_lanes_normal_log_cdf x_lanes_fast_exp x_lanes_fast_exp_coarse x_lanes_fast_ln x_lanes_fast_ln_normal x_lanes_fast_cdf x_lanes_fast_log_cdf x_lanes_bvn_one x_lanes_bvn_each x_lanes_asinh x_lanes_asin x_lanes_atan2 x_lanes_tridiag x_interval x_interval_contains x_checked_op x_moments x_tridiagonal x_ulp x_eft_public x_splitmix x_xoshiro x_normal_pair x_log_norm_pdf x_log_diff_exp x_log_sum_exp x_log_sum_exp_normalize x_log_normalize x_exp2_fallback x_exp2_stages x_expm1_stages x_ln1p_screens x_ln1p_h x_ln1p_b x_ln_accurate x_ln_1p_accurate x_stage x_ln_reduce x_small x_accurate x_fast x_reduce x_decide_with x_decide_scaled x_q128_mul x_q128_add x_q128_to_f64 x_q128_from_f64 x_normal_log_first x_normal_finite_density x_normal_finite_tail x_normal_log_far_tail x_lanes_sin x_lanes_cos x_lanes_tan x_lanes_sincos
  x_quantile x_q256_mul x_q256_add x_q256_to_f64 x_q256_from_f64 x_q256_from_limbs x_q256_top x_q256_mul_pow2.
