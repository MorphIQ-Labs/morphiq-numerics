(** The published forms of [ln_1p]'s and [log10]'s contracts about the public
    entries: [ln_1p]'s ulp bound at the exact result, and correct rounding
    away from the breakpoints and on the accepted tests.  The midpoint
    distance stays an explicit hypothesis. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Q Require Q128.
From Binary64 Require Import Binary64Add IEEE64 RoundingTest RelativeUlp Encodings.
From Interval Require Import Tactic.
Require Import Exp2 ExpAccurate ExpFast LnAccurate Ln1p LnFastDecision LnEntryLemmas Ln1pLemmas LnEntry
 LogRadixFast LogRadixDecision LogRadixRounding LogRadixEntry ExpPublished.
Open Scope R_scope.

(** [(1/2 + 2^-70)] ulp of the exact [ln (1 + x)], every finite [x > -1]; no
    hypothesis. *)
Theorem ln1p_entry_ulp x : finite x -> -1 < B x ->
  finite (ln1p_entry x) /\
  Rabs (B (ln1p_entry x) - ln (1 + B x)) <=
    (/ 2 + bpow radix2 (-70)) * ulp radix2 (FLT_exp emin prec) (ln (1 + B x)).
Proof.
  intros Fx X. destruct (ln1p_entry_regular x Fx X) as [F [z [V E]]].
  split; [exact F | rewrite V].
  replace (bpow radix2 (-70)) with (/ 2 ^ 123 * bpow radix2 53).
  - apply relative_ulp_error; [split; [left; apply Rinv_0_lt_compat, pow_lt; lra | ] | exact E].
    replace (/ 2 ^ 123) with (bpow radix2 (-123)) by (rewrite pow_IZR; reflexivity).
    apply bpow_lt; lia.
  - replace (/ 2 ^ 123) with (bpow radix2 (-123)) by (rewrite pow_IZR; reflexivity).
    rewrite <- bpow_plus. reflexivity.
Qed.

(** Below [2^-54] the result is the argument, which is [RN(ln (1 + x))]. *)
Theorem ln1p_entry_tiny x : finite x -> Rabs (B x) < / 2 ^ 54 ->
  finite (ln1p_entry x) /\ B (ln1p_entry x) = B x /\ rndF (ln (1 + B x)) = B x.
Proof.
  intros Fx T.
  pose proof (lf_tiny_round (B x) T (B_fmt x)) as R.
  unfold ln1p_entry. destruct (ln_1p_stages x) as [y | ] eqn:S.
  - destruct (Ln1p.ln_1p_stages_ok x y S) as [_ [V _]].
    split; [exact (lf_stages_finite x y S) | split; [rewrite V; exact R | exact R]].
  - unfold ln1p_reference_entry. destruct (lf_finite_screens x Fx) as [Nan Inf].
    destruct lf_minus_one_ok as [Fm Vm]. destruct lf_tiny_ok as [Ft Vt].
    pose proof (Rabs_def2 (B x) (/ 2 ^ 54) T) as [Xh Xl].
    assert (P : / 2 ^ 54 <= / 1024) by interval with (i_prec 64).
    assert (Neg : flt x lf_minus_one = false) by (apply (proj2 (flt_false _ _ Fx Fm)); rewrite Vm; lra).
    assert (Minus : lf_eq x lf_minus_one = false) by (apply lf_not_eq; try assumption; rewrite Vm; lra).
    assert (A : flt (b64_abs x) lf_tiny = true).
    { apply (flt_true _ _ ltac:(unfold b64_abs; rewrite is_finite_Babs; exact Fx) Ft). rewrite B_abs, Vt. exact T. }
    rewrite Nan, Neg, Minus, Inf, A. split; [exact Fx | split; [reflexivity | exact R]].
Qed.

(** Correctly rounded unless [ln (1 + x)] lies within mantissa distance
    [2^-122] of a breakpoint. *)
Theorem ln1p_entry_correct_unless_close x : finite x -> -1 < B x ->
  (/ 2 ^ 54 <= Rabs (B x) -> midpoint_far (Rabs (ln (1 + B x))) (/ 2 ^ 122)) ->
  finite (ln1p_entry x) /\ B (ln1p_entry x) = rndF (ln (1 + B x)).
Proof.
  intros Fx X Far. destruct (Rlt_or_le (Rabs (B x)) (/ 2 ^ 54)) as [T | T].
  - destruct (ln1p_entry_tiny x Fx T) as [F [V R]]. split; [exact F | rewrite R; exact V].
  - destruct (ln1p_entry_regular x Fx X) as [F [z [V E]]].
    split; [exact F | rewrite V].
    apply rounds_as_within with (/ 2 ^ 122).
    + assert (N : B x <> 0).
      { intros Z0. rewrite Z0, Rabs_R0 in T.
        pose proof (Rinv_0_lt_compat _ (pow_lt 2 54 ltac:(lra))). lra. }
      intros Z0. apply N.
      assert (1 + B x = 1) by (rewrite <- (exp_ln (1 + B x)) by lra; rewrite Z0; apply exp_0). lra.
    + split; [apply Rinv_0_lt_compat, pow_lt; lra | interval with (i_prec 64)].
    + exact (Far T).
    + replace (/ 2 ^ 122 / 2) with (/ 2 ^ 123) by (simpl; field). exact E.
Qed.

(** Correctly rounded whenever a rounding test decides: stage H, stage B, or
    the double-word fallback. *)
Theorem ln1p_entry_decided x y : finite x -> -1 < B x ->
  ln_1p_stages x = Some y \/
  (ln_1p_stages x = None /\ / 2 ^ 54 <= Rabs (B x) /\ lf_ln1p_fast x = Some y) ->
  ln1p_entry x = y /\ finite y /\ B y = rndF (ln (1 + B x)).
Proof.
  intros Fx X [S | [S [T D]]]; unfold ln1p_entry; rewrite S.
  - destruct (Ln1p.ln_1p_stages_ok x y S) as [_ [V _]].
    split; [reflexivity | split; [exact (lf_stages_finite x y S) | exact V]].
  - assert (A : bpow radix2 (-54) <= Rabs (B x)) by (apply Rle_trans with (2 := T); rewrite pow_IZR; apply Rle_refl).
    unfold ln1p_reference_entry. destruct (lf_finite_screens x Fx) as [Nan Inf].
    destruct lf_minus_one_ok as [Fm Vm]. destruct lf_tiny_ok as [Ft Vt].
    assert (Neg : flt x lf_minus_one = false) by (apply (proj2 (flt_false _ _ Fx Fm)); rewrite Vm; lra).
    assert (Minus : lf_eq x lf_minus_one = false) by (apply lf_not_eq; try assumption; rewrite Vm; lra).
    assert (Nt : flt (b64_abs x) lf_tiny = false).
    { apply (flt_false _ _ ltac:(unfold b64_abs; rewrite is_finite_Babs; exact Fx) Ft). rewrite B_abs, Vt. exact T. }
    rewrite Nan, Neg, Minus, Inf, Nt, D.
    split; [reflexivity | exact (lf_ln1p_fast_ok x y Fx X A D)].
Qed.

(** Correctly rounded unless [log10 x] lies within mantissa distance [2^-121]
    of a breakpoint. *)
Theorem log10_entry_correct_unless_close x : finite x -> 0 < B x -> B x <> 1 ->
  midpoint_far (Rabs (ln (B x) / ln 10)) (/ 2 ^ 121) ->
  finite (log10_entry x) /\ B (log10_entry x) = rndF (ln (B x) / ln 10).
Proof.
  intros Fx Px Nx Far. unfold log10_entry, radix_entry; rewrite radix_regular_screen by assumption.
  destruct (log10_fast x) as [r | ] eqn:D.
  - exact (log10_fast_correct x r Fx Px Nx D).
  - destruct (log10_accurate_bounded x Fx Px Nx) as [F [v [V E]]].
    split; [exact F | rewrite V].
    pose proof (radix_log_range x 10 Fx Px Nx ltac:(split; interval)) as R.
    apply rounds_as_within with (/ 2 ^ 121).
    + intros Z0. rewrite Z0, Rabs_R0 in R. pose proof (bpow_gt_0 radix2 (-57)). lra.
    + split; [apply Rinv_0_lt_compat, pow_lt; lra | interval with (i_prec 64)].
    + exact Far.
    + replace (/ 2 ^ 121 / 2) with (/ 2 ^ 122) by (simpl; field). exact E.
Qed.
