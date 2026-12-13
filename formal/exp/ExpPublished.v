(** The published forms of [expm1]'s contract about the public entry: the ulp
    bound at the exact result, correct rounding away from the breakpoints and
    on the accepted tests, and the sign of [exp]'s and [exp2]'s zero results.
    The midpoint distance stays an explicit hypothesis. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Q Require Q128.
From Binary64 Require Import Binary64Add IEEE64 RoundingTest RelativeUlp.
From Interval Require Import Tactic.
Require Import Exp2 Exp2Thresholds ExpFast ExpAccurate ExpEntry Ln1pLemmas
 Expm1Tables Expm1Thresholds Expm1SmallFast Expm1GeneralFast Expm1Stages Expm1.
Require ExpStageB.
Open Scope R_scope.

(** * Rounding away from the breakpoints *)

(** Any [w] within [d/2] relatively, the endpoint included, of a nonzero [v]
    whose magnitude keeps mantissa distance [d] rounds as [v] does. *)
Theorem rounds_as_within v w d : v <> 0 -> 0 < d <= / 2 -> midpoint_far (Rabs v) d ->
  Rabs (w - v) <= d / 2 * Rabs v -> rndF w = rndF v.
Proof.
  intros Nv Hd Far Close.
  assert (Pos : forall v w, 0 < v -> midpoint_far v d -> Rabs (w - v) <= d / 2 * v -> rndF w = rndF v).
  { clear v w Nv Far Close. intros v w Pv Far Close.
    destruct (far_abs v d Pv ltac:(lra)) as [F1 F2].
    apply (same_rounding_abs v w (d * bpow radix2 (mag radix2 v - 1)) Pv); [nra | exact Far | ].
    lra. }
  destruct (Rlt_or_le 0 v) as [Pv | Nv'].
  - rewrite (Rabs_pos_eq v) in Far, Close by lra. exact (Pos v w Pv Far Close).
  - assert (Pv : 0 < - v) by (destruct (Rle_lt_or_eq_dec _ _ Nv'); [lra | contradiction]).
    rewrite (Rabs_left v) in Far, Close by lra.
    assert (E : rndF (- w) = rndF (- v)).
    { apply (Pos (- v) (- w) Pv Far). replace (- w - - v) with (- (w - v)) by ring. rewrite Rabs_Ropp. exact Close. }
    rewrite !round_NE_opp_ne in E. lra.
Qed.

(** * [expm1] *)

(** [(1/2 + 2^-65)] ulp of the exact [e^x - 1], every finite argument below the
    overflow threshold; no hypothesis. *)
Theorem expm1_entry_ulp x : finite x -> B x < B em_overflow ->
  finite (expm1_entry x) /\
  Rabs (B (expm1_entry x) - (exp (B x) - 1)) <=
    (/ 2 + bpow radix2 (-65)) * ulp radix2 (FLT_exp emin prec) (exp (B x) - 1).
Proof.
  intros Fx Below. destruct (proj2 (expm1_entry_finite x Fx) Below) as [F [z [V E]]].
  split; [exact F | rewrite V].
  replace (bpow radix2 (-65)) with (/ 2 ^ 118 * bpow radix2 53).
  - apply relative_ulp_error; [split; [left; apply Rinv_0_lt_compat, pow_lt; lra | ] | exact E].
    replace (/ 2 ^ 118) with (bpow radix2 (-118)) by (rewrite pow_IZR; reflexivity).
    apply bpow_lt; lia.
  - replace (/ 2 ^ 118) with (bpow radix2 (-118)) by (rewrite pow_IZR; reflexivity).
    rewrite <- bpow_plus. reflexivity.
Qed.

(** Below [2^-54] the argument is returned unchanged. *)
Theorem expm1_entry_tiny x : finite x -> Rabs (B x) < / 2 ^ 54 -> expm1_entry x = x.
Proof.
  intros Fx X. destruct em_screens_values as [Tiny [Small [Minus [Low Over]]]].
  assert (Nan : is_nan 53 1024 x = false) by (destruct x; try reflexivity; discriminate).
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
  pose proof (Rabs_def2 (B x) (/ 2 ^ 54) X) as [Xh Xl].
  assert (P : / 2 ^ 54 <= / 1024) by interval with (i_prec 64).
  unfold expm1_entry. rewrite Nan.
  assert (O : fle em_overflow x = false).
  { apply (fle_false _ _ em_overflow_finite Fx). rewrite em_overflow_val.
    apply Rlt_le_trans with (/ 1024); [lra | interval with (i_prec 64)]. }
  assert (M : fle x em_minus_one_screen = false).
  { apply (fle_false _ _ Fx em_minus_one_screen_finite).
    apply Rle_lt_trans with (- / 1024); [ | lra].
    rewrite em_minus_one_screen_val. interval with (i_prec 100). }
  assert (T : flt (b64_abs x) em_tiny = true).
  { apply (flt_true _ _ Fa em_tiny_finite). rewrite B_abs, Tiny. exact X. }
  rewrite O, M, T. reflexivity.
Qed.

(** Correctly rounded unless [e^x - 1] lies within mantissa distance [2^-117]
    of a breakpoint.  The premise is asked only above the [-1] screen and from
    [2^-54] in magnitude; the screens need none. *)
Theorem expm1_entry_correct_unless_close x : finite x -> B x < B em_overflow ->
  (B em_minus_one_screen < B x -> / 2 ^ 54 <= Rabs (B x) ->
   midpoint_far (Rabs (exp (B x) - 1)) (/ 2 ^ 117)) ->
  finite (expm1_entry x) /\ B (expm1_entry x) = rndF (exp (B x) - 1).
Proof.
  intros Fx Below Far. destruct em_screens_values as [Tiny [Small [Minus [Low Over]]]].
  assert (Nan : is_nan 53 1024 x = false) by (destruct x; try reflexivity; discriminate).
  destruct (proj2 (expm1_entry_finite x Fx) Below) as [F [z [V E]]].
  split; [exact F | ].
  destruct (Rle_or_lt (B x) (B em_minus_one_screen)) as [M | M].
  - unfold expm1_entry. rewrite Nan.
    rewrite (proj2 (fle_false _ _ em_overflow_finite Fx) Below).
    rewrite (proj2 (fle_true _ _ Fx em_minus_one_screen_finite) M).
    rewrite Minus. symmetry. apply em_minus_one_round. exact M.
  - destruct (Rlt_or_le (Rabs (B x)) (/ 2 ^ 54)) as [T | T].
    + rewrite (expm1_entry_tiny x Fx T). symmetry. apply em_tiny_round; [exact T | apply B_fmt].
    + rewrite V. apply rounds_as_within with (/ 2 ^ 117).
      * assert (N : B x <> 0).
        { intros Z0. rewrite Z0, Rabs_R0 in T.
          pose proof (Rinv_0_lt_compat _ (pow_lt 2 54 ltac:(lra))). lra. }
        intros Z0. apply N. apply exp_inv. rewrite exp_0. lra.
      * split; [apply Rinv_0_lt_compat, pow_lt; lra | interval with (i_prec 64)].
      * exact (Far M T).
      * replace (/ 2 ^ 117 / 2) with (/ 2 ^ 118) by (simpl; field). exact E.
Qed.

(** Correctly rounded whenever a rounding test decides: the small path's, the
    512-entry stages' or the double-word fallback's. *)
Theorem expm1_entry_decided x y : finite x ->
  B em_minus_one_screen < B x < B em_overflow -> / 2 ^ 54 <= Rabs (B x) ->
  (Rabs (B x) < / 32 /\ em_small_fast x = Some y) \/
  (/ 32 <= Rabs (B x) /\
   (expm1_stages x = Some y \/ (expm1_stages x = None /\ em_general_fast x = Some y))) ->
  expm1_entry x = y /\ finite y /\ B y = rndF (exp (B x) - 1).
Proof.
  intros Fx [M O] T D. destruct em_screens_values as [Tiny [Small [Minus [Low Over]]]].
  assert (Nan : is_nan 53 1024 x = false) by (destruct x; try reflexivity; discriminate).
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
  unfold expm1_entry. rewrite Nan.
  rewrite (proj2 (fle_false _ _ em_overflow_finite Fx) O).
  rewrite (proj2 (fle_false _ _ Fx em_minus_one_screen_finite) M).
  assert (Nt : flt (b64_abs x) em_tiny = false).
  { apply (flt_false _ _ Fa em_tiny_finite). rewrite B_abs, Tiny. exact T. }
  rewrite Nt. destruct D as [[S D] | [S D]].
  - assert (Sm : flt (b64_abs x) em_small = true).
    { apply (flt_true _ _ Fa em_small_finite). rewrite B_abs, Small. exact S. }
    rewrite Sm, D. split; [reflexivity | ].
    exact (em_small_fast_ok x y Fx ltac:(lra) D).
  - assert (Sm : flt (b64_abs x) em_small = false).
    { apply (flt_false _ _ Fa em_small_finite). rewrite B_abs, Small. exact S. }
    rewrite Sm. destruct D as [D | [N D]].
    + rewrite D. split; [reflexivity | exact (expm1_stages_ok x y D)].
    + rewrite N, D. split; [reflexivity | ].
      assert (L : -37.43 <= B x).
      { apply Rlt_le, Rle_lt_trans with (2 := M). rewrite em_minus_one_screen_val. interval with (i_prec 100). }
      rewrite Over in O. exact (em_general_fast_ok x y Fx L O S D).
Qed.

(** * The sign of the underflowed exponentials *)

Lemma c_zero_positive : ExpFast.c_zero = B754_zero 53 1024 false.
Proof. vm_compute. reflexivity. Qed.

(** At and below [X_ZERO], [exp] returns [+0]. *)
Theorem exp_entry_positive_zero x : finite x -> B x <= B c_x_zero ->
  exp_entry x = B754_zero 53 1024 false.
Proof.
  intros Fx X. unfold exp_entry.
  assert (Nan : is_nan 53 1024 x = false) by (destruct x; try reflexivity; discriminate).
  assert (V : B c_x_zero < -704) by (rewrite c_x_zero_val; interval with (i_prec 64)).
  assert (S : ExpStageB.exp_stages x = None).
  { destruct (ExpStageB.exp_stages x) as [y | ] eqn:Stages; [exfalso | reflexivity].
    assert (Screen : ExpStageB.screen x = true).
    { unfold ExpStageB.exp_stages in Stages. destruct (ExpStageB.screen x); [reflexivity | discriminate]. }
    destruct (ExpStageB.screen_ok x Screen) as [_ Small]. apply Rabs_lt_inv in Small. lra. }
  rewrite S. unfold exp_fallback. rewrite Nan.
  assert (O : B x < B c_x_overflow).
  { apply Rle_lt_trans with (1 := X). apply Rlt_trans with (1 := V).
    rewrite c_x_overflow_val. interval with (i_prec 64). }
  rewrite (proj2 (fle_false _ _ c_x_overflow_finite Fx) O).
  rewrite (proj2 (fle_true _ _ Fx c_x_zero_finite) X).
  exact c_zero_positive.
Qed.

(** At and below [-1075], [exp2] returns [+0]. *)
Theorem exp2_entry_positive_zero x : finite x -> B x <= -1075 ->
  exp2_entry x = B754_zero 53 1024 false.
Proof. intros Fx X. rewrite (exp2_entry_zero x Fx X). exact c_zero_positive. Qed.
