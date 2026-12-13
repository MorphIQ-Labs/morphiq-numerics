(** docs/log_error.md: the absolute log-space rows of [ln], [ln_1p],
    [log_norm_cdf] and [expm1] about the public entries, and the consumer
    formulae derived from them.  [ln]'s published worst-case distance stays an
    explicit hypothesis. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core Relative IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add RoundingTest Encodings.
From Interval Require Import Tactic.
From Interval Require Import Tactic.
Require Import Exp2 ExpAccurate ExpFast LnTableCheck LnAccurate Ln1p LnFastDecision LnEntryLemmas Ln1pLemmas LnEntry
 Expm1Tables Expm1Thresholds Expm1 ExpPublished LnPublished.
Require Import StageGappa ErfcxDecision NormalComparisons NormalFastDispatch NormalLogOverflowConstants
 NormalTailAnalytic NormalCentered NormalGaussianIntegral NormalAccurateCentralCdf NormalTailThresholdConstants NormalConstants NormalAccurateLogCentral NormalPublicModel NormalPublicBounds NormalPublicScreens NormalPublicEntry.
Open Scope R_scope.

Definition log_u : R := bpow radix2 (-53).
Definition log_eta : R := bpow radix2 (-1075).
(** [rho = u + 2^-117] of the [expm1] row. *)
Definition log_rho : R := bpow radix2 (-53) + bpow radix2 (-117).

(** * Rounding a normal value *)

Lemma log_half_bpow e e' : (e' = e - 1)%Z -> bpow radix2 e' = / 2 * bpow radix2 e.
Proof.
  intros ->. change (/ 2) with (bpow radix2 (-1)). rewrite <- bpow_plus. f_equal. ring.
Qed.

Lemma log_round_relative z : bpow radix2 (-1022) <= Rabs z ->
  Rabs (rndF z - z) <= log_u * Rabs z.
Proof.
  intros N.
  pose proof (relative_error_N_FLT radix2 emin prec eq_refl (fun n => negb (Z.even n)) z N) as E.
  change (/ 2 * bpow radix2 (- prec + 1)) with (bpow radix2 (-1) * bpow radix2 (-52)) in E.
  rewrite <- bpow_plus in E. exact E.
Qed.

Lemma log_round_after z L e : 0 <= e -> bpow radix2 (-1022) <= Rabs z ->
  Rabs (z - L) <= e * Rabs L ->
  Rabs (rndF z - L) <= (log_u + (1 + log_u) * e) * Rabs L.
Proof.
  intros He N E. pose proof (log_round_relative z N) as R.
  assert (U : 0 <= log_u) by apply bpow_ge_0.
  assert (Z : Rabs z <= (1 + e) * Rabs L).
  { pose proof (Rabs_triang_inv z L). lra. }
  replace (rndF z - L) with ((rndF z - z) + (z - L)) by ring.
  eapply Rle_trans; [apply Rabs_triang | ].
  apply Rle_trans with (log_u * ((1 + e) * Rabs L) + e * Rabs L).
  - apply Rplus_le_compat; [ | exact E]. apply Rle_trans with (1 := R). apply Rmult_le_compat_l; assumption.
  - right. ring.
Qed.

(** * [ln] *)

Lemma ln_entry_one x : finite x -> B x = 1 -> ln_entry x = c_zero.
Proof.
  intros Fx X. destruct (lf_finite_screens x Fx) as [Nan Inf].
  assert (Neg : flt x c_zero = false) by
    (apply (proj2 (flt_false _ _ Fx c_zero_finite)); rewrite c_zero_val; lra).
  assert (Zero : lf_eq x c_zero = false) by
    (apply lf_not_eq; try assumption; [exact c_zero_finite | rewrite c_zero_val; lra]).
  assert (One : lf_eq x c_one = true).
  { apply (proj2 (lf_eq_ok _ _ Fx c_one_finite)). rewrite c_one_val, X. field. }
  unfold ln_entry. rewrite Nan, Neg, Zero, Inf, One. reflexivity.
Qed.

(** [abs(ln^(x) - ln x) <= u * abs(ln x)], every finite [x > 0], under the
    published [ln] worst cases. *)
Theorem ln_log_error x : finite x -> 0 < B x ->
  (B x <> 1 -> midpoint_far (Rabs (ln (B x))) (/ 2 ^ 118)) ->
  finite (ln_entry x) /\ Rabs (B (ln_entry x) - ln (B x)) <= log_u * Rabs (ln (B x)).
Proof.
  intros Fx Px Far. destruct (Req_dec (B x) 1) as [One | NOne].
  - rewrite (ln_entry_one x Fx One), One, ln_1.
    split; [exact c_zero_finite | rewrite c_zero_val, Rminus_0_r, Rabs_R0; lra].
  - destruct (ln_entry_regular x Fx Px NOne (Far NOne)) as [F V].
    split; [exact F | rewrite V]. apply log_round_relative.
    apply Rle_trans with (2 := lf_ln_away x Fx Px NOne). apply bpow_le. lia.
Qed.

Lemma ln_of_positive_binary64 x : finite x -> 0 < B x -> Rabs (ln (B x)) < bpow radix2 10.
Proof.
  intros Fx Px.
  assert (Hi : B x < bpow radix2 1024).
  { pose proof (abs_B2R_lt_emax 53 1024 x) as H. rewrite Rabs_pos_eq in H by lra. exact H. }
  assert (Lo : bpow radix2 (-1074) <= B x).
  { apply (generic_format_ge_bpow radix2 (FLT_exp emin prec)); [ | exact Px | apply B_fmt].
    intros e. unfold FLT_exp, emin, prec. lia. }
  assert (A : ln (bpow radix2 (-1074)) <= ln (B x)) by (apply ln_le_mono; [apply bpow_gt_0 | exact Lo]).
  assert (C : ln (B x) <= ln (bpow radix2 1024)).
  { apply ln_le_mono; [exact Px | apply Rlt_le; exact Hi]. }
  rewrite !bpow_exp, !ln_exp in A, C.
  change (bpow radix2 10) with 1024.
  apply Rabs_def1.
  - apply Rle_lt_trans with (1 := C). simpl (IZR radix2). interval with (i_prec 80).
  - apply Rlt_le_trans with (2 := A). simpl (IZR radix2). interval with (i_prec 80).
Qed.

(** The uniform bound over the positive finite domain, [2^-44] log units. *)
Theorem ln_log_error_uniform x : finite x -> 0 < B x ->
  (B x <> 1 -> midpoint_far (Rabs (ln (B x))) (/ 2 ^ 118)) ->
  Rabs (B (ln_entry x) - ln (B x)) <= bpow radix2 (-44).
Proof.
  intros Fx Px Far. destruct (Req_dec (B x) 1) as [One | NOne].
  - rewrite (ln_entry_one x Fx One), One, ln_1, c_zero_val, Rminus_0_r, Rabs_R0. apply bpow_ge_0.
  - destruct (ln_entry_regular x Fx Px NOne (Far NOne)) as [_ V]. rewrite V.
    assert (N : ln (B x) <> 0).
    { pose proof (lf_ln_away x Fx Px NOne). intros Z0. rewrite Z0, Rabs_R0 in H.
      pose proof (bpow_gt_0 radix2 (-55)). lra. }
    pose proof (@error_le_half_ulp radix2 (FLT_exp emin prec) ltac:(exact _) ne (ln (B x))) as E.
    change (Rabs (rndF (ln (B x)) - ln (B x)) <= / 2 * ulp radix2 (FLT_exp emin prec) (ln (B x))) in E.
    apply Rle_trans with (1 := E).
    rewrite (log_half_bpow (-43) (-44) eq_refl).
    apply Rmult_le_compat_l; [lra | ].
    rewrite ulp_neq_0 by exact N. apply bpow_le. unfold cexp, FLT_exp, emin, prec.
    assert ((mag radix2 (ln (B x)) <= 10)%Z).
    { apply mag_le_bpow; [exact N | exact (ln_of_positive_binary64 x Fx Px)]. }
    lia.
Qed.

(** * [ln_1p] *)

(** [abs(ln_1p^(x) - ln(1+x)) <= (u + 2^-122) * abs(ln(1+x))], every finite
    [x > -1]; no hypothesis. *)
Theorem ln1p_log_error x : finite x -> -1 < B x ->
  finite (ln1p_entry x) /\
  Rabs (B (ln1p_entry x) - ln (1 + B x)) <= (log_u + bpow radix2 (-122)) * Rabs (ln (1 + B x)).
Proof.
  intros Fx X. destruct (Rlt_or_le (Rabs (B x)) (/ 2 ^ 54)) as [T | T].
  - destruct (ln1p_entry_tiny x Fx T) as [F [V _]]. split; [exact F | rewrite V].
    assert (S : / 2 ^ 54 <= / 1024) by interval with (i_prec 64).
    pose proof (Rabs_def2 (B x) (/ 2 ^ 54) T) as [Xh Xl].
    set (t := B x) in *.
    assert (P1 : 0 < 1 + t) by lra.
    (* t / (1 + t) <= ln (1 + t) <= t *)
    assert (Up : ln (1 + t) <= t).
    { rewrite <- (ln_exp t) at 2. apply ln_le_mono; [exact P1 | apply exp_ineq1_le]. }
    assert (Low : t / (1 + t) <= ln (1 + t)).
    { pose proof (exp_ineq1_le (- ln (1 + t))) as E.
      rewrite exp_Ropp, exp_ln in E by exact P1.
      replace (t / (1 + t)) with (1 - / (1 + t)) by (field; lra). lra. }
    assert (Gap : t - ln (1 + t) <= t * t / (1 + t)).
    { replace (t * t / (1 + t)) with (t - t / (1 + t)) by (field; lra). lra. }
    assert (U : log_u = 2 * / 2 ^ 54) by (unfold log_u; bpow_num; field).
    assert (Sq : t * t <= / 2 ^ 54 * Rabs t).
    { replace (t * t) with (Rabs t * Rabs t) by (rewrite <- Rabs_mult, Rabs_pos_eq by apply Rle_0_sqr; reflexivity).
      apply Rmult_le_compat_r; [apply Rabs_pos | lra]. }
    assert (M : Rabs t <= 2 * Rabs (ln (1 + t)) * (1 + t)).
    { pose proof (Rabs_pos (ln (1 + t))) as A1.
      destruct (Rle_or_lt 0 t) as [Pt | Nt].
      - rewrite (Rabs_pos_eq t) by exact Pt.
        assert (0 <= t / (1 + t)) by (apply Rmult_le_pos; [exact Pt | left; apply Rinv_0_lt_compat; exact P1]).
        rewrite (Rabs_pos_eq (ln (1 + t))) in A1 |- * by lra.
        assert (H0 : t / (1 + t) * (1 + t) <= ln (1 + t) * (1 + t)) by (apply Rmult_le_compat_r; lra).
        unfold Rdiv in H0. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in H0 by lra. nra.
      - rewrite (Rabs_left t), (Rabs_left1 (ln (1 + t))) by lra.
        apply Rle_trans with (- ln (1 + t)); [lra | ].
        rewrite <- (Rmult_1_r (- ln (1 + t))) at 1.
        replace (2 * - ln (1 + t) * (1 + t)) with (- ln (1 + t) * (2 * (1 + t))) by ring.
        apply Rmult_le_compat_l; lra. }
    rewrite Rabs_pos_eq by lra.
    apply Rle_trans with (log_u * Rabs (ln (1 + t))).
    2: apply Rmult_le_compat_r; [apply Rabs_pos | pose proof (bpow_gt_0 radix2 (-122)); lra].
    rewrite U. apply (Rmult_le_reg_r (1 + t)); [exact P1 | ].
    assert (Gap' : (t - ln (1 + t)) * (1 + t) <= t * t).
    { apply (Rmult_le_compat_r (1 + t)) in Gap; [ | lra].
      unfold Rdiv in Gap. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Gap by lra. exact Gap. }
    apply Rle_trans with (1 := Gap'). apply Rle_trans with (1 := Sq).
    apply (Rmult_le_compat_l (/ 2 ^ 54)) in M; [ | left; apply Rinv_0_lt_compat, pow_lt; lra].
    apply Rle_trans with (1 := M). right. ring.
  - destruct (ln1p_entry_regular x Fx X) as [F [z [V E]]]. split; [exact F | rewrite V].
    assert (A : bpow radix2 (-54) <= Rabs (B x)) by (apply Rle_trans with (2 := T); rewrite pow_IZR; apply Rle_refl).
    pose proof (ln1p_away (B x) X A) as L.
    assert (E' : Rabs (z - ln (1 + B x)) <= bpow radix2 (-123) * Rabs (ln (1 + B x))).
    { replace (bpow radix2 (-123)) with (/ 2 ^ 123) by (rewrite pow_IZR; reflexivity). exact E. }
    assert (N : bpow radix2 (-1022) <= Rabs z).
    { apply Rle_trans with (bpow radix2 (-56)); [apply bpow_le; lia | ].
      pose proof (Rabs_triang_inv (ln (1 + B x)) z) as Tr. rewrite Rabs_minus_sym in Tr.
      assert (S : bpow radix2 (-123) <= / 2) by (bpow_num; interval with (i_prec 64)).
      pose proof (Rabs_pos (ln (1 + B x))).
      rewrite (log_half_bpow (-55) (-56) eq_refl). nra. }
    pose proof (log_round_after z _ (bpow radix2 (-123)) (bpow_ge_0 _ _) N E') as R.
    apply Rle_trans with (1 := R). apply Rmult_le_compat_r; [apply Rabs_pos | ].
    unfold log_u. bpow_num. interval with (i_prec 200).
Qed.

(** * [log_norm_cdf] *)

Lemma log_norm_triangle y L d a c : Rabs d <= c -> Rabs a <= log_eta -> y = L * (1 + d) + a ->
  Rabs (y - L) <= c * Rabs L + log_eta.
Proof.
  intros D A ->. replace (L * (1 + d) + a - L) with (L * d + a) by ring.
  eapply Rle_trans; [apply Rabs_triang | ]. rewrite Rabs_mult, (Rmult_comm c).
  apply Rplus_le_compat; [apply Rmult_le_compat_l; [apply Rabs_pos | exact D] | exact A].
Qed.

(** [abs(L^ - L) <= (u + 2^-111) * abs(L) + eta] below the overflow threshold. *)
Theorem log_norm_cdf_log_error x : finite x -> - B normal_log_overflow < B x ->
  finite (normal_entry64 NormalLogCdf x) /\
  Rabs (B (normal_entry64 NormalLogCdf x) - ln (normal_cdf (B x))) <=
    (log_u + bpow radix2 (-111)) * Rabs (ln (normal_cdf (B x))) + log_eta.
Proof.
  intros Fx X. pose proof (normal_finite_entry_contract NormalLogCdf x Fx) as C.
  cbn [normal_finite_contract] in C.
  destruct (Rle_dec (B x) (- B normal_log_overflow)) as [O | _]; [lra | ].
  destruct C as [F [d [a [D [A V]]]]]. split; [exact F | ].
  exact (log_norm_triangle _ _ d a _ D A V).
Qed.

(** The tighter coefficient [u + 2^-228] for [abs(x) <= 1/2]. *)
Theorem log_norm_cdf_log_error_central x : finite x -> Rabs (B x) <= / 2 ->
  finite (normal_entry64 NormalLogCdf x) /\
  Rabs (B (normal_entry64 NormalLogCdf x) - ln (normal_cdf (B x))) <=
    (log_u + bpow radix2 (-228)) * Rabs (ln (normal_cdf (B x))) + log_eta.
Proof.
  intros Fx X.
  pose proof (normal_central_cdf_range (B x) X) as Range.
  assert (LogRange : -2 <= ln (normal_cdf (B x)) <= - / 4) by (split; interval with (i_prec 80)).
  assert (Cr : forall y, finite y /\ B y = rndF (ln (normal_cdf (B x))) ->
    finite y /\ Rabs (B y - ln (normal_cdf (B x))) <=
      (log_u + bpow radix2 (-228)) * Rabs (ln (normal_cdf (B x))) + log_eta).
  { intros y [F V]. split; [exact F | rewrite V].
    assert (N : bpow radix2 (-1022) <= Rabs (ln (normal_cdf (B x)))).
    { rewrite Rabs_left1 by lra. apply Rle_trans with (/ 4); [ | lra].
      change (/ 4) with (bpow radix2 (-2)). apply bpow_le. lia. }
    apply Rle_trans with (1 := log_round_relative _ N).
    pose proof (bpow_gt_0 radix2 (-228)). pose proof (bpow_gt_0 radix2 (-1075)).
    pose proof (Rabs_pos (ln (normal_cdf (B x)))). unfold log_eta. nra. }
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Bh]. change (bpow radix2 (-1)) with (/ 2) in Bh.
  unfold normal_entry64. destruct (normal_special64 NormalLogCdf x) as [y | ] eqn:Special.
  - (* the only special central argument is zero *)
    unfold normal_special64 in Special.
    assert (Nan : is_nan 53 1024 x = false) by (destruct x; try reflexivity; discriminate).
    rewrite Nan in Special.
    destruct (normal_eq x normal_zero) eqn:E.
    + apply normal_eq_true in E; [ | exact Fx | reflexivity].
      change (B normal_zero) with 0 in E. injection Special as <-. apply Cr.
      change (finite (fneg normal_ln2_hi) /\ B (fneg normal_ln2_hi) = rndF (ln (normal_cdf (B x)))).
      split.
      * unfold fneg, b64_opp. rewrite Binary.is_finite_Bopp. exact (proj1 normal_ln2_hi_ok).
      * unfold fneg, b64_opp. rewrite Binary.B2R_Bopp, E, normal_cdf_zero, ln_Rinv by lra.
        rewrite round_NE_opp_ne, normal_ln2_high_round. reflexivity.
    + exfalso. pose proof (Rabs_le_inv _ _ X) as Xr.
      destruct normal_tail_zero_ok as [Ft Vt].
      assert (T : normal_le normal_tail_zero x = false).
      { destruct (normal_le normal_tail_zero x) eqn:T; [exfalso | reflexivity].
        apply (normal_le_true _ _ Ft Fx) in T.
        assert (/ 2 < B normal_tail_zero) by (rewrite Vt; bpow_num; interval with (i_prec 80)). lra. }
      destruct normal_log_overflow_ok as [Fo Vo].
      assert (O : normal_le x (fneg normal_log_overflow) = false).
      { destruct (normal_le x (fneg normal_log_overflow)) eqn:O; [exfalso | reflexivity].
        assert (Fn : finite (fneg normal_log_overflow)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fo).
        apply (normal_le_true _ _ Fx Fn) in O. unfold fneg, b64_opp in O. rewrite Binary.B2R_Bopp, Vo in O.
        assert (1 <= bpow radix2 460) by (change 1 with (bpow radix2 0); apply bpow_le; lia). lra. }
      rewrite T, O in Special. discriminate Special.
  - unfold normal_regular64. change (normal_first64 NormalLogCdf x) with (@None f64).
    destruct (normal_fast_dispatch64 NormalLogCdf x) as [y | ] eqn:Fast.
    + apply Cr. exact (normal_fast_dispatch_decided NormalLogCdf x y Fx ltac:(discriminate) Fast).
    + unfold normal_accurate64, normal_accurate_value64.
      assert (Central : normal_le (b64_abs x) (erfcx_pow2 (-1)) = true).
      { destruct (normal_le (b64_abs x) (erfcx_pow2 (-1))) eqn:E; [reflexivity | exfalso].
        apply (normal_le_false _ _ Fa Fh) in E. rewrite B_abs, Bh in E. lra. }
      rewrite Central.
      destruct (normal_q_log_cdf_central_rounded x Fx X) as [F [d [a [D [A V]]]]].
      pose proof (log_norm_triangle _ _ d a _ D A V) as T.
      assert (NZ : normal_eq (Q256.to_f64 (normal_q_log_cdf_central x)) normal_zero = false).
      { destruct (normal_eq (Q256.to_f64 (normal_q_log_cdf_central x)) normal_zero) eqn:E; [exfalso | reflexivity].
        apply normal_eq_true in E; [ | exact F | reflexivity]. change (B normal_zero) with 0 in E.
        rewrite E, Rminus_0_l, Rabs_Ropp, Rabs_left1 in T by lra.
        assert (bpow radix2 (-53) + bpow radix2 (-228) <= / 2) by (bpow_num; interval with (i_prec 80)).
        assert (log_eta <= / 100) by (unfold log_eta; bpow_num; interval with (i_prec 80)).
        nra. }
      unfold normal_fix_zero64. rewrite NZ. split; [exact F | exact T].
Qed.

(** * [expm1] *)

(** The returned value is within [rho] relatively of [exp x - 1]. *)
Theorem expm1_log_relative x : finite x -> B x <> 0 -> B x < B em_overflow ->
  finite (expm1_entry x) /\
  Rabs (B (expm1_entry x) - (exp (B x) - 1)) <= log_rho * Rabs (exp (B x) - 1).
Proof.
  intros Fx N Below.
  assert (R : log_u <= log_rho) by (unfold log_rho, log_u; pose proof (bpow_gt_0 radix2 (-117)); lra).
  destruct (Rlt_or_le (Rabs (B x)) (/ 2 ^ 54)) as [T | T].
  - rewrite (expm1_entry_tiny x Fx T). split; [exact Fx | ].
    assert (S : / 2 ^ 54 <= / 1024) by interval with (i_prec 64).
    pose proof (Rabs_def2 (B x) (/ 2 ^ 54) T) as [Xh Xl].
    set (t := B x) in *. set (q := exp t - 1).
    assert (P1 : 0 < 1 - t) by lra.
    assert (Low : t <= q) by (unfold q; pose proof (exp_ineq1_le t); lra).
    assert (Up : q <= t / (1 - t)).
    { unfold q. pose proof (exp_ineq1_le (- t)) as E. rewrite exp_Ropp in E.
      assert (H : exp t <= / (1 - t)).
      { rewrite <- (Rinv_involutive (exp t)) by (apply Rgt_not_eq, exp_pos). apply Rinv_le; [exact P1 | lra]. }
      replace (t / (1 - t)) with (/ (1 - t) - 1) by (field; lra). lra. }
    assert (Gap : (q - t) * (1 - t) <= t * t).
    { apply (Rmult_le_compat_r (1 - t)) in Up; [ | lra].
      unfold Rdiv in Up. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Up by lra. nra. }
    assert (Size : Rabs t * (1 - / 1024) <= Rabs q).
    { destruct (Rle_or_lt 0 t) as [Pt | Nt].
      - rewrite (Rabs_pos_eq t), (Rabs_pos_eq q) by lra. nra.
      - assert (Qn : q <= t / (1 - t)) by exact Up.
        assert (Tn : t / (1 - t) <= t * (1 - / 1024)).
        { apply (Rmult_le_reg_r (1 - t)); [exact P1 | ].
          unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. nra. }
        rewrite (Rabs_left t), (Rabs_left q) by nra. nra. }
    rewrite Rabs_minus_sym, Rabs_pos_eq by lra.
    apply Rle_trans with (log_u * Rabs q); [ | apply Rmult_le_compat_r; [apply Rabs_pos | exact R]].
    assert (U : log_u = 2 * / 2 ^ 54) by (unfold log_u; bpow_num; field).
    assert (Sq : t * t <= / 2 ^ 54 * Rabs t).
    { replace (t * t) with (Rabs t * Rabs t) by (rewrite <- Rabs_mult, Rabs_pos_eq by apply Rle_0_sqr; reflexivity).
      apply Rmult_le_compat_r; [apply Rabs_pos | lra]. }
    rewrite U. apply (Rmult_le_reg_r (1 - t)); [exact P1 | ].
    apply Rle_trans with (1 := Gap). apply Rle_trans with (1 := Sq).
    pose proof (Rabs_pos t) as A0. pose proof (Rabs_pos q) as A1.
    assert (0 <= / 2 ^ 54) by (left; apply Rinv_0_lt_compat, pow_lt; lra).
    assert (C : Rabs t <= 2 * Rabs q * (1 - t)) by nra.
    nra.
  - destruct (proj2 (expm1_entry_finite x Fx) Below) as [F [z [V E]]].
    split; [exact F | rewrite V].
    set (q := exp (B x) - 1) in *.
    assert (Q : bpow radix2 (-55) <= Rabs q).
    { assert (A : bpow radix2 (-54) <= Rabs (B x)) by (apply Rle_trans with (2 := T); rewrite pow_IZR; apply Rle_refl).
      rewrite (log_half_bpow (-54) (-55) eq_refl). unfold q.
      set (t := B x) in *.
      destruct (Rle_or_lt 0 t) as [Pt | Nt].
      - rewrite (Rabs_pos_eq t) in A by exact Pt. pose proof (exp_ineq1_le t).
        rewrite Rabs_pos_eq by lra. pose proof (bpow_gt_0 radix2 (-54)). lra.
      - rewrite (Rabs_left t) in A by exact Nt.
        destruct (Rle_or_lt (-1) t) as [S | S].
        + pose proof (exp_ineq1_le (- t)) as H. rewrite exp_Ropp in H.
          assert (U : exp t <= / (1 - t)).
          { rewrite <- (Rinv_involutive (exp t)) by (apply Rgt_not_eq, exp_pos). apply Rinv_le; lra. }
          assert (W : / (1 - t) <= 1 + t / 2).
          { apply (Rmult_le_reg_r (1 - t)); [lra | ]. rewrite Rinv_l by lra. nra. }
          rewrite Rabs_left1 by lra. lra.
        + assert (U : exp t <= / 2).
          { apply Rle_trans with (exp (-1)); [apply exp_le; lra | interval with (i_prec 64)]. }
          rewrite Rabs_left1 by lra.
          apply Rle_trans with (/ 2); [ | lra].
          rewrite <- (Rmult_1_r (/ 2)) at 2. apply Rmult_le_compat_l; [lra | ].
          change 1 with (bpow radix2 0). apply bpow_le. lia. }
    assert (E' : Rabs (z - q) <= bpow radix2 (-118) * Rabs q).
    { replace (bpow radix2 (-118)) with (/ 2 ^ 118) by (rewrite pow_IZR; reflexivity). exact E. }
    assert (Nz : bpow radix2 (-1022) <= Rabs z).
    { apply Rle_trans with (bpow radix2 (-56)); [apply bpow_le; lia | ].
      pose proof (Rabs_triang_inv q z) as Tr. rewrite Rabs_minus_sym in Tr.
      assert (S : bpow radix2 (-118) <= / 2) by (bpow_num; interval with (i_prec 64)).
      pose proof (Rabs_pos q).
      rewrite (log_half_bpow (-55) (-56) eq_refl). nra. }
    pose proof (log_round_after z q (bpow radix2 (-118)) (bpow_ge_0 _ _) Nz E') as Rr.
    apply Rle_trans with (1 := Rr). apply Rmult_le_compat_r; [apply Rabs_pos | ].
    unfold log_u, log_rho. bpow_num. interval with (i_prec 200).
Qed.

Lemma log_rho_small : 0 < log_rho < 1 /\ log_rho / (1 - log_rho) < bpow radix2 (-52).
Proof.
  unfold log_rho. split; [split | ]; bpow_num; interval with (i_prec 200).
Qed.

Lemma log_of_relative y q r : 0 <= r < 1 -> q <> 0 -> Rabs (y - q) <= r * Rabs q ->
  0 < y / q /\ Rabs (ln (Rabs y) - ln (Rabs q)) <= r / (1 - r).
Proof.
  intros Hr Nq E. set (d := (y - q) / q).
  assert (D : Rabs d <= r).
  { unfold d, Rdiv. rewrite Rabs_mult, Rabs_Rinv by exact Nq.
    apply (Rmult_le_reg_r (Rabs q)); [apply Rabs_pos_lt; exact Nq | ].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (apply Rabs_no_R0; exact Nq). exact E. }
  apply Rabs_le_inv in D.
  assert (Y : y = q * (1 + d)) by (unfold d; field; exact Nq).
  assert (P : 0 < 1 + d) by lra.
  split; [replace (y / q) with (1 + d) by (rewrite Y; field; exact Nq); exact P | ].
  rewrite Y, Rabs_mult, (Rabs_pos_eq (1 + d)) by lra.
  rewrite ln_mult by (try apply Rabs_pos_lt; assumption).
  replace (ln (Rabs q) + ln (1 + d) - ln (Rabs q)) with (ln (1 + d)) by ring.
  assert (Up : ln (1 + d) <= d).
  { rewrite <- (ln_exp d) at 2. apply ln_le_mono; [exact P | apply exp_ineq1_le]. }
  assert (Low : d / (1 + d) <= ln (1 + d)).
  { pose proof (exp_ineq1_le (- ln (1 + d))) as H. rewrite exp_Ropp, exp_ln in H by exact P.
    replace (d / (1 + d)) with (1 - / (1 + d)) by (field; lra). lra. }
  assert (Q1 : r <= r / (1 - r)).
  { apply (Rmult_le_reg_r (1 - r)); [lra | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. nra. }
  assert (Q2 : - (r / (1 - r)) <= d / (1 + d)).
  { apply (Rmult_le_reg_r ((1 - r) * (1 + d))); [apply Rmult_lt_0_compat; lra | ].
    replace (- (r / (1 - r)) * ((1 - r) * (1 + d))) with (- r * (1 + d)) by (field; lra).
    replace (d / (1 + d) * ((1 - r) * (1 + d))) with (d * (1 - r)) by (field; lra). nra. }
  apply Rabs_le. lra.
Qed.

(** The [expm1] row: the exact log-magnitude of the returned value. *)
Theorem expm1_log_error x : finite x -> B x <> 0 -> B x < B em_overflow ->
  finite (expm1_entry x) /\ 0 < B (expm1_entry x) / (exp (B x) - 1) /\
  Rabs (ln (Rabs (B (expm1_entry x))) - ln (Rabs (exp (B x) - 1))) <= log_rho / (1 - log_rho) /\
  log_rho / (1 - log_rho) < bpow radix2 (-52).
Proof.
  intros Fx N Below. destruct (expm1_log_relative x Fx N Below) as [F E].
  destruct log_rho_small as [R S].
  assert (Nq : exp (B x) - 1 <> 0).
  { intros Z0. apply N. apply exp_inv. rewrite exp_0. lra. }
  destruct (log_of_relative _ _ log_rho ltac:(lra) Nq E) as [P L].
  exact (conj F (conj P (conj L S))).
Qed.

(** * The consumer formulae *)

(** From the computed logarithm instead of the exact one. *)
Theorem log_bound_from_computed computed L alpha eta : 0 <= alpha < 1 ->
  Rabs (computed - L) <= alpha * Rabs L + eta ->
  Rabs (computed - L) <= (alpha * Rabs computed + eta) / (1 - alpha).
Proof.
  intros A E. apply (Rmult_le_reg_r (1 - alpha)); [lra | ].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  assert (T : Rabs L <= Rabs computed + Rabs (computed - L)).
  { pose proof (Rabs_triang_inv L computed) as H. rewrite Rabs_minus_sym in H. lra. }
  apply (Rmult_le_compat_l alpha) in T; [ | lra]. nra.
Qed.

(** From a bound on the exact logarithm over the consumer's domain. *)
Theorem log_bound_from_domain computed L alpha eta M : 0 <= alpha -> Rabs L <= M ->
  Rabs (computed - L) <= alpha * Rabs L + eta -> Rabs (computed - L) <= alpha * M + eta.
Proof. intros A H E. apply (Rmult_le_compat_l alpha) in H; [lra | exact A]. Qed.

(** An absolute log error passes to a relative price error of [expm1 bound]. *)
Theorem log_price_relative computed L bound : Rabs (computed - L) <= bound ->
  Rabs (exp computed / exp L - 1) <= exp bound - 1.
Proof.
  intros E. apply Rabs_le_inv in E.
  replace (exp computed / exp L) with (exp (computed - L)).
  2: { unfold Rminus, Rdiv. rewrite exp_plus, exp_Ropp. reflexivity. }
  assert (Hi : exp (computed - L) <= exp bound) by (apply exp_le; lra).
  assert (Lo : exp (- bound) <= exp (computed - L)) by (apply exp_le; lra).
  assert (C : 2 <= exp bound + exp (- bound)).
  { pose proof (exp_ineq1_le bound). pose proof (exp_ineq1_le (- bound)). lra. }
  apply Rabs_le. lra.
Qed.

(** [ln(-expm1 x)] against [ln(1 - exp x)], [x < 0]: the [expm1] row plus
    [ln]'s own rounding, measured at the exact logarithm of [-expm1^(x)]. *)
Theorem log1mexp_log_error x z : finite x -> B x < 0 -> finite z -> B z = - B (expm1_entry x) ->
  (B z <> 1 -> midpoint_far (Rabs (ln (B z))) (/ 2 ^ 118)) ->
  finite (ln_entry z) /\
  Rabs (B (ln_entry z) - ln (1 - exp (B x))) <=
    log_rho / (1 - log_rho) + log_u * Rabs (ln (B z)).
Proof.
  intros Fx X Fz Z Far.
  assert (Below : B x < B em_overflow).
  { apply Rlt_trans with (1 := X). rewrite em_overflow_val. apply Rdiv_lt_0_compat; [lra | apply pow_lt; lra]. }
  destruct (expm1_log_error x Fx ltac:(lra) Below) as [_ [P [L _]]].
  assert (Q : exp (B x) - 1 < 0).
  { pose proof (exp_increasing _ _ X) as H. rewrite exp_0 in H. lra. }
  assert (Y : B (expm1_entry x) < 0).
  { set (y := B (expm1_entry x)) in *. set (q := exp (B x) - 1) in *.
    replace y with (y / q * q) by (field; lra).
    rewrite <- (Rmult_0_r (y / q)). apply Rmult_lt_compat_l; assumption. }
  assert (Pz : 0 < B z) by lra.
  destruct (ln_log_error z Fz Pz Far) as [F E]. split; [exact F | ].
  rewrite (Rabs_left _ Y), (Rabs_left _ Q), <- Z in L.
  replace (- (exp (B x) - 1)) with (1 - exp (B x)) in L by ring.
  replace (B (ln_entry z) - ln (1 - exp (B x)))
    with ((B (ln_entry z) - ln (B z)) + (ln (B z) - ln (1 - exp (B x)))) by ring.
  eapply Rle_trans; [apply Rabs_triang | ]. lra.
Qed.
