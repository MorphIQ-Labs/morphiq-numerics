(** Zero signs of the scalar normal family (docs/normal.md, "NaN encodings ..." and the
    special-value table), for every input word and every path: the screens, the first
    stages, the fast dispatch, the finite tail and density scaled paths and the Q256
    accurate path. The PDF, CDF and CCDF never return [-0]; a zero centered CDF has the
    input's sign; a zero log-CDF is [-0]. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Coquelicot Require Import Coquelicot.
From Interval Require Import Tactic.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add RoundingGaps RoundingTest Encodings.
From Q Require Import Q256 Q256Real.
Require Import StageGappa ErfcxDecision ErfcxRounding ErfcxAccurateInputs ErfcxTaylorODE ErfcxGaussianSeries
  Ln1pLemmas NormalCentered NormalAccurateDensity NormalAccurateCenter NormalAccurateCentralCdf NormalAccurateTailFull NormalAccurateOuter
  NormalConstants NormalTailAnalytic NormalDensitySaturation NormalTailSaturation NormalTailThresholdConstants
  NormalLogOverflowConstants NormalGaussianIntegral
  NormalComparisons NormalFastDispatch NormalDensityFirst NormalTailFirst NormalCenterFirst
  NormalPublicModel NormalPublicBounds NormalPublicSpecial NormalPublicScreens NormalPublicAccurate NormalPublicDomain NormalCdfRn.
Open Scope R_scope.
Local Opaque normal_lt normal_le normal_eq erfcx_pow2 normal_cdf_one normal_tail_zero normal_pdf_zero
  normal_fast_dispatch64 normal_center_first64 normal_tail_first64 normal_density_first64.

(** * Values that cannot round to zero *)

Lemma round_above_half_tiny t : bpow radix2 (-1075) < t -> bpow radix2 (-1074) <= rndF t.
Proof.
  intros H.
  assert (V : Valid_exp (FLT_exp (-1074) 53)) by (apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53)).
  assert (P : pred radix2 (FLT_exp (-1074) 53) (bpow radix2 (-1074)) = 0).
  { replace (bpow radix2 (-1074)) with (succ radix2 (FLT_exp (-1074) 53) 0).
    - apply pred_succ; [exact V | apply generic_format_0].
    - rewrite succ_0. apply ulp_FLT_0. exact (eq_refl : Prec_gt_0 53). }
  apply (round_N_ge_midp radix2 (FLT_exp (-1074) 53) (fun n => negb (Z.even n)) (bpow radix2 (-1074)) t).
  - apply generic_format_bpow. unfold FLT_exp. lia.
  - rewrite P. replace ((bpow radix2 (-1074) + 0) / 2) with (bpow radix2 (-1075)).
    + exact H.
    + change (-1074)%Z with (1 + -1075)%Z. rewrite bpow_plus. change (bpow radix2 1) with 2. field.
Qed.

Lemma round_nonzero t : bpow radix2 (-1075) < Rabs t -> rndF t <> 0.
Proof.
  intros H. pose proof (bpow_gt_0 radix2 (-1074)) as P.
  destruct (Rle_or_lt 0 t) as [S | S].
  - rewrite Rabs_pos_eq in H by exact S. pose proof (round_above_half_tiny t H). lra.
  - rewrite Rabs_left in H by exact S. pose proof (round_above_half_tiny (- t) H) as R.
    replace t with (- - t) by ring. rewrite round_NE_opp_ne. lra.
Qed.

Lemma not_zero_word (y : f64) s : B y <> 0 -> y <> B754_zero 53 1024 s.
Proof. intros H E. apply H. rewrite E. reflexivity. Qed.

Lemma tiny450 : bpow radix2 (-1075) < bpow radix2 (-452).
Proof. apply bpow_lt. lia. Qed.

(** * The targets stay away from zero *)

Lemma shape_center x : 0 < x <= /2 -> x / 4 <= normal_center x.
Proof.
  intros X. unfold normal_center.
  pose proof (normal_shape_range x ltac:(rewrite Rabs_pos_eq; lra)) as [S _].
  assert (C : / 3 <= normal_density_constant) by (unfold normal_density_constant; interval with (i_prec 60)).
  assert (A : / 3 * x <= normal_density_constant * x) by (apply Rmult_le_compat_r; lra).
  assert (A0 : 0 <= / 3 * x) by (apply Rmult_le_pos; lra).
  apply Rle_trans with (/ 3 * x * (7 / 8)); [lra |].
  apply Rmult_le_compat; lra.
Qed.

Lemma center_increasing_half x : /2 < x -> normal_center (/2) <= normal_center x.
Proof.
  intros X.
  pose proof (normal_tail_range (/2) ltac:(lra)) as _.
  assert (G : forall v, normal_center v = normal_density_constant * RInt (fun s => exp (- (s * s) / 2)) 0 v).
  { intros v. unfold normal_center, normal_shape. rewrite Rmult_assoc. f_equal.
    assert (I : forall a b, ex_RInt (fun s => exp (- (s * s) / 2)) a b).
    { intros a b. apply (@ex_RInt_continuous R_CompleteNormedModule). intros s _.
      apply (@ex_derive_continuous R_AbsRing R_NormedModule). auto_derive. exact Logic.I. }
    pose proof (RInt_comp_lin (V := R_CompleteNormedModule) (fun s => exp (- (s * s) / 2)) v 0 0 1) as H.
    replace (v * 0 + 0) with 0 in H by ring. replace (v * 1 + 0) with v in H by ring.
    specialize (H (I 0 v)). rewrite <- H.
    change (v * RInt (gaussian_scaled (v / sqrt 2)) 0 1) with (scal v (RInt (gaussian_scaled (v / sqrt 2)) 0 1)).
    rewrite <- (RInt_scal (V := R_CompleteNormedModule)) by apply gaussian_scaled_integrable.
    apply RInt_ext. intros t _. unfold gaussian_scaled, gaussian.
    apply f_equal2; [reflexivity |]. apply f_equal.
    assert (S : sqrt 2 * sqrt 2 = 2) by (apply sqrt_sqrt; lra).
    assert (P : sqrt 2 <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    replace (- (v / sqrt 2 * t) * (v / sqrt 2 * t)) with (- (v * t * (v * t)) / (sqrt 2 * sqrt 2)) by (field; exact P).
    rewrite S. replace (v * t + 0) with (v * t) by ring. reflexivity. }
  rewrite !G.
  assert (C : 0 <= normal_density_constant) by (unfold normal_density_constant; interval with (i_prec 60)).
  apply Rmult_le_compat_l; [exact C |].
  assert (I : forall a b, ex_RInt (fun s => exp (- (s * s) / 2)) a b).
  { intros a b. apply (@ex_RInt_continuous R_CompleteNormedModule). intros s _.
    apply (@ex_derive_continuous R_AbsRing R_NormedModule). auto_derive. exact Logic.I. }
  rewrite <- (RInt_Chasles (V := R_CompleteNormedModule) _ 0 (/2) x (I _ _) (I _ _)).
  change (RInt (fun s => exp (- (s * s) / 2)) 0 (/2) <=
          RInt (fun s => exp (- (s * s) / 2)) 0 (/2) + RInt (fun s => exp (- (s * s) / 2)) (/2) x).
  assert (0 <= RInt (fun s => exp (- (s * s) / 2)) (/2) x); [| lra].
  apply RInt_ge_0; [lra | apply I | intros s _; left; apply exp_pos].
Qed.

Lemma center_large x : bpow radix2 (-450) <= Rabs x -> bpow radix2 (-1075) < Rabs (normal_center x).
Proof.
  intros H.
  assert (E : Rabs (normal_center x) = Rabs (normal_center (Rabs x))).
  { destruct (Rle_or_lt 0 x) as [S | S].
    - rewrite (Rabs_pos_eq x S). reflexivity.
    - rewrite (Rabs_left x S), normal_center_odd, Rabs_Ropp. reflexivity. }
  rewrite E. set (a := Rabs x) in *.
  assert (A : 0 < a) by (apply Rlt_le_trans with (2 := H); apply bpow_gt_0).
  apply Rlt_le_trans with (1 := tiny450).
  assert (L : bpow radix2 (-452) <= normal_center a).
  { replace (bpow radix2 (-452)) with (bpow radix2 (-450) / 4).
    2: { change (-452)%Z with (-450 + -2)%Z. rewrite bpow_plus. change (bpow radix2 (-2)) with (/ 4). reflexivity. }
    destruct (Rle_or_lt a (/2)) as [S | S].
    - pose proof (shape_center a (conj A S)). lra.
    - pose proof (center_increasing_half a S) as M. pose proof (shape_center (/2) ltac:(lra)) as N.
      assert (bpow radix2 (-450) <= /2) by (change (/2) with (bpow radix2 (-1)); apply bpow_le; lia). lra. }
  apply Rle_trans with (1 := L). apply Rle_abs.
Qed.

Lemma pdf_large x : finite x -> Rabs (B x) < B normal_pdf_zero ->
  bpow radix2 (-1075) < normal_density (B x).
Proof.
  intros Fx H.
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  pose proof (normal_pdf_zero_midpoint (b64_abs x) Fa ltac:(rewrite B_abs; apply Rabs_pos)) as [_ L].
  specialize (L ltac:(rewrite B_abs; exact H)). rewrite B_abs, normal_density_abs in L. exact L.
Qed.

Lemma cdf_large x : finite x -> - B normal_tail_zero < B x -> bpow radix2 (-1075) < normal_cdf (B x).
Proof.
  intros Fx H.
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  destruct (Rtotal_order (B x) 0) as [N | [Z | P]].
  - pose proof (normal_tail_zero_midpoint (b64_abs x) Fa ltac:(rewrite B_abs, Rabs_left; lra)) as [_ L].
    specialize (L ltac:(rewrite B_abs, Rabs_left; lra)). rewrite B_abs, normal_negative_cdf in L by lra. exact L.
  - rewrite Z, normal_cdf_zero. change (/2) with (bpow radix2 (-1)). apply bpow_lt. lia.
  - rewrite <- normal_positive_cdf. pose proof (normal_tail_range (B x) P) as T.
    apply Rlt_le_trans with (bpow radix2 (-1)); [apply bpow_lt; lia | change (bpow radix2 (-1)) with (/2); lra].
Qed.

Lemma log_large x : finite x -> B x <> 0 -> B x < B normal_tail_zero ->
  bpow radix2 (-1075) < Rabs (ln (normal_cdf (B x))).
Proof.
  intros Fx N H. destruct (Rtotal_order (B x) 0) as [Neg | [Z | P]]; [| contradiction |].
  - assert (C : 0 < normal_cdf (B x) <= /2).
    { pose proof (normal_tail_range (Rabs (B x)) ltac:(rewrite Rabs_left; lra)) as T.
      rewrite normal_negative_cdf in T by lra. exact T. }
    assert (L : ln (normal_cdf (B x)) <= ln (/2)).
    { destruct C as [C0 [C1 | C1]]; [left; apply ln_increasing; assumption | rewrite C1; right; reflexivity]. }
    assert (H2 : ln (/2) < - (/2)) by interval.
    assert (S : bpow radix2 (-1075) < /2) by (change (/2) with (bpow radix2 (-1)); apply bpow_lt; lia).
    rewrite Rabs_left by lra. lra.
  - pose proof (normal_log_positive_zero_midpoint x Fx P) as [_ L]. specialize (L H).
    rewrite normal_positive_cdf in L. pose proof (bpow_gt_0 radix2 (-1075)).
    rewrite Rabs_left by lra. exact L.
Qed.

(** * The first stages and the fast dispatch never return a zero *)

(** A decided value is the rounding of its target ... *)
Lemma first_rounded op x y : finite x ->
  (op = NormalPdf -> bpow radix2 (-33) <= Rabs (B x)) ->
  normal_first64 op x = Some y ->
  finite y /\ B y = rndF (normal_target op (B x)) /\
  (op = NormalCentered -> bpow radix2 (-450) <= Rabs (B x)).
Proof.
  intros Fx Pdf First. assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Bh].
  destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Bs].
  assert (F36 : finite normal_thirty_six) by (exact (bits_finite 4630263366890291200 false 5066549580791808 (-47) eq_refl)).
  assert (B36 : B normal_thirty_six = 36) by (change (5066549580791808 * bpow radix2 (-47) = 36); bpow_num; field).
  assert (Cdf : forall o, (o = NormalCdf \/ o = NormalCentered) ->
    (if normal_lt normal_thirty_six (b64_abs x) then None else
     if normal_le (b64_abs x) (erfcx_pow2 (-1)) then
       if normal_lt (b64_abs x) (erfcx_pow2 (-33)) then None else normal_center_first64 o x
     else normal_tail_first64 o x) = Some y ->
    finite y /\ B y = rndF (normal_target o (B x)) /\ bpow radix2 (-450) <= Rabs (B x)).
  { intros o _ T.
    destruct (normal_lt normal_thirty_six (b64_abs x)) eqn:High; [discriminate |].
    apply (normal_lt_false _ _ F36 Fa) in High. rewrite B_abs, B36 in High.
    destruct (normal_le (b64_abs x) (erfcx_pow2 (-1))) eqn:Low.
    - destruct (normal_lt (b64_abs x) (erfcx_pow2 (-33))) eqn:Small; [discriminate |].
      apply (normal_le_true _ _ Fa Fh) in Low. apply (normal_lt_false _ _ Fa Fs) in Small.
      rewrite B_abs, Bh in Low. rewrite B_abs, Bs in Small. change (bpow radix2 (-1)) with (/ 2) in Low.
      destruct (normal_center_first_ok o x y Fx ltac:(split; lra) T) as [F R].
      split; [exact F |]. split; [exact R |]. apply Rle_trans with (2 := Small). apply bpow_le. lia.
    - apply (normal_le_false _ _ Fa Fh) in Low. rewrite B_abs, Bh in Low. change (bpow radix2 (-1)) with (/ 2) in Low.
      destruct (normal_tail_first_ok o x y Fx ltac:(split; lra) T) as [F R].
      split; [exact F |]. split; [exact R |].
      apply Rle_trans with (/2); [change (/2) with (bpow radix2 (-1)); apply bpow_le; lia | lra]. }
  unfold normal_first64 in First. destruct op.
  - destruct (normal_lt normal_thirty_seven (b64_abs x)) eqn:High; [discriminate |].
    destruct normal_thirty_seven_ok as [F37 V37].
    apply (normal_lt_false _ _ F37 Fa) in High. rewrite B_abs, V37 in High.
    destruct (normal_density_first_ok x y Fx (conj (Pdf eq_refl) High) First) as [F R].
    split; [exact F |]. split; [exact R | discriminate].
  - destruct (Cdf NormalCdf (or_introl eq_refl) First) as [F [R _]].
    split; [exact F |]. split; [exact R | discriminate].
  - destruct (Cdf NormalCentered (or_intror eq_refl) First) as [F [R A]].
    split; [exact F |]. split; [exact R | intros _; exact A].
  - discriminate.
Qed.

Local Transparent normal_fast_dispatch64.
Lemma fast_centered_range x y : finite x -> normal_fast_dispatch64 NormalCentered x = Some y ->
  bpow radix2 (-450) <= Rabs (B x).
Proof.
  intros Fx H. assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  unfold normal_fast_dispatch64 in H.
  destruct (normal_lt normal_thirty_seven (b64_abs x)) eqn:Far; [discriminate |].
  unfold normal_ordinary_dispatch64 in H. rewrite Far in H. cbn [orb] in H.
  destruct (normal_lt (b64_abs x) (erfcx_pow2 (-450))) eqn:Small; [discriminate |].
  destruct (erfcx_pow2_ok (-450) ltac:(lia)) as [Ft Bt].
  apply (normal_lt_false _ _ Fa Ft) in Small. rewrite B_abs, Bt in Small. exact Small.
Qed.
Local Opaque normal_fast_dispatch64.

(** ... and no target rounds to zero past the screens. *)
Lemma decided_nonzero op x y : finite x -> B x <> 0 -> finite y -> B y = rndF (normal_target op (B x)) ->
  match op with
  | NormalPdf => Rabs (B x) < B normal_pdf_zero
  | NormalCdf => - B normal_tail_zero < B x
  | NormalCentered => bpow radix2 (-450) <= Rabs (B x)
  | NormalLogCdf => B x < B normal_tail_zero
  end -> B y <> 0.
Proof.
  intros Fx N Fy R D. rewrite R. apply round_nonzero. destruct op; cbn [normal_target].
  - apply Rlt_le_trans with (1 := pdf_large x Fx D). apply Rle_abs.
  - apply Rlt_le_trans with (1 := cdf_large x Fx D). apply Rle_abs.
  - apply center_large. exact D.
  - apply log_large; assumption.
Qed.

(** * The accurate path: a positive Q256 value rounds with a positive sign *)

Lemma q_positive_sign q : valid q -> 0 < qval q <= 1 -> Bsign 53 1024 (Q256.to_f64 q) = false.
Proof.
  intros V P. pose proof V as [O N]. destruct N as [Zero | Normal].
  { rewrite (qval_zero q Zero) in P. lra. }
  rewrite Q256.to_f64_ok by assumption. unfold QRound.bn.
  pose proof (binary_normalize_correct 53 1024 eq_refl eq_refl mode_NE
    (QRound.signed (Q256.neg q) (Limbs.v (m q))) (Q256.e q) (Q256.neg q)) as C.
  assert (Bound : Rabs (rndF (qval q)) < bpow radix2 1024).
  { apply Rle_lt_trans with (bpow radix2 0); [| apply bpow_lt; lia].
    apply abs_round_le_generic; [exact _ | exact _ | apply fmt_pow; lia |].
    change (bpow radix2 0) with 1. rewrite Rabs_pos_eq; lra. }
  rewrite Rlt_bool_true in C by exact Bound.
  destruct C as [_ [_ Sign]]. rewrite Sign.
  change (F2R (Float radix2 (QRound.signed (Q256.neg q) (Limbs.v (m q))) (Q256.e q))) with (qval q).
  destruct (Rcompare_spec (qval q) 0); try lra; try reflexivity.
Qed.

Lemma q_positive q target k : (k <= -1)%Z -> valid q ->
  (exists e, Rabs e <= bpow radix2 k /\ qval q = target * (1 + e)) ->
  0 < target <= /2 -> Bsign 53 1024 (Q256.to_f64 q) = false.
Proof.
  intros K V [e [E Q]] T.
  assert (H : Rabs e <= /2) by (change (/2) with (bpow radix2 (-1)); eapply Rle_trans; [exact E | apply bpow_le; exact K]).
  apply Rabs_le_inv in H. apply q_positive_sign; [exact V |]. rewrite Q. split; nra.
Qed.

Lemma q_positive_one q target k : (k <= -100)%Z -> valid q ->
  (exists e, Rabs e <= bpow radix2 k /\ qval q = target * (1 + e)) ->
  0 < target <= 1 - /10 -> Bsign 53 1024 (Q256.to_f64 q) = false.
Proof.
  intros K V [e [E Q]] T.
  assert (H : Rabs e <= /100).
  { eapply Rle_trans; [exact E |]. apply Rle_trans with (bpow radix2 (-100)); [apply bpow_le; exact K |].
    change (bpow radix2 (-100)) with (/ 1267650600228229401496703205376). lra. }
  apply Rabs_le_inv in H. apply q_positive_sign; [exact V |]. rewrite Q. split; nra.
Qed.

(** Above one half: the value may approach one, and rounds to at most one. *)
Lemma q_positive_near_one q target k : (k <= -100)%Z -> valid q ->
  (exists e, Rabs e <= bpow radix2 k /\ qval q = target * (1 + e)) ->
  /2 <= target <= 1 -> Bsign 53 1024 (Q256.to_f64 q) = false.
Proof.
  intros K V [e [E Q]] T.
  assert (H : Rabs e <= /100).
  { eapply Rle_trans; [exact E |]. apply Rle_trans with (bpow radix2 (-100)); [apply bpow_le; exact K |].
    change (bpow radix2 (-100)) with (/ 1267650600228229401496703205376). lra. }
  apply Rabs_le_inv in H. pose proof V as [O N]. destruct N as [Zero | Normal].
  { rewrite (qval_zero q Zero) in Q. nra. }
  rewrite Q256.to_f64_ok by assumption. unfold QRound.bn.
  pose proof (binary_normalize_correct 53 1024 eq_refl eq_refl mode_NE
    (QRound.signed (Q256.neg q) (Limbs.v (m q))) (Q256.e q) (Q256.neg q)) as C.
  assert (P : 0 < qval q <= 2) by (rewrite Q; split; nra).
  assert (Bound : Rabs (rndF (qval q)) < bpow radix2 1024).
  { apply Rle_lt_trans with (bpow radix2 1); [| apply bpow_lt; lia].
    apply abs_round_le_generic; [exact _ | exact _ | apply fmt_pow; lia |].
    change (bpow radix2 1) with 2. rewrite Rabs_pos_eq; lra. }
  rewrite Rlt_bool_true in C by exact Bound.
  destruct C as [_ [_ Sign]]. rewrite Sign.
  change (F2R (Float radix2 (QRound.signed (Q256.neg q) (Limbs.v (m q))) (Q256.e q))) with (qval q).
  destruct (Rcompare_spec (qval q) 0); try lra; try reflexivity.
Qed.

Local Opaque normal_q_density_regular normal_q_central_cdf normal_q_center normal_q_tail
  normal_q_outer_complement.

Lemma accurate_density_sign x : finite x -> normal_accurate_domain NormalPdf (B x) ->
  Bsign 53 1024 (normal_accurate64 NormalPdf x) = false.
Proof.
  intros Fx Domain. assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  unfold normal_accurate64, normal_fix_zero64, normal_accurate_value64. cbn [normal_accurate_domain] in Domain.
  destruct (normal_q_density_regular_error (b64_abs x) Fa ltac:(rewrite B_abs; exact Domain)) as [Q Err].
  apply (q_positive _ _ (-237) ltac:(lia) Q Err).
  rewrite B_abs, normal_density_abs. unfold normal_density.
  assert (C : 0 < normal_density_constant <= /2) by (unfold normal_density_constant; split; interval with (i_prec 60)).
  assert (E : 0 < exp (- B x * B x / 2) <= 1).
  { split; [apply exp_pos |]. rewrite <- exp_0. assert (A : - B x * B x / 2 <= 0) by nra.
    destruct A as [A | A]; [left; apply exp_increasing; exact A | rewrite A; right; reflexivity]. }
  split; [apply Rmult_lt_0_compat; lra |].
  apply Rle_trans with (/2 * 1); [apply Rmult_le_compat; lra | lra].
Qed.

Lemma accurate_cdf_sign x : finite x -> normal_accurate_domain NormalCdf (B x) ->
  Bsign 53 1024 (normal_accurate64 NormalCdf x) = false.
Proof.
  intros Fx Domain. assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  assert (Fzero : finite normal_zero) by reflexivity.
  assert (Zero : B normal_zero = 0) by reflexivity.
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fhalf Half]. change (bpow radix2 (-1)) with (/ 2) in Half.
  cbn [normal_accurate_domain] in Domain.
  unfold normal_accurate64, normal_fix_zero64, normal_accurate_value64.
  destruct (normal_le (b64_abs x) (erfcx_pow2 (-1))) eqn:Central.
  - apply normal_le_true in Central; try assumption. rewrite B_abs, Half in Central.
    destruct (normal_q_central_cdf_error x Fx Central) as [Q Err].
    apply (q_positive_one _ _ (-246) ltac:(lia) Q Err).
    (* |x| <= 1/2 keeps [Phi] in [(0, 0.9]] *)
    apply Rabs_le_inv in Central. unfold normal_cdf.
    assert (C : Rabs (normal_center (B x)) <= /4).
    { unfold normal_center.
      pose proof (normal_shape_range (B x) ltac:(apply Rabs_le; lra)) as S.
      assert (D : 0 < normal_density_constant <= 4 / 10) by (unfold normal_density_constant; split; interval with (i_prec 60)).
      rewrite !Rabs_mult, (Rabs_pos_eq normal_density_constant), (Rabs_pos_eq (normal_shape (B x))) by lra.
      assert (A : Rabs (B x) <= /2) by (apply Rabs_le; lra). pose proof (Rabs_pos (B x)).
      apply Rle_trans with (4 / 10 * (/2) * 1); [| lra].
      apply Rmult_le_compat; try lra.
      - apply Rmult_le_pos; lra.
      - apply Rmult_le_compat; lra. }
    apply Rabs_le_inv in C. lra.
  - apply normal_le_false in Central; try assumption. rewrite B_abs, Half in Central.
    destruct (normal_lt x normal_zero) eqn:Negative.
    + apply normal_lt_true in Negative; try assumption. rewrite Zero in Negative.
      destruct (normal_q_tail_error (b64_abs x) Fa ltac:(rewrite B_abs; split; lra)) as [Q Err].
      apply (q_positive _ _ (-115) ltac:(lia) Q Err). rewrite B_abs. apply normal_tail_range.
      rewrite Rabs_left; lra.
    + apply normal_lt_false in Negative; try assumption. rewrite Zero in Negative.
      destruct (normal_q_outer_cdf_error (b64_abs x) Fa ltac:(rewrite B_abs; split; lra)) as [Q Err].
      apply (q_positive_near_one _ _ (-112) ltac:(lia) Q Err).
      rewrite B_abs. rewrite Rabs_pos_eq in Central by exact Negative.
      pose proof (normal_tail_range (B x) ltac:(lra)). rewrite Rabs_pos_eq by exact Negative. lra.
Qed.

(** The centered CDF and the log-CDF restore the sign of a zero after the conversion. *)
Lemma accurate_fixed_zero x y s :
  (normal_fix_zero64 NormalCentered x y = B754_zero 53 1024 s -> s = Bsign 53 1024 x) /\
  (normal_fix_zero64 NormalLogCdf x y = B754_zero 53 1024 s -> s = true).
Proof.
  unfold normal_fix_zero64. destruct (normal_eq y normal_zero) eqn:E.
  - split; intros H.
    + unfold normal_signed_zero in H. destruct (Bsign 53 1024 x).
      * change normal_negative_zero with (B754_zero 53 1024 true) in H. injection H as <-. reflexivity.
      * change normal_zero with (B754_zero 53 1024 false) in H. injection H as <-. reflexivity.
    + change normal_negative_zero with (B754_zero 53 1024 true) in H. injection H as <-. reflexivity.
  - assert (N : y <> B754_zero 53 1024 s).
    { intros ->. assert (T : normal_eq (B754_zero 53 1024 s) normal_zero = true) by (destruct s; vm_compute; reflexivity).
      rewrite T in E. discriminate. }
    split; intros H; contradiction.
Qed.

(** * Every path of the public entries *)

(** A zero, from a screen or from the regular dispatch. *)
Lemma zero_of_special op x y s : finite x -> normal_special64 op x = Some y -> y = B754_zero 53 1024 s ->
  match op with
  | NormalPdf | NormalCdf => s = false
  | NormalCentered => s = Bsign 53 1024 x
  | NormalLogCdf => s = true
  end.
Proof.
  intros Fx Special Z.
  assert (Nan : is_nan 53 1024 x = false) by (destruct x; try discriminate; reflexivity).
  assert (NZ : forall w : f64, B w <> 0 -> y = w -> False).
  { intros w N E. apply (not_zero_word w s N). rewrite <- E. exact Z. }
  assert (Pz : normal_zero = y -> false = s).
  { intros E. rewrite <- E in Z. change normal_zero with (B754_zero 53 1024 false) in Z. injection Z. trivial. }
  assert (Nz : normal_negative_zero = y -> true = s).
  { intros E. rewrite <- E in Z. change normal_negative_zero with (B754_zero 53 1024 true) in Z. injection Z. trivial. }
  assert (P2 : forall k, (-1022 <= k <= 1023)%Z -> B (erfcx_pow2 k) <> 0).
  { intros k K. rewrite (proj2 (erfcx_pow2_ok k K)). apply Rgt_not_eq, bpow_gt_0. }
  assert (Half : B (fneg (erfcx_pow2 (-1))) <> 0).
  { unfold fneg, b64_opp. rewrite B2R_Bopp. apply Ropp_neq_0_compat, P2. lia. }
  assert (Dens : B normal_density_hi <> 0).
  { rewrite (proj2 normal_density_hi_ok). interval. }
  assert (Ln2 : B (fneg normal_ln2_hi) <> 0).
  { unfold fneg, b64_opp. rewrite B2R_Bopp. apply Ropp_neq_0_compat.
    rewrite (proj2 normal_ln2_hi_ok). interval. }
  assert (NInf : normal_negative_infinity = y -> False).
  { intros E. rewrite <- E in Z. discriminate Z. }
  unfold normal_special64 in Special. rewrite Nan in Special.
  destruct (normal_eq x normal_zero) eqn:Iszero.
  - injection Special as E. destruct op.
    + exfalso. exact (NZ _ Dens (eq_sym E)).
    + exfalso. exact (NZ _ (P2 (-1)%Z ltac:(lia)) (eq_sym E)).
    + rewrite Z in E. rewrite E. reflexivity.
    + exfalso. exact (NZ _ Ln2 (eq_sym E)).
  - destruct op.
    + destruct (normal_lt (b64_abs x) (erfcx_pow2 (-33))); [injection Special as E; exfalso; exact (NZ _ Dens (eq_sym E)) |].
      destruct (normal_le normal_pdf_zero (b64_abs x)); [| discriminate]. injection Special as E. symmetry. exact (Pz E).
    + destruct (normal_le normal_cdf_one x); [injection Special as E; exfalso; exact (NZ _ (P2 0%Z ltac:(lia)) (eq_sym E)) |].
      destruct (normal_le x (fneg normal_tail_zero)); [| discriminate]. injection Special as E. symmetry. exact (Pz E).
    + destruct (normal_le normal_centered_half (b64_abs x)); [| discriminate]. injection Special as E.
      unfold normal_signed_half in E. exfalso. destruct (Bsign 53 1024 x).
      * exact (NZ _ Half (eq_sym E)).
      * exact (NZ _ (P2 (-1)%Z ltac:(lia)) (eq_sym E)).
    + destruct (normal_le normal_tail_zero x); [injection Special as E; symmetry; exact (Nz E) |].
      destruct (normal_le x (fneg normal_log_overflow)); [| discriminate]. injection Special as E.
      exfalso. exact (NInf E).
Qed.

(** What the screens leave: [x] is nonzero and inside each operation's nonzero range. *)
Lemma screened op x : finite x -> normal_special64 op x = None ->
  B x <> 0 /\
  match op with
  | NormalPdf => Rabs (B x) < B normal_pdf_zero
  | NormalCdf => - B normal_tail_zero < B x
  | NormalCentered => True
  | NormalLogCdf => B x < B normal_tail_zero
  end.
Proof.
  intros Fx Special.
  assert (Nan : is_nan 53 1024 x = false) by (destruct x; try discriminate; reflexivity).
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  assert (Fzero : finite normal_zero) by reflexivity.
  assert (Zero : B normal_zero = 0) by reflexivity.
  unfold normal_special64 in Special. rewrite Nan in Special.
  destruct (normal_eq x normal_zero) eqn:Iszero; [discriminate |].
  split.
  { intros V. rewrite (proj2 (normal_eq_true x normal_zero Fx Fzero)) in Iszero; [discriminate | rewrite Zero; exact V]. }
  destruct op; [| | exact I |].
  - destruct (normal_lt (b64_abs x) (erfcx_pow2 (-33))); [discriminate |].
    destruct (normal_le normal_pdf_zero (b64_abs x)) eqn:H; [discriminate |].
    apply (normal_le_false _ _ (proj1 normal_pdf_zero_ok) Fa) in H. rewrite B_abs in H. exact H.
  - destruct (normal_le normal_cdf_one x); [discriminate |].
    destruct (normal_le x (fneg normal_tail_zero)) eqn:H; [discriminate |].
    assert (Fn : finite (fneg normal_tail_zero))
      by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact (proj1 normal_tail_zero_ok)).
    apply (normal_le_false _ _ Fx Fn) in H. unfold fneg, b64_opp in H. rewrite B2R_Bopp in H. exact H.
  - destruct (normal_le normal_tail_zero x) eqn:H; [discriminate |].
    apply (normal_le_false _ _ (proj1 normal_tail_zero_ok) Fx) in H. exact H.
Qed.

Theorem normal_finite_zero_sign op x s : finite x -> normal_entry64 op x = B754_zero 53 1024 s ->
  match op with
  | NormalPdf | NormalCdf => s = false
  | NormalCentered => s = Bsign 53 1024 x
  | NormalLogCdf => s = true
  end.
Proof.
  intros Fx H. unfold normal_entry64 in H.
  destruct (normal_special64 op x) as [y |] eqn:Special; [exact (zero_of_special op x y s Fx Special H) |].
  destruct (screened op x Fx Special) as [N Range].
  destruct (normal_regular_domain op x Fx Special) as [Domain Pdf].
  assert (Decided : forall y, finite y -> B y = rndF (normal_target op (B x)) ->
    (op = NormalCentered -> bpow radix2 (-450) <= Rabs (B x)) -> y <> B754_zero 53 1024 s).
  { intros y Fy R C. apply not_zero_word. apply (decided_nonzero op x y Fx N Fy R).
    destruct op; try exact Range. apply C. reflexivity. }
  unfold normal_regular64 in H. destruct (normal_first64 op x) as [y |] eqn:First.
  { destruct (first_rounded op x y Fx Pdf First) as [Fy [R C]]. exfalso. exact (Decided y Fy R C H). }
  destruct (normal_fast_dispatch64 op x) as [y |] eqn:Fast.
  { destruct (normal_fast_dispatch_decided op x y Fx Pdf Fast) as [Fy R]. exfalso.
    refine (Decided y Fy R _ H). intros ->. exact (fast_centered_range x y Fx Fast). }
  destruct op.
  - pose proof (accurate_density_sign x Fx Domain) as S. rewrite H in S. exact S.
  - pose proof (accurate_cdf_sign x Fx Domain) as S. rewrite H in S. exact S.
  - exact (proj1 (accurate_fixed_zero x _ s) H).
  - exact (proj2 (accurate_fixed_zero x _ s) H).
Qed.

(** * Every input word *)

Theorem normal_zero_sign op x s : normal_entry64 op x = B754_zero 53 1024 s ->
  match op with
  | NormalPdf | NormalCdf => s = false
  | NormalCentered => s = Bsign 53 1024 x
  | NormalLogCdf => s = true
  end.
Proof.
  intros H. destruct x as [t | t | t p Hp | t m e Hm].
  - exact (normal_finite_zero_sign op (B754_zero 53 1024 t) s eq_refl H).
  - assert (E : normal_entry64 op (B754_infinity 53 1024 t) =
                match op with
                | NormalPdf => normal_zero
                | NormalCdf => if t then normal_zero else erfcx_pow2 0
                | NormalCentered => if t then fneg (erfcx_pow2 (-1)) else erfcx_pow2 (-1)
                | NormalLogCdf => if t then normal_negative_infinity else normal_negative_zero
                end).
    { destruct t; [rewrite normal_entry_negative_infinity | rewrite normal_entry_positive_infinity];
        destruct op; reflexivity. }
    rewrite E in H. clear E. revert H. destruct op, t; vm_compute; intros H; inversion H; reflexivity.
  - rewrite normal_entry_nan in H by reflexivity. discriminate.
  - exact (normal_finite_zero_sign op (B754_finite 53 1024 t m e Hm) s eq_refl H).
Qed.

(** The PDF, CDF and CCDF never return [-0]. *)
Theorem normal_pdf_never_negative_zero x : normal_entry64 NormalPdf x <> B754_zero 53 1024 true.
Proof. intros H. discriminate (normal_zero_sign NormalPdf x true H). Qed.

Theorem normal_cdf_never_negative_zero x : normal_entry64 NormalCdf x <> B754_zero 53 1024 true.
Proof. intros H. discriminate (normal_zero_sign NormalCdf x true H). Qed.

Theorem normal_ccdf_never_negative_zero x : normal_ccdf_entry64 x <> B754_zero 53 1024 true.
Proof. exact (normal_cdf_never_negative_zero _). Qed.

(** A zero centered CDF has the input's sign. *)
Theorem normal_centered_zero_sign x s :
  normal_entry64 NormalCentered x = B754_zero 53 1024 s -> s = Bsign 53 1024 x.
Proof. exact (normal_zero_sign NormalCentered x s). Qed.

(** A zero log-CDF is [-0]. *)
Theorem normal_log_cdf_zero_negative x s :
  normal_entry64 NormalLogCdf x = B754_zero 53 1024 s -> s = true.
Proof. exact (normal_zero_sign NormalLogCdf x s). Qed.

