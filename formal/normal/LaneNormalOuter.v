(** The cdf family's outer region on SIMD lanes: a lane that accepts the
    candidate's interval holds the scalar entry's word.  The scalar entry is
    [rndF Z] for a [Z] within [2^-112] of the target ([NormalCdfRn.norm_cdf_rn],
    [LaneNormalRn.centered_regular_rn]); the candidate is within [3*2^-66] of the
    target, and the interval test pins the rounding of every such [Z]. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core Mult_error IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul Binary64Grid IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingConstant RoundingTest Encodings
  LaneModel.
Require Import StageGappa ErfcxDecision NormalComparisons NormalCentered NormalTailAnalytic NormalTailRange NormalFastDecision NormalTailFirst
  NormalTailFast NormalOuterFast NormalOuterFastRange NormalOuterSigned NormalAccurateCentralCdf NormalCdfRn
  NormalFastDispatch NormalPublicModel NormalPublicSpecial LaneNormalRn LaneNormalGuard.
Open Scope R_scope.

Lemma bpow_1001 : bpow radix2 (-1001) = bpow radix2 (-1000) / 2.
Proof.
  assert (E : bpow radix2 (-1000) = bpow radix2 ((-1001) + 1)) by (f_equal; lia).
  rewrite bpow_plus in E. change (bpow radix2 1) with 2 in E. lra.
Qed.

Theorem outer_core y h l v T : finite y ->
  (exists Z, Rabs (Z - T) <= bpow radix2 (-112) * Rabs T /\ B y = rndF Z) ->
  finite h -> finite l -> B h = rndF (B h + B l) ->
  bpow radix2 (-1000) <= Rabs T <= 1 ->
  Rabs ((B h + B l) - T) <= 3 * bpow radix2 (-66) * Rabs T ->
  normal_interval_decide64 h l (fmul (b64_abs h) (erfcx_pow2 (-64))) = Some v -> y = v.
Proof.
  intros Fy [Z [ZE Yv]] Fh Fl Norm [Tlo Thi] Err Dec.
  set (S := B h + B l) in *.
  set (q := bpow radix2 (-66)) in *.
  set (Ta := Rabs T) in *.
  pose proof (bpow_gt_0 radix2 (-66)) as Qpos. fold q in Qpos.
  assert (Qs : q <= /10000000000000000000) by (unfold q; bpow_num; interval with (i_prec 80)).
  assert (B53 : bpow radix2 (-53) <= /1000000000000000) by (bpow_num; interval with (i_prec 80)).
  assert (B112 : bpow radix2 (-112) <= q / 10000000000000) by (unfold q; replace (-112)%Z with (-66 + -46)%Z by lia; rewrite bpow_plus; unfold Rdiv; assert (bpow radix2 (-46) <= /10000000000000) by (bpow_num; interval with (i_prec 80)); pose proof (bpow_gt_0 radix2 (-66)); nra).
  assert (T64 : bpow radix2 (-64) = 4 * q) by (unfold q; replace (-64)%Z with (-66 + 2)%Z by lia; rewrite bpow_plus; change (bpow radix2 2) with 4; ring).
  assert (B75 : bpow radix2 (-1075) <= Ta * /10000000000000000000000).
  { assert (E : bpow radix2 (-1075) = bpow radix2 (-1000) * bpow radix2 (-75)) by (rewrite <- bpow_plus; reflexivity).
    assert (bpow radix2 (-75) <= /10000000000000000000000) by (bpow_num; interval with (i_prec 80)).
    pose proof (bpow_gt_0 radix2 (-1000)) as P. pose proof (bpow_gt_0 radix2 (-75)) as P2. nra. }
  (* the low word *)
  pose proof (rnd_err_any S) as Ra. rewrite <- Norm in Ra.
  assert (Lb : Rabs (B l) <= bpow radix2 (-53) * Rabs S + bpow radix2 (-1075)).
  { replace (B l) with (-(B h - S)) by (unfold S; ring). rewrite Rabs_Ropp. exact Ra. }
  pose proof (Rabs_triang_inv S T) as A1. pose proof (Rabs_triang_inv T S) as A2.
  rewrite (Rabs_minus_sym T S) in A2. fold Ta in A1, A2.
  assert (Sabs1 : Ta * (1 - 3 * q) <= Rabs S) by nra.
  assert (Sabs2 : Rabs S <= Ta * (1 + 3 * q)) by nra.
  pose proof (Rabs_triang_inv (B h) S) as H1. pose proof (Rabs_triang_inv S (B h)) as H2.
  assert (Hdiff : Rabs (B h - S) = Rabs (B l)) by (replace (B h - S) with (-(B l)) by (unfold S; ring); apply Rabs_Ropp).
  assert (Hdiff2 : Rabs (S - B h) = Rabs (B l)) by (replace (S - B h) with (B l) by (unfold S; ring); reflexivity).
  rewrite Hdiff in H1. rewrite Hdiff2 in H2.
  assert (Hlow : Ta * (99 / 100) <= Rabs (B h)) by (pose proof (Rabs_pos S); nra).
  assert (Hhigh : Rabs (B h) <= 2) by (pose proof (Rabs_pos S); nra).
  assert (Hfloor : bpow radix2 (-1001) <= Rabs (B h)).
  { pose proof bpow_1001.
    nra. }
  (* the test's slack *)
  set (eps := (3 * q + bpow radix2 (-112)) * Ta).
  assert (ZS : Rabs (Z - S) <= eps).
  { replace (Z - S) with ((Z - T) + (T - S)) by ring.
    eapply Rle_trans; [apply Rabs_triang |]. rewrite (Rabs_minus_sym T S). unfold eps. nra. }
  assert (EpsB : eps <= 9 / 10 * (Rabs (B h) * bpow radix2 (-64))).
  { rewrite T64. unfold eps. pose proof (Rabs_pos S). nra. }
  destruct (guard_decide h l v Z eps Fh Fl Norm (conj Hfloor Hhigh) ZS EpsB Dec) as [Fv Bv].
  assert (Zlow : bpow radix2 (-1001) <= Rabs Z).
  { pose proof bpow_1001.
    pose proof (Rabs_triang_inv S Z) as Hz. rewrite Rabs_minus_sym in Hz. unfold eps in ZS. pose proof (Rabs_pos S). nra. }
  assert (Vne : B v <> 0).
  { rewrite Bv. intro Z0.
    assert (bpow radix2 (-1001) <= Rabs (rndF Z)).
    { apply abs_round_ge_generic; [exact _ | exact _ | | exact Zlow].
      apply generic_format_bpow; unfold FLT_exp, emin, prec; lia. }
    rewrite Z0, Rabs_R0 in H. pose proof (bpow_gt_0 radix2 (-1001)). lra. }
  apply f64_ext; [rewrite Yv, Bv; reflexivity | rewrite Yv; rewrite <- Bv; exact Vne].
Qed.

Lemma abs_finite x : finite x -> finite (b64_abs x).
Proof. unfold b64_abs; destruct x; exact (fun F => F). Qed.

Lemma abs_val x : B (b64_abs x) = Rabs (B x).
Proof. apply B_abs. Qed.

(** [cdf] on the negative outer region. *)
Theorem cdf_neg_entry x v : finite x -> /2 <= - B x -> - B x <= 37 ->
  (let '(h, l, _) := normal_tail_fast64 (b64_abs x) in
   normal_interval_decide64 h l (fmul (b64_abs h) (erfcx_pow2 (-64))) = Some v) ->
  normal_entry64 NormalCdf x = v.
Proof.
  intros Fx Xlo Xhi Dec.
  pose proof (norm_cdf_rn x Fx) as [Fy [Z [ZE Yv]]].
  pose proof (abs_finite x Fx) as Fa. pose proof (abs_val x) as Ba.
  assert (Aeq : B (b64_abs x) = - B x) by (rewrite Ba, Rabs_left; [reflexivity | lra]).
  assert (Dom : /2 <= B (b64_abs x) <= 37) by (rewrite Aeq; lra).
  pose proof (normal_tail_fast_ieee (b64_abs x) Fa Dom) as Tf.
  destruct (normal_tail_fast64 (b64_abs x)) as [[h l] k].
  destruct Tf as [Fh [Fl [_ [Norm [_ [_ [_ Err]]]]]]].
  assert (Tcdf : normal_cdf (B x) = normal_tail (B (b64_abs x))).
  { rewrite Aeq. unfold normal_cdf. rewrite normal_tail_negative_cdf. replace (- - B x) with (B x) by ring. reflexivity. }
  pose proof (normal_tail_lower _ Dom) as Tlow. pose proof (normal_tail_outer_range _ (proj1 Dom)) as Tr.
  rewrite Tcdf in ZE.
  apply (outer_core (normal_entry64 NormalCdf x) h l v (normal_tail (B (b64_abs x))) Fy);
    [exists Z; split; [exact ZE | exact Yv] | exact Fh | exact Fl | exact Norm | | | exact Dec].
  - rewrite Rabs_pos_eq by lra. split; lra.
  - rewrite (Rabs_pos_eq (normal_tail (B (b64_abs x)))) by lra. assert (bpow radix2 (-67) <= bpow radix2 (-66)) by (apply bpow_le; lia).
    assert (3 * bpow radix2 (-67) * normal_tail (B (b64_abs x)) <= 3 * bpow radix2 (-66) * normal_tail (B (b64_abs x))) by nra.
    eapply Rle_trans; [exact Err | exact H0].
Qed.

(** [cdf] on the positive outer region. *)
Theorem cdf_pos_entry x v : finite x -> /2 <= B x -> B x <= 37 ->
  (let '(h, l) := normal_outer_signed_fast64 false (erfcx_pow2 0) (b64_abs x) in
   normal_interval_decide64 h l (fmul (b64_abs h) (erfcx_pow2 (-64))) = Some v) ->
  normal_entry64 NormalCdf x = v.
Proof.
  intros Fx Xlo Xhi Dec.
  pose proof (norm_cdf_rn x Fx) as [Fy [Z [ZE Yv]]].
  pose proof (abs_finite x Fx) as Fa. pose proof (abs_val x) as Ba.
  assert (Aeq : B (b64_abs x) = B x) by (rewrite Ba, Rabs_pos_eq; [reflexivity | lra]).
  assert (Dom : /2 <= B (b64_abs x) <= 37) by (rewrite Aeq; lra).
  destruct (erfcx_pow2_ok 0 ltac:(lia)) as [Fc Cv]. change (bpow radix2 0) with 1 in Cv.
  pose proof (normal_outer_signed_ieee false (erfcx_pow2 0) (b64_abs x) Fc ltac:(rewrite Cv; lra) Fa Dom) as Os.
  destruct (normal_outer_signed_fast64 false (erfcx_pow2 0) (b64_abs x)) as [h l].
  destruct Os as [Fh [Fl [Norm [_ [_ [Tr Err]]]]]].
  unfold normal_outer_signed_target in Tr, Err. cbv iota in Tr, Err. rewrite Cv, Aeq in Tr, Err.
  assert (Tcdf : normal_cdf (B x) = 1 - normal_tail (B x)).
  { unfold normal_cdf. rewrite normal_tail_complement. lra. }
  rewrite Tcdf in ZE.
  apply (outer_core (normal_entry64 NormalCdf x) h l v (1 - normal_tail (B x)) Fy);
    [exists Z; split; [exact ZE | exact Yv] | exact Fh | exact Fl | exact Norm | | exact Err | exact Dec].
  destruct Tr as [T1 T2]. split; [| exact T2].
  assert (H4 : bpow radix2 (-1000) <= bpow radix2 (-4)) by (apply bpow_le; lia).
  change (bpow radix2 (-4)) with (/16) in H4. lra.
Qed.

(** [centered] on the outer region, positive and negative. *)
Theorem centered_outer_entry x v negative : finite x -> normal_special64 NormalCentered x = None ->
  /2 <= Rabs (B x) -> Rabs (B x) <= 37 -> (negative = true <-> B x < 0) ->
  (let '(h, l) := normal_outer_signed_fast64 negative (erfcx_pow2 (-1)) (b64_abs x) in
   normal_interval_decide64 h l (fmul (b64_abs h) (erfcx_pow2 (-64))) = Some v) ->
  normal_entry64 NormalCentered x = v.
Proof.
  intros Fx Sp Xlo Xhi Neg Dec.
  assert (Tiny : bpow radix2 (-450) <= Rabs (B x)).
  { assert (bpow radix2 (-450) <= bpow radix2 (-1)) by (apply bpow_le; lia). change (bpow radix2 (-1)) with (/2) in H. lra. }
  pose proof (centered_regular_rn x Fx Sp Tiny) as [Fy [Z [ZE Yv]]].
  pose proof (abs_finite x Fx) as Fa. pose proof (abs_val x) as Ba.
  assert (Dom : /2 <= B (b64_abs x) <= 37) by (rewrite Ba; lra).
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fc Cv]. change (bpow radix2 (-1)) with (/2) in Cv.
  pose proof (normal_outer_signed_ieee negative (erfcx_pow2 (-1)) (b64_abs x) Fc ltac:(rewrite Cv; lra) Fa Dom) as Os.
  destruct (normal_outer_signed_fast64 negative (erfcx_pow2 (-1)) (b64_abs x)) as [h l].
  destruct Os as [Fh [Fl [Norm [_ [_ [Tr Err]]]]]].
  assert (Tc : normal_center (B x) = normal_outer_signed_target negative (erfcx_pow2 (-1)) (b64_abs x)).
  { unfold normal_outer_signed_target. rewrite Cv, Ba.
    pose proof (normal_tail_complement (Rabs (B x))) as TC.
    destruct negative.
    - assert (Nx : B x < 0) by (apply Neg; reflexivity).
      rewrite Rabs_left by lra.
      replace (B x) with (- - B x) at 1 by ring. rewrite normal_center_odd.
      rewrite Rabs_left in TC by lra. lra.
    - assert (Px : 0 <= B x) by (destruct (Rlt_le_dec (B x) 0) as [H | H]; [exfalso; apply Neg in H; discriminate | exact H]).
      rewrite Rabs_pos_eq in TC |- * by lra. lra. }
  rewrite Tc in ZE.
  apply (outer_core (normal_entry64 NormalCentered x) h l v (normal_outer_signed_target negative (erfcx_pow2 (-1)) (b64_abs x)) Fy);
    [exists Z; split; [exact ZE | exact Yv] | exact Fh | exact Fl | exact Norm | | exact Err | exact Dec].
  destruct Tr as [T1 T2]. split; [| exact T2].
  assert (H4 : bpow radix2 (-1000) <= bpow radix2 (-4)) by (apply bpow_le; lia).
  change (bpow radix2 (-4)) with (/16) in H4. lra.
Qed.
