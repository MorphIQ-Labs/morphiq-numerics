(** The scalar centered entry as a rounding of a value close to the target, as
    [NormalCdfRn.norm_cdf_rn] states for the cdf: on every regular argument the
    word is [rndF Z] for some [Z] within [2^-112] of [normal_center x], whichever
    stage returns it.  A lane that pins the rounding of every such [Z] holds this word. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add RoundingGaps RoundingTest Encodings.
From Q Require Import Q256 Q256Real.
Require Import StageGappa ErfcxDecision ErfcxRounding ErfcxAccurateInputs ErfcxAccurateTerms ErfcxAccurateSquare
  Ln1pLemmas NormalCentered NormalAccurateDensity NormalAccurateCenter NormalAccurateCentralCdf NormalAccurateTailFull NormalAccurateOuter
  NormalConstants NormalTailAnalytic NormalTailSaturation NormalTailThresholdConstants
  NormalComparisons NormalFastDispatch NormalDensityFirst NormalTailFirst NormalCenterFirst
  NormalPublicModel NormalPublicBounds NormalPublicScreens NormalPublicAccurate NormalPublicDomain NormalPublicSpecial
  NormalCdfRn.
Open Scope R_scope.
Local Opaque normal_lt normal_le normal_eq erfcx_pow2 normal_cdf_one normal_tail_zero
  normal_fast_dispatch64 normal_center_first64 normal_tail_first64.

Definition centered_rn (x y : f64) : Prop :=
  finite y /\ exists Z, Rabs (Z - normal_center (B x)) <= bpow radix2 (-112) * Rabs (normal_center (B x))
                        /\ B y = rndF Z.

Lemma centered_exact x y : finite y -> B y = rndF (normal_center (B x)) -> centered_rn x y.
Proof.
  intros F V. split; [exact F |]. exists (normal_center (B x)). split; [| exact V].
  rewrite Rminus_diag_eq by reflexivity. rewrite Rabs_R0.
  apply Rmult_le_pos; [apply bpow_ge_0 | apply Rabs_pos].
Qed.

(** A final conversion of a [Q256] value with a relative error of at most [2^-112]. *)
Lemma center_q q f k : valid q -> (k <= -112)%Z -> Rabs f <= 1 ->
  (exists e, Rabs e <= bpow radix2 k /\ qval q = f * (1 + e)) ->
  finite (Q256.to_f64 q) /\ exists Z, Rabs (Z - f) <= bpow radix2 (-112) * Rabs f /\ B (Q256.to_f64 q) = rndF Z.
Proof.
  intros Q K R [e [E V]].
  assert (Eb : Rabs e <= bpow radix2 (-112)) by (eapply Rle_trans; [exact E | apply bpow_le; exact K]).
  assert (E1 : bpow radix2 (-112) <= 1) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
  assert (Q2 : Rabs (qval q) <= 2).
  { rewrite V, Rabs_mult. replace 2 with (1 * 2) by ring. apply Rmult_le_compat; try apply Rabs_pos; [exact R |].
    eapply Rle_trans; [apply Rabs_triang |]. rewrite Rabs_R1. lra. }
  assert (Fin : Rabs (rndF (qval q)) < bpow radix2 1024).
  { apply Rle_lt_trans with (bpow radix2 1); [| apply bpow_lt; lia].
    apply abs_round_le_generic; [exact _ | exact _ | apply fmt_pow; lia | change (bpow radix2 1) with 2; exact Q2]. }
  destruct (q_to_float_round q Q Fin) as [F Round].
  split; [exact F |]. exists (qval q). split; [| exact Round].
  rewrite V. replace (f * (1 + e) - f) with (e * f) by ring.
  rewrite Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos | exact Eb].
Qed.

Theorem centered_regular_rn x : finite x -> normal_special64 NormalCentered x = None ->
  bpow radix2 (-450) <= Rabs (B x) -> centered_rn x (normal_entry64 NormalCentered x).
Proof.
  intros Fx Special Tiny.
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  assert (Nf : forall w, finite w -> finite (fneg w)) by (intros w Fw; unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fw).
  assert (Nb : forall w, B (fneg w) = - B w) by (intros; apply B2R_Bopp).
  assert (Fzero : finite normal_zero) by reflexivity.
  assert (Zero : B normal_zero = 0) by reflexivity.
  unfold normal_entry64. rewrite Special.
  destruct (normal_regular_domain NormalCentered x Fx Special) as [Domain _].
  unfold normal_regular64. destruct (normal_first64 NormalCentered x) as [y |] eqn:First.
  { unfold normal_first64 in First.
    destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Bh].
    destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Bs].
    assert (F36 : finite normal_thirty_six) by (exact (bits_finite 4630263366890291200 false 5066549580791808 (-47) eq_refl)).
    assert (B36 : B normal_thirty_six = 36) by (change (5066549580791808 * bpow radix2 (-47) = 36); bpow_num; field).
    destruct (normal_lt normal_thirty_six (b64_abs x)) eqn:High; [discriminate |].
    apply (normal_lt_false _ _ F36 Fa) in High. rewrite B_abs, B36 in High.
    destruct (normal_le (b64_abs x) (erfcx_pow2 (-1))) eqn:Low.
    - destruct (normal_lt (b64_abs x) (erfcx_pow2 (-33))) eqn:Small; [discriminate |].
      apply (normal_le_true _ _ Fa Fh) in Low. apply (normal_lt_false _ _ Fa Fs) in Small.
      rewrite B_abs, Bh in Low. rewrite B_abs, Bs in Small. change (bpow radix2 (-1)) with (/ 2) in Low.
      destruct (normal_center_first_ok NormalCentered x y Fx ltac:(split; lra) First) as [F Rounded].
      apply centered_exact; assumption.
    - apply (normal_le_false _ _ Fa Fh) in Low.
      rewrite B_abs, Bh in Low. change (bpow radix2 (-1)) with (/ 2) in Low.
      destruct (normal_tail_first_ok NormalCentered x y Fx ltac:(split; lra) First) as [F Rounded].
      apply centered_exact; assumption. }
  destruct (normal_fast_dispatch64 NormalCentered x) as [y |] eqn:Fast.
  { destruct (normal_regular_domain NormalCentered x Fx Special) as [_ Pdf].
    destruct (normal_fast_dispatch_decided NormalCentered x y Fx Pdf Fast) as [F Rounded].
    apply centered_exact; assumption. }
  (* the accurate path *)
  unfold normal_accurate64, normal_accurate_value64.
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fhalf Half]. change (bpow radix2 (-1)) with (/ 2) in Half.
  cbn [normal_accurate_domain] in Domain.
  assert (Wrap : forall q, finite (Q256.to_f64 q) -> forall Z, B (Q256.to_f64 q) = rndF Z ->
    centered_rn x (Q256.to_f64 q) -> centered_rn x (normal_fix_zero64 NormalCentered x (Q256.to_f64 q))).
  { intros q Fq Z BZ [_ [Z' [ZE' ZV']]]. unfold normal_fix_zero64.
    destruct (normal_eq (Q256.to_f64 q) normal_zero) eqn:Eq.
    - apply (normal_eq_true _ _ Fq Fzero) in Eq. rewrite Zero in Eq.
      split; [unfold normal_signed_zero; destruct (Bsign 53 1024 x); reflexivity |].
      exists Z'. split; [exact ZE' |]. rewrite <- ZV', Eq.
      unfold normal_signed_zero; destruct (Bsign 53 1024 x); reflexivity.
    - split; [exact Fq |]. exists Z'. split; [exact ZE' | exact ZV']. }
  destruct (normal_le (b64_abs x) (erfcx_pow2 (-1))) eqn:Central.
  + apply normal_le_true in Central; try assumption. rewrite B_abs, Half in Central.
    destruct (normal_q_center_error x Fx Central) as [Q [e Err]].
    destruct (center_q _ (normal_center (B x)) (-247)%Z Q ltac:(lia)
      ltac:(pose proof (normal_center_range (B x) Central); lra) (ex_intro _ e Err)) as [Fq [Z [ZE ZV]]].
    exact (Wrap _ Fq Z ZV (conj Fq (ex_intro _ Z (conj ZE ZV)))).
  + apply normal_le_false in Central; try assumption. rewrite B_abs, Half in Central.
    pose proof (normal_input_sign x Fx) as Sign.
    destruct (normal_q_outer_center_error (b64_abs x) Fa ltac:(rewrite B_abs; split; lra)) as [Q [e Err]].
    rewrite B_abs in Err.
    assert (Tail : 0 < normal_tail (Rabs (B x)) <= /2) by (apply normal_tail_range; lra).
    assert (Cabs : Rabs (normal_center (Rabs (B x))) <= 1).
    { rewrite normal_tail_complement in Tail. rewrite <- (normal_tail_complement (Rabs (B x))) in *.
      pose proof (normal_tail_complement (Rabs (B x))) as TC.
      assert (Pos : 0 <= normal_center (Rabs (B x)) <= /2) by lra.
      rewrite Rabs_pos_eq by lra. lra. }
    destruct (Bsign 53 1024 x) eqn:Negative.
    * destruct (neg_any _ Q) as [N Nvalue].
      assert (Cx : normal_center (B x) = - normal_center (Rabs (B x))).
      { rewrite Rabs_left1 by lra. rewrite normal_center_odd. ring. }
      assert (Ev : qval (neg_q (normal_q_outer_complement q_half (b64_abs x))) = normal_center (B x) * (1 + e))
        by (rewrite Nvalue, Cx, (proj2 Err); ring).
      assert (Fb : Rabs (normal_center (B x)) <= 1) by (rewrite Cx, Rabs_Ropp; exact Cabs).
      destruct (center_q _ (normal_center (B x)) (-112)%Z N ltac:(lia) Fb
        (ex_intro _ e (conj (proj1 Err) Ev))) as [Fq [Z [ZE ZV]]].
      exact (Wrap _ Fq Z ZV (conj Fq (ex_intro _ Z (conj ZE ZV)))).
    * assert (Cx : normal_center (B x) = normal_center (Rabs (B x))) by (rewrite Rabs_pos_eq by lra; reflexivity).
      assert (Ev : qval (normal_q_outer_complement q_half (b64_abs x)) = normal_center (B x) * (1 + e))
        by (rewrite Cx; exact (proj2 Err)).
      assert (Fb : Rabs (normal_center (B x)) <= 1) by (rewrite Cx; exact Cabs).
      destruct (center_q _ (normal_center (B x)) (-112)%Z Q ltac:(lia) Fb
        (ex_intro _ e (conj (proj1 Err) Ev))) as [Fq [Z [ZE ZV]]].
      exact (Wrap _ Fq Z ZV (conj Fq (ex_intro _ Z (conj ZE ZV)))).
Qed.
