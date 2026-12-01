(** [norm_cdf]'s contract in the form a caller's rounding analysis needs: on every finite
    input the returned value is the rounding of a [Z] within [2^-112] relatively of
    [Phi]. [NormalPublicEntry.normal_public_contract] states the weaker
    [Phi (1 + d) + a]; this keeps the single final rounding of each path. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add RoundingGaps RoundingTest Encodings.
From Q Require Import Q256 Q256Real.
Require Import StageGappa ErfcxDecision ErfcxRounding ErfcxAccurateInputs
  Ln1pLemmas NormalCentered NormalAccurateDensity NormalAccurateCentralCdf NormalAccurateTailFull NormalAccurateOuter
  NormalConstants NormalTailAnalytic NormalTailSaturation NormalTailThresholdConstants
  NormalComparisons NormalFastDispatch NormalDensityFirst NormalTailFirst NormalCenterFirst
  NormalPublicModel NormalPublicBounds NormalPublicScreens NormalPublicAccurate NormalPublicDomain.
Open Scope R_scope.
Local Opaque normal_lt normal_le normal_eq erfcx_pow2 normal_cdf_one normal_tail_zero
  normal_fast_dispatch64 normal_center_first64 normal_tail_first64.

Definition cdf_rn (x y : f64) : Prop :=
  finite y /\ exists Z, Rabs (Z - normal_cdf (B x)) <= bpow radix2 (-112) * Rabs (normal_cdf (B x))
                        /\ B y = rndF Z.

Lemma cdf_exact x y : finite y -> B y = rndF (normal_cdf (B x)) -> cdf_rn x y.
Proof.
  intros F V. split; [exact F |]. exists (normal_cdf (B x)). split; [| exact V].
  rewrite Rminus_diag_eq by reflexivity. rewrite Rabs_R0.
  apply Rmult_le_pos; [apply bpow_ge_0 | apply Rabs_pos].
Qed.

(** A final conversion of a [Q256] value with relative error [2^-112] against [Phi]. *)
Lemma cdf_q x q k : valid q -> (k <= -112)%Z ->
  (exists e, Rabs e <= bpow radix2 k /\ qval q = normal_cdf (B x) * (1 + e)) ->
  Rabs (normal_cdf (B x)) <= 1 -> cdf_rn x (Q256.to_f64 q).
Proof.
  intros Q K [e [E V]] R.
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
  rewrite V. replace (normal_cdf (B x) * (1 + e) - normal_cdf (B x)) with (e * normal_cdf (B x)) by ring.
  rewrite Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos | exact Eb].
Qed.

Lemma cdf_unit v : Rabs (normal_cdf v) <= 1.
Proof.
  destruct (Rtotal_order v 0) as [H | [H | H]].
  - pose proof (normal_tail_range (Rabs v) ltac:(rewrite Rabs_left1; lra)) as T. rewrite normal_negative_cdf in T by lra.
    rewrite Rabs_pos_eq; lra.
  - rewrite H, normal_cdf_zero. rewrite Rabs_pos_eq; lra.
  - pose proof (normal_tail_range v H) as T. rewrite <- normal_positive_cdf. rewrite Rabs_pos_eq; lra.
Qed.

Theorem norm_cdf_rn x : finite x -> cdf_rn x (normal_entry64 NormalCdf x).
Proof.
  intros Fx.
  assert (Nan : is_nan 53 1024 x = false) by (destruct x; try discriminate; reflexivity).
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  assert (Nf : forall w, finite w -> finite (fneg w)) by (intros w Fw; unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fw).
  assert (Nb : forall w, B (fneg w) = - B w) by (intros; apply B2R_Bopp).
  assert (Fzero : finite normal_zero) by reflexivity.
  assert (Zero : B normal_zero = 0) by reflexivity.
  unfold normal_entry64. destruct (normal_special64 NormalCdf x) as [y |] eqn:Special.
  - (* the screens: each returns the rounding of [Phi] itself *)
    unfold normal_special64 in Special. rewrite Nan in Special.
    destruct (normal_eq x normal_zero) eqn:Iszero.
    + injection Special as <-. apply normal_eq_true in Iszero; try assumption. rewrite Zero in Iszero.
      destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [F Half]. apply cdf_exact; [exact F |].
      rewrite Iszero, normal_cdf_zero. change (/ 2) with (bpow radix2 (-1)). rewrite <- Half.
      symmetry. apply round_generic; [apply valid_rnd_N | apply B_fmt].
    + destruct (normal_le normal_cdf_one x) eqn:High.
      * injection Special as <-.
        apply (proj1 (normal_le_true normal_cdf_one x (proj1 normal_cdf_one_ok) Fx)) in High.
        destruct normal_cdf_one_ok as [_ Value].
        assert (Positive : 0 < B x) by (rewrite Value in High; lra).
        pose proof (normal_cdf_one_midpoint x Fx Positive) as [Upper _]. specialize (Upper High).
        pose proof (normal_tail_range (B x) Positive) as Tail.
        destruct (erfcx_pow2_ok 0 ltac:(lia)) as [F One]. apply cdf_exact; [exact F |].
        rewrite One. replace (normal_cdf (B x)) with (1 - normal_tail (B x)) by apply normal_positive_cdf.
        symmetry. apply normal_round_power_close; [lia |].
        change (bpow radix2 0) with 1. change (0 - 54)%Z with (-54)%Z.
        replace (1 - normal_tail (B x) - 1) with (- normal_tail (B x)) by ring.
        rewrite Rabs_Ropp, Rabs_pos_eq by lra. exact Upper.
      * destruct (normal_le x (fneg normal_tail_zero)) eqn:Low; [| discriminate].
        injection Special as <-.
        apply (proj1 (normal_le_true x (fneg normal_tail_zero) Fx (Nf normal_tail_zero (proj1 normal_tail_zero_ok)))) in Low.
        rewrite Nb in Low. destruct normal_tail_zero_ok as [_ Value].
        assert (Negative : B x < 0) by (rewrite Value in Low; lra).
        pose proof (normal_tail_zero_midpoint (b64_abs x) Fa ltac:(rewrite B_abs, Rabs_left1; lra)) as [Upper _].
        specialize (Upper ltac:(rewrite B_abs, Rabs_left1; lra)).
        pose proof (normal_tail_range (Rabs (B x)) ltac:(rewrite Rabs_left1; lra)) as Tail.
        rewrite B_abs, normal_negative_cdf in Upper by lra. rewrite normal_negative_cdf in Tail by lra.
        apply cdf_exact; [reflexivity |]. change (0 = rndF (normal_cdf (B x))).
        symmetry. apply normal_zero_round. rewrite Rabs_pos_eq; lra.
  - destruct (normal_regular_domain NormalCdf x Fx Special) as [Domain _].
    unfold normal_regular64. destruct (normal_first64 NormalCdf x) as [y |] eqn:First.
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
        destruct (normal_center_first_ok NormalCdf x y Fx ltac:(split; lra) First) as [F Rounded].
        apply cdf_exact; assumption.
      - apply (normal_le_false _ _ Fa Fh) in Low.
        rewrite B_abs, Bh in Low. change (bpow radix2 (-1)) with (/ 2) in Low.
        destruct (normal_tail_first_ok NormalCdf x y Fx ltac:(split; lra) First) as [F Rounded].
        apply cdf_exact; assumption. }
    destruct (normal_fast_dispatch64 NormalCdf x) as [y |] eqn:Fast.
    { destruct (normal_regular_domain NormalCdf x Fx Special) as [_ Pdf].
      destruct (normal_fast_dispatch_decided NormalCdf x y Fx Pdf Fast) as [F Rounded].
      apply cdf_exact; assumption. }
    (* the accurate path *)
    unfold normal_accurate64, normal_fix_zero64, normal_accurate_value64.
    destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fhalf Half]. change (bpow radix2 (-1)) with (/ 2) in Half.
    cbn [normal_accurate_domain] in Domain.
    destruct (normal_le (b64_abs x) (erfcx_pow2 (-1))) eqn:Central.
    + apply normal_le_true in Central; try assumption. rewrite B_abs, Half in Central.
      destruct (normal_q_central_cdf_error x Fx Central) as [Q Err].
      apply (cdf_q x _ (-246) Q ltac:(lia) Err (cdf_unit _)).
    + apply normal_le_false in Central; try assumption. rewrite B_abs, Half in Central.
      destruct (normal_lt x normal_zero) eqn:Negative.
      * apply normal_lt_true in Negative; try assumption. rewrite Zero in Negative.
        destruct (normal_q_tail_error (b64_abs x) Fa ltac:(rewrite B_abs; split; lra)) as [Q Err].
        rewrite B_abs, normal_negative_cdf in Err by lra.
        apply (cdf_q x _ (-115) Q ltac:(lia) Err (cdf_unit _)).
      * apply normal_lt_false in Negative; try assumption. rewrite Zero in Negative.
        destruct (normal_q_outer_cdf_error (b64_abs x) Fa ltac:(rewrite B_abs; split; lra)) as [Q Err].
        rewrite B_abs, Rabs_pos_eq, normal_positive_cdf in Err by lra.
        apply (cdf_q x _ (-112) Q ltac:(lia) Err (cdf_unit _)).
Qed.
