(** The cdf family's regular lane path (normal_distribution/lanes.rs,
    [candidate] and [regular]): the candidate of each lane, central or outer,
    its guard interval, and the acceptance test.  A lane the test accepts
    holds the scalar entry's word. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingConstant RoundingTest
  LaneModel LaneInt LaneDw.
Require Import StageGappa ErfcxDecision ErfcxProduct NormalComparisons NormalCentered NormalConstants NormalCenterCentral
  NormalCdfCentralFast NormalDensityDecision NormalPublicModel NormalPublicSpecial NormalFastDispatch NormalFastDecision NormalTailFast NormalOuterFast NormalOuterSigned ExpFast
  LaneNormalPdf LaneNormalCenter LaneNormalCentral LaneNormalOuter LaneNormalOuterLane.
Open Scope R_scope.

Section Regular.
Variable fma : bool.

Definition rg_central (x : vec) : vmask := vle (vabs x) (vsplat (erfcx_pow2 (-1))).
Definition rg_xc (x : vec) : vec := vselect (rg_central x) x (vsplat nc_quarter).
Definition rg_cen (x : vec) : dwv := nc_center fma (rg_xc x).
Definition rg_y_cdf (x : vec) : dwv :=
  vsel_dw (rg_central x) (vadd_f64 (rg_cen x) (vsplat c_half)) (oc_cdf fma x).
Definition rg_y_cent (x : vec) : dwv := vsel_dw (rg_central x) (rg_cen x) (oc_cent fma x).

End Regular.

Definition rg_eps (y : dwv) : vec := vmul (vabs (fst y)) (vsplat (erfcx_pow2 (-64))).
Definition rg_low (y : dwv) : vec := vadd (fst y) (vsub (snd y) (rg_eps y)).
Definition rg_high (y : dwv) : vec := vadd (fst y) (vadd (snd y) (rg_eps y)).
Definition rg_decided (y : dwv) : vmask := veq_u (vto_bits (rg_low y)) (vto_bits (rg_high y)).

(** The lane's test is the scalar interval rule. *)
Lemma rg_decided_scalar y i v : rg_decided y i = true -> rg_low y i = v ->
  normal_interval_decide64 (fst y i) (snd y i) (fmul (b64_abs (fst y i)) (erfcx_pow2 (-64))) = Some v.
Proof.
  intros D L.
  assert (G : normal_interval_decide64 (fst y i) (snd y i) (fmul (b64_abs (fst y i)) (erfcx_pow2 (-64))) =
    if Z.eqb (bits_of_b64 (rg_low y i)) (bits_of_b64 (rg_high y i)) then Some (rg_low y i) else None) by reflexivity.
  assert (D' : Z.eqb (bits_of_b64 (rg_low y i)) (bits_of_b64 (rg_high y i)) = true) by exact D.
  rewrite G, D', L. reflexivity.
Qed.

Lemma vsel_dw_at m a b i : dw_at (vsel_dw m a b) i = if m i then dw_at a i else dw_at b i.
Proof. unfold dw_at, vsel_dw, vselect. cbn [fst snd]. destruct (m i); reflexivity. Qed.

Lemma abs_pos_id h : finite h -> 0 < B h -> b64_abs h = h.
Proof.
  intros F P. pose proof (abs_finite' h F) as Fa. pose proof (B_abs h) as Ba.
  apply f64_ext; [rewrite Ba, Rabs_pos_eq; [reflexivity | lra] | rewrite Ba, Rabs_pos_eq by lra; lra].
Qed.

Lemma central_iff x : finite x -> (fle (b64_abs x) (erfcx_pow2 (-1)) = true <-> Rabs (B x) <= /2).
Proof.
  intros F. destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv]. change (bpow radix2 (-1)) with (/2) in Hv.
  pose proof (abs_finite' x F) as Fa. pose proof (B_abs x) as Ba.
  change (fle (b64_abs x) (erfcx_pow2 (-1))) with (normal_le (b64_abs x) (erfcx_pow2 (-1))).
  rewrite (normal_le_true _ _ Fa Fh), Ba, Hv. tauto.
Qed.

Local Opaque fadd fsub fmul fneg b64_abs two_sum64 fast_two_sum64 add_f64_64 bits_of_b64.

Theorem reg_cdf_lane fma x i : finite (x i) -> bpow radix2 (-450) <= Rabs (B (x i)) <= 37 ->
  rg_decided (rg_y_cdf fma x) i = true ->
  normal_entry64 NormalCdf (x i) = rg_low (rg_y_cdf fma x) i.
Proof.
  intros F X D.
  pose proof (rg_decided_scalar _ i _ D eq_refl) as Dec.
  set (y := rg_y_cdf fma x) in *.
  assert (Y : dw_at y i = if rg_central x i then dw_at (vadd_f64 (rg_cen fma x) (vsplat c_half)) i else dw_at (oc_cdf fma x) i)
    by (unfold y, rg_y_cdf; apply vsel_dw_at).
  unfold dw_at in Y.
  destruct (rg_central x i) eqn:Cm.
  - assert (Xc : Rabs (B (x i)) <= /2) by (apply (central_iff _ F); exact Cm).
    assert (Xd : bpow radix2 (-450) <= Rabs (B (x i)) <= /2) by (split; [exact (proj1 X) | exact Xc]).
    assert (Rx : rg_xc x i = x i) by (unfold rg_xc, vselect; rewrite Cm; reflexivity).
    assert (Fr : finite (rg_xc x i)) by (rewrite Rx; exact F).
    assert (Xr : bpow radix2 (-450) <= Rabs (B (rg_xc x i)) <= /2) by (rewrite Rx; exact Xd).
    pose proof (nc_center_lane fma (rg_xc x) i Fr Xr) as CL. rewrite Rx in CL.
    pose proof (vadd_f64_lane (rg_cen fma x) (vsplat c_half) i) as V.
    assert (Yc : (fst y i, snd y i) = normal_cdf_central_fast64 (x i)).
    { rewrite Y, V. unfold normal_cdf_central_fast64.
      destruct (normal_center_central64 (x i)) as [a b] eqn:NC.
      change (rg_cen fma x) with (nc_center fma (rg_xc x)). unfold dw_at in CL.
      pose proof (f_equal fst CL) as C1. pose proof (f_equal snd CL) as C2. cbn [fst snd] in C1, C2.
      rewrite C1, C2. reflexivity. }
    pose proof (normal_cdf_central_fast_ieee (x i) F Xd) as Fast.
    destruct (normal_cdf_central_fast64 (x i)) as [h l] eqn:CF.
    destruct Fast as [Fh [Fl [_ [H _]]]].
    pose proof (f_equal fst Yc) as Y1. pose proof (f_equal snd Yc) as Y2. cbn [fst snd] in Y1, Y2.
    rewrite Y1, Y2 in Dec. rewrite (abs_pos_id h Fh ltac:(lra)) in Dec.
    change (fmul h (erfcx_pow2 (-64))) with (normal_density_guard64 h) in Dec.
    assert (Dec' : (let '(h0, l0) := normal_cdf_central_fast64 (x i) in
      normal_interval_decide64 h0 l0 (normal_density_guard64 h0) = Some (rg_low y i))) by (rewrite CF; exact Dec).
    exact (cdf_central_entry (x i) _ F Xd Dec').
  - assert (Xo : /2 < Rabs (B (x i))).
    { destruct (Rle_lt_dec (Rabs (B (x i))) (/2)) as [H | H]; [| exact H].
      exfalso. pose proof (proj2 (central_iff _ F) H) as H0.
      assert (Cm' : fle (b64_abs (x i)) (erfcx_pow2 (-1)) = false) by exact Cm. rewrite Cm' in H0. discriminate. }
    assert (Xo' : /2 < Rabs (B (x i)) <= 37) by (split; [exact Xo | exact (proj2 X)]).
    destruct (flt (x i) normal_zero) eqn:Ng.
    + assert (Neg : B (x i) < 0) by (apply (proj1 (neg_iff _ F)); exact Ng).
      pose proof (oc_cdf_neg fma x i F Xo' Neg) as L.
      destruct (normal_tail_fast64 (b64_abs (x i))) as [[h l] k] eqn:TF.
      unfold dw_at in L. pose proof (f_equal fst L) as L1. pose proof (f_equal snd L) as L2. cbn [fst snd] in L1, L2.
      pose proof (f_equal fst Y) as Y1. pose proof (f_equal snd Y) as Y2. cbn [fst snd] in Y1, Y2.
      rewrite Y1, L1 in Dec. rewrite Y2, L2 in Dec.
      assert (Dec' : (let '(h0, l0, _) := normal_tail_fast64 (b64_abs (x i)) in
        normal_interval_decide64 h0 l0 (fmul (b64_abs h0) (erfcx_pow2 (-64))) = Some (rg_low y i))) by (rewrite TF; exact Dec).
      exact (cdf_neg_entry (x i) _ F ltac:(rewrite Rabs_left in Xo by lra; lra) ltac:(rewrite Rabs_left in X by lra; lra) Dec').
    + assert (Pos : 0 <= B (x i)).
      { destruct (Rlt_le_dec (B (x i)) 0) as [H | H]; [| exact H]. exfalso.
        pose proof (proj2 (neg_iff _ F) H). rewrite Ng in H0. discriminate. }
      pose proof (oc_cdf_pos fma x i F Xo' Pos) as L.
      destruct (normal_outer_signed_fast64 false (erfcx_pow2 0) (b64_abs (x i))) as [h l] eqn:OS.
      unfold dw_at in L. pose proof (f_equal fst L) as L1. pose proof (f_equal snd L) as L2. cbn [fst snd] in L1, L2.
      pose proof (f_equal fst Y) as Y1. pose proof (f_equal snd Y) as Y2. cbn [fst snd] in Y1, Y2.
      rewrite Y1, L1 in Dec. rewrite Y2, L2 in Dec.
      assert (Dec' : (let '(h0, l0) := normal_outer_signed_fast64 false (erfcx_pow2 0) (b64_abs (x i)) in
        normal_interval_decide64 h0 l0 (fmul (b64_abs h0) (erfcx_pow2 (-64))) = Some (rg_low y i))) by (rewrite OS; exact Dec).
      exact (cdf_pos_entry (x i) _ F ltac:(rewrite Rabs_pos_eq in Xo by lra; lra) ltac:(rewrite Rabs_pos_eq in X by lra; lra) Dec').
Qed.

Theorem reg_cent_lane fma x i : finite (x i) -> normal_special64 NormalCentered (x i) = None ->
  bpow radix2 (-450) <= Rabs (B (x i)) <= 37 ->
  rg_decided (rg_y_cent fma x) i = true ->
  normal_entry64 NormalCentered (x i) = rg_low (rg_y_cent fma x) i.
Proof.
  intros F Sp X D.
  pose proof (rg_decided_scalar _ i _ D eq_refl) as Dec.
  set (y := rg_y_cent fma x) in *.
  assert (Y : dw_at y i = if rg_central x i then dw_at (rg_cen fma x) i else dw_at (oc_cent fma x) i)
    by (unfold y, rg_y_cent; apply vsel_dw_at).
  unfold dw_at in Y.
  destruct (rg_central x i) eqn:Cm.
  - assert (Xc : Rabs (B (x i)) <= /2) by (apply (central_iff _ F); exact Cm).
    assert (Xd : bpow radix2 (-450) <= Rabs (B (x i)) <= /2) by (split; [exact (proj1 X) | exact Xc]).
    assert (Rx : rg_xc x i = x i) by (unfold rg_xc, vselect; rewrite Cm; reflexivity).
    assert (Fr : finite (rg_xc x i)) by (rewrite Rx; exact F).
    assert (Xr : bpow radix2 (-450) <= Rabs (B (rg_xc x i)) <= /2) by (rewrite Rx; exact Xd).
    pose proof (nc_center_lane fma (rg_xc x) i Fr Xr) as CL. rewrite Rx in CL.
    unfold dw_at in CL.
    destruct (normal_center_central64 (x i)) as [h l] eqn:NC.
    pose proof (f_equal fst CL) as C1. pose proof (f_equal snd CL) as C2. cbn [fst snd] in C1, C2.
    pose proof (f_equal fst Y) as Y1. pose proof (f_equal snd Y) as Y2. cbn [fst snd] in Y1, Y2.
    change (rg_cen fma x) with (nc_center fma (rg_xc x)) in Y1, Y2.
    rewrite C1 in Y1. rewrite C2 in Y2. rewrite Y1, Y2 in Dec.
    assert (Dec' : (let '(h0, l0) := normal_center_central64 (x i) in
      normal_interval_decide64 h0 l0 (fmul (b64_abs h0) (erfcx_pow2 (-64))) = Some (rg_low y i))) by (rewrite NC; exact Dec).
    exact (center_central_entry (x i) _ F Sp Xd Dec').
  - assert (Xo : /2 < Rabs (B (x i))).
    { destruct (Rle_lt_dec (Rabs (B (x i))) (/2)) as [H | H]; [| exact H].
      exfalso. pose proof (proj2 (central_iff _ F) H) as H0.
      assert (Cm' : fle (b64_abs (x i)) (erfcx_pow2 (-1)) = false) by exact Cm. rewrite Cm' in H0. discriminate. }
    assert (Xo' : /2 < Rabs (B (x i)) <= 37) by (split; [exact Xo | exact (proj2 X)]).
    destruct (flt (x i) normal_zero) eqn:Ng.
    + assert (Neg : B (x i) < 0) by (apply (proj1 (neg_iff _ F)); exact Ng).
      pose proof (oc_cent_neg fma x i F Xo' Neg) as L.
      destruct (normal_outer_signed_fast64 true (erfcx_pow2 (-1)) (b64_abs (x i))) as [h l] eqn:OS.
      unfold dw_at in L. pose proof (f_equal fst L) as L1. pose proof (f_equal snd L) as L2. cbn [fst snd] in L1, L2.
      pose proof (f_equal fst Y) as Y1. pose proof (f_equal snd Y) as Y2. cbn [fst snd] in Y1, Y2.
      rewrite Y1, L1 in Dec. rewrite Y2, L2 in Dec.
      assert (Dec' : (let '(h0, l0) := normal_outer_signed_fast64 true (erfcx_pow2 (-1)) (b64_abs (x i)) in
        normal_interval_decide64 h0 l0 (fmul (b64_abs h0) (erfcx_pow2 (-64))) = Some (rg_low y i))) by (rewrite OS; exact Dec).
      exact (centered_outer_entry (x i) _ true F Sp (Rlt_le _ _ (proj1 Xo')) (proj2 Xo') (conj (fun _ => Neg) (fun _ => eq_refl)) Dec').
    + assert (Pos : 0 <= B (x i)).
      { destruct (Rlt_le_dec (B (x i)) 0) as [H | H]; [| exact H]. exfalso.
        pose proof (proj2 (neg_iff _ F) H). rewrite Ng in H0. discriminate. }
      pose proof (oc_cent_pos fma x i F Xo' Pos) as L.
      destruct (normal_outer_signed_fast64 false (erfcx_pow2 (-1)) (b64_abs (x i))) as [h l] eqn:OS.
      unfold dw_at in L. pose proof (f_equal fst L) as L1. pose proof (f_equal snd L) as L2. cbn [fst snd] in L1, L2.
      pose proof (f_equal fst Y) as Y1. pose proof (f_equal snd Y) as Y2. cbn [fst snd] in Y1, Y2.
      rewrite Y1, L1 in Dec. rewrite Y2, L2 in Dec.
      assert (Dec' : (let '(h0, l0) := normal_outer_signed_fast64 false (erfcx_pow2 (-1)) (b64_abs (x i)) in
        normal_interval_decide64 h0 l0 (fmul (b64_abs h0) (erfcx_pow2 (-64))) = Some (rg_low y i))) by (rewrite OS; exact Dec).
      exact (centered_outer_entry (x i) _ false F Sp (Rlt_le _ _ (proj1 Xo')) (proj2 Xo')
        (conj (fun H : false = true => False_ind _ (diff_false_true H)) (fun H : B (x i) < 0 => False_ind _ (Rlt_not_le _ _ H Pos))) Dec').
Qed.
