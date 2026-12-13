(** The cdf family's lane kernels (normal_distribution/lanes.rs,
    [Normal<OP>::lanes] and [regular]) for [cdf], its complement and [centered]:
    each lane is the scalar entry's word.  This file holds the regular path;
    the shortcuts and the finite tail follow. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings RoundingTest LaneModel LaneInt LaneDw LaneTwoProd SignBits.
Require Import StageGappa ErfcxDecision NormalConstants NormalTailThresholdConstants NormalComparisons NormalFastDispatch NormalPublicModel NormalPublicSpecial
  LaneNormalEntry LaneNormalPdf LaneNormalCenter LaneNormalCentral LaneNormalOuter LaneNormalOuterLane LaneNormalRegular LaneNormalFirst LaneNormalPdfTop.
Open Scope R_scope.

Section CdfRegular.
Variable fma : bool.
Variable W : nat.
Variable two : bool.          (* the lane count is two *)
Variable op : normal_operation.      (* NormalCdf or NormalCentered *)
Variable kv : vec.            (* the scalar argument of each lane *)

Definition cr_active (i : nat) : bool :=
  match normal_special64 op (kv i) with
  | None => normal_le (erfcx_pow2 (-450)) (b64_abs (kv i)) && normal_le (b64_abs (kv i)) normal_thirty_seven
  | Some _ => false
  end.

Definition cr_x : vec := fun i => if cr_active i then kv i else quarter.
Definition cr_y : dwv := match op with NormalCentered => rg_y_cent fma cr_x | _ => rg_y_cdf fma cr_x end.
Definition cr_count : nat := List.length (List.filter cr_active (List.seq 0 W)).
Definition cr_central : nat := List.length (List.filter (fun i => cr_active i && fle (b64_abs (kv i)) (erfcx_pow2 (-1)))%bool (List.seq 0 W)).
Definition cr_split : bool := (two && negb (Nat.eqb cr_central 0) && negb (Nat.eqb cr_central cr_count))%bool.

Definition cr_out (i : nat) : f64 :=
  if (Nat.leb cr_count 1 || cr_split)%bool then normal_entry64 op (kv i)
  else if cr_active i && rg_decided cr_y i then rg_low cr_y i
  else normal_entry64 op (kv i).

End CdfRegular.

Lemma cr_active_facts op kv i : cr_active op kv i = true ->
  normal_special64 op (kv i) = None /\ finite (kv i) /\ bpow radix2 (-450) <= Rabs (B (kv i)) <= 37.
Proof.
  intros A. unfold cr_active in A.
  destruct (normal_special64 op (kv i)) as [v|] eqn:Sp; [discriminate|].
  apply andb_true_iff in A as [A1 A2].
  pose proof (normal_special_none_finite _ _ Sp) as F.
  assert (Fa : finite (b64_abs (kv i))) by (unfold b64_abs; destruct (kv i); exact F).
  destruct (erfcx_pow2_ok (-450) ltac:(lia)) as [Ft Tv]. destruct normal_thirty_seven_ok as [F37 B37].
  apply (normal_le_true _ _ Ft Fa) in A1. apply (normal_le_true _ _ Fa F37) in A2.
  rewrite Tv, B_abs in A1. rewrite B_abs, B37 in A2.
  repeat split; assumption.
Qed.

Theorem cr_out_ok fma W two op kv i : (op = NormalCdf \/ op = NormalCentered) ->
  cr_out fma W two op kv i = normal_entry64 op (kv i).
Proof.
  intros Op. unfold cr_out.
  destruct (Nat.leb (cr_count W op kv) 1 || cr_split W two op kv)%bool; [reflexivity|].
  destruct (cr_active op kv i) eqn:Act; [|reflexivity].
  destruct (rg_decided (cr_y fma op kv) i) eqn:Dec; [|reflexivity].
  cbn [andb].
  destruct (cr_active_facts op kv i Act) as [Sp [F X]].
  assert (Rx : cr_x op kv i = kv i) by (unfold cr_x; rewrite Act; reflexivity).
  destruct Op as [-> | ->].
  - unfold cr_y in Dec |- *. cbn in Dec |- *.
    pose proof (reg_cdf_lane fma (cr_x NormalCdf kv) i ltac:(rewrite Rx; exact F) ltac:(rewrite Rx; exact X) Dec) as R.
    rewrite Rx in R. symmetry. exact R.
  - unfold cr_y in Dec |- *. cbn in Dec |- *.
    pose proof (reg_cent_lane fma (cr_x NormalCentered kv) i ltac:(rewrite Rx; exact F) ltac:(rewrite Rx; exact Sp) ltac:(rewrite Rx; exact X) Dec) as R.
    rewrite Rx in R. symmetry. exact R.
Qed.

(** The centered saturation: the half with the sign of [x], by the sign bit. *)
Definition half_bits : Z := 4602678819172646912.

Lemma half_bits_pow2 : b64_of_bits half_bits = erfcx_pow2 (-1).
Proof. vm_compute. reflexivity. Qed.

Lemma half_sign (neg : bool) :
  b64_of_bits (Z.lor half_bits (if neg then 2 ^ 63 else 0)%Z) = if neg then fneg (erfcx_pow2 (-1)) else erfcx_pow2 (-1).
Proof.
  destruct neg; [| rewrite Z.lor_0_r; apply half_bits_pow2].
  assert (Hh : (0 <= half_bits < 2 ^ 63)%Z) by (unfold half_bits; lia).
  rewrite (lor_sign half_bits Hh).
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv2].
  assert (Fhb : finite (b64_of_bits half_bits)) by (rewrite half_bits_pow2; exact Fh).
  destruct (bits_sign half_bits Hh) as [_ BS]. destruct (BS Fhb) as [BN _].
  apply f64_ext.
  - rewrite BN, half_bits_pow2. unfold fneg, b64_opp. rewrite B2R_Bopp. reflexivity.
  - rewrite BN, half_bits_pow2, Hv2. pose proof (bpow_gt_0 radix2 (-1)). lra.
Qed.

Lemma sat_half x : normal_le normal_centered_half (b64_abs x) = true ->
  b64_of_bits (Z.lor half_bits (Z.land (bits_of_b64 x) (2 ^ 63))) = normal_signed_half x.
Proof.
  intros H. destruct normal_centered_half_ok as [Fo Ov].
  destruct x as [s|s|s pl Hp|s m e Hm].
  - vm_compute in H. discriminate.
  - assert (L : Z.land (bits_of_b64 (B754_infinity 53 1024 s)) (2 ^ 63) = (if s then 2 ^ 63 else 0)%Z) by (destruct s; vm_compute; reflexivity).
    rewrite L, half_sign. unfold normal_signed_half. destruct s; reflexivity.
  - vm_compute in H. discriminate.
  - set (x := B754_finite 53 1024 s m e Hm) in *.
    assert (Fx : finite x) by reflexivity.
    assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
    apply (normal_le_true _ _ Fo Fa) in H. rewrite Ov, B_abs in H.
    assert (Big : 8 < Rabs (B x)).
    { apply Rlt_le_trans with (4714361854172776 / 2 ^ 49); [interval with (i_prec 80) | exact H]. }
    assert (Nz : B x <> 0) by (intro Z0; rewrite Z0, Rabs_R0 in Big; lra).
    destruct (sign_split x Fx) as [n0 [R0 [Fn0 [Nn0 [[Hb Hv] | [Hb Hv]]]]]].
    + rewrite Hb. rewrite (proj1 (land_sign n0 R0)).
      assert (Sg : Bsign 53 1024 x = false).
      { destruct (Bsign 53 1024 x) eqn:E; [| reflexivity]. exfalso. apply (proj1 (fin_sign x Fx Nz)) in E. lra. }
      unfold normal_signed_half. rewrite Sg. exact (half_sign false).
    + rewrite Hb. rewrite (proj2 (land_sign n0 R0)).
      assert (Sg : Bsign 53 1024 x = true).
      { apply (proj2 (fin_sign x Fx Nz)). destruct Nn0 as [Z|Z]; [|]; lra. }
      unfold normal_signed_half. rewrite Sg. exact (half_sign true).
Qed.

Lemma le_finite x y : finite y -> normal_le (b64_abs x) y = true -> finite x.
Proof.
  intros Fy H. destruct x as [s|s|s p Hp|s m e Hm]; [reflexivity | | | reflexivity];
    destruct y as [t|t|t q Hq|t n f Hn]; simpl in Fy; try discriminate; vm_compute in H; discriminate.
Qed.

Lemma nan_le_r x y : is_nan 53 1024 x = true -> normal_le y (b64_abs x) = false.
Proof. destruct x; simpl; intros H; try discriminate; destruct y; reflexivity. Qed.

(** At or beyond the saturation threshold the centered entry is the signed half. *)
Lemma entry_cent_sat x : normal_le normal_centered_half (b64_abs x) = true ->
  normal_entry64 NormalCentered x = normal_signed_half x.
Proof.
  intros H. destruct normal_centered_half_ok as [Fo Ov].
  destruct x as [s|s|s pl Hp|s m e Hm].
  - vm_compute in H. discriminate.
  - destruct s; vm_compute; reflexivity.
  - vm_compute in H. discriminate.
  - set (x := B754_finite 53 1024 s m e Hm) in *.
    assert (Fx : finite x) by reflexivity.
    assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
    pose proof H as H0. apply (normal_le_true _ _ Fo Fa) in H0. rewrite Ov, B_abs in H0.
    assert (Big : 8 < Rabs (B x)).
    { apply Rlt_le_trans with (4714361854172776 / 2 ^ 49); [interval with (i_prec 80) | exact H0]. }
    unfold normal_entry64, normal_special64.
    assert (Nn : is_nan 53 1024 x = false) by reflexivity. rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (normal_eq_true _ _ Fx (eq_refl : finite normal_zero)) in E.
      change (B normal_zero) with 0 in E. rewrite E, Rabs_R0 in Big. lra. }
    rewrite Ne, H. reflexivity.
Qed.

Section CentTop.
Variable fma : bool.
Variable W : nat.
Variable two : bool.
Variable x : vec.

Definition ct_all (f : nat -> bool) : bool := List.forallb f (List.seq 0 W).
Definition ct_central (j : nat) : bool :=
  (normal_le (b64_abs (x j)) (erfcx_pow2 (-1)) && normal_le (erfcx_pow2 (-33)) (b64_abs (x j)))%bool.

Definition ct_out (i : nat) : f64 :=
  if (ct_all ct_central && ct_all (fun j => cfa_ok (cf_parts fma x) (cfa_e (cf_parts fma x)) j))%bool
  then cfa_low (cf_parts fma x) (cfa_e (cf_parts fma x)) i
  else if ct_all (fun j => normal_le normal_centered_half (b64_abs (x j)))
  then b64_of_bits (Z.lor half_bits (Z.land (bits_of_b64 (x i)) (2 ^ 63)))
  else cr_out fma W two NormalCentered x i.

Lemma ct_rest i : (i < W)%nat ->
  (if ct_all (fun j => normal_le normal_centered_half (b64_abs (x j)))
   then b64_of_bits (Z.lor half_bits (Z.land (bits_of_b64 (x i)) (2 ^ 63)))
   else cr_out fma W two NormalCentered x i) = normal_entry64 NormalCentered (x i).
Proof.
  intros Hi. assert (In : List.In i (List.seq 0 W)) by (apply List.in_seq; lia).
  destruct (ct_all (fun j => normal_le normal_centered_half (b64_abs (x j)))) eqn:S.
  - unfold ct_all in S. rewrite List.forallb_forall in S. pose proof (S i In) as Si.
    rewrite (sat_half _ Si). symmetry. exact (entry_cent_sat _ Si).
  - apply cr_out_ok. right. reflexivity.
Qed.

Theorem ct_out_ok i : (i < W)%nat -> ct_out i = normal_entry64 NormalCentered (x i).
Proof.
  intros Hi. assert (In : List.In i (List.seq 0 W)) by (apply List.in_seq; lia).
  unfold ct_out.
  destruct (ct_all ct_central) eqn:C1; cbn [andb].
  - destruct (ct_all (fun j => cfa_ok (cf_parts fma x) (cfa_e (cf_parts fma x)) j)) eqn:C2.
    + unfold ct_all in C1, C2. rewrite List.forallb_forall in C1, C2.
      pose proof (C1 i In) as Ci. pose proof (C2 i In) as Di.
      unfold ct_central in Ci. apply andb_true_iff in Ci as [Ci1 Ci2].
      destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv]. destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Sv].
      pose proof (le_finite (x i) _ Fh Ci1) as Fx.
      assert (Fa : finite (b64_abs (x i))) by (unfold b64_abs; destruct (x i); exact Fx).
      apply (normal_le_true _ _ Fa Fh) in Ci1. apply (normal_le_true _ _ Fs Fa) in Ci2.
      rewrite B_abs, Hv in Ci1. rewrite B_abs, Sv in Ci2.
      symmetry. apply (cf_entry_cent fma x i Fx (conj Ci2 Ci1) Di).
    + exact (ct_rest i Hi).
  - exact (ct_rest i Hi).
Qed.
End CentTop.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem norm_cdf_centered_slice_ok fma pad plan xs :
  LaneDriver.drive (normal_entry64 NormalCentered) pad
    (fun w x => ct_out fma w (Nat.eqb w 2) x) plan xs
  = List.map (normal_entry64 NormalCentered) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply ct_out_ok, H.
Qed.
