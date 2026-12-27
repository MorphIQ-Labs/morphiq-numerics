(** The cdf family's lane kernels (normal_distribution/lanes.rs,
    [Normal<OP>::lanes] and [cdf_regular]) for [cdf], its complement and
    [centered]: each lane is the scalar entry's word.  This file holds the
    screened first-stage path and the centered kernel; the cdf's shortcuts and
    finite tail follow.  [cr_active] is the log-CDF's screen. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings RoundingTest LaneModel LaneInt LaneDw LaneTwoProd SignBits.
Require Import StageGappa ErfcxDecision NormalConstants NormalTailThresholdConstants NormalComparisons NormalCenterSmall NormalCenterCentral NormalCdfCentralFast NormalFastDecision NormalFastDispatch NormalPublicModel NormalPublicSpecial
  LaneNormalEntry LaneNormalPdf LaneNormalCenter LaneNormalOuterLane LaneNormalFirst LaneNormalTailFirst LaneNormalPdfTop.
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
Definition cr_count : nat := List.length (List.filter cr_active (List.seq 0 W)).
Definition cr_central : nat := List.length (List.filter (fun i => cr_active i && fle (b64_abs (kv i)) (erfcx_pow2 (-1)))%bool (List.seq 0 W)).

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

(** * The first stages on screened lanes ([cdf_regular]) *)

(** [later_stages]: the entry's stages after the first. *)
Definition normal_later64 op x := match normal_fast_dispatch64 op x with
  | Some y => y | None => normal_accurate64 op x end.

Lemma entry_by_first op x : normal_special64 op x = None ->
  normal_entry64 op x = match normal_first64 op x with Some y => y | None => normal_later64 op x end.
Proof. intros S. unfold normal_entry64, normal_regular64, normal_later64. rewrite S. reflexivity. Qed.

Section Screened.
Variable fma : bool.
Variable W : nat.
Variable two : bool.          (* the lane count is two *)
Variable op : normal_operation.      (* NormalCdf or NormalCentered *)
Variable kv : vec.            (* the scalar argument of each lane *)

Definition cs_active (i : nat) : bool :=
  (normal_le (erfcx_pow2 (-33)) (b64_abs (kv i)) && normal_le (b64_abs (kv i)) normal_thirty_six &&
   match op with
   | NormalCentered => normal_lt (b64_abs (kv i)) normal_centered_half
   | _ => normal_lt (kv i) normal_cdf_one
   end)%bool.
Definition cs_x : vec := vshare (fun i => if cs_active i then kv i else quarter).
Definition cs_count : nat := List.length (List.filter cs_active (List.seq 0 W)).
Definition cs_central : nat := List.length (List.filter (fun i => cs_active i && normal_le (b64_abs (kv i)) (erfcx_pow2 (-1)))%bool (List.seq 0 W)).
Definition cs_split : bool := (two && negb (Nat.eqb cs_central 0) && negb (Nat.eqb cs_central cs_count))%bool.

(** [small]: a chunk wholly below the first stages' domain, where the series is
    its leading term. *)
Definition cs_small : bool := (List.forallb (fun j => normal_lt (b64_abs (kv j)) (erfcx_pow2 (-33))) (List.seq 0 W) &&
  List.forallb (fun j => normal_le (erfcx_pow2 (-450)) (b64_abs (kv j))) (List.seq 0 W))%bool.
Definition sm_y : dwv := match op with
  | NormalCentered => nc_leading fma kv
  | _ => vadd_f64 (nc_leading fma kv) (vsplat ExpFast.c_half) end.
Definition sm_e : vec := vmul (vabs (fst sm_y)) (vsplat (erfcx_pow2 (-64))).

Definition cs_out (i : nat) : f64 :=
  if (Nat.leb cs_count 1 || cs_split)%bool then
    (if cs_small then (if cfa_ok sm_y sm_e i then cfa_low sm_y sm_e i else normal_later64 op (kv i))
     else normal_entry64 op (kv i))
  else if cs_active i then
    (let y := cs_y fma op cs_x in let e := cs_e fma op cs_x in
     if cfa_ok y e i then cfa_low y e i else normal_later64 op (kv i))
  else normal_entry64 op (kv i).
End Screened.

(** An active lane is finite, in the first stages' domain, and not a special value. *)
Lemma cs_active_facts op kv i : (op = NormalCdf \/ op = NormalCentered) -> cs_active op kv i = true ->
  finite (kv i) /\ bpow radix2 (-33) <= Rabs (B (kv i)) <= 36 /\ normal_special64 op (kv i) = None.
Proof.
  intros Op A. unfold cs_active in A. apply andb_true_iff in A as [A A3]. apply andb_true_iff in A as [A1 A2].
  destruct thirty_six_ok as [F36 V36]. destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Sv].
  set (x := kv i) in *. clearbody x.
  assert (F : finite x).
  { destruct x as [s|s|s p Hp|s m e Hm]; try reflexivity; vm_compute in A2; discriminate. }
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact F).
  apply (normal_le_true _ _ Fs Fa) in A1. apply (normal_le_true _ _ Fa F36) in A2.
  rewrite B_abs, Sv in A1. rewrite B_abs, V36 in A2.
  split; [exact F | split; [split; assumption |]].
  assert (Nn : is_nan 53 1024 x = false) by (destruct x; try reflexivity; discriminate F).
  assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0) by reflexivity.
  assert (Ne : normal_eq x normal_zero = false).
  { destruct (normal_eq x normal_zero) eqn:E; [| reflexivity]. exfalso.
    apply (normal_eq_true _ _ F Fz) in E. rewrite Zv in E. rewrite E, Rabs_R0 in A1.
    pose proof (bpow_gt_0 radix2 (-33)). lra. }
  unfold normal_special64. rewrite Nn, Ne. destruct Op as [-> | ->]; cbv beta iota in A3 |- *.
  - destruct normal_cdf_one_ok as [Fo Ov]. destruct normal_tail_zero_ok as [Ft Tv].
    assert (Fn : finite (fneg normal_tail_zero)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Ft).
    assert (Nv : B (fneg normal_tail_zero) = - B normal_tail_zero) by apply B2R_Bopp.
    apply (normal_lt_true _ _ F Fo) in A3.
    assert (E1 : normal_le normal_cdf_one x = false) by (apply (normal_le_false _ _ Fo F); exact A3).
    assert (Big : 36 < 5416339707476952 / 2 ^ 47) by interval with (i_prec 80).
    assert (E2 : normal_le x (fneg normal_tail_zero) = false).
    { apply (normal_le_false _ _ F Fn). rewrite Nv, Tv. apply Rabs_le_inv in A2. lra. }
    rewrite E1, E2. reflexivity.
  - destruct normal_centered_half_ok as [Fo Ov].
    apply (normal_lt_true _ _ Fa Fo) in A3.
    assert (E1 : normal_le normal_centered_half (b64_abs x) = false) by (apply (normal_le_false _ _ Fo Fa); exact A3).
    rewrite E1. reflexivity.
Qed.

(** A small argument is not a special value, and only the fast dispatch can decide it. *)
Lemma sm_special op x : (op = NormalCdf \/ op = NormalCentered) -> finite x ->
  bpow radix2 (-450) <= Rabs (B x) <= /2 -> normal_special64 op x = None.
Proof.
  intros Op F X.
  assert (Nn : is_nan 53 1024 x = false) by (destruct x; try reflexivity; cbn in F; discriminate).
  assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0) by reflexivity.
  pose proof (bpow_gt_0 radix2 (-450)) as P450.
  assert (Ne : normal_eq x normal_zero = false).
  { destruct (normal_eq x normal_zero) eqn:E; [| reflexivity]. exfalso.
    apply (normal_eq_true _ _ F Fz) in E. rewrite Zv in E. rewrite E, Rabs_R0 in X. lra. }
  unfold normal_special64. rewrite Nn, Ne.
  destruct X as [X1 X2]. pose proof X2 as Xa. apply Rabs_le_inv in X2 as [Xl Xh].
  destruct Op as [-> | ->].
  - destruct normal_cdf_one_ok as [Fo Ov]. destruct normal_tail_zero_ok as [Ft Tv].
    assert (Fn : finite (fneg normal_tail_zero)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Ft).
    assert (Nv : B (fneg normal_tail_zero) = - B normal_tail_zero) by apply B2R_Bopp.
    assert (Big : 8 < 4668184281381965 / 2 ^ 49) by interval with (i_prec 80).
    assert (Big2 : 8 < 5416339707476952 / 2 ^ 47) by interval with (i_prec 80).
    assert (E1 : normal_le normal_cdf_one x = false) by (apply (normal_le_false _ _ Fo F); rewrite Ov; lra).
    assert (E2 : normal_le x (fneg normal_tail_zero) = false) by (apply (normal_le_false _ _ F Fn); rewrite Nv, Tv; lra).
    rewrite E1, E2. reflexivity.
  - destruct normal_centered_half_ok as [Fo Ov].
    assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact F).
    assert (Big : 8 < 4714361854172776 / 2 ^ 49) by interval with (i_prec 80).
    assert (E1 : normal_le normal_centered_half (b64_abs x) = false).
    { apply (normal_le_false _ _ Fo Fa). rewrite Ov, B_abs. lra. }
    rewrite E1. reflexivity.
Qed.

Local Opaque normal_center_small64 normal_center_regular64 add_f64_64.

Theorem sm_lane fma op kv i : (op = NormalCdf \/ op = NormalCentered) ->
  normal_lt (b64_abs (kv i)) (erfcx_pow2 (-33)) = true ->
  normal_le (erfcx_pow2 (-450)) (b64_abs (kv i)) = true ->
  (if cfa_ok (sm_y fma op kv) (sm_e fma op kv) i then cfa_low (sm_y fma op kv) (sm_e fma op kv) i
   else normal_later64 op (kv i)) = normal_entry64 op (kv i).
Proof.
  intros Op Lt Ge.
  destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Sv]. destruct (erfcx_pow2_ok (-450) ltac:(lia)) as [Ft Tv].
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv]. change (bpow radix2 (-1)) with (/2) in Hv.
  destruct normal_thirty_seven_ok as [F37 V37]. destruct thirty_six_ok as [F36 V36].
  assert (F : finite (kv i)).
  { destruct (kv i) as [s|s|s p Hp|s m e Hm]; try reflexivity; vm_compute in Lt; discriminate. }
  assert (Fa : finite (b64_abs (kv i))) by (unfold b64_abs; destruct (kv i); exact F).
  pose proof Lt as Lt'. apply (normal_lt_true _ _ Fa Fs) in Lt'. rewrite B_abs, Sv in Lt'.
  pose proof Ge as Ge'. apply (normal_le_true _ _ Ft Fa) in Ge'. rewrite B_abs, Tv in Ge'.
  assert (P33 : bpow radix2 (-33) <= /2) by (change (/2) with (bpow radix2 (-1)); apply bpow_le; lia).
  assert (X : bpow radix2 (-450) <= Rabs (B (kv i)) <= /2) by lra.
  assert (L36 : normal_lt normal_thirty_six (b64_abs (kv i)) = false)
    by (apply (normal_lt_false _ _ F36 Fa); rewrite B_abs, V36; lra).
  assert (L37 : normal_lt normal_thirty_seven (b64_abs (kv i)) = false)
    by (apply (normal_lt_false _ _ F37 Fa); rewrite B_abs, V37; lra).
  assert (Lh : normal_le (b64_abs (kv i)) (erfcx_pow2 (-1)) = true)
    by (apply (normal_le_true _ _ Fa Fh); rewrite B_abs, Hv; lra).
  assert (Lt450 : normal_lt (b64_abs (kv i)) (erfcx_pow2 (-450)) = false)
    by (apply (normal_lt_false _ _ Fa Ft); rewrite B_abs, Tv; lra).
  rewrite (entry_by_first op (kv i) (sm_special op (kv i) Op F X)).
  assert (First : normal_first64 op (kv i) = None)
    by (destruct Op as [-> | ->]; unfold normal_first64; rewrite L36, Lh, Lt; reflexivity).
  rewrite First.
  pose proof (nc_leading_lane fma kv i F X) as LL. unfold dw_at in LL.
  assert (Cen : normal_center_central64 (kv i) = normal_center_small64 (kv i)).
  { unfold normal_center_central64.
    assert (S : normal_center_small_input (kv i) = true) by exact Lt. rewrite S. reflexivity. }
  assert (D : normal_fast_dispatch64 op (kv i) =
    if cfa_ok (sm_y fma op kv) (sm_e fma op kv) i then Some (cfa_low (sm_y fma op kv) (sm_e fma op kv) i) else None).
  { rewrite <- cfa_decide. unfold normal_fast_dispatch64. rewrite L37.
    unfold normal_ordinary_dispatch64. rewrite L37, Lt450, Lh.
    destruct Op as [-> | ->]; cbn [orb].
    - unfold normal_cdf_central_decide64, normal_cdf_central_fast64. rewrite Cen, <- LL.
      pose proof (vadd_f64_lane (nc_leading fma kv) (vsplat ExpFast.c_half) i) as AL.
      change (vsplat ExpFast.c_half i) with ExpFast.c_half in AL. rewrite <- AL. reflexivity.
    - unfold normal_center_central_decide64. rewrite Cen, <- LL. reflexivity. }
  unfold normal_later64. rewrite D.
  destruct (cfa_ok (sm_y fma op kv) (sm_e fma op kv) i); reflexivity.
Qed.

Local Transparent normal_center_small64 normal_center_regular64 add_f64_64.

Theorem cs_out_ok fma W two op kv i : (op = NormalCdf \/ op = NormalCentered) -> (i < W)%nat ->
  cs_out fma W two op kv i = normal_entry64 op (kv i).
Proof.
  intros Op Hi. unfold cs_out. cbv zeta.
  destruct (Nat.leb (cs_count W op kv) 1 || cs_split W two op kv)%bool.
  { destruct (cs_small W kv) eqn:Sm; [| reflexivity].
    unfold cs_small in Sm. apply andb_true_iff in Sm as [S1 S2]. rewrite List.forallb_forall in S1, S2.
    assert (In : List.In i (List.seq 0 W)) by (apply List.in_seq; lia).
    exact (sm_lane fma op kv i Op (S1 i In) (S2 i In)). }
  destruct (cs_active op kv i) eqn:Act; [| reflexivity].
  destruct (cs_active_facts op kv i Op Act) as [F [X Sp]].
  assert (Rx : cs_x op kv i = kv i) by (unfold cs_x, vshare; rewrite Act; reflexivity).
  pose proof (cs_lane fma op (cs_x op kv) i Op ltac:(rewrite Rx; exact F) ltac:(rewrite Rx; exact X)) as L.
  rewrite Rx in L. rewrite (entry_by_first op (kv i) Sp), L.
  destruct (cfa_ok (cs_y fma op (cs_x op kv)) (cs_e fma op (cs_x op kv)) i); reflexivity.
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
  if ct_all ct_central then
    (if cfa_ok (cf_parts fma x) (cfa_e (cf_parts fma x)) i then cfa_low (cf_parts fma x) (cfa_e (cf_parts fma x)) i
     else normal_later64 NormalCentered (x i))
  else if ct_all (fun j => normal_le normal_centered_half (b64_abs (x j)))
  then b64_of_bits (Z.lor half_bits (Z.land (bits_of_b64 (x i)) (2 ^ 63)))
  else cs_out fma W two NormalCentered x i.

Lemma ct_rest i : (i < W)%nat ->
  (if ct_all (fun j => normal_le normal_centered_half (b64_abs (x j)))
   then b64_of_bits (Z.lor half_bits (Z.land (bits_of_b64 (x i)) (2 ^ 63)))
   else cs_out fma W two NormalCentered x i) = normal_entry64 NormalCentered (x i).
Proof.
  intros Hi. assert (In : List.In i (List.seq 0 W)) by (apply List.in_seq; lia).
  destruct (ct_all (fun j => normal_le normal_centered_half (b64_abs (x j)))) eqn:S.
  - unfold ct_all in S. rewrite List.forallb_forall in S. pose proof (S i In) as Si.
    rewrite (sat_half _ Si). symmetry. exact (entry_cent_sat _ Si).
  - apply cs_out_ok; [right; reflexivity | exact Hi].
Qed.

Lemma ct_central_facts j : ct_central j = true ->
  finite (x j) /\ bpow radix2 (-33) <= Rabs (B (x j)) <= /2.
Proof.
  intros C. unfold ct_central in C. apply andb_true_iff in C as [C1 C2].
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv]. destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Sv].
  pose proof (le_finite (x j) _ Fh C1) as Fx.
  assert (Fa : finite (b64_abs (x j))) by (unfold b64_abs; destruct (x j); exact Fx).
  apply (normal_le_true _ _ Fa Fh) in C1. apply (normal_le_true _ _ Fs Fa) in C2.
  rewrite B_abs, Hv in C1. rewrite B_abs, Sv in C2.
  split; [exact Fx | split; [exact C2 | exact C1]].
Qed.

Theorem ct_out_ok i : (i < W)%nat -> ct_out i = normal_entry64 NormalCentered (x i).
Proof.
  intros Hi. assert (In : List.In i (List.seq 0 W)) by (apply List.in_seq; lia).
  unfold ct_out. destruct (ct_all ct_central) eqn:C1; [| exact (ct_rest i Hi)].
  unfold ct_all in C1. rewrite List.forallb_forall in C1.
  destruct (ct_central_facts i (C1 i In)) as [Fx X].
  rewrite (entry_by_first _ _ (special_none_central _ _ (or_intror eq_refl) Fx X)), (cf_first_cent fma x i Fx X).
  destruct (cfa_ok (cf_parts fma x) (cfa_e (cf_parts fma x)) i); reflexivity.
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
