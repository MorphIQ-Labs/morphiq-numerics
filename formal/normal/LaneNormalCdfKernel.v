(** The [cdf] and complementary-[cdf] lane kernels (normal_distribution/lanes.rs,
    [Normal<1>::lanes] and [Normal<2>::lanes]): the central first stage, the
    saturation shortcuts, the finite tail beyond [|x| = 37] and the regular
    path; each lane is the scalar entry's word. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings RoundingTest LaneModel LaneInt LaneDw LaneTwoProd.
Require Import StageGappa ErfcxDecision NormalConstants NormalTailThresholdConstants NormalComparisons NormalFastDispatch NormalPublicModel
  NormalPublicSpecial NormalFiniteTail LaneNormalEntry LaneNormalPdf LaneNormalTail LaneNormalFiniteTail LaneNormalRegular LaneNormalFirst
  LaneNormalPdfTop LaneNormalCdfTop.
Open Scope R_scope.

(** A word at or above the saturation threshold holds one. *)
Lemma entry_cdf_one x : normal_le normal_cdf_one x = true -> normal_entry64 NormalCdf x = erfcx_pow2 0.
Proof.
  intros H. destruct normal_cdf_one_ok as [Fo Ov].
  destruct x as [s|s|s pl Hp|s m e Hm].
  - vm_compute in H. discriminate.
  - destruct s; [vm_compute in H; discriminate |].
    unfold normal_entry64, normal_special64.
    assert (Ne : normal_eq (B754_infinity 53 1024 false) normal_zero = false) by (vm_compute; reflexivity).
    cbn [is_nan]. rewrite Ne, H. reflexivity.
  - vm_compute in H. discriminate.
  - set (x := B754_finite 53 1024 s m e Hm) in *.
    assert (Fx : finite x) by reflexivity.
    pose proof H as H0. apply (normal_le_true _ _ Fo Fx) in H0. rewrite Ov in H0.
    assert (Big : 8 < B x) by (apply Rlt_le_trans with (4668184281381965 / 2 ^ 49); [interval with (i_prec 80) | exact H0]).
    unfold normal_entry64, normal_special64.
    assert (Nn : is_nan 53 1024 x = false) by reflexivity. rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (normal_eq_true _ _ Fx (eq_refl : finite normal_zero)) in E.
      change (B normal_zero) with 0 in E. lra. }
    rewrite Ne, H. reflexivity.
Qed.

(** A word at or below [-tail_zero] holds zero. *)
Lemma entry_cdf_zero x : normal_le x (fneg normal_tail_zero) = true -> normal_entry64 NormalCdf x = normal_zero.
Proof.
  intros H. destruct normal_tail_zero_ok as [Ft Tv].
  assert (Fn : finite (fneg normal_tail_zero)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Ft).
  assert (Nv : B (fneg normal_tail_zero) = - B normal_tail_zero) by apply B2R_Bopp.
  destruct x as [s|s|s pl Hp|s m e Hm].
  - vm_compute in H. discriminate.
  - destruct s; [| vm_compute in H; discriminate].
    unfold normal_entry64, normal_special64.
    assert (Ne : normal_eq (B754_infinity 53 1024 true) normal_zero = false) by (vm_compute; reflexivity).
    assert (N1 : normal_le normal_cdf_one (B754_infinity 53 1024 true) = false) by (vm_compute; reflexivity).
    cbn [is_nan]. rewrite Ne, N1, H. reflexivity.
  - vm_compute in H. discriminate.
  - set (x := B754_finite 53 1024 s m e Hm) in *.
    assert (Fx : finite x) by reflexivity.
    pose proof H as H0. apply (normal_le_true _ _ Fx Fn) in H0. rewrite Nv, Tv in H0.
    assert (Big : B x < -8) by (apply Rle_lt_trans with (-(5416339707476952 / 2 ^ 47)); [exact H0 | interval with (i_prec 80)]).
    destruct normal_cdf_one_ok as [Fo Ov].
    unfold normal_entry64, normal_special64.
    assert (Nn : is_nan 53 1024 x = false) by reflexivity. rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (normal_eq_true _ _ Fx (eq_refl : finite normal_zero)) in E.
      change (B normal_zero) with 0 in E. lra. }
    assert (N1 : normal_le normal_cdf_one x = false).
    { apply (normal_le_false _ _ Fo Fx). rewrite Ov. assert (Big2 : 8 < 4668184281381965 / 2 ^ 49) by interval with (i_prec 80). lra. }
    rewrite Ne, N1, H. reflexivity.
Qed.

(** Negative [cdf] beyond [37], inside the zero threshold: the finite tail, else the accurate path. *)
Lemma entry_cdf_far x : normal_lt normal_thirty_seven (b64_abs x) = true ->
  normal_lt (b64_abs x) normal_tail_zero = true -> normal_lt x normal_zero = true ->
  normal_entry64 NormalCdf x = match normal_finite_tail64 (b64_abs x) with
    | Some v => v | None => normal_accurate64 NormalCdf x end.
Proof.
  intros Far Zero Neg. destruct normal_tail_zero_ok as [Ft Tv]. destruct normal_thirty_seven_ok as [F37 B37].
  destruct normal_thirty_nine_ok as [F39 B39]. destruct normal_cdf_one_ok as [Fo Ov].
  assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0) by reflexivity.
  pose proof (lt_finite x _ Ft Zero) as Fx.
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  assert (Fn : finite (fneg normal_tail_zero)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Ft).
  assert (Nv : B (fneg normal_tail_zero) = - B normal_tail_zero) by apply B2R_Bopp.
  pose proof Far as Far0. apply (normal_lt_true _ _ F37 Fa) in Far0. rewrite B37, B_abs in Far0.
  pose proof Zero as Zero0. apply (normal_lt_true _ _ Fa Ft) in Zero0. rewrite B_abs, Tv in Zero0.
  pose proof Neg as Neg0. apply (normal_lt_true _ _ Fx Fz) in Neg0. rewrite Zv in Neg0.
  assert (Lt39 : normal_lt (b64_abs x) normal_thirty_nine = true).
  { apply (normal_lt_true _ _ Fa F39). rewrite B_abs, B39.
    apply Rlt_trans with (5416339707476952 / 2 ^ 47); [exact Zero0 | interval with (i_prec 64)]. }
  assert (Sp : normal_special64 NormalCdf x = None).
  { unfold normal_special64.
    assert (Nn : is_nan 53 1024 x = false) by (destruct x; simpl in Fx |- *; try discriminate; reflexivity). rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (normal_eq_true _ _ Fx Fz) in E. rewrite Zv in E. lra. }
    rewrite Ne. cbv iota beta zeta.
    assert (N1 : normal_le normal_cdf_one x = false).
    { apply (normal_le_false _ _ Fo Fx). rewrite Ov. assert (Big : 8 < 4668184281381965 / 2 ^ 49) by interval with (i_prec 80). lra. }
    assert (N2 : normal_le x (fneg normal_tail_zero) = false).
    { apply (normal_le_false _ _ Fx Fn). rewrite Nv. rewrite Rabs_left in Zero0 by lra. lra. }
    rewrite N1, N2. reflexivity. }
  unfold normal_entry64. rewrite Sp. unfold normal_regular64.
  assert (First : normal_first64 NormalCdf x = None).
  { unfold normal_first64. destruct (normal_lt normal_thirty_six (b64_abs x)) eqn:C; [reflexivity|].
    exfalso. assert (F36 : finite normal_thirty_six) by (exact (bits_finite 4630263366890291200 false 5066549580791808 (-47) eq_refl)).
    assert (V36 : B normal_thirty_six = 36) by (change (5066549580791808 * bpow radix2 (-47) = 36); bpow_num; field).
    apply (normal_lt_false _ _ F36 Fa) in C. rewrite V36, B_abs in C. lra. }
  rewrite First. unfold normal_fast_dispatch64.
  rewrite Far, Lt39, Neg. cbn [andb].
  destruct (normal_finite_tail64 (b64_abs x)); reflexivity.
Qed.

Section CdfKernel.
Variable fma : bool.
Variable W : nat.
Variable two : bool.
Variable kv : vec.

Definition ck_far (j : nat) : bool := normal_lt normal_thirty_seven (b64_abs (kv j)).
Definition ck_elig (j : nat) : bool :=
  (ck_far j && normal_lt (b64_abs (kv j)) normal_tail_zero && normal_lt (kv j) normal_zero)%bool.
Definition ck_count : nat := List.length (List.filter ck_elig (List.seq 0 W)).
Definition ck_arg : vec := fun j => if ck_elig j then b64_abs (kv j) else thirty_eight.
Definition ck_kv' : vec := fun j => if ck_elig j then normal_zero else kv j.

Definition ck_out (i : nat) : f64 :=
  if (ct_all W (ct_central kv) && ct_all W (fun j => cfa_ok (cfa_cdf (cf_parts fma kv)) (cfa_e (cf_parts fma kv)) j))%bool
  then cfa_low (cfa_cdf (cf_parts fma kv)) (cfa_e (cf_parts fma kv)) i
  else if ct_all W (fun j => normal_le normal_cdf_one (kv j)) then erfcx_pow2 0
  else if ct_all W (fun j => normal_le (kv j) (fneg normal_tail_zero)) then normal_zero
  else if negb (List.existsb ck_far (List.seq 0 W)) then cr_out fma W two NormalCdf kv i
  else if Nat.ltb ck_count 2 then cr_out fma W two NormalCdf kv i
  else if (ck_elig i && negb (ftt_accepted (nt_p fma ck_arg) (ftt_sc fma ck_arg) i))%bool then normal_accurate64 NormalCdf (kv i)
  else if Nat.eqb ck_count W then ftt_value (nt_p fma ck_arg) (ftt_sc fma ck_arg) i
  else if ck_elig i then ftt_value (nt_p fma ck_arg) (ftt_sc fma ck_arg) i
  else cr_out fma W two NormalCdf ck_kv' i.

End CdfKernel.

Theorem ck_out_ok fma W two kv i : (i < W)%nat -> ck_out fma W two kv i = normal_entry64 NormalCdf (kv i).
Proof.
  intros Hi. assert (In : List.In i (List.seq 0 W)) by (apply List.in_seq; lia).
  unfold ck_out.
  (* the central first stage *)
  assert (First : (ct_all W (ct_central kv) && ct_all W (fun j => cfa_ok (cfa_cdf (cf_parts fma kv)) (cfa_e (cf_parts fma kv)) j))%bool = true ->
    cfa_low (cfa_cdf (cf_parts fma kv)) (cfa_e (cf_parts fma kv)) i = normal_entry64 NormalCdf (kv i)).
  { intros A. apply andb_true_iff in A as [C1 C2].
    unfold ct_all in C1, C2. rewrite List.forallb_forall in C1, C2.
    pose proof (C1 i In) as Ci. pose proof (C2 i In) as Di.
    unfold ct_central in Ci. apply andb_true_iff in Ci as [Ci1 Ci2].
    destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv]. destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Sv].
    pose proof (le_finite (kv i) _ Fh Ci1) as Fx.
    assert (Fa : finite (b64_abs (kv i))) by (unfold b64_abs; destruct (kv i); exact Fx).
    apply (normal_le_true _ _ Fa Fh) in Ci1. apply (normal_le_true _ _ Fs Fa) in Ci2.
    rewrite B_abs, Hv in Ci1. rewrite B_abs, Sv in Ci2.
    symmetry. apply (cf_entry_cdf fma kv i Fx (conj Ci2 Ci1) Di). }
  destruct ((ct_all W (ct_central kv) && ct_all W (fun j => cfa_ok (cfa_cdf (cf_parts fma kv)) (cfa_e (cf_parts fma kv)) j))%bool) eqn:A1;
    [exact (First eq_refl) |].
  destruct (ct_all W (fun j => normal_le normal_cdf_one (kv j))) eqn:S1.
  { unfold ct_all in S1. rewrite List.forallb_forall in S1. symmetry. exact (entry_cdf_one _ (S1 i In)). }
  destruct (ct_all W (fun j => normal_le (kv j) (fneg normal_tail_zero))) eqn:S2.
  { unfold ct_all in S2. rewrite List.forallb_forall in S2. symmetry. exact (entry_cdf_zero _ (S2 i In)). }
  destruct (negb (List.existsb (ck_far kv) (List.seq 0 W))); [apply cr_out_ok; left; reflexivity |].
  destruct (Nat.ltb (ck_count W kv) 2); [apply cr_out_ok; left; reflexivity |].
  destruct (ck_elig kv i) eqn:El.
  - pose proof El as El2. unfold ck_elig in El. apply andb_true_iff in El as [El1 Neg]. apply andb_true_iff in El1 as [Far Zero].
    unfold ck_far in Far.
    pose proof (entry_cdf_far (kv i) Far Zero Neg) as Ent.
    destruct normal_tail_zero_ok as [Ft Tv]. destruct normal_thirty_seven_ok as [F37 B37].
    destruct normal_thirty_nine_ok as [F39 B39].
    pose proof (lt_finite (kv i) _ Ft Zero) as Fx.
    assert (Fa : finite (b64_abs (kv i))) by (unfold b64_abs; destruct (kv i); exact Fx).
    pose proof Far as Far0. apply (normal_lt_true _ _ F37 Fa) in Far0. rewrite B37, B_abs in Far0.
    pose proof Zero as Zero0. apply (normal_lt_true _ _ Fa Ft) in Zero0. rewrite B_abs, Tv in Zero0.
    assert (Arg2 : ck_arg kv i = b64_abs (kv i)) by (unfold ck_arg; rewrite El2; reflexivity).
    assert (X : 37 <= B (ck_arg kv i) <= 39).
    { rewrite Arg2, B_abs. split; [lra|]. apply Rle_trans with (5416339707476952 / 2 ^ 47); [lra | interval with (i_prec 64)]. }
    assert (Fp : finite (ck_arg kv i)) by (rewrite Arg2; exact Fa).
    pose proof (ft_tail_lane fma (ck_arg kv) i Fp X) as L. rewrite Arg2 in L.
    rewrite Ent, L.
    destruct (ftt_accepted (nt_p fma (ck_arg kv)) (ftt_sc fma (ck_arg kv)) i) eqn:Acc; cbn [negb andb].
    + destruct (Nat.eqb (ck_count W kv) W); reflexivity.
    + reflexivity.
  - cbn [andb].
    destruct (Nat.eqb (ck_count W kv) W) eqn:Cw.
    + exfalso. apply Nat.eqb_eq in Cw. unfold ck_count in Cw.
      rewrite <- (List.seq_length W 0) in Cw at 2.
      pose proof (filter_length_all (ck_elig kv) _ Cw i In) as E. rewrite E in El. discriminate.
    + rewrite cr_out_ok by (left; reflexivity). unfold ck_kv'. rewrite El. reflexivity.
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem norm_cdf_slice_ok fma pad plan xs :
  LaneDriver.drive (normal_entry64 NormalCdf) pad
    (fun w x => ck_out fma w (Nat.eqb w 2) x) plan xs
  = List.map (normal_entry64 NormalCdf) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply ck_out_ok, H.
Qed.

Theorem norm_ccdf_slice_ok fma pad plan xs :
  LaneDriver.drive (normal_ccdf_entry64) pad
    (fun w x => ck_out fma w (Nat.eqb w 2)
                 (fun i => if Binary.is_nan 53 1024 (x i) then x i else IEEE64Add.fneg (x i))) plan xs
  = List.map (normal_ccdf_entry64) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. rewrite ck_out_ok by exact H. reflexivity.
Qed.
