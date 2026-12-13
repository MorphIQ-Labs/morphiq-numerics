(** The standard normal density's lane kernel (normal_distribution/lanes.rs,
    [Normal<0>::lanes]): the saturation shortcuts, the finite tail beyond
    [|x| = 37], and the regular path, each lane the scalar entry's word. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings RoundingTest LaneModel LaneInt.
Require Import StageGappa ErfcxDecision NormalConstants NormalComparisons NormalFastDispatch NormalPublicModel
  NormalPublicSpecial NormalFiniteRound NormalFiniteDensity LaneNormalEntry LaneNormalPdf LaneNormalFinite.
Open Scope R_scope.

Lemma is_nan_lt x y : is_nan 53 1024 x = true -> normal_lt (b64_abs x) y = false.
Proof. destruct x; simpl; intros H; try discriminate; reflexivity. Qed.

Lemma is_nan_le x y : is_nan 53 1024 x = true -> normal_le (b64_abs x) y = false.
Proof. destruct x; simpl; intros H; try discriminate; reflexivity. Qed.

(** Every lane below [2^-33] holds the density at zero. *)
Lemma entry_pdf_small x : normal_lt (b64_abs x) (erfcx_pow2 (-33)) = true -> normal_entry64 NormalPdf x = normal_density_hi.
Proof.
  intros H. unfold normal_entry64, normal_special64.
  destruct (is_nan 53 1024 x) eqn:N; [rewrite (is_nan_lt x _ N) in H; discriminate|].
  destruct (normal_eq x normal_zero); cbv iota beta zeta; [reflexivity|].
  rewrite H. reflexivity.
Qed.

(** Every lane at or beyond the zero threshold holds zero. *)
Lemma entry_pdf_zero x : normal_le normal_pdf_zero (b64_abs x) = true -> normal_entry64 NormalPdf x = normal_zero.
Proof.
  intros H. destruct normal_pdf_zero_ok as [Fz Zv].
  destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Sv].
  destruct x as [s|s|s p Hp|s m e Hm].
  - destruct s; vm_compute in H; discriminate.
  - destruct s; [exact (normal_entry_negative_infinity NormalPdf) | exact (normal_entry_positive_infinity NormalPdf)].
  - vm_compute in H; discriminate.
  - set (x := B754_finite 53 1024 s m e Hm) in *.
    assert (Fx : finite x) by reflexivity.
    assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
    apply (normal_le_true _ _ Fz Fa) in H.
    rewrite Zv, B_abs in H.
    assert (Big : 38 <= Rabs (B x)).
    { apply Rle_trans with (5429674482247356 / 2 ^ 47); [interval with (i_prec 64) | exact H]. }
    unfold normal_entry64, normal_special64.
    assert (Nn : is_nan 53 1024 x = false) by reflexivity. rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (normal_eq_true _ _ Fx (eq_refl : finite normal_zero)) in E.
      change (B normal_zero) with 0 in E. rewrite E in Big. rewrite Rabs_R0 in Big. lra. }
    rewrite Ne.
    assert (Sm : normal_lt (b64_abs x) (erfcx_pow2 (-33)) = false).
    { apply (normal_lt_false _ _ Fa Fs). rewrite B_abs, Sv.
      apply Rle_trans with 1; [|lra]. change 1 with (bpow radix2 0). apply bpow_le. lia. }
    rewrite Sm.
    assert (Z : normal_le normal_pdf_zero (b64_abs x) = true) by (apply (normal_le_true _ _ Fz Fa); rewrite Zv, B_abs; lra).
    rewrite Z. reflexivity.
Qed.

Lemma lt_finite x y : finite y -> normal_lt (b64_abs x) y = true -> finite x.
Proof.
  intros Fy H. destruct x as [s|s|s p Hp|s m e Hm]; [reflexivity | | | reflexivity];
    destruct y as [t|t|t q Hq|t n f Hn]; simpl in Fy; try discriminate; vm_compute in H; discriminate.
Qed.

(** The scalar entry beyond [37], below the zero threshold: the finite tail, else the accurate path. *)
Lemma entry_pdf_far x : normal_lt normal_thirty_seven (b64_abs x) = true ->
  normal_lt (b64_abs x) normal_pdf_zero = true ->
  normal_entry64 NormalPdf x = match normal_finite_density64 (b64_abs x) with
    | Some v => v | None => normal_accurate64 NormalPdf x end.
Proof.
  intros Far Zero. destruct normal_pdf_zero_ok as [Fz Zv]. destruct normal_thirty_seven_ok as [F37 B37].
  destruct normal_thirty_nine_ok as [F39 B39].
  destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Sv].
  pose proof (lt_finite x _ Fz Zero) as Fx.
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  apply (normal_lt_true _ _ F37 Fa) in Far. rewrite B37, B_abs in Far.
  apply (normal_lt_true _ _ Fa Fz) in Zero. rewrite B_abs, Zv in Zero.
  assert (Lt39 : normal_lt (b64_abs x) normal_thirty_nine = true).
  { apply (normal_lt_true _ _ Fa F39). rewrite B_abs, B39.
    apply Rlt_trans with (5429674482247356 / 2 ^ 47); [exact Zero | interval with (i_prec 64)]. }
  assert (Sp : normal_special64 NormalPdf x = None).
  { unfold normal_special64.
    assert (Nn : is_nan 53 1024 x = false) by (destruct x; simpl in Fx |- *; try discriminate; reflexivity). rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (normal_eq_true _ _ Fx (eq_refl : finite normal_zero)) in E.
      change (B normal_zero) with 0 in E. rewrite E, Rabs_R0 in Far. lra. }
    rewrite Ne. cbv iota beta zeta.
    assert (Sm : normal_lt (b64_abs x) (erfcx_pow2 (-33)) = false).
    { apply (normal_lt_false _ _ Fa Fs). rewrite B_abs, Sv.
      apply Rle_trans with 1; [|lra]. change 1 with (bpow radix2 0). apply bpow_le. lia. }
    rewrite Sm.
    assert (Zl : normal_le normal_pdf_zero (b64_abs x) = false).
    { apply (normal_le_false _ _ Fz Fa). rewrite Zv, B_abs. exact Zero. }
    rewrite Zl. reflexivity. }
  unfold normal_entry64. rewrite Sp. unfold normal_regular64.
  assert (First : normal_first64 NormalPdf x = None).
  { unfold normal_first64. destruct (normal_lt normal_thirty_seven (b64_abs x)) eqn:C; [reflexivity|].
    apply (normal_lt_false _ _ F37 Fa) in C. rewrite B37, B_abs in C. lra. }
  rewrite First. unfold normal_fast_dispatch64.
  assert (Far' : normal_lt normal_thirty_seven (b64_abs x) = true).
  { apply (normal_lt_true _ _ F37 Fa). rewrite B37, B_abs. exact Far. }
  rewrite Far', Lt39.
  destruct (normal_finite_density64 (b64_abs x)); reflexivity.
Qed.

Lemma filter_length_all (f : nat -> bool) l :
  List.length (List.filter f l) = List.length l -> forall a, List.In a l -> f a = true.
Proof.
  induction l as [|b l IH]; simpl; [intros _ a []|].
  intros Len a Ha. destruct Ha as [E|In].
  - rewrite <- E. destruct (f b) eqn:Fa; [reflexivity|].
    exfalso. assert ((List.length (List.filter f l) <= List.length l)%nat).
    { clear. induction l as [|c l IH]; simpl; [lia|]. destruct (f c); simpl; lia. }
    lia.
  - destruct (f b) eqn:Fb; simpl in Len.
    + apply IH; [lia | exact In].
    + exfalso. assert ((List.length (List.filter f l) <= List.length l)%nat).
      { clear. induction l as [|c l IH]; simpl; [lia|]. destruct (f c); simpl; lia. }
      lia.
Qed.

Section Top.
Variable fma : bool.
Variable W : nat.
Variable x : vec.

Definition thirty_eight : f64 := b64_of_bits 4630544841867001856.
Definition pt_abs (i : nat) : f64 := b64_abs (x i).
Definition pt_far (i : nat) : bool := normal_lt normal_thirty_seven (pt_abs i).
Definition pt_elig (i : nat) : bool := (pt_far i && normal_lt (pt_abs i) normal_pdf_zero)%bool.
Definition pt_count : nat := List.length (List.filter pt_elig (List.seq 0 W)).
Definition pt_arg : vec := fun i => if pt_elig i then pt_abs i else thirty_eight.
Definition pt_x0 : vec := fun i => if pt_elig i then normal_zero else x i.

Definition pt_out (i : nat) : f64 :=
  if List.forallb (fun j => normal_lt (pt_abs j) (erfcx_pow2 (-33))) (List.seq 0 W) then normal_density_hi
  else if List.forallb (fun j => normal_le normal_pdf_zero (pt_abs j)) (List.seq 0 W) then normal_zero
  else if negb (List.existsb pt_far (List.seq 0 W)) then pr_out fma W x i
  else if Nat.ltb pt_count 2 then pr_out fma W x i
  else if (pt_elig i && negb (ft_accepted fma pt_arg i))%bool then normal_accurate64 NormalPdf (x i)
  else if Nat.eqb pt_count W then ft_value fma pt_arg i
  else if pt_elig i then ft_value fma pt_arg i
  else pr_out fma W pt_x0 i.

Theorem pt_out_ok i : (i < W)%nat -> pt_out i = normal_entry64 NormalPdf (x i).
Proof.
  intros Hi. assert (In : List.In i (List.seq 0 W)) by (apply List.in_seq; lia).
  unfold pt_out.
  destruct (List.forallb (fun j => normal_lt (pt_abs j) (erfcx_pow2 (-33))) (List.seq 0 W)) eqn:S1.
  { rewrite List.forallb_forall in S1. symmetry. apply entry_pdf_small. exact (S1 i In). }
  destruct (List.forallb (fun j => normal_le normal_pdf_zero (pt_abs j)) (List.seq 0 W)) eqn:S2.
  { rewrite List.forallb_forall in S2. symmetry. apply entry_pdf_zero. exact (S2 i In). }
  destruct (negb (List.existsb pt_far (List.seq 0 W))); [apply pr_out_ok|].
  destruct (Nat.ltb pt_count 2); [apply pr_out_ok|].
  destruct (pt_elig i) eqn:El.
  - assert (Far : normal_lt normal_thirty_seven (pt_abs i) = true) by (unfold pt_elig, pt_far in El; apply andb_true_iff in El as [E _]; exact E).
    assert (Zero : normal_lt (pt_abs i) normal_pdf_zero = true) by (unfold pt_elig in El; apply andb_true_iff in El as [_ E]; exact E).
    pose proof (entry_pdf_far (x i) Far Zero) as Ent. fold (pt_abs i) in Ent.
    destruct normal_pdf_zero_ok as [Fz Zv]. destruct normal_thirty_seven_ok as [F37 B37].
    destruct normal_thirty_nine_ok as [F39 B39].
    pose proof (lt_finite (x i) _ Fz Zero) as Fx.
    assert (Fa : finite (pt_abs i)) by (unfold pt_abs, b64_abs; destruct (x i); exact Fx).
    apply (normal_lt_true _ _ F37 Fa) in Far. rewrite B37 in Far.
    apply (normal_lt_true _ _ Fa Fz) in Zero. rewrite Zv in Zero.
    assert (Arg : pt_arg i = pt_abs i) by (unfold pt_arg; rewrite El; reflexivity).
    assert (X : 37 <= B (pt_arg i) <= 39).
    { rewrite Arg. split; [lra|]. apply Rle_trans with (5429674482247356 / 2 ^ 47); [lra | interval with (i_prec 64)]. }
    assert (Fp : finite (pt_arg i)) by (rewrite Arg; exact Fa).
    pose proof (ft_lane fma pt_arg i Fp X) as L. rewrite Arg in L.
    rewrite Ent, L.
    destruct (ft_accepted fma pt_arg i) eqn:Acc; cbn [negb andb].
    + destruct (Nat.eqb pt_count W); reflexivity.
    + reflexivity.
  - cbn [andb].
    destruct (Nat.eqb pt_count W) eqn:Cw.
    + exfalso. apply Nat.eqb_eq in Cw. unfold pt_count in Cw.
      rewrite <- (List.seq_length W 0) in Cw at 2.
      pose proof (filter_length_all pt_elig _ Cw i In) as E. rewrite E in El. discriminate.
    + rewrite pr_out_ok. unfold pt_x0. rewrite El. reflexivity.
Qed.
End Top.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem norm_pdf_slice_ok fma pad plan xs :
  LaneDriver.drive (normal_entry64 NormalPdf) pad
    (fun w x => pt_out fma w x) plan xs
  = List.map (normal_entry64 NormalPdf) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply pt_out_ok, H.
Qed.
