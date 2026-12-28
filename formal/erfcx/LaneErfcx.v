(** [erfcx]'s lane kernel ([crates/morphiq-numerics/src/erfcx/lanes.rs],
    [Erfcx::lanes]): on every lane, the word it returns is [erfcx_entry64] of the
    lane's argument.

    A chunk whose lanes all lie in one region takes that region's kernel: the
    table, the middle tail, the large tail or the negative branch, each lane's
    value the scalar's ([tval_ok], [yaval_ok], [ybval_ok], [nval_ok]). A mixed
    two-lane chunk takes the scalar function. A mixed wider chunk sends each
    lane to its region; a region with one lane takes the scalar function, and
    a region with several runs its kernel on the chunk with the other lanes
    replaced, which leaves each of its lanes' arguments unchanged. *)

From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Encodings IEEE64 IEEE64Add RoundingTest LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
From Q Require Q256.
Require Import StageGappa ErfcxReciprocal ErfcxOneThreshold ErfcxReflectionSquare ErfcxPublicModel ErfcxAccurateReflectionEntry ErfcxScaledAnalytic
  LaneStaged LaneLn1p LaneErfcxTable LaneErfcxMiddle LaneErfcxTail LaneErfcxReflect LaneErfcxRegions LaneErfcxYb LaneErfcxN.
Open Scope R_scope.

(** * Lane masks *)

Lemma mask_all_iff W (m : vmask) : mask_bits W m = lanes_mask W <-> (forall j, (j < W)%nat -> m j = true).
Proof.
  unfold lanes_mask. replace (2 ^ Z.of_nat W - 1)%Z with (Z.ones (Z.of_nat W)) by (rewrite Z.ones_equiv; lia).
  split.
  - intros H j Hj. pose proof (mask_bits_test W m j) as T. rewrite H in T.
    assert (L : Z.testbit (Z.ones (Z.of_nat W)) (Z.of_nat j) = true) by (apply Z.ones_spec_iff; lia).
    rewrite L in T. assert (Jlt : (j <? W)%nat = true) by (apply Nat.ltb_lt; exact Hj).
    rewrite Jlt in T. symmetry in T. exact T.
  - intros H. apply Z.bits_inj'. intros n Hn.
    replace n with (Z.of_nat (Z.to_nat n)) by (rewrite Z2Nat.id; lia).
    rewrite mask_bits_test. set (j := Z.to_nat n).
    destruct (Nat.lt_ge_cases j W) as [Hlt | Hge].
    + assert (Jlt : (j <? W)%nat = true) by (apply Nat.ltb_lt; lia). rewrite Jlt, (H j Hlt). cbn.
      symmetry. apply Z.ones_spec_iff; lia.
    + assert (Jge : (j <? W)%nat = false) by (apply Nat.ltb_ge; lia). rewrite Jge. cbn.
      symmetry. destruct (Z.testbit (Z.ones (Z.of_nat W)) (Z.of_nat j)) eqn:E; [ | reflexivity].
      apply Z.ones_spec_iff in E; [lia | lia].
Qed.

Lemma mask_none_iff W (m : vmask) : mask_bits W m = 0%Z <-> (forall j, (j < W)%nat -> m j = false).
Proof.
  split.
  - intros H j Hj. pose proof (mask_bits_test W m j) as T. rewrite H, Z.bits_0 in T.
    assert (Jlt : (j <? W)%nat = true) by (apply Nat.ltb_lt; exact Hj). rewrite Jlt in T. cbn in T.
    destruct (m j); [discriminate T | reflexivity].
  - intros H. apply Z.bits_inj'. intros n Hn.
    replace n with (Z.of_nat (Z.to_nat n)) by (rewrite Z2Nat.id; lia).
    rewrite mask_bits_test, Z.bits_0. set (j := Z.to_nat n).
    destruct (Nat.lt_ge_cases j W) as [Hlt | Hge].
    + rewrite (H j Hlt). apply andb_false_r.
    + assert (Jge : (j <? W)%nat = false) by (apply Nat.ltb_ge; lia). rewrite Jge. reflexivity.
Qed.

(** * What a lane's comparisons say *)

Lemma fin_le_lt a x b : finite a -> finite b -> fle a x = true -> flt x b = true ->
  finite x /\ B a <= B x /\ B x < B b.
Proof.
  intros Fa Fb H1 H2.
  destruct x as [s | s | s pl Hp | s m e He]; [ | | exfalso; vm_compute in H1; discriminate | ].
  - assert (Fx : finite (B754_zero 53 1024 s)) by reflexivity.
    split; [exact Fx | split; [exact (proj1 (fle_iff _ _ Fa Fx) H1) | exact (proj1 (flt_iff _ _ Fx Fb) H2)]].
  - exfalso. destruct a; try discriminate; destruct b; try discriminate; destruct s; vm_compute in H1, H2; discriminate.
  - assert (Fx : finite (B754_finite 53 1024 s m e He)) by reflexivity.
    split; [exact Fx | split; [exact (proj1 (fle_iff _ _ Fa Fx) H1) | exact (proj1 (flt_iff _ _ Fx Fb) H2)]].
Qed.

Lemma fin_le_le a x b : finite a -> finite b -> fle a x = true -> fle x b = true ->
  finite x /\ B a <= B x /\ B x <= B b.
Proof.
  intros Fa Fb H1 H2.
  destruct x as [s | s | s pl Hp | s m e He]; [ | | exfalso; vm_compute in H1; discriminate | ].
  - assert (Fx : finite (B754_zero 53 1024 s)) by reflexivity.
    split; [exact Fx | split; [exact (proj1 (fle_iff _ _ Fa Fx) H1) | exact (proj1 (fle_iff _ _ Fx Fb) H2)]].
  - exfalso. destruct a; try discriminate; destruct b; try discriminate; destruct s; vm_compute in H1, H2; discriminate.
  - assert (Fx : finite (B754_finite 53 1024 s m e He)) by reflexivity.
    split; [exact Fx | split; [exact (proj1 (fle_iff _ _ Fa Fx) H1) | exact (proj1 (fle_iff _ _ Fx Fb) H2)]].
Qed.

Lemma fin_lt_lt a x b : finite a -> finite b -> flt a x = true -> flt x b = true ->
  finite x /\ B a < B x /\ B x < B b.
Proof.
  intros Fa Fb H1 H2.
  destruct x as [s | s | s pl Hp | s m e He]; [ | | exfalso; vm_compute in H1; discriminate | ].
  - assert (Fx : finite (B754_zero 53 1024 s)) by reflexivity.
    split; [exact Fx | split; [exact (proj1 (flt_iff _ _ Fa Fx) H1) | exact (proj1 (flt_iff _ _ Fx Fb) H2)]].
  - exfalso. destruct a; try discriminate; destruct b; try discriminate; destruct s; vm_compute in H1, H2; discriminate.
  - assert (Fx : finite (B754_finite 53 1024 s m e He)) by reflexivity.
    split; [exact Fx | split; [exact (proj1 (flt_iff _ _ Fa Fx) H1) | exact (proj1 (flt_iff _ _ Fx Fb) H2)]].
Qed.


Definition emax_word : f64 := b64_of_bits 9218868437227405311.
Lemma emax_finite : finite emax_word.
Proof. exact (bits_finite 9218868437227405311 false 9007199254740991 971 eq_refl). Qed.

(** * The scalar classification of one lane *)

Definition live (v : f64) : bool := match erfcx_special64 v with None => true | Some _ => false end.

Definition cls (v : f64) : nat :=
  if erfcx_lt v erfcx_negative_half then 3%nat
  else if erfcx_lt v reflection_sixteen then 0%nat
  else if erfcx_lt v erfcx_five_twelve then 1%nat else 2%nat.

Lemma live_facts v : live v = true ->
  finite v /\ B reflection_limit < B v /\ ~ (B erfcx_one_neg <= B v <= B erfcx_one_pos).
Proof.
  intros L. unfold live in L.
  destruct v as [s | s | s pl Hp | s m e He].
  - vm_compute in L. discriminate.
  - destruct s; vm_compute in L; discriminate.
  - vm_compute in L. discriminate.
  - assert (Fv : finite (B754_finite 53 1024 s m e He)) by reflexivity.
    set (v := B754_finite 53 1024 s m e He) in *.
    destruct (erfcx_finite_screen' v Fv) as [Nan Inf].
    pose proof erfcx_limit_finite' as Fl. destruct erfcx_one_pos_ok as [Fp _]. destruct erfcx_one_neg_ok as [Fn _].
    unfold erfcx_special64 in L. rewrite Nan in L.
    destruct (erfcx_le v reflection_limit) eqn:Le; [discriminate | ].
    rewrite Inf in L.
    assert (G : B reflection_limit < B v) by (apply (proj1 (erfcx_le_false _ _ Fv Fl)); exact Le).
    split; [exact Fv | split; [exact G | ]].
    intros [A B0].
    assert (T1 : erfcx_le erfcx_one_neg v = true) by (apply (proj2 (erfcx_le_true _ _ Fn Fv)); exact A).
    assert (T2 : erfcx_le v erfcx_one_pos = true) by (apply (proj2 (erfcx_le_true _ _ Fv Fp)); exact B0).
    rewrite T1, T2 in L. discriminate.
Qed.

Lemma cls_facts v : live v = true ->
  match cls v with
  | 3%nat => B v < -/2
  | 0%nat => -/2 <= B v < 16
  | 1%nat => 16 <= B v < 512
  | _ => 512 <= B v
  end.
Proof.
  intros L. destruct (live_facts v L) as [Fv [G Ones]].
  destruct erfcx_negative_half_ok as [Fn N]. destruct reflection_sixteen_ok as [F16 V16].
  destruct erfcx_five_twelve_ok as [F512 V512].
  unfold cls.
  destruct (erfcx_lt v erfcx_negative_half) eqn:E1.
  - apply (proj1 (erfcx_lt_true _ _ Fv Fn)) in E1. rewrite N in E1. exact E1.
  - apply (proj1 (erfcx_lt_false _ _ Fv Fn)) in E1. rewrite N in E1.
    destruct (erfcx_lt v reflection_sixteen) eqn:E2.
    + apply (proj1 (erfcx_lt_true _ _ Fv F16)) in E2. rewrite V16 in E2. cbn iota. lra.
    + apply (proj1 (erfcx_lt_false _ _ Fv F16)) in E2. rewrite V16 in E2.
      destruct (erfcx_lt v erfcx_five_twelve) eqn:E3.
      * apply (proj1 (erfcx_lt_true _ _ Fv F512)) in E3. rewrite V512 in E3. cbn iota. lra.
      * apply (proj1 (erfcx_lt_false _ _ Fv F512)) in E3. rewrite V512 in E3. cbn iota. lra.
Qed.

(** * The chunk *)

Section Top.
Variables (W : nat) (fma : bool).

Definition all_lanes (m : vmask) : bool := (mask_bits W m =? lanes_mask W)%Z.
Definition no_lanes (m : vmask) : bool := (mask_bits W m =? 0)%Z.

Definition m_table (x : vec) : vmask := vand_m (vle (vsplat erfcx_negative_half) x) (vlt x (vsplat reflection_sixteen)).
Definition m_ones (x : vec) : vmask := vand_m (vle (vsplat erfcx_one_neg) x) (vle x (vsplat erfcx_one_pos)).
Definition m_ya (x : vec) : vmask := vand_m (vle (vsplat reflection_sixteen) x) (vlt x (vsplat erfcx_five_twelve)).
Definition m_yb (x : vec) : vmask := vand_m (vle (vsplat erfcx_five_twelve) x) (vle x (vsplat emax_word)).
Definition m_neg (x : vec) : vmask := vand_m (vlt (vsplat reflection_limit) x) (vlt x (vsplat erfcx_negative_half)).

Definition in_class (r : nat) (x : vec) : vmask := fun j => (live (x j) && (cls (x j) =? r)%nat)%bool.
Definition count (r : nat) (x : vec) : nat := length (filter (fun j => in_class r x j) (seq 0 W)).
Definition benign (r : nat) : f64 :=
  match r with 0%nat => one | 1%nat => reflection_sixteen | 2%nat => erfcx_five_twelve | _ => b64_opp one end.
Definition xsel (r : nat) (x : vec) : vec := vselect (in_class r x) x (vsplat (benign r)).
Definition regval (r : nat) (x : vec) (i : nat) : f64 :=
  match r with 0%nat => tval x i | 1%nat => yaval fma x i | 2%nat => ybval fma x i | _ => nval fma x i end.

Definition mixed (x : vec) (i : nat) : f64 :=
  if live (x i) then
    (if (count (cls (x i)) x =? 1)%nat then erfcx_entry64 (x i) else regval (cls (x i)) (xsel (cls (x i)) x) i)
  else erfcx_entry64 (x i).

Definition erfcx_out (x : vec) (i : nat) : f64 :=
  if (all_lanes (m_table x) && no_lanes (m_ones x))%bool then tval x i
  else if all_lanes (m_ya x) then yaval fma x i
  else if all_lanes (m_yb x) then ybval fma x i
  else if all_lanes (m_neg x) then nval fma x i
  else if (W =? 2)%nat then erfcx_entry64 (x i)
  else mixed x i.
End Top.

Lemma mixed_ok W fma x i : (i < W)%nat -> mixed W fma x i = erfcx_entry64 (x i).
Proof.
  intros Hi. unfold mixed.
  destruct (live (x i)) eqn:Lv; [ | reflexivity].
  destruct (live_facts _ Lv) as [Fx [G Ones]].
  pose proof (cls_facts _ Lv) as C.
  destruct (count W (cls (x i)) x =? 1)%nat; [reflexivity | ].
  assert (Sel : forall r, (cls (x i) = r) -> xsel r x i = x i).
  { intros r R. unfold xsel, vselect, in_class. rewrite Lv, R. cbn. rewrite Nat.eqb_refl. reflexivity. }
  assert (Le3 : (cls (x i) <= 3)%nat).
  { unfold cls. destruct (erfcx_lt (x i) erfcx_negative_half); [lia | ].
    destruct (erfcx_lt (x i) reflection_sixteen); [lia | ]. destruct (erfcx_lt (x i) erfcx_five_twelve); lia. }
  destruct (cls (x i)) as [ | [ | [ | [ | n]]]] eqn:CL.
  - cbn in C |- *. pose proof (Sel 0%nat eq_refl) as S0.
    pose proof (tval_ok (xsel 0%nat x) i ltac:(rewrite S0; exact Fx) ltac:(rewrite S0; exact C) ltac:(rewrite S0; exact Ones)) as T.
    rewrite S0 in T. exact T.
  - cbn in C |- *. pose proof (Sel 1%nat eq_refl) as S0.
    pose proof (yaval_ok fma (xsel 1%nat x) i ltac:(rewrite S0; exact Fx) ltac:(rewrite S0; exact C)) as T.
    rewrite S0 in T. exact T.
  - cbn in C |- *. pose proof (Sel 2%nat eq_refl) as S0.
    pose proof (ybval_ok fma (xsel 2%nat x) i ltac:(rewrite S0; exact Fx) ltac:(rewrite S0; exact C)) as T.
    rewrite S0 in T. exact T.
  - cbn in C |- *. pose proof (Sel 3%nat eq_refl) as S0.
    pose proof (nval_ok fma (xsel 3%nat x) i ltac:(rewrite S0; exact Fx) ltac:(rewrite S0; exact (conj G C))) as T.
    rewrite S0 in T. exact T.
  - exfalso. lia.
Qed.

(** * Every lane is the scalar function *)

Theorem erfcx_lanes_ok W fma x i : (i < W)%nat -> erfcx_out W fma x i = erfcx_entry64 (x i).
Proof.
  intros Hi. unfold erfcx_out.
  destruct erfcx_negative_half_ok as [Fn N]. destruct reflection_sixteen_ok as [F16 V16].
  destruct erfcx_five_twelve_ok as [F512 V512]. destruct erfcx_one_pos_ok as [Fp _]. destruct erfcx_one_neg_ok as [Fo _].
  pose proof erfcx_limit_finite' as Flim. pose proof reflection_limit_value as RL.
  destruct (all_lanes W (m_table x) && no_lanes W (m_ones x))%bool eqn:P1.
  { apply andb_true_iff in P1 as [A1 A2].
    unfold all_lanes in A1. apply Z.eqb_eq in A1. pose proof (proj1 (mask_all_iff W (m_table x)) A1) as A1b. clear A1. rename A1b into A1.
    unfold no_lanes in A2. apply Z.eqb_eq in A2. pose proof (proj1 (mask_none_iff W (m_ones x)) A2) as A2b. clear A2. rename A2b into A2.
    pose proof (A1 i Hi) as T1. pose proof (A2 i Hi) as T2.
    unfold m_table, vand_m, vle, vlt, vsplat in T1. apply andb_true_iff in T1 as [T1a T1b].
    destruct (fin_le_lt _ _ _ Fn F16 T1a T1b) as [Fx [X1 X2]]. rewrite N in X1. rewrite V16 in X2.
    assert (Ones : ~ (B erfcx_one_neg <= B (x i) <= B erfcx_one_pos)).
    { intros [O1 O2]. unfold m_ones, vand_m, vle, vsplat in T2.
      rewrite (proj2 (fle_iff _ _ Fo Fx) O1), (proj2 (fle_iff _ _ Fx Fp) O2) in T2. discriminate. }
    exact (tval_ok _ _ Fx (conj X1 X2) Ones). }
  destruct (all_lanes W (m_ya x)) eqn:P2.
  { unfold all_lanes in P2. apply Z.eqb_eq in P2. pose proof (proj1 (mask_all_iff W (m_ya x)) P2) as P2b. clear P2. rename P2b into P2.
    pose proof (P2 i Hi) as T1. unfold m_ya, vand_m, vle, vlt, vsplat in T1. apply andb_true_iff in T1 as [T1a T1b].
    destruct (fin_le_lt _ _ _ F16 F512 T1a T1b) as [Fx [X1 X2]]. rewrite V16 in X1. rewrite V512 in X2.
    exact (yaval_ok fma _ _ Fx (conj X1 X2)). }
  destruct (all_lanes W (m_yb x)) eqn:P3.
  { unfold all_lanes in P3. apply Z.eqb_eq in P3. pose proof (proj1 (mask_all_iff W (m_yb x)) P3) as P3b. clear P3. rename P3b into P3.
    pose proof (P3 i Hi) as T1. unfold m_yb, vand_m, vle, vsplat in T1. apply andb_true_iff in T1 as [T1a T1b].
    destruct (fin_le_le _ _ _ F512 emax_finite T1a T1b) as [Fx [X1 X2]]. rewrite V512 in X1.
    exact (ybval_ok fma _ _ Fx X1). }
  destruct (all_lanes W (m_neg x)) eqn:P4.
  { unfold all_lanes in P4. apply Z.eqb_eq in P4. pose proof (proj1 (mask_all_iff W (m_neg x)) P4) as P4b. clear P4. rename P4b into P4.
    pose proof (P4 i Hi) as T1. unfold m_neg, vand_m, vlt, vsplat in T1. apply andb_true_iff in T1 as [T1a T1b].
    destruct (fin_lt_lt _ _ _ Flim Fn T1a T1b) as [Fx [X1 X2]]. rewrite N in X2.
    exact (nval_ok fma _ _ Fx (conj X1 X2)). }
  destruct (W =? 2)%nat; [reflexivity | ].
  exact (mixed_ok W fma x i Hi).
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem erfcx_slice_ok fma pad plan xs :
  LaneDriver.drive (erfcx_entry64) pad
    (fun w x => erfcx_out w fma x) plan xs
  = List.map (erfcx_entry64) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply erfcx_lanes_ok, H.
Qed.

(** A flush carries the original index beside each input. At every occupied
    slot, scattering the corresponding result to that index writes exactly
    the scalar word. The Rust driver must preserve the pairing and cover
    every original index, which the public slice cross-check exercises. *)
Theorem erfcx_packed_ok fma pad plan xs (indices : list nat) j i x :
  nth_error indices j = Some i ->
  nth_error xs i = Some x ->
  nth_error (LaneDriver.drive erfcx_entry64 pad
    (fun w v => erfcx_out w fma v) plan
    (List.map (fun k => nth k xs pad) indices)) j =
  Some (erfcx_entry64 x).
Proof.
  intros Slot Input.
  rewrite erfcx_slice_ok, map_map, nth_error_map, Slot.
  assert (E : nth i xs pad = x) by (apply nth_error_nth; exact Input).
  cbn [option_map]. rewrite E. reflexivity.
Qed.
