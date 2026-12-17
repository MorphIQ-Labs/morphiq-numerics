(** Explicit per-output certificate/fallback model. This file does not assert
    the accelerated budget for a result selected from the ordered fallback. *)
From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 Binary64Add Reduce Energy.
Require Import FastReduceGraph FastReduceDepths FastReduceBounds FastReduceBinary.
Import ListNotations.
Open Scope R_scope.
Local Opaque reduction_tree.

Lemma height_map {A C} (f : A->C) xs : height (map f xs)=height xs.
Proof. unfold height. now rewrite map_length. Qed.
Definition length_ok {A} (xs : list A) :=
  Z.leb (Z.of_nat (length xs)) max_length.
Definition finiteb (v : f64) := is_finite 53 1024 v.

Lemma K_nonnegative n : (0<=n)%Z -> (0<=K n)%Z.
Proof.
  intros N. unfold K. FastReduceArmDepths.small_H; try lia.
  destruct (FastReduceArmDepths.div_bounds (n+31) 32 ltac:(lia)) as [D R]. lia.
Qed.

Theorem checked_length_bound {A} (xs : list A) : length_ok xs=true ->
  INR (height xs+2)*u<1.
Proof.
  intros L. unfold length_ok in L. apply Z.leb_le in L.
  destruct xs as [|a rest].
  - change (INR 2*u<1). unfold u. cbn [INR]. lra.
  - assert (N : (0<Z.of_nat (length (a::rest)))%Z) by (cbn [length]; lia).
    pose proof (proj1 (length_certificate _ N) L) as H.
    pose proof (K_nonnegative (Z.of_nat (length (a::rest))) ltac:(lia)) as Pos.
    assert (I : (Z.of_nat (height (a::rest)+2)<2^53)%Z).
    { unfold height. rewrite Nat2Z.inj_add, Z2Nat.id by exact Pos.
      cbn [Z.of_nat]. exact H. }
    apply IZR_lt in I. rewrite <- INR_IZR_INZ in I.
    change (INR (height (a::rest)+2)<9007199254740992) in I.
    unfold u. lra.
Qed.

Theorem E64_bound ys : finite (E64 ys) -> length_ok ys=true ->
  Rabs(B (E64 ys)-e_target (values ys)) <=
    gamma (height ys)*e_target (values ys)+allowance (height ys) (length ys).
Proof.
  intros F L. rewrite E64_real by exact F.
  pose proof (checked_length_bound ys L) as H.
  assert (H0 : INR (height ys)*u<1).
  { eapply Rle_lt_trans; [apply ku_mono with (k:=(height ys+2)%nat); lia|exact H]. }
  pose proof (E_bound (values ys)) as E.
  unfold values in E. rewrite height_map,map_length in E. exact (E H0).
Qed.

Theorem C64_bound xs : finite (C64 xs) -> length_ok xs=true ->
  Rabs(B (C64 xs)-c_target (pairs xs)) <=
    gamma (height xs+1)*c_target (pairs xs)+allowance (height xs+1) (2*length xs).
Proof.
  intros F L. rewrite C64_real by exact F.
  pose proof (checked_length_bound xs L) as H.
  assert (H0 : INR (height xs+1)*u<1).
  { eapply Rle_lt_trans; [apply ku_mono with (k:=(height xs+2)%nat); lia|exact H]. }
  pose proof (C_bound (pairs xs)) as E.
  unfold pairs in E. rewrite height_map,map_length in E. exact (E H0).
Qed.

Theorem D64_bound xs : finite (D64 xs) -> length_ok xs=true ->
  Rabs(B (D64 xs)-d_target (pairs xs)) <=
    gamma (height xs+2)*d_target (pairs xs)+allowance (height xs) (length xs).
Proof.
  intros F L. rewrite D64_real by exact F.
  pose proof (checked_length_bound xs L) as H.
  assert (Fmt : Forall (fun p=>fmtF (fst p)/\fmtF (snd p)) (pairs xs)).
  { apply Forall_forall. intros p P.
    apply in_map_iff in P as [q [<- _]]. split; apply B_fmt. }
  pose proof (D_bound (pairs xs) Fmt) as E.
  unfold pairs in E. rewrite height_map,map_length in E. exact (E H).
Qed.

(** The nat component records the number of strong-owner invocations. *)
Definition pair_entry (xs : list (f64*f64)) : (f64*f64)*nat :=
  if length_ok xs then
    let d := D64 xs in
    let e := E64 (map snd xs) in
    if finiteb d && finiteb e then ((d,e),0%nat)
    else
      let ordered := distance_energy64 xs in
      ((if finiteb d then d else fst ordered,
        if finiteb e then e else snd ordered),1%nat)
  else (distance_energy64 xs,1%nat).
Definition fast_pair xs := fst (pair_entry xs).

Definition complex_entry xs : f64*nat :=
  if length_ok xs then
    let c := C64 xs in
    if finiteb c then (c,0%nat) else (complex64 xs,1%nat)
  else (complex64 xs,1%nat).
Definition fast_complex xs := fst (complex_entry xs).

Theorem at_most_one_pair_fallback xs : (snd (pair_entry xs)<=1)%nat.
Proof.
  unfold pair_entry. destruct (length_ok xs); [destruct (finiteb (D64 xs)&&finiteb (E64 (map snd xs)))|];
    cbn; lia.
Qed.
Theorem at_most_one_complex_fallback xs : (snd (complex_entry xs)<=1)%nat.
Proof.
  unfold complex_entry. destruct (length_ok xs); [destruct (finiteb (C64 xs))|]; cbn; lia.
Qed.

Theorem pair_D_selection xs :
  fst (fast_pair xs)=
    if length_ok xs && finiteb (D64 xs) then D64 xs else distance64 xs.
Proof.
  unfold fast_pair,pair_entry,distance_energy64.
  destruct (length_ok xs), (finiteb (D64 xs)), (finiteb (E64 (map snd xs)));
    reflexivity.
Qed.
Theorem pair_E_selection xs :
  snd (fast_pair xs)=
    if length_ok xs && finiteb (E64 (map snd xs))
    then E64 (map snd xs) else sum_squares64 (map snd xs).
Proof.
  unfold fast_pair,pair_entry,distance_energy64.
  destruct (length_ok xs), (finiteb (D64 xs)), (finiteb (E64 (map snd xs)));
    reflexivity.
Qed.

Theorem E_output_independent xs zs :
  map snd xs=map snd zs -> snd (fast_pair xs)=snd (fast_pair zs).
Proof.
  intros Y. rewrite !pair_E_selection.
  assert (L : length xs=length zs).
  { pose proof (f_equal (@length f64) Y). now rewrite !map_length in H. }
  unfold length_ok. rewrite L,Y. reflexivity.
Qed.

Theorem complex_selection xs :
  fast_complex xs=
    if length_ok xs && finiteb (C64 xs) then C64 xs else complex64 xs.
Proof.
  unfold fast_complex,complex_entry.
  destruct (length_ok xs), (finiteb (C64 xs)); reflexivity.
Qed.

Theorem D_invalid_uses_owner xs : finiteb (D64 xs)=false ->
  fst (fast_pair xs)=distance64 xs.
Proof. intros F. rewrite pair_D_selection,F,andb_false_r. reflexivity. Qed.
Theorem E_invalid_uses_owner xs : finiteb (E64 (map snd xs))=false ->
  snd (fast_pair xs)=sum_squares64 (map snd xs).
Proof. intros F. rewrite pair_E_selection,F,andb_false_r. reflexivity. Qed.
Theorem C_invalid_uses_owner xs : finiteb (C64 xs)=false ->
  fast_complex xs=complex64 xs.
Proof. intros F. rewrite complex_selection,F,andb_false_r. reflexivity. Qed.

Lemma pair_nan_reject term xs :
  (forall p,either_nan p=true -> isnan (term p)=true) ->
  existsb either_nan xs=true -> finiteb (core term xs)=false.
Proof.
  intros T N. destruct (finiteb (core term xs)) eqn:F; [|reflexivity].
  exfalso. pose proof (core_finite_terms term xs F) as All.
  apply existsb_exists in N as [p [P N]].
  rewrite Forall_forall in All.
  exact (nan_not_finite _ (T p N) (All p P)).
Qed.

Theorem fast_D_original_nan xs v :
  existsb either_nan xs=true ->
  first_nan (map fst xs) (map snd xs)=Some v ->
  fst (fast_pair xs)=v.
Proof.
  intros N V. rewrite D_invalid_uses_owner.
  - apply distance_nan; assumption.
  - exact (pair_nan_reject distance_term64 xs distance_term_nan N).
Qed.
Theorem fast_C_original_nan xs v :
  existsb either_nan xs=true ->
  first_nan (map fst xs) (map snd xs)=Some v ->
  fast_complex xs=v.
Proof.
  intros N V. rewrite C_invalid_uses_owner.
  - apply complex_nan; assumption.
  - exact (pair_nan_reject complex_term64 xs complex_term_nan N).
Qed.

Theorem failed_length_uses_owner xs : length_ok xs=false ->
  fast_pair xs=distance_energy64 xs /\ fast_complex xs=complex64 xs.
Proof.
  intros L. unfold fast_pair,pair_entry,fast_complex,complex_entry.
  rewrite L. split; reflexivity.
Qed.

Local Transparent reduction_tree.
Theorem empty_fast_outputs :
  bits_of_b64 (fst (fast_pair []))=0%Z /\
  bits_of_b64 (snd (fast_pair []))=0%Z /\
  bits_of_b64 (fast_complex [])=0%Z.
Proof. vm_compute. repeat split; reflexivity. Qed.
Local Opaque reduction_tree.

Print Assumptions checked_length_bound.
Print Assumptions D64_bound.
Print Assumptions E_output_independent.
Print Assumptions D_invalid_uses_owner.
Print Assumptions fast_D_original_nan.
Print Assumptions empty_fast_outputs.
