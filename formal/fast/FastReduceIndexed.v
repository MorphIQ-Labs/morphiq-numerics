(** Direct logical lookup for generic strides: first32 seeds, then ordered
    residue additions. No producer truncation/cycling or arithmetic change. *)
From Coq Require Import ZArith Lia List Bool.
From Binary64 Require Import IEEE64 ReductionBatch.
Require Import FastReduceBinary FastReduceFirstTerm.
Import ListNotations.
Open Scope Z_scope.

Lemma seed_feed_append {A} (xs ys : list A) :
  forall i s, seed_feed i (xs++ys) s =
    seed_feed (i+Z.of_nat (length xs)) ys (seed_feed i xs s).
Proof.
  induction xs as [|a xs IH]; intros i s; cbn [app seed_feed length].
  - now rewrite Z.add_0_r.
  - rewrite IH, Nat2Z.inj_succ.
    replace (i+1+Z.of_nat (length xs)) with (i+Z.succ (Z.of_nat (length xs))) by lia.
    reflexivity.
Qed.

Lemma seed_feed_same_at {A} (xs : list A) i s t r :
  s r=t r -> seed_feed i xs s r=seed_feed i xs t r.
Proof. intros E. rewrite !bucket_correspondence,E. reflexivity. Qed.

Lemma add_bucket_order {A} (xs : list A) :
  forall i s r, tfeed i xs s r=
    fold_left (fun t a=>Tadd t (Tleaf a)) (bucket_order i r xs) (s r).
Proof.
  induction xs as [|a xs IH]; intros i s r; cbn [tfeed bucket_order fold_left].
  - reflexivity.
  - rewrite IH. unfold tupdate. destruct (r =? i mod 32); reflexivity.
Qed.

Lemma populated_seed_feed_is_add {A} (xs : list A) i s r :
  s r<>Tzero -> seed_feed i xs s r=tfeed i xs s r.
Proof.
  intros N. rewrite bucket_correspondence,add_bucket_order.
  apply populated_bucket_adds; exact N.
Qed.

Lemma bucket_outside {A} (xs : list A) :
  forall i r, (r<0 \/ 32<=r) -> bucket_order i r xs=[].
Proof.
  induction xs as [|a xs IH]; intros i r R; cbn [bucket_order]; auto.
  assert (M : 0<=i mod 32<32) by (apply Z.mod_pos_bound; lia).
  destruct (r =? i mod 32) eqn:E.
  - apply Z.eqb_eq in E. lia.
  - apply IH; exact R.
Qed.

Lemma bucket_before_prefix {A} (xs : list A) :
  forall i r, 0<=i -> i+Z.of_nat (length xs)<=32 -> r<i ->
    bucket_order i r xs=[].
Proof.
  induction xs as [|a xs IH]; intros i r I N R; cbn [bucket_order]; auto.
  cbn [length] in N. rewrite Nat2Z.inj_succ in N.
  rewrite Z.mod_small by lia.
  destruct (r =? i) eqn:E.
  - apply Z.eqb_eq in E. lia.
  - apply IH; lia.
Qed.

Lemma bucket_prefix_nth {A} (xs : list A) :
  forall i k, 0<=i -> i+Z.of_nat (length xs)<=32 ->
    i+Z.of_nat k<32 ->
    bucket_order i (i+Z.of_nat k) xs =
      match nth_error xs k with Some a=>[a] | None=>[] end.
Proof.
  induction xs as [|a xs IH]; intros i k I N K.
  - destruct k; reflexivity.
  - cbn [length] in N. rewrite Nat2Z.inj_succ in N.
    cbn [bucket_order]. rewrite Z.mod_small by lia.
    destruct k as [|k].
    + cbn [nth_error]. rewrite Z.add_0_r,Z.eqb_refl.
      rewrite bucket_before_prefix by lia. reflexivity.
    + rewrite Nat2Z.inj_succ.
      assert (E : (i+Z.succ (Z.of_nat k) =? i)=false) by (apply Z.eqb_neq; lia).
      rewrite E. cbn [nth_error].
      replace (i+Z.succ (Z.of_nat k)) with (i+1+Z.of_nat k) by lia.
      apply IH; lia.
Qed.

Lemma nth_error_firstn_inside {A} count (xs : list A) k :
  (k<count)%nat -> nth_error (firstn count xs) k=nth_error xs k.
Proof.
  revert xs k. induction count as [|count IH]; intros xs k K; [lia|].
  destruct xs as [|a xs],k as [|k]; cbn; auto.
  apply IH. lia.
Qed.

Definition direct_initial {A} (xs : list A) : tstate A :=
  fun r=>if (0<=?r) && (r<?32) then
    match nth_error xs (Z.to_nat r) with Some a=>Tleaf a | None=>Tzero end
  else Tzero.

Lemma direct_initial_prefix {A} (xs : list A) r :
  direct_initial xs r=seed_feed 0 (firstn 32 xs) tinitial r.
Proof.
  unfold direct_initial. rewrite bucket_correspondence.
  destruct ((0<=?r) && (r<?32)) eqn:R.
  - apply andb_true_iff in R. destruct R as [R0 R32].
    apply Z.leb_le in R0. apply Z.ltb_lt in R32.
    assert (K : (Z.to_nat r<32)%nat).
    { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. }
    assert (N : Z.of_nat (length (firstn 32 xs))<=32).
    { rewrite firstn_length. pose proof (Nat.le_min_l 32 (length xs)). lia. }
    pose proof (bucket_prefix_nth (firstn 32 xs) 0 (Z.to_nat r)
      ltac:(lia) ltac:(lia) ltac:(rewrite Z2Nat.id; lia)) as B.
    rewrite Z2Nat.id,Z.add_0_l in B by lia.
    rewrite B,nth_error_firstn_inside by exact K.
    destruct (nth_error xs (Z.to_nat r)); reflexivity.
  - assert (O : r<0 \/ 32<=r).
    { apply andb_false_iff in R. destruct R as [R|R].
      - apply Z.leb_gt in R. lia.
      - apply Z.ltb_ge in R. lia. }
    rewrite bucket_outside by exact O. reflexivity.
Qed.

Lemma direct_initial_populated {A} (xs : list A) r :
  (32<=length xs)%nat -> 0<=r<32 -> direct_initial xs r<>Tzero.
Proof.
  intros N R. unfold direct_initial.
  assert (B : ((0<=?r) && (r<?32))=true)
    by (apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  rewrite B. destruct (nth_error xs (Z.to_nat r)) eqn:E; [discriminate|].
  apply nth_error_None in E.
  pose proof (Z2Nat.id r ltac:(lia)). lia.
Qed.

Definition indexed_state {A} (xs : list A) :=
  tfeed 32 (skipn 32 xs) (direct_initial xs).

Theorem indexed_state_exact {A} (xs : list A) r :
  indexed_state xs r=seed_feed 0 xs tinitial r.
Proof.
  unfold indexed_state.
  destruct (Nat.lt_ge_cases (length xs) 32) as [Short|Full].
  - rewrite skipn_all2 by lia. cbn [tfeed].
    rewrite direct_initial_prefix,firstn_all2 by lia. reflexivity.
  - destruct (Z_le_dec 0 r) as [R0|R0]; destruct (Z_lt_dec r 32) as [R32|R32].
    + rewrite <- populated_seed_feed_is_add by (apply direct_initial_populated; lia).
      pose proof (seed_feed_append (firstn 32 xs) (skipn 32 xs) 0 tinitial) as Split.
      rewrite firstn_skipn,firstn_length,Nat.min_l in Split by lia.
      cbn in Split. rewrite Split.
      apply seed_feed_same_at. apply direct_initial_prefix.
    + rewrite add_bucket_order,bucket_outside by lia.
      cbn [fold_left]. rewrite direct_initial_prefix,bucket_correspondence,bucket_outside by lia.
      rewrite bucket_correspondence,bucket_outside by lia. reflexivity.
    + rewrite add_bucket_order,bucket_outside by lia.
      cbn [fold_left]. rewrite direct_initial_prefix,bucket_correspondence,bucket_outside by lia.
      rewrite bucket_correspondence,bucket_outside by lia. reflexivity.
    + rewrite add_bucket_order,bucket_outside by lia.
      cbn [fold_left]. rewrite direct_initial_prefix,bucket_correspondence,bucket_outside by lia.
      rewrite bucket_correspondence,bucket_outside by lia. reflexivity.
Qed.

Lemma merge_pointwise {A} depth (s t : tstate A) :
  (forall r,s r=t r) -> forall start,tmerge depth s start=tmerge depth t start.
Proof.
  intros E. induction depth; intros start; cbn [tmerge]; auto.
  now rewrite !IHdepth.
Qed.
Theorem indexed_graph_exact {A} (xs : list A) :
  tmerge 5 (indexed_state xs) 0=tmerge 5 (seed_feed 0 xs tinitial) 0.
Proof. apply merge_pointwise. apply indexed_state_exact. Qed.
Corollary indexed_evaluation_exact {A} term (xs : list A) :
  evaluate term (tmerge 5 (indexed_state xs) 0)=seeded_core term xs.
Proof. unfold seeded_core. now rewrite indexed_graph_exact. Qed.

Theorem direct_lookup_safe v r c limit :
  checked_extent v -> (length (storage v)<=limit)%nat ->
  (r<row_count v)%nat -> (c<column_count v)%nat ->
  (offset v r c<length (storage v) /\ offset v r c<limit)%nat.
Proof. intros E L R C. pose proof (checked_offset v r c E R C). lia. Qed.

Print Assumptions indexed_state_exact.
Print Assumptions indexed_evaluation_exact.
Print Assumptions direct_lookup_safe.
