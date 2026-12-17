(** Borrowed storage access for the unchanged fixed-32 tree.
    The only specialization is the checked representation's component stride;
    all arithmetic, residue ownership, ordering and entry selection are reused. *)
From Coq Require Import ZArith Lia List.
From Binary64 Require Import IEEE64 Reduce ReductionBatch.
Require Import FastReduceArmDepths FastReduceEntry FastReduceViews.
Import ListNotations.

Lemma nth_after_skip {A} start index (xs : list A) d :
  nth index (skipn start xs) d = nth (start+index) xs d.
Proof.
  revert xs. induction start; intros xs; [reflexivity|].
  destruct xs as [|x xs]; cbn [skipn Nat.add nth].
  - destruct index; reflexivity.
  - apply IHstart.
Qed.
Lemma nth_before_end {A} count index (xs : list A) d :
  (index<count)%nat -> nth index (firstn count xs) d=nth index xs d.
Proof.
  revert index xs. induction count; intros index xs H; [lia|].
  destruct index, xs; cbn [firstn nth]; try reflexivity.
  apply IHcount. lia.
Qed.

Definition row_span v r :=
  firstn (if Nat.eqb (column_count v) 0 then 0 else
    Nat.pred (column_count v)*column_stride v+1)
    (skipn (r*row_stride v) (storage v)).
Definition span_row v r :=
  map (fun c=>nth (c*column_stride v) (row_span v r) zero)
    (seq 0 (column_count v)).

Theorem span_lookup v r c : (c<column_count v)%nat ->
  nth (c*column_stride v) (row_span v r) zero =
  nth (offset v r c) (storage v) zero.
Proof.
  intros C. unfold row_span,offset.
  destruct (column_count v) as [|n] eqn:N; [lia|].
  cbn [Nat.eqb Nat.pred]. rewrite nth_before_end by nia.
  apply nth_after_skip.
Qed.
Theorem span_row_identity v r : span_row v r=row v r.
Proof.
  unfold span_row,row. apply map_ext_in. intros c H.
  apply in_seq in H. apply span_lookup. lia.
Qed.
Theorem checked_span_end v r : checked_extent v ->
  (r<row_count v)%nat -> (0<column_count v)%nat ->
  (r*row_stride v+Nat.pred (column_count v)*column_stride v+1<=length (storage v))%nat.
Proof.
  intros E R C.
  pose proof (checked_offset v r (Nat.pred (column_count v)) E R ltac:(lia)).
  unfold offset in *. lia.
Qed.
Theorem same_entry_from_borrowed_spans real imaginary r :
  fast_complex (combine (span_row real r) (span_row imaginary r)) =
  fast_complex (combine (row real r) (row imaginary r)).
Proof. now rewrite !span_row_identity. Qed.
Theorem zero_stride_repeats v r c :
  column_stride v=0%nat -> (c<column_count v)%nat ->
  nth (c*column_stride v) (row_span v r) zero =
  nth (r*row_stride v) (storage v) zero.
Proof. intros S C. rewrite span_lookup by exact C. unfold offset. rewrite S. f_equal. lia. Qed.

Open Scope Z_scope.
Definition span_size n stride := (n-1)*stride+1.
Definition tail_offset n stride :=
  if Z.eqb (n mod 32) 0 then None else Some (32*(n/32)*stride).

Theorem stride_iteration_count n s : 0<n -> 0<s ->
  (span_size n s-1)/s+1=n.
Proof.
  intros N S. unfold span_size.
  replace ((n-1)*s+1-1) with ((n-1)*s) by ring.
  rewrite Z.div_mul by lia. lia.
Qed.
Theorem stride_index_in_span n s i : 0<n -> 0<s -> 0<=i ->
  (i*s<span_size n s <-> i<n).
Proof. unfold span_size. intros. nia. Qed.
Theorem logical_partition n : 0<=n ->
  0<=n/32 /\ 0<=n mod 32<32 /\ n=32*(n/32)+n mod 32.
Proof.
  intros N. pose proof (Z.div_pos n 32 N ltac:(lia)).
  destruct (div_bounds n 32 ltac:(lia)) as [D M].
  tauto.
Qed.
Theorem logical_block_extent n s b : 0<n -> 0<s -> 0<=b<n/32 ->
  0<=32*b*s /\ 32*b*s+(31*s+1)<=span_size n s.
Proof.
  intros N S B. destruct (logical_partition n ltac:(lia)) as [Q [R D]].
  unfold span_size. split; nia.
Qed.
Theorem terminal_block_needs_no_partner n s : 0<n -> 0<s -> n mod 32=0 ->
  32*(n/32-1)*s+(31*s+1)=span_size n s.
Proof.
  intros N S R. destruct (logical_partition n ltac:(lia)) as [Q [M D]].
  unfold span_size. nia.
Qed.
Theorem empty_tail_forms_no_offset n s : n mod 32=0 -> tail_offset n s=None.
Proof. intros R. unfold tail_offset. now rewrite R. Qed.
Theorem nonempty_tail_starts_in_span n s : 0<=n -> 0<s -> n mod 32<>0 ->
  tail_offset n s=Some (32*(n/32)*s) /\
  0<=32*(n/32)*s<span_size n s.
Proof.
  intros N S R. unfold tail_offset. destruct (Z.eqb_spec (n mod 32) 0); [contradiction|].
  split; [reflexivity|].
  destruct (logical_partition n N) as [Q [M D]]. unfold span_size. nia.
Qed.
Theorem chunk_address start stride block lane :
  start+block*(32*stride)+lane*stride=start+(32*block+lane)*stride.
Proof. ring. Qed.
Theorem logical_chunk_residue block lane : 0<=lane<32 ->
  (32*block+lane) mod 32=lane.
Proof.
  intros L. replace (32*block+lane) with (lane+block*32) by ring.
  rewrite Z.mod_add by lia. apply Z.mod_small,L.
Qed.
Theorem chunk_order b b' j j' : 0<=j<32 -> 0<=j'<32 -> b<b' ->
  32*b+j<32*b'+j'.
Proof. lia. Qed.
Theorem tail_address start stride q lane :
  start+(32*q)*stride+lane*stride=start+(32*q+lane)*stride.
Proof. ring. Qed.

Theorem complete_columns n q : (32*q<=n)%nat ->
  seq 0 (32*q) ++ seq (32*q) (n-32*q)=seq 0 n.
Proof.
  intros Q. pose proof (seq_app (32*q) (n-32*q) 0) as E.
  replace (32*q+(n-32*q))%nat with n in E by lia.
  exact (eq_sym E).
Qed.

Definition component_block {A} (storage : list A) block stride :=
  firstn (31*stride+1) (skipn (32*block*stride) storage).
Theorem block_component_lookup {A} (storage : list A) block stride lane d :
  (lane<32)%nat ->
  nth (lane*stride) (component_block storage block stride) d =
  nth ((32*block+lane)*stride) storage d.
Proof.
  intros L. unfold component_block.
  rewrite nth_before_end by nia. rewrite nth_after_skip.
  f_equal. nia.
Qed.
Theorem borrowed_block_original_lookup v r b j :
  (j<32)%nat -> (32*b+j<column_count v)%nat ->
  nth (j*column_stride v) (component_block (row_span v r) b (column_stride v)) zero =
  nth (offset v r (32*b+j)) (storage v) zero.
Proof.
  intros J C. rewrite block_component_lookup by exact J.
  apply span_lookup,C.
Qed.

Print Assumptions same_entry_from_borrowed_spans.
Print Assumptions checked_span_end.
Print Assumptions logical_block_extent.
Print Assumptions empty_tail_forms_no_offset.
Print Assumptions nonempty_tail_starts_in_span.
Print Assumptions borrowed_block_original_lookup.
Print Assumptions complete_columns.
