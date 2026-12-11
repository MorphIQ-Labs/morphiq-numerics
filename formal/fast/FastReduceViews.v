From Coq Require Import Reals ZArith Lia List Bool.
From Binary64 Require Import IEEE64 Reduce Energy ReductionBatch.
Require Import FastReduceBinary FastReduceEntry FastReduceScan.
Import ListNotations.

Definition shape_ok (real imaginary : view) (out : list f64) :=
  Nat.eqb (row_count real) (row_count imaginary) &&
  Nat.eqb (column_count real) (column_count imaginary) &&
  Nat.eqb (length out) (row_count real).

Definition complex_rows real imaginary :=
  map (fun r=>fast_complex (combine (row real r) (row imaginary r)))
    (seq 0 (row_count real)).
Definition checked_rows real imaginary out :=
  if shape_ok real imaginary out then (true,complex_rows real imaginary)
  else (false,out).

Theorem invalid_shape_preserves_output real imaginary out :
  shape_ok real imaginary out=false ->
  checked_rows real imaginary out=(false,out).
Proof. intros H. unfold checked_rows. now rewrite H. Qed.

Theorem accepted_shape real imaginary out : shape_ok real imaginary out=true ->
  row_count real=row_count imaginary /\
  column_count real=column_count imaginary /\
  length out=row_count real.
Proof.
  unfold shape_ok. rewrite !andb_true_iff,!Nat.eqb_eq. tauto.
Qed.

Theorem paired_row_length real imaginary out r :
  shape_ok real imaginary out=true ->
  length (combine (row real r) (row imaginary r))=column_count real.
Proof.
  intros S. destruct (accepted_shape _ _ _ S) as [_ [C _]].
  rewrite combine_length,!row_length,C,Nat.min_id. reflexivity.
Qed.

(** Pointwise lifting has no cross-row state or certificate. *)
Theorem row_result_independent real imaginary r real' imaginary' r' :
  row real r=row real' r' -> row imaginary r=row imaginary' r' ->
  fast_complex (combine (row real r) (row imaginary r)) =
  fast_complex (combine (row real' r') (row imaginary' r')).
Proof. intros R I. now rewrite R,I. Qed.

Theorem accepted_read_bounds real imaginary out r c :
  shape_ok real imaginary out=true ->
  checked_extent real -> checked_extent imaginary ->
  (r<length out)%nat -> (c<column_count real)%nat ->
  (offset real r c<length (storage real) /\
   offset imaginary r c<length (storage imaginary))%nat.
Proof.
  intros S R I Row Col.
  destruct (accepted_shape _ _ _ S) as [Rows [Cols Out]].
  split; apply checked_offset; auto; lia.
Qed.

(** A borrowed standard pair slice and equivalent independently checked
    component rows feed exactly the same list to the selected graph/owner.
    This is representation equality, not floating-point associativity. *)
Lemma combine_pair_projections (pairs : list (f64 * f64)) :
  combine (map fst pairs) (map snd pairs)=pairs.
Proof. induction pairs as [|[re im] rest IH]; cbn; [reflexivity|].
  now rewrite IH. Qed.

Theorem borrowed_pair_row_entry_equivalent real imaginary r pairs :
  row real r=map fst pairs -> row imaginary r=map snd pairs ->
  fast_complex pairs=fast_complex (combine (row real r) (row imaginary r)).
Proof.
  intros R I. rewrite R,I,combine_pair_projections. reflexivity.
Qed.

(** Borrowing row zero of a unit-stride view preserves every logical column. *)
Lemma first_contiguous_row_prefix v :
  checked_extent v -> (0 < row_count v)%nat ->
  column_stride v = 1%nat ->
  row v 0 = firstn (column_count v) (storage v).
Proof.
  intros Ext Rows Stride.
  assert (Bounds : (column_count v <= length (storage v))%nat).
  { destruct (Nat.eq_dec (column_count v) 0) as [Empty|Nonempty]; [lia|].
    pose proof (checked_contiguous_end v 0 Ext Stride Rows ltac:(lia)) as End.
    cbn in End. exact End. }
  unfold row.
  transitivity (map (fun c => nth c (storage v) zero) (seq 0 (column_count v))).
  - apply map_ext. intros c. unfold offset. now rewrite Stride, Nat.mul_1_r.
  - assert (Prefix : forall n xs, (n <= length xs)%nat ->
        map (fun c => nth c xs zero) (seq 0 n) = firstn n xs).
    { induction n as [|n IH]; intros xs Enough; [reflexivity|].
      destruct xs as [|a xs]; [cbn in Enough; lia|].
      cbn [seq map firstn nth]. f_equal.
      rewrite <- seq_shift, map_map. apply IH. cbn in Enough. lia. }
    apply Prefix. exact Bounds.
Qed.

Theorem borrowed_split_scan_entry_equivalent real imaginary :
  checked_extent real -> checked_extent imaginary ->
  (0 < row_count real)%nat -> (0 < row_count imaginary)%nat ->
  column_stride real = 1%nat -> column_stride imaginary = 1%nat ->
  complex_scan_entry
    (combine (firstn (column_count real) (storage real))
             (firstn (column_count imaginary) (storage imaginary))) =
  fast_complex (combine (row real 0) (row imaginary 0)).
Proof.
  intros. rewrite <- !first_contiguous_row_prefix by assumption.
  apply complex_scan_entry_eq.
Qed.

Print Assumptions invalid_shape_preserves_output.
Print Assumptions paired_row_length.
Print Assumptions row_result_independent.
Print Assumptions accepted_read_bounds.
Print Assumptions combine_pair_projections.
Print Assumptions borrowed_pair_row_entry_equivalent.
Print Assumptions first_contiguous_row_prefix.
Print Assumptions borrowed_split_scan_entry_equivalent.
