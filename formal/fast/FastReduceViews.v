From Coq Require Import Reals ZArith Lia List Bool.
From Binary64 Require Import IEEE64 Reduce Energy ReductionBatch.
Require Import FastReduceBinary FastReduceEntry.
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

Print Assumptions invalid_shape_preserves_output.
Print Assumptions paired_row_length.
Print Assumptions row_result_independent.
Print Assumptions accepted_read_bounds.
Print Assumptions combine_pair_projections.
Print Assumptions borrowed_pair_row_entry_equivalent.
