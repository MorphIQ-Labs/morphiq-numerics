(** The derivative floor and polynomial residual on the enlarged domain,
    replayed from the exact degree-19 witnesses. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Coquelicot Require Import Coquelicot.
Require Import QuantileAnalytic QuantilePolynomial QuantileWitnesses
  QuantileBounds QuantileCells.
Open Scope Z_scope.

Definition qwitness i := nth i quantile_witnesses nil.
Definition qb i := if qtail i then 2^(252+Z.of_nat ((i-23)/16)) else 0.

Lemma quantile_witness_check i : (i < 159)%nat ->
  zprcheck (qwitness i) (qb i) = true.
Proof.
  assert (H : forallb (fun j => zprcheck (qwitness j) (qb j)) (seq 0 159) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. intro I. apply H. apply in_seq. lia.
Qed.

Open Scope R_scope.
Definition qradius (tail : bool) := if tail then 1+ /35184372088832 else 1.

Theorem quantile_witness_residual i W :
  (i < 159)%nat ->
  (forall x, derivable_pt_lim W x (-qreal (qb i)*W x) /\ 0 < W x) ->
  let a := qwitness i in
  quantile_residual_bound (qP a) (qP (zpder a)) (qP (zpder (zpder a))) W
    (qreal (qb i)) (qradius (qtail i)).
Proof.
  intros I D a. apply quantile_residual_ok.
  - apply quantile_witness_check. exact I.
  - unfold qradius,zr. destruct (qtail i); lra.
  - intros x _. apply D.
Qed.
