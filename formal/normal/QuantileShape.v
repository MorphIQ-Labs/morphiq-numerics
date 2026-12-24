(** Range, projection and sensitivity checks on the same index as the
    actual IEEE table. The median lower bound is on P(t)/t. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core.
From Binary64 Require Import IEEE64.
Require Import QuantilePolynomial QuantileProjection QuantileCells QuantileBounds
  QuantileIEEE QuantileWitnesses QuantileRounding.
Import ListNotations.
Local Open Scope Z_scope.

Definition qfactor i := 35+2*Z.of_nat ((i-23) mod 16).
Definition qshape a c med tail k :=
  let u := if med : bool then tl a else a in
  let v := zpadd (zpder a) [-qz c 1%nat] in
  Nat.leb (length a) 20 && (if med then hd 0 a =? 0 else true) &&
  (10*qbase c med + 1001*zpnorm (tl u) <=? 1000*hd 0 u) &&
  (if tail : bool then
    (10000*k*qz c 1%nat <=? 125*qbase c med) &&
    Nat.leb (length v) 20 && (100100*zpnorm v <=? qbase c med)
   else (1001*zpnorm a <=? 1200*qden)).
Definition qproof i :=
  let a := nth i quantile_witnesses nil in let c := qrow i in
  qprojection a c (qmedian i) true &&
  qprojection a c (qmedian i) false &&
  qshape a c (qmedian i) (qtail i) (qfactor i).

Lemma quantile_shape_check i : (i < 159)%nat -> qproof i = true.
Proof.
  assert (H : forallb qproof (seq 0 159) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. intro I. apply H. apply in_seq. lia.
Qed.
