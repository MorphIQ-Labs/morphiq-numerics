(** Check the ODE scale and tail floor against the index. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Coquelicot Require Import Coquelicot.
From Flocq Require Import Core.
From Binary64 Require Import IEEE64.
Require Import QuantileAnalytic QuantilePolynomial QuantileReplay QuantileShape
  QuantileBounds QuantileAnchors QuantileCells QuantileRange QuantileRounding
  QuantileProjection QuantileIEEE NormalTailAnalytic.
Open Scope Z_scope.

Definition qgeometry i :=
  (0 <? qh128 i) &&
  (if qtail i then (128*qb i =? qh128 i*qden) &&
     (100*qden <=? qbase (qrow i) (qmedian i)) && negb (qmedian i)
   else (qb i =? 0) && (qh128 i <=? 4)).

Lemma qgeometry_check i : (i < 159)%nat -> qgeometry i = true.
Proof.
  assert (H : forallb qgeometry (seq 0 159) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. intro I. apply H. apply in_seq. lia.
Qed.

Open Scope R_scope.
