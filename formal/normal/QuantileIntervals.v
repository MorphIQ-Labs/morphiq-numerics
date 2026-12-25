(** Binary64 word intervals of the central and logarithmic cells. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 SignBits LaneModel.
Require Import Quantile QuantileTable QuantileAnchors QuantileBounds QuantileShape.
Import ListNotations.
Open Scope Z_scope.

Definition qstart i :=
  let j := Z.of_nat i in
  if j <? 8 then 1020*2^52+j*2^49
  else if j <? 23 then 1021*2^52+(j-8)*2^48
  else 1024*2^52+(j-23)*2^48.
Definition qstop i :=
  if qmedian i then 1022*2^52 else qstart (S i).
Definition qexponent i :=
  if qtail i then 4-Z.of_nat ((i-23)/16) else if qmedian i then 5 else 7.

Definition qword128 w n :=
  let '(f,z) := qdecode w in f && (128*z =? n*qden).
Definition qinterval i :=
  let m := qm128 i in let h := qh128 i in let k := qexponent i in
  (0 <=? qstart i) && (qstop i <? 2047*2^52) &&
  (16*h <=? m) && (m <=? 1024*128) && (0 <? h) &&
  (-4 <=? k) && (k <=? 7) && (2^(7+k)*h =? 128*128) &&
  qword128 (qstart i) (m-h) &&
  qword128 (qstop i) (if qmedian i then m else m+h) &&
  qword128 (nth 0 (qrow i) 0) m &&
  qword128 (nth 1 (qrow i) 0) (2^(7+k)) &&
  (if qtail i then (m =? (qfactor i-2)*h) && (qfactor i <=? 65) else true).

Theorem quantile_interval_check i : (i < 159)%nat -> qinterval i = true.
Proof.
  assert (H : forallb qinterval (seq 0 159) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. intro I. apply H. apply in_seq. lia.
Qed.

Lemma qdiv_bounds x y : 0 < y -> y*(x/y) <= x < y*(x/y)+y.
Proof.
  intro Y. pose proof (Z.div_mod x y ltac:(lia)).
  pose proof (Z.mod_pos_bound x y Y). lia.
Qed.
Lemma quantile_center_segment w :
  1020*2^52 <= w < 1022*2^52 ->
  let i := Z.to_nat (quantile_center_index w) in
  (i < 23)%nat /\ qstart i <= w < qstop i.
Proof.
  intro W. pose proof (quantile_center_index_ok w W) as I.
  unfold qstop,qmedian,qstart. cbn zeta. rewrite Nat2Z.inj_succ, Z2Nat.id by lia.
  unfold quantile_center_index in *.
  pose proof (qdiv_bounds (w-1020*2^52) (2^49) ltac:(lia)).
  pose proof (qdiv_bounds (w-1021*2^52) (2^48) ltac:(lia)).
  repeat match goal with
  | |- context [(?x <? ?y)%Z] => destruct (Z.ltb_spec x y); try lia
  | |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y); try lia
  end; lia.
Qed.

Lemma quantile_log_segment w : 1024*2^52 <= w < 1032*2^52+8*2^48 ->
  let i := Z.to_nat (quantile_log_index w) in
  (23 <= i < 159)%nat /\ qstart i <= w < qstop i.
Proof.
  intro W. pose proof (quantile_log_index_ok w W) as I.
  change (Z.of_nat (length quantile_cells)) with 159 in I.
  unfold qstop,qmedian,qstart. cbn zeta. rewrite Nat2Z.inj_succ, Z2Nat.id by lia.
  unfold quantile_log_index in *.
  pose proof (qdiv_bounds (w-1024*2^52) (2^48) ltac:(lia)).
  repeat match goal with
  | |- context [(?x <? ?y)%Z] => destruct (Z.ltb_spec x y); try lia
  | |- context [Nat.eqb ?x ?y] => destruct (Nat.eqb_spec x y); try lia
  end; lia.
Qed.
