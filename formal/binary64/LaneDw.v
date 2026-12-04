(** The lanes' double-word helpers (crates/morphiq-numerics/src/lanes/mod.rs),
    operation for operation as the scalar transcriptions of IEEE64Add.v. *)

From Coq Require Import Reals ZArith.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 IEEE64Add LaneModel LaneInt.

Definition dwv := (vec * vec)%type.

Definition vfast_two_sum (a b : vec) : dwv :=
  let s := vshare (vadd a b) in let z := vshare (vsub s a) in (s, vshare (vsub b z)).

Definition vtwo_sum (a b : vec) : dwv :=
  let s := vshare (vadd a b) in let a1 := vshare (vsub s b) in let b1 := vshare (vsub s a1) in
  (s, vshare (vadd (vsub a a1) (vsub b b1))).

Definition vadd_dw (x y : dwv) : dwv :=
  let '(sh, sl) := vtwo_sum (fst x) (fst y) in
  let '(th, tl) := vtwo_sum (snd x) (snd y) in
  let '(vh, vl) := vfast_two_sum sh (vshare (vadd sl th)) in
  vfast_two_sum vh (vshare (vadd tl vl)).

Definition vadd_f64 (x : dwv) (y : vec) : dwv :=
  let '(sh, sl) := vtwo_sum (fst x) y in
  vfast_two_sum sh (vadd (snd x) sl).

Lemma vfast_two_sum_lane a b i :
  (fst (vfast_two_sum a b) i, snd (vfast_two_sum a b) i) = fast_two_sum64 (a i) (b i).
Proof. reflexivity. Qed.

Lemma vtwo_sum_lane a b i :
  (fst (vtwo_sum a b) i, snd (vtwo_sum a b) i) = two_sum64 (a i) (b i).
Proof. reflexivity. Qed.

Lemma vadd_dw_lane x y i :
  (fst (vadd_dw x y) i, snd (vadd_dw x y) i) =
  add64 (fst x i) (snd x i) (fst y i) (snd y i).
Proof. reflexivity. Qed.

Lemma vadd_f64_lane x y i :
  (fst (vadd_f64 x y) i, snd (vadd_f64 x y) i) = add_f64_64 (fst x i) (snd x i) (y i).
Proof. reflexivity. Qed.
