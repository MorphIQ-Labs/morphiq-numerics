(** The remaining cells of [log_diff_exp]'s special-value table
    (docs/log_space.md §1): [b > a] with an infinite operand gives NaN.
    LogDiffExp.v covers the other cells. *)

From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64.
Require Import LnEntry LogDiffExp.

Theorem log_diff_exp_infinite_subtrahend a : finite a -> log_diff_exp a ld_pos = lf_nan.
Proof. destruct a as [s | s | | s m e H]; try discriminate; intros _; destruct s; lazy; reflexivity. Qed.

Theorem log_diff_exp_zero_minuend b : finite b -> log_diff_exp ld_neg b = lf_nan.
Proof. destruct b as [s | s | | s m e H]; try discriminate; intros _; destruct s; lazy; reflexivity. Qed.

Theorem log_diff_exp_opposite_infinities : log_diff_exp ld_neg ld_pos = lf_nan.
Proof. vm_compute. reflexivity. Qed.
