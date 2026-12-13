(** [asinh] of a signed zero is that zero: the sign is the argument's. *)
From Coq Require Import ZArith.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
Require Import AsinhKernel.

Theorem asinh_entry_signed_zeros s :
  asinh_entry (B754_zero 53%Z 1024%Z s) = B754_zero 53%Z 1024%Z s.
Proof. destruct s; vm_compute; reflexivity. Qed.
