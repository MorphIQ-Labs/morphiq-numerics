(** Auxiliary integer comparisons for the admitted ARM reference graphs.
    H is an intermediate envelope, not an implementation of a public API. *)
From Coq Require Import ZArith Lia.
Open Scope Z_scope.

Definition H n :=
  if n <? 16 then
    if n <=? 1 then 1 else
    if n <=? 2 then 2 else
    if n <=? 4 then 3 else
    if n <=? 8 then 4 else 5
  else (n+15)/16+4.
Definition hd n := if n <? 32 then n else 2*(n/32)+4+n mod 32.
Definition hz n := if n <? 8 then 2*n else 2*(n/8)+3+2*(n mod 8).

Lemma div_bounds n d : 0 < d ->
  n = d*(n/d)+n mod d /\ 0 <= n mod d < d.
Proof. intros D. split; [apply Z.div_mod; lia | apply Z.mod_pos_bound; lia]. Qed.

Ltac small_H :=
  repeat match goal with
  | |- context [if ?a <=? ?b then _ else _] =>
      destruct (Z.leb_spec a b)
  | |- context [if ?a <? ?b then _ else _] =>
      destruct (Z.ltb_spec a b)
  end.

Lemma H_le_n n : 0 < n -> H n <= n.
Proof.
  intros N. unfold H. small_H; try lia.
  destruct (div_bounds (n+15) 16 ltac:(lia)) as [D R]. lia.
Qed.

Theorem energy_depth_le_reference n : 0 < n -> H n <= hd n.
Proof.
  intros N. unfold hd. destruct (Z.ltb_spec n 32).
  - apply H_le_n, N.
  - unfold H. destruct (Z.ltb_spec n 16); [lia |].
    destruct (div_bounds n 32 ltac:(lia)) as [D R].
    destruct (div_bounds (n+15) 16 ltac:(lia)) as [C S].
    destruct (Z.eq_dec (n mod 32) 0).
    + lia.
    + nia.
Qed.

Theorem complex_depth_le_flat n : 0 < n -> H n+1 <= hd (2*n).
Proof.
  intros N. unfold hd. destruct (Z.ltb_spec (2*n) 32).
  - pose proof (H_le_n n N). lia.
  - unfold H. destruct (Z.ltb_spec n 16); [lia |].
    destruct (div_bounds (2*n) 32 ltac:(lia)) as [D R].
    destruct (div_bounds (n+15) 16 ltac:(lia)) as [C S].
    assert (1 <= (2*n)/32) by lia.
    destruct (Z.eq_dec ((2*n) mod 32) 0); nia.
Qed.

Theorem complex_depth_le_split n : 0 < n -> H n+1 <= hd n+1.
Proof. intros N. pose proof (energy_depth_le_reference n N). lia. Qed.

Theorem complex_depth_le_conjugate n : 0 < n -> H n+1 <= hz n.
Proof.
  intros N. unfold hz. destruct (Z.ltb_spec n 8).
  - pose proof (H_le_n n N). lia.
  - destruct (div_bounds n 8 ltac:(lia)) as [D R].
    unfold H. destruct (Z.ltb_spec n 16).
    + small_H; lia.
    + destruct (div_bounds (n+15) 16 ltac:(lia)) as [C S].
      assert (2 <= n/8) by lia.
      assert ((n+15)/16 <= n/8) by lia.
      lia.
Qed.

Theorem distance_depth_le_reference n : 0 < n -> H n+2 <= hd n+2.
Proof. intros N. pose proof (energy_depth_le_reference n N). lia. Qed.
