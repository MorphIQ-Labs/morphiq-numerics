From Coq Require Import ZArith Lia.
Require Import FastReduceArmDepths FastReduceDepths.
Open Scope Z_scope.

Definition occupancy n r := Z.max 0 ((n+31-r)/32).
Definition ceil32 n := (n+31)/32.

Theorem residue_owns_exactly n r k :
  0 <= n -> 0 <= r < 32 -> 0 <= k ->
  (k < occupancy n r <-> 32*k+r < n).
Proof.
  intros N R K. unfold occupancy.
  destruct (div_bounds (n+31-r) 32 ltac:(lia)) as [D M].
  assert (0 <= (n+31-r)/32) by lia.
  rewrite Z.max_r by lia. lia.
Qed.

Theorem every_index_owned n i : 0 <= i < n ->
  0 <= i mod 32 < 32 /\
  0 <= i/32 < occupancy n (i mod 32) /\
  i = 32*(i/32)+i mod 32.
Proof.
  intros I. destruct (div_bounds i 32 ltac:(lia)) as [D M].
  assert (0 <= i/32) by lia.
  split; [exact M |]. split; [split; [lia |] | exact D].
  apply (proj2 (residue_owns_exactly n (i mod 32) (i/32)
    ltac:(lia) M ltac:(lia))). lia.
Qed.

Theorem no_duplicate_ownership i j :
  i/32 = j/32 -> i mod 32 = j mod 32 -> i=j.
Proof.
  intros Q R.
  destruct (div_bounds i 32 ltac:(lia)) as [I _].
  destruct (div_bounds j 32 ltac:(lia)) as [J _]. lia.
Qed.

Theorem residue_order r k l : k < l -> 32*k+r < 32*l+r.
Proof. lia. Qed.

Lemma occupancy_bound n r : 0 <= n -> 0 <= r ->
  0 <= occupancy n r <= ceil32 n.
Proof.
  intros N R. unfold occupancy, ceil32.
  destruct (div_bounds (n+31-r) 32 ltac:(lia)) as [D M].
  destruct (div_bounds (n+31) 32 ltac:(lia)) as [C S].
  split; [apply Z.le_max_l | apply Z.max_lub; lia].
Qed.

Definition merge_depth a b :=
  if a =? 0 then b else if b =? 0 then a else Z.max a b+1.

Fixpoint balanced_depth (levels : nat) n start :=
  match levels with
  | O => occupancy n start
  | S k => merge_depth (balanced_depth k n start)
      (balanced_depth k n (start+2^(Z.of_nat k)))
  end.

Lemma merge_depth_bound a b h :
  0 <= a <= h -> 0 <= b <= h -> 0 <= merge_depth a b <= h+1.
Proof.
  intros A B. unfold merge_depth.
  destruct (Z.eqb_spec a 0); [lia |].
  destruct (Z.eqb_spec b 0); [lia |].
  pose proof (Z.le_max_l a b). pose proof (Z.le_max_r a b).
  assert (Z.max a b <= h) by (apply Z.max_lub; lia). lia.
Qed.

Lemma balanced_depth_bound levels n start : 0 <= n -> 0 <= start ->
  0 <= balanced_depth levels n start <= ceil32 n+Z.of_nat levels.
Proof.
  revert start. induction levels as [|k IH]; intros start N S.
  - simpl. pose proof (occupancy_bound n start N S). lia.
  - simpl balanced_depth.
    pose proof (IH start N S) as A.
    assert (P : 0 <= 2^Z.of_nat k) by (apply Z.pow_nonneg; lia).
    pose proof (IH (start+2^Z.of_nat k) N ltac:(lia)) as B.
    pose proof (merge_depth_bound _ _ _ A B) as M.
    rewrite Nat2Z.inj_succ. lia.
Qed.

Ltac small_cases n k fuel :=
  lazymatch fuel with
  | O => lia
  | S ?rest =>
    let E := fresh "case" in
    destruct (Z.eq_dec n k) as [E|E];
    [subst n; vm_compute; reflexivity |
     assert (k < n) by lia; small_cases n (k+1) rest]
  end.

Theorem short_depth n : 0 <= n < 32 -> balanced_depth 5 n 0 = K n.
Proof. intros N. small_cases n 0%Z 32%nat. Qed.

Theorem thirtytwo_depth n : 0 < n -> balanced_depth 5 n 0 <= K n.
Proof.
  intros N. destruct (Z_lt_ge_dec n 32).
  - rewrite short_depth by lia. lia.
  - pose proof (balanced_depth_bound 5 n 0 ltac:(lia) ltac:(lia)).
    unfold FastReduceDepths.K.
    destruct (Z.leb_spec n 0); [lia |].
    destruct (Z.ltb_spec n 32); [lia |].
    unfold ceil32 in *. cbn [Z.of_nat] in *. lia.
Qed.

Theorem empty_depth : balanced_depth 5 0 0=0.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions residue_owns_exactly.
Print Assumptions every_index_owned.
Print Assumptions thirtytwo_depth.
