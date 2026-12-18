(** Complex energy over q full blocks of 32 pairs. A chain starts at
    each of 64 flattened components. Level one combines real and
    imaginary residues, and the remaining levels join adjacent pairs.
    p i denotes the exact square at original flattened index i. *)
From Coq Require Import Reals ZArith Lia List.
From Binary64 Require Import Reduce Energy.
Require Import FastReduceGraph FastReduceTree FastReduceReferences
  FastReduceReferenceTargets FastReduceReferenceBounds.
Open Scope R_scope.

Definition fused_components q p := merge 6 (uniform q 64 p) 0.

Lemma fused_merge_target s :
  target (merge 6 s 0) =
  total (map (fun r => target (s (Z.of_nat r))) (seq 0 64)).
Proof.
  cbn [merge]. rewrite !sadd_target.
  cbn [seq map total Z.of_nat].
  repeat match goal with
  | |- context [s ?i] =>
    let j := eval vm_compute in i in progress (change (s i) with (s j))
  end.
  ring.
Qed.

Theorem fused_components_bound q p :
  (0<q)%nat -> (forall i,0<=p i) -> INR (q+6)*u<1 ->
  let t:=indexed_sum (64*q) 0 1 p in
  Rabs(value (fused_components q p)-t)<=gamma (q+6)*t+allowance (q+6) (64*q).
Proof.
  intros Q P H. cbn zeta. unfold fused_components.
  assert (D : depth (merge 6 (uniform q 64 p) 0) = (q+6)%nat).
  { apply equal_depth_merge; [exact Q|].
    intros r. unfold uniform. rewrite chain_depth. cbn [depth]. lia. }
  assert (M : products (merge 6 (uniform q 64 p) 0) = (64*q)%nat).
  { change (products (merge 6 (uniform q 64 p) 0) = (Nat.pow 2 6*q)%nat).
    apply merge_count_uniform. intros r. unfold uniform.
    rewrite chain_count. cbn [products]. lia. }
  pose proof (positive_graph_bound _ (merge_positive 6 _ (uniform_positive q 64 p P) 0)) as E.
  rewrite D, M, fused_merge_target in E.
  rewrite <- uniform_original_target. exact (E H).
Qed.

(** The software square-add puts the larger operand on the common grid
    as an even integer 2*b. The smaller is n/d, d a positive power of
    two. Jamming the discarded bits into the low bit preserves each
    comparison with an even grid boundary, including equality at a tie. *)
Local Open Scope Z_scope.

Definition align_odd (n d : Z) :=
  let k := n / d in
  if n mod d =? 0 then k else if Z.even k then k + 1 else k.

Theorem align_odd_boundaries b n d h :
  0 < d ->
  let m := 2*b + align_odd n d in
  let exact := 2*b*d + n in
  (m < 2*h <-> exact < 2*h*d) /\
  (m = 2*h <-> exact = 2*h*d) /\
  (m > 2*h <-> exact > 2*h*d).
Proof.
  intros D. cbn zeta. unfold align_odd.
  pose proof (Z.div_mod n d ltac:(lia)) as E.
  pose proof (Z.mod_pos_bound n d D) as R.
  destruct (Z.eqb_spec (n mod d) 0).
  - nia.
  - destruct (Z.even (n / d)) eqn:F.
    + apply Z.even_spec in F. destruct F as [k H]. rewrite H in E |- *.
      destruct (Z_le_gt_dec (b+k+1) h); nia.
    + assert (Z.odd (n / d) = true) as O by
        (rewrite <- Z.negb_even, F; reflexivity).
      apply Z.odd_spec in O. destruct O as [k H]. rewrite H in E |- *.
      destruct (Z_le_gt_dec (b+k+1) h); nia.
Qed.
