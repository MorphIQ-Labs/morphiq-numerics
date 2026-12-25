(** A count of representable steps, including binade crossings. The
    hypotheses are on the magnitude BEFORE the kernel's final addition
    rounds. No assumption that a root stays away from a midpoint. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core.
From Binary64 Require Import Binary64Add RoundingGaps.
Open Scope R_scope.

Definition qu := /9007199254740992.

Lemma quantile_gap a b : fmtF a -> fmtF b -> 0 < a -> a < b ->
  qu * b <= b - a.
Proof.
  intros Fa Fb Pa Lt.
  pose proof (proj2 (relative_gaps b Fb ltac:(lra))) as H.
  pose proof (pred_ge_gt radix2 (FLT_exp emin prec) a b Fa Fb Lt) as G.
  change (bpow radix2 (-53)) with qu in H. unfold qu in *. lra.
Qed.

Lemma quantile_lower x a : 0 < x -> fmtF a -> rndF x < a ->
  x + qu * a / 2 <= a.
Proof.
  intros Px Fa L.
  pose proof (round_N_pt radix2 (FLT_exp emin prec) ne x) as [F N].
  specialize (N a Fa).
  assert (P : 0 <= rndF x).
  { rewrite <- (round_0 radix2 (FLT_exp emin prec) (Znearest ne)).
    apply round_le; auto with typeclass_instances; lra. }
  assert (G : qu * a <= a - rndF x).
  { destruct P as [P|P].
    - exact (quantile_gap _ _ F Fa P L).
    - unfold qu; lra. }
  pose proof (Rle_abs (rndF x-x)). pose proof (Rle_abs (x-rndF x)).
  rewrite (Rabs_minus_sym (rndF x) x), (Rabs_minus_sym a x) in N.
  destruct (Rle_dec x a).
  - rewrite (Rabs_left1 (x-a)) in N by lra. lra.
  - rewrite (Rabs_pos_eq (x-a)) in N by lra. lra.
Qed.

Lemma quantile_upper y a : 0 < a -> fmtF a -> a < rndF y ->
  a + qu * a / 2 <= y.
Proof.
  intros Pa Fa L.
  pose proof (round_N_pt radix2 (FLT_exp emin prec) ne y) as [F N].
  pose proof (quantile_gap _ _ Fa F Pa L) as G.
  specialize (N a Fa).
  pose proof (Rle_abs (rndF y-y)).
  unfold qu in *.
  destruct (Rle_dec y a).
  - rewrite (Rabs_pos_eq (a-y)) in N by lra. lra.
  - rewrite (Rabs_left1 (a-y)) in N by lra. lra.
Qed.

(** The strong result cannot skip even one representable number. *)
Theorem quantile_strong_steps root v :
  0 < root -> Rabs (v-root) <= qu * root / 2 ->
  forall a, fmtF a ->
  ~ (rndF root < a < rndF v \/ rndF v < a < rndF root).
Proof.
  intros P E a Fa H. apply Rabs_le_inv in E. unfold qu in E.
  assert (V : 0 < v) by lra.
  destruct H as [[L U]|[L U]];
    [pose proof (quantile_lower _ _ P Fa L) as A |
     pose proof (quantile_lower _ _ V Fa L) as A];
    unfold qu in A;
    pose proof (quantile_upper _ a ltac:(lra) Fa U) as B;
    unfold qu in B; lra.
Qed.

(** Even in the tails the same four-step conclusion suffices. *)
Theorem quantile_fast_steps root v :
  0 < root -> Rabs (v-root) <= 15 * qu * root / 4 ->
  forall a b c d, fmtF a -> fmtF b -> fmtF c -> fmtF d ->
  a < b -> b < c -> c < d ->
  ~ ((rndF root < a /\ d < rndF v) \/ (rndF v < a /\ d < rndF root)).
Proof.
  intros P E a b c d Fa Fb Fc Fd Ab Bc Cd H.
  apply Rabs_le_inv in E. unfold qu in E.
  assert (V : 0 < v) by lra.
  destruct H as [[L U]|[L U]];
    [pose proof (quantile_lower _ _ P Fa L) as A |
     pose proof (quantile_lower _ _ V Fa L) as A];
    unfold qu in A;
    pose proof (quantile_upper _ d ltac:(lra) Fd U) as D;
    pose proof (quantile_gap _ _ Fa Fb ltac:(lra) Ab);
    pose proof (quantile_gap _ _ Fb Fc ltac:(lra) Bc);
    pose proof (quantile_gap _ _ Fc Fd ltac:(lra) Cd);
    unfold qu in *; lra.
Qed.
