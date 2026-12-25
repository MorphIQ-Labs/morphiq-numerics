(** Bracket the root uniformly down to the least positive subnormal,
    and prove the regional hypotheses required by the two transfers. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core.
From Interval Require Import Tactic.
Require Import QuantileGaussian QuantileAnchors QuantileAnalytic NormalTailAnalytic
  NormalCentered ErfcxConstants.
Open Scope R_scope.

Lemma qsurvival_zero : normal_tail 0 = /2.
Proof. rewrite normal_tail_complement. unfold normal_center. ring. Qed.

Lemma qsurvival_lt x y : x < y -> normal_tail y < normal_tail x.
Proof.
  intro H. destruct (MVT_cor2 normal_tail (fun z => -quantile_density z) x y H
    (fun t _ => quantile_survival_derivative t)) as [t [E T]].
  pose proof (quantile_density_positive t). nra.
Qed.

Lemma qroot_bracket :
  /8 < normal_tail 1 /\ normal_tail (6/5) < /8 /\
  normal_tail 39 < bpow radix2 (-1074).
Proof.
  assert (A : Rabs (normal_tail 1-16/100) <= 1/100).
  { qanchor_series 16%nat 80%positive. }
  assert (B : Rabs (normal_tail (6/5)-115/1000) <= 1/1000).
  { qanchor_series 16%nat 80%positive. }
  apply Rabs_le_inv in A,B. split; [lra|]. split; [lra|].
  pose proof (quantile_hazard 39 ltac:(lra)).
  assert (C : quantile_density 39 < /2^1074) by
    (unfold quantile_density,inv_sqrt_pi; interval with (i_prec 100)).
  rewrite pow_IZR in C. change (bpow radix2 (-1074)) with (/IZR (2^Z.of_nat 1074)).
  lra.
Qed.

Theorem quantile_root_exists q : bpow radix2 (-1074) <= q < /2 ->
  exists root, 0 < root < 39 /\ normal_tail root = q /\
    (q < /8 -> 1 <= root) /\ (/8 <= q -> Rabs root <= 6/5).
Proof.
  intro Q. destruct qroot_bracket as [A [B C]].
  assert (D : continuity (fun x => q-normal_tail x)).
  { apply derivable_continuous. intro x. exists (0- -quantile_density x).
    apply derivable_pt_lim_minus; [apply derivable_pt_lim_const|apply quantile_survival_derivative]. }
  destruct (IVT (fun x => q-normal_tail x) 0 39 D ltac:(lra)
    ltac:(cbn beta; rewrite qsurvival_zero; lra) ltac:(cbn beta; lra))
    as [root [R E]].
  assert (P : 0 < root < 39).
  { destruct R as [[L|L] [U|U]]; try lra; subst root; rewrite ?qsurvival_zero in E; lra. }
  exists root. split; [exact P|]. split; [lra|]. split.
  - intro H. destruct (Rle_dec 1 root); [assumption|].
    pose proof (qsurvival_lt root 1 ltac:(lra)). lra.
  - intro H. rewrite Rabs_pos_eq by lra. destruct (Rle_dec root (6/5)); [assumption|].
    pose proof (qsurvival_lt (6/5) root ltac:(lra)). lra.
Qed.
