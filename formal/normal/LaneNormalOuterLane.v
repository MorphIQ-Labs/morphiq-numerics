(** The outer-region tail of the log-CDF on lanes (normal_distribution/lanes.rs,
    [log_candidate]): the scalar fast tail on [|x|], and the sign of [x]. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingConstant RoundingTest
  LaneModel LaneDw.
Require Import StageGappa ErfcxDecision NormalComparisons NormalTailFast NormalOuterFast NormalOuterSigned LaneNormalPdf LaneNormalTail.
Open Scope R_scope.

Definition vneg (a : vec) : vec := fun i => fneg (a i).
Definition vneg_dw (a : dwv) : dwv := (vneg (fst a), vneg (snd a)).
Definition vsel_dw (m : vmask) (a b : dwv) : dwv := (vselect m (fst a) (fst b), vselect m (snd a) (snd b)).

Section Outer.
Variable fma : bool.

Definition oc_a (x : vec) : vec := vselect (vle (vabs x) (vsplat (erfcx_pow2 (-1)))) (vsplat (erfcx_pow2 0)) (vabs x).
Definition oc_q (x : vec) : dwv := nt_cand fma (oc_a x).
Definition oc_neg (x : vec) : vmask := vlt x (vsplat normal_zero).

End Outer.

Lemma abs_finite' x : finite x -> finite (b64_abs x).
Proof. unfold b64_abs; destruct x; exact (fun F => F). Qed.

Lemma oc_a_lane x i : finite (x i) -> /2 < Rabs (B (x i)) -> oc_a x i = b64_abs (x i).
Proof.
  intros F X.
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv]. change (bpow radix2 (-1)) with (/2) in Hv.
  pose proof (abs_finite' _ F) as Fa. pose proof (B_abs (x i)) as Ba.
  assert (E : fle (b64_abs (x i)) (erfcx_pow2 (-1)) = false).
  { change (fle (b64_abs (x i)) (erfcx_pow2 (-1))) with (normal_le (b64_abs (x i)) (erfcx_pow2 (-1))).
    apply (normal_le_false _ _ Fa Fh). rewrite Ba, Hv. exact X. }
  unfold oc_a, vselect, vle, vabs, vsplat. rewrite E. reflexivity.
Qed.

Lemma oc_q_lane fma x i : finite (x i) -> /2 < Rabs (B (x i)) <= 37 ->
  let '(h, l, _) := normal_tail_fast64 (b64_abs (x i)) in dw_at (oc_q fma x) i = (h, l).
Proof.
  intros F [X1 X2].
  pose proof (oc_a_lane x i F X1) as A.
  pose proof (abs_finite' _ F) as Fa. pose proof (B_abs (x i)) as Ba.
  assert (Fr : finite (oc_a x i)) by (rewrite A; exact Fa).
  assert (Dom : /2 <= B (oc_a x i) <= 37) by (rewrite A, Ba; lra).
  pose proof (nt_lane fma (oc_a x) i Fr Dom) as L.
  rewrite A in L. exact L.
Qed.

Lemma neg_iff x : finite x -> (flt x normal_zero = true <-> B x < 0).
Proof.
  intros F. change (flt x normal_zero) with (normal_lt x normal_zero).
  assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0) by reflexivity.
  rewrite (normal_lt_true _ _ F Fz), Zv. tauto.
Qed.

Local Opaque fadd fsub fmul fneg b64_abs two_sum64 fast_two_sum64 add_f64_64.
