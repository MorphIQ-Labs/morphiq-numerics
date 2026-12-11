(** The outer-region candidates of [cdf] and [centered] on lanes
    (normal_distribution/lanes.rs, [candidate]): the tail on [|x|], then
    [q], [1 - q] or [+-(1/2 - q)] by the sign of [x].  Each lane holds the
    scalar words [LaneNormalOuter.v] decides on. *)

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
Definition oc_cdf (x : vec) : dwv :=
  vsel_dw (oc_neg x) (oc_q x) (vadd_f64 (vneg_dw (oc_q x)) (vsplat (erfcx_pow2 0))).
Definition oc_z (x : vec) : dwv := vadd_f64 (vneg_dw (oc_q x)) (vsplat (erfcx_pow2 (-1))).
Definition oc_cent (x : vec) : dwv := vsel_dw (oc_neg x) (vneg_dw (oc_z x)) (oc_z x).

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

Lemma oc_cdf_neg fma x i : finite (x i) -> /2 < Rabs (B (x i)) <= 37 -> B (x i) < 0 ->
  let '(h, l, _) := normal_tail_fast64 (b64_abs (x i)) in dw_at (oc_cdf fma x) i = (h, l).
Proof.
  intros F X N.
  pose proof (oc_q_lane fma x i F X) as Q.
  destruct (normal_tail_fast64 (b64_abs (x i))) as [[h l] k].
  assert (T : oc_neg x i = true) by (apply (proj2 (neg_iff _ F)); exact N).
  unfold dw_at, oc_cdf, vsel_dw. cbn [fst snd]. unfold vselect. rewrite T. exact Q.
Qed.

Lemma oc_cdf_pos fma x i : finite (x i) -> /2 < Rabs (B (x i)) <= 37 -> 0 <= B (x i) ->
  dw_at (oc_cdf fma x) i = normal_outer_signed_fast64 false (erfcx_pow2 0) (b64_abs (x i)).
Proof.
  intros F X P.
  pose proof (oc_q_lane fma x i F X) as Q.
  unfold normal_outer_signed_fast64, normal_outer_fast64.
  destruct (normal_tail_fast64 (b64_abs (x i))) as [[h l] k].
  unfold dw_at in Q. destruct (dw_inj _ _ _ _ Q) as [Q1 Q2].
  assert (T : oc_neg x i = false).
  { destruct (oc_neg x i) eqn:E; [| reflexivity]. exfalso.
    pose proof (proj1 (neg_iff _ F) E). lra. }
  unfold dw_at, oc_cdf, vsel_dw. cbn [fst snd]. unfold vselect. rewrite T.
  pose proof (vadd_f64_lane (vneg_dw (oc_q fma x)) (vsplat (erfcx_pow2 0)) i) as V.
  unfold vneg_dw, vneg in V. cbn [fst snd] in V. rewrite Q1, Q2 in V. exact V.
Qed.

Lemma oc_cent_pos fma x i : finite (x i) -> /2 < Rabs (B (x i)) <= 37 -> 0 <= B (x i) ->
  dw_at (oc_cent fma x) i = normal_outer_signed_fast64 false (erfcx_pow2 (-1)) (b64_abs (x i)).
Proof.
  intros F X P.
  pose proof (oc_q_lane fma x i F X) as Q.
  unfold normal_outer_signed_fast64, normal_outer_fast64.
  destruct (normal_tail_fast64 (b64_abs (x i))) as [[h l] k].
  unfold dw_at in Q. destruct (dw_inj _ _ _ _ Q) as [Q1 Q2].
  assert (T : oc_neg x i = false).
  { destruct (oc_neg x i) eqn:E; [| reflexivity]. exfalso.
    pose proof (proj1 (neg_iff _ F) E). lra. }
  unfold dw_at, oc_cent, vsel_dw. cbn [fst snd]. unfold vselect. rewrite T.
  pose proof (vadd_f64_lane (vneg_dw (oc_q fma x)) (vsplat (erfcx_pow2 (-1))) i) as V.
  unfold vneg_dw, vneg in V. cbn [fst snd] in V. rewrite Q1, Q2 in V.
  unfold oc_z. exact V.
Qed.

Lemma oc_cent_neg fma x i : finite (x i) -> /2 < Rabs (B (x i)) <= 37 -> B (x i) < 0 ->
  dw_at (oc_cent fma x) i = normal_outer_signed_fast64 true (erfcx_pow2 (-1)) (b64_abs (x i)).
Proof.
  intros F X N.
  pose proof (oc_q_lane fma x i F X) as Q.
  unfold normal_outer_signed_fast64, normal_outer_fast64.
  destruct (normal_tail_fast64 (b64_abs (x i))) as [[h l] k].
  unfold dw_at in Q. destruct (dw_inj _ _ _ _ Q) as [Q1 Q2].
  assert (T : oc_neg x i = true) by (apply (proj2 (neg_iff _ F)); exact N).
  pose proof (vadd_f64_lane (vneg_dw (oc_q fma x)) (vsplat (erfcx_pow2 (-1))) i) as V.
  unfold vneg_dw, vneg in V. cbn [fst snd] in V. rewrite Q1, Q2 in V. change (vsplat (erfcx_pow2 (-1)) i) with (erfcx_pow2 (-1)) in V.
  destruct (add_f64_64 (fneg h) (fneg l) (erfcx_pow2 (-1))) as [a b] eqn:AD.
  pose proof (f_equal fst V) as V1. pose proof (f_equal snd V) as V2. cbn [fst snd] in V1, V2.
  unfold dw_at, oc_cent, vsel_dw, oc_z. cbn [fst snd]. unfold vselect. rewrite T.
  unfold vneg_dw, vneg. cbn [fst snd]. rewrite V1, V2. reflexivity.
Qed.
