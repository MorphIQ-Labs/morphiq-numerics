(** The negative branch of [erfcx]'s lane kernel: each lane with
    [reflection_limit < x < -1/2] returns the scalar [erfcx_entry64]. *)

From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul Encodings IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingTest LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
From Q Require Q256.
Require Import StageGappa ErfcxDecision ErfcxReflectionSquare ErfcxOneThreshold ErfcxReflectionValue ErfcxReflectionSubtract ErfcxReflectionAnalytic
  ErfcxReflectionFast ErfcxPublicModel ErfcxAccurateReflectionEntry LaneLn1p LaneLnTop LaneErfcxMiddle LaneErfcxReflect
  LaneErfcxRegions.
Open Scope R_scope.

Definition nval fma (x : vec) (i : nat) : f64 :=
  let y := rf_value fma x in
  let m := (rf_k (fst (vtwo_prod fma x x)) i + 1)%Z in
  if lane_relative (fst y i) (snd y i) erfcx_eps then erfcx_scale_normal64 (fst y i) m else acc_N (x i).

Lemma finish_norm h l m q : finite h -> bpow radix2 (-900) <= Rabs (B h) -> Rabs (B h) < bpow radix2 1024 ->
  (if lane_relative h l erfcx_eps then erfcx_scale_normal64 h m else Q256.to_f64 q) =
  erfcx_fallback (erfcx_decide_scaled_normal64 h l m) (fun _ => q).
Proof.
  intros Fh Lo Hi. rewrite (lane_relative_eq h l erfcx_eps Fh Lo Hi).
  unfold erfcx_decide_scaled_normal64, erfcx_decide64, erfcx_fallback.
  destruct (decide_with h l erfcx_eps) as [v |] eqn:D; [ | reflexivity].
  rewrite (decide_with_hi _ _ _ _ D). reflexivity.
Qed.

Theorem nval_ok fma x i : finite (x i) -> B reflection_limit < B (x i) < -/2 -> nval fma x i = erfcx_entry64 (x i).
Proof.
  intros Fx X. destruct erfcx_one_range' as [N P].
  assert (Ones : ~ (B erfcx_one_neg <= B (x i) <= B erfcx_one_pos)) by (destruct X; lra).
  rewrite (entry_regular (x i) Fx ltac:(lra) Ones), (regular_negative (x i) Fx ltac:(lra)).
  unfold reflection_fast64.
  pose proof (rf_value_lane fma x i Fx X) as RV.
  pose proof (reflection_value_analytic_ieee (x i) Fx X) as RA.
  destruct (reflection_value64 (x i)) as [[h l] m] eqn:RE.
  destruct RV as [RV1 RV2]. destruct RA as (Fh & Fl & M & Hr & _).
  destruct (dw_inj _ _ _ _ RV1) as [T1 T2].
  unfold nval. rewrite T1, T2, RV2. unfold acc_N.
  assert (P0 : 0 < B h) by lra.
  apply finish_norm; try exact Fh.
  - rewrite Rabs_pos_eq by lra. apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | change (bpow radix2 (-1)) with (/2); lra].
  - rewrite Rabs_pos_eq by lra. apply Rle_lt_trans with 4; [lra | change 4 with (bpow radix2 2); apply bpow_lt; lia].
Qed.
