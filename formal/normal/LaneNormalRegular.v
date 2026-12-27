(** The central region on lanes (normal_distribution/lanes.rs,
    [log_candidate]): the region mask, the masked argument and the centered
    CDF's central words. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingConstant RoundingTest
  LaneModel LaneInt LaneDw.
Require Import StageGappa ErfcxDecision ErfcxProduct NormalComparisons NormalCentered NormalConstants NormalCenterCentral
  NormalCdfCentralFast NormalDensityDecision NormalPublicModel NormalPublicSpecial NormalFastDispatch NormalFastDecision NormalTailFast NormalOuterFast NormalOuterSigned ExpFast
  LaneNormalPdf LaneNormalCenter LaneNormalOuterLane.
Open Scope R_scope.

Section Regular.
Variable fma : bool.

Definition rg_central (x : vec) : vmask := vle (vabs x) (vsplat (erfcx_pow2 (-1))).
Definition rg_xc (x : vec) : vec := vselect (rg_central x) x (vsplat nc_quarter).
Definition rg_cen (x : vec) : dwv := nc_center fma (rg_xc x).

End Regular.

Lemma vsel_dw_at m a b i : dw_at (vsel_dw m a b) i = if m i then dw_at a i else dw_at b i.
Proof. unfold dw_at, vsel_dw, vselect. cbn [fst snd]. destruct (m i); reflexivity. Qed.

Lemma central_iff x : finite x -> (fle (b64_abs x) (erfcx_pow2 (-1)) = true <-> Rabs (B x) <= /2).
Proof.
  intros F. destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv]. change (bpow radix2 (-1)) with (/2) in Hv.
  pose proof (abs_finite' x F) as Fa. pose proof (B_abs x) as Ba.
  change (fle (b64_abs x) (erfcx_pow2 (-1))) with (normal_le (b64_abs x) (erfcx_pow2 (-1))).
  rewrite (normal_le_true _ _ Fa Fh), Ba, Hv. tauto.
Qed.
