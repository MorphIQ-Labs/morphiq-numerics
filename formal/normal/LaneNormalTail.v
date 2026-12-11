(** The Gaussian tail candidate on SIMD lanes (normal_distribution/lanes.rs,
    [tail]): the Gaussian [exp(-a^2/2)] times the scaled [erfcx] correction, a
    double-word product and one exact power-of-two scaling.  Each lane is the
    scalar fast tail, [normal_tail_fast64], word for word, for [1/2 <= a <= 37],
    so it carries that function's proved relative error [3*2^-67]. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Grid Encodings RoundingConstant
  LaneModel LaneInt LaneDw LaneTwoProd.
Require Import StageGappa ErfcxDecision ErfcxProduct ErfcxSquare ErfcxReciprocal NormalConstants NormalComparisons NormalCentered
  NormalGaussianKernel NormalGaussianRange NormalFastScaledArgument NormalErfcxFastScaled NormalErfcxFastBase
  NormalErfcxDerivative NormalErfcxCorrection NormalTailAnalytic NormalTailFastMantissa NormalTailFast
  ErfcxReflectionExp LaneErfcxReflect LaneErfcxMiddle LaneErfcxTable LaneLogRadix LaneNormalPdf LaneNormalCenter.
Open Scope R_scope.

Section Tail.
Variable fma : bool.

(** [constant(INV_SQRT2)] and the scaled argument [mul_f64]. *)
Definition nt_c : dwv := vtwo_sum (vsplat normal_inv_sqrt2_hi) (vsplat normal_inv_sqrt2_lo).
Definition nt_z (a : vec) : dwv := vmul_f64 fma nt_c a.
Definition nt_sixteen : f64 := erfcx_pow2 4.
Definition nt_tbl (a : vec) : vmask := vlt (fst (nt_z a)) (vsplat nt_sixteen).

(** The table or the asymptotic series, by the argument's high word. *)
Definition nt_f (a : vec) : dwv :=
  let t := table_lane (vselect (nt_tbl a) (fst (nt_z a)) (vsplat (erfcx_pow2 0))) in
  let m := er_middle fma (vselect (nt_tbl a) (vsplat nt_sixteen) (fst (nt_z a))) in
  (vselect (nt_tbl a) (fst t) (fst m), vselect (nt_tbl a) (snd t) (snd m)).

Definition nt_der (a : vec) : vec :=
  vsub (vmul (vmul (vsplat (erfcx_pow2 1)) (fst (nt_z a))) (fst (nt_f a))) (vsplat normal_two_inv_sqrt_pi_hi).

Definition nt_e (a : vec) : dwv :=
  vfast_two_sum (fst (nt_f a)) (vadd (snd (nt_f a)) (vmul (snd (nt_z a)) (nt_der a))).

Definition nt_p (a : vec) : dwv := vmul_dw fma (np_g fma a) (nt_e a).
Definition nt_scale (a : vec) : vec := vmul (np_scale fma a) (vsplat (erfcx_pow2 (-1))).
Definition nt_cand (a : vec) : dwv :=
  vtwo_sum (vmul (fst (nt_p a)) (nt_scale a)) (vmul (snd (nt_p a)) (nt_scale a)).

End Tail.

Lemma nt_c_lane i : dw_at nt_c i = (normal_inv_sqrt2_hi, normal_inv_sqrt2_lo).
Proof.
  unfold dw_at, nt_c. rewrite (vtwo_sum_lane (vsplat normal_inv_sqrt2_hi) (vsplat normal_inv_sqrt2_lo) i).
  cbv [vsplat]. exact normal_inv_sqrt2_constant_exact.
Qed.

Lemma nt_z_lane fma (r : vec) i : finite (r i) -> /2 <= B (r i) <= 39 ->
  dw_at (nt_z fma r) i = normal_fast_scaled_argument64 (r i).
Proof.
  intros F X.
  pose proof (nt_c_lane i) as CL. unfold dw_at in CL. destruct (dw_inj _ _ _ _ CL) as [C1 C2].
  destruct normal_inv_sqrt2_hi_ok as [Fh Hv]. destruct normal_inv_sqrt2_lo_ok as [Fl Lv].
  assert (Hr : 1/2 <= B normal_inv_sqrt2_hi <= 1) by (rewrite Hv; split; interval with (i_prec 80)).
  assert (Hb : Rabs (B (fst nt_c i)) <= bpow radix2 0).
  { rewrite C1, Rabs_pos_eq by lra. change (bpow radix2 0) with 1. lra. }
  assert (Hx : Rabs (B (r i)) <= bpow radix2 6) by (rewrite Rabs_pos_eq by lra; change (bpow radix2 6) with 64; lra).
  assert (Dom : in_two_prod_domain (B (fst nt_c i)) (B (r i))).
  { right. rewrite C1, Rabs_mult, (Rabs_pos_eq (B normal_inv_sqrt2_hi)), (Rabs_pos_eq (B (r i))) by lra.
    apply Rle_trans with (bpow radix2 (-2)); [apply bpow_le; lia |].
    change (bpow radix2 (-2)) with (/4). nra. }
  assert (Fc : finite (fst nt_c i)) by (rewrite C1; exact Fh).
  pose proof (vmul_f64_lane fma nt_c r i 0 6 Fc F Hb Hx ltac:(lia) ltac:(lia) ltac:(lia) Dom) as M.
  unfold nt_z. unfold normal_fast_scaled_argument64.
  rewrite normal_inv_sqrt2_constant_exact.
  exact (eq_trans M (f_equal3 mul_f64_64 C1 C2 eq_refl)).
Qed.

Lemma nt_tbl_eq fma r i zh : fst (nt_z fma r) i = zh -> nt_tbl fma r i = normal_erfcx_table_input zh.
Proof.
  intros H. unfold nt_tbl, vlt, flt, fcmp64, normal_erfcx_table_input, nt_sixteen, vsplat. rewrite H. reflexivity.
Qed.

(** The scaled argument's erfcx base: the table below 16, the asymptotic series above. *)
Lemma nt_f_lane fma (r : vec) i : finite (r i) -> /2 <= B (r i) <= 39 ->
  dw_at (nt_f fma r) i = normal_erfcx_fast_base64 (fst (normal_fast_scaled_argument64 (r i))).
Proof.
  intros F X.
  pose proof (nt_z_lane fma r i F X) as ZL.
  pose proof (normal_fast_scaled_argument_ieee_extended (r i) F ltac:(lra)) as ZA.
  destruct (normal_fast_scaled_argument64 (r i)) as [zh zl] eqn:ZE. cbn [fst].
  destruct ZA as [Fzh [Fzl [_ [Zr _]]]].
  unfold dw_at in ZL. destruct (dw_inj _ _ _ _ ZL) as [Z1 Z2].
  pose proof (nt_tbl_eq fma r i zh Z1) as TB.
  pose proof (normal_erfcx_table_input_spec zh Fzh) as Spec.
  unfold normal_erfcx_fast_base64. rewrite <- TB in Spec |- *.
  assert (Hsel : forall A B : vec, vselect (nt_tbl fma r) A B i = if nt_tbl fma r i then A i else B i) by reflexivity.
  unfold dw_at, nt_f. cbv beta zeta. cbn [fst snd]. rewrite !Hsel.
  destruct (nt_tbl fma r i) eqn:T.
  - assert (Ex : vselect (nt_tbl fma r) (fst (nt_z fma r)) (vsplat (erfcx_pow2 0)) i = zh)
      by (unfold vselect; rewrite T; exact Z1).
    assert (Fx : finite (vselect (nt_tbl fma r) (fst (nt_z fma r)) (vsplat (erfcx_pow2 0)) i)) by (rewrite Ex; exact Fzh).
    pose proof (table_lane_ok _ i Fx ltac:(rewrite Ex; split; [apply Rle_trans with (/4); [lra | lra] | exact Spec])) as TL.
    rewrite Ex in TL. exact TL.
  - assert (Ex : vselect (nt_tbl fma r) (vsplat nt_sixteen) (fst (nt_z fma r)) i = zh)
      by (unfold vselect; rewrite T; exact Z1).
    assert (Fx : finite (vselect (nt_tbl fma r) (vsplat nt_sixteen) (fst (nt_z fma r)) i)) by (rewrite Ex; exact Fzh).
    pose proof (er_middle_lane fma _ i Fx ltac:(rewrite Ex; split; [exact Spec | lra])) as ML.
    rewrite Ex in ML. exact ML.
Qed.

(** The corrected scaled erfcx: the base, the derivative step and one fast sum. *)
Lemma nt_e_lane fma (r : vec) i : finite (r i) -> /2 <= B (r i) <= 39 ->
  dw_at (nt_e fma r) i = normal_erfcx_fast_scaled64 (r i).
Proof.
  intros F X.
  pose proof (nt_z_lane fma r i F X) as ZL.
  pose proof (nt_f_lane fma r i F X) as FL.
  unfold normal_erfcx_fast_scaled64, normal_erfcx_correction64.
  destruct (normal_fast_scaled_argument64 (r i)) as [zh zl] eqn:ZE.
  cbn [fst] in FL. unfold dw_at in ZL, FL.
  destruct (dw_inj _ _ _ _ ZL) as [Z1 Z2].
  destruct (normal_erfcx_fast_base64 zh) as [bh bl] eqn:BE.
  destruct (dw_inj _ _ _ _ FL) as [F1 F2].
  pose proof (vfast_two_sum_lane (fst (nt_f fma r)) (vadd (snd (nt_f fma r)) (vmul (snd (nt_z fma r)) (nt_der fma r))) i) as V.
  unfold dw_at, nt_e. rewrite V.
  assert (D : nt_der fma r i = normal_erfcx_derivative64 zh bh).
  { unfold nt_der, normal_erfcx_derivative64. cbv [vsub vmul vsplat]. rewrite Z1, F1. reflexivity. }
  cbv [vadd vmul]. rewrite F1, F2, Z2, D. reflexivity.
Qed.

(** The Gaussian [exp(-a^2/2)] as two sums of the second-stage exponential
    ([np_g], [np_k] of the density), against [normal_gaussian64]. *)
Lemma nt_gauss fma (r : vec) i : finite (r i) -> bpow radix2 (-33) <= B (r i) <= 39 ->
  let '(gh, gl, k) := normal_gaussian64 (r i) in
  dw_at (np_g fma r) i = (gh, gl) /\ np_k fma r i = k.
Proof.
  intros F X.
  assert (Domain : bpow radix2 (-400) <= B (r i) <= 39).
  { split; [apply Rle_trans with (bpow radix2 (-33)); [apply bpow_le; lia | exact (proj1 X)] | lra]. }
  pose proof (normal_half_square_exact (r i) F Domain) as Sq.
  pose proof (half_square_lane fma r i F X) as HL.
  destruct (normal_gaussian64 (r i)) as [[gh gl] k] eqn:NG.
  unfold normal_gaussian64 in NG.
  destruct (normal_half_square64 (r i)) as [h l] eqn:HS.
  destruct Sq as [Fh [Fl [Exact [Hh Ll]]]].
  unfold dw_at in HL. destruct (dw_inj _ _ _ _ HL) as [H1 H2].
  destruct (reflection_exp64 h l) as [[yh yl] k0] eqn:RE.
  destruct (two_sum64 yh yl) as [g1 g2] eqn:TS.
  inversion NG; subst g1 g2 k0; clear NG.
  assert (Hs : Rabs (B (fst (np_sq fma r) i)) < 762).
  { rewrite H1. apply Rabs_lt. pose proof (bpow_gt_0 radix2 (-44)).
    apply Rabs_le_inv in Ll. destruct X as [X1 X2].
    pose proof (bpow_gt_0 radix2 (-33)).
    change (bpow radix2 (-44)) with (/17592186044416) in *.
    split; nra. }
  pose proof (rf_exp_lane_wide (fst (np_sq fma r)) (snd (np_sq fma r)) i
    ltac:(rewrite H1; exact Fh) Hs ltac:(rewrite H2; exact Fl) ltac:(rewrite H2; exact Ll)) as E.
  rewrite H1, H2, RE in E. destruct E as [EY EK].
  unfold dw_at in EY. destruct (dw_inj _ _ _ _ EY) as [Y1 Y2].
  split.
  - unfold dw_at, np_g. pose proof (vtwo_sum_lane (fst (np_y fma r)) (snd (np_y fma r)) i) as T.
    unfold np_y in T. rewrite Y1, Y2, TS in T. exact T.
  - unfold np_k. exact EK.
Qed.

(** One half scales a power of two exactly. *)
Lemma half_pow2 k : (-1021 <= k <= 0)%Z ->
  fmul (erfcx_pow2 k) (erfcx_pow2 (-1)) = erfcx_pow2 (k - 1).
Proof.
  intros K.
  destruct (erfcx_pow2_ok k ltac:(lia)) as [Fk Vk]. destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Vh].
  destruct (erfcx_pow2_ok (k - 1) ltac:(lia)) as [Fr Vr].
  assert (Pr : Rabs (B (erfcx_pow2 k) * B (erfcx_pow2 (-1))) <= 16).
  { rewrite Vk, Vh, <- bpow_plus, Rabs_pos_eq by apply bpow_ge_0.
    apply Rle_trans with (bpow radix2 4); [apply bpow_le; lia | right; reflexivity]. }
  destruct (fmul16 _ _ Fk Fh Pr) as [Fm Vm].
  apply f64_ext.
  - rewrite Vm, Vk, Vh, Vr, <- bpow_plus. replace (k - 1)%Z with (k + -1)%Z by lia.
    apply round_generic; [exact _ |]. apply generic_format_bpow; unfold FLT_exp, emin, prec; lia.
  - rewrite Vm, Vk, Vh, <- bpow_plus. rewrite round_generic; [apply Rgt_not_eq, bpow_gt_0 | exact _ |].
    apply generic_format_bpow; unfold FLT_exp, emin, prec; lia.
Qed.

Local Opaque fadd fsub fmul fneg flt fle b64_abs bits_of_b64 b64_of_bits two_sum64 two_prod64 fast_two_sum64 product64.

(** The product word of each lane is the scalar tail mantissa, with exponent [k - 1]. *)
Theorem nt_mant_lane fma (r : vec) i : finite (r i) -> /2 <= B (r i) <= 39 ->
  let '(h, l, k) := normal_tail_fast_mantissa64 (r i) in
  dw_at (nt_p fma r) i = (h, l) /\ np_k fma r i = (k + 1)%Z.
Proof.
  intros F X.
  assert (Dm : bpow radix2 (-33) <= B (r i) <= 39).
  { split; [apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | change (bpow radix2 (-1)) with (/2); lra] | lra]. }
  pose proof (nt_gauss fma r i F Dm) as G.
  pose proof (nt_e_lane fma r i F X) as EL.
  pose proof (normal_gaussian_mantissa_range_extended (r i) F Dm) as GR.
  pose proof (normal_erfcx_fast_scaled_ieee_extended (r i) F X) as Er.
  unfold normal_tail_fast_mantissa64.
  destruct (normal_gaussian64 (r i)) as [[gh gl] k] eqn:NG.
  destruct (normal_erfcx_fast_scaled64 (r i)) as [fh fl] eqn:FE.
  destruct G as [GL GK]. destruct (dw_inj _ _ _ _ GL) as [G1 G2].
  destruct (dw_inj _ _ _ _ EL) as [E1 E2].
  destruct GR as [Fgh [Fgl [Gh Gl]]].
  destruct Er as [Ffh [Ffl [_ [Fh [_ _]]]]].
  change (bpow radix2 (-9)) with (/512) in Fh.
  destruct (product64 gh gl fh fl) as [ph pl] eqn:PR.
  assert (Pg : 0 <= B gh) by lra. assert (Pf : 0 <= B fh) by lra.
  assert (FG : finite (fst (np_g fma r) i)) by (rewrite G1; exact Fgh).
  assert (FE' : finite (fst (nt_e fma r) i)) by (rewrite E1; exact Ffh).
  assert (BG : Rabs (B (fst (np_g fma r) i)) <= bpow radix2 2).
  { rewrite G1, Rabs_pos_eq by lra. change (bpow radix2 2) with 4. lra. }
  assert (BE : Rabs (B (fst (nt_e fma r) i)) <= bpow radix2 1).
  { rewrite E1, Rabs_pos_eq by lra. change (bpow radix2 1) with 2. lra. }
  assert (Dom : in_two_prod_domain (B (fst (np_g fma r) i)) (B (fst (nt_e fma r) i))).
  { right. rewrite G1, E1. apply dom_of. rewrite Rabs_mult, (Rabs_pos_eq (B gh)), (Rabs_pos_eq (B fh)) by assumption.
    nra. }
  pose proof (vmul_dw_lane fma (np_g fma r) (nt_e fma r) i 2 1 FG FE' BG BE ltac:(lia) ltac:(lia) ltac:(lia) Dom) as M.
  rewrite <- product64_mul64 in M.
  pose proof (eq_trans M (f_equal4 product64 G1 G2 E1 E2)) as M2. clear M. rename M2 into M.
  rewrite PR in M.
  split; [exact M | rewrite GK; lia].
Qed.

(** Each lane of the tail candidate is the scalar fast tail's words. *)
Theorem nt_lane fma (r : vec) i : finite (r i) -> /2 <= B (r i) <= 37 ->
  let '(h, l, k) := normal_tail_fast64 (r i) in dw_at (nt_cand fma r) i = (h, l).
Proof.
  intros F X.
  pose proof (normal_tail_fast_mantissa_ieee (r i) F X) as Mi.
  pose proof (nt_mant_lane fma r i F ltac:(lra)) as ML.
  unfold normal_tail_fast64.
  destruct (normal_tail_fast_mantissa64 (r i)) as [[ph pl] k1] eqn:TM.
  destruct ML as [M GK]. destruct Mi as [_ [_ [Kr _]]].
  destruct (dw_inj _ _ _ _ M) as [P1 P2].
  assert (Sc : nt_scale fma r i = erfcx_pow2 k1).
  { unfold nt_scale, np_scale, vmul, vsplat. rewrite GK.
    replace k1 with (k1 + 1 - 1)%Z at 2 by lia. apply half_pow2. lia. }
  pose proof (vtwo_sum_lane (vmul (fst (nt_p fma r)) (nt_scale fma r)) (vmul (snd (nt_p fma r)) (nt_scale fma r)) i) as TS.
  assert (Cv : dw_at (nt_cand fma r) i = two_sum64 (fmul (fst (nt_p fma r) i) (nt_scale fma r i)) (fmul (snd (nt_p fma r) i) (nt_scale fma r i)))
    by exact TS.
  rewrite Cv, P1, P2, Sc. cbv zeta iota beta. reflexivity.
Qed.
