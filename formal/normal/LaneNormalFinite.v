(** The finite-tail candidate and its rounding test on SIMD lanes
    (crates/morphiq-numerics/src/normal_distribution/finite_tail.rs, [lanes]),
    for the density.  Each lane is [normal_finite_density64] of the scalar
    function: the same candidate words and the same final-grid test. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Grid Encodings RoundingConstant RoundingTest
  LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
Require Import ExpStageReduction ExpStageA ExpStageB ExpStageTables LaneStaged.
Require Import StageGappa ErfcxDecision NormalConstants NormalComparisons NormalAccurateDensity NormalDensityMantissa
  NormalFiniteScale NormalFiniteRound NormalFiniteDensity NormalUnderflowCandidate NormalUnderflowRound
  LaneErfcxReflect LaneNormalEntry LaneNormalPdf.
Open Scope R_scope.

(** The relative rounding test on words, as [lanes::decide_relative] writes it. *)
Definition vdecide_relative (y : dwv) (eps : f64) : vmask :=
  let mag := vabs (fst y) in
  let bits := vto_bits mag in
  let exponent := vand_u bits (usplat 9218868437227405312) in
  let ulp := vto_float (vsub_u exponent (usplat (52 * 2 ^ 52))) in
  let power := veq_u (vand_u bits (usplat (2 ^ 52 - 1))) (usplat 0) in
  let g := vselect power (vmul ulp (vsplat half_bits)) ulp in
  vlt (vadd (vabs (snd y)) (vmul (vsplat eps) mag)) (vmul g (vsplat half_bits)).

Lemma vdecide_relative_lane y eps i : vdecide_relative y eps i = lane_relative (fst y i) (snd y i) eps.
Proof. reflexivity. Qed.

Definition ft_down : f64 := erfcx_pow2 (-600).
Definition ft_up : f64 := erfcx_pow2 600.
Definition ft_half : f64 := erfcx_pow2 (-475).
Definition ft_guard : f64 := erfcx_pow2 (-65).
Definition ft_abs_guard : f64 := erfcx_pow2 (-520).

Section Finite.
Variable fma : bool.
Variable a : vec.

Definition ft_sc : vec := fun i => erfcx_pow2 (np_k fma a i + 600).
Definition ft_h : vec := vmul (fst (np_p fma a)) ft_sc.
Definition ft_l : vec := vmul (snd (np_p fma a)) ft_sc.
Definition ft_normal : vmask := vle (vsplat normal_finite_split) ft_h.
Definition ft_ordinary : vmask := vdecide_relative (ft_h, ft_l) ft_guard.
Definition ft_initial : vec := vabs (vmul ft_h (vsplat ft_down)).
Definition ft_residual : vec := vadd (vsub ft_h (vmul ft_initial (vsplat ft_up))) ft_l.
Definition ft_plus : vec := vto_float (vsub_u (vto_bits ft_initial) (usplat (2 ^ 64 - 1))).
Definition ft_minus : vec := vto_float (vsub_u (vto_bits ft_initial) (usplat 1)).
Definition ft_go_down : vmask :=
  vand_m (vlt ft_residual (vsplat (fneg ft_half))) (vlt (vsplat normal_zero) ft_initial).
Definition ft_c : vec := vselect (vlt (vsplat ft_half) ft_residual) ft_plus (vselect ft_go_down ft_minus ft_initial).
Definition ft_distance : vec := vabs (vadd (vsub ft_h (vmul ft_c (vsplat ft_up))) ft_l).
Definition ft_error : vec := vadd (vmul ft_h (vsplat ft_guard)) (vsplat ft_abs_guard).
Definition ft_accept_u : vmask := vlt (vadd ft_distance ft_error) (vsplat ft_half).
Definition ft_value : vec := vselect ft_normal ft_initial ft_c.
Definition ft_accepted (i : nat) : bool := if ft_normal i then ft_ordinary i else ft_accept_u i.

End Finite.

(** * The scaled words *)

Lemma ft_scaled_lane fma (a : vec) i : finite (a i) -> bpow radix2 (-33) <= B (a i) <= 39 ->
  let '(h, l, k) := normal_density_mantissa64 (a i) in
  (ft_h fma a i, ft_l fma a i) = normal_finite_scaled64 h l (k + 600).
Proof.
  intros F X. pose proof (np_mant fma a i F X) as M.
  destruct (normal_density_mantissa64 (a i)) as [[h l] k].
  destruct M as [M K]. unfold dw_at in M. destruct (dw_inj _ _ _ _ M) as [P1 P2].
  assert (Sc : ft_sc fma a i = erfcx_pow2 (k + 600)) by (unfold ft_sc; rewrite K; reflexivity).
  unfold normal_finite_scaled64.
  exact (f_equal2 pair (f_equal2 fmul P1 Sc) (f_equal2 fmul P2 Sc)).
Qed.

(** * The normal branch *)

Lemma decide_with_hi' h l eps v : decide_with h l eps = Some v -> v = h.
Proof. unfold decide_with. destruct (Bcompare 53 1024 _ _) as [[ | | ] | ]; intros H; try discriminate; inversion H; reflexivity. Qed.

Lemma ft_normal_branch h l : finite h -> 3 * bpow radix2 (-423) <= B h <= 4 ->
  normal_finite_normal64 h l = if lane_relative h l ft_guard then Some (b64_abs (fmul h ft_down)) else None.
Proof.
  intros F H.
  assert (Lo : bpow radix2 (-900) <= Rabs (B h)).
  { rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-423)); lra).
    apply Rle_trans with (bpow radix2 (-423)); [apply bpow_le; lia | pose proof (bpow_gt_0 radix2 (-423)); lra]. }
  assert (Hi : Rabs (B h) < bpow radix2 1024).
  { rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-423)); lra).
    apply Rle_lt_trans with 4; [lra | change (bpow radix2 1024) with (bpow radix2 1024); apply Rlt_le_trans with (bpow radix2 3); [change (bpow radix2 3) with 8; lra | apply bpow_le; lia]]. }
  rewrite (lane_relative_eq h l ft_guard F Lo Hi).
  unfold normal_finite_normal64. fold ft_guard.
  destruct (decide_with h l ft_guard) as [v|] eqn:D; [|reflexivity].
  apply decide_with_hi' in D. subst v.
  destruct (erfcx_pow2_ok (-600) ltac:(lia)) as [Fd Dv].
  pose proof (bpow_gt_0 radix2 (-600)) as P600. pose proof (bpow_gt_0 radix2 (-423)) as P423.
  assert (Prod : Rabs (B h * B ft_down) <= 16).
  { unfold ft_down. rewrite Dv, Rabs_mult, (Rabs_pos_eq (B h)), (Rabs_pos_eq (bpow radix2 (-600))) by lra.
    assert (bpow radix2 (-600) <= /1000000) by (bpow_num; interval with (i_prec 64)). nra. }
  destruct (fmul16 h ft_down F Fd Prod) as [Ff V].
  assert (Pos : 0 < B (fmul h ft_down)).
  { rewrite V. apply Rlt_le_trans with (bpow radix2 (-1022)); [apply bpow_gt_0|].
    apply rndF_ge_bpow; [lia|].
    unfold ft_down. rewrite Dv.
    assert (E : bpow radix2 (-423) * bpow radix2 (-600) = bpow radix2 (-1023)) by (rewrite <- bpow_plus; reflexivity).
    assert (G : bpow radix2 (-1022) = 2 * bpow radix2 (-1023))
      by (replace (-1022)%Z with (-1023 + 1)%Z by lia; rewrite bpow_plus; change (bpow radix2 1) with 2; ring).
    pose proof (bpow_gt_0 radix2 (-1023)). nra. }
  rewrite (b64_abs_pos _ Pos). reflexivity.
Qed.
