(** [exp] on SIMD lanes (docs/lanes.md §4, crates/morphiq-numerics/src/exp/lanes.rs).

    The lane kernel is transcribed over the lane model of LaneModel.v, and
    [exp_lanes_ok] proves that every lane of it holds [exp_entry] of that
    lane's argument, the scalar function's word: the screen is the scalar
    screen, the stages' values are the scalar stages' (the same operations
    on the same words), the encodings' equality is the scalar test's
    numerical equality (LaneDecide.v), and the product by [2^k] is the
    scalar's exponent addition. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Classical Bool Btauto.
From Flocq Require Import Core Relative IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Grid Encodings RoundingConstant LaneModel LaneDecide.
From Gappa Require Gappa_definitions Gappa_round_def.
From Interval Require Import Tactic.
Require Import TableCheck.
Require ExpReduction ExpStageTables StageGappa ExpStageReduction ExpStageA ExpStageB ExpEntry LaneStaged.
Import LaneStaged.
Import ExpStageTables StageGappa ExpStageReduction ExpStageA ExpStageB.

Open Scope R_scope.

(** * The scalar stages, in the lane's terms *)

Definition sx_t (x : f64) : f64 := fadd (fmul x st_inv) ExpReduction.shifter.
Definition sx_n (x : f64) : f64 := fsub (sx_t x) ExpReduction.shifter.
Definition sx_ni (x : f64) : Z := (bits_of_b64 (sx_t x) - bits_of_b64 ExpReduction.shifter)%Z.
Definition sx_r1 (x : f64) : f64 := fsub x (fmul (sx_n x) st_l1).
Definition sx_j (x : f64) : nat := Z.to_nat (Z.land (sx_ni x) 511).
Definition sx_k (x : f64) : Z := Z.shiftr (sx_ni x) 9.

Lemma stage_of_eq x : stage_of x = (sx_n x, Z.land (sx_ni x) 511, sx_k x, sx_r1 x).
Proof. reflexivity. Qed.

Theorem stage_a_lane x y l : finite x -> Rabs (B x) < 704 ->
  stage_a_value (sx_n x) (sx_r1 x) (sx_j x) = (y, l) ->
  stage_a x = if lane_decided y l c_ea then Some (lane_value y l c_ea (sx_k x)) else None.
Proof.
  intros Fx Hx Hv.
  pose proof (stage_of_ok x Fx Hx) as SO. rewrite stage_of_eq in SO. cbv iota in SO.
  destruct SO as [ni [Bn [Fn [Hn [Hjk [Hj [Hk [Fr1 [Br1 [HR [Hr1 _]]]]]]]]]]].
  assert (Jn : (sx_j x < 512)%nat) by (unfold sx_j; lia).
  pose proof (stage_a_value_ok x (sx_n x) (sx_r1 x) ni (sx_j x) Fx Fn Bn Hn Fr1 Br1 HR Hr1 Jn) as SV.
  rewrite Hv in SV. destruct SV as [Fy [Fl [Hy [Hl HZ]]]].
  unfold stage_a. rewrite stage_of_eq. cbv iota. fold (sx_j x).
  rewrite Hv. cbv iota.
  pose proof c_ea_val as Ev.
  unfold lane_decided, lane_value, lane_low, lane_high. rewrite (pow2_word_eq _ Hk).
  apply (decide_const_lane y l c_ea (sx_k x) (exp (INR (sx_j x) * ln 2 / 512) * exp (B x - IZR ni * L))
           (IZR 302 * bpow radix2 (-69)) (-9) Fy Fl c_ea_finite Hy ltac:(lia)); try assumption; try lia.
  - rewrite Ev. pose proof (bpow_ge_0 radix2 (-62)). lra.
  - rewrite Ev. bpow_num_all. lra.
  - rewrite Ev. bpow_num_all. lra.
  - apply z_range; assumption.
Qed.

Theorem stage_b_lane x y l : finite x -> Rabs (B x) < 704 ->
  stage_b_value (sx_n x) (sx_r1 x) (sx_j x) = (y, l) ->
  stage_b x = if lane_decided y l c_eb then Some (lane_value y l c_eb (sx_k x)) else None.
Proof.
  intros Fx Hx Hv.
  pose proof (stage_of_ok x Fx Hx) as SO. rewrite stage_of_eq in SO. cbv iota in SO.
  destruct SO as [ni [Bn [Fn [Hn [Hjk [Hj [Hk [Fr1 [Br1 [HR [Hr1 [G1 Z1]]]]]]]]]]]].
  assert (Jn : (sx_j x < 512)%nat) by (unfold sx_j; lia).
  pose proof (stage_b_value_ok x (sx_n x) (sx_r1 x) ni (sx_j x) Fx Fn Bn Hn Fr1 Br1 HR Hr1 G1 Z1 Jn) as SV.
  rewrite Hv in SV. destruct SV as [Fy [Fl [Hy [Hl HZ]]]].
  unfold stage_b. rewrite stage_of_eq. cbv iota. fold (sx_j x).
  rewrite Hv. cbv iota.
  pose proof c_eb_val as Ev.
  unfold lane_decided, lane_value, lane_low, lane_high. rewrite (pow2_word_eq _ Hk).
  apply (decide_const_lane y l c_eb (sx_k x) (exp (INR (sx_j x) * ln 2 / 512) * exp (B x - IZR ni * L))
           (IZR 209 * bpow radix2 (-78)) (-19) Fy Fl c_eb_finite Hy ltac:(lia)); try assumption; try lia.
  - rewrite Ev. apply bpow_ge_0.
  - rewrite Ev. bpow_num_all. lra.
  - rewrite Ev. bpow_num_all. lra.
  - apply z_range; assumption.
Qed.

(** * The lane kernel *)

Section Lanes.
Variable W : nat.

Definition c704 : f64 := b64_of_bits 4649403665306615808.

Definition open_bits (x : vec) : Z := mask_bits W (vlt (vabs x) (vsplat c704)).
Definition screened_bits (x : vec) : Z := Z.land (Z.lnot (open_bits x)) (lanes_mask W).

(** [reduce]: the reduction of every lane, and the table pair and [2^k] of
    every lane the screen passes (a screened lane takes [n = 0]). *)
Definition lt_t (x : vec) : vec := vadd (vmul x (vsplat st_inv)) (vsplat ExpReduction.shifter).
Definition lt_n (x : vec) : vec := vsub (lt_t x) (vsplat ExpReduction.shifter).
Definition lt_r1 (x : vec) : vec := vsub x (vmul (lt_n x) (vsplat st_l1)).
Definition lt_hi (x : vec) : vec := tab_hi (lt_t x) (screened_bits x).
Definition lt_lo (x : vec) : vec := tab_lo (lt_t x) (screened_bits x).
Definition lt_scale (x : vec) : vec := tab_scale (lt_t x) (screened_bits x).

(** Stage A. *)
Definition la_r (x : vec) : vec := vsub (lt_r1 x) (vmul (lt_n x) (vsplat st_l2d)).
Definition stage_a_y (x : vec) : vec := lane_a_y (lt_hi x) (lt_lo x) (la_r x).
Definition stage_a_l (x : vec) : vec := lane_a_l (lt_hi x) (lt_lo x) (la_r x).

(** Stage B. *)
Definition lb_p2 (x : vec) : vec := vmul (lt_n x) (vsplat st_l2).
Definition lb_r0 (x : vec) : vec := vsub (lt_r1 x) (lb_p2 x).
Definition lb_rh (x : vec) : vec := vsub (vadd (lb_r0 x) (vsplat c_split)) (vsplat c_split).
Definition lb_rt (x : vec) : vec :=
  vsub (vsub (vsub (lt_r1 x) (lb_rh x)) (lb_p2 x)) (vmul (lt_n x) (vsplat st_l3)).
Definition stage_b_y (x : vec) : vec := lane_b_y (lt_hi x) (lt_lo x) (lb_rh x) (lb_rt x).
Definition stage_b_l (x : vec) : vec := lane_b_l (lt_hi x) (lt_lo x) (lb_rh x) (lb_rt x).

Definition lane_open (x : vec) : Z := Z.land (lanes_mask W) (Z.lnot (screened_bits x)).

Definition exp_lanes (x : vec) : vec :=
  staged W (lane_open x) (stage_a_y x) (stage_a_l x) (stage_b_y x) (stage_b_l x)
    (lt_scale x) (fun i => ExpEntry.exp_entry (x i)) c_ea c_eb.

End Lanes.

(** * Each lane is the scalar function *)

Lemma screen_flt xi : flt (b64_abs xi) c704 = screen xi.
Proof.
  apply Bool.eq_true_iff_eq. unfold c704.
  rewrite (flt_abs_bits xi 4649403665306615808 ltac:(split; lia)).
  unfold screen. rewrite Z.ltb_lt. reflexivity.
Qed.

Lemma screened_lane W x i : (i < W)%nat -> Z.testbit (screened_bits W x) (Z.of_nat i) = negb (screen (x i)).
Proof.
  intros Hi. unfold screened_bits, open_bits.
  rewrite Z.land_spec, Z.lnot_spec by lia. rewrite (lanes_mask_bit W i Hi), mask_bits_test.
  assert (L : (i <? W)%nat = true) by (apply Nat.ltb_lt; exact Hi). rewrite L.
  unfold vlt, vabs, vsplat. rewrite screen_flt. btauto.
Qed.

Lemma open_lane W x i : (i < W)%nat -> Z.testbit (lane_open W x) (Z.of_nat i) = screen (x i).
Proof.
  intros Hi. unfold lane_open. rewrite Z.land_spec, Z.lnot_spec by lia.
  rewrite (lanes_mask_bit W i Hi), (screened_lane W x i Hi). rewrite negb_involutive. reflexivity.
Qed.

Lemma lane_tab W x i : (i < W)%nat -> screen (x i) = true ->
  lt_hi W x i = st_t_hi (sx_j (x i)) /\ lt_lo W x i = st_t_lo (sx_j (x i)) /\
  lt_scale W x i = pow2_word (sx_k (x i)).
Proof.
  intros Hi S. unfold lt_hi, lt_lo, lt_scale, tab_hi, tab_lo, tab_scale, tab_nint.
  rewrite (screened_lane W x i Hi), S. cbn [negb]. cbv iota. repeat split; reflexivity.
Qed.

Lemma pair_a W x i : (i < W)%nat -> screen (x i) = true ->
  stage_a_value (sx_n (x i)) (sx_r1 (x i)) (sx_j (x i)) = (stage_a_y W x i, stage_a_l W x i).
Proof.
  intros Hi S. destruct (lane_tab W x i Hi S) as [H1 [H2 H3]].
  pose proof (lane_a_pair (lt_hi W x) (lt_lo W x) (la_r x) (sx_j (x i)) i H1 H2) as E.
  unfold stage_a_y, stage_a_l. rewrite <- E. unfold stage_a_value. f_equal.
Qed.

Lemma pair_b W x i : (i < W)%nat -> screen (x i) = true ->
  stage_b_value (sx_n (x i)) (sx_r1 (x i)) (sx_j (x i)) = (stage_b_y W x i, stage_b_l W x i).
Proof.
  intros Hi S. destruct (lane_tab W x i Hi S) as [H1 [H2 H3]].
  pose proof (lane_b_pair (lt_hi W x) (lt_lo W x) (lb_rh x) (lb_rt x) (sx_j (x i)) i H1 H2) as E.
  unfold stage_b_y, stage_b_l. rewrite <- E. unfold stage_b_value.
  cbv [lb_rh lb_rt lb_r0 lb_p2 lt_r1 lt_n lt_t sx_r1 sx_n sx_t vsub vmul vadd vsplat]. reflexivity.
Qed.

Theorem exp_lanes_ok W x i : (i < W)%nat -> exp_lanes W x i = ExpEntry.exp_entry (x i).
Proof.
  intros Hi. unfold exp_lanes. rewrite (staged_spec W (lane_open W x) _ _ _ _ _ _ _ _ i Hi).
  rewrite (open_lane W x i Hi).
  destruct (screen (x i)) eqn:S; [ | reflexivity].
  destruct (screen_ok (x i) S) as [Fx Hx].
  destruct (lane_tab W x i Hi S) as [T1 [T2 T3]].
  pose proof (stage_a_lane (x i) _ _ Fx Hx (pair_a W x i Hi S)) as EA.
  pose proof (stage_b_lane (x i) _ _ Fx Hx (pair_b W x i Hi S)) as EB.
  destruct (lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea) eqn:VA.
  - rewrite T3. unfold ExpEntry.exp_entry, exp_stages. rewrite S, EA. unfold lane_value. reflexivity.
  - destruct (lane_decided (stage_b_y W x i) (stage_b_l W x i) c_eb) eqn:VB.
    + rewrite T3. unfold ExpEntry.exp_entry, exp_stages. rewrite S, EA, EB. unfold lane_value. reflexivity.
    + reflexivity.
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem exp_slice_ok pad plan xs :
  LaneDriver.drive (ExpEntry.exp_entry) pad
    (fun w x => exp_lanes w x) plan xs
  = List.map (ExpEntry.exp_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply exp_lanes_ok, H.
Qed.
