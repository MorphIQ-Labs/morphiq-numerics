(** [exp2] on SIMD lanes (docs/lanes.md §4, crates/morphiq-numerics/src/exp2/lanes.rs):
    the lane kernel transcribed over the lane model and proved to return, on
    every lane, [exp2_entry] of that lane's argument, whichever way the backend
    forms the product's error term (a fused operation or Dekker's operations,
    LaneTwoProd.v). *)

From Coq Require Import ZArith Reals Lia Lra Psatz Classical Bool Btauto.
From Flocq Require Import Core Relative IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Grid Encodings RoundingConstant LaneModel LaneDecide LaneTwoProd.
From Gappa Require Gappa_definitions Gappa_round_def.
From Interval Require Import Tactic.
Require Import TableCheck.
Require ExpReduction ExpStageTables StageGappa ExpStageReduction ExpStageA ExpStageB LaneStaged Exp2Reduction Exp2Constants Exp2Product Exp2Stages Exp2Thresholds Exp2ThresholdConstants Exp2.
Import ExpStageTables StageGappa ExpStageReduction ExpStageA ExpStageB LaneStaged Exp2Reduction Exp2Constants Exp2Product Exp2Stages Exp2Thresholds Exp2ThresholdConstants.

Open Scope R_scope.

(** * The scalar stages, in the lane's terms *)

Definition e2s_t (x : f64) : f64 := fadd (fmul x c_512) ExpReduction.shifter.
Definition e2s_n (x : f64) : f64 := fsub (e2s_t x) ExpReduction.shifter.
Definition e2s_ni (x : f64) : Z := (bits_of_b64 (e2s_t x) - bits_of_b64 ExpReduction.shifter)%Z.
Definition e2s_d (x : f64) : f64 := fsub x (fmul (e2s_n x) c_inv512).
Definition e2s_j (x : f64) : nat := Z.to_nat (Z.land (e2s_ni x) 511).
Definition e2s_k (x : f64) : Z := Z.shiftr (e2s_ni x) 9.

Lemma exp2_reduce_eq x : exp2_reduce x = (e2s_n x, Z.land (e2s_ni x) 511, e2s_k x, e2s_d x).
Proof. reflexivity. Qed.

Theorem exp2_a_lane x y l : finite x -> bpow radix2 (-55) <= Rabs (B x) -> Rabs (B x) < 1016 ->
  e2_a_value (e2s_d x) (e2s_j x) = (y, l) ->
  exp2_a x = if lane_decided y l c_e2a then Some (lane_value y l c_e2a (e2s_k x)) else None.
Proof.
  intros Fx Xlo Xhi Hv.
  pose proof (exp2_reduce_ok x Fx Xlo Xhi) as RD. rewrite exp2_reduce_eq in RD. cbv iota in RD.
  destruct RD as [ni [Fn [Bn [Ni [JK [J K]]]]]]. destruct K as [K [Fd [Bd [Ad Dlo]]]].
  assert (Jn : (e2s_j x < 512)%nat) by (unfold e2s_j; lia).
  pose proof (e2_a_value_ok (e2s_d x) (e2s_j x) Fd Ad Jn) as AV. rewrite Hv in AV.
  destruct AV as [Fy [Fl [Hy [Hl Err]]]].
  unfold exp2_a. rewrite exp2_reduce_eq. cbv iota. fold (e2s_j x). rewrite Hv. cbv iota.
  destruct c_e2a_ok as [Fe Be].
  unfold lane_decided, lane_value, lane_low, lane_high. rewrite (pow2_word_eq _ K).
  apply (decide_const_lane y l c_e2a (e2s_k x) (exp (INR (e2s_j x) * ln 2 / 512) * exp (B (e2s_d x) * ln 2))
           (IZR 302 * bpow radix2 (-69) + bpow radix2 (-63)) (-9) Fy Fl Fe Hy ltac:(lia)); try assumption; try lia.
  - rewrite Be. apply bpow_ge_0.
  - rewrite Be. bpow_num_all. lra.
  - rewrite Be. bpow_num_all. lra.
  - apply z_range; [exact Jn | exact (proj1 (exp2_residual_range (B (e2s_d x)) Ad))].
Qed.

Theorem exp2_b_lane x y l : finite x -> bpow radix2 (-55) <= Rabs (B x) -> Rabs (B x) < 1016 ->
  e2_b_value (e2s_d x) (e2s_j x) = (y, l) ->
  exp2_b x = if lane_decided y l c_eb then Some (lane_value y l c_eb (e2s_k x)) else None.
Proof.
  intros Fx Xlo Xhi Hv.
  pose proof (exp2_reduce_ok x Fx Xlo Xhi) as RD. rewrite exp2_reduce_eq in RD. cbv iota in RD.
  destruct RD as [ni [Fn [Bn [Ni [JK [J K]]]]]]. destruct K as [K [Fd [Bd [Ad Dlo]]]].
  assert (Jn : (e2s_j x < 512)%nat) by (unfold e2s_j; lia).
  pose proof (e2_b_value_ok (e2s_d x) (e2s_j x) Fd Ad Dlo Jn) as AV. rewrite Hv in AV.
  destruct AV as [Fy [Fl [Hy [Hl Err]]]].
  unfold exp2_b. rewrite exp2_reduce_eq. cbv iota. fold (e2s_j x). rewrite Hv. cbv iota.
  unfold lane_decided, lane_value, lane_low, lane_high. rewrite (pow2_word_eq _ K).
  apply (decide_const_lane y l c_eb (e2s_k x) (exp (INR (e2s_j x) * ln 2 / 512) * exp (B (e2s_d x) * ln 2))
           (IZR 209 * bpow radix2 (-78)) (-19) Fy Fl c_eb_finite Hy ltac:(lia)); try assumption; try lia.
  - rewrite c_eb_val. apply bpow_ge_0.
  - rewrite c_eb_val. bpow_num_all. lra.
  - rewrite c_eb_val. bpow_num_all. lra.
  - apply z_range; [exact Jn | exact (proj1 (exp2_residual_range (B (e2s_d x)) Ad))].
Qed.

(** * The lane kernel *)

Definition vand_m (a b : vmask) : vmask := fun i => (a i && b i)%bool.

Section Lanes.
Variables (W : nat) (fma : bool).

Definition c_floor : f64 := b64_of_bits 4359484439294640128.
Definition c_limit : f64 := b64_of_bits 4652148046329544704.

(** The lanes with [2^-55 <= |x| < 1016]; every other lane is evaluated on 0. *)
Definition e2_active (x : vec) : vmask :=
  vand_m (vle (vsplat c_floor) (vabs x)) (vlt (vabs x) (vsplat c_limit)).
Definition e2_xs (x : vec) : vec := vselect (e2_active x) x (vsplat (b64_of_bits 0)).
Definition e2_screened (x : vec) : Z := Z.land (Z.lnot (mask_bits W (e2_active x))) (lanes_mask W).

Definition e2_t (x : vec) : vec := vadd (vmul (e2_xs x) (vsplat c_512)) (vsplat ExpReduction.shifter).
Definition e2_n (x : vec) : vec := vsub (e2_t x) (vsplat ExpReduction.shifter).
Definition e2_d (x : vec) : vec := vsub (e2_xs x) (vmul (e2_n x) (vsplat c_inv512)).
Definition e2_hi (x : vec) : vec := tab_hi (e2_t x) (e2_screened x).
Definition e2_lo (x : vec) : vec := tab_lo (e2_t x) (e2_screened x).
Definition e2_scale (x : vec) : vec := tab_scale (e2_t x) (e2_screened x).

(** Stage A. *)
Definition e2a_r (x : vec) : vec := vmul (e2_d x) (vsplat e2_lh).
Definition e2_stage_a_y (x : vec) : vec := lane_a_y (e2_hi x) (e2_lo x) (e2a_r x).
Definition e2_stage_a_l (x : vec) : vec := lane_a_l (e2_hi x) (e2_lo x) (e2a_r x).

(** Stage B. *)
Definition e2b_p (x : vec) : vec := fst (vtwo_prod fma (e2_d x) (vsplat e2_lh)).
Definition e2b_e (x : vec) : vec := snd (vtwo_prod fma (e2_d x) (vsplat e2_lh)).
Definition e2b_rl (x : vec) : vec := vadd (e2b_e x) (vmul (e2_d x) (vsplat e2_ll)).
Definition e2b_rh (x : vec) : vec := vsub (vadd (e2b_p x) (vsplat c_split)) (vsplat c_split).
Definition e2b_rt (x : vec) : vec := vadd (vsub (e2b_p x) (e2b_rh x)) (e2b_rl x).
Definition e2_stage_b_y (x : vec) : vec := lane_b_y (e2_hi x) (e2_lo x) (e2b_rh x) (e2b_rt x).
Definition e2_stage_b_l (x : vec) : vec := lane_b_l (e2_hi x) (e2_lo x) (e2b_rh x) (e2b_rt x).

Definition e2_open (x : vec) : Z := Z.land (lanes_mask W) (Z.lnot (e2_screened x)).

Definition exp2_lanes (x : vec) : vec :=
  staged W (e2_open x) (e2_stage_a_y x) (e2_stage_a_l x) (e2_stage_b_y x) (e2_stage_b_l x)
    (e2_scale x) (fun i => Exp2.exp2_entry (x i)) c_e2a c_eb.

End Lanes.

(** * Each lane is the scalar function *)

Lemma e2_active_bit x i : e2_active x i = e2_screen (x i).
Proof.
  unfold e2_active, vand_m, vle, vlt, vsplat, vabs, e2_screen, c_floor, c_limit.
  rewrite (active_iff (x i) 4359484439294640128 4652148046329544704 ltac:(split; lia) ltac:(split; lia)).
  reflexivity.
Qed.

Lemma e2_open_lane W x i : (i < W)%nat -> Z.testbit (e2_open W x) (Z.of_nat i) = e2_screen (x i).
Proof.
  intros Hi. unfold e2_open, e2_screened. rewrite (open_bit W (e2_active x) i Hi). apply e2_active_bit.
Qed.

Lemma e2_lane_tab W x i : (i < W)%nat -> e2_screen (x i) = true ->
  e2_xs x i = x i /\
  e2_hi W x i = st_t_hi (e2s_j (x i)) /\ e2_lo W x i = st_t_lo (e2s_j (x i)) /\
  e2_scale W x i = pow2_word (e2s_k (x i)).
Proof.
  intros Hi S.
  assert (Xs : e2_xs x i = x i).
  { unfold e2_xs, vselect. rewrite e2_active_bit, S. reflexivity. }
  assert (Sc : Z.testbit (e2_screened W x) (Z.of_nat i) = false).
  { unfold e2_screened. rewrite (screened_bit W (e2_active x) i Hi), e2_active_bit, S. reflexivity. }
  unfold e2_hi, e2_lo, e2_scale, tab_hi, tab_lo, tab_scale, tab_nint. rewrite Sc. cbv iota.
  repeat split; [exact Xs | | | ]; (unfold e2_t, e2s_j, e2s_ni, e2s_t, e2s_k; cbv [vadd vmul vsplat]; rewrite Xs; reflexivity).
Qed.

Lemma e2_pair_a W x i : (i < W)%nat -> e2_screen (x i) = true ->
  e2_a_value (e2s_d (x i)) (e2s_j (x i)) = (e2_stage_a_y W x i, e2_stage_a_l W x i).
Proof.
  intros Hi S. destruct (e2_lane_tab W x i Hi S) as [Xs [H1 [H2 H3]]].
  pose proof (lane_a_pair (e2_hi W x) (e2_lo W x) (e2a_r x) (e2s_j (x i)) i H1 H2) as E.
  unfold e2_stage_a_y, e2_stage_a_l. rewrite <- E. unfold e2_a_value. f_equal.
  cbv [e2a_r e2_d e2_n e2_t vmul vsub vadd vsplat e2s_d e2s_n e2s_t]. rewrite Xs. reflexivity.
Qed.

(** [d·LN2_HI] is a product Dekker's algorithm handles (Exp2Product.v). *)
Lemma e2_domain d : finite d -> Rabs (B d) <= bpow radix2 (-10) -> (B d = 0 \/ bpow radix2 (-62) <= Rabs (B d)) ->
  Rabs (B e2_lh) <= bpow radix2 0 /\ in_two_prod_domain (B d) (B e2_lh).
Proof.
  intros Fd Ad Dlo.
  pose proof e2_lh_range as Lh.
  assert (Lh' : Rabs (B e2_lh) <= 0.693148).
  { rewrite e2_lh_val. unfold Rdiv. rewrite Rabs_pos_eq by lra. lra. }
  split; [change (bpow radix2 0) with 1; lra | ].
  unfold in_two_prod_domain. destruct Dlo as [D0 | Dl].
  - left. rewrite D0. ring.
  - right. rewrite Rabs_mult, (Rabs_pos_eq (B e2_lh)) by lra.
    apply Rle_trans with (bpow radix2 (-62) * 0.69).
    + bpow_num. lra.
    + apply Rmult_le_compat; try apply bpow_ge_0; lra.
Qed.

Lemma e2_pair_b W fma x i : (i < W)%nat -> e2_screen (x i) = true ->
  e2_b_value (e2s_d (x i)) (e2s_j (x i)) = (e2_stage_b_y W fma x i, e2_stage_b_l W fma x i).
Proof.
  intros Hi S. destruct (e2_lane_tab W x i Hi S) as [Xs [H1 [H2 H3]]].
  destruct (e2_screen_ok (x i) S) as [Fx [Xlo Xhi]].
  pose proof (exp2_reduce_ok (x i) Fx Xlo Xhi) as RD. rewrite exp2_reduce_eq in RD. cbv iota in RD.
  destruct RD as [ni [Fn [Bn [Ni [JK [J K]]]]]]. destruct K as [K [Fd [Bd [Ad Dlo]]]].
  destruct (e2_domain _ Fd Ad Dlo) as [Bl Dom].
  assert (Hd : e2_d x i = e2s_d (x i)).
  { cbv [e2_d e2_n e2_t vmul vsub vadd vsplat e2s_d e2s_n e2s_t]. rewrite Xs. reflexivity. }
  pose proof (two_prod64_fst (e2s_d (x i)) e2_lh) as PF.
  destruct (two_prod64 (e2s_d (x i)) e2_lh) as [p e] eqn:TPE. cbn [fst snd] in PF.
  assert (Hp : e2b_p fma x i = p).
  { unfold e2b_p. rewrite vtwo_prod_fst. cbv [vmul vsplat]. rewrite Hd. symmetry. exact PF. }
  assert (He : e2b_e fma x i = e).
  { unfold e2b_e.
    pose proof (vtwo_prod_snd fma (-10) 0 (e2_d x) (vsplat e2_lh) i ltac:(rewrite Hd; exact Fd) e2_lh_finite
      ltac:(rewrite Hd; exact Ad) Bl ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Hd; exact Dom)) as T.
    cbv [vsplat] in T. rewrite Hd, TPE in T. exact T. }
  pose proof (lane_b_pair (e2_hi W x) (e2_lo W x) (e2b_rh fma x) (e2b_rt fma x) (e2s_j (x i)) i H1 H2) as E.
  unfold e2_stage_b_y, e2_stage_b_l. rewrite <- E. unfold e2_b_value, exp2_product. rewrite TPE. cbv iota.
  unfold split_hi. f_equal.
  - cbv [e2b_rh vsub vadd vsplat]. rewrite Hp. reflexivity.
  - cbv [e2b_rt e2b_rh e2b_rl vsub vadd vmul vsplat]. rewrite Hp, He, Hd. reflexivity.
Qed.

(** Where the screen passes and the stages return a word, it is [exp2]'s. *)
Lemma exp2_entry_of_stages x v : e2_screen x = true -> exp2_stages x = Some v -> Exp2.exp2_entry x = v.
Proof.
  intros S St. destruct (e2_screen_ok x S) as [Fx [Xlo Xhi]].
  destruct (Exp2Stages.exp2_stages_ok x v St) as [Fv Bv].
  unfold Exp2.exp2_entry.
  assert (Nan : is_nan 53 1024 x = false) by (destruct x; try reflexivity; discriminate).
  rewrite Nan. destruct e2_edges as [Ov Ze].
  assert (Over : Exp2.fle e2_overflow x = false).
  { apply Exp2.fle_false; [exact e2_overflow_finite | exact Fx | rewrite Ov; apply Rabs_lt_inv in Xhi; lra]. }
  rewrite Over.
  assert (Zero : Exp2.fle x e2_zero = false).
  { apply Exp2.fle_false; [exact Fx | exact e2_zero_finite | rewrite Ze; apply Rabs_lt_inv in Xhi; lra]. }
  rewrite Zero.
  destruct (Exp2.fle e2_one_low x && Exp2.flt x e2_one_high) eqn:One.
  - apply andb_true_iff in One as [Lo Hi].
    apply (Exp2.fle_true _ _ e2_one_low_finite Fx) in Lo.
    apply (Exp2.flt_true _ _ Fx e2_one_high_finite) in Hi.
    assert (R1 : rndF (exp (B x * ln 2)) = 1) by (apply exp2_round_one; lra).
    rewrite R1 in Bv.
    symmetry. apply f64_ext; [rewrite Bv, ExpFast.c_one_1; reflexivity | rewrite Bv; lra].
  - rewrite St. reflexivity.
Qed.

Theorem exp2_lanes_ok W fma x i : (i < W)%nat -> exp2_lanes W fma x i = Exp2.exp2_entry (x i).
Proof.
  intros Hi. unfold exp2_lanes. rewrite (staged_spec W (e2_open W x) _ _ _ _ _ _ _ _ i Hi).
  rewrite (e2_open_lane W x i Hi).
  destruct (e2_screen (x i)) eqn:S; [ | reflexivity].
  destruct (e2_screen_ok (x i) S) as [Fx [Xlo Xhi]].
  destruct (e2_lane_tab W x i Hi S) as [Xs [H1 [H2 H3]]].
  pose proof (exp2_a_lane (x i) _ _ Fx Xlo Xhi (e2_pair_a W x i Hi S)) as EA.
  pose proof (exp2_b_lane (x i) _ _ Fx Xlo Xhi (e2_pair_b W fma x i Hi S)) as EB.
  destruct (lane_decided (e2_stage_a_y W x i) (e2_stage_a_l W x i) c_e2a) eqn:VA.
  - rewrite H3.
    assert (St : exp2_stages (x i) = Some (lane_value (e2_stage_a_y W x i) (e2_stage_a_l W x i) c_e2a (e2s_k (x i)))).
    { unfold exp2_stages. rewrite S, EA. try rewrite VA. reflexivity. }
    rewrite (exp2_entry_of_stages (x i) _ S St). unfold lane_value. reflexivity.
  - destruct (lane_decided (e2_stage_b_y W fma x i) (e2_stage_b_l W fma x i) c_eb) eqn:VB.
    + rewrite H3.
      assert (St : exp2_stages (x i) = Some (lane_value (e2_stage_b_y W fma x i) (e2_stage_b_l W fma x i) c_eb (e2s_k (x i)))).
      { unfold exp2_stages. rewrite S, EA, EB. try rewrite VA. try rewrite VB. reflexivity. }
      rewrite (exp2_entry_of_stages (x i) _ S St). unfold lane_value. reflexivity.
    + reflexivity.
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem exp2_slice_ok fma pad plan xs :
  LaneDriver.drive (Exp2.exp2_entry) pad
    (fun w x => exp2_lanes w fma x) plan xs
  = List.map (Exp2.exp2_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply exp2_lanes_ok, H.
Qed.
