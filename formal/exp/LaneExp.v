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
Require ExpReduction ExpStageTables StageGappa ExpStageReduction ExpStageA ExpStageB ExpEntry.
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

Definition pow2_word (k : Z) : f64 := b64_of_bits (((k + 1023) * 2 ^ 52) mod two64)%Z.

(** The lane's test and product on the words [y] and [l] of a stage. *)
Definition lane_low (y l e : f64) : f64 := fadd y (fsub l e).
Definition lane_high (y l e : f64) : f64 := fadd y (fadd l e).
Definition lane_decided (y l e : f64) : bool :=
  (bits_of_b64 (lane_low y l e) =? bits_of_b64 (lane_high y l e))%Z.
Definition lane_value (y l e : f64) (k : Z) : f64 := fmul (lane_low y l e) (pow2_word k).

Lemma pow2_word_eq k : (-1016 <= k <= 1016)%Z -> pow2_word k = b64_of_bits ((k + 1023) * 2 ^ 52)%Z.
Proof.
  intros Hk. unfold pow2_word, two64. rewrite Z.mod_small; [reflexivity | ]. split; nia.
Qed.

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

Definition lanes_mask : Z := (2 ^ Z.of_nat W - 1)%Z.
Definition c704 : f64 := b64_of_bits 4649403665306615808.

Definition open_bits (x : vec) : Z := mask_bits W (vlt (vabs x) (vsplat c704)).
Definition screened_bits (x : vec) : Z := Z.land (Z.lnot (open_bits x)) lanes_mask.

(** [reduce]: the reduction of every lane, and the table pair and [2^k] of
    every lane the screen passes (a screened lane takes [n = 0]). *)
Definition lt_t (x : vec) : vec := vadd (vmul x (vsplat st_inv)) (vsplat ExpReduction.shifter).
Definition lt_n (x : vec) : vec := vsub (lt_t x) (vsplat ExpReduction.shifter).
Definition lt_r1 (x : vec) : vec := vsub x (vmul (lt_n x) (vsplat st_l1)).
Definition lt_nint (x : vec) (i : nat) : Z :=
  if Z.testbit (screened_bits x) (Z.of_nat i) then 0%Z
  else (bits_of_b64 (lt_t x i) - bits_of_b64 ExpReduction.shifter)%Z.
Definition lt_hi (x : vec) : vec := fun i => st_t_hi (Z.to_nat (Z.land (lt_nint x i) 511)).
Definition lt_lo (x : vec) : vec := fun i => st_t_lo (Z.to_nat (Z.land (lt_nint x i) 511)).
Definition lt_scale (x : vec) : vec := fun i => pow2_word (Z.shiftr (lt_nint x i) 9).

(** Stage A. *)
Definition la_r (x : vec) : vec := vsub (lt_r1 x) (vmul (lt_n x) (vsplat st_l2d)).
Definition la_p (x : vec) : vec :=
  vadd (vsplat st_d3) (vmul (la_r x) (vadd (vsplat st_d4) (vmul (la_r x) (vsplat st_d5)))).
Definition la_u (x : vec) : vec :=
  vadd (la_r x) (vmul (vmul (la_r x) (la_r x)) (vadd (vsplat c_half) (vmul (la_r x) (la_p x)))).
Definition stage_a_y (x : vec) : vec := lt_hi x.
Definition stage_a_l (x : vec) : vec := vadd (lt_lo x) (vmul (lt_hi x) (la_u x)).

(** Stage B. *)
Definition lb_p2 (x : vec) : vec := vmul (lt_n x) (vsplat st_l2).
Definition lb_r0 (x : vec) : vec := vsub (lt_r1 x) (lb_p2 x).
Definition lb_rh (x : vec) : vec := vsub (vadd (lb_r0 x) (vsplat c_split)) (vsplat c_split).
Definition lb_rt (x : vec) : vec :=
  vsub (vsub (vsub (lt_r1 x) (lb_rh x)) (lb_p2 x)) (vmul (lt_n x) (vsplat st_l3)).
Definition lb_rhi (x : vec) : vec := vadd (lb_rh x) (lb_rt x).
Definition lb_p (x : vec) : vec :=
  vadd (vsplat st_d3) (vmul (lb_rhi x) (vadd (vsplat st_d4) (vmul (lb_rhi x) (vsplat st_d5)))).
Definition lb_q (x : vec) : vec :=
  vmul (vmul (lb_rhi x) (lb_rhi x)) (vadd (vsplat c_half) (vmul (lb_rhi x) (lb_p x))).
Definition lb_a (x : vec) : vec := vto_float (vand_u (vto_bits (lt_hi x)) (usplat high21)).
Definition lb_rest (x : vec) : vec :=
  vadd (lt_lo x) (vadd (vmul (lt_lo x) (lb_rhi x))
    (vadd (vmul (vsub (lt_hi x) (lb_a x)) (lb_rh x)) (vmul (lt_hi x) (vadd (lb_rt x) (lb_q x))))).
Definition lb_b (x : vec) : vec := vmul (lb_a x) (lb_rh x).
Definition lb_s (x : vec) : vec := vadd (lt_hi x) (lb_b x).
Definition lb_e (x : vec) : vec := vsub (lb_b x) (vsub (lb_s x) (lt_hi x)).
Definition stage_b_y (x : vec) : vec := lb_s x.
Definition stage_b_l (x : vec) : vec := vadd (lb_e x) (lb_rest x).

(** [decide]: [low] and the mask of the lanes whose two bounds have equal encodings. *)
Definition ldecide (y l : vec) (e : f64) : vec * Z :=
  let low := vadd y (vsub l (vsplat e)) in
  let high := vadd y (vadd l (vsplat e)) in
  (low, mask_bits W (veq_u (vto_bits low) (vto_bits high))).

Definition lane_open (x : vec) : Z := Z.land lanes_mask (Z.lnot (screened_bits x)).
Definition lane_low_a (x : vec) : vec := fst (ldecide (stage_a_y x) (stage_a_l x) c_ea).
Definition lane_d_a (x : vec) : Z := snd (ldecide (stage_a_y x) (stage_a_l x) c_ea).
Definition lane_decided0 (x : vec) : Z := Z.land (lane_d_a x) (lane_open x).
Definition lane_pending (x : vec) : Z := Z.land (lane_open x) (Z.lnot (lane_decided0 x)).
Definition lane_low_b (x : vec) : vec := fst (ldecide (stage_b_y x) (stage_b_l x) c_eb).
Definition lane_d_b (x : vec) : Z := snd (ldecide (stage_b_y x) (stage_b_l x) c_eb).
Definition lane_take_b (x : vec) : Z := Z.land (lane_pending x) (lane_d_b x).
(** Stage B runs only when a lane the screen passes is left undecided. *)
Definition ch_low (x : vec) : vec :=
  if negb (lane_pending x =? 0)%Z
  then (let take := lane_take_b x in vselect (fun i => Z.testbit take (Z.of_nat i)) (lane_low_b x) (lane_low_a x))
  else lane_low_a x.
Definition ch_decided (x : vec) : Z :=
  if negb (lane_pending x =? 0)%Z then Z.lor (lane_decided0 x) (lane_take_b x) else lane_decided0 x.

Definition exp_lanes (x : vec) : vec :=
  let decided := ch_decided x in
  let low := ch_low x in
  fun i => if Z.testbit decided (Z.of_nat i)
           then fmul (low i) (lt_scale x i) else ExpEntry.exp_entry (x i).

End Lanes.

(** * Each lane is the scalar function *)

Lemma screen_flt xi : flt (b64_abs xi) c704 = screen xi.
Proof.
  apply Bool.eq_true_iff_eq. unfold c704.
  rewrite (flt_abs_bits xi 4649403665306615808 ltac:(split; lia)).
  unfold screen. rewrite Z.ltb_lt. reflexivity.
Qed.

Lemma lanes_mask_bit W i : (i < W)%nat -> Z.testbit (lanes_mask W) (Z.of_nat i) = true.
Proof.
  intros Hi. unfold lanes_mask. replace (2 ^ Z.of_nat W - 1)%Z with (Z.ones (Z.of_nat W)) by (rewrite Z.ones_equiv; lia).
  apply Z.ones_spec_low. lia.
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
  intros Hi S. unfold lt_hi, lt_lo, lt_scale, lt_nint. rewrite (screened_lane W x i Hi), S. cbn [negb].
  cbv iota. repeat split; reflexivity.
Qed.

Lemma pair_a W x i : (i < W)%nat -> screen (x i) = true ->
  stage_a_value (sx_n (x i)) (sx_r1 (x i)) (sx_j (x i)) = (stage_a_y W x i, stage_a_l W x i).
Proof.
  intros Hi S. destruct (lane_tab W x i Hi S) as [H1 [H2 H3]].
  unfold stage_a_value, stage_a_at. cbv [stage_a_y stage_a_l la_u la_p la_r lt_r1 lt_n lt_t vadd vsub vmul vsplat].
  rewrite H1, H2. reflexivity.
Qed.

Lemma pair_b W x i : (i < W)%nat -> screen (x i) = true ->
  stage_b_value (sx_n (x i)) (sx_r1 (x i)) (sx_j (x i)) = (stage_b_y W x i, stage_b_l W x i).
Proof.
  intros Hi S. destruct (lane_tab W x i Hi S) as [H1 [H2 H3]].
  unfold stage_b_value, stage_b_at, fast_two_sum64.
  cbv [stage_b_y stage_b_l lb_s lb_e lb_rest lb_b lb_a lb_q lb_p lb_rhi lb_rt lb_rh lb_r0 lb_p2 lt_r1 lt_n lt_t vadd vsub vmul vsplat vto_float vand_u vto_bits usplat].
  rewrite H1, H2. reflexivity.
Qed.

Lemma ldecide_bit W (y l : vec) (e : f64) i : (i < W)%nat ->
  Z.testbit (snd (ldecide W y l e)) (Z.of_nat i) = lane_decided (y i) (l i) e.
Proof.
  intros Hi. unfold ldecide. cbn [snd]. rewrite mask_bits_test.
  assert (L : (i <? W)%nat = true) by (apply Nat.ltb_lt; exact Hi). rewrite L. cbn [andb].
  unfold veq_u, vto_bits, vadd, vsub, vsplat, lane_decided, lane_low, lane_high. reflexivity.
Qed.

Lemma d_bit_a W x i : (i < W)%nat ->
  Z.testbit (lane_d_a W x) (Z.of_nat i) = lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea.
Proof. intros Hi. exact (ldecide_bit W (stage_a_y W x) (stage_a_l W x) c_ea i Hi). Qed.

Lemma d_bit_b W x i : (i < W)%nat ->
  Z.testbit (lane_d_b W x) (Z.of_nat i) = lane_decided (stage_b_y W x i) (stage_b_l W x i) c_eb.
Proof. intros Hi. exact (ldecide_bit W (stage_b_y W x) (stage_b_l W x) c_eb i Hi). Qed.

Lemma pending_bit W x i : (i < W)%nat ->
  Z.testbit (lane_pending W x) (Z.of_nat i) =
  (screen (x i) && negb (lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea))%bool.
Proof.
  intros Hi. unfold lane_pending, lane_decided0.
  rewrite Z.land_spec, Z.lnot_spec by lia. rewrite Z.land_spec, (open_lane W x i Hi), (d_bit_a W x i Hi).
  generalize (screen (x i)) (lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea). intros u v. destruct u, v; reflexivity.
Qed.

Lemma take_bit W x i : (i < W)%nat ->
  Z.testbit (lane_take_b W x) (Z.of_nat i) =
  (screen (x i) && negb (lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea)
   && lane_decided (stage_b_y W x i) (stage_b_l W x i) c_eb)%bool.
Proof.
  intros Hi. unfold lane_take_b. rewrite Z.land_spec, (pending_bit W x i Hi), (d_bit_b W x i Hi). reflexivity.
Qed.

Lemma decided0_bit W x i : (i < W)%nat ->
  Z.testbit (lane_decided0 W x) (Z.of_nat i) =
  (screen (x i) && lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea)%bool.
Proof.
  intros Hi. unfold lane_decided0. rewrite Z.land_spec, (open_lane W x i Hi), (d_bit_a W x i Hi).
  generalize (screen (x i)) (lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea). intros u v. destruct u, v; reflexivity.
Qed.

(** The chunk's final decision and low word, on one lane. *)
Lemma chunk_decided_bit W x i : (i < W)%nat ->
  Z.testbit (ch_decided W x) (Z.of_nat i) =
  (screen (x i) && (lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea
                    || lane_decided (stage_b_y W x i) (stage_b_l W x i) c_eb))%bool.
Proof.
  intros Hi. unfold ch_decided.
  pose proof (decided0_bit W x i Hi) as D0. pose proof (take_bit W x i Hi) as TB.
  pose proof (pending_bit W x i Hi) as PB.
  destruct (negb (lane_pending W x =? 0)%Z) eqn:NP.
  - rewrite Z.lor_spec, D0, TB.
    generalize (screen (x i)) (lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea)
      (lane_decided (stage_b_y W x i) (stage_b_l W x i) c_eb). intros u v w. destruct u, v, w; reflexivity.
  - assert (P0 : lane_pending W x = 0%Z).
    { apply negb_false_iff in NP. apply Z.eqb_eq in NP. exact NP. }
    rewrite P0, Z.bits_0 in PB. rewrite D0.
    revert PB.
    generalize (screen (x i)) (lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea)
      (lane_decided (stage_b_y W x i) (stage_b_l W x i) c_eb). intros u v w. destruct u, v, w; intros PB; try discriminate PB; reflexivity.
Qed.

Lemma ldecide_low W (y l : vec) (e : f64) i : fst (ldecide W y l e) i = lane_low (y i) (l i) e.
Proof. unfold ldecide. cbn [fst]. unfold vadd, vsub, vsplat, lane_low. reflexivity. Qed.

Lemma chunk_low_a W x i : (i < W)%nat ->
  lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea = true -> screen (x i) = true ->
  ch_low W x i = lane_low (stage_a_y W x i) (stage_a_l W x i) c_ea.
Proof.
  intros Hi VA S. rewrite <- (ldecide_low W (stage_a_y W x) (stage_a_l W x) c_ea i). unfold ch_low.
  destruct (negb (lane_pending W x =? 0)%Z); [ | reflexivity].
  cbv zeta. unfold vselect. rewrite (take_bit W x i Hi), S, VA. reflexivity.
Qed.

Lemma chunk_low_b W x i : (i < W)%nat ->
  lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea = false -> screen (x i) = true ->
  lane_decided (stage_b_y W x i) (stage_b_l W x i) c_eb = true ->
  ch_low W x i = lane_low (stage_b_y W x i) (stage_b_l W x i) c_eb.
Proof.
  intros Hi VA S VB. rewrite <- (ldecide_low W (stage_b_y W x) (stage_b_l W x) c_eb i). unfold ch_low.
  assert (NP : negb (lane_pending W x =? 0)%Z = true).
  { destruct (lane_pending W x =? 0)%Z eqn:E; [ | reflexivity]. apply Z.eqb_eq in E.
    pose proof (pending_bit W x i Hi) as PB. rewrite E, Z.bits_0, S, VA in PB. discriminate. }
  rewrite NP. cbv zeta. unfold vselect. rewrite (take_bit W x i Hi), S, VA, VB. reflexivity.
Qed.

Theorem exp_lanes_ok W x i : (i < W)%nat -> exp_lanes W x i = ExpEntry.exp_entry (x i).
Proof.
  intros Hi. unfold exp_lanes. cbv zeta. rewrite (chunk_decided_bit W x i Hi).
  destruct (screen (x i)) eqn:S; [ | reflexivity].
  destruct (screen_ok (x i) S) as [Fx Hx].
  destruct (lane_tab W x i Hi S) as [T1 [T2 T3]].
  pose proof (stage_a_lane (x i) _ _ Fx Hx (pair_a W x i Hi S)) as EA.
  pose proof (stage_b_lane (x i) _ _ Fx Hx (pair_b W x i Hi S)) as EB.
  destruct (lane_decided (stage_a_y W x i) (stage_a_l W x i) c_ea) eqn:VA.
  - cbn [orb andb]. rewrite (chunk_low_a W x i Hi VA S), T3.
    unfold ExpEntry.exp_entry, exp_stages. rewrite S, EA. unfold lane_value. reflexivity.
  - destruct (lane_decided (stage_b_y W x i) (stage_b_l W x i) c_eb) eqn:VB.
    + cbn [orb andb]. rewrite (chunk_low_b W x i Hi VA S VB), T3.
      unfold ExpEntry.exp_entry, exp_stages. rewrite S, EA, EB. unfold lane_value. reflexivity.
    + reflexivity.
Qed.
