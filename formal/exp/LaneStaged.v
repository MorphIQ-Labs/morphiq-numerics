(** The staged evaluation shared by the exponentials' lane kernels (docs/lanes.md §4).

    [exp], [exp2] and the general branch of [expm1] run stage A on every lane
    the screen passes and stage B only when such a lane is undecided; each
    lane that neither decides takes the scalar function's word. A stage is a
    pair of words [(y, l)] and a bound [e]; its test compares the encodings of
    [y + (l − e)] and [y + (l + e)], and the result is that sum times [2^k].
    [staged_spec] says what every lane of the chunk holds, in terms of the lane's own
    words alone. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add LaneModel.
Require ExpReduction ExpStageTables ExpStageReduction ExpStageA ExpStageB.
Import ExpStageTables.

Open Scope R_scope.

(** * One lane's test and product *)

Definition pow2_word (k : Z) : f64 := b64_of_bits (((k + 1023) * 2 ^ 52) mod two64)%Z.

Definition lane_low (y l e : f64) : f64 := fadd y (fsub l e).
Definition lane_high (y l e : f64) : f64 := fadd y (fadd l e).
Definition lane_decided (y l e : f64) : bool :=
  (bits_of_b64 (lane_low y l e) =? bits_of_b64 (lane_high y l e))%Z.
Definition lane_value (y l e : f64) (k : Z) : f64 := fmul (lane_low y l e) (pow2_word k).

Lemma pow2_word_eq k : (-1016 <= k <= 1016)%Z -> pow2_word k = b64_of_bits ((k + 1023) * 2 ^ 52)%Z.
Proof.
  intros Hk. unfold pow2_word, two64. rewrite Z.mod_small; [reflexivity | ]. split; nia.
Qed.

(** * The chunk *)

Definition lanes_mask (W : nat) : Z := (2 ^ Z.of_nat W - 1)%Z.

Lemma lanes_mask_bit W i : (i < W)%nat -> Z.testbit (lanes_mask W) (Z.of_nat i) = true.
Proof.
  intros Hi. unfold lanes_mask. replace (2 ^ Z.of_nat W - 1)%Z with (Z.ones (Z.of_nat W)) by (rewrite Z.ones_equiv; lia).
  apply Z.ones_spec_low. lia.
Qed.

(** [decide] on every lane: [low = y + (l − e)] and the mask of the lanes whose
    two bounds have equal encodings. *)
Definition ldecide (W : nat) (y l : vec) (e : f64) : vec * Z :=
  let low := vadd y (vsub l (vsplat e)) in
  let high := vadd y (vadd l (vsplat e)) in
  (low, mask_bits W (veq_u (vto_bits low) (vto_bits high))).

Lemma ldecide_bit W (y l : vec) (e : f64) i : (i < W)%nat ->
  Z.testbit (snd (ldecide W y l e)) (Z.of_nat i) = lane_decided (y i) (l i) e.
Proof.
  intros Hi. unfold ldecide. cbn [snd]. rewrite mask_bits_test.
  assert (L : (i <? W)%nat = true) by (apply Nat.ltb_lt; exact Hi). rewrite L. cbn [andb].
  unfold veq_u, vto_bits, vadd, vsub, vsplat, lane_decided, lane_low, lane_high. reflexivity.
Qed.

Lemma ldecide_low W (y l : vec) (e : f64) i : fst (ldecide W y l e) i = lane_low (y i) (l i) e.
Proof. unfold ldecide. cbn [fst]. unfold vadd, vsub, vsplat, lane_low. reflexivity. Qed.



(** The lanes a mask passes, as [open] bits: a kernel forms [screened = !mask & lanes_mask]
    and [open = lanes_mask & !screened]. *)
Lemma screened_bit W (m : vmask) i : (i < W)%nat ->
  Z.testbit (Z.land (Z.lnot (mask_bits W m)) (lanes_mask W)) (Z.of_nat i) = negb (m i).
Proof.
  intros Hi. rewrite Z.land_spec, Z.lnot_spec by lia. rewrite (lanes_mask_bit W i Hi), mask_bits_test.
  assert (L : (i <? W)%nat = true) by (apply Nat.ltb_lt; exact Hi). rewrite L.
  destruct (m i); reflexivity.
Qed.

Lemma open_bit W (m : vmask) i : (i < W)%nat ->
  Z.testbit (Z.land (lanes_mask W) (Z.lnot (Z.land (Z.lnot (mask_bits W m)) (lanes_mask W)))) (Z.of_nat i) = m i.
Proof.
  intros Hi. rewrite Z.land_spec, Z.lnot_spec by lia.
  rewrite (lanes_mask_bit W i Hi), (screened_bit W m i Hi). rewrite negb_involutive. reflexivity.
Qed.

(** * The table and the two stages' polynomials, lane by lane *)

(** The table pair and [2^k] of every lane, from the shifted reduction
    [t = x·512 + 1.5·2^52 (+ …)] (docs/exp.md §3). A lane whose bit is set in
    [screened] takes [n = 0] and is discarded by the caller. *)
Definition tab_nint (t : vec) (screened : Z) (i : nat) : Z :=
  if Z.testbit screened (Z.of_nat i) then 0%Z
  else (bits_of_b64 (t i) - bits_of_b64 ExpReduction.shifter)%Z.
Definition tab_hi (t : vec) (screened : Z) : vec := fun i => st_t_hi (Z.to_nat (Z.land (tab_nint t screened i) 511)).
Definition tab_lo (t : vec) (screened : Z) : vec := fun i => st_t_lo (Z.to_nat (Z.land (tab_nint t screened i) 511)).
Definition tab_scale (t : vec) (screened : Z) : vec := fun i => pow2_word (Z.shiftr (tab_nint t screened i) 9).

(** Stage A's polynomial at the reduced argument [r]. *)
Definition sa_p (r : vec) : vec :=
  vadd (vsplat st_d3) (vmul r (vadd (vsplat st_d4) (vmul r (vsplat st_d5)))).
Definition sa_u (r : vec) : vec :=
  vadd r (vmul (vmul r r) (vadd (vsplat ExpStageA.c_half) (vmul r (sa_p r)))).
Definition lane_a_y (hi lo r : vec) : vec := hi.
Definition lane_a_l (hi lo r : vec) : vec := vadd lo (vmul hi (sa_u r)).

Lemma lane_a_pair hi lo r j i :
  hi i = st_t_hi j -> lo i = st_t_lo j ->
  ExpStageA.stage_a_at (r i) j = (lane_a_y hi lo r i, lane_a_l hi lo r i).
Proof.
  intros H1 H2. unfold ExpStageA.stage_a_at, lane_a_y, lane_a_l, sa_u, sa_p, vadd, vmul, vsplat.
  rewrite H1, H2. reflexivity.
Qed.

(** Stage B's evaluation at [r_h] and [r_t]. *)
Definition sb_rhi (rh rt : vec) : vec := vadd rh rt.
Definition sb_p (rh rt : vec) : vec :=
  vadd (vsplat st_d3) (vmul (sb_rhi rh rt) (vadd (vsplat st_d4) (vmul (sb_rhi rh rt) (vsplat st_d5)))).
Definition sb_q (rh rt : vec) : vec :=
  vmul (vmul (sb_rhi rh rt) (sb_rhi rh rt))
    (vadd (vsplat ExpStageA.c_half) (vmul (sb_rhi rh rt) (sb_p rh rt))).
Definition sb_a (hi : vec) : vec := vto_float (vand_u (vto_bits hi) (usplat ExpStageB.high21)).
Definition sb_rest (hi lo rh rt : vec) : vec :=
  vadd lo (vadd (vmul lo (sb_rhi rh rt))
    (vadd (vmul (vsub hi (sb_a hi)) rh) (vmul hi (vadd rt (sb_q rh rt))))).
Definition sb_b (hi rh : vec) : vec := vmul (sb_a hi) rh.
Definition sb_s (hi rh : vec) : vec := vadd hi (sb_b hi rh).
Definition sb_e (hi rh : vec) : vec := vsub (sb_b hi rh) (vsub (sb_s hi rh) hi).
Definition lane_b_y (hi lo rh rt : vec) : vec := sb_s hi rh.
Definition lane_b_l (hi lo rh rt : vec) : vec := vadd (sb_e hi rh) (sb_rest hi lo rh rt).

Lemma lane_b_pair hi lo rh rt j i :
  hi i = st_t_hi j -> lo i = st_t_lo j ->
  ExpStageB.stage_b_at (rh i) (rt i) j = (lane_b_y hi lo rh rt i, lane_b_l hi lo rh rt i).
Proof.
  intros H1 H2. unfold ExpStageB.stage_b_at, fast_two_sum64.
  cbv [lane_b_y lane_b_l sb_s sb_e sb_rest sb_b sb_a sb_q sb_p sb_rhi vadd vsub vmul vsplat vto_float vand_u vto_bits usplat].
  rewrite H1, H2. reflexivity.
Qed.

Section Staged.
Variable W : nat.
(** The lanes (bit [i]) the screen passes; the stages' words and bounds; the
    power of two of every lane; the word of a lane no stage decides. *)
Variables (open : Z) (yA lA yB lB scale fallback : vec) (eA eB : f64).

Definition st_d_a : Z := snd (ldecide W yA lA eA).
Definition st_decided0 : Z := Z.land st_d_a open.
Definition st_pending : Z := Z.land open (Z.lnot st_decided0).
Definition st_d_b : Z := snd (ldecide W yB lB eB).
Definition st_take_b : Z := Z.land st_pending st_d_b.
Definition st_low : vec :=
  if negb (st_pending =? 0)%Z
  then (let take := st_take_b in vselect (fun i => Z.testbit take (Z.of_nat i)) (fst (ldecide W yB lB eB)) (fst (ldecide W yA lA eA)))
  else fst (ldecide W yA lA eA).
Definition st_decided : Z :=
  if negb (st_pending =? 0)%Z then Z.lor st_decided0 st_take_b else st_decided0.

Definition staged : vec :=
  let decided := st_decided in
  let low := st_low in
  fun i => if Z.testbit decided (Z.of_nat i) then fmul (low i) (scale i) else fallback i.

Lemma st_decided0_bit i : (i < W)%nat ->
  Z.testbit st_decided0 (Z.of_nat i) =
  (Z.testbit open (Z.of_nat i) && lane_decided (yA i) (lA i) eA)%bool.
Proof.
  intros Hi. unfold st_decided0, st_d_a. rewrite Z.land_spec, (ldecide_bit W yA lA eA i Hi).
  generalize (Z.testbit open (Z.of_nat i)) (lane_decided (yA i) (lA i) eA). intros u v. destruct u, v; reflexivity.
Qed.

Lemma st_pending_bit i : (i < W)%nat ->
  Z.testbit st_pending (Z.of_nat i) =
  (Z.testbit open (Z.of_nat i) && negb (lane_decided (yA i) (lA i) eA))%bool.
Proof.
  intros Hi. unfold st_pending. rewrite Z.land_spec, Z.lnot_spec by lia. rewrite (st_decided0_bit i Hi).
  generalize (Z.testbit open (Z.of_nat i)) (lane_decided (yA i) (lA i) eA). intros u v. destruct u, v; reflexivity.
Qed.

Lemma st_take_bit i : (i < W)%nat ->
  Z.testbit st_take_b (Z.of_nat i) =
  (Z.testbit open (Z.of_nat i) && negb (lane_decided (yA i) (lA i) eA) && lane_decided (yB i) (lB i) eB)%bool.
Proof.
  intros Hi. unfold st_take_b, st_d_b. rewrite Z.land_spec, (st_pending_bit i Hi), (ldecide_bit W yB lB eB i Hi). reflexivity.
Qed.

Lemma st_decided_bit i : (i < W)%nat ->
  Z.testbit st_decided (Z.of_nat i) =
  (Z.testbit open (Z.of_nat i) && (lane_decided (yA i) (lA i) eA || lane_decided (yB i) (lB i) eB))%bool.
Proof.
  intros Hi. unfold st_decided.
  pose proof (st_decided0_bit i Hi) as D0. pose proof (st_take_bit i Hi) as TB.
  pose proof (st_pending_bit i Hi) as PB.
  destruct (negb (st_pending =? 0)%Z) eqn:NP.
  - rewrite Z.lor_spec, D0, TB.
    generalize (Z.testbit open (Z.of_nat i)) (lane_decided (yA i) (lA i) eA) (lane_decided (yB i) (lB i) eB).
    intros u v w. destruct u, v, w; reflexivity.
  - assert (P0 : st_pending = 0%Z).
    { apply negb_false_iff in NP. apply Z.eqb_eq in NP. exact NP. }
    rewrite P0, Z.bits_0 in PB. rewrite D0. revert PB.
    generalize (Z.testbit open (Z.of_nat i)) (lane_decided (yA i) (lA i) eA) (lane_decided (yB i) (lB i) eB).
    intros u v w. destruct u, v, w; intros PB; try discriminate PB; reflexivity.
Qed.

Lemma st_low_a i : (i < W)%nat ->
  lane_decided (yA i) (lA i) eA = true -> Z.testbit open (Z.of_nat i) = true ->
  st_low i = lane_low (yA i) (lA i) eA.
Proof.
  intros Hi VA S. rewrite <- (ldecide_low W yA lA eA i). unfold st_low.
  destruct (negb (st_pending =? 0)%Z); [ | reflexivity].
  cbv zeta. unfold vselect. rewrite (st_take_bit i Hi), S, VA. reflexivity.
Qed.

Lemma st_low_b i : (i < W)%nat ->
  lane_decided (yA i) (lA i) eA = false -> Z.testbit open (Z.of_nat i) = true ->
  lane_decided (yB i) (lB i) eB = true -> st_low i = lane_low (yB i) (lB i) eB.
Proof.
  intros Hi VA S VB. rewrite <- (ldecide_low W yB lB eB i). unfold st_low.
  assert (NP : negb (st_pending =? 0)%Z = true).
  { destruct (st_pending =? 0)%Z eqn:E; [ | reflexivity]. apply Z.eqb_eq in E.
    pose proof (st_pending_bit i Hi) as PB. rewrite E, Z.bits_0, S, VA in PB. discriminate. }
  rewrite NP. cbv zeta. unfold vselect. rewrite (st_take_bit i Hi), S, VA, VB. reflexivity.
Qed.

(** What lane [i] of the chunk holds. *)
Theorem staged_spec i : (i < W)%nat ->
  staged i =
  if Z.testbit open (Z.of_nat i) then
    (if lane_decided (yA i) (lA i) eA then fmul (lane_low (yA i) (lA i) eA) (scale i)
     else if lane_decided (yB i) (lB i) eB then fmul (lane_low (yB i) (lB i) eB) (scale i)
     else fallback i)
  else fallback i.
Proof.
  intros Hi. unfold staged. cbv zeta. rewrite (st_decided_bit i Hi).
  destruct (Z.testbit open (Z.of_nat i)) eqn:S; [ | reflexivity].
  destruct (lane_decided (yA i) (lA i) eA) eqn:VA.
  - cbn [orb andb]. rewrite (st_low_a i Hi VA S). reflexivity.
  - destruct (lane_decided (yB i) (lB i) eB) eqn:VB.
    + cbn [orb andb]. rewrite (st_low_b i Hi VA S VB). reflexivity.
    + reflexivity.
Qed.

End Staged.

(** * The same merge on given decision masks *)

(** [expm1]'s general branch decides by numerical equality, and keeps the value
    an earlier region gave to a lane it does not decide. Its chunk is this merge
    of two stages' words, on the masks their tests give. *)
Section Merge.
Variable W : nat.
Variables (open dA dB : Z) (lowA lowB scale fallback : vec).

Definition mg_decided0 : Z := Z.land dA open.
Definition mg_pending : Z := Z.land open (Z.lnot mg_decided0).
Definition mg_take : Z := Z.land mg_pending dB.
Definition mg_low : vec :=
  if negb (mg_pending =? 0)%Z
  then (let take := mg_take in vselect (fun i => Z.testbit take (Z.of_nat i)) lowB lowA)
  else lowA.
Definition mg_decided : Z :=
  if negb (mg_pending =? 0)%Z then Z.lor mg_decided0 mg_take else mg_decided0.
Definition merged : vec :=
  let decided := mg_decided in
  let low := mg_low in
  fun i => if Z.testbit decided (Z.of_nat i) then fmul (low i) (scale i) else fallback i.

Local Notation bt z i := (Z.testbit z (Z.of_nat i)).

Lemma mg_decided0_bit i : (i < W)%nat -> bt mg_decided0 i = (bt dA i && bt open i)%bool.
Proof. intros Hi. unfold mg_decided0. rewrite Z.land_spec. reflexivity. Qed.

Lemma mg_pending_bit i : (i < W)%nat -> bt mg_pending i = (bt open i && negb (bt dA i))%bool.
Proof.
  intros Hi. unfold mg_pending. rewrite Z.land_spec, Z.lnot_spec by lia. rewrite (mg_decided0_bit i Hi).
  generalize (bt open i) (bt dA i). intros u v. destruct u, v; reflexivity.
Qed.

Lemma mg_take_bit i : (i < W)%nat -> bt mg_take i = (bt open i && negb (bt dA i) && bt dB i)%bool.
Proof. intros Hi. unfold mg_take. rewrite Z.land_spec, (mg_pending_bit i Hi). reflexivity. Qed.

Lemma mg_decided_bit i : (i < W)%nat -> bt mg_decided i = (bt open i && (bt dA i || bt dB i))%bool.
Proof.
  intros Hi. unfold mg_decided.
  pose proof (mg_decided0_bit i Hi) as D0. pose proof (mg_take_bit i Hi) as TB. pose proof (mg_pending_bit i Hi) as PB.
  destruct (negb (mg_pending =? 0)%Z) eqn:NP.
  - rewrite Z.lor_spec, D0, TB. generalize (bt open i) (bt dA i) (bt dB i). intros u v w. destruct u, v, w; reflexivity.
  - assert (P0 : mg_pending = 0%Z) by (apply negb_false_iff in NP; apply Z.eqb_eq in NP; exact NP).
    rewrite P0, Z.bits_0 in PB. rewrite D0. revert PB.
    generalize (bt open i) (bt dA i) (bt dB i). intros u v w. destruct u, v, w; intros PB; try discriminate PB; reflexivity.
Qed.

Lemma mg_low_a i : (i < W)%nat -> bt dA i = true -> bt open i = true -> mg_low i = lowA i.
Proof.
  intros Hi VA S. unfold mg_low. destruct (negb (mg_pending =? 0)%Z); [ | reflexivity].
  cbv zeta. unfold vselect. rewrite (mg_take_bit i Hi), S, VA. reflexivity.
Qed.

Lemma mg_low_b i : (i < W)%nat -> bt dA i = false -> bt open i = true -> bt dB i = true -> mg_low i = lowB i.
Proof.
  intros Hi VA S VB. unfold mg_low.
  assert (NP : negb (mg_pending =? 0)%Z = true).
  { destruct (mg_pending =? 0)%Z eqn:E; [ | reflexivity]. apply Z.eqb_eq in E.
    pose proof (mg_pending_bit i Hi) as PB. rewrite E, Z.bits_0, S, VA in PB. discriminate. }
  rewrite NP. cbv zeta. unfold vselect. rewrite (mg_take_bit i Hi), S, VA, VB. reflexivity.
Qed.

Theorem merged_spec i : (i < W)%nat ->
  merged i =
  if bt open i then
    (if bt dA i then fmul (lowA i) (scale i)
     else if bt dB i then fmul (lowB i) (scale i)
     else fallback i)
  else fallback i.
Proof.
  intros Hi. unfold merged. cbv zeta. rewrite (mg_decided_bit i Hi).
  destruct (bt open i) eqn:S; [ | reflexivity].
  destruct (bt dA i) eqn:VA.
  - cbn [orb andb]. rewrite (mg_low_a i Hi VA S). reflexivity.
  - destruct (bt dB i) eqn:VB.
    + cbn [orb andb]. rewrite (mg_low_b i Hi VA S VB). reflexivity.
    + reflexivity.
Qed.

End Merge.
