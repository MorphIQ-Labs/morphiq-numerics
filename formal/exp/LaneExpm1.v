(** [expm1] on SIMD lanes (docs/lanes.md §4, crates/morphiq-numerics/src/expm1/lanes.rs). *)

From Coq Require Import ZArith Reals Lia Lra Psatz Classical Bool Btauto.
From Flocq Require Import Core Relative IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Grid Encodings RoundingConstant RoundingTest
  LaneModel LaneDecide LaneTwoProd LaneDw LaneRelative.
From Q Require Q128.
From Gappa Require Gappa_definitions Gappa_round_def.
From Interval Require Import Tactic.
Require Import TableCheck.
Require ExpReduction ExpStageTables StageGappa ExpStageReduction ExpStageA ExpStageB ExpFast LaneStaged LaneExp
  Expm1Tables Expm1SmallPoly Expm1SmallSquare Expm1SmallSum Expm1SmallFast Expm1GeneralFast Expm1Subtract Expm1Scale Expm1Stages Expm1 Exp2 Ln1pTest.
Import ExpStageTables StageGappa ExpStageReduction ExpStageA ExpStageB LaneStaged LaneExp Expm1Tables Expm1SmallPoly Expm1SmallSquare
  Expm1SmallSum Expm1SmallFast Expm1GeneralFast Expm1SmallAccurate Expm1GeneralAccurate Expm1Subtract Expm1Scale Expm1Stages Expm1Thresholds.

Open Scope R_scope.

(** * The small polynomial *)

Section Small.
Variable fma : bool.

Definition ems_w8 (x : vec) : vec := vadd (vsplat em_c8) (vmul x (vsplat em_c9)).
Definition ems_w7 (x : vec) : vec := vadd (vsplat em_c7) (vmul x (ems_w8 x)).
Definition ems_w6 (x : vec) : vec := vadd (vsplat em_c6) (vmul x (ems_w7 x)).
Definition ems_w5 (x : vec) : vec := vadd (vsplat em_c5) (vmul x (ems_w6 x)).
Definition ems_w4 (x : vec) : vec := vadd (vsplat em_c4) (vmul x (ems_w5 x)).
Definition ems_w (x : vec) : vec := vadd (vsplat em_c3) (vmul x (ems_w4 x)).
Definition ems_sq (x : vec) : dwv := vtwo_prod fma x x.
Definition ems_t (x : vec) : vec := vmul (vmul x (fst (ems_sq x))) (ems_w x).
Definition ems_half (x : vec) : dwv :=
  vtwo_sum (vmul (vsplat ExpFast.c_half) (fst (ems_sq x))) (vmul (vsplat ExpFast.c_half) (snd (ems_sq x))).
Definition small_fast (x : vec) : dwv :=
  vadd_f64 (vadd_dw (x, vsplat ExpFast.c_zero) (ems_half x)) (ems_t x).

Lemma efv_eq x : em_small_fast_value x = add_f64_64 (fst (em_small_sum x)) (snd (em_small_sum x)) (em_tail x).
Proof. unfold em_small_fast_value. destruct (em_small_sum x). reflexivity. Qed.

Lemma ess_eq x : em_small_sum x = add64 x ExpFast.c_zero (fst (em_half_square x)) (snd (em_half_square x)).
Proof. unfold em_small_sum. destruct (em_half_square x). reflexivity. Qed.

Lemma ehs_eq x : em_half_square x =
  two_sum64 (fmul ExpFast.c_half (fst (two_prod64 x x))) (fmul ExpFast.c_half (snd (two_prod64 x x))).
Proof. unfold em_half_square. destruct (two_prod64 x x). reflexivity. Qed.

Lemma ems_t_eq (x : vec) i : fst (ems_sq x) i = fmul (x i) (x i) -> ems_t x i = em_tail (x i).
Proof.
  intros H. unfold ems_t, em_tail. cbv [vmul]. rewrite H.
  cbv [ems_w ems_w4 ems_w5 ems_w6 ems_w7 ems_w8 vmul vadd vsplat em_horner]. reflexivity.
Qed.

(** On a lane in the small region the lane's words are [em_small_fast_value]'s. *)
Lemma small_dom (xi : f64) : /2 ^ 54 <= Rabs (B xi) <= /32 -> in_two_prod_domain (B xi) (B xi).
Proof.
  intros X. right. rewrite Rabs_mult.
  apply Rle_trans with (bpow radix2 (-108)); [apply bpow_le; lia | ].
  assert (E : bpow radix2 (-108) = bpow radix2 (-54) * bpow radix2 (-54)) by (rewrite <- bpow_plus; reflexivity).
  assert (P : bpow radix2 (-54) = /2 ^ 54) by exact (bpow_m 54).
  rewrite E. pose proof (Rabs_pos (B xi)). assert (0 < bpow radix2 (-54)) by apply bpow_gt_0. rewrite P in *. nra.
Qed.

Lemma add_f64_64_cong a b c p c' : (a, b) = p -> c = c' -> add_f64_64 a b c = add_f64_64 (fst p) (snd p) c'.
Proof. intros H1 H2. subst. reflexivity. Qed.

Lemma small_fast_lane (x : vec) i : finite (x i) -> /2 ^ 54 <= Rabs (B (x i)) <= /32 ->
  (fst (small_fast x) i, snd (small_fast x) i) = em_small_fast_value (x i).
Proof.
  intros Fx X.
  assert (P5 : bpow radix2 (-5) = /2 ^ 5) by exact (bpow_m 5).
  assert (Ax : Rabs (B (x i)) <= bpow radix2 (-5)) by (rewrite P5; lra).
  pose proof (vtwo_prod_snd fma (-5) (-5) x x i Fx Fx Ax Ax ltac:(lia) ltac:(lia) ltac:(lia) (small_dom (x i) X)) as T.
  assert (Hsh : fst (ems_sq x) i = fmul (x i) (x i)) by (unfold ems_sq; apply vtwo_prod_fst).
  assert (Hsl : snd (ems_sq x) i = snd (two_prod64 (x i) (x i))) by (unfold ems_sq; exact T).
  assert (HH : (fst (ems_half x) i, snd (ems_half x) i) = em_half_square (x i)).
  { unfold ems_half. rewrite vtwo_sum_lane. rewrite ehs_eq. rewrite (two_prod64_fst (x i) (x i)).
    cbv [vmul vsplat]. rewrite Hsh, Hsl. reflexivity. }
  pose proof (f_equal fst HH) as H1. pose proof (f_equal snd HH) as H2. cbn [fst snd] in H1, H2.
  assert (P1 : (fst (vadd_dw (x, vsplat ExpFast.c_zero) (ems_half x)) i, snd (vadd_dw (x, vsplat ExpFast.c_zero) (ems_half x)) i)
               = em_small_sum (x i)).
  { rewrite vadd_dw_lane. cbn [fst snd]. unfold vsplat. rewrite ess_eq, H1, H2. reflexivity. }
  unfold small_fast. rewrite vadd_f64_lane. rewrite efv_eq.
  exact (add_f64_64_cong _ _ _ _ _ P1 (ems_t_eq x i Hsh)).
Qed.

End Small.

(** * The lane kernel *)

Definition vneg (a : vec) : vec := fun i => b64_opp (a i).
Definition vand_m (a b : vmask) : vmask := fun i => (a i && b i)%bool.

(** The relative rounding test, on words, as [lanes::decide_relative] writes it. *)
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

Definition c_64th : f64 := b64_of_bits 4575657221408423936.

Section Lanes.
Variables (W : nat) (fma : bool).

Definition em_tiny_m (x : vec) : vmask := vlt (vabs x) (vsplat em_tiny).
Definition em_small_m (x : vec) : vmask :=
  vand_m (vle (vsplat em_tiny) (vabs x)) (vlt (vabs x) (vsplat em_small)).
Definition em_general_m (x : vec) : vmask :=
  vand_m (vand_m (vle (vsplat em_small) (vabs x)) (vlt (vabs x) (vsplat LaneExp.c704))) (vlt (vsplat em_floor) x).

(** The small branch. *)
Definition em_small_bits (x : vec) : Z := mask_bits W (em_small_m x).
Definition em_ys (x : vec) : dwv := small_fast fma (vselect (em_small_m x) x (vsplat c_64th)).
Definition em_acc_s (x : vec) : Z := Z.land (mask_bits W (vdecide_relative (em_ys x) em_eps)) (em_small_bits x).
Definition em_val1 (x : vec) : vec :=
  if negb (em_small_bits x =? 0)%Z
  then (let acc := em_acc_s x in vselect (fun i => Z.testbit acc (Z.of_nat i)) (fst (em_ys x)) x)
  else x.
Definition em_dec1 (x : vec) : Z :=
  let tiny := mask_bits W (em_tiny_m x) in
  if negb (em_small_bits x =? 0)%Z then Z.lor tiny (em_acc_s x) else tiny.

(** The general branch: exp's stages on the lanes it passes, then the compensated
    subtraction of one. *)
Definition em_gen_bits (x : vec) : Z := mask_bits W (em_general_m x).
Definition em_input (x : vec) : vec := vselect (em_general_m x) x (vsplat ExpFast.c_one).
Definition em_scale (x : vec) : vec := LaneExp.lt_scale W (em_input x).
Definition em_inverse (x : vec) : vec :=
  vto_float (vsub_u (usplat (2046 * 2 ^ 52)) (vto_bits (em_scale x))).
Definition em_subtract (y l inverse : vec) (base : f64) : vec * Z :=
  let '(s, e) := vtwo_sum y (vneg inverse) in
  let lo := vadd e l in
  let eps := vadd (vsplat base) (vmul (vadd (vabs e) (vabs l)) (vsplat em_factor)) in
  let low := vadd s (vsub lo eps) in
  let high := vadd s (vadd lo eps) in
  (low, mask_bits W (vand_m (vle low high) (vle high low))).
Definition em_res_a (x : vec) : vec * Z :=
  em_subtract (LaneExp.stage_a_y W (em_input x)) (LaneExp.stage_a_l W (em_input x)) (em_inverse x) em_a_base.
Definition em_res_b (x : vec) : vec * Z :=
  em_subtract (LaneExp.stage_b_y W (em_input x)) (LaneExp.stage_b_l W (em_input x)) (em_inverse x) em_b_base.
Definition em_val2 (x : vec) : vec :=
  if negb (em_gen_bits x =? 0)%Z
  then merged (em_gen_bits x) (snd (em_res_a x)) (snd (em_res_b x)) (fst (em_res_a x)) (fst (em_res_b x)) (em_scale x) (em_val1 x)
  else em_val1 x.
Definition em_dec2 (x : vec) : Z :=
  if negb (em_gen_bits x =? 0)%Z
  then Z.lor (em_dec1 x) (mg_decided (em_gen_bits x) (snd (em_res_a x)) (snd (em_res_b x)))
  else em_dec1 x.

Definition expm1_lanes (x : vec) : vec :=
  let value := em_val2 x in
  let decided := em_dec2 x in
  fun i => if Z.testbit decided (Z.of_nat i) then value i else Expm1.expm1_entry (x i).

End Lanes.

(** * Bits of the lanes' masks *)

Section Bits.
Variables (W : nat) (fma : bool).
Local Notation bt z i := (Z.testbit z (Z.of_nat i)).

Lemma em_small_bit x i : (i < W)%nat -> bt (em_small_bits W x) i = em_small_m x i.
Proof.
  intros Hi. unfold em_small_bits. rewrite mask_bits_test.
  assert (L : (i <? W)%nat = true) by (apply Nat.ltb_lt; exact Hi). rewrite L. reflexivity.
Qed.

Lemma em_acc_bit x i : (i < W)%nat ->
  bt (em_acc_s W fma x) i = (em_small_m x i && vdecide_relative (em_ys fma x) em_eps i)%bool.
Proof.
  intros Hi. unfold em_acc_s. rewrite Z.land_spec, mask_bits_test, (em_small_bit x i Hi).
  assert (L : (i <? W)%nat = true) by (apply Nat.ltb_lt; exact Hi). rewrite L.
  destruct (em_small_m x i), (vdecide_relative (em_ys fma x) em_eps i); reflexivity.
Qed.

Lemma em_val1_lane x i : (i < W)%nat ->
  em_val1 W fma x i = if (em_small_m x i && vdecide_relative (em_ys fma x) em_eps i)%bool then fst (em_ys fma x) i else x i.
Proof.
  intros Hi. unfold em_val1. destruct (negb (em_small_bits W x =? 0)%Z) eqn:NB.
  - cbv zeta. unfold vselect. rewrite (em_acc_bit x i Hi). reflexivity.
  - assert (Z0 : em_small_bits W x = 0%Z) by (apply negb_false_iff in NB; apply Z.eqb_eq in NB; exact NB).
    pose proof (em_small_bit x i Hi) as SB. rewrite Z0, Z.bits_0 in SB. rewrite <- SB. reflexivity.
Qed.

Lemma em_dec1_bit x i : (i < W)%nat ->
  bt (em_dec1 W fma x) i =
  (em_tiny_m x i || (em_small_m x i && vdecide_relative (em_ys fma x) em_eps i))%bool.
Proof.
  intros Hi. unfold em_dec1. cbv zeta.
  assert (L : (i <? W)%nat = true) by (apply Nat.ltb_lt; exact Hi).
  destruct (negb (em_small_bits W x =? 0)%Z) eqn:NB.
  - rewrite Z.lor_spec, (em_acc_bit x i Hi), mask_bits_test, L. destruct (em_tiny_m x i); reflexivity.
  - assert (Z0 : em_small_bits W x = 0%Z) by (apply negb_false_iff in NB; apply Z.eqb_eq in NB; exact NB).
    pose proof (em_small_bit x i Hi) as SB. rewrite Z0, Z.bits_0 in SB.
    rewrite mask_bits_test, L, <- SB. destruct (em_tiny_m x i); reflexivity.
Qed.

Lemma em_gen_bit x i : (i < W)%nat -> bt (em_gen_bits W x) i = em_general_m x i.
Proof.
  intros Hi. unfold em_gen_bits. rewrite mask_bits_test.
  assert (L : (i <? W)%nat = true) by (apply Nat.ltb_lt; exact Hi). rewrite L. reflexivity.
Qed.

Lemma em_dec2_bit x i : (i < W)%nat ->
  bt (em_dec2 W fma x) i =
  (bt (em_dec1 W fma x) i ||
   (em_general_m x i && (bt (snd (em_res_a W x)) i || bt (snd (em_res_b W x)) i)))%bool.
Proof.
  intros Hi. unfold em_dec2.
  destruct (negb (em_gen_bits W x =? 0)%Z) eqn:NB.
  - rewrite Z.lor_spec, (mg_decided_bit W _ _ _ i Hi), (em_gen_bit x i Hi). reflexivity.
  - assert (Z0 : em_gen_bits W x = 0%Z) by (apply negb_false_iff in NB; apply Z.eqb_eq in NB; exact NB).
    pose proof (em_gen_bit x i Hi) as GB. rewrite Z0, Z.bits_0 in GB. rewrite <- GB. cbn [andb]. rewrite Bool.orb_false_r. reflexivity.
Qed.

Lemma em_val2_lane x i : (i < W)%nat ->
  em_val2 W fma x i =
  if em_general_m x i then
    (if bt (snd (em_res_a W x)) i then fmul (fst (em_res_a W x) i) (em_scale W x i)
     else if bt (snd (em_res_b W x)) i then fmul (fst (em_res_b W x) i) (em_scale W x i)
     else em_val1 W fma x i)
  else em_val1 W fma x i.
Proof.
  intros Hi. unfold em_val2.
  destruct (negb (em_gen_bits W x =? 0)%Z) eqn:NB.
  - rewrite (merged_spec W _ _ _ _ _ _ _ i Hi), (em_gen_bit x i Hi). reflexivity.
  - assert (Z0 : em_gen_bits W x = 0%Z) by (apply negb_false_iff in NB; apply Z.eqb_eq in NB; exact NB).
    pose proof (em_gen_bit x i Hi) as GB. rewrite Z0, Z.bits_0 in GB. rewrite <- GB. reflexivity.
Qed.
End Bits.

(** * The scalar entry, region by region *)

Lemma b_abs_fin x : finite x -> finite (b64_abs x).
Proof. intros F. unfold b64_abs. rewrite is_finite_Babs. exact F. Qed.

Lemma entry_in_range x : finite x -> -37 < B x -> Rabs (B x) < 704 ->
  Expm1.expm1_entry x =
  if Exp2.flt (b64_abs x) em_tiny then x
  else if Exp2.flt (b64_abs x) em_small then
    (match em_small_fast x with Some y => y | None => Q128.to_f64 (em_small_accurate x) end)
  else match expm1_stages x with
       | Some y => y
       | None => match em_general_fast x with Some y => y | None => Q128.to_f64 (em_general_accurate x) end
       end.
Proof.
  intros Fx L H. unfold Expm1.expm1_entry.
  assert (Nan : is_nan 53 1024 x = false) by (destruct x; try reflexivity; discriminate).
  rewrite Nan. destruct em_screens_values as [Tiny [Small [Minus [Low Over]]]].
  assert (Ov : B x < B em_overflow).
  { rewrite Over, ExpFast.c_x_overflow_val. apply Rabs_lt_inv in H. interval with (i_prec 80). }
  assert (O : Exp2.fle em_overflow x = false) by (apply Exp2.fle_false; [exact em_overflow_finite | exact Fx | exact Ov]).
  rewrite O.
  assert (Sc : B em_minus_one_screen < B x) by (rewrite em_minus_one_screen_val; interval with (i_prec 80)).
  assert (M : Exp2.fle x em_minus_one_screen = false) by (apply Exp2.fle_false; [exact Fx | exact em_minus_one_screen_finite | exact Sc]).
  rewrite M. reflexivity.
Qed.

(** * The general branch's scalar forms *)

Lemma em_pow2_eq k : (-1022 <= k <= 1023)%Z -> em_pow2 k = pow2_word k.
Proof.
  intros Hk. unfold em_pow2, pow2_word, two64. rewrite Z.shiftl_mul_pow2 by lia.
  replace (1023 + k)%Z with (k + 1023)%Z by lia.
  rewrite Z.mod_small; [reflexivity | ]. split; nia.
Qed.

Lemma pow2_word_bits k : (-1022 <= k <= 1023)%Z -> bits_of_b64 (pow2_word k) = ((k + 1023) * 2 ^ 52)%Z.
Proof.
  intros Hk. unfold pow2_word.
  rewrite ExpStageB.bits_round_trip by (unfold two64; split; [apply Z.mod_pos_bound; lia | apply Z.mod_pos_bound; lia]).
  unfold two64. apply Z.mod_small. split; nia.
Qed.

(** The inverse of the power of two, from its encoding by subtraction. *)
Lemma inverse_scale k : (-1022 <= k <= 1022)%Z ->
  b64_of_bits ((2046 * 2 ^ 52 - bits_of_b64 (pow2_word k)) mod two64) = pow2_word (- k).
Proof.
  intros Hk. rewrite pow2_word_bits by lia. unfold pow2_word, two64.
  f_equal. replace (2046 * 2 ^ 52 - (k + 1023) * 2 ^ 52)%Z with ((- k + 1023) * 2 ^ 52)%Z by ring. reflexivity.
Qed.

(** The lane's test of two words is the scalar [decide] on the numerical bounds. *)
Lemma numeq_bcompare a b : (Exp2.fle a b && Exp2.fle b a)%bool =
  match Bcompare 53 1024 a b with Some Eq => true | _ => false end.
Proof.
  unfold Exp2.fle. rewrite (Bcompare_swap 53 1024 a b).
  destruct (Bcompare 53 1024 a b) as [[ | | ] | ]; reflexivity.
Qed.

Lemma em_decide_form h l base k : (-54 <= k <= 1016)%Z ->
  em_decide h l base k =
  let '(s, lo, eps) := subtract_parts h l (pow2_word (- k)) base in
  if (Exp2.fle (fadd s (fsub lo eps)) (fadd s (fadd lo eps)) && Exp2.fle (fadd s (fadd lo eps)) (fadd s (fsub lo eps)))%bool
  then Some (fmul (fadd s (fsub lo eps)) (pow2_word k)) else None.
Proof.
  intros Hk. unfold em_decide. rewrite <- (em_pow2_eq (-k)) by lia. rewrite <- (em_pow2_eq k) by lia.
  destruct (subtract_parts h l (em_pow2 (- k)) base) as [[s lo] eps]. unfold Ln1pTest.decide.
  rewrite numeq_bcompare. destruct (Bcompare 53 1024 (fadd s (fsub lo eps)) (fadd s (fadd lo eps))) as [[ | | ] | ]; reflexivity.
Qed.

Definition sub_low (h l c base : f64) : f64 :=
  let '(s, lo, eps) := subtract_parts h l c base in fadd s (fsub lo eps).
Definition sub_high (h l c base : f64) : f64 :=
  let '(s, lo, eps) := subtract_parts h l c base in fadd s (fadd lo eps).

Lemma em_decide_sub h l base k : (-54 <= k <= 1016)%Z ->
  em_decide h l base k =
  if (Exp2.fle (sub_low h l (pow2_word (- k)) base) (sub_high h l (pow2_word (- k)) base)
      && Exp2.fle (sub_high h l (pow2_word (- k)) base) (sub_low h l (pow2_word (- k)) base))%bool
  then Some (fmul (sub_low h l (pow2_word (- k)) base) (pow2_word k)) else None.
Proof.
  intros Hk. rewrite em_decide_form by exact Hk. unfold sub_low, sub_high.
  destruct (subtract_parts h l (pow2_word (- k)) base) as [[s lo] eps]. reflexivity.
Qed.

Lemma sp_eq h l c base : subtract_parts h l c base =
  (fst (two_sum64 h (b64_opp c)), fadd (snd (two_sum64 h (b64_opp c))) l,
   fadd base (fmul (fadd (b64_abs (snd (two_sum64 h (b64_opp c)))) (b64_abs l)) em_factor)).
Proof. unfold subtract_parts, fneg. destruct (two_sum64 h (b64_opp c)). reflexivity. Qed.

Section SubLane.
Variable W : nat.
Local Notation bt z i := (Z.testbit z (Z.of_nat i)).

Lemma em_subtract_lane (y l inv : vec) base i : (i < W)%nat ->
  fst (em_subtract W y l inv base) i = sub_low (y i) (l i) (inv i) base /\
  bt (snd (em_subtract W y l inv base)) i =
  (Exp2.fle (sub_low (y i) (l i) (inv i) base) (sub_high (y i) (l i) (inv i) base)
   && Exp2.fle (sub_high (y i) (l i) (inv i) base) (sub_low (y i) (l i) (inv i) base))%bool.
Proof.
  intros Hi. unfold em_subtract.
  pose proof (vtwo_sum_lane y (vneg inv) i) as TS.
  destruct (vtwo_sum y (vneg inv)) as [s e] eqn:VS. cbn [fst snd] in TS.
  pose proof (f_equal fst TS) as T1. pose proof (f_equal snd TS) as T2. cbn [fst snd] in T1, T2. unfold vneg in T1, T2.
  unfold sub_low, sub_high. rewrite sp_eq. cbn [fst snd]. rewrite <- T1, <- T2.
  split.
  - reflexivity.
  - rewrite mask_bits_test. assert (L : (i <? W)%nat = true) by (apply Nat.ltb_lt; exact Hi). rewrite L. reflexivity.
Qed.
End SubLane.

Lemma em_k_range x : finite x -> Rabs (B x) < 704 -> -37 < B x -> (-54 <= sx_k x <= 1016)%Z.
Proof.
  intros Fx X L. pose proof (stage_of_ok x Fx X) as SO. rewrite stage_of_eq in SO. cbv iota in SO.
  destruct SO as [ni [Bn [Fn [Hn [Hjk [Hj [Hk [Fr1 [Br1 [HR [Hr1 _]]]]]]]]]]].
  split; [ | lia]. apply (em_k_lower (B x) ni (Z.land (sx_ni x) 511) (sx_k x)); assumption.
Qed.

Lemma em_screen_of x : ExpStageB.screen x = true -> Exp2.flt em_floor x = true ->
  Exp2.fle em_small (b64_abs x) = true -> em_screen x = true.
Proof.
  intros S F G. unfold em_screen. rewrite S.
  assert (BF : Bcompare 53 1024 em_floor x = Some Lt).
  { unfold Exp2.flt in F. destruct (Bcompare 53 1024 em_floor x) as [[ | | ] | ]; try discriminate; reflexivity. }
  rewrite BF.
  assert (C : Bcompare 53 1024 (b64_abs x) em_small = Some Eq \/ Bcompare 53 1024 (b64_abs x) em_small = Some Gt).
  { unfold Exp2.fle in G. rewrite (Bcompare_swap 53 1024 em_small (b64_abs x)) in *.
    destruct (Bcompare 53 1024 em_small (b64_abs x)) as [[ | | ] | ]; try discriminate; [left | right]; reflexivity. }
  destruct C as [C | C]; rewrite C; reflexivity.
Qed.

Section General.
Variables (W : nat) (fma : bool).
Local Notation bt z i := (Z.testbit z (Z.of_nat i)).

Lemma general_facts x i : em_general_m x i = true ->
  ExpStageB.screen (x i) = true /\ Exp2.flt em_floor (x i) = true /\ Exp2.fle em_small (b64_abs (x i)) = true.
Proof.
  unfold em_general_m, vand_m, vle, vlt, vsplat, vabs. intros G.
  apply andb_true_iff in G as [G1 G3]. apply andb_true_iff in G1 as [G1 G2].
  repeat split.
  - rewrite <- LaneExp.screen_flt. exact G2.
  - exact G3.
  - exact G1.
Qed.

Lemma em_input_lane x i : em_general_m x i = true -> em_input x i = x i.
Proof. intros G. unfold em_input, vselect. rewrite G. reflexivity. Qed.

Lemma em_res_a_lane x i : (i < W)%nat -> em_general_m x i = true ->
  Expm1Stages.em_a (x i) =
  if bt (snd (em_res_a W x)) i then Some (fmul (fst (em_res_a W x) i) (em_scale W x i)) else None.
Proof.
  intros Hi G. destruct (general_facts x i G) as [S [F Gs]].
  destruct (screen_ok (x i) S) as [Fx X].
  assert (L : -37 < B (x i)).
  { destruct em_floor_ok as [Ff Bf]. apply (Exp2.flt_true _ _ Ff Fx) in F. lra. }
  pose proof (em_k_range (x i) Fx X L) as K.
  pose proof (em_input_lane x i G) as IE.
  assert (SI : screen (em_input x i) = true) by (rewrite IE; exact S).
  pose proof (LaneExp.pair_a W (em_input x) i Hi SI) as PA.
  rewrite IE in PA.
  pose proof (LaneExp.lane_tab W (em_input x) i Hi SI) as [T1 [T2 T3]]. rewrite IE in T3.
  unfold em_a. rewrite stage_of_eq. cbv iota. fold (sx_j (x i)). rewrite PA. cbv iota.
  rewrite (em_decide_sub _ _ _ _ K).
  destruct (em_subtract_lane W (LaneExp.stage_a_y W (em_input x)) (LaneExp.stage_a_l W (em_input x)) (em_inverse W x) em_a_base i Hi) as [E1 E2].
  fold (em_res_a W x) in E1, E2.
  assert (Inv : em_inverse W x i = pow2_word (- sx_k (x i))).
  { unfold em_inverse. cbv [vto_float vsub_u usplat vto_bits]. unfold em_scale. rewrite T3.
    exact (inverse_scale (sx_k (x i)) ltac:(lia)). }
  rewrite E1, E2, Inv. unfold em_scale. rewrite T3. rewrite IE in *. reflexivity.
Qed.
Lemma em_res_b_lane x i : (i < W)%nat -> em_general_m x i = true ->
  Expm1Stages.em_b (x i) =
  if bt (snd (em_res_b W x)) i then Some (fmul (fst (em_res_b W x) i) (em_scale W x i)) else None.
Proof.
  intros Hi G. destruct (general_facts x i G) as [S [F Gs]].
  destruct (screen_ok (x i) S) as [Fx X].
  assert (L : -37 < B (x i)).
  { destruct em_floor_ok as [Ff Bf]. apply (Exp2.flt_true _ _ Ff Fx) in F. lra. }
  pose proof (em_k_range (x i) Fx X L) as K.
  pose proof (em_input_lane x i G) as IE.
  assert (SI : screen (em_input x i) = true) by (rewrite IE; exact S).
  pose proof (LaneExp.pair_b W (em_input x) i Hi SI) as PA.
  rewrite IE in PA.
  pose proof (LaneExp.lane_tab W (em_input x) i Hi SI) as [T1 [T2 T3]]. rewrite IE in T3.
  unfold em_b. rewrite stage_of_eq. cbv iota. fold (sx_j (x i)). rewrite PA. cbv iota.
  rewrite (em_decide_sub _ _ _ _ K).
  destruct (em_subtract_lane W (LaneExp.stage_b_y W (em_input x)) (LaneExp.stage_b_l W (em_input x)) (em_inverse W x) em_b_base i Hi) as [E1 E2].
  fold (em_res_b W x) in E1, E2.
  assert (Inv : em_inverse W x i = pow2_word (- sx_k (x i))).
  { unfold em_inverse. cbv [vto_float vsub_u usplat vto_bits]. unfold em_scale. rewrite T3.
    exact (inverse_scale (sx_k (x i)) ltac:(lia)). }
  rewrite E1, E2, Inv. unfold em_scale. rewrite T3. rewrite IE in *. reflexivity.
Qed.
End General.

(** * Each lane is the scalar function *)

Lemma flt_abs_finite x c : finite c -> flt (b64_abs x) c = true -> finite x.
Proof.
  intros Fc H. unfold Exp2.flt, b64_abs in H. revert Fc H. generalize c. intros c0 Fc H.
  destruct x as [sx | sx | sx plx Hplx | sx mx ex Hx]; try reflexivity;
    destruct c0 as [sc | sc | sc plc Hplc | sc mc ec Hc']; simpl in Fc; try discriminate; simpl in H; discriminate.
Qed.

Lemma flt_abs_val x c : finite c -> flt (b64_abs x) c = true -> finite x /\ Rabs (B x) < B c.
Proof.
  intros Fc H. pose proof (flt_abs_finite x c Fc H) as Fx.
  split; [exact Fx | ]. rewrite <- B_abs. apply (Exp2.flt_true _ _ (b_abs_fin x Fx) Fc). exact H.
Qed.

Lemma fle_abs_val x c : finite x -> finite c -> fle c (b64_abs x) = true -> B c <= Rabs (B x).
Proof.
  intros Fx Fc H. rewrite <- B_abs. apply (Exp2.fle_true _ _ Fc (b_abs_fin x Fx)). exact H.
Qed.

Lemma fle_abs_false x c : finite x -> finite c -> Rabs (B x) < B c -> fle c (b64_abs x) = false.
Proof.
  intros Fx Fc H. apply (Exp2.fle_false _ _ Fc (b_abs_fin x Fx)). rewrite B_abs. exact H.
Qed.

Section Regions.
Variables (W : nat) (fma : bool).
Local Notation bt z i := (Z.testbit z (Z.of_nat i)).

Lemma values_ok : B em_tiny = /2 ^ 54 /\ B em_small = /32.
Proof. destruct em_screens_values as [T [S _]]. split; assumption. Qed.

Lemma region_tiny x i : (i < W)%nat -> em_tiny_m x i = true ->
  em_val2 W fma x i = x i /\ Expm1.expm1_entry (x i) = x i.
Proof.
  intros Hi T. destruct values_ok as [Tv Sv].
  destruct (flt_abs_val (x i) em_tiny em_tiny_finite T) as [Fx X].
  rewrite Tv in X.
  assert (Sm : em_small_m x i = false).
  { unfold em_small_m, vand_m, vle, vsplat, vabs. rewrite (fle_abs_false (x i) em_tiny Fx em_tiny_finite ltac:(rewrite Tv; exact X)). reflexivity. }
  assert (Gm : em_general_m x i = false).
  { unfold em_general_m, vand_m, vle, vsplat, vabs. rewrite (fle_abs_false (x i) em_small Fx em_small_finite).
    - reflexivity.
    - rewrite Sv. assert (E : /2 ^ 54 < /32) by interval. lra. }
  split.
  - rewrite (em_val2_lane W fma x i Hi), Gm, (em_val1_lane W fma x i Hi). rewrite Sm. reflexivity.
  - assert (E1 : /2 ^ 54 < 1) by interval.
    apply Rabs_lt_inv in X.
    rewrite (entry_in_range (x i) Fx ltac:(lra) ltac:(apply Rabs_def1; lra)).
    assert (T' : Exp2.flt (b64_abs (x i)) em_tiny = true) by exact T. rewrite T'. reflexivity.
Qed.

Lemma esf_facts x : finite x -> /2 ^ 54 <= Rabs (B x) <= /32 ->
  finite (fst (em_small_fast_value x)) /\ bpow radix2 (-900) <= Rabs (B (fst (em_small_fast_value x))) /\
  Rabs (B (fst (em_small_fast_value x))) < bpow radix2 1024 /\
  em_small_fast x = decide_with (fst (em_small_fast_value x)) (snd (em_small_fast_value x)) em_eps.
Proof.
  intros Fx X. pose proof (em_small_fast_bound x Fx X) as Bd.
  unfold em_small_fast. destruct (em_small_fast_value x) as [h l]. cbn [fst snd].
  destruct Bd as [Fh [Fl [Dw [Hb _]]]]. repeat split; try assumption; [apply Hb | apply Hb].
Qed.

Lemma decide_with_some h l eps v : decide_with h l eps = Some v -> v = h.
Proof. unfold decide_with. destruct (Bcompare 53 1024 _ _) as [[ | | ] | ]; intros H; try discriminate; injection H as H; symmetry; exact H. Qed.

Lemma small_result xi h l : finite xi -> /2 ^ 54 <= Rabs (B xi) -> Rabs (B xi) < /32 ->
  em_small_fast_value xi = (h, l) -> lane_relative h l em_eps = true -> Expm1.expm1_entry xi = h.
Proof.
  intros Fx Lo X Evl Dl. destruct values_ok as [Tv Sv].
  assert (E1 : /32 < 704) by interval.
  assert (R : Rabs (B xi) < 704) by lra.
  assert (XN : -37 < B xi) by (pose proof (Rabs_lt_inv _ _ X) as XX; lra).
  destruct (esf_facts xi Fx ltac:(split; [exact Lo | apply Rlt_le; exact X])) as [Fh [Hlo [Hhi Hdw]]].
  rewrite Evl in Fh, Hlo, Hhi, Hdw. cbn [fst snd] in Fh, Hlo, Hhi, Hdw.
  rewrite (lane_relative_eq _ _ _ Fh Hlo Hhi) in Dl.
  destruct (decide_with h l em_eps) as [v | ] eqn:Hv; [ | discriminate].
  pose proof (decide_with_some _ _ _ _ Hv) as Ev.
  rewrite (entry_in_range xi Fx XN R).
  assert (T' : Exp2.flt (b64_abs xi) em_tiny = false).
  { destruct (Exp2.flt (b64_abs xi) em_tiny) eqn:Q; [ | reflexivity].
    exfalso. apply (Exp2.flt_true _ _ (b_abs_fin xi Fx) em_tiny_finite) in Q. rewrite B_abs, Tv in Q. lra. }
  assert (S' : Exp2.flt (b64_abs xi) em_small = true).
  { apply (proj2 (Exp2.flt_true _ _ (b_abs_fin xi Fx) em_small_finite)). rewrite B_abs. rewrite (proj1 (proj2 em_screens_values)). exact X. }
  rewrite T', S', Hdw. try rewrite Hv. cbv iota. exact Ev.
Qed.

Lemma region_small x i : (i < W)%nat -> em_small_m x i = true -> vdecide_relative (em_ys fma x) em_eps i = true ->
  em_val2 W fma x i = Expm1.expm1_entry (x i).
Proof.
  intros Hi Sm D. destruct values_ok as [Tv Sv].
  unfold em_small_m, vand_m in Sm. apply andb_true_iff in Sm as [S1 S2].
  assert (S2' : flt (b64_abs (x i)) em_small = true) by exact S2.
  destruct (flt_abs_val (x i) em_small em_small_finite S2') as [Fx X]. rewrite Sv in X.
  assert (S1' : fle em_tiny (b64_abs (x i)) = true) by exact S1.
  pose proof (fle_abs_val (x i) em_tiny Fx em_tiny_finite S1') as Lo. rewrite Tv in Lo.
  assert (Gm : em_general_m x i = false).
  { unfold em_general_m, vand_m, vle, vsplat, vabs. rewrite (fle_abs_false (x i) em_small Fx em_small_finite).
    - reflexivity.
    - rewrite Sv. exact X. }
  rewrite (em_val2_lane W fma x i Hi), Gm, (em_val1_lane W fma x i Hi).
  assert (Sm' : (em_small_m x i && vdecide_relative (em_ys fma x) em_eps i)%bool = true)
    by (unfold em_small_m, vand_m; rewrite S1, S2; exact D).
  rewrite Sm'.
  assert (Xs : vselect (em_small_m x) x (vsplat c_64th) i = x i).
  { unfold vselect. unfold em_small_m, vand_m. rewrite S1, S2. reflexivity. }
  pose proof (small_fast_lane fma (vselect (em_small_m x) x (vsplat c_64th)) i ltac:(rewrite Xs; exact Fx)
    ltac:(rewrite Xs; split; [exact Lo | apply Rlt_le; exact X])) as SF.
  rewrite Xs in SF.
  symmetry. apply (small_result (x i) (fst (em_ys fma x) i) (snd (em_ys fma x) i) Fx Lo X).
  - unfold em_ys. rewrite <- SF. reflexivity.
  - rewrite <- vdecide_relative_lane. exact D.
Qed.

Lemma region_general x i : (i < W)%nat -> em_general_m x i = true ->
  (bt (snd (em_res_a W x)) i || bt (snd (em_res_b W x)) i)%bool = true ->
  em_val2 W fma x i = Expm1.expm1_entry (x i).
Proof.
  intros Hi G AB. destruct values_ok as [Tv Sv].
  destruct (general_facts x i G) as [S [F Gs]].
  destruct (screen_ok (x i) S) as [Fx X].
  assert (XN : -37 < B (x i)).
  { destruct em_floor_ok as [Ff Bf]. apply (Exp2.flt_true _ _ Ff Fx) in F. lra. }
  assert (Lo : /32 <= Rabs (B (x i))).
  { assert (Gs' : fle em_small (b64_abs (x i)) = true) by exact Gs.
    pose proof (fle_abs_val (x i) em_small Fx em_small_finite Gs') as H. rewrite Sv in H. exact H. }
  assert (E1 : /2 ^ 54 < /32) by interval.
  assert (T' : Exp2.flt (b64_abs (x i)) em_tiny = false).
  { destruct (Exp2.flt (b64_abs (x i)) em_tiny) eqn:Q; [ | reflexivity].
    exfalso. apply (Exp2.flt_true _ _ (b_abs_fin (x i) Fx) em_tiny_finite) in Q. rewrite B_abs, Tv in Q. lra. }
  assert (S' : Exp2.flt (b64_abs (x i)) em_small = false).
  { destruct (Exp2.flt (b64_abs (x i)) em_small) eqn:Q; [ | reflexivity].
    exfalso. apply (Exp2.flt_true _ _ (b_abs_fin (x i) Fx) em_small_finite) in Q. rewrite B_abs in Q.
    rewrite (proj1 (proj2 em_screens_values)) in Q. lra. }
  pose proof (em_screen_of (x i) S F Gs) as SC.
  pose proof (em_res_a_lane W x i Hi G) as EA.
  pose proof (em_res_b_lane W x i Hi G) as EB.
  rewrite (em_val2_lane W fma x i Hi), G.
  rewrite (entry_in_range (x i) Fx XN X), T', S'.
  assert (ST : expm1_stages (x i) = match Expm1Stages.em_a (x i) with Some v => Some v | None => Expm1Stages.em_b (x i) end)
    by (unfold expm1_stages; rewrite SC; reflexivity).
  rewrite ST.
  destruct (bt (snd (em_res_a W x)) i) eqn:DA.
  - rewrite EA. reflexivity.
  - assert (DB : bt (snd (em_res_b W x)) i = true) by (cbn in AB; exact AB).
    rewrite DB in *. rewrite EA, EB. reflexivity.
Qed.

Theorem expm1_lanes_ok x i : (i < W)%nat -> expm1_lanes W fma x i = Expm1.expm1_entry (x i).
Proof.
  intros Hi. unfold expm1_lanes. cbv zeta.
  rewrite (em_dec2_bit W fma x i Hi), (em_dec1_bit W fma x i Hi).
  destruct (em_tiny_m x i) eqn:T.
  - destruct (region_tiny x i Hi T) as [V E]. cbn [orb]. rewrite V, E. reflexivity.
  - cbn [orb].
    destruct (em_small_m x i && vdecide_relative (em_ys fma x) em_eps i)%bool eqn:SD.
    + apply andb_true_iff in SD as [Sm D]. cbn [orb]. exact (region_small x i Hi Sm D).
    + rewrite Bool.orb_false_l.
      destruct (em_general_m x i && (bt (snd (em_res_a W x)) i || bt (snd (em_res_b W x)) i))%bool eqn:GD.
      * apply andb_true_iff in GD as [G AB]. exact (region_general x i Hi G AB).
      * reflexivity.
Qed.

End Regions.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem expm1_slice_ok fma pad plan xs :
  LaneDriver.drive (Expm1.expm1_entry) pad
    (fun w x => expm1_lanes w fma x) plan xs
  = List.map (Expm1.expm1_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply expm1_lanes_ok, H.
Qed.
