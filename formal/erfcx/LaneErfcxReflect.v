(** [erfcx]'s negative branch on lanes ([reflected] in
    [crates/morphiq-numerics/src/erfcx/lanes.rs]): on every lane with
    [reflection_limit < x < -1/2] the pair it returns is the scalar
    [reflection_value64] of the lane's argument, and [k + 1] is its scale.

    The exponential stage is the scalar [reflection_exp64] on the lane's square
    (the lane evaluates the same reduction, table row and polynomial); a lane
    with [k <= 104] subtracts the positive table value at [-x]
    ([table_lane_ok]) scaled by [2^-(k+1)]. *)

From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingTest LaneModel LaneInt LaneDw LaneTwoProd.
Require ExpReduction ExpStageTables ExpStageReduction ExpStageA ExpStageB LaneStaged.
Import ExpStageTables ExpStageReduction ExpStageA ExpStageB LaneStaged.
Require Import StageGappa ErfcxReciprocal ErfcxReflectionSquare ErfcxReflectionReduction ErfcxReflectionExp
  ErfcxReflectionSubtract ErfcxReflectionScale ErfcxReflectionValue ErfcxReflectionAnalytic ErfcxTableEntry
  LaneLn1p LaneExp LaneErfcxTable LaneErfcxMiddle.
Open Scope R_scope.

Definition vneg (a : vec) : vec := fun i => b64_opp (a i).

(** The integer a float holds, truncated toward zero: the lane's [n as i32] for
    the exactly integral [n] the reduction forms. *)
Definition f2z (f : f64) : Z :=
  match f with
  | B754_finite s m e _ =>
      let v := if (0 <=? e)%Z then (Zpos m * 2 ^ e)%Z else (Zpos m / 2 ^ (- e))%Z in
      if s then (- v)%Z else v
  | _ => 0%Z
  end.

Lemma f2z_ok f ni : finite f -> B f = IZR ni -> f2z f = ni.
Proof.
  intros Ff Bf. destruct f as [s | s | s pl Hp | s m e He]; try discriminate.
  - cbn in Bf. apply eq_sym in Bf. apply (eq_IZR ni 0) in Bf. rewrite Bf. reflexivity.
  - cbn [f2z]. cbv zeta. unfold B in Bf. cbn [B2R] in Bf. unfold F2R in Bf. cbn [Fnum Fexp] in Bf.
    destruct ((0 <=? e)%Z) eqn:L0.
    + apply Z.leb_le in L0.
      assert (E : bpow radix2 e = IZR (2 ^ e)) by (rewrite <- IZR_Zpower by lia; reflexivity).
      rewrite E in Bf. rewrite <- mult_IZR in Bf. apply eq_IZR in Bf.
      destruct s; cbv [cond_Zopp] in Bf; [rewrite Z.mul_opp_l in Bf; lia | lia].
    + apply Z.leb_gt in L0.
      assert (E1 : bpow radix2 (- e) = IZR (2 ^ (- e))) by (rewrite <- IZR_Zpower by lia; reflexivity).
      assert (E : bpow radix2 e = / IZR (2 ^ (- e))).
      { rewrite <- E1. rewrite bpow_opp. rewrite Rinv_involutive; [reflexivity | apply Rgt_not_eq; apply bpow_gt_0]. }
      rewrite E in Bf.
      assert (Pk : 0 < IZR (2 ^ (- e))) by (apply IZR_lt; apply Z.pow_pos_nonneg; lia).
      assert (Eq : IZR (cond_Zopp s (Zpos m)) = IZR (ni * 2 ^ (- e))).
      { rewrite mult_IZR. rewrite <- Bf. field. exact (Rgt_not_eq _ _ Pk). }
      apply eq_IZR in Eq.
      destruct s; cbn in Eq |- *.
      * assert (Hd : (Zpos m = (- ni) * 2 ^ (- e))%Z) by lia.
        rewrite Hd, Z.div_mul by (apply Z.pow_nonzero; lia). lia.
      * rewrite Eq, Z.div_mul by (apply Z.pow_nonzero; lia). lia.
Qed.

Section Lanes.
Variable fma : bool.

Definition rf_t (s : vec) : vec := vadd (vmul s (vsplat st_inv)) (vsplat ExpReduction.shifter).
Definition rf_n (s : vec) : vec := vsub (rf_t s) (vsplat ExpReduction.shifter).
Definition rf_r1 (s : vec) : vec := vsub s (vmul (rf_n s) (vsplat st_l1)).
Definition rf_p2 (s : vec) : vec := vmul (rf_n s) (vsplat st_l2).
Definition rf_rh (s : vec) : vec := vsub (vadd (vsub (rf_r1 s) (rf_p2 s)) (vsplat c_split)) (vsplat c_split).
Definition rf_rt (s se : vec) : vec :=
  vadd (vsub (vsub (vsub (rf_r1 s) (rf_rh s)) (rf_p2 s)) (vmul (rf_n s) (vsplat st_l3))) se.
Definition rf_hi (s : vec) : vec := tab_hi (rf_t s) 0%Z.
Definition rf_lo (s : vec) : vec := tab_lo (rf_t s) 0%Z.
Definition rf_y (s se : vec) : dwv :=
  vfast_two_sum (lane_b_y (rf_hi s) (rf_lo s) (rf_rh s) (rf_rt s se))
                (lane_b_l (rf_hi s) (rf_lo s) (rf_rh s) (rf_rt s se)).
Definition rf_k (s : vec) (i : nat) : Z := Z.div (f2z (rf_n s i)) 512.
Definition rf_reflect (s : vec) : vmask := fun i => (rf_k s i <=? 104)%Z.
Definition rf_pos (x s : vec) : vec := vselect (rf_reflect s) (vneg x) (vsplat one).
Definition rf_sc (s : vec) : vec := fun i => b64_of_bits (Z.shiftl (1022 - rf_k s i) 52).

Definition rf_g (x s : vec) : dwv := table_lane (rf_pos x s).
Definition rf_d (x s se : vec) : dwv := vtwo_sum (fst (rf_y s se)) (vneg (vmul (fst (rf_g x s)) (rf_sc s))).
Definition rf_v (x s se : vec) : dwv :=
  vfast_two_sum (fst (rf_d x s se)) (vadd (snd (rf_d x s se)) (vsub (snd (rf_y s se)) (vmul (snd (rf_g x s)) (rf_sc s)))).

Definition rf_value (x : vec) : dwv :=
  let sq := vtwo_prod fma x x in
  (vselect (rf_reflect (fst sq)) (fst (rf_v x (fst sq) (snd sq))) (fst (rf_y (fst sq) (snd sq))),
   vselect (rf_reflect (fst sq)) (snd (rf_v x (fst sq) (snd sq))) (snd (rf_y (fst sq) (snd sq)))).
End Lanes.

(** * The exponential stage *)

Lemma tab_nint_zero t i : tab_nint t 0%Z i = (bits_of_b64 (t i) - bits_of_b64 ExpReduction.shifter)%Z.
Proof. unfold tab_nint. rewrite Z.testbit_0_l. reflexivity. Qed.

Lemma rf_exp_lane s se i : finite (s i) -> Rabs (B (s i)) < 710 -> finite (se i) -> Rabs (B (se i)) <= bpow radix2 (-44) ->
  let '(yh, yl, k) := reflection_exp64 (s i) (se i) in
  dw_at (rf_y s se) i = (yh, yl) /\ rf_k s i = k.
Proof.
  intros Fs Hs Fse Hse.
  pose proof (stage_of_extended_ok (s i) Fs Hs) as SO.
  unfold reflection_exp64, reflection_reduce64.
  rewrite stage_of_eq in SO |- *. cbv iota beta zeta in SO |- *.
  destruct SO as (ni & Bn & Fn & _ & Hni & Hj & _).
  assert (Hred : reflection_reduced64 (sx_n (s i)) (sx_r1 (s i)) (se i) = (rf_rh s i, rf_rt s se i)).
  { unfold reflection_reduced64, sx_n, sx_r1, sx_t.
    cbv [rf_rh rf_rt rf_r1 rf_p2 rf_n rf_t vadd vsub vmul vsplat]. reflexivity. }
  rewrite Hred. cbv iota beta.
  assert (Ht : rf_t s i = sx_t (s i)) by reflexivity.
  assert (Hnint : tab_nint (rf_t s) 0%Z i = sx_ni (s i)) by (rewrite tab_nint_zero, Ht; reflexivity).
  assert (Hhi : rf_hi s i = st_t_hi (Z.to_nat (Z.land (sx_ni (s i)) 511)))
    by (unfold rf_hi, tab_hi; rewrite Hnint; reflexivity).
  assert (Hlo : rf_lo s i = st_t_lo (Z.to_nat (Z.land (sx_ni (s i)) 511)))
    by (unfold rf_lo, tab_lo; rewrite Hnint; reflexivity).
  pose proof (lane_b_pair (rf_hi s) (rf_lo s) (rf_rh s) (rf_rt s se) (Z.to_nat (Z.land (sx_ni (s i)) 511)) i Hhi Hlo) as PB.
  rewrite PB. cbv iota beta.
  split.
  - unfold dw_at, rf_y. exact (vfast_two_sum_lane _ _ i).
  - unfold rf_k. assert (Hn : rf_n s i = sx_n (s i)) by reflexivity. rewrite Hn, (f2z_ok _ ni Fn Bn), Hni.
    rewrite Z.mul_comm, Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma rf_sc_at s i : rf_sc s i = b64_of_bits (Z.shiftl (1022 - rf_k s i) 52). Proof. reflexivity. Qed.

Local Opaque rf_y rf_g rf_sc.

Lemma rf_v_lane x s se i : (fst (rf_v x s se) i, snd (rf_v x s se) i) =
  let d := two_sum64 (fst (rf_y s se) i) (fneg (fmul (fst (rf_g x s) i) (rf_sc s i))) in
  fast_two_sum64 (fst d) (fadd (snd d) (fsub (snd (rf_y s se) i) (fmul (snd (rf_g x s) i) (rf_sc s i)))).
Proof. Local Transparent rf_d rf_v. unfold rf_v, rf_d. reflexivity. Qed.

Lemma vselect_at m (a b : vec) i : vselect m a b i = if m i then a i else b i. Proof. reflexivity. Qed.

Lemma rf_value_at fma x i : dw_at (rf_value fma x) i =
  let sq := vtwo_prod fma x x in
  if rf_reflect (fst sq) i then (fst (rf_v x (fst sq) (snd sq)) i, snd (rf_v x (fst sq) (snd sq)) i)
  else (fst (rf_y (fst sq) (snd sq)) i, snd (rf_y (fst sq) (snd sq)) i).
Proof. unfold dw_at, rf_value. cbv zeta. cbn [fst snd]. rewrite !vselect_at. destruct (rf_reflect (fst (vtwo_prod fma x x)) i); reflexivity. Qed.

Lemma abs_le_sym v e r : bpow radix2 e = r -> -r <= v <= r -> Rabs v <= bpow radix2 e.
Proof. intros E [A B]. rewrite E. apply Rabs_le. lra. Qed.

Theorem rf_value_lane fma x i : finite (x i) -> B reflection_limit < B (x i) < -/2 ->
  let '(h, l, m) := reflection_value64 (x i) in
  dw_at (rf_value fma x) i = (h, l) /\ (rf_k (fst (vtwo_prod fma x x)) i + 1 = m)%Z.
Proof.
  intros Fx X.
  pose proof (reflection_square_ieee (x i) Fx X) as Sq.
  pose proof (reflection_dispatch_range (x i) Fx X) as Disp.
  pose proof reflection_limit_value as Lim.
  unfold reflection_value64.
  destruct (two_prod64 (x i) (x i)) as [s0 se0] eqn:TP.
  destruct Sq as [Fs [Fse [Exact [S Low]]]].
  destruct X as [X1 X2].
  assert (Hs : fst (vtwo_prod fma x x) i = s0).
  { pose proof (two_prod64_fst (x i) (x i)) as PF. rewrite TP in PF. cbn [fst] in PF. symmetry. exact PF. }
  assert (Hse : snd (vtwo_prod fma x x) i = se0).
  { pose proof (vtwo_prod_snd fma 5 5 x x i Fx Fx
      (abs_le_sym (B (x i)) 5 32 ltac:(reflexivity) ltac:(split; lra))
      (abs_le_sym (B (x i)) 5 32 ltac:(reflexivity) ltac:(split; lra))
      ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(right; apply dom_of; rewrite Rabs_pos_eq by nra; nra)) as SP.
    rewrite TP in SP. cbn [snd] in SP. exact SP. }
  assert (Sbound : Rabs (B s0) < 710) by (rewrite Rabs_pos_eq by lra; lra).
  pose proof (rf_exp_lane (fst (vtwo_prod fma x x)) (snd (vtwo_prod fma x x)) i
    (eq_ind_r (fun v => finite v) Fs Hs)
    (eq_ind_r (fun v => Rabs (B v) < 710) Sbound Hs)
    (eq_ind_r (fun v => finite v) Fse Hse)
    (eq_ind_r (fun v => Rabs (B v) <= bpow radix2 (-44)) Low Hse)) as E.
  rewrite Hs, Hse in E.
  destruct (reflection_exp64 s0 se0) as [[eh el] k] eqn:EX.
  destruct E as [Ey Ek].
  try rewrite TP in Disp. try cbv iota in Disp. try rewrite EX in Disp. cbv iota in Disp. destruct Disp as [Kr Small].
  destruct (dw_inj _ _ _ _ Ey) as [Y1 Y2].
  destruct (104 <? k)%Z eqn:Br.
  - apply Z.ltb_lt in Br.
    assert (Ref : rf_reflect (fst (vtwo_prod fma x x)) i = false)
      by (unfold rf_reflect; rewrite Ek; apply Z.leb_gt; exact Br).
    split.
    + rewrite rf_value_at. cbv zeta. rewrite Ref. rewrite Y1, Y2. reflexivity.
    + lia.
  - apply Z.ltb_ge in Br.
    assert (Ref : rf_reflect (fst (vtwo_prod fma x x)) i = true)
      by (unfold rf_reflect; rewrite Ek; apply Z.leb_le; exact Br).
    specialize (Small Br).
    assert (Fn : finite (fneg (x i))) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fx).
    assert (Bn : B (fneg (x i)) = - B (x i)) by apply B2R_Bopp.
    assert (Pos : rf_pos x (fst (vtwo_prod fma x x)) i = fneg (x i))
      by (unfold rf_pos, vselect; rewrite Ref; reflexivity).
    assert (Rng : -/2 <= B (fneg (x i)) < 16) by (rewrite Bn; lra).
    pose proof (table_lane_ok (rf_pos x (fst (vtwo_prod fma x x))) i
      (eq_ind_r (fun v => finite v) Fn Pos)
      (eq_ind_r (fun v => -/2 <= B v < 16) Rng Pos)) as TL.
    rewrite Pos in TL.
    destruct (table_eval64 (fneg (x i))) as [gh gl] eqn:TE.
    destruct (dw_inj (rf_g x (fst (vtwo_prod fma x x))) i gh gl TL) as [G1 G2].
    assert (SC : rf_sc (fst (vtwo_prod fma x x)) i = reflection_scale64 k)
      by (rewrite rf_sc_at; unfold reflection_scale64; rewrite Ek; reflexivity).
    pose proof (rf_v_lane x (fst (vtwo_prod fma x x)) (snd (vtwo_prod fma x x)) i) as Lv.
    rewrite SC, Y1, Y2, G1, G2 in Lv.
    cbv zeta in Lv.
    assert (Sub : reflection_subtract64 eh el gh gl k =
      (let d := two_sum64 eh (fneg (fmul gh (reflection_scale64 k))) in
       fast_two_sum64 (fst d) (fadd (snd d) (fsub el (fmul gl (reflection_scale64 k)))))) by reflexivity.
    destruct (reflection_subtract64 eh el gh gl k) as [h l] eqn:RS.
    split.
    + rewrite rf_value_at. cbv zeta. rewrite Ref.
      rewrite Lv. rewrite <- RS. reflexivity.
    + lia.
Qed.
