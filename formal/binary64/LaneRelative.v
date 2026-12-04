(** The lanes' relative rounding test against the scalar one (docs/lanes.md §5).

    [ln::decide_with] reads the leading word's ulp from its fields; the lane
    reads it from the encoding: the exponent field less 52, as a float, and
    half of it at a power of two. On a leading word of magnitude at least
    [2^-900] the two are the same word, and so are the tests. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core Relative IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add RoundingGaps RoundingTest Encodings LaneModel.

Open Scope R_scope.

(** A finite number of magnitude in [[2^-900, 2^1024)] is a normal significand
    with a bounded exponent. *)
Lemma normal_fields (hi : f64) : finite hi -> bpow radix2 (-900) <= Rabs (B hi) -> Rabs (B hi) < bpow radix2 1024 ->
  exists s mx ex Hx, hi = B754_finite 53 1024 s mx ex Hx /\ (2 ^ 52 <= Zpos mx < 2 ^ 53)%Z /\ (-953 <= ex <= 971)%Z.
Proof.
  intros Fhi Hlo Hhi.
  destruct hi as [s | s | s pl Hpl | s mx ex Hx]; try discriminate.
  { exfalso. simpl in Hlo. rewrite Rabs_R0 in Hlo. pose proof (bpow_gt_0 radix2 (-900)). lra. }
  exists s, mx, ex, Hx. split; [reflexivity | ].
  set (hi := B754_finite 53 1024 s mx ex Hx) in *.
  pose proof Hx as Hb. unfold bounded in Hb. apply andb_prop in Hb as [Hc _].
  pose proof (canonical_canonical_mantissa 53 1024 false mx ex Hc) as Can.
  assert (Habs : Rabs (B hi) = F2R (Float radix2 (Zpos mx) ex)).
  { unfold hi. simpl B2R. rewrite <- F2R_Zabs. f_equal. simpl. destruct s; reflexivity. }
  assert (Pa : 0 < Rabs (B hi)) by (pose proof (bpow_gt_0 radix2 (-900)); lra).
  assert (Ulp : ulp radix2 fexp64 (Rabs (B hi)) = bpow radix2 ex).
  { rewrite ulp_neq_0 by lra. rewrite Habs. unfold canonical in Can. simpl in Can.
    f_equal. symmetry. exact Can. }
  set (h := Rabs (B hi)) in *.
  assert (U1 : h * bpow radix2 (-53) < bpow radix2 ex).
  { rewrite <- Ulp. pose proof (ulp_FLT_gt radix2 (-1074) 53 h) as U. rewrite (Rabs_pos_eq h) in U by lra. exact U. }
  assert (U2 : bpow radix2 ex <= h * bpow radix2 (-52)).
  { rewrite <- Ulp. replace (-52)%Z with (1 - 53)%Z by reflexivity. rewrite <- (Rabs_pos_eq h) at 2 by lra.
    apply ulp_FLT_le. rewrite Rabs_pos_eq by lra. apply Rle_trans with (2 := Hlo). apply bpow_le. lia. }
  assert (Ex : (-953 <= ex <= 971)%Z).
  { split.
    - cut (-954 < ex)%Z; [lia | ]. apply (lt_bpow radix2). apply Rle_lt_trans with (2 := U1).
      apply Rle_trans with (bpow radix2 (-900) * bpow radix2 (-53)).
      + rewrite <- bpow_plus. apply bpow_le. lia.
      + apply Rmult_le_compat_r; [apply bpow_ge_0 | lra].
    - assert (E : (ex < 972)%Z).
      { apply (lt_bpow radix2). apply Rle_lt_trans with (1 := U2).
        replace (bpow radix2 972) with (bpow radix2 1024 * bpow radix2 (-52))
          by (rewrite <- bpow_plus; reflexivity).
        apply Rmult_lt_compat_r; [apply bpow_gt_0 | exact Hhi]. }
      lia. }
  assert (Hm : h = IZR (Zpos mx) * bpow radix2 ex) by (rewrite Habs; reflexivity).
  assert (Mx : (2 ^ 52 <= Zpos mx < 2 ^ 53)%Z).
  { pose proof (bpow_gt_0 radix2 ex) as Pe. split.
    - apply le_IZR. apply Rmult_le_reg_r with (bpow radix2 ex); [exact Pe | ].
      rewrite <- Hm. replace (IZR (2 ^ 52)) with (bpow radix2 52) by reflexivity.
      apply Rmult_le_reg_r with (bpow radix2 (-52)); [apply bpow_gt_0 | ].
      replace (bpow radix2 52 * bpow radix2 ex * bpow radix2 (-52)) with (bpow radix2 ex)
        by (rewrite Rmult_comm, <- Rmult_assoc, <- bpow_plus; simpl; ring).
      exact U2.
    - apply lt_IZR. apply Rmult_lt_reg_r with (bpow radix2 ex); [exact Pe | ].
      rewrite <- Hm. replace (IZR (2 ^ 53)) with (bpow radix2 53) by reflexivity.
      apply Rmult_lt_reg_r with (bpow radix2 (-53)); [apply bpow_gt_0 | ].
      replace (bpow radix2 53 * bpow radix2 ex * bpow radix2 (-53)) with (bpow radix2 ex)
        by (rewrite Rmult_comm, <- Rmult_assoc, <- bpow_plus; simpl; ring).
      exact U1. }
  exact (conj Mx Ex).
Qed.

Lemma bits_normal mx ex Hx : (2 ^ 52 <= Zpos mx)%Z ->
  bits_of_b64 (B754_finite 53 1024 false mx ex Hx) = ((ex + 1075) * 2 ^ 52 + (Zpos mx - 2 ^ 52))%Z.
Proof.
  intros M. unfold bits_of_b64, bits_of_binary_float.
  rewrite (Zle_imp_le_bool 0 (Zpos mx - Zpower 2 52)) by (change (Zpower 2 52) with (2 ^ 52)%Z; lia).
  rewrite join_eq. change (Zpower 2 52) with (2 ^ 52)%Z. f_equal. f_equal. lia.
Qed.

Lemma land_exponent_field E M : (0 <= E < 2 ^ 11)%Z -> (0 <= M < 2 ^ 52)%Z ->
  Z.land (E * 2 ^ 52 + M) 9218868437227405312 = (E * 2 ^ 52)%Z.
Proof.
  intros HE HM.
  set (X := (E * 2 ^ 52 + M)%Z).
  assert (XB : (0 <= X < 2 ^ 63)%Z) by (subst X; change (2 ^ 63)%Z with (2 ^ 11 * 2 ^ 52)%Z; nia).
  assert (H : Z.land X 9218868437227405312 = Z.ldiff X (Z.ones 52)).
  { apply Z.bits_inj'. intros n Hn.
    assert (C : (9218868437227405312 = Z.ldiff (Z.ones 63) (Z.ones 52))%Z) by reflexivity.
    rewrite Z.land_spec, Z.ldiff_spec, C, Z.ldiff_spec, !Z.testbit_ones_nonneg by lia.
    destruct (Z.lt_ge_cases n 63) as [L | G].
    - assert (A : (n <? 63)%Z = true) by (apply Z.ltb_lt; exact L). rewrite A. destruct (Z.testbit X n), (n <? 52)%Z; reflexivity.
    - assert (A : (n <? 63)%Z = false) by (apply Z.ltb_ge; exact G). rewrite A.
      assert (Z.testbit X n = false) as XF.
      { destruct (Z.eq_dec X 0) as [X0 | Xn]; [rewrite X0; apply Z.bits_0 | ].
        apply Z.bits_above_log2; [lia | ]. apply Z.log2_lt_pow2; [lia | ].
        apply Z.lt_le_trans with (2 ^ 63)%Z; [lia | apply Z.pow_le_mono_r; lia]. }
      rewrite XF. reflexivity. }
  rewrite H, Z.ldiff_ones_r by lia.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. subst X.
  rewrite Z.div_add_l by lia. rewrite (Z.div_small M) by lia. lia.
Qed.

(** [2^k] as the encoding of [k + 1023] in the exponent field. *)
Lemma pow2_bits_value k : (-1022 <= k <= 1023)%Z ->
  finite (b64_of_bits ((k + 1023) * 2 ^ 52)) /\ B (b64_of_bits ((k + 1023) * 2 ^ 52)) = bpow radix2 k.
Proof.
  intros Hk.
  set (sb := ((k + 1023) * 2 ^ 52)%Z).
  assert (Sm : (sb mod 2 ^ 63 = sb)%Z) by (apply Z.mod_small; subst sb; nia).
  assert (SE : (sb / 2 ^ 52 = k + 1023)%Z) by (subst sb; apply Z.div_mul; lia).
  assert (SM : (sb mod 2 ^ 52 = 0)%Z) by (subst sb; apply Z.mod_mul; lia).
  destruct (bits_signed sb ltac:(subst sb; nia) ltac:(rewrite Sm; subst sb; nia)) as [Fs Vs].
  replace (2 ^ 63 <=? sb)%Z with false in Vs by (symmetry; apply Z.leb_gt; subst sb; nia).
  rewrite Sm, (Va_norm sb ltac:(subst sb; nia) ltac:(rewrite SE; lia)), SE, SM in Vs.
  split; [exact Fs | ]. rewrite Vs.
  replace (IZR (0 + 2 ^ 52)) with (bpow radix2 52) by reflexivity. rewrite <- bpow_plus. f_equal. lia.
Qed.

Definition half_bits : f64 := b64_of_bits 4602678819172646912.

Lemma half_bits_eq : half_bits = half.
Proof.
  destruct (pow2_f (-1) ltac:(lia)) as [Bh Fh].
  destruct (pow2_bits_value (-1) ltac:(lia)) as [Fb Bb].
  unfold half_bits. replace 4602678819172646912%Z with ((-1 + 1023) * 2 ^ 52)%Z by reflexivity.
  apply f64_ext; [rewrite Bb; unfold half; rewrite Bh; reflexivity | rewrite Bb; apply Rgt_not_eq; apply bpow_gt_0].
Qed.

(** The lane's test, written on the leading word's encoding as the kernel does. *)
Definition lane_relative (y0 y1 eps : f64) : bool :=
  let mag := b64_abs y0 in
  let bits := bits_of_b64 mag in
  let exponent := Z.land bits 9218868437227405312 in
  let ulp := b64_of_bits ((exponent - 52 * 2 ^ 52) mod two64) in
  let power := (Z.land bits (2 ^ 52 - 1) =? 0)%Z in
  let g := if power then fmul ulp half_bits else ulp in
  flt (fadd (b64_abs y1) (fmul eps mag)) (fmul g half_bits).

Theorem lane_relative_eq y0 y1 eps : finite y0 -> bpow radix2 (-900) <= Rabs (B y0) -> Rabs (B y0) < bpow radix2 1024 ->
  lane_relative y0 y1 eps = match decide_with y0 y1 eps with Some _ => true | None => false end.
Proof.
  intros F Lo Hi. destruct (normal_fields y0 F Lo Hi) as [s [mx [ex [Hx [E [Mx Ex]]]]]]. subst y0.
  assert (Hm : b64_abs (B754_finite 53 1024 s mx ex Hx) = B754_finite 53 1024 false mx ex Hx) by (destruct s; reflexivity).
  unfold lane_relative, decide_with. cbv zeta. rewrite Hm. rewrite half_bits_eq.
  rewrite (bits_normal mx ex Hx ltac:(lia)).
  assert (Lf : Z.land ((ex + 1075) * 2 ^ 52 + (Zpos mx - 2 ^ 52)) 9218868437227405312 = ((ex + 1075) * 2 ^ 52)%Z)
    by (apply land_exponent_field; lia).
  rewrite Lf.
  assert (Ul : ((((ex + 1075) * 2 ^ 52 - 52 * 2 ^ 52) mod two64)%Z = ((ex + 1023) * 2 ^ 52)%Z)).
  { unfold two64.
    assert (P : (0 < 2 ^ 52)%Z) by (apply Z.pow_pos_nonneg; lia).
    assert (H64 : (2 ^ 64 = 4096 * 2 ^ 52)%Z) by reflexivity.
    replace ((ex + 1075) * 2 ^ 52 - 52 * 2 ^ 52)%Z with ((ex + 1023) * 2 ^ 52)%Z by ring.
    apply Z.mod_small. split; nia. }
  rewrite Ul.
  assert (Pw : (Z.land ((ex + 1075) * 2 ^ 52 + (Zpos mx - 2 ^ 52)) (2 ^ 52 - 1) =? 0)%Z = (Zpos mx mod 2 ^ 52 =? 0)%Z).
  { replace (2 ^ 52 - 1)%Z with (Z.ones 52) by (rewrite Z.ones_equiv; lia).
    rewrite Z.land_ones by lia.
    assert (A : ((ex + 1075) * 2 ^ 52 + (Zpos mx - 2 ^ 52)) mod 2 ^ 52 = (Zpos mx - 2 ^ 52)%Z).
    { rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small. lia. }
    assert (B' : Zpos mx mod 2 ^ 52 = (Zpos mx - 2 ^ 52)%Z).
    { replace (Zpos mx) with ((Zpos mx - 2 ^ 52) + 1 * 2 ^ 52)%Z at 1 by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite A, B'. reflexivity. }
  rewrite Pw.
  destruct (pow2_bits_value ex ltac:(lia)) as [Fu Bu].
  destruct (pow2_f ex ltac:(lia)) as [Bu' Fu'].
  assert (Ue : b64_of_bits ((ex + 1023) * 2 ^ 52) = binary_normalize 53 1024 eq_refl eq_refl mode_NE 1 ex false).
  { apply f64_ext; [rewrite Bu, Bu'; reflexivity | rewrite Bu; apply Rgt_not_eq; apply bpow_gt_0]. }
  rewrite Ue.
  change (ulp_f (B754_finite 53 1024 false mx ex Hx)) with (binary_normalize 53 1024 eq_refl eq_refl mode_NE 1 ex false).
  change (fraction_zero (B754_finite 53 1024 false mx ex Hx)) with (Zpos mx mod 2 ^ 52 =? 0)%Z.
  unfold flt, fcmp64.
  destruct (Bcompare 53 1024 _ _) as [[ | | ] | ]; reflexivity.
Qed.
