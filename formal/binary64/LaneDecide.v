(** The lanes' rounding test against the scalar one (docs/lanes.md §4).

    [exp]'s scalar test (RoundingConstant.v, [decide_const]) compares
    [low = y + (l − e)] and [high = y + (l + e)] as numbers and adds [k] to
    [low]'s exponent field. A lane compares the two encodings and multiplies
    [low] by [2^k]. Where [low] and [high] are positive normal numbers, as
    they are on every lane the stages reach, the two are the same decision
    and the same word. *)

From Coq Require Import ZArith Reals Lia Lra Psatz.
From Flocq Require Import Core Relative IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 RoundingGaps RoundingConstant LaneModel.

Open Scope R_scope.

Lemma rnd_between lo hi r : fmtF lo -> fmtF hi -> lo <= r <= hi -> lo <= rndF r <= hi.
Proof.
  intros Fl Fh [L H]. split.
  - rewrite <- (round_generic radix2 (FLT_exp emin prec) (Znearest ne) lo Fl). apply round_le; auto with typeclass_instances.
  - rewrite <- (round_generic radix2 (FLT_exp emin prec) (Znearest ne) hi Fh). apply round_le; auto with typeclass_instances.
Qed.

Lemma fmt_p2 (e : Z) : (-1021 <= e <= 1023)%Z -> fmtF (bpow radix2 e).
Proof. intros H. apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. Qed.

(** A finite number in [[1/2, 8]] is a positive normal number whose encoding
    has its exponent field in [[1021, 1026]]. *)
Lemma normal_bits (v : f64) : finite v -> 1 / 2 <= B v -> B v <= 8 ->
  (0 <= bits_of_b64 v < 2 ^ 63)%Z /\ (1021 <= bits_of_b64 v / 2 ^ 52 <= 1026)%Z.
Proof.
  intros Fv Lo Hi.
  pose proof (bits_of_binary_float_range 52 11 eq_refl eq_refl v) as Rg.
  change (2 ^ (52 + 11 + 1))%Z with (2 ^ 64)%Z in Rg.
  pose proof (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl v) as Rt.
  change (bits_of_binary_float 52 11 v) with (bits_of_b64 v) in Rg, Rt.
  change (binary_float_of_bits 52 11 eq_refl eq_refl eq_refl (bits_of_b64 v)) with (b64_of_bits (bits_of_b64 v)) in Rt.
  set (b := bits_of_b64 v) in *.
  assert (Lt : (b mod 2 ^ 63 < 2047 * 2 ^ 52)%Z).
  { destruct (Z_lt_ge_dec (b mod 2 ^ 63) (2047 * 2 ^ 52)) as [L | G]; [exact L | exfalso].
    pose proof (bits_nonfinite b Rg ltac:(lia)) as NF. rewrite Rt in NF. congruence. }
  destruct (bits_signed b Rg Lt) as [F V]. rewrite Rt in V.
  pose proof (Va_nonneg (b mod 2 ^ 63) ltac:(apply Z.mod_pos_bound; lia)) as Vn.
  assert (Ns : (b < 2 ^ 63)%Z).
  { destruct (Z_lt_ge_dec b (2 ^ 63)) as [L | G]; [exact L | exfalso].
    replace (2 ^ 63 <=? b)%Z with true in V by (symmetry; apply Z.leb_le; lia). lra. }
  replace (2 ^ 63 <=? b)%Z with false in V by (symmetry; apply Z.leb_gt; lia).
  assert (Bm : (b mod 2 ^ 63 = b)%Z) by (apply Z.mod_small; lia).
  rewrite Bm in V, Lt.
  split; [lia | ].
  assert (E1 : (1 <= b / 2 ^ 52)%Z).
  { destruct (Z.lt_ge_cases (b / 2 ^ 52) 1) as [L | G]; [exfalso | exact G].
    assert (B0 : (b / 2 ^ 52 = 0)%Z) by (pose proof (Z.div_pos b (2 ^ 52) ltac:(lia) ltac:(lia)); lia).
    unfold Va, sig_of, exp_of in V. rewrite B0 in V.
    assert (Bs : (b <? 2 ^ 52 = true)%Z) by (apply Z.ltb_lt; apply Z.div_small_iff in B0; lia).
    rewrite Bs in V. change (Z.max 0 1 - 1075)%Z with (-1074)%Z in V.
    pose proof (Z.div_mod b (2 ^ 52) ltac:(lia)) as DM. rewrite B0 in DM.
    assert (BL : (b < 2 ^ 52)%Z) by (pose proof (Z.mod_pos_bound b (2 ^ 52) ltac:(lia)); lia).
    assert (Q : IZR b < bpow radix2 52) by (replace (bpow radix2 52) with (IZR (2 ^ 52)) by reflexivity; apply IZR_lt; lia).
    assert (Qb : bpow radix2 (-1074) > 0) by apply bpow_gt_0.
    assert (T : IZR b * bpow radix2 (-1074) < bpow radix2 52 * bpow radix2 (-1074)) by (apply Rmult_lt_compat_r; lra).
    rewrite <- bpow_plus in T. change (52 + -1074)%Z with (-1022)%Z in T.
    pose proof (bpow_le radix2 (-1022) (-1) ltac:(lia)) as Z1.
    change (bpow radix2 (-1)) with (/ 2) in Z1. lra. }
  rewrite (Va_norm b ltac:(lia) E1) in V.
  pose proof (Z.mod_pos_bound b (2 ^ 52) ltac:(lia)) as MB.
  assert (H53 : (2 ^ 53 = 2 * 2 ^ 52)%Z) by reflexivity.
  assert (Sg : bpow radix2 52 <= IZR (b mod 2 ^ 52 + 2 ^ 52)).
  { replace (bpow radix2 52) with (IZR (2 ^ 52)) by reflexivity. apply IZR_le. lia. }
  assert (Sh : IZR (b mod 2 ^ 52 + 2 ^ 52) < bpow radix2 53).
  { replace (bpow radix2 53) with (IZR (2 ^ 53)) by reflexivity. apply IZR_lt. lia. }
  split.
  - destruct (Z.lt_ge_cases (b / 2 ^ 52) 1021) as [L | G]; [exfalso | exact G].
    assert (P : bpow radix2 (b / 2 ^ 52 - 1075) <= bpow radix2 (1020 - 1075)) by (apply bpow_le; lia).
    assert (Q : IZR (b mod 2 ^ 52 + 2 ^ 52) * bpow radix2 (b / 2 ^ 52 - 1075) <= bpow radix2 53 * bpow radix2 (1020 - 1075)).
    { apply Rmult_le_compat; [apply Rlt_le; eapply Rlt_le_trans; [apply bpow_gt_0 | exact Sg] | apply bpow_ge_0 | lra | exact P]. }
    rewrite <- bpow_plus in Q. change (53 + (1020 - 1075))%Z with (-2)%Z in Q.
    change (bpow radix2 (-2)) with (/ 4) in Q. lra.
  - destruct (Z.lt_ge_cases 1026 (b / 2 ^ 52)) as [G | L]; [exfalso | lia].
    assert (P : bpow radix2 (1027 - 1075) <= bpow radix2 (b / 2 ^ 52 - 1075)) by (apply bpow_le; lia).
    assert (Q : bpow radix2 52 * bpow radix2 (1027 - 1075) <= IZR (b mod 2 ^ 52 + 2 ^ 52) * bpow radix2 (b / 2 ^ 52 - 1075)).
    { apply Rmult_le_compat; [apply bpow_ge_0 | apply bpow_ge_0 | exact Sg | exact P]. }
    rewrite <- bpow_plus in Q. change (52 + (1027 - 1075))%Z with 4%Z in Q.
    change (bpow radix2 4) with 16 in Q. lra.
Qed.

(** The two tests, on numbers in [[1/2, 8]]. *)
Lemma eq_bits_iff (u v : f64) : finite u -> finite v -> 1 / 2 <= B u -> 1 / 2 <= B v ->
  (match Bcompare 53 1024 u v with Some Eq => true | _ => false end) =
  (bits_of_b64 u =? bits_of_b64 v)%Z.
Proof.
  intros Fu Fv Lu Lv. rewrite Bcompare_correct by assumption.
  assert (Ru : b64_of_bits (bits_of_b64 u) = u) by exact (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl u).
  assert (Rv : b64_of_bits (bits_of_b64 v) = v) by exact (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl v).
  destruct (Rcompare_spec (B u) (B v)) as [L | E | G].
  - destruct (bits_of_b64 u =? bits_of_b64 v)%Z eqn:Q; [ | reflexivity].
    apply Z.eqb_eq in Q. exfalso. assert (u = v) by (rewrite <- Ru, <- Rv, Q; reflexivity). subst. lra.
  - assert (u = v) by (apply f64_ext; [exact E | lra]). subst.
    rewrite Z.eqb_refl. reflexivity.
  - destruct (bits_of_b64 u =? bits_of_b64 v)%Z eqn:Q; [ | reflexivity].
    apply Z.eqb_eq in Q. exfalso. assert (u = v) by (rewrite <- Ru, <- Rv, Q; reflexivity). subst. lra.
Qed.

(** The scalar test is the lane's. *)
Theorem decide_const_lane y l e k (z eps : R) (em : Z) :
  finite y -> finite l -> finite e -> Rabs (B y) <= 4 ->
  (-1021 <= em <= -4)%Z -> 0 <= B e -> Rabs (B l) + B e <= bpow radix2 em ->
  eps <= B e -> Rabs (z - (B y + B l)) <= eps -> 9 / 10 <= z <= 21 / 10 -> (-1016 <= k <= 1016)%Z ->
  decide_const y l e k =
    if (bits_of_b64 (fadd y (fsub l e)) =? bits_of_b64 (fadd y (fadd l e)))%Z
    then Some (fmul (fadd y (fsub l e)) (b64_of_bits ((k + 1023) * 2 ^ 52)%Z))
    else None.
Proof.
  intros Fy Fl Fe Hy Hem E0 Hl Heps HZ Zr Hk.
  assert (Pem : bpow radix2 em <= / 16).
  { change (/ 16) with (bpow radix2 (-4)). apply bpow_le. lia. }
  assert (Pm : 0 < bpow radix2 em) by apply bpow_gt_0.
  assert (Al : Rabs (B l) <= / 16) by (pose proof (Rabs_pos (B l)); lra).
  assert (Be : B e <= / 16) by (pose proof (Rabs_pos (B l)); lra).
  assert (D1 : Rabs (B l - B e) <= / 16).
  { pose proof (Rabs_triang (B l) (- B e)) as T. rewrite Rabs_Ropp, (Rabs_pos_eq (B e)) in T by lra.
    unfold Rminus. lra. }
  assert (D2 : Rabs (B l + B e) <= / 16).
  { apply Rle_trans with (Rabs (B l) + Rabs (B e)); [apply Rabs_triang | rewrite (Rabs_pos_eq (B e)) by lra; lra]. }
  destruct (fsub16 l e Fl Fe) as [F1 B1]; [lra | ].
  destruct (fadd16 l e Fl Fe) as [F2 B2]; [lra | ].
  assert (Q4 : fmtF (/ 16)) by (change (/ 16) with (bpow radix2 (-4)); apply fmt_p2; lia).
  assert (Q4' : fmtF (- / 16)) by (apply generic_format_opp; exact Q4).
  assert (S1 : Rabs (B (fsub l e)) <= / 16).
  { rewrite B1. apply Rabs_le. apply rnd_between; [exact Q4' | exact Q4 | ]. apply Rabs_le_inv in D1. lra. }
  assert (S2 : Rabs (B (fadd l e)) <= / 16).
  { rewrite B2. apply Rabs_le. apply rnd_between; [exact Q4' | exact Q4 | ]. apply Rabs_le_inv in D2. lra. }
  apply Rabs_le_inv in S1. apply Rabs_le_inv in S2. apply Rabs_le_inv in HZ. apply Rabs_le_inv in Al.
  assert (YB : 0.775 <= B y <= 2.225) by lra.
  destruct (fadd16 y (fsub l e) Fy F1) as [F3 B3].
  { apply Rabs_le. lra. }
  destruct (fadd16 y (fadd l e) Fy F2) as [F4 B4].
  { apply Rabs_le. lra. }
  assert (Q1 : fmtF (/ 2)) by (change (/ 2) with (bpow radix2 (-1)); apply fmt_p2; lia).
  assert (Q8 : fmtF 8) by (change 8 with (bpow radix2 3); apply fmt_p2; lia).
  assert (Lo : 1 / 2 <= B (fadd y (fsub l e)) <= 8).
  { rewrite B3. replace (1 / 2) with (/ 2) by lra. apply rnd_between; [exact Q1 | exact Q8 | lra]. }
  assert (Hi : 1 / 2 <= B (fadd y (fadd l e)) <= 8).
  { rewrite B4. replace (1 / 2) with (/ 2) by lra. apply rnd_between; [exact Q1 | exact Q8 | lra]. }
  pose proof (eq_bits_iff _ _ F3 F4 (proj1 Lo) (proj1 Hi)) as EQ.
  destruct (normal_bits _ F3 (proj1 Lo) (proj2 Lo)) as [N1 N2].
  unfold decide_const. cbv zeta. rewrite <- EQ.
  destruct (Bcompare 53 1024 (fadd y (fsub l e)) (fadd y (fadd l e))) as [[ | | ] | ]; try reflexivity.
  f_equal. set (low := fadd y (fsub l e)) in *.
  rewrite (scale_by_pow2 low k N1 ltac:(lia) ltac:(lia) ltac:(lia)).
  f_equal. apply Z.mod_small.
  pose proof (Z.div_mod (bits_of_b64 low) (2 ^ 52) ltac:(lia)) as DM.
  pose proof (Z.mod_pos_bound (bits_of_b64 low) (2 ^ 52) ltac:(lia)) as MB.
  split; nia.
Qed.
