(** The large positive tail of [erfcx]'s lane kernel ([finish_reciprocal]):
    each lane returns the scalar [erfcx_entry64]. A lane below the subnormal
    boundary tests the relative bound; a lane at or above it adjusts the
    candidate by one unit of the last place from the residual and tests the
    distance, exactly as [subnormal_candidate64] and [subnormal_accept64]. *)

From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul Encodings IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingTest LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
From Q Require Q256.
Require Import StageGappa ErfcxReciprocal ErfcxEntryTables ErfcxQuotient ErfcxQuotientScale ErfcxTailValue ErfcxDecision
  ErfcxScaledAnalytic ErfcxMiddleValue ErfcxScaledWords ErfcxSubnormalBoundary ErfcxSubnormalBits ErfcxSubnormalCandidate ErfcxSubnormalValue
  ErfcxSubnormal ErfcxSubnormalFast ErfcxReflectionSquare ErfcxOneThreshold ErfcxScaledFast ErfcxTailFast ErfcxPublicModel ErfcxAccurateProduct
  LaneLn1p LaneLnTop LaneErfcxMiddle LaneErfcxTail LaneErfcxRegions.
Open Scope R_scope.

Section Lanes.
Variable fma : bool.

Definition yb_c0 (x : vec) : vec := vmul (fst (er_rec fma x)) (er_scale x).
Definition yb_sub (x : vec) : vmask := vle (vsplat erfcx_subnormal_limit) x.
Definition yb_res (x : vec) : vec :=
  vadd (vsub (fst (er_rec fma x)) (vmul (yb_c0 x) (vsplat (erfcx_pow2 600)))) (snd (er_rec fma x)).
Definition yb_above (x : vec) : vmask :=
  fun i => (yb_sub x i && vlt (vsplat (erfcx_pow2 (-475))) (yb_res x) i)%bool.
Definition yb_below (x : vec) : vmask :=
  fun i => (yb_sub x i && vlt (yb_res x) (vsplat (b64_opp (erfcx_pow2 (-475)))) i)%bool.
Definition yb_c1 (x : vec) : vec :=
  vselect (yb_above x) (vto_float (vsub_u (vto_bits (yb_c0 x)) (usplat (2 ^ 64 - 1)))) (yb_c0 x).
Definition yb_cand (x : vec) : vec :=
  vselect (yb_below x) (vto_float (vsub_u (vto_bits (yb_c1 x)) (usplat 1))) (yb_c1 x).
Definition yb_dist (x : vec) : vec :=
  vabs (vadd (vsub (fst (er_rec fma x)) (vmul (yb_cand x) (vsplat (erfcx_pow2 600)))) (snd (er_rec fma x))).
Definition yb_tiny (x : vec) : vmask :=
  fun i => (yb_sub x i && vlt (vadd (yb_dist x) (vmul (vsplat erfcx_eps) (fst (er_rec fma x)))) (vsplat (erfcx_pow2 (-475))) i)%bool.
Definition yb_decided (x : vec) (i : nat) : bool :=
  if yb_sub x i then yb_tiny x i else lane_relative (fst (er_rec fma x) i) (snd (er_rec fma x) i) erfcx_eps.
Definition ybval (x : vec) (i : nat) : f64 := if yb_decided x i then yb_cand x i else acc_A (x i).
End Lanes.

Lemma scale600_pow2 : scale600 = erfcx_pow2 (-600).
Proof. reflexivity. Qed.

(** * Ranges of the high words *)

Lemma tail_range x : finite x -> 512 <= B x <= bpow radix2 897 ->
  let '(h, l) := tail64 x in finite h /\ finite l /\ bpow radix2 (-900) <= B h <= bpow radix2 (-8).
Proof.
  intros Fx X.
  destruct cs_range as [[C1 C2] [C3 Cq]].
  assert (Cpos : 0 < B cs + B csl).
  { assert (E : B csl = (B csl / B cs) * B cs) by (field; lra).
    assert (0 < /2^51) by (apply Rinv_0_lt_compat; apply pow_lt; lra). nra. }
  assert (Ec : - /2^110 <= ((B cs + B csl) - (B cs + B csl)) / (B cs + B csl) <= /2^110).
  { replace (((B cs + B csl) - (B cs + B csl)) / (B cs + B csl)) with 0 by (field; lra).
    assert (0 < /2^110) by (apply Rinv_0_lt_compat; apply pow_lt; lra). lra. }
  assert (Rem : 0 <= 0 <= 7 / 2^72).
  { assert (0 < /2^72) by (apply Rinv_0_lt_compat; apply pow_lt; lra). unfold Rdiv. lra. }
  pose proof (tail_normalized_ieee x (B cs + B csl) 0 Fx X Cpos Ec Rem) as T.
  destruct (tail64 x) as [h l].
  destruct T as (Fh & Fl & _ & _ & H). split; [exact Fh | split; [exact Fl | exact H]].
Qed.

(** * Below the subnormal boundary *)

Lemma below_sub x i : finite (x i) -> B (x i) < B erfcx_subnormal_limit -> yb_sub x i = false.
Proof.
  intros Fx L. destruct erfcx_subnormal_limit_ok as (Ft & _ & _).
  unfold yb_sub, vle, vsplat.
  destruct (fle erfcx_subnormal_limit (x i)) eqn:E; [ | reflexivity].
  exfalso. pose proof (proj1 (fle_iff _ _ Ft Fx) E). lra.
Qed.

Lemma ybval_small fma x i : finite (x i) -> 512 <= B (x i) -> B (x i) <= B erfcx_scaled_limit ->
  ybval fma x i = erfcx_entry64 (x i).
Proof.
  intros Fx X L.
  pose proof limit_le_897 as Lim.
  destruct erfcx_scaled_limit_ok as [Fl [Vl Lower]]. destruct erfcx_subnormal_limit_ok as (Ft & Vt & Tl).
  pose proof reflection_limit_value as RL. destruct erfcx_one_range' as [N P].
  assert (Large : er_large x i = false).
  { destruct (er_large x i) eqn:E; [ | reflexivity]. exfalso.
    pose proof (proj1 (er_large_iff x i Fx) E). lra. }
  assert (Sub : yb_sub x i = false).
  { apply below_sub; [exact Fx | ].
    assert (B (x i) <= bpow radix2 897) by lra.
    apply Rle_lt_trans with (bpow radix2 897); [exact H | ].
    apply Rlt_le_trans with (bpow radix2 1021); [apply bpow_lt; lia | exact Tl]. }
  destruct (er_rec_small fma x i Fx X Large) as [Sc RC].
  assert (Ones : ~ (B erfcx_one_neg <= B (x i) <= B erfcx_one_pos)) by lra.
  rewrite (entry_regular (x i) Fx ltac:(lra) Ones), (regular_tail_unscaled (x i) Fx X L).
  unfold tail_unscaled_fast64.
  pose proof (tail_range (x i) Fx ltac:(split; lra)) as TR.
  destruct (tail64 (x i)) as [h l] eqn:TE. destruct TR as (Fh & Fl2 & Hr).
  destruct (dw_inj _ _ _ _ RC) as [T1 T2].
  unfold ybval, yb_decided, yb_cand, yb_c1, yb_c0. rewrite Sub.
  assert (A : yb_above fma x i = false) by (unfold yb_above; rewrite Sub; reflexivity).
  assert (Bl : yb_below fma x i = false) by (unfold yb_below; rewrite Sub; reflexivity).
  unfold vselect. rewrite Bl, A. unfold vmul. rewrite Sc, T1, T2. unfold acc_A.
  assert (P0 : 0 < B h) by (pose proof (bpow_gt_0 radix2 (-900)); lra).
  apply finish_unit; try exact Fh; [ | | lra].
  - rewrite Rabs_pos_eq by lra. lra.
  - rewrite Rabs_pos_eq by lra. apply Rle_lt_trans with (bpow radix2 (-8)); [lra | apply bpow_lt; lia].
Qed.

(** * Above the scaling limit, below the subnormal boundary *)

Lemma finish_scaled h l q : finite h -> bpow radix2 (-900) <= Rabs (B h) -> Rabs (B h) < bpow radix2 1024 ->
  (if lane_relative h l erfcx_eps then fmul h scale600 else Q256.to_f64 q) =
  erfcx_fallback (match erfcx_decide64 h l with Some v => Some (fmul v (erfcx_pow2 (-600))) | None => None end) (fun _ => q).
Proof.
  intros Fh Lo Hi. rewrite (lane_relative_eq h l erfcx_eps Fh Lo Hi).
  unfold erfcx_decide64, erfcx_fallback.
  destruct (decide_with h l erfcx_eps) as [v |] eqn:D; [ | reflexivity].
  rewrite (decide_with_hi _ _ _ _ D). rewrite scale600_pow2. reflexivity.
Qed.

Lemma ybval_large_normal fma x i : finite (x i) -> B erfcx_scaled_limit < B (x i) -> B (x i) < B erfcx_subnormal_limit ->
  ybval fma x i = erfcx_entry64 (x i).
Proof.
  intros Fx L T.
  destruct erfcx_scaled_limit_ok as [Fl [Vl Lower]]. destruct erfcx_subnormal_limit_ok as (Ft & Vt & Tl).
  pose proof reflection_limit_value as RL. destruct erfcx_one_range' as [N P].
  pose proof (bpow_gt_0 radix2 895).
  assert (B9 : 512 <= bpow radix2 895)
    by (apply Rle_trans with (bpow radix2 9); [change (bpow radix2 9) with 512; lra | apply bpow_le; lia]).
  assert (X : bpow radix2 896 <= B (x i)).
  { apply Rle_trans with (3 * bpow radix2 895); [ | lra].
    replace (bpow radix2 896) with (2 * bpow radix2 895)
      by (change 2 with (bpow radix2 1); rewrite <- bpow_plus; reflexivity). lra. }
  assert (Large : er_large x i = true) by (apply (proj2 (er_large_iff x i Fx)); exact L).
  assert (Sub : yb_sub x i = false) by (apply below_sub; assumption).
  destruct (er_rec_large fma x i Fx Large) as [Sc RC].
  assert (Ones : ~ (B erfcx_one_neg <= B (x i) <= B erfcx_one_pos)) by lra.
  rewrite (entry_regular (x i) Fx ltac:(lra) Ones), (regular_tail_scaled (x i) Fx L).
  unfold tail_scaled_fast64.
  assert (Cmp : Bcompare 53 1024 (x i) erfcx_subnormal_limit = Some Lt).
  { rewrite Bcompare_correct by assumption. rewrite Rcompare_Lt by lra. reflexivity. }
  rewrite Cmp. unfold tail_scaled_normal_fast64.
  pose proof (scaled_quotient_words_ieee (x i) Fx X) as SW.
  destruct (scaled_quotient64 (x i)) as [h l] eqn:SE. destruct SW as (Fh & Fl2 & _ & Hr).
  destruct (dw_inj _ _ _ _ RC) as [T1 T2].
  unfold ybval, yb_decided, yb_cand, yb_c1, yb_c0. rewrite Sub.
  assert (A : yb_above fma x i = false) by (unfold yb_above; rewrite Sub; reflexivity).
  assert (Bl : yb_below fma x i = false) by (unfold yb_below; rewrite Sub; reflexivity).
  unfold vselect. rewrite Bl, A. unfold vmul. rewrite Sc, T1, T2. unfold acc_A.
  assert (P0 : 0 < B h) by (pose proof (bpow_gt_0 radix2 (-426)); lra).
  apply finish_scaled; try exact Fh.
  - rewrite Rabs_pos_eq by lra. apply Rle_trans with (bpow radix2 (-426)); [apply bpow_le; lia | lra].
  - rewrite Rabs_pos_eq by lra. apply Rle_lt_trans with (bpow radix2 (-295)); [lra | apply bpow_lt; lia].
Qed.

(** * At or above the subnormal boundary *)

Lemma flt_lt_iff a b : flt a b = true <-> Bcompare 53 1024 a b = Some Lt.
Proof. unfold flt, fcmp64. destruct (Bcompare 53 1024 a b) as [[ | | ] | ]; split; intros H; try reflexivity; try discriminate; try exact H. Qed.

Lemma flt_gt_iff a b : flt a b = true <-> Bcompare 53 1024 b a = Some Gt.
Proof.
  rewrite flt_lt_iff. rewrite (Bcompare_swap 53 1024 a b).
  destruct (Bcompare 53 1024 a b) as [[ | | ] | ]; cbn; split; intros H; congruence.
Qed.

Lemma pow475_finite : finite (erfcx_pow2 (-475)) /\ B (erfcx_pow2 (-475)) = bpow radix2 (-475).
Proof. exact (erfcx_pow2_ok (-475) ltac:(lia)). Qed.

Lemma excl_cmp r : flt (erfcx_pow2 (-475)) r = true -> flt r (b64_opp (erfcx_pow2 (-475))) = false.
Proof.
  intros H. destruct pow475_finite as [Fp Bp].
  destruct (flt r (b64_opp (erfcx_pow2 (-475)))) eqn:E; [ | reflexivity]. exfalso.
  destruct r as [s | s | s pl Hp | s m e He].
  - vm_compute in H. discriminate.
  - destruct s; vm_compute in H, E; discriminate.
  - vm_compute in H. discriminate.
  - assert (Fr : finite (B754_finite 53 1024 s m e He)) by reflexivity.
    assert (Fo : finite (b64_opp (erfcx_pow2 (-475)))) by (unfold b64_opp; rewrite is_finite_Bopp; exact Fp).
    pose proof (proj1 (flt_iff _ _ Fp Fr) H) as H1.
    pose proof (proj1 (flt_iff _ _ Fr Fo) E) as H2.
    assert (Bo : B (b64_opp (erfcx_pow2 (-475))) = - B (erfcx_pow2 (-475))) by apply B2R_Bopp.
    rewrite Bo, Bp in H2. rewrite Bp in H1. pose proof (bpow_gt_0 radix2 (-475)). lra.
Qed.

Lemma bits_succ c : (0 < bits_of_b64 c < 2 ^ 53)%Z ->
  b64_of_bits ((bits_of_b64 c - (2 ^ 64 - 1)) mod two64) = b64_of_bits (bits_of_b64 c + 1).
Proof.
  intros H. f_equal. unfold two64.
  replace (bits_of_b64 c - (2 ^ 64 - 1))%Z with (bits_of_b64 c + 1 + (-1) * 2 ^ 64)%Z by ring.
  rewrite Z.mod_add by (apply Z.pow_nonzero; lia). apply Z.mod_small. split; [lia | ].
  assert (2 ^ 53 < 2 ^ 64)%Z by (apply Z.pow_lt_mono_r; lia). lia.
Qed.

Lemma bits_pred c : (0 < bits_of_b64 c < 2 ^ 53)%Z ->
  b64_of_bits ((bits_of_b64 c - 1) mod two64) = b64_of_bits (bits_of_b64 c - 1).
Proof.
  intros H. f_equal. unfold two64. apply Z.mod_small. split; [lia | ].
  assert (2 ^ 53 < 2 ^ 64)%Z by (apply Z.pow_lt_mono_r; lia). lia.
Qed.

Theorem ybval_sub fma x i : finite (x i) -> B erfcx_subnormal_limit <= B (x i) ->
  ybval fma x i = erfcx_entry64 (x i).
Proof.
  intros Fx L.
  destruct erfcx_scaled_limit_ok as [Fl [Vl Lower]]. destruct erfcx_subnormal_limit_ok as (Ft & Vt & Tl).
  pose proof reflection_limit_value as RL. destruct erfcx_one_range' as [N P].
  pose proof limit_le_897 as Lim.
  assert (B1021 : bpow radix2 897 < bpow radix2 1021) by (apply bpow_lt; lia).
  assert (X1021 : bpow radix2 1021 <= B (x i)) by lra.
  assert (G : B erfcx_scaled_limit < B (x i)) by lra.
  assert (Large : er_large x i = true) by (apply (proj2 (er_large_iff x i Fx)); exact G).
  assert (Sub : yb_sub x i = true) by (unfold yb_sub, vle, vsplat; apply (proj2 (fle_iff _ _ Ft Fx)); exact L).
  destruct (er_rec_large fma x i Fx Large) as [Sc RC].
  assert (B16 : 16 < bpow radix2 1021)
    by (apply Rlt_le_trans with (bpow radix2 5); [change (bpow radix2 5) with 32; lra | apply bpow_le; lia]).
  assert (Ones : ~ (B erfcx_one_neg <= B (x i) <= B erfcx_one_pos)) by lra.
  rewrite (entry_regular (x i) Fx ltac:(lra) Ones), (regular_tail_scaled (x i) Fx G).
  pose proof (subnormal_value_words_ieee (x i) Fx X1021) as SW.
  destruct (scaled_quotient64 (x i)) as [h l] eqn:SE. destruct SW as (Fh & Fl2 & Norm & H & Lb).
  assert (Tail : tail_scaled_fast64 (x i) = subnormal_fast64 h l).
  { unfold tail_scaled_fast64. rewrite Bcompare_correct by assumption.
    assert (Ge : Rcompare (B (x i)) (B erfcx_subnormal_limit) <> Lt) by (intro E; apply Rcompare_Lt_inv in E; lra).
    destruct (Rcompare (B (x i)) (B erfcx_subnormal_limit)); [ | exfalso; apply Ge; reflexivity | ].
    - unfold tail_subnormal_fast64. rewrite SE. reflexivity.
    - unfold tail_subnormal_fast64. rewrite SE. reflexivity. }
  rewrite Tail. unfold subnormal_fast64.
  destruct (dw_inj _ _ _ _ RC) as [T1 T2].
  destruct (subnormal_initial_ieee h Fh H) as (Fc & C0 & Err).
  set (c := subnormal_initial64 h) in *.
  assert (Hc0 : yb_c0 fma x i = c).
  { unfold yb_c0, vmul. rewrite Sc, T1. unfold c, subnormal_initial64. rewrite scale600_pow2. reflexivity. }
  set (r := subnormal_residual64 h l c).
  assert (Hres : yb_res fma x i = r).
  { assert (E : yb_res fma x i = fadd (fsub (fst (er_rec fma x) i) (fmul (yb_c0 fma x i) (erfcx_pow2 600))) (snd (er_rec fma x) i))
      by reflexivity.
    rewrite E, Hc0, T1, T2. reflexivity. }
  assert (Bits : (0 < bits_of_b64 c < 2 ^ 53)%Z).
  { destruct (small_positive_encoding c Fc ltac:(split; bpow_num_all; lra)) as [Bi _]. exact Bi. }
  assert (Cand : yb_cand fma x i = subnormal_candidate64 h l).
  { unfold subnormal_candidate64. fold c. fold r.
    unfold yb_cand, yb_c1, vselect, yb_above, yb_below. cbv beta. rewrite ?Sub. cbn [andb].
    unfold vlt, vsplat. rewrite ?Hres.
    destruct (flt (erfcx_pow2 (-475)) r) eqn:FA.
    - pose proof (excl_cmp r FA) as FB. rewrite FB.
      pose proof (proj1 (flt_gt_iff _ _) FA) as BC. rewrite BC.
      unfold vto_float, vsub_u, vto_bits, usplat. rewrite Hc0. exact (bits_succ c Bits).
    - assert (BC : Bcompare 53 1024 r (erfcx_pow2 (-475)) <> Some Gt)
        by (intros E; apply (proj2 (flt_gt_iff _ _)) in E; rewrite FA in E; discriminate).
      assert (SC1 : forall X Y : f64, (match Bcompare 53 1024 r (erfcx_pow2 (-475)) with Some Gt => X | _ => Y end) = Y).
      { intros X Y. destruct (Bcompare 53 1024 r (erfcx_pow2 (-475))) as [[ | | ] | ] eqn:E;
          try reflexivity. exfalso. apply BC. reflexivity. }
      rewrite SC1.
      destruct (flt r (b64_opp (erfcx_pow2 (-475)))) eqn:FB.
      + pose proof (proj1 (flt_lt_iff _ _) FB) as BL. unfold fneg. rewrite BL.
        unfold vto_float, vsub_u, vto_bits, usplat. cbv beta. rewrite ?Sub, ?Hres, ?FA. cbn [andb]. rewrite Hc0. exact (bits_pred c Bits).
      + assert (BN : Bcompare 53 1024 r (b64_opp (erfcx_pow2 (-475))) <> Some Lt)
          by (intros E; apply (proj2 (flt_lt_iff _ _)) in E; rewrite FB in E; discriminate).
        assert (SC2 : forall X Y : f64, (match Bcompare 53 1024 r (fneg (erfcx_pow2 (-475))) with Some Lt => X | _ => Y end) = Y).
        { intros X Y. destruct (Bcompare 53 1024 r (fneg (erfcx_pow2 (-475)))) as [[ | | ] | ] eqn:E;
            try reflexivity. exfalso. apply BN. first [exact E | reflexivity]. }
        rewrite SC2. exact Hc0. }
  assert (Tiny : yb_tiny fma x i = flt (fadd (b64_abs (subnormal_residual64 h l (subnormal_candidate64 h l))) (fmul erfcx_eps h))
                                       (erfcx_pow2 (-475))).
  { unfold yb_tiny. rewrite Sub. cbn [andb].
    assert (E : vlt (vadd (yb_dist fma x) (vmul (vsplat erfcx_eps) (fst (er_rec fma x)))) (vsplat (erfcx_pow2 (-475))) i =
      flt (fadd (b64_abs (fadd (fsub (fst (er_rec fma x) i) (fmul (yb_cand fma x i) (erfcx_pow2 600))) (snd (er_rec fma x) i)))
               (fmul erfcx_eps (fst (er_rec fma x) i))) (erfcx_pow2 (-475))) by reflexivity.
    rewrite E, Cand, T1, T2. reflexivity. }
  unfold ybval, yb_decided. rewrite Sub, Tiny. rewrite Cand.
  unfold subnormal_accept64, erfcx_fallback.
  destruct (Bcompare 53 1024 (fadd (b64_abs (subnormal_residual64 h l (subnormal_candidate64 h l))) (fmul erfcx_eps h))
              (erfcx_pow2 (-475))) as [[ | | ] | ] eqn:BA; unfold flt, fcmp64; rewrite BA; reflexivity.
Qed.

Theorem ybval_ok fma x i : finite (x i) -> 512 <= B (x i) -> ybval fma x i = erfcx_entry64 (x i).
Proof.
  intros Fx X. destruct erfcx_scaled_limit_ok as [Fl _]. destruct erfcx_subnormal_limit_ok as (Ft & _ & _).
  destruct (Rle_dec (B (x i)) (B erfcx_scaled_limit)) as [A | A].
  - exact (ybval_small fma x i Fx X A).
  - destruct (Rlt_dec (B (x i)) (B erfcx_subnormal_limit)) as [C | C].
    + exact (ybval_large_normal fma x i Fx ltac:(lra) C).
    + exact (ybval_sub fma x i Fx ltac:(lra)).
Qed.
