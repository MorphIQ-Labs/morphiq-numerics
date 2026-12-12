(** The normal log-cdf's far-negative tail on lanes
    (normal_distribution/log_tail.rs, [lanes]): the logarithm of the moderate
    candidate, [ln::lanes::direct_parts], is the scalar reciprocal stage's
    words. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Encodings Grid RoundingTest LaneModel LaneInt LaneDw LaneTwoProd.
Require Import StageGappa Ln1pCheck Ln1pTables Ln1pReduction Ln1pStageB Ln1pLemmas Ln1pScreen LnStageEvaluation LaneLn LaneLnTop LaneLn1p NormalConstants NormalComparisons NormalLogReciprocalStage ErfcxEntryTables ErfcxReciprocal NormalLogTailData NormalLogTailPolynomial NormalLogTailSquare NormalLogTailModerate NormalGaussianKernel LaneNormalPdf LaneNormalOuterLane LaneNormalPdfTop NormalLogTailHuge NormalLogTailScale NormalLogOverflowConstants ErfcxDecision LaneRelative NormalLogFirst NormalLogTailStages NormalLogTableRows NormalLogTableCorrection NormalLogTableReduction NormalLogTableEvaluation ErfcxTableReduction.
Import ListNotations.
Open Scope Z_scope.

(** [direct_parts]: [fast_value::<_, false>(x, 0)]. *)
Definition ld_hb (a : vec) : words := vto_bits a.
Definition ld_u (a : vec) : words := vsub_u (ld_hb a) (usplat st_off).
Definition ld_ix (a : vec) : words := vand_u (vshr_u (ld_u a) 43) (usplat 511).
Definition ld_re (a : vec) : vec := fun i => fadd normal_zero (of_int (rd_e (ld_hb a i))).
Definition ld_rs (a : vec) : vec :=
  vto_float (vsub_u (vto_bits (l1_gather st_r (ld_ix a))) (vand_u (ld_u a) (usplat ll_not_fraction))).
Definition ld_hh (a : vec) : vec := vto_float (vand_u (ld_hb a) (usplat ll_not_1023)).
Definition ld_z (a : vec) : vec :=
  vadd (vsub (vmul (ld_hh a) (ld_rs a)) (vsplat Ln1pReduction.c_one)) (vmul (vsub a (ld_hh a)) (ld_rs a)).
Definition ld_ln1 (a : vec) : vec := vadd (vmul (ld_re a) (vsplat st_l1)) (l1_gather st_th (ld_ix a)).
Definition ld_ln0 (a : vec) : vec := vadd (vmul (ld_re a) (vsplat st_l0)) (l1_gather st_tl (ld_ix a)).
Definition direct_parts (a : vec) : vec * vec :=
  let '(s, lo, _) := ll_eval (ld_z a) (ld_ln1 a) (ld_ln0 a) in (s, lo).

Lemma rd_u_range_d hb : 0 <= rd_u hb < 2 ^ 64.
Proof. unfold rd_u. apply Z.mod_pos_bound. lia. Qed.

Lemma fadd_zero_of_int E : (Z.abs E < 2 ^ 53) -> fadd normal_zero (of_int E) = of_int E.
Proof.
  intros H. destruct (Z.eq_dec E 0) as [-> | Nz]; [vm_compute; reflexivity |].
  destruct (of_int_ok E H) as [F V].
  assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0%R) by reflexivity.
  assert (Nzr : B (of_int E) <> 0%R) by (rewrite V; apply not_0_IZR; exact Nz).
  assert (Bd : bnd (2 ^ 53 - 1) 0 (B normal_zero + B (of_int E))).
  { unfold bnd. rewrite Zv, V, Rplus_0_l. change (bpow radix2 0) with 1%R. rewrite Rmult_1_r.
    rewrite <- abs_IZR. assert (Q : (Z.abs E <= 2 ^ 53 - 1)%Z) by lia.
    exact (IZR_le _ _ Q). }
  destruct (fadd_ok (2 ^ 53 - 1) 0 normal_zero (of_int E) Fz F ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Bd) as [Fs Bs].
  symmetry. apply f64_ext; [|exact Nzr].
  rewrite Bs, Zv, Rplus_0_l. symmetry. exact (round_generic radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) _ (B_fmt (of_int E))).
Qed.

Section Fields.
Variable a : vec.
Variable i : nat.
Local Notation hb := (bits_of_b64 (a i)).

Lemma ld_u_eq : ld_u a i = rd_u hb.
Proof. reflexivity. Qed.

Lemma ld_ix_eq : ld_ix a i = Z.of_nat (rd_i hb).
Proof.
  unfold ld_ix, vand_u, vshr_u, usplat. rewrite ld_u_eq. unfold rd_i. rewrite Z2Nat.id; [reflexivity | ].
  apply Z.land_nonneg. right. lia.
Qed.

Lemma ld_gather {A} (t : nat -> A) : l1_gather t (ld_ix a) i = t (rd_i hb).
Proof. unfold l1_gather. rewrite ld_ix_eq, Nat2Z.id. reflexivity. Qed.

Lemma ld_rs_ok : (rd_i hb < 512)%nat -> ld_rs a i = rd_rs hb.
Proof.
  intros N. unfold ld_rs, vto_float, vsub_u, vto_bits, vand_u, usplat.
  rewrite ld_gather, ld_u_eq. unfold rd_rs.
  destruct (ll_entry _ N) as [_ [_ [R _]]]. cbv zeta in R.
  unfold st_r. rewrite (bits_roundtrip _ R). f_equal.
  change two64 with (2 ^ 64). rewrite ll_not_fraction_eq.
  rewrite (l1_rs_eq (rd_u hb) _ (rd_u_range_d hb)). unfold rd_e. reflexivity.
Qed.

Lemma ld_hh_eq : ld_hh a i = rd_hh hb.
Proof.
  unfold ld_hh, vto_float, vand_u, usplat, rd_hh, ld_hb, vto_bits. rewrite ll_not_1023_eq.
  rewrite (land_lnot_1023 _ (bits_range _)). reflexivity.
Qed.

Lemma ld_z_ok : (rd_i hb < 512)%nat -> ld_z a i = rd_z (a i).
Proof.
  intros N. unfold ld_z, vadd, vsub, vmul, vsplat. rewrite ld_rs_ok by exact N. rewrite ld_hh_eq. reflexivity.
Qed.
End Fields.

Local Opaque fadd fsub fmul.
Open Scope R_scope.

Lemma direct_lane a i : finite (a i) -> 37 <= B (a i) <= bpow radix2 45 ->
  (fst (direct_parts a) i, snd (direct_parts a) i) =
  let '(h, l, _) := ln_parts (rd_e (bits_of_b64 (a i))) (a i) in (h, l).
Proof.
  intros Fa X.
  assert (Dom : bpow radix2 (-53) <= B (a i) <= bpow radix2 1020).
  { split; [bpow_num_all; lra | apply Rle_trans with (bpow radix2 45); [lra | apply bpow_le; lia]]. }
  pose proof (reduce_ok (a i) Fa Dom) as RD. cbv zeta in RD.
  destruct RD as (Er & Hi & _).
  assert (Ez : ld_z a i = rd_z (a i)) by (apply ld_z_ok; exact Hi).
  assert (Ere : ld_re a i = of_int (rd_e (bits_of_b64 (a i)))).
  { unfold ld_re, ld_hb, vto_bits. apply fadd_zero_of_int. lia. }
  assert (E1 : ld_ln1 a i = fadd (fmul (of_int (rd_e (bits_of_b64 (a i)))) st_l1) (st_th (rd_i (bits_of_b64 (a i))))).
  { unfold ld_ln1, vadd, vmul, vsplat. rewrite Ere, ld_gather. reflexivity. }
  assert (E0 : ld_ln0 a i = fadd (fmul (of_int (rd_e (bits_of_b64 (a i)))) st_l0) (st_tl (rd_i (bits_of_b64 (a i))))).
  { unfold ld_ln0, vadd, vmul, vsplat. rewrite Ere, ld_gather. reflexivity. }
  pose proof (ll_eval_lane (ld_z a) (ld_ln1 a) (ld_ln0 a) i) as EL.
  rewrite ln_parts_core. unfold direct_parts.
  destruct (ll_eval (ld_z a) (ld_ln1 a) (ld_ln0 a)) as [[s lo] eps] eqn:ED.
  rewrite Ez, E1, E0 in EL. rewrite <- EL. reflexivity.
Qed.

(** * The moderate candidate *)

Section Moderate.
Variable fma : bool.
Variable a : vec.

Definition lm_r : vec := vdiv (vsplat one) a.
Definition lm_u : vec := vmul lm_r lm_r.
Definition hstep (u : vec) (c : f64) (p : vec) : vec := vadd (vsplat c) (vmul u p).
Definition lm_p : vec :=
  let u := lm_u in
  hstep u normal_log_tail_c0 (hstep u normal_log_tail_c1 (hstep u normal_log_tail_c2 (hstep u normal_log_tail_c3
    (hstep u normal_log_tail_c4 (hstep u normal_log_tail_c5 (hstep u normal_log_tail_c6 (vsplat normal_log_tail_c7))))))).
Definition lm_c : dwv := vtwo_sum (vsplat normal_ln_sqrt_2pi_hi) (vsplat normal_ln_sqrt_2pi_lo).
Definition lm_log : dwv := vtwo_sum (fst (direct_parts a)) (snd (direct_parts a)).
Definition lm_correction : dwv := vadd_f64 (vadd_dw lm_log lm_c) (vmul lm_u lm_p).
Definition lm_square : dwv := vtwo_prod fma a (vmul (vsplat neg_half) a).
Definition lm_regular : dwv := vadd_dw lm_square (vneg (fst lm_correction), vneg (snd lm_correction)).
End Moderate.

Open Scope R_scope.
Local Opaque fadd fsub fmul fdiv two_prod64 two_sum64 add64 add_f64_64.

Lemma half_big x : finite x -> bpow radix2 (-435) <= B x <= bpow radix2 45 ->
  finite (fmul neg_half x) /\ B (fmul neg_half x) = - B x / 2.
Proof.
  intros Fx X. destruct neg_half_ok as [Fc [C _]].
  assert (Cv : B neg_half = -/2) by (rewrite C; change (-1 * /2 = -/2); ring).
  assert (Xp : 0 < B x) by (pose proof (bpow_gt_0 radix2 (-435)); lra).
  assert (Grid : on_grid (-487) (B x)).
  { change (-487)%Z with (-435-52)%Z.
    apply (grid_fmt_bound (FLT_exp emin prec) (-435)); [unfold FLT_exp, prec; lia | apply B_fmt | right; rewrite Rabs_pos_eq; lra]. }
  destruct (fmul_exact neg_half x Fc Fx) as [Fhalf Half].
  - rewrite Cv; replace (-/2 * B x) with (-(B x * bpow radix2 (-1))) by (change (bpow radix2 (-1)) with (/2); ring).
    apply generic_format_opp; apply (scaled_fmt_grid _ (-487)); [apply B_fmt | exact Grid | lia].
  - rewrite Cv, Rabs_mult, Rabs_Ropp, (Rabs_pos_eq (/2)), (Rabs_pos_eq (B x)) by lra.
    eapply Rle_lt_trans; [| apply (bpow_lt radix2 45 1024); lia].
    bpow_num_all; lra.
  - split; [exact Fhalf | rewrite Half, Cv; field].
Qed.

Lemma square_lane fma a i : finite (a i) -> bpow radix2 (-435) <= B (a i) <= bpow radix2 45 ->
  dw_at (lm_square fma a) i = normal_log_tail_square64 (a i).
Proof.
  intros F X. destruct (half_big (a i) F X) as [Fh Hv].
  assert (Xp : 0 < B (a i)) by (pose proof (bpow_gt_0 radix2 (-435)); lra).
  assert (Dom : in_two_prod_domain (B (a i)) (B (fmul neg_half (a i)))).
  { right. rewrite Hv, Rabs_mult, (Rabs_pos_eq (B (a i))) by lra. rewrite Rabs_left by lra.
    apply Rle_trans with (bpow radix2 (-871)); [apply bpow_le; lia |].
    replace (bpow radix2 (-871)) with (bpow radix2 (-435) * bpow radix2 (-435) / 2) by (bpow_num; field).
    pose proof (bpow_gt_0 radix2 (-435)). nra. }
  pose proof (vtwo_prod_snd fma 45 44 a (vmul (vsplat neg_half) a) i F Fh
    ltac:(rewrite Rabs_pos_eq; lra)
    ltac:(change (B ((vmul (vsplat neg_half) a) i)) with (B (fmul neg_half (a i)));
          rewrite Hv, Rabs_left by lra; bpow_num_all; lra)
    ltac:(lia) ltac:(lia) ltac:(lia) Dom) as SP.
  change (vmul (vsplat neg_half) a i) with (fmul neg_half (a i)) in SP.
  unfold dw_at, lm_square. rewrite SP. unfold normal_log_tail_square64.
  pose proof (two_prod64_fst (a i) (fmul neg_half (a i))) as PF.
  destruct (two_prod64 (a i) (fmul neg_half (a i))) as [p q]. cbn [fst snd] in PF |- *.
  f_equal; try reflexivity; symmetry; exact PF.
Qed.

Lemma correction_lane a i : finite (a i) -> 37 <= B (a i) <= bpow radix2 45 ->
  dw_at (lm_correction a) i = normal_log_tail_correction64 (a i).
Proof.
  intros F X.
  pose proof (direct_lane a i F X) as DL.
  unfold normal_log_tail_correction64, normal_log_tail_base64, normal_log_reciprocal64, normal_log_reciprocal_parts64,
    normal_log_tail_constant64.
  destruct (ln_parts (rd_e (bits_of_b64 (a i))) (a i)) as [[h l] e] eqn:LP.
  cbv beta iota zeta.
  unfold dw_at, lm_correction.
  pose proof (vadd_f64_lane (vadd_dw (lm_log a) lm_c) (vmul (lm_u a) (lm_p a)) i) as AF. rewrite AF.
  pose proof (vadd_dw_lane (lm_log a) lm_c i) as AD.
  pose proof (f_equal fst AD) as AD1. pose proof (f_equal snd AD) as AD2. cbn [fst snd] in AD1, AD2. rewrite AD1, AD2.
  pose proof (vtwo_sum_lane (fst (direct_parts a)) (snd (direct_parts a)) i) as TS.
  assert (LogI : (fst (lm_log a) i, snd (lm_log a) i) = two_sum64 h l).
  { unfold lm_log. assert (D1 : fst (direct_parts a) i = h) by exact (f_equal fst DL).
    assert (D2 : snd (direct_parts a) i = l) by exact (f_equal snd DL).
    rewrite TS, D1, D2. reflexivity. }
  pose proof (vtwo_sum_lane (vsplat normal_ln_sqrt_2pi_hi) (vsplat normal_ln_sqrt_2pi_lo) i) as TC.
  assert (ConstI : (fst lm_c i, snd lm_c i) = two_sum64 normal_ln_sqrt_2pi_hi normal_ln_sqrt_2pi_lo) by exact TC.
  destruct (two_sum64 h l) as [lh ll].
  assert (L1 : fst (lm_log a) i = lh) by exact (f_equal fst LogI).
  assert (L2 : snd (lm_log a) i = ll) by exact (f_equal snd LogI).
  destruct (two_sum64 normal_ln_sqrt_2pi_hi normal_ln_sqrt_2pi_lo) as [ch cl].
  assert (C1 : fst lm_c i = ch) by exact (f_equal fst ConstI).
  assert (C2 : snd lm_c i = cl) by exact (f_equal snd ConstI).
  rewrite L1, L2, C1, C2.
  reflexivity.
Qed.

Theorem moderate_lane fma a i : finite (a i) -> 37 <= B (a i) <= bpow radix2 45 ->
  dw_at (lm_regular fma a) i = normal_log_tail_moderate64 (a i).
Proof.
  intros F X.
  assert (Xs : bpow radix2 (-435) <= B (a i) <= bpow radix2 45) by (split; [bpow_num_all; lra | exact (proj2 X)]).
  pose proof (square_lane fma a i F Xs) as Sq. pose proof (correction_lane a i F X) as Cr.
  unfold normal_log_tail_moderate64.
  destruct (normal_log_tail_square64 (a i)) as [sa sb].
  destruct (normal_log_tail_correction64 (a i)) as [cc cd].
  assert (S1 : fst (lm_square fma a) i = sa) by exact (f_equal fst Sq).
  assert (S2 : snd (lm_square fma a) i = sb) by exact (f_equal snd Sq).
  assert (C1 : fst (lm_correction a) i = cc) by exact (f_equal fst Cr).
  assert (C2 : snd (lm_correction a) i = cd) by exact (f_equal snd Cr).
  unfold dw_at, lm_regular.
  refine (eq_trans (vadd_dw_lane (lm_square fma a) (vneg (fst (lm_correction a)), vneg (snd (lm_correction a))) i) _).
  change (fst (vneg (fst (lm_correction a)), vneg (snd (lm_correction a))) i) with (fneg (fst (lm_correction a) i)).
  change (snd (vneg (fst (lm_correction a)), vneg (snd (lm_correction a))) i) with (fneg (snd (lm_correction a) i)).
  rewrite S1, S2, C1, C2. unfold sub64. reflexivity.
Qed.

(** * The second stage: the moderate or the huge candidate and its relative test *)

Section Second.
Variable fma : bool.
Variable a : vec.

Definition ls_huge : vmask := vle (vsplat (erfcx_pow2 45)) a.
Definition ls_r : vec := vmul (vselect ls_huge a (vsplat (erfcx_pow2 45))) (vsplat (erfcx_pow2 (-480))).
Definition ls_am : vec := vselect ls_huge (vsplat thirty_eight) a.
Definition ls_y : dwv := vsel_dw ls_huge (lm_square fma ls_r) (lm_regular fma ls_am).
Definition ls_scale : vec := vselect ls_huge (vsplat (erfcx_pow2 480)) (vsplat one).
Definition ls_eps : vec := vselect ls_huge (vsplat erfcx_eps) (vsplat (erfcx_pow2 (-68))).
Definition ls_acc (i : nat) : bool := lane_relative (fst ls_y i) (snd ls_y i) (ls_eps i).
Definition ls_val : vec := vmul (vmul (fst ls_y) ls_scale) ls_scale.

End Second.

Definition normal_log_second64 x : option f64 :=
  if normal_lt x (erfcx_pow2 45) then normal_log_tail_moderate_decide64 x else normal_log_tail_huge_decide64 x.

Lemma fmul_one_id h : finite h -> bpow radix2 (-900) <= Rabs (B h) -> Rabs (B h) <= bpow radix2 1000 -> fmul h one = h.
Proof.
  intros F Lo Hi. destruct one_ok as [F1 B1].
  assert (Nz : B h <> 0).
  { intro Z. rewrite Z, Rabs_R0 in Lo. pose proof (bpow_gt_0 radix2 (-900)). lra. }
  destruct (fmul_exact h one F F1 ltac:(rewrite B1, Rmult_1_r; apply B_fmt)
    ltac:(rewrite B1, Rmult_1_r; apply Rle_lt_trans with (bpow radix2 1000); [exact Hi | apply bpow_lt; lia])) as [Fm Bm].
  apply f64_ext; [rewrite Bm, B1; ring | rewrite Bm, B1; rewrite Rmult_1_r; exact Nz].
Qed.

Lemma decide_pair h l e : finite h -> bpow radix2 (-900) <= Rabs (B h) <= bpow radix2 1000 ->
  (lane_relative h l e = true <-> decide_with h l e <> None) /\ (forall v, decide_with h l e = Some v -> v = h).
Proof.
  intros F [Lo Hi]. split.
  - assert (Lt : Rabs (B h) < bpow radix2 1024) by (apply Rle_lt_trans with (bpow radix2 1000); [exact Hi | apply bpow_lt; lia]).
    rewrite (lane_relative_eq h l e F Lo Lt).
    destruct (decide_with h l e); split; intros H; try discriminate; try congruence; reflexivity.
  - exact (decide_with_hi h l e).
Qed.

Local Opaque vtwo_prod.

Theorem second_lane fma a i : finite (a i) -> 37 <= B (a i) -> B (a i) < B normal_log_overflow ->
  (ls_acc fma a i = true <-> normal_log_second64 (a i) <> None) /\
  (forall v, normal_log_second64 (a i) = Some v -> ls_acc fma a i = true /\ ls_val fma a i = v).
Proof.
  intros F X0 X1.
  destruct (erfcx_pow2_ok 45 ltac:(lia)) as [F45 B45].
  pose proof (fle_iff (erfcx_pow2 45) (a i) F45 F) as Hu. rewrite B45 in Hu.
  assert (Hh : ls_huge a i = fle (erfcx_pow2 45) (a i)) by reflexivity.
  destruct (normal_lt_true (a i) (erfcx_pow2 45) F F45) as [LT1 LT2]. rewrite B45 in LT1, LT2.
  destruct (normal_lt_false (a i) (erfcx_pow2 45) F F45) as [LF1 LF2]. rewrite B45 in LF1, LF2.
  unfold normal_log_second64.
  assert (Qd : fle (erfcx_pow2 45) (a i) = true \/ fle (erfcx_pow2 45) (a i) = false) by (destruct (fle (erfcx_pow2 45) (a i)); [left | right]; reflexivity).
  destruct Qd as [Q | Q].
  - (* the huge candidate *)
    assert (Big : bpow radix2 45 <= B (a i)) by exact (proj1 Hu Q).
    assert (Nl : normal_lt (a i) (erfcx_pow2 45) = false) by (apply LF2; exact Big).
    rewrite Nl.
    pose proof (normal_log_tail_huge_words (a i) F ltac:(split; assumption)) as W.
    pose proof (normal_log_tail_down_exact (a i) F ltac:(split; [exact Big | destruct normal_log_overflow_ok as [_ Co]; rewrite Co in X1; bpow_num_all; lra])) as [Fr [Rv Rg]].
    assert (Ri : ls_r a i = normal_log_tail_down64 (a i)).
    { unfold ls_r, vmul, vselect, vsplat. rewrite Hh, Q. reflexivity. }
    assert (Sq : dw_at (lm_square fma (ls_r a)) i = normal_log_tail_huge64 (a i)).
    { unfold normal_log_tail_huge64. rewrite <- Ri. apply square_lane.
      - rewrite Ri. exact Fr.
      - rewrite Ri. split; [exact (proj1 Rg) | apply Rle_trans with (bpow radix2 33); [exact (proj2 Rg) | apply bpow_le; lia]]. }
    unfold normal_log_tail_huge_decide64.
    destruct (normal_log_tail_huge64 (a i)) as [h l] eqn:HG.
    destruct W as (Fh & Fl & Nm & Hr & Er).
    assert (Y1 : fst (ls_y fma a) i = h).
    { unfold ls_y, vsel_dw. cbn [fst]. unfold vselect. rewrite Hh, Q. exact (f_equal fst Sq). }
    assert (Y2 : snd (ls_y fma a) i = l).
    { unfold ls_y, vsel_dw. cbn [snd]. unfold vselect. rewrite Hh, Q. exact (f_equal snd Sq). }
    assert (Ep : ls_eps a i = erfcx_eps) by (unfold ls_eps, vselect, vsplat; rewrite Hh, Q; reflexivity).
    assert (Sc : ls_scale a i = erfcx_pow2 480) by (unfold ls_scale, vselect, vsplat; rewrite Hh, Q; reflexivity).
    unfold ls_acc, ls_val. rewrite Y1, Y2, Ep.
    destruct (decide_pair h l erfcx_eps Fh Hr) as [DA DB].
    unfold erfcx_decide64.
    split.
    + rewrite DA. destruct (decide_with h l erfcx_eps); split; intros H; try discriminate; try congruence.
    + intros v. destruct (decide_with h l erfcx_eps) as [r|] eqn:De; [|discriminate].
      intros Ev. injection Ev as <-. pose proof (DB r eq_refl) as ->.
      split; [apply DA; discriminate |].
      unfold vmul. rewrite Y1, Sc. reflexivity.
  - (* the moderate candidate *)
    assert (Small : B (a i) < bpow radix2 45).
    { destruct (Rlt_le_dec (B (a i)) (bpow radix2 45)) as [L | G]; [exact L | exfalso; assert (fle (erfcx_pow2 45) (a i) = true) by (apply (proj2 Hu); exact G); congruence]. }
    assert (Nl : normal_lt (a i) (erfcx_pow2 45) = true) by (apply LT2; exact Small).
    rewrite Nl.
    pose proof (normal_log_tail_moderate_words (a i) F ltac:(split; [exact X0 | left; exact Small])) as W.
    pose proof (moderate_lane fma (ls_am a) i) as ML.
    assert (Ai : ls_am a i = a i) by (unfold ls_am, vselect; rewrite Hh, Q; reflexivity).
    assert (Mo : dw_at (lm_regular fma (ls_am a)) i = normal_log_tail_moderate64 (a i)).
    { rewrite Ai in ML. exact (ML F (conj X0 (Rlt_le _ _ Small))). }
    unfold normal_log_tail_moderate_decide64.
    destruct (normal_log_tail_moderate64 (a i)) as [h l] eqn:MG.
    destruct W as (Fh & Fl & Nm & Hr & Er).
    assert (Y1 : fst (ls_y fma a) i = h).
    { unfold ls_y, vsel_dw. cbn [fst]. unfold vselect. rewrite Hh, Q. exact (f_equal fst Mo). }
    assert (Y2 : snd (ls_y fma a) i = l).
    { unfold ls_y, vsel_dw. cbn [snd]. unfold vselect. rewrite Hh, Q. exact (f_equal snd Mo). }
    assert (Ep : ls_eps a i = erfcx_pow2 (-68)) by (unfold ls_eps, vselect, vsplat; rewrite Hh, Q; reflexivity).
    assert (Sc : ls_scale a i = one) by (unfold ls_scale, vselect, vsplat; rewrite Hh, Q; reflexivity).
    unfold ls_acc, ls_val. rewrite Y1, Y2, Ep.
    assert (Dm : bpow radix2 (-900) <= Rabs (B h) <= bpow radix2 1000).
    { split; [apply Rle_trans with 512; [bpow_num_all; lra | exact (proj1 Hr)] |
              apply Rle_trans with (bpow radix2 90); [exact (proj2 Hr) | apply bpow_le; lia]]. }
    destruct (decide_pair h l (erfcx_pow2 (-68)) Fh Dm) as [DA DB].
    split.
    + rewrite DA. destruct (decide_with h l (erfcx_pow2 (-68))); split; intros H; try discriminate; try congruence.
    + intros v. destruct (decide_with h l (erfcx_pow2 (-68))) as [r|] eqn:De; [|discriminate].
      intros Ev. injection Ev as <-. pose proof (DB r eq_refl) as ->.
      split; [apply DA; discriminate |].
      unfold vmul. rewrite Y1, Sc.
      rewrite (fmul_one_id h Fh (proj1 Dm) (proj2 Dm)), (fmul_one_id h Fh (proj1 Dm) (proj2 Dm)). reflexivity.
Qed.

(** * The first stage: the certified table correction and the exact half-square *)

Definition lf_row (n : nat) : list f64 :=
  match n with
  | 0%nat => [log_table_00_c0; log_table_00_c1; log_table_00_c2; log_table_00_c3; log_table_00_c4; log_table_00_c5; log_table_00_c6; log_table_00_c7]
  | 1%nat => [log_table_01_c0; log_table_01_c1; log_table_01_c2; log_table_01_c3; log_table_01_c4; log_table_01_c5; log_table_01_c6; log_table_01_c7]
  | 2%nat => [log_table_02_c0; log_table_02_c1; log_table_02_c2; log_table_02_c3; log_table_02_c4; log_table_02_c5; log_table_02_c6; log_table_02_c7]
  | 3%nat => [log_table_03_c0; log_table_03_c1; log_table_03_c2; log_table_03_c3; log_table_03_c4; log_table_03_c5; log_table_03_c6; log_table_03_c7]
  | 4%nat => [log_table_04_c0; log_table_04_c1; log_table_04_c2; log_table_04_c3; log_table_04_c4; log_table_04_c5; log_table_04_c6; log_table_04_c7]
  | 5%nat => [log_table_05_c0; log_table_05_c1; log_table_05_c2; log_table_05_c3; log_table_05_c4; log_table_05_c5; log_table_05_c6; log_table_05_c7]
  | 6%nat => [log_table_06_c0; log_table_06_c1; log_table_06_c2; log_table_06_c3; log_table_06_c4; log_table_06_c5; log_table_06_c6; log_table_06_c7]
  | 7%nat => [log_table_07_c0; log_table_07_c1; log_table_07_c2; log_table_07_c3; log_table_07_c4; log_table_07_c5; log_table_07_c6; log_table_07_c7]
  | 8%nat => [log_table_08_c0; log_table_08_c1; log_table_08_c2; log_table_08_c3; log_table_08_c4; log_table_08_c5; log_table_08_c6; log_table_08_c7]
  | 9%nat => [log_table_09_c0; log_table_09_c1; log_table_09_c2; log_table_09_c3; log_table_09_c4; log_table_09_c5; log_table_09_c6; log_table_09_c7]
  | 10%nat => [log_table_10_c0; log_table_10_c1; log_table_10_c2; log_table_10_c3; log_table_10_c4; log_table_10_c5; log_table_10_c6; log_table_10_c7]
  | 11%nat => [log_table_11_c0; log_table_11_c1; log_table_11_c2; log_table_11_c3; log_table_11_c4; log_table_11_c5; log_table_11_c6; log_table_11_c7]
  | 12%nat => [log_table_12_c0; log_table_12_c1; log_table_12_c2; log_table_12_c3; log_table_12_c4; log_table_12_c5; log_table_12_c6; log_table_12_c7]
  | 13%nat => [log_table_13_c0; log_table_13_c1; log_table_13_c2; log_table_13_c3; log_table_13_c4; log_table_13_c5; log_table_13_c6; log_table_13_c7]
  | 14%nat => [log_table_14_c0; log_table_14_c1; log_table_14_c2; log_table_14_c3; log_table_14_c4; log_table_14_c5; log_table_14_c6; log_table_14_c7]
  | 15%nat => [log_table_15_c0; log_table_15_c1; log_table_15_c2; log_table_15_c3; log_table_15_c4; log_table_15_c5; log_table_15_c6; log_table_15_c7]
  | 16%nat => [log_table_16_c0; log_table_16_c1; log_table_16_c2; log_table_16_c3; log_table_16_c4; log_table_16_c5; log_table_16_c6; log_table_16_c7]
  | 17%nat => [log_table_17_c0; log_table_17_c1; log_table_17_c2; log_table_17_c3; log_table_17_c4; log_table_17_c5; log_table_17_c6; log_table_17_c7]
  | 18%nat => [log_table_18_c0; log_table_18_c1; log_table_18_c2; log_table_18_c3; log_table_18_c4; log_table_18_c5; log_table_18_c6; log_table_18_c7]
  | 19%nat => [log_table_19_c0; log_table_19_c1; log_table_19_c2; log_table_19_c3; log_table_19_c4; log_table_19_c5; log_table_19_c6; log_table_19_c7]
  | 20%nat => [log_table_20_c0; log_table_20_c1; log_table_20_c2; log_table_20_c3; log_table_20_c4; log_table_20_c5; log_table_20_c6; log_table_20_c7]
  | 21%nat => [log_table_21_c0; log_table_21_c1; log_table_21_c2; log_table_21_c3; log_table_21_c4; log_table_21_c5; log_table_21_c6; log_table_21_c7]
  | 22%nat => [log_table_22_c0; log_table_22_c1; log_table_22_c2; log_table_22_c3; log_table_22_c4; log_table_22_c5; log_table_22_c6; log_table_22_c7]
  | 23%nat => [log_table_23_c0; log_table_23_c1; log_table_23_c2; log_table_23_c3; log_table_23_c4; log_table_23_c5; log_table_23_c6; log_table_23_c7]
  | 24%nat => [log_table_24_c0; log_table_24_c1; log_table_24_c2; log_table_24_c3; log_table_24_c4; log_table_24_c5; log_table_24_c6; log_table_24_c7]
  | 25%nat => [log_table_25_c0; log_table_25_c1; log_table_25_c2; log_table_25_c3; log_table_25_c4; log_table_25_c5; log_table_25_c6; log_table_25_c7]
  | 26%nat => [log_table_26_c0; log_table_26_c1; log_table_26_c2; log_table_26_c3; log_table_26_c4; log_table_26_c5; log_table_26_c6; log_table_26_c7]
  | _ => nil
  end.
Definition lf_coef (n j : nat) : f64 := nth j (lf_row n) normal_zero.

Lemma lf_horner_row n d : (n < 27)%nat ->
  log_table_horner64 d (lf_coef n 0) (lf_coef n 1) (lf_coef n 2) (lf_coef n 3) (lf_coef n 4) (lf_coef n 5) (lf_coef n 6) (lf_coef n 7)
  = normal_log_table_row64 (Z.of_nat n) d.
Proof.
  intros H. do 27 (destruct n as [|n]; [reflexivity |]). lia.
Qed.

Section First.
Variable fma : bool.
Variable a : vec.

Definition lf_idxz (i : nat) : Z := Z.land (Z.shiftr (bits_of_b64 (a i)) 47) 31.
Definition lf_idx (i : nat) : nat := (Z.to_nat (lf_idxz i) - 5)%nat.
Definition lf_center : vec := fun i =>
  b64_of_bits (Z.lor (Z.land (bits_of_b64 (a i)) (Z.lnot (2 ^ 47 - 1))) (2 ^ 46)).
Definition lf_d : vec := vsub a lf_center.
Definition lf_col (j : nat) : vec := fun i => lf_coef (lf_idx i) j.
Definition lf_step (c : vec) (acc : vec) : vec := vadd c (vmul lf_d acc).
Definition lf_c : vec :=
  lf_step (lf_col 0) (lf_step (lf_col 1) (lf_step (lf_col 2) (lf_step (lf_col 3)
    (lf_step (lf_col 4) (lf_step (lf_col 5) (lf_step (lf_col 6) (lf_col 7))))))).
Definition lf_ft : dwv := vfast_two_sum (fst (lm_square fma a)) (vneg lf_c).
Definition lf_hl : dwv := (fst lf_ft, vadd (snd lf_ft) (snd (lm_square fma a))).

End First.

Lemma lf_c_lane a i : finite (a i) -> 37 <= B (a i) < 64 -> lf_c a i = normal_log_table_correction64 (a i).
Proof.
  intros F X.
  pose proof (normal_log_table_reduce_ieee (a i) F X) as TR.
  unfold normal_log_table_correction64.
  destruct (table_binade64 (a i)) as [[[ti c] d] e] eqn:TB.
  destruct TR as (E5 & Ti & _).
  assert (TBd : table_binade64 (a i) = ((49 + 32 * (Z.shiftr (bits_of_b64 (a i)) 52 - 1023) + lf_idxz a i)%Z,
    lf_center a i, lf_d a i, (Z.shiftr (bits_of_b64 (a i)) 52 - 1023)%Z)) by reflexivity.
  rewrite TBd in TB.
  assert (Ti' : ti = (49 + 32 * (Z.shiftr (bits_of_b64 (a i)) 52 - 1023) + lf_idxz a i)%Z) by exact (eq_sym (f_equal (fun t => fst (fst (fst t))) TB)).
  assert (Dd : d = lf_d a i) by exact (eq_sym (f_equal (fun t => snd (fst t)) TB)).
  assert (Ee : e = (Z.shiftr (bits_of_b64 (a i)) 52 - 1023)%Z) by exact (eq_sym (f_equal snd TB)).
  rewrite Ee in E5.
  assert (Hi : lf_idx a i = Z.to_nat (ti - 214)).
  { unfold lf_idx. rewrite Ti', E5. lia. }
  assert (Hn : (Z.to_nat (ti - 214) < 27)%nat) by lia.
  replace (ti - 214)%Z with (Z.of_nat (Z.to_nat (ti - 214))) by (rewrite Z2Nat.id; lia).
  rewrite <- (lf_horner_row (Z.to_nat (ti - 214)) d Hn).
  unfold lf_c, lf_step, lf_col, vadd, vmul, log_table_horner64.
  rewrite Hi, Dd. reflexivity.
Qed.

Theorem first_lane fma a i : finite (a i) -> 37 <= B (a i) < 64 ->
  dw_at (lf_hl fma a) i = normal_log_first64 (a i).
Proof.
  intros F X.
  assert (Xs : bpow radix2 (-435) <= B (a i) <= bpow radix2 45) by (split; [bpow_num_all; lra | apply Rle_trans with 64; [lra | bpow_num_all; lra]]).
  pose proof (square_lane fma a i F Xs) as Sq. pose proof (lf_c_lane a i F X) as Cc.
  unfold normal_log_first64.
  destruct (normal_log_tail_square64 (a i)) as [sa sb].
  assert (S1 : fst (lm_square fma a) i = sa) by exact (f_equal fst Sq).
  assert (S2 : snd (lm_square fma a) i = sb) by exact (f_equal snd Sq).
  rewrite <- Cc.
  pose proof (vfast_two_sum_lane (fst (lm_square fma a)) (vneg (lf_c a)) i) as FT.
  destruct (fast_two_sum64 sa (fneg (lf_c a i))) as [y e] eqn:FS.
  assert (F1 : fst (lf_ft fma a) i = y).
  { unfold lf_ft. refine (eq_trans (f_equal fst FT) _). rewrite S1, (eq_refl : vneg (lf_c a) i = fneg (lf_c a i)).
    exact (f_equal fst FS). }
  assert (F2 : snd (lf_ft fma a) i = e).
  { unfold lf_ft. refine (eq_trans (f_equal snd FT) _). rewrite S1. exact (f_equal snd FS). }
  unfold dw_at, lf_hl. cbn [fst snd].
  unfold vadd. rewrite F2, S2. f_equal. exact F1.
Qed.

(** * The far tail: the first stage where it decides, else the second *)

Section Decide.
Variable fma : bool.
Variable a : vec.

Definition ld_elig : vmask := vlt a (vsplat (erfcx_pow2 6)).
Definition ld_g : vec := vsplat normal_log_first_guard.
Definition ld_first : vmask := fun i =>
  (ld_elig i && ll_decided (fst (lf_hl fma a)) (snd (lf_hl fma a)) ld_g i)%bool.
Definition ld_out : vec := fun i =>
  if ld_first i then ll_lb (fst (lf_hl fma a)) (snd (lf_hl fma a)) ld_g i else ls_val fma a i.
Definition ld_acc (i : nat) : bool := (ld_first i || ls_acc fma a i)%bool.

End Decide.

Definition normal_log_far64 x : option f64 :=
  if normal_lt x (erfcx_pow2 45) then normal_log_tail_stages64 x else normal_log_tail_huge_decide64 x.

Theorem decide_lane fma a i : finite (a i) -> 37 <= B (a i) -> B (a i) < B normal_log_overflow ->
  (ld_acc fma a i = true <-> normal_log_far64 (a i) <> None) /\
  (forall v, normal_log_far64 (a i) = Some v -> ld_acc fma a i = true /\ ld_out fma a i = v).
Proof.
  intros F X0 X1.
  destruct (second_lane fma a i F X0 X1) as [SA SV].
  destruct (erfcx_pow2_ok 45 ltac:(lia)) as [F45 B45]. destruct (erfcx_pow2_ok 6 ltac:(lia)) as [F6 B6].
  unfold normal_log_second64 in SA, SV. unfold normal_log_far64.
  destruct (normal_lt (a i) (erfcx_pow2 45)) eqn:L45.
  - (* below 2^45 *)
    destruct (normal_lt_true (a i) (erfcx_pow2 45) F F45) as [LT1 _]. rewrite B45 in LT1.
    pose proof (LT1 L45) as Small.
    unfold normal_log_tail_stages64.
    destruct (normal_lt (a i) (erfcx_pow2 6)) eqn:L6.
    + destruct (normal_lt_true (a i) (erfcx_pow2 6) F F6) as [LT6 _]. rewrite B6 in LT6.
      pose proof (LT6 L6) as Lt64. change (bpow radix2 6) with 64 in Lt64.
      assert (El : ld_elig a i = true).
      { unfold ld_elig, vlt, vsplat. exact L6. }
      pose proof (first_lane fma a i F (conj X0 Lt64)) as FL.
      unfold normal_log_first_decide64.
      destruct (normal_log_first64 (a i)) as [h l] eqn:F64.
      assert (H1 : fst (lf_hl fma a) i = h) by exact (f_equal fst FL).
      assert (H2 : snd (lf_hl fma a) i = l) by exact (f_equal snd FL).
      pose proof (ll_decide_ok (fst (lf_hl fma a)) (snd (lf_hl fma a)) (ld_g) i) as DO.
      assert (G : ld_g i = normal_log_first_guard) by reflexivity.
      rewrite H1, H2, G in DO.
      destruct (Ln1pTest.decide h l normal_log_first_guard) as [v0|] eqn:De.
      * assert (Dd : ll_decided (fst (lf_hl fma a)) (snd (lf_hl fma a)) ld_g i = true /\
                     ll_lb (fst (lf_hl fma a)) (snd (lf_hl fma a)) ld_g i = v0) by (apply DO; reflexivity).
        destruct Dd as [D1 D2].
        assert (Fi : ld_first fma a i = true) by (unfold ld_first; rewrite El, D1; reflexivity).
        split.
        -- split; [intros _ H; discriminate | intros _; unfold ld_acc; rewrite Fi; reflexivity].
        -- intros v Ev. injection Ev as <-. split; [unfold ld_acc; rewrite Fi; reflexivity |].
           unfold ld_out. rewrite Fi. exact D2.
      * assert (Fi : ld_first fma a i = false).
        { unfold ld_first. rewrite El. cbn [andb].
          destruct (ll_decided (fst (lf_hl fma a)) (snd (lf_hl fma a)) ld_g i) eqn:D1; [|reflexivity].
          exfalso. destruct (DO (ll_lb (fst (lf_hl fma a)) (snd (lf_hl fma a)) ld_g i)) as [DO1 _].
          pose proof (DO1 (conj eq_refl eq_refl)) as Q. discriminate Q. }
        unfold normal_log_tail_moderate_decide64 in *.
        split.
        -- unfold ld_acc. rewrite Fi. cbn [orb]. exact SA.
        -- intros v Ev. destruct (SV v Ev) as [A1 A2]. split; [unfold ld_acc; rewrite Fi; cbn [orb]; exact A1 |].
           unfold ld_out. rewrite Fi. exact A2.
    + assert (El : ld_elig a i = false) by (unfold ld_elig, vlt, vsplat; exact L6).
      assert (Fi : ld_first fma a i = false) by (unfold ld_first; rewrite El; reflexivity).
      split.
      * unfold ld_acc. rewrite Fi. cbn [orb]. exact SA.
      * intros v Ev. destruct (SV v Ev) as [A1 A2]. split; [unfold ld_acc; rewrite Fi; cbn [orb]; exact A1 |].
        unfold ld_out. rewrite Fi. exact A2.
  - (* at or above 2^45 *)
    destruct (normal_lt_false (a i) (erfcx_pow2 45) F F45) as [LF1 _]. rewrite B45 in LF1.
    pose proof (LF1 L45) as Big.
    assert (El : ld_elig a i = false).
    { unfold ld_elig, vlt, vsplat.
      destruct (flt (a i) (erfcx_pow2 6)) eqn:Q; [|reflexivity]. exfalso.
      pose proof (proj1 (flt_iff _ _ F F6) Q) as Lt. rewrite B6 in Lt. change (bpow radix2 6) with 64 in Lt.
      assert (64 <= bpow radix2 45) by (bpow_num_all; lra). lra. }
    assert (Fi : ld_first fma a i = false) by (unfold ld_first; rewrite El; reflexivity).
    split.
    + unfold ld_acc. rewrite Fi. cbn [orb]. exact SA.
    + intros v Ev. destruct (SV v Ev) as [A1 A2]. split; [unfold ld_acc; rewrite Fi; cbn [orb]; exact A1 |].
      unfold ld_out. rewrite Fi. exact A2.
Qed.
