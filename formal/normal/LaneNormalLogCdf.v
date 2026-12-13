(** The log-cdf's regular lane path (normal_distribution/lanes.rs, [candidate]
    for [LogCdf] and [regular]): the central, negative-outer and positive-outer
    candidates of each lane are the words of the scalar decisions
    [normal_log_central_decide64], [normal_log_negative_decide64] and
    [normal_log_positive_decide64], and a lane the interval test accepts holds
    the scalar entry's word. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingConstant RoundingTest
  LaneModel LaneInt LaneDw LaneTwoProd.
Require Import StageGappa ExpFast Ln1pCheck ErfcxDecision NormalComparisons NormalConstants NormalCentered NormalCenterCentral NormalCdfCentralFast NormalPublicModel
  NormalFastDispatch NormalFastDecision NormalLogDw NormalLogCentralFast NormalLogDecision
  LnFastValue LnFastTables LaneLn LaneLnFallback LaneLnTop LaneLn1p LaneLnStageB Ln1pScreen Ln1pStageB LaneNormalPdf LaneNormalCenter LaneNormalCentral LaneNormalOuter LaneNormalOuterLane LaneNormalRegular LaneNormalLogTail LaneNormalFiniteTail LaneNormalTail LaneNormalPdfTop LaneNormalCdfTop NormalLogOverflowConstants NormalTailThresholdConstants NormalLogTailStages NormalLogTailHuge NormalFiniteTail NormalLogFirst NormalLogNegativeFast NormalLogTailFactor NormalLogErfcx NormalErfcxFastScaled NormalGaussianKernel NormalLogPositiveFast NormalLogTailWords NormalTailFast NormalLogComplementFast NormalLogComplementMain NormalLogComplementTiny NormalLogComplementCorrection NormalOuterFast.
Open Scope R_scope.

(** The log of a double-word lane: the ln fallback's words plus [lo / hi]. *)
Definition lr_ln (fma : bool) (y : dwv) : dwv := vadd_f64 (ll_fb_ln fma (fst y)) (fun i => fdiv (snd y i) (fst y i)).

Definition lr_cdf_c (fma : bool) (x : vec) : dwv := vadd_f64 (rg_cen fma x) (vsplat c_half).

Local Opaque fadd fsub fmul fdiv two_sum64 add64 add_f64_64 b64_abs.

Lemma cdf_central_lane fma x i : finite (x i) -> bpow radix2 (-450) <= Rabs (B (x i)) <= /2 ->
  (fst (lr_cdf_c fma x) i, snd (lr_cdf_c fma x) i) = normal_cdf_central_fast64 (x i).
Proof.
  intros F Xd.
  assert (Cm : rg_central x i = true) by (apply (proj2 (central_iff _ F)); exact (proj2 Xd)).
  assert (Rx : rg_xc x i = x i) by (unfold rg_xc, vselect; rewrite Cm; reflexivity).
  assert (Fr : finite (rg_xc x i)) by (rewrite Rx; exact F).
  assert (Xr : bpow radix2 (-450) <= Rabs (B (rg_xc x i)) <= /2) by (rewrite Rx; exact Xd).
  pose proof (nc_center_lane fma (rg_xc x) i Fr Xr) as CL. rewrite Rx in CL.
  pose proof (vadd_f64_lane (rg_cen fma x) (vsplat c_half) i) as V.
  unfold lr_cdf_c. rewrite V. unfold normal_cdf_central_fast64.
  destruct (normal_center_central64 (x i)) as [a b] eqn:NC.
  change (rg_cen fma x) with (nc_center fma (rg_xc x)). unfold dw_at in CL.
  pose proof (f_equal fst CL) as C1. pose proof (f_equal snd CL) as C2. cbn [fst snd] in C1, C2.
  rewrite C1, C2. reflexivity.
Qed.

Lemma lr_ln_lane fma (y : dwv) i : finite (fst y i) -> 0 < B (fst y i) ->
  (fst (lr_ln fma y) i, snd (lr_ln fma y) i) = normal_log_dw64 (fst y i) (snd y i).
Proof.
  intros Fh Ph.
  pose proof (ll_fb_ln_ok fma (fst y) i Fh Ph) as LN.
  pose proof (vadd_f64_lane (ll_fb_ln fma (fst y)) (fun j => fdiv (snd y j) (fst y j)) i) as AF.
  unfold lr_ln. unfold normal_log_dw64.
  destruct (lf_ln_fast_value (fst y i)) as [lh ll] eqn:LV.
  assert (L1 : fst (ll_fb_ln fma (fst y)) i = lh) by exact (f_equal fst LN).
  assert (L2 : snd (ll_fb_ln fma (fst y)) i = ll) by exact (f_equal snd LN).
  pose proof (f_equal fst AF) as A1. pose proof (f_equal snd AF) as A2.
  assert (Q1 : fst (vadd_f64 (ll_fb_ln fma (fst y)) (fun j => fdiv (snd y j) (fst y j))) i
    = fst (add_f64_64 lh ll (fdiv (snd y i) (fst y i)))) by (refine (eq_trans A1 _); rewrite L1, L2; reflexivity).
  assert (Q2 : snd (vadd_f64 (ll_fb_ln fma (fst y)) (fun j => fdiv (snd y j) (fst y j))) i
    = snd (add_f64_64 lh ll (fdiv (snd y i) (fst y i)))) by (refine (eq_trans A2 _); rewrite L1, L2; reflexivity).
  destruct (add_f64_64 lh ll (fdiv (snd y i) (fst y i))) as [p q].
  f_equal; [exact Q1 | exact Q2].
Qed.

Lemma central_log_lane fma x i : finite (x i) -> bpow radix2 (-450) <= Rabs (B (x i)) <= /2 ->
  (fst (lr_ln fma (lr_cdf_c fma x)) i, snd (lr_ln fma (lr_cdf_c fma x)) i) = normal_log_central_fast64 (x i).
Proof.
  intros F Xd.
  pose proof (cdf_central_lane fma x i F Xd) as CL.
  pose proof (normal_cdf_central_fast_ieee (x i) F Xd) as Fast.
  unfold normal_log_central_fast64.
  destruct (normal_cdf_central_fast64 (x i)) as [h l] eqn:CF.
  destruct Fast as [Fh [Fl [_ [H _]]]].
  assert (H1 : fst (lr_cdf_c fma x) i = h) by exact (f_equal fst CL).
  assert (H2 : snd (lr_cdf_c fma x) i = l) by exact (f_equal snd CL).
  pose proof (lr_ln_lane fma (lr_cdf_c fma x) i ltac:(rewrite H1; exact Fh) ltac:(rewrite H1; lra)) as LL.
  rewrite H1, H2 in LL. exact LL.
Qed.

Lemma sub64_eq a b c d : sub64 a b c d = add64 a b (fneg c) (fneg d).
Proof. reflexivity. Qed.

(** * The negative outer candidate *)

Definition lr_ln2 : dwv := vtwo_sum (vsplat normal_ln2_hi) (vsplat normal_ln2_lo).

Definition lr_neg_cand (fma : bool) (x : vec) : dwv :=
  let a := oc_a x in
  vadd_dw (vtwo_sum (fst (np_sq fma a)) (snd (np_sq fma a)))
          (vadd_dw (lr_ln fma (nt_e fma a)) (vneg (fst lr_ln2), vneg (snd lr_ln2))).

Local Transparent add64.
Lemma neg_log_lane fma x i : finite (x i) -> /2 < Rabs (B (x i)) <= 37 ->
  (fst (lr_neg_cand fma x) i, snd (lr_neg_cand fma x) i) = normal_log_negative_fast64 (b64_abs (x i)).
Proof.
  intros F [X1 X2].
  pose proof (oc_a_lane x i F X1) as A.
  pose proof (abs_finite' _ F) as Fa. pose proof (B_abs (x i)) as Ba.
  assert (Fr : finite (oc_a x i)) by (rewrite A; exact Fa).
  assert (Dr : /2 <= B (oc_a x i) <= 37) by (rewrite A, Ba; lra).
  pose proof (half_square_lane fma (oc_a x) i Fr ltac:(split; [apply Rle_trans with (/2); [bpow_num_all; lra | exact (proj1 Dr)] | lra])) as HS.
  pose proof (nt_e_lane fma (oc_a x) i Fr ltac:(split; [exact (proj1 Dr) | lra])) as NE.
  rewrite A in HS, NE.
  (* the scalar side *)
  unfold normal_log_negative_fast64, normal_log_tail_factor64, normal_log_erfcx64.
  pose proof (normal_erfcx_fast_scaled_ieee_extended (b64_abs (x i)) Fa ltac:(rewrite Ba; lra)) as EF.
  destruct (normal_erfcx_fast_scaled64 (b64_abs (x i))) as [eh el] eqn:ES.
  destruct EF as (Feh & Fel & _ & Hr & _).
  destruct (normal_half_square64 (b64_abs (x i))) as [sh sl] eqn:SQ.
  destruct (normal_log_dw64 eh el) as [lh ll] eqn:LD.
  destruct (two_sum64 sh sl) as [ta tb] eqn:TS.
  destruct (normal_ln2_constant64) as [ch cd] eqn:LC.
  (* the lane side *)
  unfold dw_at in HS, NE.
  assert (E1 : fst (np_sq fma (oc_a x)) i = sh) by exact (f_equal fst HS).
  assert (E2 : snd (np_sq fma (oc_a x)) i = sl) by exact (f_equal snd HS).
  assert (N1 : fst (nt_e fma (oc_a x)) i = eh) by exact (f_equal fst NE).
  assert (N2 : snd (nt_e fma (oc_a x)) i = el) by exact (f_equal snd NE).
  pose proof (lr_ln_lane fma (nt_e fma (oc_a x)) i ltac:(rewrite N1; exact Feh) ltac:(rewrite N1; pose proof (bpow_gt_0 radix2 (-9)); lra)) as LL.
  rewrite N1, N2, LD in LL.
  assert (G1 : fst (lr_ln fma (nt_e fma (oc_a x))) i = lh) by exact (f_equal fst LL).
  assert (G2 : snd (lr_ln fma (nt_e fma (oc_a x))) i = ll) by exact (f_equal snd LL).
  pose proof (vtwo_sum_lane (fst (np_sq fma (oc_a x))) (snd (np_sq fma (oc_a x))) i) as T1.
  rewrite E1, E2, TS in T1.
  assert (T1a : fst (vtwo_sum (fst (np_sq fma (oc_a x))) (snd (np_sq fma (oc_a x)))) i = ta) by exact (f_equal fst T1).
  assert (T1b : snd (vtwo_sum (fst (np_sq fma (oc_a x))) (snd (np_sq fma (oc_a x)))) i = tb) by exact (f_equal snd T1).
  pose proof (vtwo_sum_lane (vsplat normal_ln2_hi) (vsplat normal_ln2_lo) i) as T2.
  assert (T2a : fst lr_ln2 i = ch) by exact (eq_trans (f_equal fst T2) (f_equal fst LC)).
  assert (T2b : snd lr_ln2 i = cd) by exact (eq_trans (f_equal snd T2) (f_equal snd LC)).
  unfold lr_neg_cand. cbv zeta.
  pose proof (vadd_dw_lane (vtwo_sum (fst (np_sq fma (oc_a x))) (snd (np_sq fma (oc_a x))))
    (vadd_dw (lr_ln fma (nt_e fma (oc_a x))) (vneg (fst lr_ln2), vneg (snd lr_ln2))) i) as V1.
  pose proof (vadd_dw_lane (lr_ln fma (nt_e fma (oc_a x))) (vneg (fst lr_ln2), vneg (snd lr_ln2)) i) as V2.
  assert (W1 : fst (vadd_dw (lr_ln fma (nt_e fma (oc_a x))) (vneg (fst lr_ln2), vneg (snd lr_ln2))) i = fst (add64 lh ll (fneg ch) (fneg cd))).
  { refine (eq_trans (f_equal fst V2) _). rewrite G1, G2. cbn [fst snd]. unfold vneg. rewrite T2a, T2b. reflexivity. }
  assert (W2 : snd (vadd_dw (lr_ln fma (nt_e fma (oc_a x))) (vneg (fst lr_ln2), vneg (snd lr_ln2))) i = snd (add64 lh ll (fneg ch) (fneg cd))).
  { refine (eq_trans (f_equal snd V2) _). rewrite G1, G2. cbn [fst snd]. unfold vneg. rewrite T2a, T2b. reflexivity. }
  refine (eq_trans V1 _).
  rewrite T1a, T1b, W1, W2.
  cbv beta iota zeta. reflexivity.
Qed.

(** * The positive outer candidate *)

Section Positive.
Variable fma : bool.
Variable q : dwv.

Definition lr_tiny : vmask := vlt (fst q) (vsplat (erfcx_pow2 (-54))).
Definition lr_act : vec := vselect lr_tiny (vsplat nc_quarter) (fst q).
Definition lr_tiny_val : dwv :=
  vtwo_sum (vneg (fst q)) (vsub (vneg (snd q)) (vmul (vmul (vsplat (erfcx_pow2 (-1))) (fst q)) (fst q))).
Definition lr_reg_val : dwv :=
  let b := stage_b_value fma (vneg lr_act) in
  vtwo_sum (fst b) (vsub (snd b) (vdiv (snd q) (vsub (vsplat (erfcx_pow2 0)) lr_act))).
Definition lr_complement : dwv := vsel_dw lr_tiny lr_tiny_val lr_reg_val.
End Positive.

Definition lr_pos_cand (fma : bool) (x : vec) : dwv := lr_complement fma (oc_q fma x).

Lemma tiny_val_lane q i : finite (fst q i) ->
  (fst (lr_tiny_val q) i, snd (lr_tiny_val q) i) = normal_log_complement_tiny64 (fst q i) (snd q i).
Proof.
  intros _. unfold normal_log_complement_tiny64.
  exact (vtwo_sum_lane (vneg (fst q)) (vsub (vneg (snd q)) (vmul (vmul (vsplat (erfcx_pow2 (-1))) (fst q)) (fst q))) i).
Qed.

Local Opaque stage_b_parts.

Lemma reg_val_lane fma q i : finite (fst q i) -> bpow radix2 (-54) <= B (fst q i) <= /3 ->
  (fst (lr_reg_val fma q) i, snd (lr_reg_val fma q) i) = normal_log_complement_main64 (fst q i) (snd q i).
Proof.
  intros Fh [Hl Hu].
  assert (Fn : finite (fneg (fst q i))) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fh).
  assert (Nv : B (fneg (fst q i)) = - B (fst q i)) by apply B2R_Bopp.
  assert (Sc : b_screen (fneg (fst q i)) = true).
  { apply (screen_complete 969 2043); try lia; try exact Fn.
    - rewrite Nv, Rabs_Ropp, Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-54)); lra).
      change (969 - 1023)%Z with (-54)%Z. exact Hl.
    - rewrite Nv. pose proof (bpow_gt_0 radix2 (-54)). pose proof (bpow_gt_0 radix2 (2043 - 1023)). split; lra. }
  (* the lane's activated argument is the high word on a non-tiny lane *)
  assert (Tn0 : flt (fst q i) (erfcx_pow2 (-54)) = false).
  { destruct (flt (fst q i) (erfcx_pow2 (-54))) eqn:T; [|reflexivity]. exfalso.
    destruct (erfcx_pow2_ok (-54) ltac:(lia)) as [F54 B54].
    pose proof (proj1 (flt_iff _ _ Fh F54) T) as Lt. rewrite B54 in Lt. lra. }
  assert (Tn : lr_tiny q i = false) by exact Tn0.
  assert (Ac : lr_act q i = fst q i) by (unfold lr_act, vselect; rewrite Tn; reflexivity).
  pose proof (stage_b_value_ok fma (vneg (lr_act q)) i) as SB.
  assert (Xi : vneg (lr_act q) i = fneg (fst q i)) by (unfold vneg; rewrite Ac; reflexivity).
  rewrite Xi in SB. specialize (SB Sc).
  unfold lr_reg_val. cbv zeta.
  destruct (stage_b_parts (fneg (fst q i))) as [[sa sb] se] eqn:SP.
  unfold normal_log_complement_main64. rewrite SP. unfold normal_log_correction64.
  assert (S1 : fst (stage_b_value fma (vneg (lr_act q))) i = sa) by exact (f_equal fst SB).
  assert (S2 : snd (stage_b_value fma (vneg (lr_act q))) i = sb) by exact (f_equal snd SB).
  pose proof (vtwo_sum_lane (fst (stage_b_value fma (vneg (lr_act q))))
    (vsub (snd (stage_b_value fma (vneg (lr_act q)))) (vdiv (snd q) (vsub (vsplat (erfcx_pow2 0)) (lr_act q)))) i) as TS.
  refine (eq_trans TS _).
  assert (Dv : vsub (snd (stage_b_value fma (vneg (lr_act q)))) (vdiv (snd q) (vsub (vsplat (erfcx_pow2 0)) (lr_act q))) i
    = fsub sb (fdiv (snd q i) (fsub (erfcx_pow2 0) (fst q i)))).
  { unfold vsub, vdiv, vsplat. rewrite S2, Ac. reflexivity. }
  rewrite S1, Dv. reflexivity.
Qed.

Lemma pos_log_lane fma x i : finite (x i) -> /2 < Rabs (B (x i)) <= 37 ->
  let '(a, b, _) := normal_log_positive_fast64 (b64_abs (x i)) in
  dw_at (lr_pos_cand fma x) i = (a, b).
Proof.
  intros F [X1 X2].
  pose proof (abs_finite' _ F) as Fa. pose proof (B_abs (x i)) as Ba.
  assert (Dom : /2 <= B (b64_abs (x i)) <= 37) by (rewrite Ba; lra).
  pose proof (oc_q_lane fma x i F (conj X1 X2)) as QL.
  pose proof (normal_log_tail_words (b64_abs (x i)) Fa Dom) as W.
  unfold normal_log_positive_fast64.
  destruct (normal_tail_fast64 (b64_abs (x i))) as [[h l] k] eqn:TF.
  destruct W as (Hr & Lw & _). destruct Hr as [Hlo Hhi].
  assert (H1 : fst (oc_q fma x) i = h) by exact (f_equal fst QL).
  assert (H2 : snd (oc_q fma x) i = l) by exact (f_equal snd QL).
  assert (Fh : finite h).
  { pose proof (normal_tail_fast_ieee (b64_abs (x i)) Fa Dom) as TI. rewrite TF in TI. destruct TI as [Fh0 _]. exact Fh0. }
  assert (Fl : finite l).
  { pose proof (normal_tail_fast_ieee (b64_abs (x i)) Fa Dom) as TI. rewrite TF in TI. destruct TI as [_ [Fl0 _]]. exact Fl0. }
  unfold lr_pos_cand, lr_complement. unfold dw_at. cbn [fst snd].
  pose proof (vsel_dw_at (lr_tiny (oc_q fma x)) (lr_tiny_val (oc_q fma x)) (lr_reg_val fma (oc_q fma x)) i) as VS.
  unfold dw_at in VS. unfold normal_log_complement64.
  destruct (erfcx_pow2_ok (-54) ltac:(lia)) as [F54 B54].
  assert (Tq : lr_tiny (oc_q fma x) i = flt h (erfcx_pow2 (-54))) by (unfold lr_tiny, vlt, vsplat; cbv beta; rewrite H1; reflexivity).
  pose proof (tiny_val_lane (oc_q fma x) i (eq_rect _ (fun t => finite t) Fh _ (eq_sym H1))) as TV.
  pose proof (eq_trans TV (f_equal2 normal_log_complement_tiny64 H1 H2)) as TV2.
  assert (RB : bpow radix2 (-54) <= B h -> bpow radix2 (-54) <= B (fst (oc_q fma x) i) <= /3) by (intros Hg; rewrite H1; split; [exact Hg | exact Hhi]).
  rewrite (Bcompare_correct 53 1024 h (erfcx_pow2 (-54)) Fh F54), B54.
  destruct (normal_log_complement_tiny64 h l) as [ta tb] eqn:TN.
  destruct (normal_log_complement_main64 h l) as [ma mb] eqn:MN.
  destruct (Rcompare_spec (B h) (bpow radix2 (-54))) as [Lt | Eq | Gt]; cbv beta iota.
  - assert (Tt : lr_tiny (oc_q fma x) i = true).
    { rewrite Tq. apply (proj2 (flt_iff _ _ Fh F54)). rewrite B54. exact Lt. }
    rewrite Tt in VS. refine (eq_trans VS _). exact TV2.
  - assert (Tt : lr_tiny (oc_q fma x) i = false).
    { rewrite Tq. destruct (flt h (erfcx_pow2 (-54))) eqn:T; [|reflexivity]. exfalso.
      pose proof (proj1 (flt_iff _ _ Fh F54) T). rewrite B54 in H. lra. }
    rewrite Tt in VS. refine (eq_trans VS _).
    pose proof (reg_val_lane fma (oc_q fma x) i (eq_rect _ (fun t => finite t) Fh _ (eq_sym H1)) (RB ltac:(lra))) as RV.
    exact (eq_trans (eq_trans RV (f_equal2 normal_log_complement_main64 H1 H2)) MN).
  - assert (Tt : lr_tiny (oc_q fma x) i = false).
    { rewrite Tq. destruct (flt h (erfcx_pow2 (-54))) eqn:T; [|reflexivity]. exfalso.
      pose proof (proj1 (flt_iff _ _ Fh F54) T). rewrite B54 in H. lra. }
    rewrite Tt in VS. refine (eq_trans VS _).
    pose proof (reg_val_lane fma (oc_q fma x) i (eq_rect _ (fun t => finite t) Fh _ (eq_sym H1)) (RB ltac:(lra))) as RV.
    exact (eq_trans (eq_trans RV (f_equal2 normal_log_complement_main64 H1 H2)) MN).
Qed.

(** * The regular lane: the candidate, the log guard and the test *)

Definition lr_y (fma : bool) (x : vec) : dwv :=
  vsel_dw (rg_central x) (lr_ln fma (lr_cdf_c fma x)) (vsel_dw (oc_neg x) (lr_neg_cand fma x) (lr_pos_cand fma x)).

Definition rl_eps (y : dwv) : vec := vmul (vabs (fst y)) (vsplat (erfcx_pow2 (-62))).
Definition rl_low (y : dwv) : vec := vadd (fst y) (vsub (snd y) (rl_eps y)).
Definition rl_high (y : dwv) : vec := vadd (fst y) (vadd (snd y) (rl_eps y)).
Definition rl_decided (y : dwv) : vmask := veq_u (vto_bits (rl_low y)) (vto_bits (rl_high y)).

Lemma rl_decided_scalar y i v : rl_decided y i = true -> rl_low y i = v ->
  normal_log_decide64 (fst y i) (snd y i) = Some v.
Proof.
  intros D L. unfold normal_log_decide64, normal_log_guard64.
  assert (G : normal_interval_decide64 (fst y i) (snd y i) (fmul (b64_abs (fst y i)) (erfcx_pow2 (-62))) =
    if Z.eqb (bits_of_b64 (rl_low y i)) (bits_of_b64 (rl_high y i)) then Some (rl_low y i) else None) by reflexivity.
  assert (D' : Z.eqb (bits_of_b64 (rl_low y i)) (bits_of_b64 (rl_high y i)) = true) by exact D.
  rewrite G, D', L. reflexivity.
Qed.

Lemma entry_log_dispatch x v : finite x -> bpow radix2 (-450) <= Rabs (B x) <= 37 ->
  normal_special64 NormalLogCdf x = None ->
  normal_ordinary_dispatch64 NormalLogCdf x = Some v -> normal_entry64 NormalLogCdf x = v.
Proof.
  intros F X Sp Dp.
  destruct normal_thirty_seven_ok as [F37 B37].
  pose proof (abs_finite' _ F) as Fa. pose proof (B_abs x) as Ba.
  assert (N37 : normal_lt normal_thirty_seven (b64_abs x) = false).
  { apply (proj2 (normal_lt_false _ _ F37 Fa)). rewrite Ba, B37. exact (proj2 X). }
  unfold normal_entry64. rewrite Sp. unfold normal_regular64.
  assert (First : normal_first64 NormalLogCdf x = None) by reflexivity.
  rewrite First. unfold normal_fast_dispatch64. cbv zeta. rewrite N37. rewrite Dp. reflexivity.
Qed.

Lemma ordinary_log_shape x : finite x -> bpow radix2 (-450) <= Rabs (B x) <= 37 ->
  normal_ordinary_dispatch64 NormalLogCdf x =
  if normal_le (b64_abs x) (erfcx_pow2 (-1)) then normal_log_central_decide64 x
  else if normal_lt x normal_zero then normal_log_negative_decide64 (b64_abs x) else normal_log_positive_decide64 (b64_abs x).
Proof.
  intros F X.
  destruct normal_thirty_seven_ok as [F37 B37]. destruct (erfcx_pow2_ok (-450) ltac:(lia)) as [F450 B450].
  pose proof (abs_finite' _ F) as Fa. pose proof (B_abs x) as Ba.
  assert (N37 : normal_lt normal_thirty_seven (b64_abs x) = false).
  { apply (proj2 (normal_lt_false _ _ F37 Fa)). rewrite Ba, B37. exact (proj2 X). }
  assert (N450 : normal_lt (b64_abs x) (erfcx_pow2 (-450)) = false).
  { apply (proj2 (normal_lt_false _ _ Fa F450)). rewrite Ba, B450. exact (proj1 X). }
  unfold normal_ordinary_dispatch64. cbv zeta. rewrite N37, N450. reflexivity.
Qed.

Local Opaque normal_log_central_fast64 normal_log_negative_fast64 normal_log_positive_fast64 normal_log_decide64.

Lemma lr_y_fst fma x i : fst (lr_y fma x) i =
  if rg_central x i then fst (lr_ln fma (lr_cdf_c fma x)) i
  else if oc_neg x i then fst (lr_neg_cand fma x) i else fst (lr_pos_cand fma x) i.
Proof. unfold lr_y, vsel_dw, vselect. cbn [fst]. destruct (rg_central x i); [reflexivity | destruct (oc_neg x i); reflexivity]. Qed.

Lemma lr_y_snd fma x i : snd (lr_y fma x) i =
  if rg_central x i then snd (lr_ln fma (lr_cdf_c fma x)) i
  else if oc_neg x i then snd (lr_neg_cand fma x) i else snd (lr_pos_cand fma x) i.
Proof. unfold lr_y, vsel_dw, vselect. cbn [snd]. destruct (rg_central x i); [reflexivity | destruct (oc_neg x i); reflexivity]. Qed.

Theorem reg_log_lane fma x i : finite (x i) -> bpow radix2 (-450) <= Rabs (B (x i)) <= 37 ->
  normal_special64 NormalLogCdf (x i) = None ->
  rl_decided (lr_y fma x) i = true ->
  normal_entry64 NormalLogCdf (x i) = rl_low (lr_y fma x) i.
Proof.
  intros F X Sp D.
  pose proof (rl_decided_scalar (lr_y fma x) i _ D eq_refl) as Dec.
  pose proof (ordinary_log_shape (x i) F X) as Shape.
  apply (entry_log_dispatch (x i) _ F X Sp). rewrite Shape.
  destruct (rg_central x i) eqn:Cm.
  - assert (Xc : Rabs (B (x i)) <= /2) by (apply (central_iff _ F); exact Cm).
    pose proof (central_log_lane fma x i F (conj (proj1 X) Xc)) as CL.
    assert (Cn : normal_le (b64_abs (x i)) (erfcx_pow2 (-1)) = true) by exact Cm.
    rewrite Cn. unfold normal_log_central_decide64.
    destruct (normal_log_central_fast64 (x i)) as [h l].
    assert (E1 : fst (lr_y fma x) i = h) by (rewrite lr_y_fst, Cm; exact (f_equal fst CL)).
    assert (E2 : snd (lr_y fma x) i = l) by (rewrite lr_y_snd, Cm; exact (f_equal snd CL)).
    rewrite E1, E2 in Dec. exact Dec.
  - assert (Xo : /2 < Rabs (B (x i))).
    { destruct (Rle_lt_dec (Rabs (B (x i))) (/2)) as [H | H]; [| exact H].
      exfalso. pose proof (proj2 (central_iff _ F) H) as H0.
      assert (Cm' : fle (b64_abs (x i)) (erfcx_pow2 (-1)) = false) by exact Cm. rewrite Cm' in H0. discriminate. }
    assert (Cn : normal_le (b64_abs (x i)) (erfcx_pow2 (-1)) = false) by exact Cm.
    rewrite Cn.
    assert (Xo' : /2 < Rabs (B (x i)) <= 37) by (split; [exact Xo | exact (proj2 X)]).
    destruct (flt (x i) normal_zero) eqn:Ng.
    + assert (Ng' : normal_lt (x i) normal_zero = true) by exact Ng.
      rewrite Ng'. unfold normal_log_negative_decide64.
      assert (On : oc_neg x i = true) by exact Ng.
      pose proof (neg_log_lane fma x i F Xo') as NL.
      destruct (normal_log_negative_fast64 (b64_abs (x i))) as [h l].
      assert (E1 : fst (lr_y fma x) i = h) by (rewrite lr_y_fst, Cm, On; exact (f_equal fst NL)).
      assert (E2 : snd (lr_y fma x) i = l) by (rewrite lr_y_snd, Cm, On; exact (f_equal snd NL)).
      rewrite E1, E2 in Dec. exact Dec.
    + assert (Ng' : normal_lt (x i) normal_zero = false) by exact Ng.
      rewrite Ng'. unfold normal_log_positive_decide64.
      assert (On : oc_neg x i = false) by exact Ng.
      pose proof (pos_log_lane fma x i F Xo') as PL.
      destruct (normal_log_positive_fast64 (b64_abs (x i))) as [[h l] k].
      unfold dw_at in PL.
      assert (E1 : fst (lr_y fma x) i = h) by (rewrite lr_y_fst, Cm, On; exact (f_equal fst PL)).
      assert (E2 : snd (lr_y fma x) i = l) by (rewrite lr_y_snd, Cm, On; exact (f_equal snd PL)).
      rewrite E1, E2 in Dec. exact Dec.
Qed.


(** * The regular path of the log-cdf kernel, with its scalar fallbacks *)

Section LogRegular.
Variable fma : bool.
Variable W : nat.
Variable two : bool.
Variable kv : vec.

Definition lg_y : dwv := lr_y fma (cr_x NormalLogCdf kv).
Definition lg_negative : nat :=
  List.length (List.filter (fun i => cr_active NormalLogCdf kv i && flt (kv i) normal_zero)%bool (List.seq 0 W)).
Definition lg_split : bool :=
  (two && ((negb (Nat.eqb (cr_central W NormalLogCdf kv) 0) && negb (Nat.eqb (cr_central W NormalLogCdf kv) (cr_count W NormalLogCdf kv)))
    || (Nat.eqb (cr_central W NormalLogCdf kv) 0 && negb (Nat.eqb lg_negative 0) && negb (Nat.eqb lg_negative (cr_count W NormalLogCdf kv)))))%bool.

Definition lg_reg (i : nat) : f64 :=
  if (Nat.leb (cr_count W NormalLogCdf kv) 1 || lg_split)%bool then normal_entry64 NormalLogCdf (kv i)
  else if cr_active NormalLogCdf kv i && rl_decided lg_y i then rl_low lg_y i
  else normal_entry64 NormalLogCdf (kv i).

End LogRegular.

Theorem lg_reg_ok fma W two kv i : lg_reg fma W two kv i = normal_entry64 NormalLogCdf (kv i).
Proof.
  unfold lg_reg.
  destruct (Nat.leb (cr_count W NormalLogCdf kv) 1 || lg_split W two kv)%bool; [reflexivity|].
  destruct (cr_active NormalLogCdf kv i) eqn:Act; [|reflexivity].
  destruct (rl_decided (lg_y fma kv) i) eqn:Dec; [|reflexivity].
  cbn [andb].
  destruct (cr_active_facts NormalLogCdf kv i Act) as [Sp [F X]].
  assert (Rx : cr_x NormalLogCdf kv i = kv i) by (unfold cr_x; rewrite Act; reflexivity).
  unfold lg_y in Dec |- *.
  pose proof (reg_log_lane fma (cr_x NormalLogCdf kv) i ltac:(rewrite Rx; exact F) ltac:(rewrite Rx; exact X)
    ltac:(rewrite Rx; exact Sp) Dec) as R.
  rewrite Rx in R. symmetry. exact R.
Qed.

(** * The entry on the log-cdf's far tails *)

Lemma entry_log_far_neg x : finite x -> B x < -37 -> - B x < B normal_log_overflow ->
  normal_entry64 NormalLogCdf x = match normal_log_far64 (b64_abs x) with Some v => v | None => normal_accurate64 NormalLogCdf x end.
Proof.
  intros F X1 X2.
  destruct normal_tail_zero_ok as [Ft Tv]. destruct normal_thirty_seven_ok as [F37 B37].
  destruct normal_log_overflow_ok as [Fo Ov].
  assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0) by reflexivity.
  assert (Fn : finite (fneg normal_log_overflow)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fo).
  assert (Nv : B (fneg normal_log_overflow) = - B normal_log_overflow) by apply B2R_Bopp.
  assert (F37n : finite (fneg normal_thirty_seven)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact F37).
  assert (N37 : B (fneg normal_thirty_seven) = - B normal_thirty_seven) by apply B2R_Bopp.
  pose proof (abs_finite' _ F) as Fa. pose proof (B_abs x) as Ba.
  assert (Aeq : B (b64_abs x) = - B x) by (rewrite Ba, Rabs_left; [reflexivity | lra]).
  assert (TZpos : 0 < B normal_tail_zero) by (rewrite Tv; interval with (i_prec 64)).
  assert (Sp : normal_special64 NormalLogCdf x = None).
  { unfold normal_special64.
    assert (Nn : is_nan 53 1024 x = false) by (destruct x; simpl in F |- *; try discriminate; reflexivity). rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (proj1 (normal_eq_true _ _ F Fz)) in E. rewrite Zv in E. lra. }
    rewrite Ne. cbv iota beta zeta.
    assert (L1 : normal_le normal_tail_zero x = false).
    { apply (proj2 (normal_le_false _ _ Ft F)). lra. }
    assert (L2 : normal_le x (fneg normal_log_overflow) = false).
    { apply (proj2 (normal_le_false _ _ F Fn)). rewrite Nv. lra. }
    rewrite L1, L2. reflexivity. }
  unfold normal_entry64. rewrite Sp. unfold normal_regular64.
  assert (First : normal_first64 NormalLogCdf x = None) by reflexivity.
  rewrite First.
  assert (Lg : normal_lt normal_thirty_seven (b64_abs x) = true).
  { apply (proj2 (normal_lt_true _ _ F37 Fa)). rewrite Aeq, B37. lra. }
  assert (Ng : normal_lt x normal_zero = true).
  { apply (proj2 (normal_lt_true _ _ F Fz)). rewrite Zv. lra. }
  assert (Far : normal_lt x (fneg normal_thirty_seven) = true).
  { apply (proj2 (normal_lt_true _ _ F F37n)). rewrite N37, B37. lra. }
  assert (Fin : normal_lt (b64_abs x) normal_log_overflow = true).
  { apply (proj2 (normal_lt_true _ _ Fa Fo)). rewrite Aeq. lra. }
  unfold normal_fast_dispatch64. cbv zeta. rewrite Lg, Ng.
  unfold normal_log_dispatch64. cbv zeta. rewrite Far, Fin. unfold normal_log_far64.
  destruct (normal_lt (b64_abs x) (erfcx_pow2 45)).
  - destruct (normal_log_tail_stages64 (b64_abs x)); reflexivity.
  - destruct (normal_log_tail_huge_decide64 (b64_abs x)); reflexivity.
Qed.

Lemma entry_log_finite_pos x : finite x -> 37 < B x -> B x < B normal_tail_zero ->
  normal_entry64 NormalLogCdf x = match normal_finite_tail64 (b64_abs x) with Some v => fneg v | None => normal_accurate64 NormalLogCdf x end.
Proof.
  intros F X1 X2.
  destruct normal_tail_zero_ok as [Ft Tv]. destruct normal_thirty_seven_ok as [F37 B37].
  destruct normal_thirty_nine_ok as [F39 B39]. destruct normal_log_overflow_ok as [Fo Ov].
  assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0) by reflexivity.
  assert (Fn : finite (fneg normal_log_overflow)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fo).
  assert (Nv : B (fneg normal_log_overflow) = - B normal_log_overflow) by apply B2R_Bopp.
  pose proof (abs_finite' _ F) as Fa. pose proof (B_abs x) as Ba.
  assert (Aeq : B (b64_abs x) = B x) by (rewrite Ba, Rabs_pos_eq; [reflexivity | lra]).
  assert (OvPos : 0 < B normal_log_overflow) by (rewrite Ov; pose proof (bpow_gt_0 radix2 460); lra).
  assert (Sp : normal_special64 NormalLogCdf x = None).
  { unfold normal_special64.
    assert (Nn : is_nan 53 1024 x = false) by (destruct x; simpl in F |- *; try discriminate; reflexivity). rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (proj1 (normal_eq_true _ _ F Fz)) in E. rewrite Zv in E. lra. }
    rewrite Ne. cbv iota beta zeta.
    assert (L1 : normal_le normal_tail_zero x = false).
    { apply (proj2 (normal_le_false _ _ Ft F)). lra. }
    assert (L2 : normal_le x (fneg normal_log_overflow) = false).
    { apply (proj2 (normal_le_false _ _ F Fn)). rewrite Nv. lra. }
    rewrite L1, L2. reflexivity. }
  unfold normal_entry64. rewrite Sp. unfold normal_regular64.
  assert (First : normal_first64 NormalLogCdf x = None) by reflexivity.
  rewrite First.
  assert (Lg : normal_lt normal_thirty_seven (b64_abs x) = true).
  { apply (proj2 (normal_lt_true _ _ F37 Fa)). rewrite Aeq, B37. lra. }
  assert (Ng : normal_lt x normal_zero = false).
  { apply (proj2 (normal_lt_false _ _ F Fz)). rewrite Zv. lra. }
  assert (L39 : normal_lt (b64_abs x) normal_thirty_nine = true).
  { apply (proj2 (normal_lt_true _ _ Fa F39)). rewrite Aeq, B39, Tv in *. assert (5416339707476952 / 2 ^ 47 < 39) by interval with (i_prec 64). lra. }
  unfold normal_fast_dispatch64. cbv zeta. rewrite Lg, Ng, L39.
  destruct (normal_finite_tail64 (b64_abs x)); reflexivity.
Qed.

(** * The far negative tail of the log-cdf kernel *)

Lemma finite_between x l u : finite l -> finite u -> normal_lt x u = true -> normal_lt l x = true -> finite x.
Proof.
  intros Fl Fu H1 H2.
  destruct u as [t|t|t q Hq|t n f Hn]; simpl in Fu; try discriminate.
  all: destruct l as [r|r|r q' Hq'|r n' f' Hn']; simpl in Fl; try discriminate.
  all: destruct x as [s|s|s p Hp|s m e Hm]; try reflexivity; vm_compute in H1, H2; try discriminate.
  all: destruct s; simpl in H1, H2; discriminate.
Qed.

Lemma abs_neg_eq x : finite x -> B x < 0 -> b64_abs x = fneg x.
Proof.
  intros F N. pose proof (abs_finite' _ F) as Fa. pose proof (B_abs x) as Ba.
  assert (Fn : finite (fneg x)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact F).
  assert (Nv : B (fneg x) = - B x) by apply B2R_Bopp.
  apply f64_ext; [rewrite Ba, Nv, Rabs_left by lra; reflexivity | rewrite Ba, Rabs_left by lra; lra].
Qed.

Section LogFar.
Variable fma : bool.
Variable W : nat.
Variable two : bool.
Variable kv : vec.

Definition lg_nfar (j : nat) : bool := (flt (kv j) (fneg normal_thirty_seven) && flt (fneg normal_log_overflow) (kv j))%bool.
Definition lg_ncount : nat := List.length (List.filter lg_nfar (List.seq 0 W)).
Definition lg_na : vec := vneg (vselect lg_nfar kv (vsplat (fneg thirty_eight))).
Definition lg_kz : vec := fun j => if lg_nfar j then normal_zero else kv j.

Definition lg_log (i : nat) : f64 :=
  if Nat.ltb lg_ncount 2 then lg_reg fma W two kv i
  else if (lg_nfar i && negb (ld_acc fma lg_na i))%bool then normal_accurate64 NormalLogCdf (kv i)
  else if Nat.eqb lg_ncount W then ld_out fma lg_na i
  else if lg_nfar i then ld_out fma lg_na i
  else lg_reg fma W two lg_kz i.

End LogFar.

Theorem lg_log_ok fma W two kv i : (i < W)%nat -> lg_log fma W two kv i = normal_entry64 NormalLogCdf (kv i).
Proof.
  intros Hi. assert (In : List.In i (List.seq 0 W)) by (apply List.in_seq; lia).
  unfold lg_log.
  destruct (Nat.ltb (lg_ncount W kv) 2); [apply lg_reg_ok |].
  destruct (lg_nfar kv i) eqn:Far.
  - (* a far negative lane *)
    destruct normal_thirty_seven_ok as [F37 B37]. destruct normal_log_overflow_ok as [Fo Ov].
    assert (F37n : finite (fneg normal_thirty_seven)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact F37).
    assert (N37 : B (fneg normal_thirty_seven) = - B normal_thirty_seven) by apply B2R_Bopp.
    assert (Fn : finite (fneg normal_log_overflow)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fo).
    assert (Nv : B (fneg normal_log_overflow) = - B normal_log_overflow) by apply B2R_Bopp.
    unfold lg_nfar in Far. apply andb_true_iff in Far as [Fl1 Fl2].
    assert (Fx : finite (kv i)).
    { apply (finite_between (kv i) (fneg normal_log_overflow) (fneg normal_thirty_seven) Fn F37n); assumption. }
    pose proof (proj1 (flt_iff _ _ Fx F37n) Fl1) as Lt1. rewrite N37, B37 in Lt1.
    pose proof (proj1 (flt_iff _ _ Fn Fx) Fl2) as Lt2. rewrite Nv in Lt2.
    assert (Nx : B (kv i) < 0) by lra.
    assert (Ent := entry_log_far_neg (kv i) Fx Lt1 ltac:(lra)).
    assert (Ab : b64_abs (kv i) = fneg (kv i)) by (apply abs_neg_eq; assumption).
    rewrite Ab in Ent.
    assert (NA : lg_na kv i = fneg (kv i)).
    { assert (Far' : lg_nfar kv i = true) by (unfold lg_nfar; rewrite Fl1, Fl2; reflexivity).
      unfold lg_na, vneg, vselect. cbv beta. rewrite Far'. reflexivity. }
    assert (Fa : finite (lg_na kv i)) by (rewrite NA; unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fx).
    assert (Ba : B (lg_na kv i) = - B (kv i)) by (rewrite NA; apply B2R_Bopp).
    destruct (decide_lane fma (lg_na kv) i Fa ltac:(rewrite Ba; lra) ltac:(rewrite Ba; lra)) as [DA DB].
    rewrite NA in DA, DB.
    assert (Far' : lg_nfar kv i = true) by (unfold lg_nfar; rewrite Fl1, Fl2; reflexivity).
    cbn [andb].
    destruct (ld_acc fma (lg_na kv) i) eqn:Acc.
    + cbn [negb andb]. rewrite Ent.
      assert (Some : exists v, normal_log_far64 (fneg (kv i)) = Some v).
      { destruct (normal_log_far64 (fneg (kv i))) as [v|] eqn:Fr; [exists v; reflexivity |].
        exfalso. pose proof (proj1 DA eq_refl) as Nn. apply Nn. reflexivity. }
      destruct Some as [v Hv]. rewrite Hv.
      destruct (DB v Hv) as [_ Out].
      destruct (Nat.eqb (lg_ncount W kv) W); exact Out.
    + cbn [negb andb]. rewrite Ent.
      assert (Nn : normal_log_far64 (fneg (kv i)) = None).
      { destruct (normal_log_far64 (fneg (kv i))) as [v|] eqn:Fr; [|reflexivity].
        exfalso. destruct (DB v eq_refl) as [Ac _]. discriminate Ac. }
      rewrite Nn. reflexivity.
  - (* an ordinary lane *)
    cbn [andb].
    destruct (Nat.eqb (lg_ncount W kv) W) eqn:Cw.
    + exfalso. apply Nat.eqb_eq in Cw. unfold lg_ncount in Cw.
      rewrite <- (List.seq_length W 0) in Cw at 2.
      pose proof (filter_length_all (lg_nfar kv) _ Cw i In) as E. rewrite E in Far. discriminate.
    + cbv iota. rewrite lg_reg_ok. unfold lg_kz. rewrite Far. reflexivity.
Qed.

(** * The saturation shortcuts *)

Lemma entry_log_zero x : normal_le normal_tail_zero x = true -> normal_entry64 NormalLogCdf x = normal_negative_zero.
Proof.
  intros H. destruct normal_tail_zero_ok as [Ft Tv].
  assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0) by reflexivity.
  unfold normal_entry64, normal_special64.
  destruct x as [s|s|s pl Hp|s m e Hm].
  - vm_compute in H. discriminate.
  - destruct s; [vm_compute in H; discriminate |].
    cbn [is_nan]. assert (Ne : normal_eq (B754_infinity 53 1024 false) normal_zero = false) by (vm_compute; reflexivity).
    rewrite Ne. cbv iota beta zeta. rewrite H. reflexivity.
  - vm_compute in H. discriminate.
  - set (x := B754_finite 53 1024 s m e Hm) in *.
    assert (Fx : finite x) by reflexivity.
    pose proof (proj1 (normal_le_true _ _ Ft Fx) H) as Le. rewrite Tv in Le.
    assert (Nn : is_nan 53 1024 x = false) by reflexivity. rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (proj1 (normal_eq_true _ _ Fx Fz)) in E. rewrite Zv in E.
      assert (0 < 5416339707476952 / 2 ^ 47) by interval with (i_prec 64). lra. }
    rewrite Ne. cbv iota beta zeta. rewrite H. reflexivity.
Qed.

Lemma entry_log_inf x : normal_le x (fneg normal_log_overflow) = true -> normal_entry64 NormalLogCdf x = normal_negative_infinity.
Proof.
  intros H. destruct normal_tail_zero_ok as [Ft Tv]. destruct normal_log_overflow_ok as [Fo Ov].
  assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0) by reflexivity.
  assert (Fn : finite (fneg normal_log_overflow)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fo).
  assert (Nv : B (fneg normal_log_overflow) = - B normal_log_overflow) by apply B2R_Bopp.
  assert (OvPos : 0 < B normal_log_overflow) by (rewrite Ov; pose proof (bpow_gt_0 radix2 460); lra).
  unfold normal_entry64, normal_special64.
  destruct x as [s|s|s pl Hp|s m e Hm].
  - vm_compute in H. discriminate.
  - destruct s; [| vm_compute in H; discriminate].
    cbn [is_nan]. assert (Ne : normal_eq (B754_infinity 53 1024 true) normal_zero = false) by (vm_compute; reflexivity).
    assert (L1 : normal_le normal_tail_zero (B754_infinity 53 1024 true) = false) by (vm_compute; reflexivity).
    rewrite Ne. cbv iota beta zeta. rewrite L1, H. reflexivity.
  - vm_compute in H. discriminate.
  - set (x := B754_finite 53 1024 s m e Hm) in *.
    assert (Fx : finite x) by reflexivity.
    pose proof (proj1 (normal_le_true _ _ Fx Fn) H) as Le. rewrite Nv in Le.
    assert (Nn : is_nan 53 1024 x = false) by reflexivity. rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (proj1 (normal_eq_true _ _ Fx Fz)) in E. rewrite Zv in E. lra. }
    rewrite Ne. cbv iota beta zeta.
    assert (L1 : normal_le normal_tail_zero x = false).
    { apply (proj2 (normal_le_false _ _ Ft Fx)). rewrite Tv. assert (0 < 5416339707476952 / 2 ^ 47) by interval with (i_prec 64). lra. }
    rewrite L1, H. reflexivity.
Qed.

(** * The log-cdf lane kernel *)

Section LogKernel.
Variable fma : bool.
Variable W : nat.
Variable two : bool.
Variable kv : vec.

Definition lk_far (j : nat) : bool := normal_lt normal_thirty_seven (b64_abs (kv j)).
Definition lk_elig (j : nat) : bool :=
  (lk_far j && normal_lt (b64_abs (kv j)) normal_tail_zero && normal_lt normal_zero (kv j))%bool.
Definition lk_count : nat := List.length (List.filter lk_elig (List.seq 0 W)).
Definition lk_arg : vec := fun j => if lk_elig j then b64_abs (kv j) else thirty_eight.
Definition lk_kv : vec := fun j => if lk_elig j then normal_zero else kv j.
Definition lk_all (f : nat -> bool) : bool := List.forallb f (List.seq 0 W).

Definition lk_out (i : nat) : f64 :=
  if lk_all (fun j => normal_le normal_tail_zero (kv j)) then normal_negative_zero
  else if lk_all (fun j => normal_le (kv j) (fneg normal_log_overflow)) then normal_negative_infinity
  else if negb (List.existsb lk_far (List.seq 0 W)) then lg_reg fma W two kv i
  else if Nat.ltb lk_count 2 then lg_log fma W two kv i
  else if (lk_elig i && negb (ftt_accepted (nt_p fma lk_arg) (ftt_sc fma lk_arg) i))%bool then normal_accurate64 NormalLogCdf (kv i)
  else if Nat.eqb lk_count W then fneg (ftt_value (nt_p fma lk_arg) (ftt_sc fma lk_arg) i)
  else if lk_elig i then fneg (ftt_value (nt_p fma lk_arg) (ftt_sc fma lk_arg) i)
  else lg_log fma W two lk_kv i.

End LogKernel.

Theorem lk_out_ok fma W two kv i : (i < W)%nat -> lk_out fma W two kv i = normal_entry64 NormalLogCdf (kv i).
Proof.
  intros Hi. assert (In : List.In i (List.seq 0 W)) by (apply List.in_seq; lia).
  unfold lk_out.
  destruct (lk_all W (fun j => normal_le normal_tail_zero (kv j))) eqn:S1.
  { unfold lk_all in S1. rewrite List.forallb_forall in S1. symmetry. exact (entry_log_zero _ (S1 i In)). }
  destruct (lk_all W (fun j => normal_le (kv j) (fneg normal_log_overflow))) eqn:S2.
  { unfold lk_all in S2. rewrite List.forallb_forall in S2. symmetry. exact (entry_log_inf _ (S2 i In)). }
  destruct (negb (List.existsb (lk_far kv) (List.seq 0 W))); [apply lg_reg_ok; assumption |].
  destruct (Nat.ltb (lk_count W kv) 2); [apply lg_log_ok; assumption |].
  destruct (lk_elig kv i) eqn:El.
  - pose proof El as El2. unfold lk_elig in El. apply andb_true_iff in El as [El1 Pos]. apply andb_true_iff in El1 as [Far Zero].
    unfold lk_far in Far.
    destruct normal_tail_zero_ok as [Ft Tv]. destruct normal_thirty_seven_ok as [F37 B37].
    destruct normal_thirty_nine_ok as [F39 B39].
    assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0) by reflexivity.
    pose proof (lt_finite (kv i) _ Ft Zero) as Fx.
    assert (Fa : finite (b64_abs (kv i))) by exact (abs_finite' _ Fx).
    pose proof (proj1 (normal_lt_true _ _ F37 Fa) Far) as Far0. rewrite B37, B_abs in Far0.
    pose proof (proj1 (normal_lt_true _ _ Fa Ft) Zero) as Zero0. rewrite B_abs, Tv in Zero0.
    pose proof (proj1 (normal_lt_true _ _ Fz Fx) Pos) as Pos0. rewrite Zv in Pos0.
    assert (Bx : B (kv i) = Rabs (B (kv i))) by (rewrite Rabs_pos_eq; [reflexivity | lra]).
    assert (Ent := entry_log_finite_pos (kv i) Fx ltac:(lra) ltac:(rewrite Tv; rewrite Bx at 1; lra)).
    assert (Arg2 : lk_arg kv i = b64_abs (kv i)) by (unfold lk_arg; rewrite El2; reflexivity).
    assert (X : 37 <= B (lk_arg kv i) <= 39).
    { rewrite Arg2, B_abs. split; [lra|]. apply Rle_trans with (5416339707476952 / 2 ^ 47); [lra | interval with (i_prec 64)]. }
    assert (Fp : finite (lk_arg kv i)) by (rewrite Arg2; exact Fa).
    pose proof (ft_tail_lane fma (lk_arg kv) i Fp X) as L. rewrite Arg2 in L.
    rewrite Ent, L.
    destruct (ftt_accepted (nt_p fma (lk_arg kv)) (ftt_sc fma (lk_arg kv)) i) eqn:Acc; cbn [negb andb].
    + destruct (Nat.eqb (lk_count W kv) W); reflexivity.
    + reflexivity.
  - cbn [andb].
    destruct (Nat.eqb (lk_count W kv) W) eqn:Cw.
    + exfalso. apply Nat.eqb_eq in Cw. unfold lk_count in Cw.
      rewrite <- (List.seq_length W 0) in Cw at 2.
      pose proof (filter_length_all (lk_elig kv) _ Cw i In) as E. rewrite E in El. discriminate.
    + rewrite lg_log_ok by assumption. unfold lk_kv. rewrite El. reflexivity.
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem log_norm_cdf_slice_ok fma pad plan xs :
  LaneDriver.drive (normal_entry64 NormalLogCdf) pad
    (fun w x => lk_out fma w (Nat.eqb w 2) x) plan xs
  = List.map (normal_entry64 NormalLogCdf) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply lk_out_ok, H.
Qed.
