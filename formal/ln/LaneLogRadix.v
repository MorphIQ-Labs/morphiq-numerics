(** The radix logarithms' lane kernels ([crates/morphiq-numerics/src/log2/lanes.rs]):
    on every lane, the word they return is [log2_entry] or [log10_entry] of the
    lane's argument.

    A lane the screen rejects (NaN, [x <= 0], [+inf], 1) takes the scalar
    function's word, as does a lane the relative test does not accept. The
    others run [ln]'s shared double-word fallback ([LaneLnFallback.v]), scale it
    by the reciprocal of the radix's logarithm with the lanes' [mul_dw], and
    for [log2] add the exponent. The accepted value is the scalar fast value's
    high word, because the relative test is the scalar test where the fast
    value is bounded ([radix_accept]). *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Encodings Grid RoundingTest LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
From Interval Require Import Tactic.
Require Import Ln1pLemmas Ln1pStageB LnTables LnFastTables LnFastPoly LnFastReduced LnFastY LnFastValue LnEntry
  LogRadixConstants LogRadixFast LogRadixFastBound LogRadixGrid LogRadixScale LogRadixRounding
  LogRadixAccurate LogRadixReconstruct LogRadixDecision LogRadixEntry LaneLn LaneLnFallback LaneLnTop.
Require LnReduction LnAccurate Exp2 ExpFast.
Open Scope R_scope.

(** * The model *)

Definition rx_one_bits : Z := 4607182418800017408.

(** [fast_value]'s screen. *)
Definition rx_active (x : vec) : vmask :=
  vand_m (vand_m (vlt (vsplat ll_zero) x) (vlt x (vsplat ll_inf)))
         (vnot_m (veq_u (vto_bits x) (usplat rx_one_bits))).

(** The reduced [ln y] and its two words ([fallback::ln_y]). *)
Definition ll_ly (fma : bool) (x : vec) : dwv :=
  let idx := ll_fidx (fst (ll_reduce x)) in
  let nh := ll_lookup (fun k => fst (lf_neg_ln_r k)) idx in
  let nl := ll_lookup (fun k => snd (lf_neg_ln_r k)) idx in
  vadd_dw (vtwo_sum nh nl) (ll_poly fma (ll_zvec fma x)).

(** [mul_dw]. *)
Definition vmul_dw (fma : bool) (a b : dwv) : dwv :=
  let pq := vtwo_prod fma (fst a) (fst b) in
  vfast_two_sum (fst pq) (vadd (snd pq) (vadd (vmul (fst a) (snd b)) (vmul (snd a) (fst b)))).

Definition rx_recip2 : dwv := vtwo_sum (vsplat inv_ln2_hi) (vsplat inv_ln2_lo).
Definition rx_recip10 : dwv := vtwo_sum (vsplat inv_ln10_hi) (vsplat inv_ln10_lo).

Definition rx_zero : f64 := ExpFast.c_zero.

(** [fast_value]'s value, for [log10] and for [log2], on the screened argument. *)
Definition rx_value10 fma (xs : vec) : dwv := vmul_dw fma (ll_fb_ln fma xs) rx_recip10.

Definition rx_value2 fma (xs : vec) : dwv :=
  let e := snd (ll_reduce xs) in
  let w := vmul_dw fma (ll_ly fma xs) rx_recip2 in
  let r := vadd_dw (e, vsplat rx_zero) w in
  let ze := veq_u (vto_bits e) (usplat 0) in
  (vselect ze (fst w) (fst r), vselect ze (snd w) (snd r)).

Definition rx_out (value : bool -> vec -> dwv) (entry : f64 -> f64) (fma : bool) (x : vec) (i : nat) : f64 :=
  let m := rx_active x in
  let v := value fma (vselect m x (vsplat ll_two)) in
  if andb (ll_relative v lf_eps i) (m i) then fst v i else entry (x i).

Definition log10_out fma x i := rx_out rx_value10 log10_entry fma x i.
Definition log2_out fma x i := rx_out rx_value2 log2_entry fma x i.

(** * The screen *)

Lemma rx_one_bits_of w : finite w -> B w = 1 -> bits_of_b64 w = rx_one_bits.
Proof.
  intros Fx E1. destruct ll_one_ok as [Fo Bo].
  assert (Eq : w = ll_one) by (apply f64_ext; [rewrite Bo; exact E1 | rewrite E1; lra]).
  rewrite Eq. unfold ll_one.
  change (bits_of_b64 (b64_of_bits 4607182418800017408) = rx_one_bits).
  vm_compute. reflexivity.
Qed.

Lemma rx_active_facts x i : rx_active x i = true ->
  finite (x i) /\ 0 < B (x i) /\ B (x i) <> 1.
Proof.
  unfold rx_active, vand_m, vnot_m, vlt, vsplat, veq_u, vto_bits, usplat, flt, fcmp64. intros H.
  rewrite !andb_true_iff, negb_true_iff in H. destruct H as [[Hz Hi] Hn].
  assert (Zi : ll_zero = B754_zero 53 1024 false) by reflexivity.
  assert (Ii : ll_inf = B754_infinity 53 1024 false) by reflexivity.
  set (w := x i) in *.
  assert (Fw : finite w /\ 0 < B w).
  { destruct w as [s | s | s pl Hpl | s mx ex Hx].
    - rewrite Zi in Hz. destruct s; cbn in Hz; discriminate.
    - rewrite Ii in Hi. destruct s; cbn in Hz, Hi; discriminate.
    - cbn in Hz. discriminate.
    - assert (Fx : finite (B754_finite 53 1024 s mx ex Hx)) by reflexivity.
      destruct ll_zero_ok as [Fz Bz].
      rewrite (Bcompare_correct 53 1024 _ _ Fz Fx) in Hz.
      destruct (Rcompare_spec (B ll_zero) (B (B754_finite 53 1024 s mx ex Hx))) as [L | E | G]; [ | discriminate | discriminate ].
      rewrite Bz in L. split; [exact Fx | exact L]. }
  destruct Fw as [Fx Px]. split; [exact Fx | split; [exact Px | ]].
  intros E1. assert (Q : (bits_of_b64 w =? rx_one_bits)%Z = true) by (apply Z.eqb_eq; exact (rx_one_bits_of w Fx E1)).
  congruence.
Qed.

(** * [mul_dw] *)

Local Opaque fadd fsub fmul two_sum64 add64 add_f64_64 two_prod64 fast_two_sum64.

Lemma vmul_dw_lane fma a b i Ea Eb : finite (fst a i) -> finite (fst b i) ->
  Rabs (B (fst a i)) <= bpow radix2 Ea -> Rabs (B (fst b i)) <= bpow radix2 Eb ->
  (-537 <= Ea <= 994)%Z -> (-537 <= Eb <= 994)%Z -> (Ea + Eb <= 1020)%Z ->
  in_two_prod_domain (B (fst a i)) (B (fst b i)) ->
  (fst (vmul_dw fma a b) i, snd (vmul_dw fma a b) i) =
  mul64 (fst a i) (snd a i) (fst b i) (snd b i).
Proof.
  intros Fa Fb Ba Bb Ha Hb Hab D.
  pose proof (vtwo_prod_snd fma Ea Eb (fst a) (fst b) i Fa Fb Ba Bb Ha Hb Hab D) as SP.
  pose proof (two_prod64_fst (fst a i) (fst b i)) as PF.
  assert (L : (fst (vmul_dw fma a b) i, snd (vmul_dw fma a b) i) =
    fast_two_sum64 (fmul (fst a i) (fst b i))
      (fadd (snd (vtwo_prod fma (fst a) (fst b)) i)
            (fadd (fmul (fst a i) (snd b i)) (fmul (snd a i) (fst b i))))) by reflexivity.
  rewrite L, SP. unfold mul64.
  destruct (two_prod64 (fst a i) (fst b i)) as [p q]. cbn [fst snd] in PF |- *. subst p.
  reflexivity.
Qed.

(** * The reduced logarithm *)

Lemma ly_lane (nh nl : vec) (p : dwv) i :
  (fst (vadd_dw (vtwo_sum nh nl) p) i, snd (vadd_dw (vtwo_sum nh nl) p) i) =
  let '(a, b) := two_sum64 (nh i) (nl i) in add64 a b (fst p i) (snd p i).
Proof.
  rewrite vadd_dw_lane. rewrite <- (vtwo_sum_lane nh nl i). reflexivity.
Qed.

Lemma ll_ly_ok fma x i e k y r : finite (x i) -> 0 < B (x i) ->
  LnReduction.reduce (x i) = (e, k, y, r) ->
  (fst (ll_ly fma x) i, snd (ll_ly fma x) i) = lf_ln_y y k /\ snd (ll_reduce x) i = LnAccurate.fe e.
Proof.
  intros Fx Px Red.
  pose proof (ll_reduce_ok x i Fx Px) as R1.
  pose proof (ll_reduce_index x i Fx Px) as R2.
  pose proof (LnReduction.reduce_ok (x i) Fx Px) as RO.
  rewrite Red in R1, R2, RO.
  destruct R1 as [Y E]. cbv beta iota zeta in RO, R2. destruct RO as [Hk [Hr [Fy [Iy [Gy _]]]]].
  split; [ | exact E].
  assert (Idx : ll_fidx (fst (ll_reduce x)) i = Z.of_nat k) by exact R2.
  assert (Rl : ll_rvec x i = ln_r k) by (unfold ll_rvec, vshare, ll_lookup; rewrite Idx, Nat2Z.id; reflexivity).
  destruct (LnAccurate.ln_r_finite k Hk) as [Fr Br].
  destruct (LnReduction.ln_range k Hk) as [L1 [L2 _]].
  destruct (LnReduction.z_range y k Hk Iy Gy) as [Pr [Az Gz]].
  pose proof (LnReduction.z_ok y k Hk Fy Iy Gy) as ZO.
  destruct (LnReduction.reduce_z y (ln_r k)) as [zh zl] eqn:RZ.
  destruct ZO as [Fzh [Fzl [Vz [Dz [Bz [Lz Zc]]]]]].
  assert (ZL : (fst (ll_zvec fma x) i, snd (ll_zvec fma x) i) = (zh, zl)).
  { rewrite <- RZ. unfold ll_zvec. rewrite vtwo_sum_lane. cbv zeta. unfold vshare. unfold LnReduction.reduce_z.
    pose proof (two_prod64_fst y (ln_r k)) as PF.
    pose proof (vtwo_prod_snd fma 1 1 (fst (ll_reduce x)) (ll_rvec x) i) as SP.
    rewrite Y, Rl in SP.
    assert (Dp : in_two_prod_domain (B y) (B (ln_r k))).
    { right. apply Rabs_le_inv in Az. destruct Az as [Az1 Az2].
      apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | ].
      change (bpow radix2 (-1)) with (/2). rewrite Rabs_pos_eq by lra. lra. }
    rewrite (SP Fy Fr ltac:(rewrite Rabs_pos_eq by lra; replace (bpow radix2 1) with 2 by reflexivity; lra)
      ltac:(rewrite Rabs_pos_eq by lra; replace (bpow radix2 1) with 2 by reflexivity; lra)
      ltac:(lia) ltac:(lia) ltac:(lia) Dp).
    destruct (two_prod64 y (ln_r k)) as [p q]. cbn [fst snd] in PF |- *. subst p.
    unfold vsub, vsplat, vmul. cbv beta.
    assert (FP : fst (vtwo_prod fma (fst (ll_reduce x)) (ll_rvec x)) i = fmul y (ln_r k))
      by (unfold vtwo_prod; cbn [fst]; unfold vmul; rewrite Y, Rl; reflexivity).
    rewrite FP. reflexivity. }
  assert (Dom : B zh = 0 \/ bpow radix2 (-64) <= Rabs (B zh)).
  { destruct Zc as [[Z _] | G]; [left; exact Z | right].
    apply Rle_trans with (bpow radix2 (-63)); [apply bpow_le; lia | exact G]. }
  assert (Bd : Rabs (B zh) <= bpow radix2 (-7)).
  { rewrite Dz. apply rnd_bound; [apply fmt_pow; lia | ].
    replace (bpow radix2 (-7)) with (/128) by (compute; reflexivity). exact Bz. }
  pose proof (ll_poly_ok fma (ll_zvec fma x) zh zl i (f_equal fst ZL) (f_equal snd ZL) Fzh Dom Bd) as Pz.
  pose proof (f_equal fst Pz) as P1. pose proof (f_equal snd Pz) as P2. cbn [fst snd] in P1, P2.
  assert (Sh : lf_ln_y y k =
    let '(a', b') := two_sum64 (fst (lf_neg_ln_r k)) (snd (lf_neg_ln_r k)) in
    add64 a' b' (fst (lf_reduced_poly y k)) (snd (lf_reduced_poly y k))).
  { unfold lf_ln_y, lf_table_pair. destruct (lf_neg_ln_r k) as [h l]. cbn [fst snd].
    destruct (two_sum64 h l) as [a' b']. destruct (lf_reduced_poly y k) as [c d]. reflexivity. }
  rewrite Sh. unfold ll_ly. rewrite (ly_lane _ _ _ i). unfold ll_lookup.
  rewrite Idx, Nat2Z.id, P1, P2.
  unfold lf_reduced_poly. rewrite RZ.
  destruct (two_sum64 (fst (lf_neg_ln_r k)) (snd (lf_neg_ln_r k))) as [a' b']. reflexivity.
Qed.

(** * The accepted value *)

(** The relative test on a normalized pair within [2^-63] of a value in
    [[2^-57, 1600]] is the scalar rounding test. *)
Lemma radix_accept h l v : finite h -> finite l -> B h = rndF (B h + B l) ->
  bpow radix2 (-57) <= Rabs v <= 1600 ->
  Rabs (B h + B l - v) <= /2^63 * Rabs v ->
  lane_relative h l lf_eps = match decide_with h l lf_eps with Some _ => true | None => false end.
Proof.
  intros Fh Fl D V E.
  assert (Small : Rabs (B h + B l) <= 2048).
  { pose proof (Rabs_triang_inv (B h + B l) v). pose proof (Rabs_pos v).
    assert (Ep : 0 <= /2^63 <= /100) by (split; interval). nra. }
  assert (Large : bpow radix2 (-58) <= Rabs (B h + B l)).
  { pose proof (Rabs_triang_inv v (B h + B l)) as T; rewrite Rabs_minus_sym in T.
    assert (Half : bpow radix2 (-58) = bpow radix2 (-57) / 2) by (bpow_num; field).
    assert (Ep : 0 <= /2^63 <= /100) by (split; interval).
    pose proof (bpow_gt_0 radix2 (-57)); pose proof (Rabs_pos v); nra. }
  assert (H : bpow radix2 (-900) <= Rabs (B h) <= bpow radix2 1000).
  { rewrite D; split.
    - apply Rle_trans with (bpow radix2 (-58)); [apply bpow_le; lia | ].
      apply abs_round_ge_generic; [exact _ | exact _ | apply (fmt_pow (-58)); lia | exact Large].
    - apply Rle_trans with (bpow radix2 11); [ | apply bpow_le; lia].
      apply abs_round_le_generic; [exact _ | exact _ | apply (fmt_pow 11); lia | exact Small]. }
  apply lane_relative_eq; [exact Fh | exact (proj1 H) | ].
  apply Rle_lt_trans with (bpow radix2 1000); [exact (proj2 H) | apply bpow_lt; lia].
Qed.

Lemma decide_hi h l eps v : decide_with h l eps = Some v -> v = h.
Proof. exact (decide_with_hi h l eps v). Qed.

(** The word returned, given the scalar fast value the lane computed. *)
Lemma rx_gen fast accurate (v : dwv) i x h l :
  radix_special x = None -> (fst v i, snd v i) = (h, l) -> fast x = decide_with h l lf_eps ->
  lane_relative (fst v i) (snd v i) lf_eps = (match fast x with Some _ => true | None => false end) ->
  (if lane_relative (fst v i) (snd v i) lf_eps then fst v i else radix_entry fast accurate x)
  = radix_entry fast accurate x.
Proof.
  intros Sp V F LR. injection V as V1 V2. rewrite V1, V2 in LR. rewrite V1, V2. rewrite LR.
  unfold radix_entry. rewrite Sp. destruct (fast x) as [r | ] eqn:Fa; [ | reflexivity].
  symmetry. exact (decide_with_hi _ _ _ _ (eq_sym F)).
Qed.

(** * The reciprocal's lanes *)

Lemma rx_recip10_lane i : (fst rx_recip10 i, snd rx_recip10 i) = inv_ln10_dw.
Proof. exact (vtwo_sum_lane (vsplat inv_ln10_hi) (vsplat inv_ln10_lo) i). Qed.
Lemma rx_recip2_lane i : (fst rx_recip2 i, snd rx_recip2 i) = inv_ln2_dw.
Proof. exact (vtwo_sum_lane (vsplat inv_ln2_hi) (vsplat inv_ln2_lo) i). Qed.
Local Opaque rx_recip10 rx_recip2 inv_ln10_dw inv_ln2_dw.

(** * [log10] *)

Lemma rx_value10_lane fma xs i : finite (xs i) -> 0 < B (xs i) ->
  (fst (rx_value10 fma xs) i, snd (rx_value10 fma xs) i) = log10_fast_value (xs i).
Proof.
  intros Fx Px.
  pose proof (ll_fb_ln_ok fma xs i Fx Px) as FB.
  pose proof (lf_ln_fast_value_ok (xs i) Fx Px) as LV.
  pose proof (radix_ln_fast_grid (xs i) Fx Px) as G.
  pose proof inv_ln10_dw_ok as C. pose proof inv_ln10_pair_grid as CG.
  unfold rx_value10, log10_fast_value.
  destruct (lf_ln_fast_value (xs i)) as [xh xl] eqn:LF. try rewrite LF in FB.
  destruct LV as [Fxh [Fxl [Dx [Xh [Xl E]]]]]. destruct G as [Gxh Gxl].
  pose proof (rx_recip10_lane i) as Rc.
  destruct inv_ln10_dw as [ch cl] eqn:IC. destruct C as [Fch [Fcl [Dc Vc]]]. destruct CG as [Gch Gcl].
  assert (Size : Rabs (B ch + B cl) <= 2) by (rewrite Vc, inv_ln10_hi_val, inv_ln10_lo_val; interval).
  destruct (radix_pair_size ch cl Dc Size) as [Ch Cl].
  pose proof (f_equal fst Rc) as R1. pose proof (f_equal snd Rc) as R2. cbn [fst snd] in R1, R2.
  assert (FBh : fst (ll_fb_ln fma xs) i = xh) by exact (f_equal fst FB).
  assert (FBl : snd (ll_fb_ln fma xs) i = xl) by exact (f_equal snd FB).
  assert (H1 : finite (fst (ll_fb_ln fma xs) i)) by (rewrite FBh; exact Fxh).
  assert (H2 : finite (fst rx_recip10 i)) by (rewrite R1; exact Fch).
  assert (H3 : Rabs (B (fst (ll_fb_ln fma xs) i)) <= bpow radix2 11) by (rewrite FBh; bpow_num; lra).
  assert (H4 : Rabs (B (fst rx_recip10 i)) <= bpow radix2 2) by (rewrite R1; bpow_num; lra).
  assert (H5 : in_two_prod_domain (B (fst (ll_fb_ln fma xs) i)) (B (fst rx_recip10 i)))
    by (rewrite FBh, R1; exact (radix_scale_domain _ _ Gxh Gch)).
  pose proof (vmul_dw_lane fma (ll_fb_ln fma xs) rx_recip10 i 11 2 H1 H2 H3 H4 ltac:(lia) ltac:(lia) ltac:(lia) H5) as M.
  transitivity (mul64 (fst (ll_fb_ln fma xs) i) (snd (ll_fb_ln fma xs) i) (fst rx_recip10 i) (snd rx_recip10 i));
    [exact M | rewrite FBh, FBl, R1, R2; reflexivity].
Qed.

Lemma rx_value10_bounds fma xs i : finite (xs i) -> 0 < B (xs i) -> B (xs i) <> 1 ->
  let '(h, l) := (fst (rx_value10 fma xs) i, snd (rx_value10 fma xs) i) in
  lane_relative h l lf_eps = match log10_fast (xs i) with Some _ => true | None => false end.
Proof.
  intros Fx Px Nx. rewrite (rx_value10_lane fma xs i Fx Px).
  pose proof (log10_fast_value_bounded (xs i) Fx Px) as P.
  unfold log10_fast. destruct (log10_fast_value (xs i)) as [h l]. destruct P as [Fh [Fl [D E]]].
  apply (radix_accept h l (ln (B (xs i)) / ln 10) Fh Fl D); [ | exact E].
  apply radix_log_range; try assumption; split; interval.
Qed.

Theorem log10_lanes_ok fma x i : log10_out fma x i = log10_entry (x i).
Proof.
  unfold log10_out, rx_out. cbv beta zeta.
  destruct (rx_active x i) eqn:Mi; [ | rewrite andb_false_r; reflexivity].
  rewrite andb_true_r.
  destruct (rx_active_facts x i Mi) as [Fx [Px Nx]].
  assert (Xin : vselect (rx_active x) x (vsplat ll_two) i = x i) by (unfold vselect; rewrite Mi; reflexivity).
  pose proof (rx_value10_bounds fma (vselect (rx_active x) x (vsplat ll_two)) i ltac:(rewrite Xin; exact Fx)
    ltac:(rewrite Xin; exact Px) ltac:(rewrite Xin; exact Nx)) as A.
  pose proof (rx_value10_lane fma (vselect (rx_active x) x (vsplat ll_two)) i ltac:(rewrite Xin; exact Fx)
    ltac:(rewrite Xin; exact Px)) as V.
  rewrite Xin in A, V. cbv beta iota zeta in A.
  rewrite ll_relative_lane.
  unfold log10_entry.
  destruct (log10_fast_value (x i)) as [h l] eqn:LV.
  exact (rx_gen log10_fast log10_accurate_result _ i (x i) h l
    (radix_regular_screen (x i) Fx Px Nx) V (ltac:(unfold log10_fast; rewrite LV; reflexivity)) A).
Qed.

(** * [log2] *)

Lemma rx_fe_zero e : (Z.abs e <= 1074)%Z ->
  (bits_of_b64 (LnAccurate.fe e) =? 0)%Z = (e =? 0)%Z.
Proof.
  intros E. destruct (Z.eqb_spec e 0) as [Z | N].
  - subst. vm_compute. reflexivity.
  - destruct (LnAccurate.fe_ok e ltac:(lia)) as [Ff Bv].
    destruct (Z.eqb (bits_of_b64 (LnAccurate.fe e)) 0) eqn:Q; [ | first [reflexivity | (symmetry; exact (proj2 (Z.eqb_neq _ _) N))]].
    exfalso. apply Z.eqb_eq in Q.
    assert (Rt : b64_of_bits (bits_of_b64 (LnAccurate.fe e)) = LnAccurate.fe e)
      by exact (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl (LnAccurate.fe e)).
    rewrite Q in Rt. pose proof (f_equal B Rt) as BE.
    assert (Z0 : B (b64_of_bits 0) = 0) by exact ExpFast.c_zero_val.
    rewrite Z0, Bv in BE. apply N. apply eq_IZR. rewrite <- BE. reflexivity.
Qed.

Lemma rx_value2_lane fma xs i : finite (xs i) -> 0 < B (xs i) ->
  (fst (rx_value2 fma xs) i, snd (rx_value2 fma xs) i) = log2_fast_value (xs i).
Proof.
  intros Fx Px.
  pose proof (LnReduction.reduce_ok (xs i) Fx Px) as R.
  unfold log2_fast_value.
  destruct (LnReduction.reduce (xs i)) as [[[e k] y] r] eqn:Red.
  destruct R as [I [Er [Fy [Y [Gy [V E]]]]]].
  destruct (ll_ly_ok fma xs i e k y r Fx Px Red) as [LY ER].
  pose proof (lf_ln_y_ok y k I Fy Y Gy) as L. pose proof (radix_ln_y_grid y k I Fy Y Gy) as G.
  pose proof (rx_recip2_lane i) as Rc.
  pose proof inv_ln2_dw_ok as C. pose proof inv_ln2_pair_grid as CG.
  destruct (lf_ln_y y k) as [xh xl] eqn:LNY.
  destruct L as [Fxh [Fxl [Dx [Xh [Xl Error]]]]]. destruct G as [Gxh Gxl].
  destruct inv_ln2_dw as [ch cl] eqn:IC. destruct C as [Fch [Fcl [Dc Vc]]]. destruct CG as [Gch Gcl].
  assert (Size : Rabs (B ch + B cl) <= 2) by (rewrite Vc, inv_ln2_hi_val, inv_ln2_lo_val; interval).
  destruct (radix_pair_size ch cl Dc Size) as [Ch Cl].
  pose proof (f_equal fst Rc) as R1. pose proof (f_equal snd Rc) as R2. cbn [fst snd] in R1, R2.
  pose proof (f_equal fst LY) as LYh. pose proof (f_equal snd LY) as LYl. cbn [fst snd] in LYh, LYl.
  assert (H1 : finite (fst (ll_ly fma xs) i)) by (rewrite LYh; exact Fxh).
  assert (H2 : finite (fst rx_recip2 i)) by (rewrite R1; exact Fch).
  assert (H3 : Rabs (B (fst (ll_ly fma xs) i)) <= bpow radix2 11) by (rewrite LYh; bpow_num; lra).
  assert (H4 : Rabs (B (fst rx_recip2 i)) <= bpow radix2 2) by (rewrite R1; bpow_num; lra).
  assert (H5 : in_two_prod_domain (B (fst (ll_ly fma xs) i)) (B (fst rx_recip2 i)))
    by (rewrite LYh, R1; exact (radix_scale_domain _ _ Gxh Gch)).
  pose proof (vmul_dw_lane fma (ll_ly fma xs) rx_recip2 i 11 2 H1 H2 H3 H4 ltac:(lia) ltac:(lia) ltac:(lia) H5) as M.
  assert (W : (fst (vmul_dw fma (ll_ly fma xs) rx_recip2) i, snd (vmul_dw fma (ll_ly fma xs) rx_recip2) i)
    = mul64 xh xl ch cl).
  { transitivity (mul64 (fst (ll_ly fma xs) i) (snd (ll_ly fma xs) i) (fst rx_recip2 i) (snd rx_recip2 i));
      [exact M | rewrite LYh, LYl, R1, R2; reflexivity]. }
  unfold rx_value2. cbv zeta.
  assert (ZE : veq_u (vto_bits (snd (ll_reduce xs))) (usplat 0) i = (e =? 0)%Z).
  { unfold veq_u, vto_bits, usplat. rewrite ER. exact (rx_fe_zero e ltac:(lia)). }
  cbn [fst snd]. unfold vselect. rewrite ZE.
  destruct (Z.eqb e 0) eqn:Z0.
  - exact W.
  - assert (Rl : (fst (vadd_dw (snd (ll_reduce xs), vsplat rx_zero) (vmul_dw fma (ll_ly fma xs) rx_recip2)) i,
                  snd (vadd_dw (snd (ll_reduce xs), vsplat rx_zero) (vmul_dw fma (ll_ly fma xs) rx_recip2)) i)
      = add64 (LnAccurate.fe e) ExpFast.c_zero (fst (vmul_dw fma (ll_ly fma xs) rx_recip2) i)
                (snd (vmul_dw fma (ll_ly fma xs) rx_recip2) i)).
    { rewrite vadd_dw_lane. cbn [fst snd]. unfold vsplat. rewrite ER. reflexivity. }
    rewrite Rl. pose proof (f_equal fst W) as W1. pose proof (f_equal snd W) as W2. cbn [fst snd] in W1, W2.
    rewrite W1, W2. destruct (mul64 xh xl ch cl) as [wh wl]. reflexivity.
Qed.

Lemma rx_value2_bounds fma xs i : finite (xs i) -> 0 < B (xs i) -> B (xs i) <> 1 ->
  lane_relative (fst (rx_value2 fma xs) i) (snd (rx_value2 fma xs) i) lf_eps =
  match log2_fast (xs i) with Some _ => true | None => false end.
Proof.
  intros Fx Px Nx. pose proof (rx_value2_lane fma xs i Fx Px) as V.
  pose proof (log2_fast_value_bounded (xs i) Fx Px) as P.
  unfold log2_fast. destruct (log2_fast_value (xs i)) as [h l]. destruct P as [Fh [Fl [D E]]].
  pose proof (f_equal fst V) as V1. pose proof (f_equal snd V) as V2. cbn [fst snd] in V1, V2.
  rewrite V1, V2.
  apply (radix_accept h l (ln (B (xs i)) / ln 2) Fh Fl D); [ | exact E].
  apply radix_log_range; try assumption; split; interval.
Qed.

Theorem log2_lanes_ok fma x i : log2_out fma x i = log2_entry (x i).
Proof.
  unfold log2_out, rx_out. cbv beta zeta.
  destruct (rx_active x i) eqn:Mi; [ | rewrite andb_false_r; reflexivity].
  rewrite andb_true_r.
  destruct (rx_active_facts x i Mi) as [Fx [Px Nx]].
  assert (Xin : vselect (rx_active x) x (vsplat ll_two) i = x i) by (unfold vselect; rewrite Mi; reflexivity).
  pose proof (rx_value2_bounds fma (vselect (rx_active x) x (vsplat ll_two)) i ltac:(rewrite Xin; exact Fx)
    ltac:(rewrite Xin; exact Px) ltac:(rewrite Xin; exact Nx)) as A.
  pose proof (rx_value2_lane fma (vselect (rx_active x) x (vsplat ll_two)) i ltac:(rewrite Xin; exact Fx)
    ltac:(rewrite Xin; exact Px)) as V.
  rewrite Xin in A, V.
  rewrite ll_relative_lane.
  unfold log2_entry.
  destruct (log2_fast_value (x i)) as [h l] eqn:LV.
  exact (rx_gen log2_fast log2_accurate_result _ i (x i) h l
    (radix_regular_screen (x i) Fx Px Nx) V (ltac:(unfold log2_fast; rewrite LV; reflexivity)) A).
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem log2_slice_ok fma pad plan xs :
  LaneDriver.drive (log2_entry) pad
    (fun _ x => log2_out fma x) plan xs
  = List.map (log2_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i _. apply log2_lanes_ok.
Qed.

Theorem log10_slice_ok fma pad plan xs :
  LaneDriver.drive (log10_entry) pad
    (fun _ x => log10_out fma x) plan xs
  = List.map (log10_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i _. apply log10_lanes_ok.
Qed.
