(** [asinh]'s lane kernel ([crates/morphiq-numerics/src/asinh/lanes.rs]): on
    every lane, the word it returns is [asinh_entry] of the lane's argument.

    A lane the screen rejects (a NaN, [|x| <= ASINH_IS_X], [|x| = inf]) takes the
    scalar function's word, as does a lane the relative test does not accept.
    The others run the series, the logarithm of [x + sqrt (x^2 + 1)] or the large
    form of [asinh_fast], each lane's words the scalar's ([ah_series_lane],
    [ah_log_lane], [ah_large_lane]); the relative test is the scalar rounding
    test on the fast value's high word ([radix_accept], with [asinh_fast_ok]);
    and the sign is or'd into the encoding. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft IEEE64Sqrt Encodings Grid RoundingCore RoundingTest LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
From Interval Require Import Tactic.
Require Import Ln1pLemmas LnFastTables LnFastValue AsinTables AsinKernel AsinSqrtStep AsinSegment AsinNormal AsinRecip AsinPath AsinEntry AsinhWithin AsinhOps AsinhRoot AsinhTables AsinhKernel AsinhConst AsinhAccurate AsinhFast AsinhLog
  LaneLn LaneLnFallback LaneLnTop LaneLn1p LaneLogRadix.
Open Scope R_scope.

(** * The model *)

Definition vsqrt (a : vec) : vec := fun i => fsqrt (a i).

Definition ah_c (k : Z) : f64 := aw (nth (Z.to_nat k) asinh_poly0 0%Z).

(** [series]. *)
Definition ah_series (a : vec) : dwv :=
  let a2 := vshare (vmul a a) in
  let p := vadd (vsplat (ah_c 0)) (vmul a2 (vadd (vsplat (ah_c 1)) (vmul a2 (vadd (vsplat (ah_c 2)) (vmul a2 (vsplat (ah_c 3))))))) in
  vadd_f64 (a, vsplat asin_zero) (vmul (vmul a a2) p).

(** [logarithm], in its four stages. *)
Section Lanes.
Variable fma : bool.

Definition ah_u (a : vec) : dwv :=
  let sp := vtwo_prod fma a a in
  vadd_f64 (vtwo_sum (vsplat asin_one) (fst sp)) (snd sp).

Definition ah_s (u : dwv) : dwv :=
  let root := vsqrt (fst u) in
  let rp := vtwo_prod fma root root in
  let residual := vadd (vsub (vsub (fst u) (fst rp)) (snd rp)) (snd u) in
  vtwo_sum root (vdiv residual (vmul (vsplat asin_two) root)).

Definition ah_v (a : vec) (s : dwv) : dwv := vadd_f64 (vtwo_sum a (fst s)) (snd s).

Definition ah_final (v : dwv) : dwv := vadd_f64 (ll_fb_ln fma (fst v)) (vdiv (snd v) (fst v)).

Definition ah_log (a : vec) : dwv := ah_final (ah_v a (ah_s (ah_u a))).

(** [large]. *)
Definition ah_large (a : vec) : dwv :=
  vadd_f64 (vadd_dw (ll_fb_ln fma a) (vtwo_sum (vsplat (aw (fst asinh_ln2))) (vsplat (aw (snd asinh_ln2)))))
           (vdiv (vdiv (vsplat asinh_quarter) a) a).

(** The words the kernel holds before the test. *)
Definition ah_sign_bit : Z := 2 ^ 63.

Definition ah_live (a : vec) : vmask :=
  vand_m (vlt (vsplat asinh_is_x) a) (vlt a (vsplat asinh_infinity)).
Definition ah_small (a : vec) : vmask := vand_m (ah_live a) (vlt a (vsplat asinh_two_m7)).
Definition ah_big (a : vec) : vmask := vand_m (ah_live a) (vle (vsplat asinh_two_28) a).
Definition ah_middle (a : vec) : vmask :=
  vand_m (ah_live a) (vnot_m (fun i => orb (ah_small a i) (ah_big a i))).

Definition ah_dummy : f64 := aw 0x41d0000000000000.

Definition ah_y (a : vec) : dwv :=
  let y0 := (vsplat asin_one, vsplat asin_zero) in
  let s := ah_series (vselect (ah_small a) a (vsplat asin_one)) in
  let y1 := (vselect (ah_small a) (fst s) (fst y0), vselect (ah_small a) (snd s) (snd y0)) in
  let m := ah_log (vselect (ah_middle a) a (vsplat asin_one)) in
  let y2 := (vselect (ah_middle a) (fst m) (fst y1), vselect (ah_middle a) (snd m) (snd y1)) in
  let b := ah_large (vselect (ah_big a) a (vsplat ah_dummy)) in
  (vselect (ah_big a) (fst b) (fst y2), vselect (ah_big a) (snd b) (snd y2)).

Definition asinh_out (x : vec) (i : nat) : f64 :=
  let a := vabs x in
  let y := ah_y a in
  if andb (ll_relative y asinh_eps i) (ah_live a i)
  then vto_float (vor_u (vto_bits (fst y)) (vand_u (vto_bits x) (usplat ah_sign_bit))) i
  else asinh_entry (x i).
End Lanes.

(** * Lanes of the pieces *)

Local Opaque fadd fsub fmul fdiv fsqrt two_sum64 add64 add_f64_64 two_prod64 fast_two_sum64.

Lemma ah_series_lane a i : (fst (ah_series a) i, snd (ah_series a) i) = asinh_series (a i).
Proof. reflexivity. Qed.

Lemma ah_large_lane fma a i : finite (a i) -> 0 < B (a i) ->
  (fst (ah_large fma a) i, snd (ah_large fma a) i) = asinh_large (a i).
Proof.
  intros Fx Px. pose proof (ll_fb_ln_ok fma a i Fx Px) as FB.
  unfold asinh_large.
  destruct (lf_ln_fast_value (a i)) as [lh ll] eqn:E.
  try rewrite E in FB. pose proof (f_equal fst FB) as H1. pose proof (f_equal snd FB) as H2. cbn [fst snd] in H1, H2.
  assert (Sk : forall lh' ll', fst (ll_fb_ln fma a) i = lh' -> snd (ll_fb_ln fma a) i = ll' ->
    (fst (ah_large fma a) i, snd (ah_large fma a) i) =
    let '(ch, cl) := two_sum64 (aw (fst asinh_ln2)) (aw (snd asinh_ln2)) in
    let '(sh, sl) := add64 lh' ll' ch cl in
    add_f64_64 sh sl (fdiv (fdiv asinh_quarter (a i)) (a i))).
  { intros lh' ll' E1 E2. rewrite <- E1, <- E2. reflexivity. }
  rewrite (Sk lh ll H1 H2). reflexivity.
Qed.

Lemma ah_u_lane fma a i sqe : snd (vtwo_prod fma a a) i = sqe ->
  (fst (ah_u fma a) i, snd (ah_u fma a) i) =
  let sq := fmul (a i) (a i) in
  let '(h1, l1) := two_sum64 asin_one sq in add_f64_64 h1 l1 sqe.
Proof. intros E. unfold ah_u. rewrite <- E. reflexivity. Qed.

Lemma ah_s_lane fma u i uh ul rse : fst u i = uh -> snd u i = ul ->
  snd (vtwo_prod fma (vsqrt (fst u)) (vsqrt (fst u))) i = rse ->
  (fst (ah_s fma u) i, snd (ah_s fma u) i) =
  let root := fsqrt uh in
  let rs := fmul root root in
  let residual := fadd (fsub (fsub uh rs) rse) ul in
  two_sum64 root (fdiv residual (fmul asin_two root)).
Proof. intros H1 H2 H3. unfold ah_s. rewrite <- H3. cbn zeta. unfold vsqrt. rewrite <- H1, <- H2. reflexivity. Qed.

Lemma ah_v_lane a s i sh sl : fst s i = sh -> snd s i = sl ->
  (fst (ah_v a s) i, snd (ah_v a s) i) =
  let '(p, q) := two_sum64 (a i) sh in add_f64_64 p q sl.
Proof. intros H1 H2. unfold ah_v. rewrite <- H1, <- H2. reflexivity. Qed.

Lemma ah_final_lane fma v i vh vl : fst v i = vh -> snd v i = vl -> finite vh -> 0 < B vh ->
  (fst (ah_final fma v) i, snd (ah_final fma v) i) =
  let '(lh, ll) := lf_ln_fast_value vh in add_f64_64 lh ll (fdiv vl vh).
Proof.
  intros H1 H2 Fv Pv. pose proof (ll_fb_ln_ok fma (fst v) i ltac:(rewrite H1; exact Fv) ltac:(rewrite H1; exact Pv)) as FB.
  rewrite H1 in FB.
  destruct (lf_ln_fast_value vh) as [lh ll] eqn:E. try rewrite E in FB.
  pose proof (f_equal fst FB) as G1. pose proof (f_equal snd FB) as G2. cbn [fst snd] in G1, G2.
  assert (Sk : forall lh' ll', fst (ll_fb_ln fma (fst v)) i = lh' -> snd (ll_fb_ln fma (fst v)) i = ll' ->
    (fst (ah_final fma v) i, snd (ah_final fma v) i) = add_f64_64 lh' ll' (fdiv (snd v i) (fst v i))).
  { intros lh' ll' E1 E2. rewrite <- E1, <- E2. reflexivity. }
  rewrite (Sk lh ll G1 G2), H1, H2. reflexivity.
Qed.

(** * The logarithm's intermediate words *)

Lemma sqrt_facts uh : finite uh -> 1 <= B uh -> B uh <= bpow radix2 57 ->
  finite (fsqrt uh) /\ 1 <= B (fsqrt uh) /\ B (fsqrt uh) <= bpow radix2 29.
Proof.
  intros Fu L U. destruct (sqrt_ieee uh) as [E Fs].
  assert (F : finite (fsqrt uh)) by (apply Fs; split; [exact Fu | lra]).
  change (bpow radix2 57) with 144115188075855872 in U.
  split; [exact F | rewrite E; split].
  - apply Rle_trans with (bpow radix2 0); [simpl; lra | apply rndF_ge_bpow; [lia | ]].
    simpl. apply Rle_trans with (sqrt 1); [rewrite sqrt_1; lra | apply sqrt_le_1_alt; lra].
  - apply rnd_le_pow; [lia | ].
    change (bpow radix2 29) with 536870912.
    apply Rle_trans with (sqrt (536870912 * 536870912)); [apply sqrt_le_1_alt; nra | rewrite sqrt_square; lra].
Qed.

Lemma square_domain r : 1 <= r -> in_two_prod_domain r r.
Proof.
  intros H. right. rewrite Rabs_pos_eq by nra.
  apply Rle_trans with (bpow radix2 0); [apply bpow_le; lia | simpl; nra].
Qed.

(** The high word of [v = x + sqrt (x^2 + 1)] is finite and at least 1, which
    puts it in [ln]'s fallback's domain. *)
Lemma log_v_facts x sq sqe h1 l1 uh ul rs rse sh sl a b vh vl :
  finite x -> bpow radix2 (-7) <= B x -> B x < bpow radix2 28 ->
  two_prod64 x x = (sq, sqe) -> two_sum64 asin_one sq = (h1, l1) -> add_f64_64 h1 l1 sqe = (uh, ul) ->
  two_prod64 (fsqrt uh) (fsqrt uh) = (rs, rse) ->
  two_sum64 (fsqrt uh) (fdiv (fadd (fsub (fsub uh rs) rse) ul) (fmul asin_two (fsqrt uh))) = (sh, sl) ->
  two_sum64 x sh = (a, b) -> add_f64_64 a b sl = (vh, vl) ->
  finite vh /\ 1 <= B vh.
Proof.
  intros Fx L U E1 E2 E3 E4 E5 E6 E7.
  pose proof (stage_u x Fx L U) as SU. rewrite E1, E2, E3 in SU. cbv iota in SU.
  destruct SU as [Fuh [Ful [Dwu [Hu1 [Hu2 [eu [Heu Hsum]]]]]]].
  pose proof bp105 as Hb105.
  assert (Hxx : / 16384 <= B x * B x < 72057594037927936).
  { rewrite bp_m7 in L. rewrite bp28 in U. split.
    - assert (/ 128 * / 128 <= B x * B x) by (apply Rmult_le_compat; lra). lra.
    - assert (B x * B x <= B x * 268435456) by (apply Rmult_le_compat_l; lra). lra. }
  destruct Hxx as [Hxx1 Hxx2].
  apply Rabs_le_inv in Heu. destruct Heu as [Heu1 Heu2].
  assert (Hp1 : (1 + B x * B x) * (- 2.5e-32) <= (1 + B x * B x) * eu) by (apply Rmult_le_compat_l; lra).
  assert (Hp2 : (1 + B x * B x) * eu <= (1 + B x * B x) * 2.5e-32) by (apply Rmult_le_compat_l; lra).
  assert (Hu_lo : 1 <= B uh + B ul) by (rewrite Hsum; lra).
  assert (Hu_hi : B uh + B ul <= bpow radix2 58) by (rewrite Hsum; change (bpow radix2 58) with 288230376151711744; lra).
  pose proof (stage_root uh ul Fuh Ful Dwu Hu1 Hu2 Hu_lo Hu_hi) as SR. cbv zeta in SR.
  rewrite E4, E5 in SR. cbv iota in SR.
  destruct SR as [Fsh [Fsl [Dws [Hsh30 [w [Hww [Hw1 [Hw2 Hs]]]]]]]].
  set (sv := B sh + B sl) in *.
  apply Rabs_le_inv in Hs. destruct Hs as [Hs1 Hs2].
  change (bpow radix2 29) with 536870912 in Hw2.
  assert (Hsvw : sv <= 1.0001 * w /\ 0.9999 * w <= sv) by (split; lra).
  destruct Hsvw as [Hsv1 Hsv2].
  assert (Hsl : Rabs (B sl) <= bpow radix2 31).
  { apply Rabs_le_inv in Hsh30. destruct Hsh30 as [Hsh1 Hsh2]. change (bpow radix2 31) with 2147483648. change (bpow radix2 30) with 1073741824 in Hsh1, Hsh2. apply Rabs_le. split; unfold sv in *; lra. }
  assert (Hx1020 : Rabs (B x) <= bpow radix2 1020).
  { rewrite Rabs_pos_eq by (rewrite bp_m7 in L; lra). apply Rle_trans with (bpow radix2 28); [lra | apply bpow_le; lia]. }
  assert (Hsh1020 : Rabs (B sh) <= bpow radix2 1020) by (apply Rle_trans with (bpow radix2 30); [exact Hsh30 | apply bpow_le; lia]).
  pose proof (two_sum_ieee x sh Fx Fsh Hx1020 Hsh1020) as TS2. rewrite E6 in TS2. cbv beta iota in TS2.
  destruct TS2 as [Fa [Fb [Ea Esab]]].
  assert (Hsh_pos : 1 / 2 <= B sh).
  { rewrite Dws. apply Rle_trans with (bpow radix2 (-1)); [rewrite bp1; lra | apply rndF_ge_bpow; [lia | rewrite bp1; unfold sv in *; lra]]. }
  assert (Ha_lo : 1 / 2 <= B a).
  { rewrite Ea. apply Rle_trans with (bpow radix2 (-1)); [rewrite bp1; lra | apply rndF_ge_bpow; [lia | rewrite bp1; rewrite bp_m7 in L; lra]]. }
  assert (Ha_hi : B a <= bpow radix2 31).
  { rewrite Ea. apply rnd_le_pow; [lia | ]. apply Rabs_le_inv in Hsh30. destruct Hsh30 as [_ Hsh2].
    change (bpow radix2 31) with 2147483648. change (bpow radix2 30) with 1073741824 in Hsh2. rewrite bp28 in U. lra. }
  assert (Dwa : B a = rndF (B a + B b)) by (rewrite Esab; exact Ea).
  assert (Hb_a : Rabs (B b) <= bpow radix2 (-52) * Rabs (B a)).
  { apply lo_bound; [ | exact Dwa]. rewrite Rabs_pos_eq by lra.
    apply Rle_trans with (1 / 2); [apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | rewrite bp1; lra] | exact Ha_lo]. }
  assert (Hb_b : Rabs (B b) <= 1).
  { rewrite (Rabs_pos_eq (B a)) in Hb_a by lra. rewrite bp_m52 in Hb_a. change (bpow radix2 31) with 2147483648 in Ha_hi.
    assert (/ 4503599627370496 * B a <= / 4503599627370496 * 2147483648) by (apply Rmult_le_compat_l; lra). lra. }
  assert (Ha1018 : Rabs (B a) <= bpow radix2 1018) by (rewrite Rabs_pos_eq by lra; apply Rle_trans with (bpow radix2 31); [exact Ha_hi | apply bpow_le; lia]).
  assert (Hb1018 : Rabs (B b) <= bpow radix2 1018) by (apply Rle_trans with 1; [exact Hb_b | apply Rle_trans with (bpow radix2 0); [simpl; lra | apply bpow_le; lia]]).
  assert (Hsl1018 : Rabs (B sl) <= bpow radix2 1018) by (apply Rle_trans with (bpow radix2 31); [exact Hsl | apply bpow_le; lia]).
  pose proof (add_f64_ieee a b sl Fa Fb Fsl Dwa Ha1018 Hb1018 Hsl1018) as AF2.
  pose proof (add_f64_normalized_ieee a b sl Fa Fb Fsl Dwa Ha1018 Hb1018 Hsl1018) as AFN2.
  rewrite E7 in AF2, AFN2. cbv beta iota in AF2, AFN2.
  destruct AF2 as [Fvh [Fvl Bd2]]. destruct AFN2 as [_ [_ Dwv]].
  assert (Hq105 : 2 * bpow radix2 (- prec) ^ 2 = bpow radix2 (-105)).
  { replace (- prec)%Z with (-53)%Z by reflexivity. rewrite bp_m53. bpow_num. simpl. field. }
  rewrite Hq105 in Bd2.
  assert (HP : B a + B b + B sl = B x + sv) by (rewrite Esab; unfold sv; lra).
  assert (HXs : 1.007 <= B x + sv) by (rewrite bp_m7 in L; lra).
  set (P := B a + B b + B sl) in *.
  set (ev := (B vh + B vl - P) / P) in *.
  assert (HP0 : P <> 0) by lra.
  assert (Hev : B vh + B vl = (B x + sv) * (1 + ev)) by (rewrite <- HP; unfold ev; field; exact HP0).
  assert (Hevb : Rabs ev <= 2.5e-32) by (apply Rle_trans with (bpow radix2 (-105)); [exact Bd2 | exact Hb105]).
  apply Rabs_le_inv in Hevb. destruct Hevb as [Hev1 Hev2].
  assert (Hvsum : 1 <= B vh + B vl) by (rewrite Hev; nra).
  split; [exact Fvh | ].
  rewrite Dwv. apply Rle_trans with (bpow radix2 0); [simpl; lra | apply rndF_ge_bpow; [lia | simpl; lra]].
Qed.

Lemma ah_log_lane fma a i : finite (a i) -> bpow radix2 (-7) <= B (a i) -> B (a i) < bpow radix2 28 ->
  (fst (ah_log fma a) i, snd (ah_log fma a) i) = asinh_logarithm (a i).
Proof.
  intros Fx L U.
  pose proof (stage_u (a i) Fx L U) as SU.
  unfold asinh_logarithm. cbv zeta.
  destruct (two_prod64 (a i) (a i)) as [sq sqe] eqn:E1.
  destruct (two_sum64 asin_one sq) as [h1 l1] eqn:E2.
  destruct (add_f64_64 h1 l1 sqe) as [uh ul] eqn:E3.
  destruct (two_prod64 (fsqrt uh) (fsqrt uh)) as [rs rse] eqn:E4.
  match goal with |- context [two_sum64 (fsqrt uh) ?q] => destruct (two_sum64 (fsqrt uh) q) as [sh sl] eqn:E5 end.
  destruct (two_sum64 (a i) sh) as [p q] eqn:E6.
  destruct (add_f64_64 p q sl) as [vh vl] eqn:E7.
  destruct (lf_ln_fast_value vh) as [lh ll] eqn:E8.
  try rewrite E1, E2, E3 in SU. cbv iota in SU.
  destruct SU as [Fuh [Ful [Dwu [Hu1 [Hu2 _]]]]].
  pose proof (log_v_facts (a i) sq sqe h1 l1 uh ul rs rse sh sl p q vh vl Fx L U E1 E2 E3 E4 E5 E6 E7) as [Fvh Pvh].
  (* the squares *)
  assert (B28 : Rabs (B (a i)) <= bpow radix2 28).
  { rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-7)); lra). lra. }
  assert (Dom1 : in_two_prod_domain (B (a i)) (B (a i))).
  { right. rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-7)); nra). rewrite bp_m7 in L.
    apply Rle_trans with (bpow radix2 (-14)); [apply bpow_le; lia | rewrite bp_m14; nra]. }
  pose proof (vtwo_prod_snd fma 28 28 a a i Fx Fx B28 B28 ltac:(lia) ltac:(lia) ltac:(lia) Dom1) as S1.
  rewrite E1 in S1. cbn [snd] in S1.
  pose proof (two_prod64_fst (a i) (a i)) as Q1. rewrite E1 in Q1. cbn [fst] in Q1.
  pose proof (ah_u_lane fma a i sqe S1) as HU. cbv zeta in HU. rewrite <- Q1, E2, E3 in HU.
  pose proof (f_equal fst HU) as Fu1. pose proof (f_equal snd HU) as Fu2. cbn [fst snd] in Fu1, Fu2.
  (* the root *)
  destruct (sqrt_facts uh Fuh Hu1 Hu2) as [Froot [Rt1 Rt2]].
  assert (Ri : vsqrt (fst (ah_u fma a)) i = fsqrt uh) by (unfold vsqrt; rewrite Fu1; reflexivity).
  assert (B29 : Rabs (B (fsqrt uh)) <= bpow radix2 29) by (rewrite Rabs_pos_eq by lra; exact Rt2).
  pose proof (vtwo_prod_snd fma 29 29 (vsqrt (fst (ah_u fma a))) (vsqrt (fst (ah_u fma a))) i) as S2.
  rewrite Ri in S2.
  pose proof (S2 Froot Froot B29 B29 ltac:(lia) ltac:(lia) ltac:(lia) (square_domain _ Rt1)) as S2'.
  rewrite E4 in S2'. cbn [snd] in S2'.
  pose proof (two_prod64_fst (fsqrt uh) (fsqrt uh)) as Q2. rewrite E4 in Q2. cbn [fst] in Q2.
  pose proof (ah_s_lane fma (ah_u fma a) i uh ul rse Fu1 Fu2 S2') as HS. cbv zeta in HS.
  rewrite <- Q2, E5 in HS.
  pose proof (f_equal fst HS) as Fs1. pose proof (f_equal snd HS) as Fs2. cbn [fst snd] in Fs1, Fs2.
  pose proof (ah_v_lane a (ah_s fma (ah_u fma a)) i sh sl Fs1 Fs2) as HV. rewrite E6, E7 in HV.
  pose proof (f_equal fst HV) as Fv1. pose proof (f_equal snd HV) as Fv2. cbn [fst snd] in Fv1, Fv2.
  assert (Pvh' : 0 < B vh) by lra.
  pose proof (ah_final_lane fma (ah_v a (ah_s fma (ah_u fma a))) i vh vl Fv1 Fv2 Fvh Pvh') as HF.
  rewrite E8 in HF. unfold ah_log. exact HF.
Qed.

(** * The screen *)

Lemma asinh_eps_lf : asinh_eps = lf_eps.
Proof. reflexivity. Qed.

Lemma thr_ge_26' : bpow radix2 (-26) <= B asinh_is_x.
Proof. destruct AsinhConst.is_x_val as [_ V]. rewrite V. bpow_num. interval with (i_prec 100). Qed.

Lemma cmp_fin_inf f (s : bool) : finite f -> fcmp64 f (B754_infinity 53 1024 s) = Some (if s then Gt else Lt).
Proof. intros F. destruct f; try discriminate F; reflexivity. Qed.

Lemma cmp_inf_fin (s : bool) f : finite f -> fcmp64 (B754_infinity 53 1024 s) f = Some (if s then Lt else Gt).
Proof. intros F. destruct f; try discriminate F; reflexivity. Qed.

Lemma live_word w : (flt asinh_is_x w && flt w asinh_infinity)%bool = true ->
  finite w /\ B asinh_is_x < B w.
Proof.
  intros H. apply andb_true_iff in H. destruct H as [Hz Hi].
  destruct AsinhConst.is_x_val as [Fi Vi]. destruct (AsinhConst.is_x_val) as [_ _].
  assert (Pi : 0 < B asinh_is_x) by (rewrite Vi; apply Rmult_lt_0_compat; [apply IZR_lt; lia | apply bpow_gt_0]).
  assert (Inf : asinh_infinity = B754_infinity 53 1024 false) by (vm_compute; reflexivity).
  destruct w as [s | s | s pl Hpl | s mx ex Hx].
  - unfold flt, fcmp64 in Hz. rewrite (Bcompare_correct 53 1024 asinh_is_x (B754_zero 53 1024 s) Fi eq_refl) in Hz.
    change (B (B754_zero 53 1024 s)) with 0 in Hz.
    rewrite (Rcompare_Gt (B asinh_is_x) 0 Pi) in Hz. discriminate.
  - unfold flt in Hz, Hi. rewrite Inf in Hi. rewrite (cmp_fin_inf asinh_is_x s Fi) in Hz.
    destruct s; [discriminate Hz | ]. unfold fcmp64 in Hi. cbn in Hi. discriminate.
  - unfold flt, fcmp64 in Hz. destruct asinh_is_x; discriminate.
  - assert (Fx : finite (B754_finite 53 1024 s mx ex Hx)) by reflexivity.
    unfold flt, fcmp64 in Hz. rewrite (Bcompare_correct 53 1024 _ _ Fi Fx) in Hz.
    destruct (Rcompare_spec (B asinh_is_x) (B (B754_finite 53 1024 s mx ex Hx))) as [L | E | G]; try discriminate.
    split; [exact Fx | exact L].
Qed.

Lemma ah_live_facts a i : ah_live a i = true -> finite (a i) /\ B asinh_is_x < B (a i).
Proof. intros H. exact (live_word (a i) H). Qed.

Lemma fle_flt y x : finite x -> finite y -> fle y x = negb (flt x y).
Proof.
  intros Fx Fy. unfold fle, flt, fcmp64. rewrite (Bcompare_correct 53 1024 y x Fy Fx), (Bcompare_correct 53 1024 x y Fx Fy).
  destruct (Rcompare_spec (B y) (B x)) as [L | E | G].
  - rewrite (Rcompare_Gt (B x) (B y) L). reflexivity.
  - rewrite E. rewrite (Rcompare_Eq (B x) (B x) eq_refl). reflexivity.
  - rewrite (Rcompare_Lt (B x) (B y) G). reflexivity.
Qed.

Lemma ah_abs_scalar x : finite x -> B x <> 0 ->
  b64_abs x = aw (Z.land (bits_of_b64 x) (asin_sign_bit - 1)).
Proof.
  intros Fx Nz. destruct (abs_split x Fx) as [n0 [R0 [Ha [Fa [Na Hs]]]]]. rewrite Ha.
  apply f64_ext.
  - rewrite B_abs. destruct Hs as [[_ E] | [_ E]]; rewrite E.
    + rewrite Rabs_pos_eq by exact Na. reflexivity.
    + rewrite Rabs_Ropp, Rabs_pos_eq by exact Na. reflexivity.
  - rewrite B_abs. now apply Rabs_no_R0.
Qed.

(** * The words before the test *)

Lemma ah_classes a i : ah_live a i = true ->
  (ah_small a i = asinh_lt (a i) asinh_two_m7) /\
  (ah_big a i = negb (asinh_lt (a i) asinh_two_28)) /\
  (ah_middle a i = andb (negb (asinh_lt (a i) asinh_two_m7)) (asinh_lt (a i) asinh_two_28)).
Proof.
  intros Lv. destruct (ah_live_facts a i Lv) as [Fx _].
  destruct AsinhConst.two_28_val as [F28 _].
  assert (Sm : ah_small a i = asinh_lt (a i) asinh_two_m7)
    by (unfold ah_small, vand_m, vlt, vsplat; rewrite Lv; reflexivity).
  assert (Bg : ah_big a i = negb (asinh_lt (a i) asinh_two_28)).
  { unfold ah_big, vand_m, vle, vsplat. rewrite Lv. cbn [andb]. unfold asinh_lt, asin_cmp.
    change (fle asinh_two_28 (a i) = negb (flt (a i) asinh_two_28)). exact (fle_flt _ _ Fx F28). }
  split; [exact Sm | split; [exact Bg | ]].
  unfold ah_middle, vand_m, vnot_m. rewrite Lv, Sm, Bg. cbn [andb].
  destruct (asinh_lt (a i) asinh_two_m7), (asinh_lt (a i) asinh_two_28); reflexivity.
Qed.

Lemma vsel_t m u v i : m i = true -> vselect m u v i = u i.
Proof. intros H. unfold vselect. rewrite H. reflexivity. Qed.
Lemma vsel_f m u v i : m i = false -> vselect m u v i = v i.
Proof. intros H. unfold vselect. rewrite H. reflexivity. Qed.

Lemma ah_y_lane fma a i : ah_live a i = true ->
  (fst (ah_y fma a) i, snd (ah_y fma a) i) = asinh_fast (a i).
Proof.
  intros Lv. destruct (ah_live_facts a i Lv) as [Fx Gt]. destruct (ah_classes a i Lv) as [Sm [Bg Md]].
  destruct AsinhConst.two_m7_val as [F7 V7]. destruct AsinhConst.two_28_val as [F28 V28].
  pose proof thr_ge_26' as T26.
  assert (Pos : 0 < B (a i)).
  { apply Rlt_le_trans with (bpow radix2 (-26)); [apply bpow_gt_0 | lra]. }
  unfold ah_y. cbv zeta. cbn [fst snd]. unfold asinh_fast.
  destruct (asinh_lt (a i) asinh_two_m7) eqn:H1.
  - assert (H2 : asinh_lt (a i) asinh_two_28 = true).
    { apply (AsinhConst.lt_correct (a i) asinh_two_28 Fx F28). apply (AsinhConst.lt_correct (a i) asinh_two_m7 Fx F7) in H1.
      rewrite V28. rewrite V7 in H1. apply Rlt_trans with (bpow radix2 (-7)); [exact H1 | apply bpow_lt; lia]. }
    assert (Hs : ah_small a i = true) by (exact Sm).
    assert (Hm : ah_middle a i = false) by (rewrite Md; reflexivity).
    assert (Hb : ah_big a i = false) by (rewrite Bg; try rewrite H2; reflexivity).
    repeat first [rewrite vsel_t by assumption | rewrite vsel_f by assumption].
    assert (Vi : vselect (ah_small a) a (vsplat asin_one) i = a i) by (apply vsel_t; exact Hs).
    rewrite (ah_series_lane (vselect (ah_small a) a (vsplat asin_one)) i), Vi. reflexivity.
  - destruct (asinh_lt (a i) asinh_two_28) eqn:H2.
    + assert (Hs : ah_small a i = false) by (exact Sm).
      assert (Hm : ah_middle a i = true) by (rewrite Md; reflexivity).
      assert (Hb : ah_big a i = false) by (rewrite Bg; try rewrite H2; reflexivity).
      repeat first [rewrite vsel_t by assumption | rewrite vsel_f by assumption].
      assert (Vi : vselect (ah_middle a) a (vsplat asin_one) i = a i) by (apply vsel_t; exact Hm).
      assert (L : bpow radix2 (-7) <= B (a i)).
      { apply Rnot_lt_le; intros H. assert (asinh_lt (a i) asinh_two_m7 = true)
          by (apply (AsinhConst.lt_correct (a i) asinh_two_m7 Fx F7); rewrite V7; exact H). congruence. }
      assert (U : B (a i) < bpow radix2 28) by (rewrite <- V28; apply (AsinhConst.lt_correct (a i) asinh_two_28 Fx F28); exact H2).
      pose proof (ah_log_lane fma (vselect (ah_middle a) a (vsplat asin_one)) i ltac:(rewrite Vi; exact Fx)
        ltac:(rewrite Vi; exact L) ltac:(rewrite Vi; exact U)) as LL.
      rewrite LL, Vi. reflexivity.
    + assert (Hs : ah_small a i = false) by (exact Sm).
      assert (Hb : ah_big a i = true) by (rewrite Bg; try rewrite H2; reflexivity).
      repeat first [rewrite vsel_t by assumption | rewrite vsel_f by assumption].
      assert (Vi : vselect (ah_big a) a (vsplat ah_dummy) i = a i) by (apply vsel_t; exact Hb).
      pose proof (ah_large_lane fma (vselect (ah_big a) a (vsplat ah_dummy)) i ltac:(rewrite Vi; exact Fx)
        ltac:(rewrite Vi; exact Pos)) as LG.
      rewrite LG, Vi. reflexivity.
Qed.

(** * The theorem *)

Lemma asinh_fast_lane_ok fma x i : ah_live (vabs x) i = true ->
  finite (vabs x i) /\ bpow radix2 (-26) <= B (vabs x i) /\
  exists yh yl, (fst (ah_y fma (vabs x)) i, snd (ah_y fma (vabs x)) i) = (yh, yl) /\
    asinh_fast (vabs x i) = (yh, yl) /\ FastOk (vabs x i) (yh, yl).
Proof.
  intros Lv. destruct (ah_live_facts (vabs x) i Lv) as [Fa Gt]. pose proof thr_ge_26' as T26.
  assert (L26 : bpow radix2 (-26) <= B (vabs x i)) by lra.
  split; [exact Fa | split; [exact L26 | ]].
  pose proof (ah_y_lane fma (vabs x) i Lv) as Y. pose proof (asinh_fast_ok (vabs x i) Fa L26) as FO.
  destruct (asinh_fast (vabs x i)) as [yh yl]. exists yh, yl. split; [exact Y | split; [reflexivity | exact FO]].
Qed.

Lemma land_pos v : finite v -> 0 < B v -> Z.land (bits_of_b64 v) (asin_sign_bit - 1) = bits_of_b64 v.
Proof.
  intros Fv Pv. destruct (abs_split v Fv) as [n0 [Rv [Hav [Fn [Nn [[Hb Bv] | [Hb Bv]]]]]]].
  - rewrite Hb. apply land_mask. exact Rv.
  - exfalso. lra.
Qed.

Lemma b63 : bpow radix2 (-63) = / 2 ^ 63.
Proof. bpow_num. assert (H : 2 ^ 63 = 9223372036854775808) by (simpl; ring). rewrite H. reflexivity. Qed.

Theorem asinh_lanes_ok fma x i : asinh_out fma x i = asinh_entry (x i).
Proof.
  unfold asinh_out. cbv zeta.
  destruct (ah_live (vabs x) i) eqn:Lv; [ | rewrite andb_false_r; reflexivity].
  rewrite andb_true_r.
  destruct (asinh_fast_lane_ok fma x i Lv) as [Fa [L26 [yh [yl [Y [Sf FO]]]]]].
  destruct (ah_live_facts (vabs x) i Lv) as [_ HGt].
  pose proof (f_equal fst Y) as Yh. pose proof (f_equal snd Y) as Yl. cbn [fst snd] in Yh, Yl.
  rewrite ll_relative_lane, Yh, Yl, asinh_eps_lf.
  destruct (lane_relative yh yl lf_eps) eqn:LR; [ | reflexivity].
  (* the scalar side *)
  assert (Fx : finite (x i)) by (unfold vabs, b64_abs in Fa; destruct (x i) as [s | s | s pl H | s m e H]; [reflexivity | cbn in Fa; discriminate | cbn in Fa; discriminate | reflexivity]).
  assert (Pa : 0 < B asinh_is_x).
  { destruct AsinhConst.is_x_val as [_ Vi]. rewrite Vi. apply Rmult_lt_0_compat; [apply IZR_lt; lia | apply bpow_gt_0]. }
  assert (Nz : B (x i) <> 0).
  { intros Z. assert (B (vabs x i) = 0) by (unfold vabs; rewrite B_abs, Z, Rabs_R0; reflexivity). lra. }
  pose proof (ah_abs_scalar (x i) Fx Nz) as Habs.
  assert (Hnan : asin_is_nan (x i) = false) by (destruct (x i); first [reflexivity | discriminate Fx]).
  destruct FO as [Fh [Fl [Dw [Lo [Hi Er]]]]]. cbn [fst snd] in Fh, Fl, Dw, Lo, Hi, Er.
  pose proof (arcsinh_range (vabs x i) Fa L26) as [HA1 HA2].
  assert (Acc : lane_relative yh yl lf_eps = match decide_with yh yl lf_eps with Some _ => true | None => false end).
  { apply (radix_accept yh yl (arcsinh (B (vabs x i))) Fh Fl Dw).
    - rewrite Rabs_pos_eq by lra. split; [ | lra]. apply Rle_trans with 1.4e-8; [ | lra].
      bpow_num. apply Rle_trans with (/ 100000000000000000); [apply Rinv_le_contravar; [lra | simpl; lra] | lra].
    - rewrite (Rabs_pos_eq (arcsinh (B (vabs x i)))) by lra. rewrite <- b63. exact Er. }
  rewrite LR in Acc. destruct (decide_with yh yl lf_eps) as [r | ] eqn:Dc; [ | discriminate Acc].
  pose proof (decide_with_hi _ _ _ _ Dc) as Rh. subst r.
  assert (Pyh : 0 < B yh) by (apply Rlt_le_trans with (bpow radix2 (-30)); [apply bpow_gt_0 | exact Lo]).
  unfold asinh_entry. rewrite Hnan. cbv zeta. rewrite <- Habs.
  assert (C1 : asin_cmp (vabs x i) asinh_is_x = Some Gt).
  { unfold asin_cmp. destruct AsinhConst.is_x_val as [Fi _].
    rewrite (Bcompare_correct 53 1024 _ _ Fa Fi). rewrite (Rcompare_Gt _ _ HGt). reflexivity. }
  assert (C2 : asin_cmp (vabs x i) asinh_infinity = Some Lt).
  { assert (Inf : asinh_infinity = B754_infinity 53 1024 false) by (vm_compute; reflexivity).
    unfold asin_cmp. rewrite Inf. exact (cmp_fin_inf _ false Fa). }
  change (b64_abs (x i)) with (vabs x i). rewrite C1, C2. cbv iota. rewrite Sf.
  unfold asinh_decide. cbn [fst snd]. rewrite asinh_eps_lf, Dc.
  unfold asin_with_sign. rewrite (land_pos yh Fh Pyh).
  change (vto_float (vor_u (vto_bits (fst (ah_y fma (vabs x)))) (vand_u (vto_bits x) (usplat ah_sign_bit))) i)
    with (b64_of_bits (Z.lor (bits_of_b64 (fst (ah_y fma (vabs x)) i)) (Z.land (bits_of_b64 (x i)) ah_sign_bit))).
  rewrite Yh. reflexivity.
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem asinh_slice_ok fma pad plan xs :
  LaneDriver.drive (asinh_entry) pad
    (fun _ x => asinh_out fma x) plan xs
  = List.map (asinh_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i _. apply asinh_lanes_ok.
Qed.
