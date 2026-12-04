(** [ln]'s shared double-word fallback on lanes
    ([crates/morphiq-numerics/src/ln/lanes/fallback.rs]): on every lane it
    returns the two words [lf_ln_fast_value] returns for the lane's argument.
    The products are [two_prod] (fused on a backend with a fused
    multiply-add, [LaneTwoProd.v]), the sums are [two_sum] and the double-word
    additions of [LaneDw.v]. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Encodings Grid LaneModel LaneInt LaneDw LaneTwoProd.
Require Import Ln1pLemmas Ln1pStageB LnTables LnFastTables LnFastSquare LnFastPoly LnFastCorrection LnFastKernel
 LnFastSum LnFastY LnFastReduced LnFastLn2 LnFastValue LaneLn.
Require LnReduction LnAccurate.
Open Scope R_scope.

(** * The model *)

Definition ll_lookup (t : nat -> f64) (idx : words) : vec := fun i => t (Z.to_nat (idx i)).
Definition ll_fidx (y : vec) : words := vand_u (vshr_u (vto_bits y) 45) (usplat 127).

Section Fallback.
Variable fma : bool.

(** [polynomial]. *)
Definition ll_poly (z : dwv) : dwv :=
  let z0 := fst z in
  let w8 := vshare (vadd (vsplat lf_c8) (vmul z0 (vsplat lf_c9))) in
  let w7 := vshare (vadd (vsplat lf_c7) (vmul z0 w8)) in
  let w6 := vshare (vadd (vsplat lf_c6) (vmul z0 w7)) in
  let w5 := vshare (vadd (vsplat lf_c5) (vmul z0 w6)) in
  let w4 := vshare (vadd (vsplat lf_c4) (vmul z0 w5)) in
  let w := vshare (vadd (vsplat lf_c3) (vmul z0 w4)) in
  let sh := vshare (fst (vtwo_prod fma z0 z0)) in
  let sl := vshare (snd (vtwo_prod fma z0 z0)) in
  let t := vshare (vmul (vmul z0 sh) w) in
  let b := vtwo_sum (vmul (vsplat lf_mhalf) sh) (vmul (vsplat lf_mhalf) sl) in
  let v := vshare (vsub t (vmul z0 (snd z))) in
  vadd_f64 (vadd_dw z b) v.

(** [ln_y]'s reciprocal, the product's two words, and [z]. *)
Definition ll_rvec (x : vec) : vec := vshare (ll_lookup ln_r (ll_fidx (fst (ll_reduce x)))).
Definition ll_zvec (x : vec) : dwv :=
  let y := fst (ll_reduce x) in
  let r := ll_rvec x in
  let pq := vtwo_prod fma y r in
  vtwo_sum (vshare (vsub (vshare (fst pq)) (vsplat LnReduction.c_one))) (vshare (snd pq)).

(** [fallback::ln] via [ln_y]: [n + p] after [e·ln 2]. *)
Definition ll_fb_ln (x : vec) : dwv :=
  let e := snd (ll_reduce x) in
  let idx := ll_fidx (fst (ll_reduce x)) in
  let nh := ll_lookup (fun k => fst (lf_neg_ln_r k)) idx in
  let nl := ll_lookup (fun k => snd (lf_neg_ln_r k)) idx in
  let el := vtwo_sum (vmul e (vsplat lf_lh)) (vmul e (vsplat lf_ll)) in
  vadd_dw el (vadd_dw (vtwo_sum nh nl) (ll_poly (ll_zvec x))).
End Fallback.

(** * The polynomial *)

Definition ll_polyS (x l q : f64) : f64 * f64 :=
  let w8 := fadd lf_c8 (fmul x lf_c9) in
  let w7 := fadd lf_c7 (fmul x w8) in
  let w6 := fadd lf_c6 (fmul x w7) in
  let w5 := fadd lf_c5 (fmul x w6) in
  let w4 := fadd lf_c4 (fmul x w5) in
  let w := fadd lf_c3 (fmul x w4) in
  let sh := fmul x x in
  let t := fmul (fmul x sh) w in
  let '(bh, bl) := two_sum64 (fmul lf_mhalf sh) (fmul lf_mhalf q) in
  let v := fsub t (fmul x l) in
  let '(ah, al) := add64 x l bh bl in
  add_f64_64 ah al v.

Local Opaque fadd fsub fmul two_sum64 add64 add_f64_64 two_prod64.
Lemma ll_poly_lane fma z i :
  (fst (ll_poly fma z) i, snd (ll_poly fma z) i) =
  ll_polyS (fst z i) (snd z i) (snd (vtwo_prod fma (fst z) (fst z)) i).
Proof. reflexivity. Qed.

Lemma ll_polyS_eq x l :
  ll_polyS x l (snd (two_prod64 x x)) = lf_polynomial x l.
Proof.
  unfold ll_polyS, lf_polynomial, lf_first_sum, lf_half_square, lf_correction, lf_tail, lf_horner.
  pose proof (two_prod64_fst x x) as PF.
  destruct (two_prod64 x x) as [p q] eqn:TP. cbn [fst snd] in PF |- *. subst p.
  destruct (two_sum64 (fmul lf_mhalf (fmul x x)) (fmul lf_mhalf q)) as [bh bl].
  destruct (add64 x l bh bl) as [ah al]. reflexivity.
Qed.

Lemma ll_poly_ok fma z (x l : f64) i : fst z i = x -> snd z i = l -> finite x ->
  (B x = 0 \/ bpow radix2 (-64) <= Rabs (B x)) -> Rabs (B x) <= bpow radix2 (-7) ->
  (fst (ll_poly fma z) i, snd (ll_poly fma z) i) = lf_polynomial x l.
Proof.
  intros Hx Hl Fx Dom Bd. subst x l. set (x := fst z i) in *. rewrite ll_poly_lane.
  pose proof (vtwo_prod_snd fma (-7) (-7) (fst z) (fst z) i) as SP.
  assert (Dp : in_two_prod_domain (B x) (B x)).
  { destruct Dom as [Z | G]; [left; rewrite Z; ring | right; rewrite Rabs_mult].
    apply Rle_trans with (bpow radix2 (-64) * bpow radix2 (-64)); [ | apply Rmult_le_compat; try apply bpow_ge_0; assumption].
    rewrite <- bpow_plus. apply bpow_le. lia. }
  transitivity (ll_polyS x (snd z i) (snd (two_prod64 x x))).
  - f_equal. exact (SP Fx Fx Bd Bd ltac:(lia) ltac:(lia) ltac:(lia) Dp).
  - apply ll_polyS_eq.
Qed.

(** * The value *)

Definition ll_fbS (e nh nl ph pl : f64) : f64 * f64 :=
  let '(a, b) := two_sum64 (fmul e lf_lh) (fmul e lf_ll) in
  let '(a', b') := two_sum64 nh nl in
  let '(c, d) := add64 a' b' ph pl in
  add64 a b c d.

Lemma ll_fb_lane fma x i :
  (fst (ll_fb_ln fma x) i, snd (ll_fb_ln fma x) i) =
  ll_fbS (snd (ll_reduce x) i)
    (fst (lf_neg_ln_r (Z.to_nat (ll_fidx (fst (ll_reduce x)) i))))
    (snd (lf_neg_ln_r (Z.to_nat (ll_fidx (fst (ll_reduce x)) i))))
    (fst (ll_poly fma (ll_zvec fma x)) i) (snd (ll_poly fma (ll_zvec fma x)) i).
Proof. reflexivity. Qed.

Lemma ll_value_shape e y k :
  lf_value e y k =
  ll_fbS (LnAccurate.fe e) (fst (lf_neg_ln_r k)) (snd (lf_neg_ln_r k))
    (fst (lf_reduced_poly y k)) (snd (lf_reduced_poly y k)).
Proof.
  unfold lf_value, lf_e_ln2, lf_ln_y, lf_table_pair, ll_fbS.
  destruct (lf_neg_ln_r k) as [h l]. destruct (lf_reduced_poly y k) as [ph pl]. cbn [fst snd].
  destruct (two_sum64 h l) as [a' b']. destruct (add64 a' b' ph pl) as [c d].
  destruct (two_sum64 (fmul (LnAccurate.fe e) lf_lh) (fmul (LnAccurate.fe e) lf_ll)) as [a b]. reflexivity.
Qed.

Lemma ll_fb_ln_ok fma x i : finite (x i) -> (0 < B (x i))%R ->
  (fst (ll_fb_ln fma x) i, snd (ll_fb_ln fma x) i) = lf_ln_fast_value (x i).
Proof.
  intros Fx Px.
  pose proof (ll_reduce_ok x i Fx Px) as R1.
  pose proof (ll_reduce_index x i Fx Px) as R2.
  pose proof (LnReduction.reduce_ok (x i) Fx Px) as RO.
  unfold lf_ln_fast_value. revert R1 R2 RO.
  destruct (LnReduction.reduce (x i)) as [[[e k] y] r] eqn:Red. intros R1 R2 RO.
  destruct R1 as [Y E]. cbv beta iota zeta in RO, R2. destruct RO as [Hk [Hr [Fy [Iy [Gy _]]]]]. subst r.
  rewrite ll_value_shape, ll_fb_lane.
  assert (Idx : ll_fidx (fst (ll_reduce x)) i = Z.of_nat k) by exact R2.
  rewrite Idx, Nat2Z.id, E.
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
  rewrite P1, P2.
  unfold lf_reduced_poly. rewrite RZ. reflexivity.
Qed.
