(** The centered Gaussian series on SIMD lanes
    (crates/morphiq-numerics/src/normal_distribution/lanes.rs, [center]):
    each lane of [nc_shape] is the scalar [normal_center_shape64], and each
    lane of [nc_leading] is [normal_center_small64]. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul Binary64Grid IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingConstant RoundingTest
  LaneModel LaneInt LaneDw LaneTwoProd.
Require Import StageGappa NormalConstants NormalCentered NormalDensityMantissa
  NormalCenterSmall NormalCenterFastWords NormalCenterFastConstants NormalCenterFastTail NormalCenterFastState
  NormalCenterFastSquare NormalCenterFastHorner NormalCenterFastInitial NormalCenterFastStep NormalCenterFastAdd
  NormalCenterFastPolynomial NormalCenterFastValue LaneLogRadix LaneNormalPdf.
Open Scope R_scope.

Lemma dom_pow e v : (-969 <= e)%Z -> bpow radix2 e <= Rabs v -> bpow radix2 (-969) <= Rabs v.
Proof. intros E H. apply Rle_trans with (bpow radix2 e); [apply bpow_le; lia | exact H]. Qed.

(** [mul_f64] on lanes: the product, its error, and two fast sums. *)
Definition vmul_f64 (fma : bool) (a : dwv) (b : vec) : dwv :=
  let pe := vtwo_prod fma (fst a) b in
  let hl := vfast_two_sum (fst pe) (vmul (snd a) b) in
  vfast_two_sum (fst hl) (vadd (snd hl) (snd pe)).

Lemma vmul_f64_lane fma a b i Ea Eb : finite (fst a i) -> finite (b i) ->
  Rabs (B (fst a i)) <= bpow radix2 Ea -> Rabs (B (b i)) <= bpow radix2 Eb ->
  (-537 <= Ea <= 994)%Z -> (-537 <= Eb <= 994)%Z -> (Ea + Eb <= 1020)%Z ->
  in_two_prod_domain (B (fst a i)) (B (b i)) ->
  (fst (vmul_f64 fma a b) i, snd (vmul_f64 fma a b) i) = mul_f64_64 (fst a i) (snd a i) (b i).
Proof.
  intros Fa Fb Ba Bb Ha Hb Hab D.
  pose proof (vtwo_prod_snd fma Ea Eb (fst a) b i Fa Fb Ba Bb Ha Hb Hab D) as SP.
  pose proof (two_prod64_fst (fst a i) (b i)) as PF.
  unfold mul_f64_64.
  destruct (two_prod64 (fst a i) (b i)) as [ch cl1] eqn:TP. cbn [fst snd] in PF, SP.
  subst ch.
  assert (L : (fst (vmul_f64 fma a b) i, snd (vmul_f64 fma a b) i) =
    let th_tl1 := fast_two_sum64 (fmul (fst a i) (b i)) (fmul (snd a i) (b i)) in
    fast_two_sum64 (fst th_tl1) (fadd (snd th_tl1) (snd (vtwo_prod fma (fst a) b) i))) by reflexivity.
  rewrite L, SP. destruct (fast_two_sum64 (fmul (fst a i) (b i)) (fmul (snd a i) (b i))) as [th tl1]. reflexivity.
Qed.

Section Center.
Variable fma : bool.
Variable r : vec.

Definition nc_z : vec * vec := vtwo_prod fma r r.

Fixpoint nc_tail (n : nat) : vec :=
  match n with
  | O => vsplat (fst (normal_center_fast_word 12))
  | S m => vadd (vsplat (fst (normal_center_fast_word (12 - S m)))) (vmul (fst nc_z) (nc_tail m))
  end.

Definition nc_word (n : nat) : dwv :=
  vtwo_sum (vsplat (fst (normal_center_fast_word n))) (vsplat (snd (normal_center_fast_word n))).

Definition nc_p0 : dwv := vadd_dw (nc_word 3) (vmul_f64 fma nc_z (nc_tail 8)).

Fixpoint nc_p (n : nat) : dwv :=
  match n with
  | O => nc_p0
  | S m => vadd_dw (nc_word (3 - S m)) (vmul_dw fma nc_z (nc_p m))
  end.

Definition nc_shape : dwv := nc_p 3.

End Center.

Lemma nc_z_lane fma r i : finite (r i) -> bpow radix2 (-33) <= Rabs (B (r i)) <= /2 ->
  dw_at (nc_z fma r) i = two_prod64 (r i) (r i).
Proof.
  intros F X.
  pose proof (bpow_gt_0 radix2 (-33)) as P33.
  pose proof (vtwo_prod_snd fma (-1) (-1) r r i F F
    ltac:(change (bpow radix2 (-1)) with (/2); lra)
    ltac:(change (bpow radix2 (-1)) with (/2); lra)
    ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(right; apply (dom_pow (-66)); [lia|];
          rewrite Rabs_mult; assert (bpow radix2 (-66) = bpow radix2 (-33) * bpow radix2 (-33)) by (rewrite <- bpow_plus; reflexivity);
          rewrite H; apply Rmult_le_compat; lra)) as SP.
  unfold dw_at, nc_z. rewrite SP.
  pose proof (two_prod64_fst (r i) (r i)) as PF.
  destruct (two_prod64 (r i) (r i)) as [p q]. cbn [fst snd] in PF |- *.
  f_equal; try reflexivity. symmetry. exact PF.
Qed.

Lemma nc_tail_lane fma r i zh n : fst (nc_z fma r) i = zh -> nc_tail fma r n i = normal_center_tail64 zh n.
Proof.
  intros H. induction n as [|m IH]; [reflexivity|].
  cbn [nc_tail normal_center_tail64]. unfold vadd, vmul, vsplat. rewrite IH, H. reflexivity.
Qed.

(** The scalar facts every later step needs, for one square. *)
Lemma nc_facts x : finite x -> bpow radix2 (-33) <= Rabs (B x) <= /2 ->
  let '(zh, zl, t) := normal_center_square_tail64 x in
  finite zh /\ finite zl /\ finite t /\ bpow radix2 (-66) <= B zh /\ B zh <= /4 /\
  Rabs (B zl) <= bpow radix2 (-56) /\ B zh + B zl = B x * B x /\ B zh = rndF (B zh + B zl) /\
  bpow radix2 (-15) <= B t <= bpow radix2 (-10) /\
  binary_grid (-118) (B zh) /\ binary_grid (-170) (B zl) /\
  normal_center_tail64 zh 8 = t.
Proof.
  intros F X.
  pose proof (normal_center_square_tail_ieee x F X) as Sq.
  pose proof (normal_center_square_grid x F X) as Gr.
  unfold normal_center_square_tail64 in *. destruct (two_prod64 x x) as [zh zl].
  destruct Sq as [Fzh [Fzl [Ft [Zh [Zl [Total [Norm _]]]]]]]. destruct Gr as [Gzh Gzl].
  pose proof (bpow_gt_0 radix2 (-66)).
  pose proof (normal_center_tail_positive zh Fzh ltac:(rewrite Rabs_pos_eq; [exact (proj2 Zh) | lra])) as T.
  repeat split; try assumption; try lra.
Qed.

Lemma nc_mulf_lane fma r i : finite (r i) -> bpow radix2 (-33) <= Rabs (B (r i)) <= /2 ->
  let '(zh, zl, t) := normal_center_square_tail64 (r i) in
  dw_at (vmul_f64 fma (nc_z fma r) (nc_tail fma r 8)) i = mul_f64_64 zh zl t.
Proof.
  intros F X. pose proof (nc_facts (r i) F X) as Fc.
  pose proof (nc_z_lane fma r i F X) as ZL.
  unfold normal_center_square_tail64 in *.
  destruct (two_prod64 (r i) (r i)) as [zh zl] eqn:TP.
  destruct Fc as [Fzh [Fzl [Ft [Zh1 [Zh2 [Zl [Total [Norm [T [Gzh [Gzl Tl]]]]]]]]]]].
  unfold dw_at in ZL. destruct (dw_inj _ _ _ _ ZL) as [Z1 Z2].
  pose proof (nc_tail_lane fma r i zh 8 Z1) as TL.
  pose proof (bpow_gt_0 radix2 (-66)) as P66. pose proof (bpow_gt_0 radix2 (-15)) as P15.
  assert (A1 : finite (fst (nc_z fma r) i)) by (rewrite Z1; exact Fzh).
  assert (A2 : finite (nc_tail fma r 8 i)) by (rewrite TL; exact Ft).
  assert (A3 : Rabs (B (fst (nc_z fma r) i)) <= bpow radix2 (-2))
    by (rewrite Z1, Rabs_pos_eq by lra; change (bpow radix2 (-2)) with (/4); lra).
  assert (A4 : Rabs (B (nc_tail fma r 8 i)) <= bpow radix2 (-10)) by (rewrite TL, Rabs_pos_eq by lra; lra).
  assert (A5 : in_two_prod_domain (B (fst (nc_z fma r) i)) (B (nc_tail fma r 8 i))).
  { right. apply (dom_pow (-81)); [lia|]. rewrite Z1, TL, Rabs_mult, Rabs_pos_eq, Rabs_pos_eq by lra.
    assert (bpow radix2 (-81) = bpow radix2 (-66) * bpow radix2 (-15)) by (rewrite <- bpow_plus; reflexivity).
    rewrite H. apply Rmult_le_compat; lra. }
  pose proof (vmul_f64_lane fma (nc_z fma r) (nc_tail fma r 8) i (-2) (-10) A1 A2 A3 A4
    ltac:(lia) ltac:(lia) ltac:(lia) A5) as M.
  exact (eq_trans M (f_equal3 mul_f64_64 Z1 Z2 TL)).
Qed.

Lemma nc_word_lane n i : dw_at (nc_word n) i = normal_center_coefficient64 n.
Proof.
  unfold nc_word, normal_center_coefficient64. destruct (normal_center_fast_word n) as [h l].
  exact (vtwo_sum_lane (vsplat h) (vsplat l) i).
Qed.

Lemma vadd_dw_pair x y i a b c d : dw_at x i = (a, b) -> dw_at y i = (c, d) ->
  dw_at (vadd_dw x y) i = add64 a b c d.
Proof.
  intros H1 H2. destruct (dw_inj _ _ _ _ H1) as [A B]. destruct (dw_inj _ _ _ _ H2) as [C D].
  exact (eq_trans (vadd_dw_lane x y i) (f_equal4 add64 A B C D)).
Qed.

Lemma nc_p_lane fma r i n : finite (r i) -> bpow radix2 (-33) <= Rabs (B (r i)) <= /2 -> (n <= 3)%nat ->
  let '(zh, zl, t) := normal_center_square_tail64 (r i) in
  dw_at (nc_p fma r n) i = normal_center_polynomial64 zh zl t n.
Proof.
  intros F X N. pose proof (nc_facts (r i) F X) as Fc.
  pose proof (nc_z_lane fma r i F X) as ZL.
  pose proof (nc_mulf_lane fma r i F X) as ML.
  unfold normal_center_square_tail64 in *.
  destruct (two_prod64 (r i) (r i)) as [zh zl] eqn:TP.
  destruct Fc as [Fzh [Fzl [Ft [Zh1 [Zh2 [Zl [Total [Norm [T [Gzh [Gzl Tl]]]]]]]]]]].
  unfold dw_at in ZL. destruct (dw_inj _ _ _ _ ZL) as [Z1 Z2].
  pose proof (bpow_gt_0 radix2 (-66)) as P66.
  assert (Zs : bpow radix2 (-66) <= B zh + B zl <= /4).
  { rewrite Total. pose proof (Rabs_mult (B (r i)) (B (r i))) as Ab. rewrite Rabs_pos_eq in Ab by nra.
    pose proof (Rabs_pos (B (r i))). apply Rabs_le_inv in Zl. bpow_num_all. split; nra. }
  assert (Zh : Rabs (B zh) <= /4) by (rewrite Rabs_pos_eq by lra; lra).
  induction n as [|m IH].
  - cbn [nc_p normal_center_polynomial64]. unfold nc_p0, normal_center_initial64.
    destruct (mul_f64_64 zh zl (normal_center_tail64 zh 8)) as [ph pl] eqn:MF.
    unfold normal_center_add_coefficient64.
    destruct (normal_center_coefficient64 (3 - 0)) as [ch cl] eqn:CF.
    refine (vadd_dw_pair _ _ i ch cl ph pl _ _).
    + rewrite <- CF. change (3 - 0)%nat with 3%nat. exact (nc_word_lane 3 i).
    + exact ML.
  - specialize (IH ltac:(lia)).
    pose proof (normal_center_polynomial_ieee zh zl (normal_center_tail64 zh 8) m Fzh Fzl Ft Norm Zh Zl Zs T Gzh Gzl ltac:(lia)) as Inv.
    cbn [nc_p normal_center_polynomial64].
    destruct (normal_center_polynomial64 zh zl (normal_center_tail64 zh 8) m) as [ph pl] eqn:PM.
    destruct Inv as [Fph [Fpl [Pnorm [Ph [Pl _]]]]].
    unfold normal_center_step64.
    destruct (mul64 zh zl ph pl) as [mh ml] eqn:MU.
    unfold normal_center_add_coefficient64.
    destruct (normal_center_coefficient64 (3 - S m)) as [ch cl] eqn:CF.
    assert (Hp : finite (fst (nc_p fma r m) i)) by (unfold dw_at in IH; destruct (dw_inj _ _ _ _ IH) as [P1 _]; rewrite P1; exact Fph).
    destruct (dw_inj _ _ _ _ IH) as [P1 P2].
    assert (A1 : finite (fst (nc_z fma r) i)) by (rewrite Z1; exact Fzh).
    assert (A3 : Rabs (B (fst (nc_z fma r) i)) <= bpow radix2 (-2))
      by (rewrite Z1, Rabs_pos_eq by lra; change (bpow radix2 (-2)) with (/4); lra).
    assert (A2 : finite (fst (nc_p fma r m) i)) by (rewrite P1; exact Fph).
    assert (A4 : Rabs (B (fst (nc_p fma r m) i)) <= bpow radix2 2) by (rewrite P1; change (bpow radix2 2) with 4; lra).
    assert (A5 : in_two_prod_domain (B (fst (nc_z fma r) i)) (B (fst (nc_p fma r m) i))).
    { right. apply (dom_pow (-77)); [lia|]. rewrite Z1, P1, Rabs_mult, Rabs_pos_eq by lra.
      assert (bpow radix2 (-77) = bpow radix2 (-66) * bpow radix2 (-11)) by (rewrite <- bpow_plus; reflexivity).
      rewrite H. apply Rmult_le_compat; [apply bpow_ge_0 | apply bpow_ge_0 | exact Zh1 | exact (proj1 Ph)]. }
    pose proof (vmul_dw_lane fma (nc_z fma r) (nc_p fma r m) i (-2) 2 A1 A2 A3 A4
      ltac:(lia) ltac:(lia) ltac:(lia) A5) as M.
    refine (vadd_dw_pair _ _ i ch cl mh ml _ _).
    + rewrite <- CF. exact (nc_word_lane (3 - S m) i).
    + rewrite <- MU. exact (eq_trans M (f_equal4 mul64 Z1 Z2 P1 P2)).
Qed.
