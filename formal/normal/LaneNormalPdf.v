(** The standard normal density on SIMD lanes
    (docs/lanes.md, crates/morphiq-numerics/src/normal_distribution/lanes.rs).

    [pf_value] is the regular path's first stage at [|x|]: [pf_lane] proves
    that each lane of it holds the scalar first stage's words, and [pf_entry]
    that a lane whose rounding test passes holds the scalar function's word.
    [np_p] is the double-word stage's mantissa, the Gaussian times the density
    constant, which the finite tail composes ([np_mant], LaneNormalFinite.v). *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Grid Encodings RoundingConstant RoundingTest
  LaneModel LaneDecide LaneTwoProd LaneDw.
Require Import StageGappa ErfcxDecision ErfcxEntryTables ErfcxProduct ErfcxReflectionExp
  LaneErfcxReflect LaneLogRadix
  NormalConstants NormalCentered NormalAccurateDensity NormalGaussianKernel NormalGaussianRange
  NormalDensityMantissa NormalDensityFast NormalDensityDecision NormalFastDecision
  NormalComparisons NormalFastDispatch NormalPublicModel NormalPublicDomain NormalDensityFirst LaneNormalEntry.
Require ExpReduction ExpStageTables ExpStageReduction ExpStageA ExpStageADw ExpStageB LaneStaged.
Import ExpStageTables ExpStageReduction ExpStageA ExpStageADw ExpStageB LaneStaged.
Require Import ErfcxReflectionReduction ErfcxReflectionExp ErfcxReflectionSquare ErfcxTableEntry LaneLn1p LaneExp LaneErfcxTable.
Open Scope R_scope.

Definition dw_at (d : dwv) (i : nat) : f64 * f64 := (fst d i, snd d i).

Lemma dw_inj d i a b : dw_at d i = (a, b) -> fst d i = a /\ snd d i = b.
Proof. intros H. split; [exact (f_equal fst H) | exact (f_equal snd H)]. Qed.

Ltac inj H a b := destruct (dw_inj _ _ _ _ H) as [a b]; clear H.

Lemma dom_of v : /1073741824 <= Rabs v -> bpow radix2 (-969) <= Rabs v.
Proof.
  intros H. apply Rle_trans with (bpow radix2 (-30)); [apply bpow_le; lia | ].
  change (bpow radix2 (-30)) with (/1073741824). exact H.
Qed.

Lemma product64_mul64 ah al bh bl : product64 ah al bh bl = mul64 ah al bh bl.
Proof. reflexivity. Qed.

(** [rf_exp_lane] on the wider range [|s| < 762] the finite tail reaches (stage_of_wide_ok). *)
Lemma rf_exp_lane_wide s se i : finite (s i) -> Rabs (B (s i)) < 762 -> finite (se i) -> Rabs (B (se i)) <= bpow radix2 (-44) ->
  let '(yh, yl, k) := reflection_exp64 (s i) (se i) in
  dw_at (rf_y s se) i = (yh, yl) /\ rf_k s i = k.
Proof.
  intros Fs Hs Fse Hse.
  pose proof (stage_of_wide_ok (s i) Fs Hs) as SO.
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

Section Pdf.
Variable fma : bool.

Definition np_sq (a : vec) : vec * vec := vtwo_prod fma a (vmul (vsplat neg_half) a).
Definition np_y (a : vec) : dwv := rf_y (fst (np_sq a)) (snd (np_sq a)).
Definition np_k (a : vec) (i : nat) : Z := rf_k (fst (np_sq a)) i.
Definition np_g (a : vec) : dwv := vtwo_sum (fst (np_y a)) (snd (np_y a)).
Definition np_dc : dwv := vtwo_sum (vsplat normal_density_hi) (vsplat normal_density_lo).
Definition np_p (a : vec) : dwv := vmul_dw fma (np_g a) np_dc.
Definition np_scale (a : vec) : vec := fun i => erfcx_pow2 (np_k a i).

End Pdf.

Lemma half_square_lane fma (a : vec) i : finite (a i) -> bpow radix2 (-33) <= B (a i) <= 39 ->
  dw_at (np_sq fma a) i = normal_half_square64 (a i).
Proof.
  intros F X.
  assert (Domain : bpow radix2 (-400) <= B (a i) <= 39).
  { split; [apply Rle_trans with (bpow radix2 (-33)); [apply bpow_le; lia | exact (proj1 X)] | lra]. }
  destruct (normal_negative_half (a i) F Domain) as [Fhalf Half].
  assert (Xp : 0 < B (a i)) by (pose proof (bpow_gt_0 radix2 (-33)); lra).
  assert (Dom : in_two_prod_domain (B (a i)) (B (fmul neg_half (a i)))).
  { right. rewrite Half, Rabs_mult, (Rabs_pos_eq (B (a i))) by lra.
    rewrite Rabs_left by lra.
    apply Rle_trans with (bpow radix2 (-801)).
    - apply bpow_le; lia.
    - replace (bpow radix2 (-801)) with (bpow radix2 (-400) * bpow radix2 (-400) / 2).
      + pose proof (bpow_gt_0 radix2 (-400)). nra.
      + unfold Rdiv. change (/2) with (bpow radix2 (-1)). rewrite <- !bpow_plus. reflexivity. }
  pose proof (vtwo_prod_snd fma 6 5 a (vmul (vsplat neg_half) a) i F Fhalf
    ltac:(change (bpow radix2 6) with 64; rewrite Rabs_pos_eq; lra)
    ltac:(change (B ((vmul (vsplat neg_half) a) i)) with (B (fmul neg_half (a i)));
          rewrite Half; change (bpow radix2 5) with 32; rewrite Rabs_left; lra)
    ltac:(lia) ltac:(lia) ltac:(lia) Dom) as SP.
  change (vmul (vsplat neg_half) a i) with (fmul neg_half (a i)) in SP.
  unfold dw_at, np_sq. rewrite SP. unfold normal_half_square64.
  pose proof (two_prod64_fst (a i) (fmul neg_half (a i))) as PF.
  destruct (two_prod64 (a i) (fmul neg_half (a i))) as [p q]. cbn [fst snd] in PF |- *.
  f_equal; try reflexivity; symmetry; exact PF.
Qed.

Lemma np_mant fma (a : vec) i : finite (a i) -> bpow radix2 (-33) <= B (a i) <= 39 ->
  let '(h, l, k) := normal_density_mantissa64 (a i) in
  dw_at (np_p fma a) i = (h, l) /\ np_k fma a i = k.
Proof.
  intros F X.
  assert (Domain : bpow radix2 (-400) <= B (a i) <= 39).
  { split; [apply Rle_trans with (bpow radix2 (-33)); [apply bpow_le; lia | exact (proj1 X)] | lra]. }
  pose proof (normal_half_square_exact (a i) F Domain) as Sq.
  pose proof (half_square_lane fma a i F X) as HL.
  pose proof (normal_gaussian_mantissa_range_extended (a i) F X) as GR.
  pose proof normal_density_constant_words as DW.
  unfold normal_density_mantissa64.
  destruct (normal_gaussian64 (a i)) as [[gh gl] k] eqn:NG.
  destruct normal_density_constant64 as [dh dl] eqn:DC.
  destruct GR as [Fgh [Fgl [Gh Gl]]].
  destruct DW as [Fdh [Fdl [Dh [Dl [Dv Dn]]]]].
  unfold normal_gaussian64 in NG.
  destruct (normal_half_square64 (a i)) as [h l] eqn:HS.
  destruct Sq as [Fh [Fl [Exact [Hh Ll]]]].
  unfold dw_at in HL. inj HL H1 H2.
  destruct (reflection_exp64 h l) as [[yh yl] k0] eqn:RE.
  destruct (two_sum64 yh yl) as [g1 g2] eqn:TS.
  inversion NG; subst g1 g2 k0; clear NG.
  assert (Hs : Rabs (B (fst (np_sq fma a) i)) < 762).
  { rewrite H1. apply Rabs_lt. pose proof (bpow_gt_0 radix2 (-44)).
    apply Rabs_le_inv in Ll. destruct X as [X1 X2].
    pose proof (bpow_gt_0 radix2 (-33)).
    change (bpow radix2 (-44)) with (/17592186044416) in *.
    split; nra. }
  pose proof (rf_exp_lane_wide (fst (np_sq fma a)) (snd (np_sq fma a)) i
    ltac:(rewrite H1; exact Fh) Hs ltac:(rewrite H2; exact Fl) ltac:(rewrite H2; exact Ll)) as E.
  rewrite H1, H2, RE in E. destruct E as [EY EK].
  unfold dw_at in EY. inj EY Y1 Y2.
  assert (GL : dw_at (np_g fma a) i = (gh, gl)).
  { unfold dw_at, np_g. pose proof (vtwo_sum_lane (fst (np_y fma a)) (snd (np_y fma a)) i) as T.
    unfold np_y in T. rewrite Y1, Y2, TS in T. exact T. }
  assert (DL : dw_at np_dc i = (dh, dl)).
  { unfold dw_at, np_dc. pose proof (vtwo_sum_lane (vsplat normal_density_hi) (vsplat normal_density_lo) i) as T.
    unfold normal_density_constant64 in DC. cbv [vsplat] in T. rewrite DC in T. exact T. }
  unfold dw_at in GL, DL. inj GL G1 G2. inj DL D1 D2.
  assert (Dom : in_two_prod_domain (B (fst (np_g fma a) i)) (B (fst np_dc i))).
  { rewrite G1, D1. right. apply dom_of.
    rewrite Rabs_mult, (Rabs_pos_eq (B gh)), (Rabs_pos_eq (B dh)) by lra.
    assert (P : 0.999 * (3/8) <= B gh * B dh) by (apply Rmult_le_compat; lra).
    unfold Rdiv in P. lra. }
  assert (FG : finite (fst (np_g fma a) i)) by (rewrite G1; exact Fgh).
  assert (FD : finite (fst np_dc i)) by (rewrite D1; exact Fdh).
  assert (BG : Rabs (B (fst (np_g fma a) i)) <= bpow radix2 2)
    by (rewrite G1, Rabs_pos_eq by lra; change (bpow radix2 2) with 4; lra).
  assert (BD : Rabs (B (fst np_dc i)) <= bpow radix2 (-1))
    by (rewrite D1, Rabs_pos_eq by lra; change (bpow radix2 (-1)) with (/2); lra).
  pose proof (vmul_dw_lane fma (np_g fma a) np_dc i 2 (-1) FG FD BG BD
    ltac:(lia) ltac:(lia) ltac:(lia) Dom) as M.
  rewrite <- product64_mul64 in M.
  pose proof (eq_trans M (f_equal4 product64 G1 G2 D1 D2)) as M2. clear M. rename M2 into M.
  destruct (product64 gh gl dh dl) as [ph pl] eqn:PR.
  unfold np_k. rewrite EK.
  split; [exact M | reflexivity].
Qed.

(** * The first stage on lanes ([density_first])

    [φ(x) = exp(-x²/2 - ln √(2π))] through exp's stage A, the scalar
    [density_first] in every lane, with its rounding test on encodings. *)
Section First.
Variable fma : bool.

Definition pf_sum (a : vec) : dwv := vtwo_sum (fst (np_sq fma a)) (vsplat (fneg normal_ln_sqrt_2pi_hi)).
Definition pf_s (a : vec) : vec := fst (pf_sum a).
Definition pf_se (a : vec) : vec := vadd (snd (pf_sum a)) (vsub (snd (np_sq fma a)) (vsplat normal_ln_sqrt_2pi_lo)).
(** [exp::lanes::stage_a_double_word]. *)
Definition pf_r (s se : vec) : vec := vadd (vsub (rf_r1 s) (vmul (rf_n s) (vsplat st_l2d))) se.
Definition pf_y (a : vec) : vec := lane_a_y (rf_hi (pf_s a)) (rf_lo (pf_s a)) (pf_r (pf_s a) (pf_se a)).
Definition pf_l (a : vec) : vec := lane_a_l (rf_hi (pf_s a)) (rf_lo (pf_s a)) (pf_r (pf_s a) (pf_se a)).
Definition pf_scale (a : vec) : vec := tab_scale (rf_t (pf_s a)) 0%Z.
(** [exp::lanes::decide] and the scaling. *)
Definition pf_low (a : vec) : vec := vadd (pf_y a) (vsub (pf_l a) (vsplat normal_density_first_e)).
Definition pf_high (a : vec) : vec := vadd (pf_y a) (vadd (pf_l a) (vsplat normal_density_first_e)).
Definition pf_value (a : vec) : vec := vmul (pf_low a) (pf_scale a).
End First.

Lemma pf_lane fma (a : vec) i x : finite x -> a i = b64_abs x -> bpow radix2 (-33) <= Rabs (B x) <= 37 ->
  let '(s, se, y, w, k) := normal_density_first_parts64 x in
  pf_y fma a i = y /\ pf_l fma a i = w /\ pf_scale fma a i = pow2_word k.
Proof.
  intros Fx Ha X.
  assert (Fa : finite (a i)) by (rewrite Ha; unfold b64_abs; destruct x; exact Fx).
  assert (Xa : bpow radix2 (-33) <= B (a i) <= 39) by (rewrite Ha, B_abs; lra).
  pose proof (half_square_lane fma a i Fa Xa) as HL. rewrite Ha in HL.
  unfold normal_density_first_parts64.
  destruct (normal_half_square64 (b64_abs x)) as [h l].
  destruct (dw_inj _ _ _ _ HL) as [H1 H2]; clear HL.
  pose proof (vtwo_sum_lane (fst (np_sq fma a)) (vsplat (fneg normal_ln_sqrt_2pi_hi)) i) as T.
  cbv [vsplat] in T. rewrite H1 in T.
  destruct (two_sum64 h (fneg normal_ln_sqrt_2pi_hi)) as [s e].
  assert (S1 : pf_s fma a i = s) by exact (f_equal fst T).
  assert (S2 : pf_se fma a i = fadd e (fsub l normal_ln_sqrt_2pi_lo))
    by exact (f_equal2 fadd (f_equal snd T) (f_equal2 fsub H2 eq_refl)).
  clear T. cbv zeta. set (se := fadd e (fsub l normal_ln_sqrt_2pi_lo)) in *.
  unfold stage_a_dw_value. rewrite stage_of_eq. cbv iota beta.
  assert (Hnint : tab_nint (rf_t (pf_s fma a)) 0%Z i = sx_ni s)
    by (rewrite tab_nint_zero, <- S1; reflexivity).
  assert (Hhi : rf_hi (pf_s fma a) i = st_t_hi (Z.to_nat (Z.land (sx_ni s) 511)))
    by (unfold rf_hi, tab_hi; rewrite Hnint; reflexivity).
  assert (Hlo : rf_lo (pf_s fma a) i = st_t_lo (Z.to_nat (Z.land (sx_ni s) 511)))
    by (unfold rf_lo, tab_lo; rewrite Hnint; reflexivity).
  assert (Hr : pf_r (pf_s fma a) (pf_se fma a) i = fadd (fsub (sx_r1 s) (fmul (sx_n s) st_l2d)) se)
    by (rewrite <- S1, <- S2; reflexivity).
  pose proof (lane_a_pair _ _ (pf_r (pf_s fma a) (pf_se fma a)) _ i Hhi Hlo) as PA.
  rewrite Hr in PA. rewrite PA. cbv iota beta.
  split; [reflexivity | split; [reflexivity | ]].
  unfold pf_scale, tab_scale. rewrite Hnint. reflexivity.
Qed.

(** A word the special screen passes is finite: NaN and the infinities are special values. *)
Lemma normal_special_none_finite op x : normal_special64 op x = None -> finite x.
Proof.
  intros S. destruct x as [sg|sg|sg p H|sg m e H]; [reflexivity | | | reflexivity].
  - destruct op, sg; vm_compute in S; discriminate.
  - unfold normal_special64 in S. cbn in S. discriminate.
Qed.

Lemma b64_abs_pos h : 0 < B h -> b64_abs h = h.
Proof.
  intros P. apply f64_ext; [rewrite B_abs; apply Rabs_pos_eq; lra | rewrite B_abs, Rabs_pos_eq; lra].
Qed.

(** One lane: the lane's test is the scalar first stage's, and a lane it
    decides holds the scalar entry's word. *)
Theorem pf_entry fma (a : vec) i x : finite x -> a i = b64_abs x ->
  normal_special64 NormalPdf x = None ->
  normal_le (b64_abs x) normal_thirty_seven = true ->
  Z.eqb (bits_of_b64 (pf_low fma a i)) (bits_of_b64 (pf_high fma a i)) = true ->
  normal_entry64 NormalPdf x = pf_value fma a i.
Proof.
  intros Fx Ha Screen Le Dec.
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
  destruct normal_thirty_seven_ok as [F37 B37].
  destruct (normal_regular_domain NormalPdf x Fx Screen) as [_ Pdf].
  specialize (Pdf eq_refl).
  apply (normal_le_true _ _ Fa F37) in Le. rewrite B_abs, B37 in Le.
  assert (Nf : normal_lt normal_thirty_seven (b64_abs x) = false).
  { apply (normal_lt_false _ _ F37 Fa). rewrite B_abs, B37. exact Le. }
  pose proof (pf_lane fma a i x Fx Ha (conj Pdf Le)) as L.
  pose proof (normal_density_first_parts_ok x Fx (conj Pdf Le)) as P.
  assert (First : normal_density_first64 x = Some (pf_value fma a i)).
  { unfold normal_density_first64.
    destruct (normal_density_first_parts64 x) as [[[[s se] y] w] k].
    destruct L as (Ly & Lw & Lk).
    destruct P as (_ & _ & Fy & Fw & Hy & Yl & Hk & Z & _ & Zr & Zerr).
    destruct normal_density_first_e_ok as [Fe Ev].
    assert (Eps : IZR 23 * bpow radix2 (-65) + bpow radix2 (-92) <= B normal_density_first_e).
    { rewrite Ev. bpow_num. lra. }
    rewrite (decide_const_lane y w normal_density_first_e k Z
      (IZR 23 * bpow radix2 (-65) + bpow radix2 (-92)) (-9) Fy Fw Fe Hy ltac:(lia)
      normal_density_first_e_nonneg Yl Eps Zerr Zr Hk).
    assert (Lo : pf_low fma a i = fadd y (fsub w normal_density_first_e))
      by exact (f_equal2 fadd Ly (f_equal2 fsub Lw eq_refl)).
    assert (Hi : pf_high fma a i = fadd y (fadd w normal_density_first_e))
      by exact (f_equal2 fadd Ly (f_equal2 fadd Lw eq_refl)).
    rewrite Lo, Hi in Dec. rewrite Dec. f_equal.
    rewrite <- (pow2_word_eq k Hk). symmetry. exact (f_equal2 fmul Lo Lk). }
  unfold normal_entry64. rewrite Screen. unfold normal_regular64, normal_first64.
  rewrite Nf, First. reflexivity.
Qed.

(** * The regular path, lane by lane

    [Normal<0>::regular] on the active lanes: the screen, the candidate at
    [|x|], its rounding test, and the scalar function for every other lane. *)

Section Regular.
Variable fma : bool.
Variable W : nat.
Variable x : vec.

Definition quarter : f64 := b64_of_bits 4598175219545276416.

(** [special(op, v).is_none() && (TINY..=37.0).contains(&v.abs())]. *)
Definition pr_active (i : nat) : bool :=
  match normal_special64 NormalPdf (x i) with
  | None => normal_le (erfcx_pow2 (-450)) (b64_abs (x i)) && normal_le (b64_abs (x i)) normal_thirty_seven
  | Some _ => false
  end.

Definition pr_x : vec := fun i => if pr_active i then x i else quarter.
Definition pr_a : vec := vabs pr_x.
Definition pr_count : nat := List.length (List.filter pr_active (List.seq 0 W)).
Definition pr_decided (i : nat) : bool :=
  Z.eqb (bits_of_b64 (pf_low fma pr_a i)) (bits_of_b64 (pf_high fma pr_a i)).

Definition pr_out (i : nat) : f64 :=
  if Nat.leb pr_count 1 then normal_entry64 NormalPdf (x i)
  else if pr_active i && pr_decided i then pf_value fma pr_a i
  else normal_entry64 NormalPdf (x i).

Theorem pr_out_ok i : pr_out i = normal_entry64 NormalPdf (x i).
Proof.
  unfold pr_out. destruct (Nat.leb pr_count 1); [reflexivity|].
  destruct (pr_active i) eqn:Act; [|reflexivity].
  destruct (pr_decided i) eqn:Dec; [|reflexivity].
  cbn [andb].
  assert (Act2 : pr_active i = true) by exact Act.
  unfold pr_active in Act. destruct (normal_special64 NormalPdf (x i)) as [v|] eqn:Sp; [discriminate|].
  apply andb_true_iff in Act as [_ Le].
  symmetry. apply (pf_entry fma pr_a i (x i)).
  - exact (normal_special_none_finite _ _ Sp).
  - unfold pr_a, vabs, pr_x. rewrite Act2. reflexivity.
  - exact Sp.
  - exact Le.
  - exact Dec.
Qed.
End Regular.
