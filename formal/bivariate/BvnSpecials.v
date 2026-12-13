(** The documented special values of [bivariate_norm_cdf] (docs/bivariate_normal.md
    section 2), for every input word, over the library's own functions: NaN and invalid
    correlations, infinite thresholds, saturation at every admitted correlation, and the
    sign of a zero result. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 IEEE64Add IEEE64Mul Encodings RoundingTest.
Require NormalFastDispatch NormalPublicModel NormalPublicSpecial NormalZeroSigns.
Require Import BvnKernel.
Require BvnClosed BvnLibrary BvnLift.
Open Scope R_scope.

Local Notation ncdf := (NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf).
Local Notation finite := (fun x : f64 => Binary.is_finite 53 1024 x = true).
Local Notation B := (B2R 53 1024).

(** * The order on the words that are not NaN *)

(** Above every finite magnitude: the value given to an infinity. *)
Definition huge : R := bpow radix2 2000.
Lemma huge_pos : 0 < huge.
Proof. apply bpow_gt_0. Qed.
Lemma finite_below_huge : bpow radix2 1024 < huge.
Proof. apply bpow_lt. lia. Qed.
Local Opaque huge.

Definition ev (x : f64) : R :=
  match x with
  | B754_infinity s => if s then - huge else huge
  | _ => B x
  end.

Lemma ev_bound x : Binary.is_finite 53 1024 x = true -> - huge < ev x < huge.
Proof.
  intros F. assert (E : ev x = B x) by (destruct x; try discriminate; reflexivity). rewrite E.
  assert (H : Rabs (B x) < huge).
  { apply Rlt_trans with (bpow radix2 1024); [apply abs_B2R_lt_emax | exact finite_below_huge]. }
  apply Rabs_def2 in H. lra.
Qed.

Lemma fcmp_ev x y : fisnan x = false -> fisnan y = false -> fcmp x y = Some (Rcompare (ev x) (ev y)).
Proof.
  intros Nx Ny. pose proof huge_pos as P.
  destruct (Binary.is_finite 53 1024 x) eqn:Fx; destruct (Binary.is_finite 53 1024 y) eqn:Fy.
  - unfold fcmp. rewrite Bcompare_correct by assumption.
    destruct x; try discriminate; destruct y; try discriminate; reflexivity.
  - pose proof (ev_bound x Fx) as H. destruct y as [| s | |]; try discriminate.
    destruct x as [sx | | | sx mx ex Hx]; try discriminate; destruct s, sx; cbn [ev B2R SpecFloat.cond_Zopp Z.opp] in *;
      unfold fcmp; cbn; apply f_equal; symmetry; first [apply Rcompare_Gt; lra | apply Rcompare_Lt; lra].
  - pose proof (ev_bound y Fy) as H. destruct x as [| s | |]; try discriminate.
    destruct y as [sy | | | sy my ey Hy]; try discriminate; destruct s, sy; cbn [ev B2R SpecFloat.cond_Zopp Z.opp] in *;
      unfold fcmp; cbn; apply f_equal; symmetry; first [apply Rcompare_Gt; lra | apply Rcompare_Lt; lra].
  - destruct x as [| s | |]; try discriminate. destruct y as [| t | |]; try discriminate.
    destruct s, t; cbn [ev]; unfold fcmp; cbn; symmetry; f_equal;
      (apply Rcompare_Gt || apply Rcompare_Lt || apply Rcompare_Eq); lra.
Qed.

Lemma fle_ev x y : fisnan x = false -> fisnan y = false -> (fle x y = true <-> ev x <= ev y).
Proof.
  intros Nx Ny. unfold fle. rewrite (fcmp_ev x y Nx Ny).
  destruct (Rcompare_spec (ev x) (ev y)); split; intros; try reflexivity; try discriminate; lra.
Qed.

Lemma fle_ev_false x y : fisnan x = false -> fisnan y = false -> fle x y = false -> ev y < ev x.
Proof.
  intros Nx Ny H. destruct (Rlt_or_le (ev y) (ev x)) as [L | G]; [exact L |].
  apply (fle_ev x y Nx Ny) in G. congruence.
Qed.

(** [-39] and [39]. *)
Lemma ev_high : fisnan ksaturated = false /\ ev ksaturated = 39.
Proof.
  split; [vm_compute; reflexivity |].
  change (ev ksaturated) with (B ksaturated). exact (proj2 BvnClosed.ksaturated_ok).
Qed.

Lemma ev_low : fisnan (fneg ksaturated) = false /\ ev (fneg ksaturated) = -39.
Proof.
  split; [vm_compute; reflexivity |].
  destruct (BvnClosed.fneg_value _ (proj1 BvnClosed.ksaturated_ok)) as [F V].
  rewrite (proj2 BvnClosed.ksaturated_ok) in V.
  assert (E : ev (fneg ksaturated) = B (fneg ksaturated)) by (destruct (fneg ksaturated); try discriminate; reflexivity).
  rewrite E. exact V.
Qed.

(** * The distribution function at every word that is not NaN *)

Lemma ncdf_saturated_low v : fisnan v = false -> fle v (fneg ksaturated) = true -> ncdf v = k0.
Proof.
  intros N H. apply (fle_ev _ _ N (proj1 ev_low)) in H. rewrite (proj2 ev_low) in H.
  destruct v as [s | s | s p Hp | s m e He]; try discriminate.
  - cbn in H. lra.
  - destruct s; [| cbn [ev] in H; pose proof huge_pos; lra].
    rewrite NormalPublicSpecial.normal_entry_negative_infinity. vm_compute. reflexivity.
  - set (x := B754_finite 53 1024 s m e He) in *.
    assert (Fx : Binary.is_finite 53 1024 x = true) by reflexivity.
    change (ev x) with (B x) in H.
    destruct NormalTailThresholdConstants.normal_tail_zero_ok as [Ft Vt].
    assert (T : B NormalTailThresholdConstants.normal_tail_zero < 39) by (rewrite Vt; lra).
    unfold NormalPublicModel.normal_entry64, NormalPublicModel.normal_special64.
    change (is_nan 53 1024 x) with false. cbv iota.
    destruct (NormalComparisons.normal_eq x NormalComparisons.normal_zero) eqn:Z.
    { apply NormalComparisons.normal_eq_true in Z; [| exact Fx | reflexivity].
      change (B NormalComparisons.normal_zero) with 0 in Z. lra. }
    destruct (NormalComparisons.normal_le NormalTailThresholdConstants.normal_cdf_one x) eqn:Hi.
    { destruct NormalTailThresholdConstants.normal_cdf_one_ok as [Fo Vo].
      apply NormalComparisons.normal_le_true in Hi; [| exact Fo | exact Fx].
      assert (0 < B NormalTailThresholdConstants.normal_cdf_one) by (rewrite Vo; lra). lra. }
    assert (Fn : Binary.is_finite 53 1024 (fneg NormalTailThresholdConstants.normal_tail_zero) = true)
      by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Ft).
    assert (Low : NormalComparisons.normal_le x (fneg NormalTailThresholdConstants.normal_tail_zero) = true).
    { apply NormalComparisons.normal_le_true; [exact Fx | exact Fn |].
      unfold fneg, b64_opp. rewrite B2R_Bopp. apply Rle_trans with (1 := H).
      assert (B NormalTailThresholdConstants.normal_tail_zero <= 39) by lra. lra. }
    rewrite Low. vm_compute. reflexivity.
Qed.

(** The value is finite, in [[0, 1]] and not [-0]. *)
Lemma ncdf_positive v : fisnan v = false ->
  Binary.is_finite 53 1024 (ncdf v) = true /\ 0 <= B (ncdf v) <= 1 /\ Bsign 53 1024 (ncdf v) = false.
Proof.
  intros N.
  assert (R : Binary.is_finite 53 1024 (ncdf v) = true /\ 0 <= B (ncdf v) <= 1).
  { destruct (Binary.is_finite 53 1024 v) eqn:F.
    - destruct (BvnLibrary.closed_contract v F) as [Fn [H _]]. split; [exact Fn | exact H].
    - destruct v as [| s | |]; try discriminate.
      destruct s; [rewrite NormalPublicSpecial.normal_entry_negative_infinity
                  | rewrite NormalPublicSpecial.normal_entry_positive_infinity].
      + split; [reflexivity |]. change (B NormalComparisons.normal_zero) with 0. lra.
      + destruct (ErfcxDecision.erfcx_pow2_ok 0 ltac:(lia)) as [Fo Vo]. split; [exact Fo |].
        rewrite Vo. change (bpow radix2 0) with 1. lra. }
  destruct R as [Fn H]. split; [exact Fn |]. split; [exact H |].
  pose proof (NormalZeroSigns.normal_cdf_never_negative_zero v) as NZ.
  destruct (ncdf v) as [s | s | s p Hp | s m e He]; try discriminate.
  - destruct s; [exfalso; apply NZ; reflexivity | reflexivity].
  - destruct s; [| reflexivity]. exfalso.
    assert (L : B2R 53 1024 (B754_finite 53 1024 true m e He) < 0) by (cbn; apply F2R_lt_0; cbn; lia).
    lra.
Qed.

(** * NaN and invalid correlations *)

Lemma regime_nan rho : fisnan rho = true -> regime_of rho = None.
Proof. intros H. unfold regime_of. rewrite H. reflexivity. Qed.

Lemma regime_outside rho : fisnan rho = false -> 1 < Rabs (ev rho) -> regime_of rho = None.
Proof.
  intros N H. assert (Na : fisnan (fabs rho) = false) by (destruct rho; try discriminate; reflexivity).
  assert (Va : ev (fabs rho) = Rabs (ev rho)).
  { pose proof huge_pos as P. unfold fabs. destruct rho as [s | s | s p Hp | s m e He]; try discriminate.
    - cbn. rewrite Rabs_R0. reflexivity.
    - destruct s; cbn [ev b64_abs Babs]; [rewrite Rabs_Ropp |]; rewrite Rabs_pos_eq by lra; reflexivity.
    - exact (B_abs (B754_finite 53 1024 s m e He)). }
  assert (V1 : fisnan k1 = false /\ ev k1 = 1).
  { split; [reflexivity |]. change (ev k1) with (B (b64_of_bits 4607182418800017408)).
    rewrite (bits_val 4607182418800017408 false 4503599627370496 52 eq_refl). cbn [SpecFloat.cond_Zopp]. field. }
  unfold regime_of. rewrite N. cbn [orb]. unfold fgt, flt.
  rewrite (fcmp_ev k1 (fabs rho) (proj1 V1) Na), (proj2 V1), Va, Rcompare_Lt by exact H. reflexivity.
Qed.

(** A correlation that is NaN or outside [[-1, 1]] gives NaN, over any library. *)
Theorem public_invalid_nan L x y rho : regime_of rho = None -> bivariate_norm_cdf L x y rho = knan.
Proof. intros H. unfold bivariate_norm_cdf, build_table. rewrite H. reflexivity. Qed.

Theorem public_nan_correlation L x y rho : fisnan rho = true -> bivariate_norm_cdf L x y rho = knan.
Proof. intros H. apply public_invalid_nan, regime_nan, H. Qed.

(** [ev] of an infinity is [2^2000] in magnitude, so this covers infinite correlations. *)
Theorem public_outside_correlation L x y rho : fisnan rho = false -> 1 < Rabs (ev rho) ->
  bivariate_norm_cdf L x y rho = knan.
Proof. intros N H. apply public_invalid_nan, regime_outside; assumption. Qed.

(** A NaN threshold gives NaN, at every correlation, over any library. *)
Lemma cdf_nan L t x y : fisnan x = true \/ fisnan y = true -> cdf L t x y = knan.
Proof.
  intros H. unfold cdf, degenerate_limit.
  destruct (fle x y); destruct H as [H | H]; rewrite H; rewrite ?orb_true_r; reflexivity.
Qed.

Theorem public_nan_threshold L x y rho : fisnan x = true \/ fisnan y = true ->
  bivariate_norm_cdf L x y rho = knan.
Proof.
  intros H. unfold bivariate_norm_cdf. destruct (build_table L rho) as [t |]; [apply cdf_nan; exact H | reflexivity].
Qed.

(** * Saturated and infinite thresholds, at every admitted correlation *)

Lemma admitted L rho : regime_of rho <> None -> exists t, build_table L rho = Some t.
Proof.
  intros H. unfold build_table. destruct (regime_of rho) as [[] |]; try (eexists; reflexivity).
  - destruct (low_correlation_rule rho). eexists; reflexivity.
  - contradiction.
Qed.

Lemma cdf_low t x y : fisnan x = false -> fisnan y = false ->
  fle x (fneg ksaturated) = true \/ fle y (fneg ksaturated) = true ->
  cdf BvnLibrary.kernel_lib t x y = k0.
Proof.
  intros Nx Ny H. destruct ev_low as [Nl Vl].
  assert (G : forall a b, fisnan a = false -> fisnan b = false -> ev a <= ev b -> ev a <= -39 ->
            degenerate_limit BvnLibrary.kernel_lib a b = Some k0).
  { intros a b Na Nb O A. unfold degenerate_limit. rewrite Na, Nb. cbn [orb].
    rewrite (proj2 (fle_ev a _ Na Nl)) by lra. reflexivity. }
  unfold cdf. destruct (fle x y) eqn:O.
  - apply (fle_ev x y Nx Ny) in O. rewrite (G x y); try assumption; [reflexivity |].
    destruct H as [H | H]; [apply (fle_ev x _ Nx Nl) in H | apply (fle_ev y _ Ny Nl) in H]; lra.
  - apply (fle_ev_false x y Nx Ny) in O. rewrite (G y x); try assumption; [reflexivity | lra |].
    destruct H as [H | H]; [apply (fle_ev x _ Nx Nl) in H | apply (fle_ev y _ Ny Nl) in H]; lra.
Qed.

Lemma cdf_high t x y : fisnan x = false -> fisnan y = false -> fge y ksaturated = true ->
  cdf BvnLibrary.kernel_lib t x y = ncdf x.
Proof.
  intros Nx Ny H. destruct ev_low as [Nl Vl]. destruct ev_high as [Nh Vh].
  unfold fge in H. apply (fle_ev _ y Nh Ny) in H. rewrite Vh in H.
  assert (G : forall a b, fisnan a = false -> fisnan b = false -> ev a <= ev b -> 39 <= ev b ->
            degenerate_limit BvnLibrary.kernel_lib a b = Some (ncdf a)).
  { intros a b Na Nb O Hb. unfold degenerate_limit. rewrite Na, Nb. cbn [orb].
    destruct (fle a (fneg ksaturated)) eqn:Low.
    - rewrite (ncdf_saturated_low a Na Low). reflexivity.
    - unfold fge. rewrite (proj2 (fle_ev _ b Nh Nb)) by lra. reflexivity. }
  unfold cdf. destruct (fle x y) eqn:O.
  - apply (fle_ev x y Nx Ny) in O. rewrite (G x y); try assumption. reflexivity.
  - apply (fle_ev_false x y Nx Ny) in O.
    (* [x] is above [y >= 39]: the limit is [Phi y], and both are one *)
    unfold degenerate_limit. rewrite Nx, Ny. cbn [orb].
    destruct (fle y (fneg ksaturated)) eqn:Low.
    { apply (fle_ev y _ Ny Nl) in Low. lra. }
    unfold fge. rewrite (proj2 (fle_ev _ x Nh Nx)) by lra. cbn [lib_norm_cdf BvnLibrary.kernel_lib].
    assert (One : forall v, fisnan v = false -> 39 <= ev v -> ncdf v = k1).
    { intros v Nv Hv. destruct v as [s | s | s p Hp | s m e He]; try discriminate.
      - cbn in Hv. lra.
      - destruct s; [cbn [ev] in Hv; pose proof huge_pos; lra |].
        rewrite NormalPublicSpecial.normal_entry_positive_infinity. vm_compute. reflexivity.
      - set (w := B754_finite 53 1024 s m e He) in *.
        assert (Fw : Binary.is_finite 53 1024 w = true) by reflexivity.
        change (ev w) with (B w) in Hv.
        destruct NormalTailThresholdConstants.normal_cdf_one_ok as [Fo Vo].
        unfold NormalPublicModel.normal_entry64, NormalPublicModel.normal_special64.
        change (is_nan 53 1024 w) with false. cbv iota.
        destruct (NormalComparisons.normal_eq w NormalComparisons.normal_zero) eqn:Z.
        { apply NormalComparisons.normal_eq_true in Z; [| exact Fw | reflexivity].
          change (B NormalComparisons.normal_zero) with 0 in Z. lra. }
        assert (Hi : NormalComparisons.normal_le NormalTailThresholdConstants.normal_cdf_one w = true).
        { apply NormalComparisons.normal_le_true; [exact Fo | exact Fw |]. rewrite Vo. lra. }
        rewrite Hi. vm_compute. reflexivity. }
    rewrite (One y Ny H), (One x Nx ltac:(lra)). reflexivity.
Qed.

(** A threshold at or below [-39], [-inf] included, gives exactly [+0]. *)
Theorem public_saturated_low x y rho : regime_of rho <> None -> fisnan x = false -> fisnan y = false ->
  fle x (fneg ksaturated) = true \/ fle y (fneg ksaturated) = true ->
  bivariate_norm_cdf BvnLibrary.kernel_lib x y rho = k0.
Proof.
  intros R Nx Ny H. destruct (admitted BvnLibrary.kernel_lib rho R) as [t E].
  unfold bivariate_norm_cdf. rewrite E. apply cdf_low; assumption.
Qed.

(** A threshold at or above [39], [+inf] included, gives [Phi] of the other. *)
Theorem public_saturated_high_y x y rho : regime_of rho <> None -> fisnan x = false -> fisnan y = false ->
  fge y ksaturated = true -> bivariate_norm_cdf BvnLibrary.kernel_lib x y rho = ncdf x.
Proof.
  intros R Nx Ny H. destruct (admitted BvnLibrary.kernel_lib rho R) as [t E].
  unfold bivariate_norm_cdf. rewrite E. apply cdf_high; assumption.
Qed.

Lemma cdf_symmetric L t x y : fisnan x = false -> fisnan y = false -> ev x <> ev y ->
  cdf L t x y = cdf L t y x.
Proof.
  intros Nx Ny D. unfold cdf.
  destruct (fle x y) eqn:O; destruct (fle y x) eqn:P; try reflexivity; exfalso.
  - apply (fle_ev x y Nx Ny) in O. apply (fle_ev y x Ny Nx) in P. lra.
  - apply (fle_ev_false x y Nx Ny) in O. apply (fle_ev_false y x Ny Nx) in P. lra.
Qed.

Theorem public_saturated_high_x x y rho : regime_of rho <> None -> fisnan x = false -> fisnan y = false ->
  fge x ksaturated = true -> bivariate_norm_cdf BvnLibrary.kernel_lib x y rho = ncdf y.
Proof.
  intros R Nx Ny H. destruct (admitted BvnLibrary.kernel_lib rho R) as [t E].
  unfold bivariate_norm_cdf. rewrite E.
  destruct (Req_dec (ev x) (ev y)) as [Q | D].
  - destruct ev_high as [Nh Vh].
    assert (Hy : fge y ksaturated = true).
    { unfold fge in *. apply (fle_ev _ y Nh Ny). rewrite <- Q. apply (fle_ev _ x Nh Nx). exact H. }
    rewrite (cdf_high t x y Nx Ny Hy).
    pose proof (cdf_high t y x Ny Nx H) as S.
    (* equal values at or above [39]: both distribution functions are one *)
    unfold cdf in S.
    assert (O : fle y x = true) by (apply (fle_ev y x Ny Nx); lra).
    rewrite O in S.
    pose proof (cdf_high t x y Nx Ny Hy) as T. unfold cdf in T.
    assert (P : fle x y = true) by (apply (fle_ev x y Nx Ny); lra).
    rewrite P in T.
    assert (V : forall v, fisnan v = false -> ev v = ev x -> ncdf v = ncdf x).
    { intros v Nv Ev. destruct (Binary.is_finite 53 1024 x) eqn:Fx.
      - destruct (Binary.is_finite 53 1024 v) eqn:Fv.
        + unfold fge in H. apply (fle_ev _ x Nh Nx) in H. rewrite Vh in H.
          assert (Bv : B v = B x).
          { assert (A : ev v = B v) by (destruct v; try discriminate; reflexivity).
            assert (C : ev x = B x) by (destruct x; try discriminate; reflexivity). congruence. }
          assert (Same : v = x).
          { apply B2R_inj; [| | exact Bv].
            - destruct v as [| | | s m e He]; try discriminate; [| reflexivity].
              exfalso. change (ev x) with (ev x) in Ev. cbn in Ev. lra.
            - destruct x as [s | | | s m e He]; try discriminate; [| reflexivity].
              exfalso. cbn in H. lra. }
          rewrite Same. reflexivity.
        + destruct v as [| s | |]; try discriminate.
          pose proof (ev_bound x Fx) as Bx. destruct s; cbn [ev] in Ev; lra.
      - destruct x as [| s | |]; try discriminate.
        pose proof huge_pos as Pp.
        destruct v as [u | u | u p Hp | u m e He]; try discriminate.
        + exfalso. destruct s; cbn in Ev; lra.
        + destruct s, u; cbn [ev] in Ev; try reflexivity; exfalso; lra.
        + pose proof (ev_bound (B754_finite 53 1024 u m e He) eq_refl) as Bv.
          rewrite Ev in Bv. destruct s; cbn [ev] in Bv; lra. }
    symmetry. apply V; [exact Ny | symmetry; exact Q].
  - rewrite (cdf_symmetric _ t x y Nx Ny D). apply cdf_high; assumption.
Qed.

(** The documented special values at the infinities. *)
Theorem public_negative_infinity x y rho : regime_of rho <> None -> fisnan x = false -> fisnan y = false ->
  x = B754_infinity 53 1024 true \/ y = B754_infinity 53 1024 true ->
  bivariate_norm_cdf BvnLibrary.kernel_lib x y rho = k0.
Proof.
  intros R Nx Ny H. apply public_saturated_low; try assumption.
  destruct H as [-> | ->]; [left | right]; vm_compute; reflexivity.
Qed.

Theorem public_positive_infinity_y x rho : regime_of rho <> None -> fisnan x = false ->
  bivariate_norm_cdf BvnLibrary.kernel_lib x (B754_infinity 53 1024 false) rho = ncdf x.
Proof.
  intros R Nx. apply public_saturated_high_y; try assumption; [reflexivity | vm_compute; reflexivity].
Qed.

Theorem public_positive_infinity_x y rho : regime_of rho <> None -> fisnan y = false ->
  bivariate_norm_cdf BvnLibrary.kernel_lib (B754_infinity 53 1024 false) y rho = ncdf y.
Proof.
  intros R Ny. apply public_saturated_high_x; try assumption; [reflexivity | vm_compute; reflexivity].
Qed.

Theorem public_both_positive_infinity rho : regime_of rho <> None ->
  bivariate_norm_cdf BvnLibrary.kernel_lib (B754_infinity 53 1024 false) (B754_infinity 53 1024 false) rho = k1.
Proof.
  intros R. rewrite public_positive_infinity_y by (try exact R; reflexivity).
  rewrite NormalPublicSpecial.normal_entry_positive_infinity. vm_compute. reflexivity.
Qed.

(** The accuracy of a saturated result at the public function: within [single_bound] of
    any value between the Fréchet bounds, hence of the true probability. *)
Theorem public_saturated_ok x y rho V : regime_of rho <> None ->
  Binary.is_finite 53 1024 x = true -> Binary.is_finite 53 1024 y = true ->
  B x <= -39 \/ B y <= -39 \/ 39 <= B x \/ 39 <= B y ->
  Rmax 0 (BvnClosed.Phi (B x) + BvnClosed.Phi (B y) - 1) <= V <= Rmin (BvnClosed.Phi (B x)) (BvnClosed.Phi (B y)) ->
  Binary.is_finite 53 1024 (bivariate_norm_cdf BvnLibrary.kernel_lib x y rho) = true /\
  Rabs (B (bivariate_norm_cdf BvnLibrary.kernel_lib x y rho) - V) <= BvnClosed.single_bound.
Proof.
  intros R Fx Fy S HV. destruct (admitted BvnLibrary.kernel_lib rho R) as [t E].
  unfold bivariate_norm_cdf. rewrite E.
  destruct (Rle_or_lt (B x) (B y)) as [O | O].
  - apply BvnClosed.saturated_ok; try assumption; [exact BvnLibrary.closed_contract |].
    destruct S as [S | [S | [S | S]]]; [left | left | right | right]; lra.
  - rewrite BvnClosed.cdf_swap by assumption.
    apply BvnClosed.saturated_ok; try assumption; [exact BvnLibrary.closed_contract | lra | |].
    + destruct S as [S | [S | [S | S]]]; [left | left | right | right]; lra.
    + rewrite Rplus_comm, Rmin_comm. exact HV.
Qed.

(** * The result is never [-0] *)

Lemma fmul_positive a b : Binary.is_finite 53 1024 a = true -> Binary.is_finite 53 1024 b = true ->
  0 <= B a <= 1 -> 0 <= B b <= 1 -> Bsign 53 1024 a = false -> Bsign 53 1024 b = false ->
  fmul a b <> B754_zero 53 1024 true.
Proof.
  intros Fa Fb Ra Rb Sa Sb H.
  assert (S : Bsign 53 1024 (fmul a b) = false).
  { unfold fmul, b64_mult.
    match goal with |- context [Bmult 53 1024 ?p ?q ?nan ?m a b] =>
      pose proof (Bmult_correct 53 1024 p q nan m a b) as C end.
    assert (Bound : Rabs (round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (B a * B b)) < bpow radix2 1024).
    { apply Rle_lt_trans with (bpow radix2 0); [| apply bpow_lt; lia].
      apply abs_round_le_generic; [apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53) | apply valid_rnd_round_mode
        | apply generic_format_bpow; unfold FLT_exp; lia |].
      change (bpow radix2 0) with 1. rewrite Rabs_pos_eq by (apply Rmult_le_pos; lra).
      rewrite <- (Rmult_1_r 1). apply Rmult_le_compat; lra. }
    rewrite Rlt_bool_true in C by exact Bound.
    destruct C as [_ [F Sg]]. rewrite Sg.
    - rewrite Sa, Sb. reflexivity.
    - rewrite Fa, Fb in F. match goal with |- is_nan 53 1024 ?z = false =>
        destruct z; try reflexivity; discriminate F end. }
  rewrite H in S. discriminate.
Qed.

Lemma clamp_not_negative_zero v : clamp_to_probability v <> B754_zero 53 1024 true.
Proof.
  unfold clamp_to_probability. destruct (fisnan v) eqn:N.
  - intros ->. discriminate.
  - destruct (fle v k0) eqn:L; [discriminate |]. destruct (fgt v k1); [discriminate |].
    intros ->. vm_compute in L. discriminate.
Qed.

Lemma low_finish_not_negative_zero px py high low : low_finish px py high low <> B754_zero 53 1024 true.
Proof.
  unfold low_finish. destruct (IEEE64Mul.two_prod64 px py) as [hi lo].
  destruct (IEEE64Add.two_sum64 hi high) as [sum err]. apply clamp_not_negative_zero.
Qed.

Theorem cdf_never_negative_zero t x y : cdf BvnLibrary.kernel_lib t x y <> B754_zero 53 1024 true.
Proof.
  destruct (fisnan x) eqn:Nx. { rewrite cdf_nan by (left; exact Nx). discriminate. }
  destruct (fisnan y) eqn:Ny. { rewrite cdf_nan by (right; exact Ny). discriminate. }
  unfold cdf.
  assert (G : forall a b, fisnan a = false -> fisnan b = false ->
    match degenerate_limit BvnLibrary.kernel_lib a b with
    | Some limit => limit
    | None =>
        match t_regime t with
        | Independent => fmul (ncdf a) (ncdf b)
        | Comonotone => ncdf a
        | Countermonotone => fmax0 (fsub (ncdf a) (ncdf (fneg b)))
        | Low => kernel_low BvnLibrary.kernel_lib t a b
        | High => high_correlation BvnLibrary.kernel_lib (fneg a) (fneg b) (t_rho t)
        end
    end <> B754_zero 53 1024 true).
  { intros a b Na Nb.
    pose proof (NormalZeroSigns.normal_cdf_never_negative_zero a) as Za.
    unfold degenerate_limit. rewrite Na, Nb. cbn [orb].
    destruct (fle a (fneg ksaturated)); [discriminate |].
    destruct (fge b ksaturated); [exact Za |].
    destruct (t_regime t).
    - destruct (ncdf_positive a Na) as [Fa [Ra Sa]]. destruct (ncdf_positive b Nb) as [Fb [Rb Sb]].
      apply fmul_positive; assumption.
    - exact Za.
    - unfold fmax0. destruct (fgt _ k0) eqn:P; [| discriminate].
      intros E. rewrite E in P. vm_compute in P. discriminate.
    - unfold kernel_low. destruct (low_sum _ _ _ _ _ _) as [high low].
      apply low_finish_not_negative_zero.
    - unfold high_correlation. destruct (if flt (t_rho t) k0 then _ else _) as [k hk].
      unfold high_finish. apply clamp_not_negative_zero. }
  destruct (fle x y); apply G; assumption.
Qed.

(** [bivariate_norm_cdf] never returns [-0], for any three words. *)
Theorem public_never_negative_zero x y rho :
  bivariate_norm_cdf BvnLibrary.kernel_lib x y rho <> B754_zero 53 1024 true.
Proof.
  unfold bivariate_norm_cdf. destruct (build_table BvnLibrary.kernel_lib rho) as [t |];
    [apply cdf_never_negative_zero | discriminate].
Qed.
