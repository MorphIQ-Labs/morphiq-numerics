(** The closed-form regimes of [bivariate_norm_cdf] and its saturated limits
    ([docs/bivariate_normal.md] §6.2), on the extracted kernel of
    [BvnKernel.v] with the exact standard normal distribution function
    [normal_cdf].

    Hypothesis [NcdfContract]: [norm_cdf] returns the rounding of a value
    within [10^-33] of [normal_cdf], in [[0, 1]] — the contract the quadrature
    branches' proofs use.

    Cited, not proved: the exact value in each regime. Independent correlations
    use Plackett's identity as the low branch does,
    [Phi x * Phi y + Iint (x² + y²) (x y) (asin rho) / (2 pi)]; [rho = 1] gives
    [Phi (min x y)]; [rho = -1] gives [max 0 (Phi x - Phi (-y))]; and any
    bivariate normal probability lies between [Phi x + Phi y - 1] and
    [min (Phi x) (Phi y)] (the Fréchet bounds). *)

From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Coquelicot Require Import Coquelicot.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings RoundingTest.
Require Import ErfcxTaylorODE ErfcxGaussianSeries NormalCentered NormalAccurateCentralCdf
 NormalFastDispatch NormalTailAnalytic NormalTailThresholdConstants NormalTailSaturation.
Require Import BvnKernel BvnQ BvnTrig BvnIntegral BvnHighAssembly BvnHighFinal.
Require BvnRound.
Open Scope R_scope.

(** The standard normal distribution function and density. *)
Definition Phi : R -> R := NormalAccurateCentralCdf.normal_cdf.
Definition dens (x : R) : R := / sqrt (2 * PI) * exp (- x * x / 2).

Definition NcdfContract (L : lib) : Prop := forall v : f64, finite v ->
  finite (lib_norm_cdf L v) /\ 0 <= B (lib_norm_cdf L v) <= 1 /\
  exists Z, B (lib_norm_cdf L v) = rnd Z /\ Rabs (Z - Phi (B v)) <= tz.

(** The published bounds, [CLOSED_FORM_BOUND] and [SINGLE_PHI_BOUND]. *)
Definition closed_bound : R := 17 / 10 ^ 17.
Definition single_bound : R := 57 / 10 ^ 18.

Definition ec : R := c54 + tz.

(** * The distribution function *)

Lemma Phi_positive x : 0 < x -> / 2 <= Phi x <= 1.
Proof.
  intros X. unfold Phi. rewrite <- normal_positive_cdf.
  pose proof (normal_tail_range x X). lra.
Qed.

Lemma Phi_negative x : x < 0 -> 0 <= Phi x <= / 2.
Proof.
  intros X. unfold Phi. rewrite <- normal_negative_cdf by lra.
  pose proof (normal_tail_range (Rabs x) ltac:(apply Rabs_pos_lt; lra)). lra.
Qed.

Lemma Phi_zero : Phi 0 = / 2.
Proof. unfold Phi, NormalAccurateCentralCdf.normal_cdf, normal_center. ring. Qed.

Lemma Phi_range x : 0 <= Phi x <= 1.
Proof.
  destruct (Rtotal_order x 0) as [N | [-> | P]].
  - pose proof (Phi_negative x N). lra.
  - rewrite Phi_zero. lra.
  - pose proof (Phi_positive x P). lra.
Qed.

Lemma ksaturated_ok : finite ksaturated /\ B ksaturated = 39.
Proof.
  split; [exact (bits_finite 4630685579355357184 _ _ _ eq_refl) | ].
  change ksaturated with (b64_of_bits 4630685579355357184).
  rewrite (bits_val 4630685579355357184 false 5488762045857792 47 eq_refl).
  cbn [SpecFloat.cond_Zopp]. change (IZR 5488762045857792 / 2 ^ 47 = 39). lra.
Qed.

(** Beyond [39] each tail is below half the least subnormal. *)
Lemma Phi_beyond (v : f64) : finite v -> 39 <= Rabs (B v) ->
  normal_tail (Rabs (B v)) <= bpow radix2 (-1075).
Proof.
  intros F X. assert (Fa : finite (b64_abs v)) by (unfold b64_abs; rewrite is_finite_Babs; exact F).
  assert (P : 0 < B (b64_abs v)) by (rewrite B_abs; lra).
  pose proof (normal_tail_zero_midpoint _ Fa P) as [H _]. rewrite B_abs in H.
  apply Rlt_le, H. destruct normal_tail_zero_ok as [_ E]. rewrite E.
  apply Rle_trans with (2 := X). lra.
Qed.

Lemma Phi_saturated_low v : finite v -> B v <= -39 -> 0 <= Phi (B v) <= bpow radix2 (-1075).
Proof.
  intros F X. split; [apply Phi_range | ].
  assert (A : Rabs (B v) = - B v) by (apply Rabs_left1; lra).
  pose proof (Phi_beyond v F ltac:(lra)) as H. unfold Phi.
  rewrite <- normal_negative_cdf by lra. exact H.
Qed.

Lemma Phi_saturated_high v : finite v -> 39 <= B v -> 1 - bpow radix2 (-1075) <= Phi (B v) <= 1.
Proof.
  intros F X. split; [ | apply Phi_range].
  assert (A : Rabs (B v) = B v) by (apply Rabs_pos_eq; lra).
  pose proof (Phi_beyond v F ltac:(lra)) as H. rewrite A in H. unfold Phi.
  rewrite <- normal_positive_cdf. lra.
Qed.

(** * Rounding *)

Local Instance prec_53 : Prec_gt_0 53 := eq_refl.

Lemma rnd_below k z : (-1021 <= k)%Z -> Rabs z < bpow radix2 k ->
  Rabs (rnd z - z) <= bpow radix2 (k - 54).
Proof.
  intros Hk Hz. unfold rnd.
  destruct (Req_dec z 0) as [-> | N].
  { rewrite round_0 by apply _. rewrite Rminus_0_r, Rabs_R0. apply bpow_ge_0. }
  apply Rle_trans with (1 := error_le_half_ulp radix2 fexp (fun n => negb (Z.even n)) z).
  rewrite ulp_neq_0 by exact N.
  replace (bpow radix2 (k - 54)) with (/ 2 * bpow radix2 (k - 53)).
  - apply Rmult_le_compat_l; [lra | ]. apply bpow_le. unfold cexp, fexp, FLT_exp.
    pose proof (mag_le_bpow radix2 z k N Hz). lia.
  - replace (k - 53)%Z with (1 + (k - 54))%Z by ring. rewrite bpow_plus. change (bpow radix2 1) with 2. field.
Qed.

(** Half an ulp of [[1/2, 1)], and of [[0, 1/2)]: the endpoints are exact. *)
Lemma rnd_unit z : -1 <= z <= 1 -> Rabs (rnd z - z) <= c54.
Proof.
  intros H. destruct (Rlt_le_dec (Rabs z) 1) as [L | G].
  - exact (rnd_below 0 z ltac:(lia) L).
  - assert (E : z = 1 \/ z = -1) by (unfold Rabs in G; destruct (Rcase_abs z); lra).
    assert (F : generic_format radix2 fexp z).
    { assert (F1 : generic_format radix2 fexp (bpow radix2 0))
        by (apply generic_format_bpow; unfold fexp, FLT_exp; lia).
      destruct E as [-> | ->]; [exact F1 | apply generic_format_opp; exact F1]. }
    unfold rnd. rewrite round_generic by (try apply _; exact F).
    unfold Rminus. rewrite Rplus_opp_r, Rabs_R0. apply bpow_ge_0.
Qed.

Lemma rnd_half z : 0 <= z <= / 2 -> Rabs (rnd z - z) <= bpow radix2 (-55).
Proof.
  intros H. destruct (Rle_lt_or_eq_dec _ _ (proj2 H)) as [L | E].
  - apply (rnd_below (-1) z); [lia | ]. rewrite Rabs_pos_eq by lra. exact L.
  - assert (F : generic_format radix2 fexp z).
    { rewrite E. change (/ 2) with (bpow radix2 (-1)). apply generic_format_bpow. unfold fexp, FLT_exp. lia. }
    unfold rnd. rewrite round_generic by (try apply _; exact F).
    unfold Rminus. rewrite Rplus_opp_r, Rabs_R0. apply bpow_ge_0.
Qed.

Lemma contract_close L v : NcdfContract L -> finite v ->
  finite (lib_norm_cdf L v) /\ 0 <= B (lib_norm_cdf L v) <= 1 /\
  Rabs (B (lib_norm_cdf L v) - Phi (B v)) <= ec.
Proof.
  intros C F. destruct (C v F) as [Fn [R [Z [E H]]]]. split; [exact Fn | ]. split; [exact R | ].
  exact (nc_err Z _ _ (Phi_range (B v)) E R H).
Qed.

(** * The kernel's dispatch *)

Lemma fle_spec a b : finite a -> finite b -> fle a b = true <-> B a <= B b.
Proof.
  intros Fa Fb. unfold fle, fcmp. rewrite Bcompare_correct by assumption.
  destruct (Rcompare_spec (B a) (B b)); split; intros; try reflexivity; try discriminate; lra.
Qed.

Lemma finite_not_nan x : finite x -> fisnan x = false.
Proof. destruct x; try discriminate; reflexivity. Qed.

Lemma fneg_value x : finite x -> finite (fneg x) /\ B (fneg x) = - B x.
Proof. intros F. unfold fneg, b64_opp. rewrite is_finite_Bopp, B2R_Bopp. split; [exact F | reflexivity]. Qed.

Section ordered.
Variables (L : lib) (t : table) (x y : f64).
Hypothesis Contract : NcdfContract L.
Hypotheses (Fx : finite x) (Fy : finite y) (Order : B x <= B y).

Lemma cdf_ordered : cdf L t x y =
  match degenerate_limit L x y with
  | Some limit => limit
  | None =>
      match t_regime t with
      | Independent => fmul (lib_norm_cdf L x) (lib_norm_cdf L y)
      | Comonotone => lib_norm_cdf L x
      | Countermonotone => fmax0 (fsub (lib_norm_cdf L x) (lib_norm_cdf L (fneg y)))
      | Low => kernel_low L t x y
      | High => high_correlation L (fneg x) (fneg y) (t_rho t)
      end
  end.
Proof.
  unfold cdf. rewrite (proj2 (fle_spec x y Fx Fy) Order). reflexivity.
Qed.

Lemma limits :
  (B x <= -39 /\ degenerate_limit L x y = Some k0) \/
  (-39 < B x /\ 39 <= B y /\ degenerate_limit L x y = Some (lib_norm_cdf L x)) \/
  (-39 < B x /\ B y < 39 /\ degenerate_limit L x y = None).
Proof.
  destruct ksaturated_ok as [Fs Vs]. destruct (fneg_value _ Fs) as [Fm Vm].
  unfold degenerate_limit. rewrite (finite_not_nan x Fx), (finite_not_nan y Fy). cbn [orb].
  destruct (fle x (fneg ksaturated)) eqn:Low.
  - left. apply fle_spec in Low; try assumption. rewrite Vm, Vs in Low. split; [lra | reflexivity].
  - assert (Lo : -39 < B x).
    { destruct (Rlt_le_dec (-39) (B x)) as [H | H]; [exact H | exfalso].
      assert (fle x (fneg ksaturated) = true) by (apply fle_spec; try assumption; rewrite Vm, Vs; lra).
      congruence. }
    unfold fge. destruct (fle ksaturated y) eqn:High.
    + right; left. apply fle_spec in High; try assumption. rewrite Vs in High. repeat split; assumption.
    + right; right. split; [exact Lo | ]. split; [ | reflexivity].
      destruct (Rlt_le_dec (B y) 39) as [H | H]; [exact H | exfalso].
      assert (fle ksaturated y = true) by (apply fle_spec; try assumption; rewrite Vs; lra).
      congruence.
Qed.

(** Saturated thresholds, in every regime: within [single_bound] of any value
    between the Fréchet bounds. *)
Theorem saturated_ok V :
  B x <= -39 \/ 39 <= B y ->
  Rmax 0 (Phi (B x) + Phi (B y) - 1) <= V <= Rmin (Phi (B x)) (Phi (B y)) ->
  finite (cdf L t x y) /\ Rabs (B (cdf L t x y) - V) <= single_bound.
Proof.
  intros Sat [Vl Vh].
  pose proof (Rmax_l 0 (Phi (B x) + Phi (B y) - 1)) as M0.
  pose proof (Rmax_r 0 (Phi (B x) + Phi (B y) - 1)) as M1.
  pose proof (Rmin_l (Phi (B x)) (Phi (B y))) as N0.
  assert (Tiny : bpow radix2 (-1075) <= / 10 ^ 30) by interval.
  assert (Small : ec + bpow radix2 (-1075) <= single_bound)
    by (unfold ec, c54, tz, single_bound; interval).
  assert (Ec : 0 <= ec) by (unfold ec, c54, tz; pose proof (bpow_ge_0 radix2 (-54)); lra).
  rewrite cdf_ordered. destruct limits as [[Lo ->] | [[Lo [Hi ->]] | [Lo [Hi _]]]]; [ | | lra].
  - split; [reflexivity | ]. change (B k0) with 0.
    pose proof (Phi_saturated_low x Fx Lo). pose proof (bpow_ge_0 radix2 (-1075)).
    apply Rabs_le. split; unfold single_bound in *; lra.
  - destruct (contract_close L x Contract Fx) as [Fn [_ E]]. split; [exact Fn | ].
    pose proof (Phi_saturated_high y Fy Hi).
    assert (D : Rabs (Phi (B x) - V) <= bpow radix2 (-1075)) by (apply Rabs_le; split; lra).
    replace (B (lib_norm_cdf L x) - V)
      with ((B (lib_norm_cdf L x) - Phi (B x)) + (Phi (B x) - V)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). lra.
Qed.

(** [rho = 1]. *)
Theorem comonotone_ok : t_regime t = Comonotone -> -39 < B x -> B y < 39 ->
  finite (cdf L t x y) /\ Rabs (B (cdf L t x y) - Phi (B x)) <= single_bound.
Proof.
  intros R Lo Hi. rewrite cdf_ordered. destruct limits as [[H _] | [[_ [H _]] | [_ [_ ->]]]]; try lra.
  rewrite R. destruct (contract_close L x Contract Fx) as [Fn [_ E]]. split; [exact Fn | ].
  apply Rle_trans with (1 := E). unfold ec, c54, tz, single_bound. interval.
Qed.

(** [rho = -1]. *)
Theorem countermonotone_ok : t_regime t = Countermonotone -> -39 < B x -> B y < 39 ->
  finite (cdf L t x y) /\
  Rabs (B (cdf L t x y) - Rmax 0 (Phi (B x) - Phi (- B y))) <= closed_bound.
Proof.
  intros R Lo Hi. rewrite cdf_ordered. destruct limits as [[H _] | [[_ [H _]] | [_ [_ ->]]]]; try lra.
  rewrite R. destruct (fneg_value y Fy) as [Fm Vm].
  destruct (contract_close L x Contract Fx) as [Fa [Ra Ea]].
  destruct (contract_close L (fneg y) Contract Fm) as [Fb [Rb Eb]]. rewrite Vm in Eb.
  set (a := lib_norm_cdf L x) in *. set (b := lib_norm_cdf L (fneg y)) in *.
  destruct (fsub_ok 1 0 a b Fa Fb) as [Fd Vd]; try lia.
  { unfold bnd. change (bpow radix2 0) with 1. apply Rabs_le. lra. }
  set (d := fsub a b) in *.
  assert (F0 : finite k0) by reflexivity.
  assert (Max : finite (fmax0 d) /\ B (fmax0 d) = Rmax 0 (B d)).
  { unfold fmax0, fgt, flt, fcmp. rewrite Bcompare_correct by assumption. change (B k0) with 0.
    destruct (Rcompare_spec 0 (B d)) as [P | E | N].
    - split; [exact Fd | rewrite Rmax_right; lra].
    - split; [exact F0 | change (B k0) with 0; rewrite <- E, Rmax_right; lra].
    - split; [exact F0 | change (B k0) with 0; rewrite Rmax_left; lra]. }
  destruct Max as [Fm0 Vm0]. split; [exact Fm0 | ]. rewrite Vm0.
  assert (Lip : forall u v, Rabs (Rmax 0 u - Rmax 0 v) <= Rabs (u - v)).
  { intros u v. unfold Rmax. destruct (Rle_dec 0 u), (Rle_dec 0 v);
      unfold Rabs; repeat destruct (Rcase_abs _); lra. }
  apply Rle_trans with (1 := Lip _ _). rewrite Vd.
  change (rndF (B a - B b)) with (rnd (B a - B b)).
  pose proof (rnd_unit (B a - B b) ltac:(lra)) as Rd.
  replace (rnd (B a - B b) - (Phi (B x) - Phi (- B y)))
    with ((rnd (B a - B b) - (B a - B b)) + ((B a - Phi (B x)) - (B b - Phi (- B y)))) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  assert (T : Rabs ((B a - Phi (B x)) - (B b - Phi (- B y))) <= ec + ec).
  { unfold Rminus at 1. apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
  apply Rle_trans with (c54 + (ec + ec)); [lra | ]. unfold ec, c54, tz, closed_bound. interval.
Qed.
End ordered.

(** * The density against the tail

    The independent regime's two rounding errors shrink with the tail exactly
    where the correlation term grows with the density. *)

Lemma exp_neg_upper u : 0 <= u -> exp (- u) <= 1 - u + u * u / 2.
Proof.
  intros U. set (h := fun v => 1 - v + v * v / 2 - exp (- v)).
  destruct (MVT_gen h 0 u (fun v => -1 + v + exp (- v))) as [c [Hc E]].
  - intros v _. unfold h. auto_derive; [trivial | field].
  - intros v _. apply continuity_pt_filterlim.
    apply (ex_derive_continuous (V := R_NormedModule) h v). unfold h. auto_derive. trivial.
  - rewrite Rmin_left, Rmax_right in Hc by lra.
    assert (H0 : h 0 = 0) by (unfold h; rewrite Ropp_0, exp_0; field).
    pose proof (exp_ineq1_le (- c)) as I.
    assert (0 <= h u) by (rewrite H0 in E; replace (h u) with (h u - 0) by ring; rewrite E; apply Rmult_le_pos; lra).
    unfold h in *. lra.
Qed.

Lemma shape_upper x : normal_shape x <= 1 - x * x / 6 + x * x * x * x / 40.
Proof.
  set (p := fun u => 1 - x * x / 2 * (u * u) + x * x * x * x / 8 * (u * u * u * u)).
  set (P := fun u => u - x * x / 6 * (u * u * u) + x * x * x * x / 40 * (u * u * u * u * u)).
  assert (I : is_RInt p 0 1 (minus (P 1) (P 0))).
  { apply (is_RInt_derive (V := R_CompleteNormedModule) P p 0 1).
    - intros u _. unfold P, p. auto_derive; [trivial | field].
    - intros u _. apply (ex_derive_continuous (V := R_NormedModule) p u). unfold p. auto_derive. trivial. }
  replace (1 - x * x / 6 + x * x * x * x / 40) with (RInt p 0 1).
  - unfold normal_shape. apply RInt_le; [lra | apply gaussian_scaled_integrable | eexists; exact I | ].
    intros u _. unfold gaussian_scaled, gaussian.
    assert (S : x / sqrt 2 * u * (x / sqrt 2 * u) = x * x * (u * u) / 2).
    { assert (Q : sqrt 2 * sqrt 2 = 2) by (apply sqrt_sqrt; lra).
      assert (N : sqrt 2 <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
      transitivity (x * x * (u * u) / (sqrt 2 * sqrt 2)); [field; exact N | rewrite Q; reflexivity]. }
    replace (- (x / sqrt 2 * u) * (x / sqrt 2 * u)) with (- (x * x * (u * u) / 2)) by (rewrite <- S; ring).
    pose proof (exp_neg_upper (x * x * (u * u) / 2)) as E.
    assert (0 <= x * x * (u * u) / 2).
    { pose proof (Rle_0_sqr (x * u)) as Q. unfold Rsqr in Q. lra. }
    specialize (E H). unfold p. lra.
  - rewrite (is_RInt_unique p 0 1 _ I). unfold minus, plus, opp, P. cbn. field.
Qed.

Lemma dens_square x : 0 <= x -> dens x * dens x <= 31 / 2000 + 49 / 100 * (1 - Phi x).
Proof.
  intros X. destruct (Rle_lt_dec x (8 / 5)) as [S | G].
  - assert (U : Phi x <= / 2 + / sqrt (2 * PI) * (x * (1 - x * x / 6 + x * x * x * x / 40))).
    { unfold Phi, NormalAccurateCentralCdf.normal_cdf, normal_center, normal_density_constant.
      rewrite Rmult_assoc. apply Rplus_le_compat_l, Rmult_le_compat_l.
      - apply Rlt_le, Rinv_0_lt_compat, sqrt_lt_R0. pose proof PI_RGT_0. lra.
      - apply Rmult_le_compat_l; [exact X | apply shape_upper]. }
    assert (I : dens x * dens x <= 31 / 2000 + 49 / 100 *
      (1 - (/ 2 + / sqrt (2 * PI) * (x * (1 - x * x / 6 + x * x * x * x / 40))))).
    { apply Rminus_le. unfold dens. interval with (i_bisect x, i_taylor x, i_prec 40). }
    lra.
  - pose proof (Phi_range x).
    assert (D : 0 <= dens x <= dens (8 / 5)).
    { unfold dens.
      assert (P : 0 <= / sqrt (2 * PI)) by (apply Rlt_le, Rinv_0_lt_compat, sqrt_lt_R0; pose proof PI_RGT_0; lra).
      split; [apply Rmult_le_pos; [exact P | apply Rlt_le, exp_pos] | ].
      apply Rmult_le_compat_l; [exact P | ]. apply BvnRound.exp_mono. nra. }
    assert (Q : dens (8 / 5) * dens (8 / 5) <= 31 / 2000) by (unfold dens; interval).
    assert (dens x * dens x <= dens (8 / 5) * dens (8 / 5)) by (apply Rmult_le_compat; lra).
    lra.
Qed.

Lemma dens_range x : 0 <= dens x <= 2 / 5.
Proof.
  unfold dens.
  assert (P : 0 <= / sqrt (2 * PI) <= 2 / 5) by (split; interval).
  assert (E : 0 < exp (- x * x / 2) <= 1).
  { split; [apply exp_pos | ]. rewrite <- exp_0. apply BvnRound.exp_mono. nra. }
  split; [apply Rmult_le_pos; lra | ].
  rewrite <- (Rmult_1_r (2 / 5)). apply Rmult_le_compat; lra.
Qed.

(** * The correlation term *)

Lemma asin_nonneg r : 0 <= r <= 1 -> 0 <= asin r.
Proof.
  intros H. destruct (Rle_lt_dec 0 (asin r)) as [P | N]; [exact P | exfalso].
  pose proof (asin_bound r) as [Lo _]. pose proof PI_RGT_0.
  assert (S : sin (asin r) < sin 0) by (apply sin_increasing_1; lra).
  rewrite sin_asin, sin_0 in S by lra. lra.
Qed.

Lemma asin_small rho : Rabs rho < bpow radix2 (-52) ->
  Rabs (asin rho) <= bpow radix2 (-52) * (1 + bpow radix2 (-40)).
Proof.
  intros H.
  assert (E52 : bpow radix2 (-52) <= / 1000) by interval.
  assert (R : -1 <= rho <= 1) by (apply Rabs_le_inv; lra).
  set (m := bpow radix2 (-52) * (1 + bpow radix2 (-40))).
  assert (M : 0 <= m <= / 100) by (unfold m; split; interval).
  assert (S : bpow radix2 (-52) <= sin m).
  { pose proof PI_RGT_0. assert (m <= PI) by (apply Rle_trans with (1 := proj2 M); interval).
    destruct (SIN m (proj1 M) H1) as [Lb _]. apply Rle_trans with (2 := Lb).
    unfold sin_lb, sin_approx, sin_term. cbn [sum_f_R0 fact Nat.mul Nat.add INR pow]. unfold m.
    interval with (i_prec 200). }
  pose proof (asin_bound rho) as Ab.
  assert (Bound : forall r, 0 <= r < bpow radix2 (-52) -> asin r <= m).
  { intros r Hr. destruct (Rle_lt_dec (asin r) m) as [Le | Gt]; [exact Le | exfalso].
    pose proof (asin_bound r) as [_ Top].
    assert (sin m <= sin (asin r)).
    { pose proof PI_RGT_0. apply sin_incr_1; lra. }
    rewrite sin_asin in H0 by (split; [ | apply Rle_trans with (bpow radix2 (-52))]; lra). lra. }
  destruct (Rle_lt_dec 0 rho) as [P | N].
  - rewrite Rabs_pos_eq in H by exact P.
    assert (0 <= asin rho) by (apply asin_nonneg; lra).
    rewrite Rabs_pos_eq by assumption. apply Bound. lra.
  - rewrite Rabs_left in H by exact N.
    pose proof (Bound (- rho) ltac:(lra)) as T. rewrite asin_opp in T.
    assert (asin rho <= 0).
    { pose proof (asin_nonneg (- rho) ltac:(lra)) as Q. rewrite asin_opp in Q. lra. }
    rewrite Rabs_left1 by assumption. exact T.
Qed.

Lemma correlation_term x y rho : Rabs x <= 39 -> Rabs y <= 39 -> Rabs rho < bpow radix2 (-52) ->
  Rabs (Iint (x * x + y * y) (x * y) (asin rho) / (2 * PI))
    <= bpow radix2 (-52) * (1 + bpow radix2 (-30)) * (dens x * dens y).
Proof.
  intros Hx Hy Hr. pose proof (asin_small rho Hr) as A.
  set (a := asin rho) in *. set (r := x * x + y * y). set (p := x * y).
  set (s := bpow radix2 (-52) * (1 + bpow radix2 (-40))) in *.
  assert (Sm : 0 <= s <= / 100) by (unfold s; split; interval).
  assert (Hr0 : 0 <= r) by (unfold r; nra).
  assert (Hp : Rabs p <= r / 2).
  { unfold p, r. apply Rabs_le. pose proof (Rle_0_sqr (x - y)). pose proof (Rle_0_sqr (x + y)).
    unfold Rsqr in *. lra. }
  assert (Hpb : Rabs p <= 1521).
  { unfold p. rewrite Rabs_mult. replace 1521 with (39 * 39) by ring.
    apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  set (M := exp (- (r / 2)) * exp (1521 * s)).
  assert (Point : forall t, Rabs t <= s -> Rabs (fint r p t) <= M).
  { intros t Ht. assert (T : Rabs t <= 3 / 2) by lra.
    pose proof (fint_le_1 r p t Hr0 Hp T) as [Pos _]. rewrite Rabs_pos_eq by lra.
    unfold fint, M. rewrite <- exp_plus. apply BvnRound.exp_mono.
    pose proof (sin_abs_lt_1 t T) as S1.
    assert (St : Rabs (sin t) <= s).
    { apply Rle_trans with (2 := Ht). pose proof (sin_lip_lt 0 t) as Q0. pose proof (sin_lip_lt t 0) as Q1.
      destruct (Rtotal_order 0 t) as [G | [<- | G]].
      - specialize (Q0 G). rewrite sin_0, !Rminus_0_r in Q0. exact Q0.
      - rewrite sin_0. lra.
      - specialize (Q1 G). rewrite sin_0, !Rminus_0_l, !Rabs_Ropp in Q1. exact Q1. }
    assert (Ps : Rabs (p * sin t) <= 1521 * s).
    { rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption. }
    assert (D : 0 < 1 - sin t * sin t <= 1).
    { apply Rabs_def2 in S1. split; [nra | pose proof (Rle_0_sqr (sin t)); unfold Rsqr in *; lra]. }
    assert (N : 0 <= r / 2 - p * sin t).
    { assert (Rabs (p * sin t) <= r / 2).
      { rewrite Rabs_mult. rewrite <- (Rmult_1_r (r / 2)).
        apply Rmult_le_compat; try apply Rabs_pos; lra. }
      apply Rabs_le_inv in H. lra. }
    assert (Q : r / 2 - p * sin t <= Qf r p (sin t)).
    { unfold Qf. apply Rle_div_r; [apply D | ]. rewrite <- (Rmult_1_r (r / 2 - p * sin t)) at 2.
      apply Rmult_le_compat_l; [exact N | apply D]. }
    apply Rabs_le_inv in Ps. lra. }
  assert (Int : Rabs (Iint r p a) <= Rabs a * M).
  { unfold Iint. assert (Ha : Rabs a <= 3 / 2) by lra.
    assert (H0 : Rabs 0 <= 3 / 2) by (rewrite Rabs_R0; lra).
    destruct (Rle_lt_dec 0 a) as [P | N].
    - rewrite (Rabs_pos_eq a P).
      pose proof (norm_RInt_le_const (fint r p) 0 a (RInt (fint r p) 0 a) M P) as H.
      rewrite Rminus_0_r in H. apply H.
      + intros t [T0 T1]. apply Point. rewrite Rabs_pos_eq by exact T0.
        rewrite (Rabs_pos_eq a P) in A. lra.
      + apply (RInt_correct (V := R_CompleteNormedModule)), fint_ex_RInt; assumption.
    - rewrite (Rabs_left a N).
      pose proof (norm_RInt_le_const (fint r p) a 0 (RInt (fint r p) a 0) M (Rlt_le _ _ N)) as H.
      rewrite Rminus_0_l in H.
      assert (Sw : RInt (fint r p) 0 a = - RInt (fint r p) a 0).
      { symmetry. apply (opp_RInt_swap (V := R_CompleteNormedModule)), fint_ex_RInt; assumption. }
      rewrite Sw, Rabs_Ropp. apply H.
      + intros t [T0 T1]. apply Point. rewrite Rabs_left1 by exact T1.
        rewrite (Rabs_left a N) in A. lra.
      + apply (RInt_correct (V := R_CompleteNormedModule)), fint_ex_RInt; assumption. }
  pose proof PI_RGT_0 as Pi.
  assert (Dens : exp (- (r / 2)) / (2 * PI) = dens x * dens y).
  { unfold dens, r.
    assert (Q : sqrt (2 * PI) * sqrt (2 * PI) = 2 * PI) by (apply sqrt_sqrt; lra).
    assert (N : sqrt (2 * PI) <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
    replace (- ((x * x + y * y) / 2)) with (- x * x / 2 + - y * y / 2) by field.
    rewrite exp_plus. rewrite <- Q at 1. field. exact N. }
  unfold Rdiv at 1. rewrite Rabs_mult, (Rabs_pos_eq (/ (2 * PI))) by (apply Rlt_le, Rinv_0_lt_compat; lra).
  assert (K : s * exp (1521 * s) <= bpow radix2 (-52) * (1 + bpow radix2 (-30))).
  { unfold s. interval with (i_prec 120). }
  apply Rle_trans with (s * M * / (2 * PI)).
  - apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat; lra | ].
    apply Rle_trans with (1 := Int). apply Rmult_le_compat_r; [ | exact A].
    unfold M. apply Rmult_le_pos; apply Rlt_le, exp_pos.
  - replace (s * M * / (2 * PI)) with ((s * exp (1521 * s)) * (exp (- (r / 2)) / (2 * PI)))
      by (unfold M, Rdiv; ring).
    rewrite Dens. apply Rmult_le_compat_r; [ | exact K].
    apply Rmult_le_pos; apply dens_range.
Qed.

(** * Independent correlations *)

Definition independent_value (x y rho : R) : R :=
  Phi x * Phi y + Iint (x * x + y * y) (x * y) (asin rho) / (2 * PI).

Theorem independent_ok L t x y rho : NcdfContract L -> finite x -> finite y -> B x <= B y ->
  t_regime t = Independent -> -39 < B x -> B y < 39 -> Rabs rho < bpow radix2 (-52) ->
  finite (cdf L t x y) /\
  Rabs (B (cdf L t x y) - independent_value (B x) (B y) rho) <= closed_bound.
Proof.
  intros C Fx Fy O R Lo Hi Hr. rewrite (cdf_ordered L t x y Fx Fy O).
  destruct (limits L x y Fx Fy) as [[H _] | [[_ [H _]] | [_ [_ ->]]]]; try lra.
  rewrite R.
  destruct (contract_close L x C Fx) as [Fa [Ra Ea]].
  destruct (contract_close L y C Fy) as [Fb [Rb Eb]].
  destruct (C x Fx) as [_ [_ [Z [Va Za]]]].
  set (a := lib_norm_cdf L x) in *. set (b := lib_norm_cdf L y) in *.
  assert (Pr : 0 <= B a * B b <= 1).
  { split; [apply Rmult_le_pos; lra | ]. rewrite <- (Rmult_1_r 1). apply Rmult_le_compat; lra. }
  destruct (fmul_ok 1 0 a b Fa Fb) as [Fm Vm]; try lia.
  { unfold bnd. change (bpow radix2 0) with 1. rewrite Rabs_pos_eq by apply Pr. lra. }
  split; [exact Fm | ]. rewrite Vm. change (rndF (B a * B b)) with (rnd (B a * B b)).
  assert (Ax : Rabs (B x) <= 39) by (apply Rabs_le; lra).
  assert (Ay : Rabs (B y) <= 39) by (apply Rabs_le; lra).
  pose proof (correlation_term (B x) (B y) rho Ax Ay Hr) as Corr.
  unfold independent_value.
  set (I := Iint (B x * B x + B y * B y) (B x * B y) (asin rho) / (2 * PI)) in *.
  set (K := bpow radix2 (-52) * (1 + bpow radix2 (-30))) in *.
  pose proof (Phi_range (B x)) as Px. pose proof (Phi_range (B y)) as Py.
  pose proof (dens_range (B x)) as Dx. pose proof (dens_range (B y)) as Dy.
  assert (Ec : 0 <= ec <= / 10 ^ 15) by (unfold ec, c54, tz; split; interval).
  assert (K0 : 0 <= K) by (unfold K; interval).
  (* |a b - Phi x Phi y| <= ec (b + Phi x) *)
  assert (Prod : Rabs (B a * B b - Phi (B x) * Phi (B y)) <= ec * (B b + Phi (B x))).
  { replace (B a * B b - Phi (B x) * Phi (B y))
      with ((B a - Phi (B x)) * B b + Phi (B x) * (B b - Phi (B y))) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _).
    rewrite !Rabs_mult, (Rabs_pos_eq (B b)), (Rabs_pos_eq (Phi (B x))) by lra.
    rewrite Rmult_plus_distr_l. apply Rplus_le_compat.
    - apply Rmult_le_compat_r; [apply Rb | exact Ea].
    - rewrite (Rmult_comm ec). apply Rmult_le_compat_l; [apply Px | exact Eb]. }
  assert (Total : Rabs (rnd (B a * B b) - (Phi (B x) * Phi (B y) + I))
    <= Rabs (rnd (B a * B b) - B a * B b) + ec * (B b + Phi (B x)) + K * (dens (B x) * dens (B y))).
  { replace (rnd (B a * B b) - (Phi (B x) * Phi (B y) + I))
      with ((rnd (B a * B b) - B a * B b) + (B a * B b - Phi (B x) * Phi (B y)) + - I) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp.
    apply Rplus_le_compat; [ | exact Corr].
    apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat_l. exact Prod. }
  apply Rle_trans with (1 := Total).
  assert (Bb : B b <= Phi (B y) + ec) by (apply Rabs_le_inv in Eb; lra).
  destruct (Rlt_le_dec (B x) 0) as [Neg | Pos].
  - (* one factor is at most a half *)
    pose proof (Phi_negative (B x) Neg) as Ph.
    assert (Ha : B a <= / 2).
    { rewrite Va. replace (/ 2) with (rnd (/ 2 + tz)).
      - apply rnd_le. apply Rabs_le_inv in Za. lra.
      - unfold rnd. change (/ 2) with (bpow radix2 (-1)).
        apply round_N_eq_DN_pt with (u := bpow radix2 (-1) + bpow radix2 (-53)).
        + apply _.
        + split; [apply generic_format_bpow; unfold fexp, FLT_exp; lia | ].
          split; [unfold tz; pose proof (bpow_ge_0 radix2 (-1)); lra | ].
          intros g Fg Hg. destruct (Rle_lt_dec g (bpow radix2 (-1))) as [Q | Q]; [exact Q | exfalso].
          pose proof (succ_le_lt radix2 fexp (bpow radix2 (-1)) g
            ltac:(apply generic_format_bpow; unfold fexp, FLT_exp; lia) Fg Q) as S.
          rewrite succ_eq_pos in S by apply bpow_ge_0. rewrite ulp_bpow in S.
          change (fexp (-1 + 1)) with (-53)%Z in S.
          assert (tz < bpow radix2 (-53)) by (unfold tz; interval). lra.
        + split.
          * replace (bpow radix2 (-1) + bpow radix2 (-53)) with (IZR (2 ^ 52 + 1) * bpow radix2 (-53)).
            { apply generic_format_FLT. apply FLT_spec with (Float radix2 (2 ^ 52 + 1) (-53));
                [reflexivity | cbn [Fnum]; change (Zpower radix2 53) with (2 ^ 53)%Z; lia | cbn [Fexp]; lia]. }
            { rewrite plus_IZR, Rmult_plus_distr_r, Rmult_1_l.
              change (IZR (2 ^ 52)) with (bpow radix2 52). rewrite <- bpow_plus. reflexivity. }
          * split; [assert (tz <= bpow radix2 (-53)) by (unfold tz; interval); lra | ].
            intros g Fg Hg. destruct (Rle_lt_dec (bpow radix2 (-1) + bpow radix2 (-53)) g) as [Q | Q]; [exact Q | exfalso].
            assert (Gt : bpow radix2 (-1) < g) by (assert (0 < tz) by (unfold tz; interval); lra).
            pose proof (succ_le_lt radix2 fexp (bpow radix2 (-1)) g
              ltac:(apply generic_format_bpow; unfold fexp, FLT_exp; lia) Fg Gt) as S.
            rewrite succ_eq_pos in S by apply bpow_ge_0. rewrite ulp_bpow in S.
            change (fexp (-1 + 1)) with (-53)%Z in S. lra.
        + unfold tz. interval with (i_prec 160). }
    assert (Hp : 0 <= B a * B b <= / 2).
    { split; [apply Pr | ]. rewrite <- (Rmult_1_r (/ 2)). apply Rmult_le_compat; lra. }
    pose proof (rnd_half _ Hp) as Rd.
    assert (T1 : ec * (B b + Phi (B x)) <= ec * (3 / 2 + ec)) by (apply Rmult_le_compat_l; lra).
    assert (T2 : K * (dens (B x) * dens (B y)) <= K * (4 / 25)).
    { apply Rmult_le_compat_l; [exact K0 | ].
      replace (4 / 25) with (2 / 5 * (2 / 5)) by field. apply Rmult_le_compat; lra. }
    apply Rle_trans with (bpow radix2 (-55) + ec * (3 / 2 + ec) + K * (4 / 25)); [lra | ].
    unfold ec, c54, tz, K, closed_bound. interval with (i_prec 80).
  - assert (Py0 : 0 <= B y) by lra.
    pose proof (rnd_unit _ (conj (Rle_trans (-1) 0 _ ltac:(lra) (proj1 Pr)) (proj2 Pr))) as Rd.
    pose proof (dens_square (B x) Pos) as Sx. pose proof (dens_square (B y) Py0) as Sy.
    set (tx := 1 - Phi (B x)) in *. set (ty := 1 - Phi (B y)) in *.
    assert (T1 : ec * (B b + Phi (B x)) <= ec * (2 + ec) - ec * (tx + ty)).
    { apply Rle_trans with (ec * (Phi (B y) + ec + Phi (B x))); [apply Rmult_le_compat_l; lra | ].
      unfold tx, ty. right. ring. }
    assert (T2 : K * (dens (B x) * dens (B y)) <= K / 2 * (31 / 1000 + 49 / 100 * (tx + ty))).
    { replace (K / 2 * (31 / 1000 + 49 / 100 * (tx + ty)))
        with (K * ((31 / 2000 + 49 / 100 * tx + (31 / 2000 + 49 / 100 * ty)) / 2)) by field.
      apply Rmult_le_compat_l; [exact K0 | ].
      pose proof (Rle_0_sqr (dens (B x) - dens (B y))) as Q. unfold Rsqr in Q. lra. }
    assert (Coef : K / 2 * (49 / 100) <= ec) by (unfold K, ec, c54, tz; interval with (i_prec 80)).
    assert (Tails : 0 <= tx + ty) by (unfold tx, ty; lra).
    apply Rle_trans with (c54 + ec * (2 + ec) + K / 2 * (31 / 1000)).
    + assert (K / 2 * (49 / 100) * (tx + ty) <= ec * (tx + ty))
        by (apply Rmult_le_compat_r; assumption).
      lra.
    + unfold ec, c54, tz, K, closed_bound. interval with (i_prec 120).
Qed.

(** * The public function *)

Lemma regime_independent rho : finite rho -> Rabs (B rho) < bpow radix2 (-52) ->
  regime_of rho = Some Independent.
Proof.
  intros F H. assert (Fa : finite (fabs rho)) by (unfold fabs, b64_abs; rewrite is_finite_Babs; exact F).
  assert (Va : B (fabs rho) = Rabs (B rho)) by (unfold fabs; apply B_abs).
  assert (F1 : finite k1) by reflexivity.
  assert (Fe : finite keps) by reflexivity.
  assert (V1 : B k1 = 1) by (change (B (b64_of_bits 4607182418800017408) = 1);
    rewrite (bits_val 4607182418800017408 false 4503599627370496 52 eq_refl); cbn [SpecFloat.cond_Zopp]; field).
  assert (Ve : B keps = bpow radix2 (-52)).
  { change (B (b64_of_bits 4372995238176751616) = bpow radix2 (-52)).
    rewrite (bits_val 4372995238176751616 false 4503599627370496 104 eq_refl). cbn [SpecFloat.cond_Zopp].
    change (bpow radix2 (-52)) with (/ IZR (2 ^ 52)). change (IZR (2 ^ 52)) with 4503599627370496. field. }
  assert (E52 : bpow radix2 (-52) < 1) by interval.
  unfold regime_of. rewrite (finite_not_nan rho F). cbn [orb].
  unfold fgt, flt, fcmp. rewrite (Bcompare_correct 53 1024 k1 (fabs rho) F1 Fa), Va, V1.
  rewrite Rcompare_Gt by lra.
  rewrite (Bcompare_correct 53 1024 (fabs rho) keps Fa Fe), Va, Ve. rewrite Rcompare_Lt by exact H.
  reflexivity.
Qed.

Theorem public_independent_ok L x y rho : NcdfContract L ->
  finite x -> finite y -> finite rho -> B x <= B y -> -39 < B x -> B y < 39 ->
  Rabs (B rho) < bpow radix2 (-52) ->
  finite (bivariate_norm_cdf L x y rho) /\
  Rabs (B (bivariate_norm_cdf L x y rho) - independent_value (B x) (B y) (B rho)) <= closed_bound.
Proof.
  intros C Fx Fy Fr O Lo Hi H. unfold bivariate_norm_cdf, build_table.
  rewrite (regime_independent rho Fr H). apply independent_ok; try assumption. reflexivity.
Qed.

Theorem public_comonotone_ok L x y : NcdfContract L ->
  finite x -> finite y -> B x <= B y -> -39 < B x -> B y < 39 ->
  finite (bivariate_norm_cdf L x y k1) /\
  Rabs (B (bivariate_norm_cdf L x y k1) - Phi (B x)) <= single_bound.
Proof.
  intros C Fx Fy O Lo Hi. unfold bivariate_norm_cdf, build_table.
  assert (R : regime_of k1 = Some Comonotone) by (vm_compute; reflexivity).
  rewrite R. apply comonotone_ok; try assumption. reflexivity.
Qed.

Theorem public_countermonotone_ok L x y : NcdfContract L ->
  finite x -> finite y -> B x <= B y -> -39 < B x -> B y < 39 ->
  finite (bivariate_norm_cdf L x y kneg1) /\
  Rabs (B (bivariate_norm_cdf L x y kneg1) - Rmax 0 (Phi (B x) - Phi (- B y))) <= closed_bound.
Proof.
  intros C Fx Fy O Lo Hi. unfold bivariate_norm_cdf, build_table.
  assert (R : regime_of kneg1 = Some Countermonotone) by (vm_compute; reflexivity).
  rewrite R. apply countermonotone_ok; try assumption. reflexivity.
Qed.

(** Swapped thresholds run the same operations. *)
Theorem cdf_swap L t x y : finite x -> finite y -> B y < B x -> cdf L t x y = cdf L t y x.
Proof.
  intros Fx Fy H. unfold cdf.
  assert (N : fle x y = false).
  { destruct (fle x y) eqn:E; [apply fle_spec in E; try assumption; lra | reflexivity]. }
  assert (Y : fle y x = true) by (apply fle_spec; try assumption; lra).
  rewrite N, Y. reflexivity.
Qed.
