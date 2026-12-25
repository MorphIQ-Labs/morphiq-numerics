(** Connect the polynomial residual to the library's Gaussian integral.
    Use the log survival slope in the tail, not a global lower bound
    on the density, which would lose the smallest probabilities. *)
From Coq Require Import Reals Lra Psatz.
From Coquelicot Require Import Coquelicot.
From Flocq Require Import Core.
From Interval Require Import Tactic.
Require Import ErfcxConstants ErfcxGaussianTarget NormalErfcxSensitivity
  NormalTailAnalytic QuantileResidual.
Open Scope R_scope.

Definition quantile_density x := exp (-x*x/2) * (inv_sqrt_pi / sqrt 2).

Lemma quantile_density_positive x : 0 < quantile_density x.
Proof.
  apply Rmult_lt_0_compat; [apply exp_pos|].
  apply Rdiv_lt_0_compat; [apply inv_sqrt_pi_positive|interval].
Qed.

Lemma quantile_density_derivative x :
  derivable_pt_lim quantile_density x (-x * quantile_density x).
Proof.
  apply is_derive_Reals. unfold quantile_density.
  auto_derive; [exact I|unfold Rdiv; field; interval].
Qed.

Theorem quantile_survival_derivative x :
  derivable_pt_lim normal_tail x (-quantile_density x).
Proof.
  assert (E : derivable_pt_lim (fun z => exp (-z*z/2)) x (-x * exp (-x*x/2))).
  { apply is_derive_Reals. auto_derive; [exact I|unfold Rdiv; field]. }
  assert (A : derivable_pt_lim (fun z => z / sqrt 2) x (/sqrt 2)).
  { apply is_derive_Reals. auto_derive; [repeat split; interval|ring]. }
  pose proof (derivable_pt_lim_comp _ gaussian_erfcx _ _ _ A
    (proj1 (is_derive_Reals _ _ _) (gaussian_erfcx_derivative _))) as T.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ E T) as D.
  pose proof (derivable_pt_lim_scal _ (/2) _ _ D) as S.
  unfold quantile_density.
  eapply derivable_pt_lim_ext with
    (f := fun z => /2 * (exp (-z*z/2) * gaussian_erfcx (z / sqrt 2))).
  - intro z. unfold normal_tail. field.
  - unfold comp, mult_real_fct, mult_fct in S.
    replace (- (exp (-x*x/2) * (inv_sqrt_pi / sqrt 2))) with
      (/2 * (-x * exp (-x*x/2) * gaussian_erfcx (x/sqrt 2) +
       exp (-x*x/2) * ((2 * (x/sqrt 2) * gaussian_erfcx (x/sqrt 2)
         - 2*inv_sqrt_pi) * /sqrt 2))).
    + exact S.
    + rewrite Rmult_minus_distr_r.
      replace (2 * (x / sqrt 2) * gaussian_erfcx (x / sqrt 2) * /sqrt 2)
        with (x * gaussian_erfcx (x / sqrt 2)).
      * field; interval.
      * generalize (gaussian_erfcx (x / sqrt 2)). intro g.
        rewrite <- (sqrt_sqrt 2) at 1 by lra. field; interval.
Qed.

Lemma quantile_hazard x : 1 <= x -> quantile_density x >= normal_tail x.
Proof.
  intro X.
  assert (Z : 0 < x/sqrt 2) by (apply Rdiv_lt_0_compat; [lra|interval]).
  pose proof (normal_erfcx_positive _ Z) as P.
  pose proof (proj2 (proj1 (normal_erfcx_derivative_bounds _ Z))) as D.
  unfold normal_erfcx_derivative in D.
  assert (M : x * gaussian_erfcx (x/sqrt 2) <= inv_sqrt_pi * sqrt 2).
  { apply Rmult_le_reg_r with (/sqrt 2); [interval|].
    replace (inv_sqrt_pi * sqrt 2 * /sqrt 2) with inv_sqrt_pi by (field; interval).
    unfold Rdiv in *. nra. }
  assert (N : gaussian_erfcx (x/sqrt 2) / 2 <= inv_sqrt_pi / sqrt 2).
  { replace (inv_sqrt_pi / sqrt 2) with (inv_sqrt_pi * sqrt 2 / 2).
    - nra.
    - rewrite <- (sqrt_sqrt 2) at 2 by lra. field; interval. }
  pose proof (Rmult_le_compat_l (exp (-x*x/2)) _ _ (Rlt_le _ _ (exp_pos _)) N).
  unfold quantile_density, normal_tail. lra.
Qed.

Theorem quantile_tail_root a b :
  1 <= a -> 1 <= b ->
  Rabs (normal_tail b - normal_tail a) <= /2^64 * normal_tail a ->
  Rabs (b-a) <= /2^63.
Proof.
  intros A B E.
  pose proof (quantile_log_probability _ _
    (proj1 (normal_tail_range a ltac:(lra))) E) as L.
  pose proof (quantile_root_transfer (fun x => ln (normal_tail x))
    (fun x => /normal_tail x * -quantile_density x) a b 1 ltac:(lra)) as T.
  rewrite Rmult_1_l in T. eapply Rle_trans; [apply T|exact L].
  intros x X. assert (P : 1 <= x) by (unfold Rmin in X; destruct Rle_dec; lra).
  pose proof (proj1 (normal_tail_range x ltac:(lra))) as Q.
  split.
  - exact (derivable_pt_lim_comp normal_tail ln _ _ _
      (quantile_survival_derivative x) (derivable_pt_lim_ln _ Q)).
  - rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq (quantile_density x)),
      Rabs_pos_eq by (left; first [apply quantile_density_positive | now apply Rinv_0_lt_compat]).
    apply Rmult_le_reg_l with (normal_tail x); [exact Q|].
    rewrite <- Rmult_assoc, Rinv_r by lra. pose proof (quantile_hazard x P). lra.
Qed.

Theorem quantile_center_root a b :
  Rabs a <= 6/5 -> Rabs b <= 6/5 ->
  Rabs (b-a) <= 8 * Rabs (normal_tail b - normal_tail a).
Proof.
  intros A B. apply Rabs_le_inv in A, B.
  pose proof (quantile_root_transfer normal_tail (fun x => -quantile_density x)
    a b (/8) ltac:(lra)) as T.
  assert (D : forall x, Rmin a b <= x <= Rmax a b ->
     derivable_pt_lim normal_tail x (-quantile_density x) /\ /8 <= Rabs (-quantile_density x)).
  { intros x X. split; [apply quantile_survival_derivative|].
    rewrite Rabs_Ropp, Rabs_pos_eq by (left; apply quantile_density_positive).
    assert (Y : -6/5 <= x <= 6/5) by
      (unfold Rmin,Rmax in X; destruct Rle_dec; lra).
    unfold quantile_density,inv_sqrt_pi. interval with (i_prec 80). }
  specialize (T D). lra.
Qed.

(** W = -g' is h in a central cell and h*g in a log cell. Its
    logarithmic derivative is respectively -b = 0 and -b = -h. *)
Definition quantile_ratio (P V W : R -> R) t :=
  quantile_density (P t) * V t / W t.

Lemma quantile_ratio_derivative P V W t d b :
  derivable_pt_lim P t (V t) -> derivable_pt_lim V t d ->
  derivable_pt_lim W t (-b * W t) -> 0 < V t -> 0 < W t ->
  derivable_pt_lim (fun x => ln (quantile_ratio P V W x)) t
    ((d + b*V t - P t * (V t)^2) / V t).
Proof.
  intros DP DV DW PV PW.
  pose proof (quantile_density_positive (P t)) as PD.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ DP (quantile_density_derivative _)) as DC.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ DC DV) as DM.
  pose proof (derivable_pt_lim_div _ _ _ _ _ DM DW ltac:(lra)) as DR.
  assert (PR : 0 < quantile_ratio P V W t).
  { apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat|]; assumption. }
  pose proof (derivable_pt_lim_comp _ ln _ _ _ DR (derivable_pt_lim_ln _ PR)) as L.
  unfold comp, div_fct, mult_fct, Rsqr, quantile_ratio in L.
  match type of L with
  | derivable_pt_lim _ _ ?v =>
    replace ((d + b*V t - P t * (V t)^2) / V t) with v by (field; repeat split; lra)
  end.
  exact L.
Qed.

Definition quantile_residual_bound (P V A W : R -> R) b r :=
  forall x, -r <= x <= r ->
    derivable_pt_lim P x (V x) /\ derivable_pt_lim V x (A x) /\
    derivable_pt_lim W x (-b * W x) /\ 0 < V x /\ 0 < W x /\
    Rabs (A x + b * V x - P x * (V x)^2) <= /2^66 * V x.

Theorem quantile_polynomial_transfer (P V A W : R -> R) b r :
  0 < r <= 3/2 ->
  Rabs (quantile_ratio P V W 0 - 1) <= /2^100 ->
  quantile_residual_bound P V A W b r ->
  forall x, -r <= x <= r ->
    derivable_pt_lim (fun z => normal_tail (P z)) x
      (quantile_ratio P V W x * -W x) /\
    Rabs (quantile_ratio P V W x - 1) <= /2^64.
Proof.
  intros R Z Cert x X. split.
  - destruct (Cert x X) as [DP [_ [_ [_ [PW _]]]]].
    unfold quantile_ratio.
    replace (quantile_density (P x) * V x / W x * -W x)
      with (-quantile_density (P x) * V x) by (field; lra).
    exact (derivable_pt_lim_comp _ _ _ _ _ DP (quantile_survival_derivative _)).
  - apply (quantile_residual_transfer _ (fun z =>
      (A z + b*V z - P z * (V z)^2) / V z) r R Z); [| | |exact X].
    + intros z T. destruct (Cert z T) as [_ [_ [_ [U [Y _]]]]].
      apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; [apply quantile_density_positive|]|]; assumption.
    + intros z T. destruct (Cert z T) as [DP [DV [DW [U [Y _]]]]].
      now apply quantile_ratio_derivative.
    + intros z T. destruct (Cert z T) as [_ [_ [_ [U [_ B]]]]].
      unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/V z)) by (left; now apply Rinv_0_lt_compat).
      eapply Rle_trans; [apply Rmult_le_compat_r; [left; now apply Rinv_0_lt_compat|exact B]|].
      rewrite Rmult_assoc, Rinv_r by lra. lra.
Qed.

Theorem quantile_center_error (P V A : R -> R) mid h t root anchor :
  0 < h -> -1 <= t <= 1 ->
  Rabs root <= 6/5 -> Rabs (P t) <= 6/5 ->
  normal_tail root = mid - h*t ->
  Rabs (normal_tail (P 0) - mid) <= anchor ->
  Rabs (quantile_ratio P V (fun _ => h) 0 - 1) <= /2^100 ->
  quantile_residual_bound P V A (fun _ => h) 0 1 ->
  Rabs (P t - root) <= 8 * (anchor + h * Rabs t * /2^64).
Proof.
  intros H T B C Q E Z R.
  pose proof (quantile_polynomial_transfer _ _ _ _ _ 1 ltac:(lra) Z R) as D.
  assert (Inside : forall x, Rabs x <= Rabs t -> -1 <= x <= 1).
  { intros x X. apply Rabs_le_inv in X. destruct (Rcase_abs t);
      [rewrite Rabs_left in X|rewrite Rabs_pos_eq in X]; lra. }
  eapply Rle_trans; [apply quantile_center_root; assumption|].
  rewrite Q. apply Rmult_le_compat_l; [lra|].
  apply (quantile_center_transfer (fun x => normal_tail (P x))
    (fun x => mid-h*x) (quantile_ratio P V (fun _ => h)) t h (/2^64) anchor H ltac:(lra)).
  - intros x X. exact (proj1 (D x (Inside x X))).
  - intros x _. apply is_derive_Reals. auto_derive; [exact I|ring].
  - intros x X. exact (proj2 (D x (Inside x X))).
  - replace (mid-h*0) with mid by ring. exact E.
Qed.

Definition quantile_log_cell mid h t := exp (-mid-h*t).

Theorem quantile_tail_error (P V A : R -> R) mid h r t root :
  let G := quantile_log_cell mid h in
  let W := fun x => h * G x in
  0 < r <= 3/2 -> -r <= t <= r ->
  1 <= root -> 1 <= P t -> normal_tail root = G t ->
  Rabs (normal_tail (P r) - G r) <= /2^66 * G r ->
  Rabs (quantile_ratio P V W 0 - 1) <= /2^100 ->
  quantile_residual_bound P V A W h r ->
  Rabs (P t - root) <= /2^63.
Proof.
  intros G W S T B C Q E Z R.
  apply quantile_tail_root; [exact B|exact C|]. rewrite Q.
  pose proof (quantile_polynomial_transfer _ _ _ _ _ _ S Z R) as D.
  apply (quantile_tail_transfer (fun x => normal_tail (P x)) G
    (quantile_ratio P V W) (fun x => -W x) t r (/2^64) ltac:(lra) ltac:(lra)).
  - intros x X. exact (proj1 (D x ltac:(lra))).
  - intros x _. unfold W, G, quantile_log_cell.
    apply is_derive_Reals. auto_derive; [exact I|unfold Rminus; ring].
  - intros x X. destruct (R x ltac:(lra)) as [_ [_ [_ [_ [Pos _]]]]]. lra.
  - intros x X. exact (proj2 (D x ltac:(lra))).
  - assert (0 < G r) by apply exp_pos. lra.
Qed.
