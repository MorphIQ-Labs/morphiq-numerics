(** The bivariate normal over the library's own functions: the kernel's [exp], [sin],
    [asin] and [norm_cdf] instantiated at the entry points proved in their directories, so
    their contracts are theorems here and the published worst-case results are the only
    assumptions about them. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool List.
Import ListNotations.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Coquelicot Require Import Coquelicot.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add.
Require ExpFast ExpAccurate ExpEntry TrigScreenConstants TrigEntry AsinKernel AsinEntry.
Require ErfcxTaylorODE ErfcxGaussianSeries NormalCentered NormalAccurateCentralCdf NormalFastDispatch
  NormalPublicModel NormalPublicScreens NormalCdfRn.
Require Import BvnKernel BvnLift BvnRound BvnLow.
Require BvnHighAssembly BvnHighRound BvnHighSteps BvnHighFinal BvnHighJoin BvnClosed BvnTies BvnTail
  BvnQ BvnArg BvnNode BvnTrig BvnSum BvnRule BvnEllipse BvnIntegral BvnRules BvnData BvnRefineLow BvnGaussTables BvnPublic BvnBounds.
Open Scope R_scope.

Definition kernel_lib : lib :=
  mk_lib ExpEntry.exp_entry TrigEntry.trig_sin_entry AsinKernel.asin_entry
    (NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf).

(** The published worst-case results the elementary functions rest on: Lefèvre and
    Muller's for [exp] and CORE-MATH's for [asin] ([docs/exp.md], [docs/asin.md]). *)
Definition exp_worst : Prop := forall x : f64, finite x ->
  B ExpEntry.c_x_zero < B x < B ExpFast.c_x_overflow ->
  (/ 2 ^ 30 <= Rabs (B x) -> ExpAccurate.midpoint_far (exp (B x)) (/ 2 ^ 113)) /\
  (/ 2 ^ 54 <= Rabs (B x) < / 2 ^ 30 -> ExpAccurate.midpoint_far (exp (B x)) (/ 2 ^ 158)).

(** * The real functions *)

(** The binary64 with the value of [v], where there is one. *)
Definition nearest (v : R) : f64 :=
  binary_normalize 53 1024 eq_refl eq_refl mode_NE
    (Ztrunc (scaled_mantissa radix2 (FLT_exp (-1074) 53) v)) (cexp radix2 (FLT_exp (-1074) 53) v) false.

(** A function of reals agreeing with the library on binary64 values, and with [g]'s
    rounding elsewhere. *)
Definition lift (f : f64 -> f64) (g : R -> R) (v : R) : R :=
  if andb (Binary.is_finite 53 1024 (nearest v)) (if Req_EM_T (B (nearest v)) v then true else false)
  then B (f (nearest v)) else rndF (g v).

Lemma nearest_of x : finite x -> finite (nearest (B x)) /\ B (nearest (B x)) = B x.
Proof.
  intros F. unfold nearest.
  pose proof (binary_normalize_correct 53 1024 eq_refl eq_refl mode_NE
    (Ztrunc (scaled_mantissa radix2 (FLT_exp (-1074) 53) (B x)))
    (cexp radix2 (FLT_exp (-1074) 53) (B x)) false) as C.
  assert (G : generic_format radix2 (FLT_exp (-1074) 53) (B x)) by apply B_fmt.
  assert (E : F2R (Float radix2 (Ztrunc (scaled_mantissa radix2 (FLT_exp (-1074) 53) (B x)))
                      (cexp radix2 (FLT_exp (-1074) 53) (B x))) = B x) by (symmetry; exact G).
  rewrite E in C.
  change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp (-1074) 53) in C.
  rewrite round_generic in C by (try apply valid_rnd_round_mode; exact G).
  rewrite Rlt_bool_true in C by apply abs_B2R_lt_emax.
  destruct C as [V [Fin _]]. split; assumption.
Qed.

Lemma lift_at f g x : finite x -> lift f g (B x) = B (f (nearest (B x))).
Proof.
  intros F. destruct (nearest_of x F) as [Fn En]. unfold lift. rewrite Fn.
  destruct (Req_EM_T (B (nearest (B x))) (B x)) as [_ | N]; [reflexivity | contradiction].
Qed.

(** A finite binary64 is fixed by its value, but for the sign of zero. *)
Lemma nearest_same x : finite x -> B x <> 0 -> nearest (B x) = x.
Proof.
  intros F N. destruct (nearest_of x F) as [Fn En].
  apply B2R_inj; [| | exact En].
  - destruct (nearest (B x)) as [s | s | s p H | s m e H]; try reflexivity; try discriminate.
    cbn in En. symmetry in En. contradiction.
  - destruct x as [s | s | s p H | s m e H]; try reflexivity; try discriminate. cbn in N. contradiction.
Qed.

(** * [exp] *)

Definition expR (v : R) : R := rndF (exp v).

Lemma exp_rel a Ee : a <= 1 -> exp a <= bpow radix2 Ee -> (0 <= Ee)%Z -> exp_worst ->
  lib_exp_rel kernel_lib expR a Ee.
Proof.
  intros Ha HE H0 W v F Hv.
  assert (Over : B v < B ExpFast.c_x_overflow).
  { rewrite ExpFast.c_x_overflow_val.
    assert (1 < 6243314768165360 / 2 ^ 43) by interval. lra. }
  destruct (ExpEntry.exp_entry_finite v F (W v F)) as [_ H].
  destruct (H Over) as [Fy By]. cbn [lib_exp kernel_lib].
  split; [exact Fy |]. split; [exact By |]. unfold expR.
  apply abs_round_le_generic; [apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53) | apply valid_rnd_N
    | apply fmtF_bpow; lia |].
  rewrite Rabs_pos_eq by (left; apply exp_pos).
  apply Rle_trans with (2 := HE). destruct (Rle_lt_or_eq_dec _ _ Hv) as [L | E]; [left; apply exp_increasing; exact L | rewrite E; right; reflexivity].
Qed.

Lemma expR_contract : exp_contract expR.
Proof.
  intros v. exists (exp v). split; [reflexivity |]. rewrite Rminus_diag_eq by reflexivity.
  rewrite Rabs_R0. apply Rmult_le_pos; [apply bpow_ge_0 | left; apply exp_pos].
Qed.

Lemma expR_rel x : -700 <= x -> x <= 1 -> BvnHighRound.rel (exp x) (expR x) BvnHighRound.u.
Proof.
  intros H0 H1. unfold BvnHighRound.rel, expR. rewrite (Rabs_pos_eq (exp x)) by (left; apply exp_pos).
  change (rndF (exp x)) with (BvnHighAssembly.rnd (exp x)).
  pose proof (BvnHighRound.rnd_rel_big (exp x)) as H. rewrite (Rabs_pos_eq (exp x)) in H by (left; apply exp_pos).
  apply H. apply Rle_trans with (exp (-700)).
  - apply Rle_trans with (bpow radix2 (-1011)); [apply bpow_le; lia |]. rewrite bpow_exp. interval.
  - destruct (Rle_lt_or_eq_dec _ _ H0) as [L | E]; [left; apply exp_increasing; exact L | rewrite E; right; reflexivity].
Qed.

Lemma expR_under x : -1000 <= x -> x < -700 -> 0 <= expR x <= 1 / 10 ^ 300.
Proof.
  intros H0 H1. unfold expR. change (rndF (exp x)) with (BvnHighAssembly.rnd (exp x)).
  pose proof (exp_pos x) as P. split.
  - rewrite <- BvnHighAssembly.rnd_0. apply BvnHighAssembly.rnd_le. lra.
  - pose proof (BvnHighRound.rnd_abs (exp x)) as H. rewrite (Rabs_pos_eq (exp x)) in H by lra.
    apply Rabs_le_inv in H. destruct H as [_ H].
    assert (E : exp x <= exp (-700)) by (left; apply exp_increasing; exact H1).
    assert (Es : exp (-700) <= 1 / 10 ^ 304 * 1000) by interval.
    assert (Hu : BvnHighRound.u * exp x <= 1 * exp x).
    { apply Rmult_le_compat_r; [lra |]. rewrite BvnHighRound.u_value. lra. }
    pose proof BvnHighSteps.eta_small as Heta.
    assert (T : 2 * (1 / 10 ^ 304 * 1000) + / 10 ^ 300 <= 3 / 10 ^ 300) by interval.
    assert (Es2 : exp (-700) <= 1 / 10 ^ 304) by interval.
    assert (T2 : 2 * (1 / 10 ^ 304) + / 10 ^ 300 <= 1 / 10 ^ 300 + 1 / 10 ^ 303) by interval.
    apply Rle_trans with (exp x + (exp x * BvnHighRound.u + BvnHighRound.eta)); [lra |].
    assert (He : BvnHighRound.eta <= / 10 ^ 320).
    { unfold BvnHighRound.eta. rewrite bpow_exp. interval with (i_prec 100). }
    assert (Hu2 : exp x * BvnHighRound.u <= 1 / 10 ^ 304).
    { apply Rle_trans with (exp x * 1); [apply Rmult_le_compat_l; [lra | rewrite BvnHighRound.u_value; lra] | lra]. }
    assert (T3 : 1 / 10 ^ 304 + (1 / 10 ^ 304 + / 10 ^ 320) <= 1 / 10 ^ 300) by interval.
    lra.
Qed.

Lemma expR_tiny v : Rabs v <= bpow radix2 (-1000) -> expR v = 1.
Proof. exact (BvnTies.exp_contract_tiny expR expR_contract v). Qed.

(** * [sin] *)

Definition sinR : R -> R := lift TrigEntry.trig_sin_entry sin.

Lemma sin_lib_rel : lib_sin_rel kernel_lib sinR.
Proof.
  intros v F Hv. cbn [lib_sin kernel_lib].
  destruct (TrigEntry.trig_sin_entry_ulp v F) as [Fy _].
  assert (E : B (TrigEntry.trig_sin_entry v) = sinR (B v)).
  { unfold sinR. rewrite (lift_at _ _ v F). destruct (Req_dec (B v) 0) as [Z0 | N].
    - destruct (nearest_of v F) as [Fn En].
      destruct (TrigEntry.trig_sin_entry_ulp v F) as [_ H1].
      destruct (TrigEntry.trig_sin_entry_ulp _ Fn) as [_ H2].
      rewrite En in H2. rewrite Z0, sin_0 in H1, H2. rewrite ulp_FLT_0 in H1, H2 by exact (eq_refl : Prec_gt_0 53).
      rewrite Rminus_0_r in H1, H2.
      assert (Small : (/ 2 + bpow radix2 (-145)) * bpow radix2 (-1074) < bpow radix2 (-1074)).
      { rewrite <- (Rmult_1_l (bpow radix2 (-1074))) at 2. apply Rmult_lt_compat_r; [apply bpow_gt_0 |].
        assert (bpow radix2 (-145) <= bpow radix2 (-2)) by (apply bpow_le; lia).
        change (bpow radix2 (-2)) with (/ 4) in H. lra. }
      assert (Zero : forall w : f64, Rabs (B w) < bpow radix2 (-1074) -> B w = 0).
      { intros w Hw. destruct (Req_dec (B w) 0) as [E | N]; [exact E |]. exfalso.
        apply (Rlt_not_le _ _ Hw).
        change (bpow radix2 (-1074)) with (bpow radix2 (3 - 1024 - 53)).
        destruct w as [s | s | s p H | s m e H]; try (exfalso; apply N; reflexivity).
        change (3 - 1024 - 53)%Z with (SpecFloat.emin 53 1024).
        apply abs_B2R_ge_emin. reflexivity. }
      try rewrite Z0.
      rewrite (Zero _ (Rle_lt_trans _ _ _ H1 Small)).
      symmetry. exact (Zero _ (Rle_lt_trans _ _ _ H2 Small)).
    - rewrite (nearest_same v F N). reflexivity. }
  split; [exact Fy |]. split; [exact E |]. rewrite <- E.
  destruct (TrigEntry.trig_sin_entry_ulp v F) as [_ H].
  pose proof (SIN_bound (B v)) as S.
  assert (Hs : Rabs (sin (B v)) <= 1) by (apply Rabs_le; lra).
  assert (U : ulp radix2 (FLT_exp (-1074) 53) (sin (B v)) <= bpow radix2 (-52)).
  { apply Rle_trans with (ulp radix2 (FLT_exp (-1074) 53) 1).
    - apply ulp_le; [apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53) | apply FLT_exp_monotone |].
      rewrite Rabs_R1. exact Hs.
    - change 1 with (bpow radix2 0). rewrite ulp_bpow. apply bpow_le. unfold FLT_exp. lia. }
  assert (H2 : (/ 2 + bpow radix2 (-145)) * ulp radix2 (FLT_exp (-1074) 53) (sin (B v)) <= 1 * bpow radix2 (-52)).
  { apply Rmult_le_compat; [| apply ulp_ge_0 | | exact U].
    - pose proof (bpow_ge_0 radix2 (-145)). lra.
    - assert (bpow radix2 (-145) <= bpow radix2 (-2)) by (apply bpow_le; lia). change (bpow radix2 (-2)) with (/ 4) in H0. lra. }
  assert (S52 : bpow radix2 (-52) <= 1) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
  pose proof (Rabs_triang (B (TrigEntry.trig_sin_entry v) - sin (B v)) (sin (B v))) as T.
  replace (B (TrigEntry.trig_sin_entry v) - sin (B v) + sin (B v)) with (B (TrigEntry.trig_sin_entry v)) in T by ring.
  change emin with (-1074)%Z in H. change prec with 53%Z in H. lra.
Qed.

Lemma sinR_contract : sin_contract sinR.
Proof.
  split.
  - intros th. unfold sinR, lift.
    destruct (andb _ _); [apply B_fmt |].
    apply generic_format_round; [apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53) | apply valid_rnd_N].
  - intros th k _ Hk Hs. unfold sinR, lift.
    assert (G : 0 <= bpow radix2 (-100) * bpow radix2 (k - 54)) by (apply Rmult_le_pos; apply bpow_ge_0).
    destruct (andb (Binary.is_finite 53 1024 (nearest th)) (if Req_EM_T (B (nearest th)) th then true else false)) eqn:C.
    + apply andb_prop in C. destruct C as [Fn C].
      destruct (Req_EM_T (B (nearest th)) th) as [E | _]; [| discriminate].
      destruct (TrigEntry.trig_sin_entry_ulp _ Fn) as [_ H]. rewrite E in H.
      change emin with (-1074)%Z in H. change prec with 53%Z in H.
      eapply Rle_trans; [exact H |].
      assert (U : ulp radix2 (FLT_exp (-1074) 53) (sin th) <= bpow radix2 (k - 53)).
      { destruct (Req_dec (sin th) 0) as [Z0 | N].
        - rewrite Z0, ulp_FLT_0 by exact (eq_refl : Prec_gt_0 53). apply bpow_le. lia.
        - rewrite ulp_neq_0 by exact N. apply bpow_le. unfold cexp, FLT_exp.
          pose proof (mag_le_bpow radix2 (sin th) k N Hs). lia. }
      replace (bpow radix2 (k - 53)) with (2 * bpow radix2 (k - 54)) in U.
      2: { replace (k - 53)%Z with (1 + (k - 54))%Z by ring. rewrite bpow_plus. reflexivity. }
      assert (E145 : bpow radix2 (-145) * 2 <= bpow radix2 (-100)).
      { change 2 with (bpow radix2 1). rewrite <- bpow_plus. apply bpow_le. lia. }
      apply Rle_trans with ((/ 2 + bpow radix2 (-145)) * (2 * bpow radix2 (k - 54))).
      * apply Rmult_le_compat_l; [pose proof (bpow_ge_0 radix2 (-145)); lra | exact U].
      * replace ((/ 2 + bpow radix2 (-145)) * (2 * bpow radix2 (k - 54)))
          with ((1 + bpow radix2 (-145) * 2) * bpow radix2 (k - 54)) by field.
        apply Rmult_le_compat_r; [apply bpow_ge_0 | lra].
    + pose proof (BvnClosed.rnd_below k (sin th) Hk Hs) as H.
      change (BvnHighAssembly.rnd (sin th)) with (rndF (sin th)) in H.
      rewrite Rmult_plus_distr_r, Rmult_1_l. lra.
Qed.

(** * [asin] *)

Lemma asin_contract rho : AsinEntry.CoreMath -> finite rho -> Rabs (B rho) <= 1 ->
  finite (lib_asin kernel_lib rho) /\
  exists Za, B (lib_asin kernel_lib rho) = rndF Za /\
    Rabs (Za - asin (B rho)) <= bpow radix2 (-62) * Rabs (asin (B rho)).
Proof.
  intros CM F H. destruct (AsinEntry.asin_entry_finite rho CM F H) as [Fy By].
  split; [exact Fy |]. exists (asin (B rho)). split; [exact By |].
  rewrite Rminus_diag_eq by reflexivity. rewrite Rabs_R0.
  apply Rmult_le_pos; [apply bpow_ge_0 | apply Rabs_pos].
Qed.

(** * [norm_cdf] *)

Definition Phi := BvnClosed.Phi.
Definition ncR : R -> R := lift (NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf) Phi.

(** Every value of [ncR] is the rounding of a [Z] within [2^-112] of [Phi], relatively. *)
Lemma ncR_rn v : exists Z, ncR v = rndF Z /\ Rabs (Z - Phi v) <= bpow radix2 (-112) * Phi v.
Proof.
  assert (P : 0 <= Phi v) by apply BvnClosed.Phi_range.
  unfold ncR, lift.
  destruct (andb (Binary.is_finite 53 1024 (nearest v)) (if Req_EM_T (B (nearest v)) v then true else false)) eqn:C.
  - apply andb_prop in C. destruct C as [Fn C].
    destruct (Req_EM_T (B (nearest v)) v) as [E | _]; [| discriminate].
    destruct (NormalCdfRn.norm_cdf_rn _ Fn) as [_ [Z [H V]]]. rewrite E in H.
    exists Z. split; [exact V |].
    change NormalAccurateCentralCdf.normal_cdf with Phi in H. rewrite (Rabs_pos_eq (Phi v)) in H by exact P. exact H.
  - exists (Phi v). split; [reflexivity |]. rewrite Rminus_diag_eq by reflexivity. rewrite Rabs_R0.
    apply Rmult_le_pos; [apply bpow_ge_0 | exact P].
Qed.

Lemma b112_small : bpow radix2 (-112) <= 1 / 10 ^ 33.
Proof. rewrite bpow_exp. interval with (i_prec 100). Qed.

Lemma ncR_close v : exists Z, ncR v = rndF Z /\ Rabs (Z - Phi v) <= bpow radix2 (-112) /\ Rabs (Z - Phi v) <= BvnHighFinal.tz.
Proof.
  destruct (ncR_rn v) as [Z [E H]]. exists Z. split; [exact E |].
  pose proof (BvnClosed.Phi_range v) as [P0 P1]. fold Phi in P0, P1.
  assert (H' : Rabs (Z - Phi v) <= bpow radix2 (-112)).
  { eapply Rle_trans; [exact H |]. rewrite <- (Rmult_1_r (bpow radix2 (-112))) at 2.
    apply Rmult_le_compat_l; [apply bpow_ge_0 | exact P1]. }
  split; [exact H' |]. unfold BvnHighFinal.tz. exact (Rle_trans _ _ _ H' b112_small).
Qed.

Lemma ncR_range v : 0 <= ncR v <= 1.
Proof.
  destruct (ncR_rn v) as [Z [E H]]. rewrite E.
  pose proof (BvnClosed.Phi_range v) as [P0 P1]. fold Phi in P0, P1.
  assert (S : bpow radix2 (-112) <= bpow radix2 (-60)) by (apply bpow_le; lia).
  assert (S1 : bpow radix2 (-60) <= 1) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
  assert (Hm : bpow radix2 (-112) * Phi v <= bpow radix2 (-112) * 1) by (apply Rmult_le_compat_l; [apply bpow_ge_0 | exact P1]).
  apply Rabs_le_inv in H.
  assert (Z0 : 0 <= Z).
  { assert (bpow radix2 (-112) * Phi v <= 1 * Phi v) by (apply Rmult_le_compat_r; [exact P0 | lra]). lra. }
  change (rndF Z) with (BvnHighAssembly.rnd Z). split.
  - rewrite <- BvnHighAssembly.rnd_0. apply BvnHighAssembly.rnd_le. exact Z0.
  - destruct (Rle_or_lt Z 1) as [L | G].
    + rewrite <- BvnHighAssembly.rnd_one. apply BvnHighAssembly.rnd_le. exact L.
    + right. change 1 with (bpow radix2 0). apply NormalPublicScreens.normal_round_power_close; [lia |].
      change (bpow radix2 0) with 1. change (0 - 54)%Z with (-54)%Z.
      rewrite Rabs_pos_eq by lra.
      assert (bpow radix2 (-112) < bpow radix2 (-54)) by (apply bpow_lt; lia). lra.
Qed.

(** The form the low rules take: within [2^-54 + 2^-112]. *)
Lemma ncR_low v : fmtF (ncR v) /\ 0 <= ncR v <= 1 /\ Rabs (ncR v - Phi v) <= BvnTail.eP.
Proof.
  destruct (ncR_close v) as [Z [E [H _]]].
  split; [rewrite E; apply generic_format_round; [apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53) | apply valid_rnd_N] |].
  split; [apply ncR_range |].
  pose proof (BvnClosed.Phi_range v) as [P0 P1]. fold Phi in P0, P1.
  pose proof (ncR_range v) as [R0 R1]. unfold BvnTail.eP.
  assert (P54 : 0 <= bpow radix2 (-54)) by apply bpow_ge_0.
  destruct (Rlt_or_le Z 0) as [N | Z0].
  - assert (ncR v = 0).
    { apply Rle_antisym; [| exact R0]. rewrite E. change (rndF Z) with (BvnHighAssembly.rnd Z).
      rewrite <- BvnHighAssembly.rnd_0. apply BvnHighAssembly.rnd_le. lra. }
    rewrite H0. apply Rabs_le_inv in H. apply Rabs_le. lra.
  - destruct (Rlt_or_le 1 Z) as [G | Z1].
    + assert (ncR v = 1).
      { apply Rle_antisym; [exact R1 |]. rewrite E. change (rndF Z) with (BvnHighAssembly.rnd Z).
        rewrite <- BvnHighAssembly.rnd_one. apply BvnHighAssembly.rnd_le. lra. }
      rewrite H0. apply Rabs_le_inv in H. apply Rabs_le. lra.
    + pose proof (BvnClosed.rnd_unit Z ltac:(lra)) as Hr.
      change (BvnHighAssembly.rnd Z) with (rndF Z) in Hr. rewrite <- E in Hr.
      assert (C : BvnHighAssembly.c54 = bpow radix2 (-54)) by reflexivity.
      pose proof (Rabs_triang (ncR v - Z) (Z - Phi v)) as T.
      replace (ncR v - Z + (Z - Phi v)) with (ncR v - Phi v) in T by ring.
      rewrite C in Hr. lra.
Qed.

Lemma ncR_rel x : x <= 0 ->
  Rabs (ncR x - Phi x) <= (BvnHighRound.u + bpow radix2 (-111)) * Phi x + BvnHighRound.eta.
Proof.
  intros _. destruct (ncR_rn x) as [Z [E H]].
  pose proof (BvnClosed.Phi_range x) as [P0 P1]. fold Phi in P0, P1.
  pose proof (BvnHighRound.rnd_abs Z) as R. change (BvnHighAssembly.rnd Z) with (rndF Z) in R. rewrite <- E in R.
  pose proof BvnHighRound.u_pos as Hu.
  assert (Hu1 : BvnHighRound.u <= / 2) by (rewrite BvnHighRound.u_value; lra).
  assert (Zb : Rabs Z <= Phi x + bpow radix2 (-112) * Phi x).
  { pose proof (Rabs_triang (Z - Phi x) (Phi x)) as T. replace (Z - Phi x + Phi x) with Z in T by ring.
    rewrite (Rabs_pos_eq (Phi x)) in T by exact P0. lra. }
  assert (M : BvnHighRound.u * Rabs Z <= BvnHighRound.u * (Phi x + bpow radix2 (-112) * Phi x))
    by (apply Rmult_le_compat_l; lra).
  assert (Q : BvnHighRound.u * (bpow radix2 (-112) * Phi x) <= bpow radix2 (-112) * Phi x).
  { rewrite <- (Rmult_1_l (bpow radix2 (-112) * Phi x)) at 2. apply Rmult_le_compat_r; [| lra].
    apply Rmult_le_pos; [apply bpow_ge_0 | exact P0]. }
  assert (D : bpow radix2 (-111) = 2 * bpow radix2 (-112)).
  { replace (-111)%Z with (1 + -112)%Z by lia. rewrite bpow_plus. reflexivity. }
  pose proof (Rabs_triang (ncR x - Z) (Z - Phi x)) as T.
  replace (ncR x - Z + (Z - Phi x)) with (ncR x - Phi x) in T by ring.
  rewrite D. nra.
Qed.

(** Both zeros give the same value: they take the same screen. *)
Lemma cdf_zero_same x y : finite x -> finite y -> B x = 0 -> B y = 0 ->
  NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf x =
  NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf y.
Proof.
  intros Fx Fy Zx Zy.
  destruct x as [s | s | s p H | s m e H]; try discriminate.
  2: { exfalso. cbn in Zx. apply eq_0_F2R in Zx. destruct s; discriminate. }
  destruct y as [t | t | t q G | t n f G]; try discriminate.
  2: { exfalso. cbn in Zy. apply eq_0_F2R in Zy. destruct t; discriminate. }
  destruct s, t; vm_compute; reflexivity.
Qed.

Lemma cdf_lib_rel : lib_ncdf_rel kernel_lib ncR.
Proof.
  intros v F. cbn [lib_norm_cdf kernel_lib].
  destruct (NormalCdfRn.norm_cdf_rn v F) as [Fy _].
  assert (E : B (NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf v) = ncR (B v)).
  { unfold ncR. rewrite (lift_at _ _ v F). destruct (Req_dec (B v) 0) as [Z0 | N].
    - destruct (nearest_of v F) as [Fn En]. f_equal. apply cdf_zero_same; try assumption.
      rewrite En. exact Z0.
    - rewrite (nearest_same v F N). reflexivity. }
  split; [exact Fy |]. split; [exact E | apply ncR_range].
Qed.

Lemma closed_contract : BvnClosed.NcdfContract kernel_lib.
Proof.
  intros v F. destruct (cdf_lib_rel v F) as [Fy [E R]]. split; [exact Fy |]. split; [rewrite E; exact R |].
  destruct (ncR_close (B v)) as [Z [EZ [_ H]]]. exists Z. split; [rewrite E; exact EZ | exact H].
Qed.

(** * The distribution function's analytic facts *)

Definition gauss (s : R) : R := exp (- (s * s) / 2).

Lemma gauss_continuous s : continuous gauss s.
Proof.
  apply (@ex_derive_continuous R_AbsRing R_NormedModule). unfold gauss. auto_derive. exact I.
Qed.

Lemma gauss_integrable a b : ex_RInt gauss a b.
Proof. apply (@ex_RInt_continuous R_CompleteNormedModule). intros s _. apply gauss_continuous. Qed.

Lemma center_integral x : NormalCentered.normal_center x = NormalCentered.normal_density_constant * RInt gauss 0 x.
Proof.
  unfold NormalCentered.normal_center, NormalCentered.normal_shape. rewrite Rmult_assoc. f_equal.
  pose proof (RInt_comp_lin (V := R_CompleteNormedModule) gauss x 0 0 1) as H.
  replace (x * 0 + 0) with 0 in H by ring. replace (x * 1 + 0) with x in H by ring.
  specialize (H (gauss_integrable 0 x)).
  rewrite <- H.
  change (x * RInt (ErfcxGaussianSeries.gaussian_scaled (x / sqrt 2)) 0 1)
    with (scal x (RInt (ErfcxGaussianSeries.gaussian_scaled (x / sqrt 2)) 0 1)).
  rewrite <- (RInt_scal (V := R_CompleteNormedModule)) by apply ErfcxGaussianSeries.gaussian_scaled_integrable.
  apply RInt_ext. intros t _. unfold ErfcxGaussianSeries.gaussian_scaled, ErfcxTaylorODE.gaussian, gauss.
  apply f_equal2; [reflexivity |]. apply f_equal.
  assert (S : sqrt 2 * sqrt 2 = 2) by (apply sqrt_sqrt; lra).
  assert (P : sqrt 2 <> 0) by (apply Rgt_not_eq, sqrt_lt_R0; lra).
  replace (- (x / sqrt 2 * t) * (x / sqrt 2 * t)) with (- (x * t * (x * t)) / (sqrt 2 * sqrt 2)) by (field; exact P).
  rewrite S. replace (x * t + 0) with (x * t) by ring. reflexivity.
Qed.

Lemma Phi_difference a b : Phi b - Phi a = NormalCentered.normal_density_constant * RInt gauss a b.
Proof.
  unfold Phi, BvnClosed.Phi, NormalAccurateCentralCdf.normal_cdf. rewrite !center_integral.
  pose proof (RInt_Chasles (V := R_CompleteNormedModule) gauss 0 a b (gauss_integrable 0 a) (gauss_integrable a b)) as H.
  change (RInt gauss 0 a + RInt gauss a b = RInt gauss 0 b) in H. rewrite <- H. ring.
Qed.

Lemma density_range : 0 < NormalCentered.normal_density_constant <= / (25066 / 10000).
Proof.
  unfold NormalCentered.normal_density_constant. split; interval with (i_prec 60).
Qed.

Lemma Phi_mono a b : a <= b -> Phi a <= Phi b.
Proof.
  intros H. assert (0 <= Phi b - Phi a); [| lra]. rewrite Phi_difference.
  apply Rmult_le_pos; [apply Rlt_le, density_range |].
  apply RInt_ge_0; [exact H | apply gauss_integrable |]. intros s _. left. apply exp_pos.
Qed.

Lemma Phi_lipschitz_le x1 x2 : x1 <= x2 -> x2 <= 0 ->
  Rabs (Phi x2 - Phi x1) <= (x2 - x1) * exp (- (x2 * x2 / 2)) / (25066 / 10000).
Proof.
  intros H H2. pose proof (Phi_mono x1 x2 H) as M. rewrite Rabs_pos_eq by lra. rewrite Phi_difference.
  destruct density_range as [C0 C1].
  assert (I : RInt gauss x1 x2 <= (x2 - x1) * exp (- (x2 * x2 / 2))).
  { replace ((x2 - x1) * exp (- (x2 * x2 / 2))) with (RInt (fun _ : R => exp (- (x2 * x2 / 2))) x1 x2)
      by (rewrite RInt_const; reflexivity).
    apply RInt_le; [exact H | apply gauss_integrable | apply ex_RInt_const |].
    intros s Hs. unfold gauss.
    assert (L : - (s * s) / 2 <= - (x2 * x2 / 2)) by nra.
    destruct (Rle_lt_or_eq_dec _ _ L) as [Lt | Eq]; [left; apply exp_increasing; exact Lt | rewrite Eq; right; reflexivity]. }
  assert (I0 : 0 <= RInt gauss x1 x2) by (apply RInt_ge_0; [exact H | apply gauss_integrable | intros s _; left; apply exp_pos]).
  unfold Rdiv at 2. rewrite Rmult_comm. apply Rmult_le_compat; [exact I0 | lra | exact I | exact C1].
Qed.

Lemma Phi_lipschitz x1 x2 : x1 <= 0 -> x2 <= 0 ->
  Rabs (Phi x1 - Phi x2) <= Rabs (x1 - x2) * exp (- (Rmin (- x1) (- x2) * Rmin (- x1) (- x2) / 2)) / (25066 / 10000).
Proof.
  intros H1 H2. destruct (Rle_or_lt x1 x2) as [L | L].
  - rewrite Rabs_minus_sym, (Rabs_left1 (x1 - x2)) by lra. replace (- (x1 - x2)) with (x2 - x1) by ring.
    rewrite Rmin_right by lra. replace (- x2 * - x2) with (x2 * x2) by ring. apply Phi_lipschitz_le; assumption.
  - rewrite (Rabs_pos_eq (x1 - x2)) by lra. rewrite Rmin_left by lra.
    replace (- x1 * - x1) with (x1 * x1) by ring. apply Phi_lipschitz_le; lra.
Qed.

Lemma Phi_low v : v <= 0 -> 0 <= Phi v <= / 2.
Proof.
  intros H. destruct (Rle_lt_or_eq_dec _ _ H) as [N | ->].
  - exact (BvnClosed.Phi_negative v N).
  - unfold Phi. rewrite BvnClosed.Phi_zero. lra.
Qed.

Lemma Phi_half v : v <= 0 -> 0 <= Phi v <= 1 / 2.
Proof. intros H. pose proof (Phi_low v H). lra. Qed.

Lemma ncR_con v : exists Z, ncR v = BvnHighAssembly.rnd Z /\ Rabs (Z - Phi v) <= BvnHighFinal.tz.
Proof. destruct (ncR_close v) as [Z [E [_ H]]]. exists Z. split; assumption. Qed.

(** * Every regime at the public function, over the library *)

(** [rho] near zero, [rho = 1] and [rho = -1] ([BvnClosed]). *)
Theorem library_independent_ok x y rho : finite x -> finite y -> finite rho -> B x <= B y -> -39 < B x -> B y < 39 ->
  Rabs (B rho) < bpow radix2 (-52) ->
  finite (bivariate_norm_cdf kernel_lib x y rho) /\
  Rabs (B (bivariate_norm_cdf kernel_lib x y rho) - BvnClosed.independent_value (B x) (B y) (B rho))
    <= BvnClosed.closed_bound.
Proof. exact (BvnClosed.public_independent_ok kernel_lib x y rho closed_contract). Qed.

Theorem library_comonotone_ok x y : finite x -> finite y -> B x <= B y -> -39 < B x -> B y < 39 ->
  finite (bivariate_norm_cdf kernel_lib x y k1) /\
  Rabs (B (bivariate_norm_cdf kernel_lib x y k1) - Phi (B x)) <= BvnClosed.single_bound.
Proof. exact (BvnClosed.public_comonotone_ok kernel_lib x y closed_contract). Qed.

Theorem library_countermonotone_ok x y : finite x -> finite y -> B x <= B y -> -39 < B x -> B y < 39 ->
  finite (bivariate_norm_cdf kernel_lib x y kneg1) /\
  Rabs (B (bivariate_norm_cdf kernel_lib x y kneg1) - Rmax 0 (Phi (B x) - Phi (- B y))) <= BvnClosed.closed_bound.
Proof. exact (BvnClosed.public_countermonotone_ok kernel_lib x y closed_contract). Qed.

(** The low rules, under the published worst cases, Plackett's identity and the
    Gauss-Legendre remainder. *)
Theorem library_low_ok (rho x y : f64) :
  exp_worst -> AsinEntry.CoreMath ->
  finite rho -> regime_of rho = Some Low -> BvnPublic.inside x y ->
  0 <= Phi (B x) * Phi (B y)
       + BvnIntegral.Iint (B x * B x + B y * B y) (B x * B y) (asin (B rho)) / (2 * PI) <= 1 ->
  (let i := BvnPublic.rule_of rho in let n := nth i BvnBounds.rule_order 0%nat in
   let asr := B (lib_asin kernel_lib rho) in
   forall nodes,
     BvnRefineLow.nodes_match (rndF (asr / (2 * BvnTail.TAU)))
       (combine (fst (low_correlation_rule rho)) (snd (low_correlation_rule rho))) nodes ->
     List.Forall2 (BvnRule.ok (nth i BvnPublic.rule_angle 0) (rndF (asr / (2 * BvnTail.TAU)))) nodes
       (nth i BvnPublic.rule_data []) ->
     List.Forall (BvnGaussTables.gauss_node n) nodes ->
     Rabs (BvnIntegral.Iint (B x * B x + B y * B y) (B x * B y) asr
           - asr / 2 * BvnSum.sumR (map (fun nd => BvnRule.nW nd * exp (- BvnRule.Qn (B x) (B y) asr nd)) nodes))
     <= BvnEllipse.trunc_bound (nth i BvnPublic.rule_angle 0)
          (fst (nth i BvnPublic.rule_ellipse (0, 0%nat))) (snd (nth i BvnPublic.rule_ellipse (0, 0%nat)))) ->
  finite (bivariate_norm_cdf kernel_lib x y rho) /\
  Rabs (B (bivariate_norm_cdf kernel_lib x y rho)
        - (Phi (B x) * Phi (B y)
           + BvnIntegral.Iint (B x * B x + B y * B y) (B x * B y) (asin (B rho)) / (2 * PI)))
    <= nth (BvnPublic.rule_of rho) BvnPublic.rule_bound_of 0.
Proof.
  intros We CM Fr Reg Hin Hp HT.
  assert (E1 : exp 0 <= bpow radix2 1) by (rewrite exp_0; change (bpow radix2 1) with 2; lra).
  assert (Hr1 : Rabs (B rho) <= 1).
  { destruct (BvnTies.low_rule_limit_ok rho Fr Reg) as [_ H].
    pose proof (BvnPublic.rule_of_lt rho) as Hi. fold (BvnPublic.rule_of rho) in H.
    eapply Rle_trans; [exact H |]. destruct (BvnPublic.rule_of rho) as [| [| [| [| [| [| i]]]]]]; [.. | lia];
      cbn [nth BvnTies.rule_limits]; lra. }
  exact (BvnBounds.bivariate_low_ok kernel_lib expR sinR ncR Phi rho x y
    (exp_rel 0 1 ltac:(lra) E1 ltac:(lia) We) sin_lib_rel cdf_lib_rel expR_contract sinR_contract ncR_low
    BvnClosed.Phi_range (asin_contract rho CM Fr Hr1) Fr Reg Hin Hp HT).
Qed.

(** The high branch, under the published worst cases of [exp] and the cited analysis. *)
Section LibraryHigh.
Variables (I : R -> R -> R) (rho x y : f64).
Hypotheses (We : exp_worst) (Frho : finite rho) (Reg : regime_of rho = Some High) (Hin : BvnPublic.inside x y).
Let a := sqrt ((1 - Rabs (B rho)) * (1 + Rabs (B rho))).

Let Hexp : lib_exp_rel kernel_lib expR 1 2.
Proof.
  apply (exp_rel 1 2); [lra | | lia | exact We].
  change (bpow radix2 2) with 4. interval.
Qed.

Theorem library_high_pos_ok : 0 < B rho ->
  BvnBounds.analysis_of Phi I rho ((- B x - - B y) * (- B x - - B y)) (- B x * - B y)
    (BvnHighAssembly.rnd (- B x * - B y)) ->
  0 <= Phi (B x) - I 0 a / (2 * PI) <= 1 ->
  finite (bivariate_norm_cdf kernel_lib x y rho) /\
  Rabs (B (bivariate_norm_cdf kernel_lib x y rho) - (Phi (B x) - I 0 a / (2 * PI))) <= 2708 / 10 ^ 19.
Proof.
  intros Hr A HP.
  exact (BvnBounds.bivariate_high_pos_ok kernel_lib expR ncR Phi I rho Hexp cdf_lib_rel expR_rel expR_under expR_tiny
    ncR_rel ncR_con ncR_range BvnClosed.Phi_range Phi_half Phi_lipschitz Frho Reg x y Hin Hr A HP).
Qed.

Theorem library_high_neg_ok : B rho < 0 ->
  BvnBounds.analysis_of Phi I rho ((- B x - - - B y) * (- B x - - - B y)) (- B x * - - B y)
    (BvnHighAssembly.rnd (- B x * - - B y)) ->
  0 <= I 0 a / (2 * PI) + Rmax 0 (Phi (B x) - Phi (- B y)) <= 1 ->
  finite (bivariate_norm_cdf kernel_lib x y rho) /\
  Rabs (B (bivariate_norm_cdf kernel_lib x y rho) - (I 0 a / (2 * PI) + Rmax 0 (Phi (B x) - Phi (- B y))))
    <= 3333 / 10 ^ 19.
Proof.
  intros Hr A HP.
  exact (BvnBounds.bivariate_high_neg_ok kernel_lib expR ncR Phi I rho Hexp cdf_lib_rel expR_rel expR_under expR_tiny
    ncR_rel ncR_con ncR_range BvnClosed.Phi_range Phi_mono Phi_half Phi_lipschitz Frho Reg x y Hin Hr A HP).
Qed.
End LibraryHigh.
