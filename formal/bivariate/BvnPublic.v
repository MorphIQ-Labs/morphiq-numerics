(** The quadrature regimes at the public function: for every correlation selecting a low
    rule or the high branch, and finite ordered thresholds the saturation tests leave, the
    value [bivariate_norm_cdf] returns against the exact value, with every range condition
    of the branch theorems derived from [cdf] and the regime ([BvnClosed.v] has the other
    regimes, and [BvnClosed.cdf_swap] the other order of thresholds). *)
From Coq Require Import Reals ZArith Lia Lra Psatz List.
Import ListNotations.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Coquelicot Require Import Coquelicot.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Sqrt IEEE64Div Encodings RoundingTest.
Require Import BvnKernel BvnLift BvnTableFacts BvnRound BvnQ BvnTrig BvnArg BvnNode BvnLow BvnSum BvnQuadG BvnTail BvnRule BvnEllipse BvnIntegral BvnFinal BvnTop BvnLowRule BvnRules BvnData BvnBudget BvnRefineLow BvnTies.
Require BvnHighAssembly BvnHighRound BvnHighSteps BvnHighFinal BvnHighJoin.
Open Scope R_scope.

Local Opaque fadd fsub fmul fdiv fsqrt fneg.

(** Ordered thresholds that no saturation test takes. *)
Definition inside (x y : f64) : Prop :=
  finite x /\ finite y /\ B x <= B y /\ -39 < B x /\ B y < 39.

Lemma ordered_fle x y : inside x y -> fle x y = true.
Proof. intros (Fx & Fy & H & _). apply (fle_iff x y Fx Fy). exact H. Qed.

(** * The low-correlation rules *)

(** Each rule's angle cover, node data and bound, in the order of [low_rules]. *)
Definition rule_angle : list R := [A6; A8; A12; A14; A20; A24].
Definition rule_data : list (list Dat) := [dats_6; dats_8; dats_12; dats_14; dats_20; dats_24].
Definition rule_ellipse : list (R * nat) := [(R6, 6%nat); (R8, 8%nat); (R12, 12%nat); (R14, 14%nat); (R20, 20%nat); (R24, 24%nat)].
Definition rule_bound_of : list R :=
  [207 / 10 ^ 18; 231 / 10 ^ 18; 276 / 10 ^ 18; 295 / 10 ^ 18; 348 / 10 ^ 18; 372 / 10 ^ 18].

Definition rule_of (rho : f64) : nat := low_rule_index (fabs rho) low_rule_limits.

Lemma rule_of_lt rho : (rule_of rho < 6)%nat.
Proof.
  unfold rule_of. pose proof (low_rule_index_le (fabs rho) low_rule_limits) as H.
  change (length low_rule_limits) with 5%nat in H. lia.
Qed.

Lemma rule_cover i : (i < 6)%nat ->
  nth i rule_limits 0 + 2 / 10 ^ 4 <= sin (nth i rule_angle 0) /\
  0 <= nth i rule_angle 0 <= 6 / 5 /\ (length (nth i rule_data []) <= 24)%nat.
Proof.
  intros H.
  destruct i as [| [| [| [| [| [| i]]]]]]; [ | | | | | | lia];
    cbn [nth rule_limits rule_angle rule_data].
  all: split; [| split; [unfold A6, A8, A12, A14, A20, A24; lra | vm_compute; lia]].
  - destruct asin_cover_6 as [C _]. lra.
  - destruct asin_cover_8 as [C _]. lra.
  - destruct asin_cover_12 as [C _]. lra.
  - destruct asin_cover_14 as [C _]. lra.
  - destruct asin_cover_20 as [C _]. lra.
  - destruct asin_cover_24 as [C _]. lra.
Qed.

Lemma ranges_all sinI A asr Kh nodes dats :
  sin_contract sinI -> bpow radix2 (-53) <= Rabs asr -> Rabs asr <= A -> A <= 6 / 5 ->
  List.Forall2 (ok A Kh) nodes dats -> List.Forall (node_ranges sinI asr) nodes.
Proof.
  intros C H1 H2 H3 H. induction H as [| n d ns ds Hn Hr IH]; constructor; [| exact IH].
  exact (node_ranges_ok sinI A asr Kh n d C H1 H2 H3 Hn).
Qed.

Lemma ok_len A Kh nodes dats : List.Forall2 (ok A Kh) nodes dats -> length nodes = length dats.
Proof. intros H. induction H as [| n d ns ds _ _ IH]; simpl; [| rewrite IH]; reflexivity. Qed.

Section Low.
Variables (L : lib) (expI sinI ncI Phi : R -> R) (rho : f64).
(** The library's contracts. *)
Hypotheses (Hexp : lib_exp_rel L expI 0 1) (Hsin : lib_sin_rel L sinI) (Hnc : lib_ncdf_rel L ncI).
Hypotheses (Cexp : exp_contract expI) (Csin : sin_contract sinI).
Hypothesis Cnc : forall v, fmtF (ncI v) /\ 0 <= ncI v <= 1 /\ Rabs (ncI v - Phi v) <= eP.
Hypothesis PhiRg : forall v, 0 <= Phi v <= 1.
Hypothesis Casin : finite (lib_asin L rho) /\
  exists Za, B (lib_asin L rho) = rndF Za /\ Rabs (Za - asin (B rho)) <= bpow radix2 (-62) * Rabs (asin (B rho)).
Hypotheses (Frho : finite rho) (Reg : regime_of rho = Some Low).

Let i := rule_of rho.
Let asr := B (lib_asin L rho).
(** The table against the exact rule: the stored abscissas and weights are nodes of the
    selected rule meeting its data. *)
Variable nodes : list NodeS.
Hypothesis Hm : nodes_match (rndF (asr / (2 * TAU)))
  (combine (fst (low_correlation_rule rho)) (snd (low_correlation_rule rho))) nodes.
Hypothesis Hok : List.Forall2 (ok (nth i rule_angle 0) (rndF (asr / (2 * TAU)))) nodes (nth i rule_data []).

(** The angle is in the selected rule's range. *)
Lemma angle_range : bpow radix2 (-53) <= Rabs asr /\ Rabs asr <= nth i rule_angle 0.
Proof.
  destruct (low_rule_limit_ok rho Frho Reg) as [Hlo Hhi]. fold (rule_of rho) in Hhi. fold i in Hhi.
  destruct (rule_cover i (rule_of_lt rho)) as [Hc [[HA0 HA1] _]].
  set (A := nth i rule_angle 0) in *.
  assert (Hr : Rabs (asin (B rho)) <= A - 1 / 10 ^ 4) by (apply (asin_le_A (B rho) (nth i rule_limits 0) A); lra).
  assert (Hlow : bpow radix2 (-52) <= Rabs (asin (B rho))).
  { assert (Hrr : -1 <= B rho <= 1).
    { apply Rabs_le_between. assert (sin A <= 1) by (pose proof (SIN_bound A) as [_ H]; exact H). lra. }
    pose proof (sin_lip 0 (asin (B rho))) as H. rewrite sin_0 in H.
    replace (0 - sin (asin (B rho))) with (- sin (asin (B rho))) in H by ring.
    replace (0 - asin (B rho)) with (- asin (B rho)) in H by ring.
    rewrite !Rabs_Ropp, (sin_asin _ Hrr) in H. lra. }
  destruct Casin as [_ [Za [E HZ]]]. fold asr in E.
  assert (H62 : bpow radix2 (-62) <= / 1000000).
  { apply Rle_trans with (bpow radix2 (-20)); [apply bpow_le; lia |].
    change (bpow radix2 (-20)) with (/ 1048576). lra. }
  assert (HZa : Rabs (Za - asin (B rho)) <= / 1000000 * Rabs (asin (B rho))).
  { eapply Rle_trans; [exact HZ |]. apply Rmult_le_compat_r; [apply Rabs_pos | exact H62]. }
  pose proof (Rabs_triang (Za - asin (B rho)) (asin (B rho))) as T1.
  replace (Za - asin (B rho) + asin (B rho)) with Za in T1 by ring.
  pose proof (Rabs_triang (asin (B rho) - Za) Za) as T2.
  replace (asin (B rho) - Za + Za) with (asin (B rho)) in T2 by ring.
  rewrite Rabs_minus_sym in T2.
  assert (Z1 : bpow radix2 (-53) <= Rabs Za).
  { assert (E52 : bpow radix2 (-52) = 2 * bpow radix2 (-53))
      by (replace (-52)%Z with (1 + -53)%Z by lia; rewrite bpow_plus; reflexivity).
    pose proof (bpow_gt_0 radix2 (-53)). lra. }
  assert (Z2 : Rabs Za <= A - 1 / 10 ^ 4 / 2) by lra.
  assert (Fmt : generic_format radix2 (FLT_exp (-1074) 53) (bpow radix2 (-53)))
    by (apply fmtF_bpow; lia).
  rewrite E. split.
  - change rndF with (round radix2 (FLT_exp (-1074) 53) (Znearest (fun z => negb (Z.even z)))).
    apply abs_round_ge_generic; [apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53) | apply valid_rnd_N | exact Fmt | exact Z1].
  - pose proof (BvnHighRound.rnd_abs Za) as H. change (BvnHighAssembly.rnd Za) with (rndF Za) in H.
    pose proof (Rabs_triang (rndF Za - Za) Za) as T.
    replace (rndF Za - Za + Za) with (rndF Za) in T by ring.
    assert (Hu : BvnHighRound.u * Rabs Za <= BvnHighRound.u * 2).
    { apply Rmult_le_compat_l; [apply Rlt_le, BvnHighRound.u_pos | lra]. }
    assert (Hs : BvnHighRound.u * 2 + BvnHighRound.eta <= 1 / 10 ^ 4 / 2).
    { pose proof BvnHighSteps.eta_small. rewrite BvnHighRound.u_value.
      assert (1 / 9007199254740992 * 2 + / 10 ^ 300 <= 1 / 10 ^ 4 / 2) by interval. lra. }
    lra.
Qed.

(** The returned value, [R], against [Phi x Phi y + (1 / 2 pi) int_0^{asin rho} f], each
    rule within its published bound. *)
Theorem public_low_ok (x y : f64) :
  inside x y ->
  0 <= Phi (B x) * Phi (B y) + Iint (B x * B x + B y * B y) (B x * B y) (asin (B rho)) / (2 * PI) <= 1 ->
  Rabs (Iint (B x * B x + B y * B y) (B x * B y) asr
        - asr / 2 * sumR (map (fun n => nW n * exp (- Qn (B x) (B y) asr n)) nodes))
  <= trunc_bound (nth i rule_angle 0) (fst (nth i rule_ellipse (0, 0%nat))) (snd (nth i rule_ellipse (0, 0%nat))) ->
  finite (bivariate_norm_cdf L x y rho) /\
  Rabs (B (bivariate_norm_cdf L x y rho)
        - (Phi (B x) * Phi (B y) + Iint (B x * B x + B y * B y) (B x * B y) (asin (B rho)) / (2 * PI)))
    <= nth i rule_bound_of 0.
Proof.
  intros Hin Hprob Htrunc. pose proof Hin as (Fx & Fy & Hxy & Hxl & Hyu).
  destruct (low_rule_limit_ok rho Frho Reg) as [Hlo Hhi]. fold (rule_of rho) in Hhi. fold i in Hhi.
  destruct (rule_cover i (rule_of_lt rho)) as [_ [[HA0 HA1] Hlen24]].
  destruct angle_range as [Ha1 Ha2].
  assert (Hlen : (length nodes <= 24)%nat).
  { rewrite (ok_len _ _ _ _ Hok). exact Hlen24. }
  assert (Hxe : exb x (B x) 6).
  { split; [exact Fx | split; [reflexivity |]]. change (bpow radix2 6) with 64. apply Rabs_le. lra. }
  assert (Hye : exb y (B y) 6).
  { split; [exact Fy | split; [reflexivity |]]. change (bpow radix2 6) with 64. apply Rabs_le. lra. }
  assert (Hae : exb (lib_asin L rho) asr 1).
  { split; [exact (proj1 Casin) | split; [reflexivity |]]. change (bpow radix2 1) with 2. fold asr. lra. }
  unfold bivariate_norm_cdf.
  destruct (build_table L rho) as [t |] eqn:Eb.
  2: { unfold build_table in Eb. rewrite Reg in Eb. destruct (low_correlation_rule rho). discriminate. }
  destruct (build_table_low L rho t Reg Eb) as [Tr [Ta Tn]].
  rewrite (cdf_low L t x y Tr Fx Fy (ordered_fle x y Hin) Hxl Hyu).
  assert (Hranges : List.Forall (node_ranges sinI asr) nodes).
  { exact (ranges_all sinI _ asr _ nodes _ Csin Ha1 Ha2 HA1 Hok). }
  assert (Hae' : exb (t_asr t) asr 1) by (rewrite Ta; exact Hae).
  pose proof (kernel_low_ok L expI sinI ncI Hexp Hsin Hnc t x y (B x) (B y) asr (rndF (asr / (2 * TAU)))
    (fst (low_correlation_rule rho)) (snd (low_correlation_rule rho)) nodes Tn Hae' eq_refl Hm
    (low_pairs_finite rho _ _ (surjective_pairing _)) Hranges Hlen Hxe Hye) as Hk.
  split; [exact (exb_fin _ _ _ Hk) |]. rewrite (exb_val _ _ _ Hk).
  assert (Fmx : fmtF (B x)) by apply B_fmt.
  assert (Fmy : fmtF (B y)) by apply B_fmt.
  assert (Hx64 : Rabs (B x) <= 64) by (apply Rabs_le; lra).
  assert (Hy64 : Rabs (B y) <= 64) by (apply Rabs_le; lra).
  destruct (Cnc (B x)) as [Fpx [Hpx Epx]]. destruct (Cnc (B y)) as [Fpy [Hpy Epy]].
  assert (Hasin : exists Za, asr = rndF Za /\ Rabs (Za - asin (B rho)) <= bpow radix2 (-62) * Rabs (asin (B rho)))
    by exact (proj2 Casin).
  pose proof Htrunc as Ht.
  pose proof (rule_of_lt rho) as Hi. fold i in Hi.
  clear Hk Hranges Hm.
  destruct i as [| [| [| [| [| [| j]]]]]]; [ | | | | | | lia];
    cbn [nth rule_limits rule_angle rule_data rule_ellipse rule_bound_of fst snd] in *.
  - eapply low_6; eauto.
  - eapply low_8; eauto.
  - eapply low_12; eauto.
  - eapply low_14; eauto.
  - eapply low_20; eauto.
  - eapply low_24; eauto.
Qed.
End Low.

(** * The high-correlation branch *)

Lemma high_facts (rho : f64) : finite rho -> regime_of rho = Some High ->
  925 / 1000 <= Rabs (B rho) <= 1 - BvnHighRound.u.
Proof.
  intros F Reg.
  assert (Fa : finite (fabs rho)) by (unfold fabs, b64_abs; rewrite is_finite_Babs; exact F).
  assert (Va : B (fabs rho) = Rabs (B rho)) by (unfold fabs; apply B_abs).
  unfold regime_of in Reg.
  destruct (orb (fisnan rho) (fgt (fabs rho) k1)) eqn:E0; [discriminate |].
  destruct (flt (fabs rho) keps); [discriminate |].
  destruct (feq rho k1) eqn:E1; [discriminate |]. destruct (feq rho kneg1) eqn:E2; [discriminate |].
  destruct (flt (fabs rho) ksplit) eqn:E3; [discriminate |].
  apply Bool.orb_false_iff in E0. destruct E0 as [_ E0].
  assert (Hle : Rabs (B rho) <= 1).
  { apply Rnot_lt_le. intros H.
    assert (fgt (fabs rho) k1 = true).
    { apply (fgt_iff _ _ Fa (exb_fin _ _ _ exb_k1)). rewrite (exb_val _ _ _ exb_k1), Va. exact H. }
    congruence. }
  assert (Hne : Rabs (B rho) <> 1).
  { intros H. destruct (Rle_or_lt 0 (B rho)) as [Hp | Hn].
    - rewrite Rabs_pos_eq in H by exact Hp.
      assert (feq rho k1 = true).
      { apply (feq_iff _ _ F (exb_fin _ _ _ exb_k1)). rewrite (exb_val _ _ _ exb_k1). exact H. }
      congruence.
    - rewrite Rabs_left in H by exact Hn.
      assert (feq rho kneg1 = true).
      { apply (feq_iff _ _ F (exb_fin _ _ _ exb_kneg1)). rewrite (exb_val _ _ _ exb_kneg1). lra. }
      congruence. }
  split.
  - assert (Fs : finite ksplit) by reflexivity.
    assert (Hs : 925 / 1000 <= B ksplit).
    { change ksplit with (aw 4606506878855911834).
      rewrite (limit_value 4606506878855911834 8331659310635418 53) by (try (vm_compute; reflexivity); lia).
      change (bpow radix2 (- Z.of_nat 53)) with (/ 9007199254740992). lra. }
    apply Rle_trans with (1 := Hs). apply Rnot_lt_le. intros H.
    assert (flt (fabs rho) ksplit = true) by (apply (flt_iff _ _ Fa Fs); rewrite Va; exact H).
    congruence.
  - assert (Fm : generic_format radix2 (FLT_exp (-1074) 53) (Rabs (B rho)))
      by (apply generic_format_abs; apply B_fmt).
    assert (Hlt : Rabs (B rho) < bpow radix2 0) by (change (bpow radix2 0) with 1; lra).
    assert (H : Rabs (B rho) <= pred radix2 (FLT_exp (-1074) 53) (bpow radix2 0)).
    { apply pred_ge_gt; [apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53) | exact Fm | | exact Hlt].
      apply fmtF_bpow. lia. }
    rewrite pred_bpow in H. change (bpow radix2 0) with 1 in H.
    change (bpow radix2 (FLT_exp (-1074) 53 0)) with (bpow radix2 (-53)) in H. exact H.
Qed.

Section High.
Variables (L : lib) (expT nc Phi : R -> R) (exact : bool -> list (R * R)) (I : R -> R -> R) (rho : f64).
Hypothesis Hexp : lib_exp_rel L expT 1 2.
Hypothesis Hnc : lib_ncdf_rel L nc.
Hypothesis Hex7 : forall x, -700 <= x -> x <= 1 -> BvnHighRound.rel (exp x) (expT x) BvnHighRound.u.
Hypothesis Hexu : forall x, -1000 <= x -> x < -700 -> 0 <= expT x <= 1 / 10 ^ 300.
Hypothesis Htiny : forall v, Rabs v <= bpow radix2 (-1000) -> expT v = 1.
Hypothesis Hncr : forall x, x <= 0 -> Rabs (nc x - Phi x) <= (BvnHighRound.u + bpow radix2 (-111)) * Phi x + BvnHighRound.eta.
Hypothesis Hcon : forall x, exists Z, nc x = BvnHighAssembly.rnd Z /\ Rabs (Z - Phi x) <= BvnHighFinal.tz.
Hypothesis Hrg : forall x, 0 <= nc x <= 1.
Hypothesis PhiRg : forall x, 0 <= Phi x <= 1.
Hypothesis PhiMono : forall x y, x <= y -> Phi x <= Phi y.
Hypothesis PhiA : forall x, x <= 0 -> 0 <= Phi x <= 1 / 2.
Hypothesis PhiL : forall x1 x2, x1 <= 0 -> x2 <= 0 ->
  Rabs (Phi x1 - Phi x2) <= Rabs (x1 - x2) * exp (- (Rmin (- x1) (- x2) * Rmin (- x1) (- x2) / 2)) / (25066 / 10000).
Hypothesis Htab : BvnHighJoin.table_near exact.
Hypotheses (Frho : finite rho) (Reg : regime_of rho = Some High).

Let a := sqrt ((1 - Rabs (B rho)) * (1 + Rabs (B rho))).

Lemma public_high_is x y : inside x y ->
  bivariate_norm_cdf L x y rho = high_correlation L (fneg x) (fneg y) rho.
Proof.
  intros Hin. pose proof Hin as (Fx & Fy & Hxy & Hxl & Hyu).
  unfold bivariate_norm_cdf, build_table. rewrite Reg.
  unfold cdf. rewrite (ordered_fle x y Hin). cbv iota. unfold degenerate_limit.
  rewrite (fisnan_finite x Fx), (fisnan_finite y Fy). cbn [orb].
  assert (Fs : finite ksaturated) by exact (proj1 exb_ksaturated).
  assert (Vs : B ksaturated = 39) by exact (proj1 (proj2 exb_ksaturated)).
  assert (Fn : finite (fneg ksaturated)) by exact (exb_fin _ _ _ (exb_neg _ _ _ exb_ksaturated)).
  assert (Vn : B (fneg ksaturated) = - 39) by exact (exb_val _ _ _ (exb_neg _ _ _ exb_ksaturated)).
  assert (E1 : fle x (fneg ksaturated) = false).
  { destruct (fle x (fneg ksaturated)) eqn:E; [| reflexivity]. exfalso.
    apply (fle_iff _ _ Fx Fn) in E. rewrite Vn in E. lra. }
  assert (E2 : fge y ksaturated = false).
  { destruct (fge y ksaturated) eqn:E; [| reflexivity]. exfalso.
    apply (fge_iff _ _ Fy Fs) in E. rewrite Vs in E. lra. }
  rewrite E1, E2. reflexivity.
Qed.

Lemma thresholds x : finite x -> -39 < B x < 39 -> exb (fneg x) (- B x) 6 /\ Rabs (- B x) <= 39.
Proof.
  intros F H. split.
  - apply exb_neg. split; [exact F | split; [reflexivity |]]. change (bpow radix2 6) with 64. apply Rabs_le. lra.
  - rewrite Rabs_Ropp. apply Rabs_le. lra.
Qed.

Lemma rho_exb : exb rho (B rho) 0.
Proof.
  split; [exact Frho | split; [reflexivity |]]. change (bpow radix2 0) with 1.
  pose proof (high_facts rho Frho Reg). pose proof BvnHighRound.u_pos. lra.
Qed.

(** Positive correlation: [Phi x - J / 2 pi], [J] the integral for [bs = (y - x)^2],
    [hk = x y]. *)
Theorem public_high_pos_ok x y : inside x y -> 0 < B rho ->
  BvnHighJoin.analysis Phi exact I ((- B x - - B y) * (- B x - - B y)) (- B x * - B y)
    (BvnHighAssembly.rnd (- B x * - B y)) a ->
  0 <= Phi (B x) - I 0 a / (2 * PI) <= 1 ->
  finite (bivariate_norm_cdf L x y rho) /\
  Rabs (B (bivariate_norm_cdf L x y rho) - (Phi (B x) - I 0 a / (2 * PI))) <= 2708 / 10 ^ 19.
Proof.
  intros Hin Hr A HP. pose proof Hin as (Fx & Fy & Hxy & Hxl & Hyu).
  destruct (thresholds x Fx ltac:(lra)) as [Hh Hb1]. destruct (thresholds y Fy ltac:(lra)) as [Hk Hb2].
  rewrite (public_high_is x y Hin).
  destruct (high_facts rho Frho Reg) as [Hr0 Hr1].
  assert (Hn : flt rho k0 = false).
  { destruct (flt rho k0) eqn:E; [| reflexivity]. exfalso.
    apply (flt_iff _ _ Frho (exb_fin _ _ _ exb_k0)) in E. rewrite (exb_val _ _ _ exb_k0) in E. lra. }
  assert (Hp : fgt rho k0 = true).
  { apply (fgt_iff _ _ Frho (exb_fin _ _ _ exb_k0)). rewrite (exb_val _ _ _ exb_k0). exact Hr. }
  assert (Hmax : B (fmax (fneg x) (fneg y)) = - B x).
  { unfold fmax. destruct (flt (fneg x) (fneg y)) eqn:E.
    - apply (flt_iff _ _ (exb_fin _ _ _ Hh) (exb_fin _ _ _ Hk)) in E.
      rewrite (exb_val _ _ _ Hh), (exb_val _ _ _ Hk) in E. lra.
    - exact (exb_val _ _ _ Hh). }
  pose proof (BvnHighJoin.high_pos_bound L expT nc Phi exact Hexp Hnc Hex7 Hexu Htiny Hncr Hcon Hrg PhiRg PhiA PhiL Htab
    (fneg x) (fneg y) rho (- B x) (- B y) (B rho) Hh Hk Hb1 Hb2 rho_exb Hr0 Hr1 I Hn Hp A) as H.
  rewrite Hmax, Ropp_involutive in H. exact (H HP).
Qed.

(** Negative correlation: [J / 2 pi + max(0, Phi x - Phi(-y))], [J] the integral of the
    reflected pair. *)
Theorem public_high_neg_ok x y : inside x y -> B rho < 0 ->
  BvnHighJoin.analysis Phi exact I ((- B x - - - B y) * (- B x - - - B y)) (- B x * - - B y)
    (BvnHighAssembly.rnd (- B x * - - B y)) a ->
  0 <= I 0 a / (2 * PI) + Rmax 0 (Phi (B x) - Phi (- B y)) <= 1 ->
  finite (bivariate_norm_cdf L x y rho) /\
  Rabs (B (bivariate_norm_cdf L x y rho) - (I 0 a / (2 * PI) + Rmax 0 (Phi (B x) - Phi (- B y))))
    <= 3333 / 10 ^ 19.
Proof.
  intros Hin Hr A HP. pose proof Hin as (Fx & Fy & Hxy & Hxl & Hyu).
  destruct (thresholds x Fx ltac:(lra)) as [Hh Hb1]. destruct (thresholds y Fy ltac:(lra)) as [Hk Hb2].
  rewrite (public_high_is x y Hin).
  destruct (high_facts rho Frho Reg) as [Hr0 Hr1].
  assert (Hn : flt rho k0 = true).
  { apply (flt_iff _ _ Frho (exb_fin _ _ _ exb_k0)). rewrite (exb_val _ _ _ exb_k0). exact Hr. }
  assert (Hp : fgt rho k0 = false).
  { destruct (fgt rho k0) eqn:E; [| reflexivity]. exfalso.
    apply (fgt_iff _ _ Frho (exb_fin _ _ _ exb_k0)) in E. rewrite (exb_val _ _ _ exb_k0) in E. lra. }
  destruct (fgt (fneg (fneg x)) (fneg y)) eqn:Hd.
  - assert (Hlt : - B y < B x).
    { pose proof (exb_neg _ _ _ Hh) as Hhh.
      apply (fgt_iff _ _ (exb_fin _ _ _ Hhh) (exb_fin _ _ _ Hk)) in Hd.
      rewrite (exb_val _ _ _ Hhh), (exb_val _ _ _ Hk) in Hd. lra. }
    assert (Hmax : Rmax 0 (Phi (B x) - Phi (- B y)) = Phi (B x) - Phi (- B y)).
    { apply Rmax_right. pose proof (PhiMono _ _ (Rlt_le _ _ Hlt)). lra. }
    rewrite Hmax in HP |- *.
    pose proof (BvnHighJoin.high_neg_diff_bound L expT nc Phi exact Hexp Hnc Hex7 Hexu Htiny Hncr Hcon Hrg PhiRg PhiMono PhiA PhiL Htab
      (fneg x) (fneg y) rho (- B x) (- B y) (B rho) Hh Hk Hb1 Hb2 rho_exb Hr0 Hr1 I Hn Hp Hd A) as H.
    rewrite ?Ropp_involutive in H. rewrite ?Ropp_involutive. exact (H HP).
  - pose proof (BvnHighJoin.high_neg_zero_bound L expT nc Phi exact Hexp Hnc Hex7 Hexu Htiny Hncr PhiMono PhiA PhiL Htab
      (fneg x) (fneg y) rho (- B x) (- B y) (B rho) Hh Hk Hb1 Hb2 rho_exb Hr0 Hr1 I Hn Hp Hd A) as H.
    rewrite ?Ropp_involutive in H. rewrite ?Ropp_involutive.
    assert (Hz : Rmax 0 (Phi (B x) - Phi (- B y)) = 0).
    { apply Rmax_left.
      assert (Hle : B x <= - B y).
      { apply Rnot_lt_le. intros H0. pose proof (exb_neg _ _ _ Hh) as Hhh.
        assert (fgt (fneg (fneg x)) (fneg y) = true).
        { apply (fgt_iff _ _ (exb_fin _ _ _ Hhh) (exb_fin _ _ _ Hk)).
          rewrite (exb_val _ _ _ Hhh), (exb_val _ _ _ Hk). lra. }
        congruence. }
      pose proof (PhiMono _ _ Hle). lra. }
    rewrite Hz, Rplus_0_r in HP |- *.
    destruct (H HP) as [Hf Hb]. split; [exact Hf |].
    rewrite Hz, Rplus_0_r in Hb. exact Hb.
Qed.
End High.
