(** The high-correlation integral, joined (docs/bivariate_normal_high.md section 4.6): the
    kernel's panels, closed form and scale satisfy the hypotheses of [J_bound], so the
    computed integral is within [9.4e-16] of the integral. What remains assumed is the
    library's contracts, the table's accuracy against the exact Gauss-Legendre rule, and
    the cited analysis: additivity and the bound of the integrand's integral, the
    Gauss-Legendre remainder of each panel, and the closed form's truncation. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List.
Import ListNotations.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Sqrt IEEE64Div.
Require Import BvnKernel BvnLift BvnTableFacts.
Require Import BvnHighAssembly BvnHighRound BvnHighSteps BvnHighBudget BvnHighPanels BvnHighNode BvnHighNodeHi BvnHighErr BvnHighErrTree BvnHighClosed2 BvnHighCF BvnHighBig BvnHighEnd BvnHighJ1 BvnHighSum BvnHighJ2 BvnRefineHigh.
Open Scope R_scope.

(** The IEEE square root meets the square root's contract on binary64 inputs. *)
Lemma sqrtF_ok : sqrt_ok sqrtF.
Proof.
  intros x F Hx. unfold rel, sqrtF.
  change (rndF (sqrt x)) with (rnd (sqrt x)).
  rewrite (Rabs_pos_eq (sqrt x)) by apply sqrt_pos.
  destruct (Rle_lt_or_eq_dec 0 x Hx) as [Hp | He].
  - pose proof (rnd_rel_big (sqrt x)) as H. rewrite (Rabs_pos_eq (sqrt x)) in H by apply sqrt_pos.
    apply H.
    assert (Hmin : bpow radix2 (-1074) <= x).
    { apply FLT_format_generic in F; [| reflexivity]. destruct F as [[m e] E Hm He]. cbn in He, Hm.
      rewrite E in Hp |- *. apply gt_0_F2R in Hp. cbn in Hp.
      apply Rle_trans with (bpow radix2 e); [apply bpow_le; exact He |].
      apply bpow_le_F2R. exact Hp. }
    apply Rle_trans with (sqrt (bpow radix2 (-1074))); [| apply sqrt_le_1_alt; exact Hmin].
    replace (-1074)%Z with (-537 + -537)%Z by lia. rewrite bpow_plus.
    rewrite sqrt_square by apply bpow_ge_0. apply bpow_le. lia.
  - subst x. rewrite sqrt_0, rnd_0, Rminus_0_r, Rabs_R0. lra.
Qed.

(** The square root near one, as the node bound takes it. *)
Lemma sqrtF_near x : 8 / 10 <= x -> x <= 1 -> rel (sqrt x) (sqrtF x) u.
Proof.
  intros H0 H1. unfold rel, sqrtF. change (rndF (sqrt x)) with (rnd (sqrt x)).
  rewrite (Rabs_pos_eq (sqrt x)) by apply sqrt_pos.
  pose proof (rnd_rel_big (sqrt x)) as H. rewrite (Rabs_pos_eq (sqrt x)) in H by apply sqrt_pos.
  apply H. apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia |].
  assert (bpow radix2 (-1) = 1 / 2) by (simpl; lra).
  assert (sqrt (1 / 4) <= sqrt x) by (apply sqrt_le_1_alt; lra).
  replace (1 / 4) with (1 / 2 * (1 / 2)) in H3 by field. rewrite sqrt_square in H3 by lra. lra.
Qed.

Lemma sumn_front f m : sumn f (S m) = f O + sumn (fun j => f (S j)) m.
Proof.
  induction m as [| m IH]; [simpl; ring |].
  change (sumn f (S (S m))) with (sumn f (S m) + f (S m)). rewrite IH. simpl. ring.
Qed.

Lemma sumn_ext f g m : (forall j, f j = g j) -> sumn f m = sumn g m.
Proof. intros H. induction m as [| m IH]; simpl; [reflexivity |]. rewrite IH, H. reflexivity. Qed.

Lemma ssum_app a b : ssum (a ++ b) = ssum a + ssum b.
Proof. induction a as [| t a IH]; simpl; [ring |]. rewrite IH. ring. Qed.

(** The integrand at the unit square [x] ([x = s^2 xu]). *)
Definition integrand (bs hk x : R) : R :=
  exp (- (bs / (2 * x) + hk / (1 + sqrt (1 - x)))) / sqrt (1 - x).

Section Exact.
(** The exact rule of each panel kind: the unit squares and weights of the true
    Gauss-Legendre nodes. *)
Variable exact : bool -> list (R * R).

(** The table against it: each tabulated value within relative [u], and the weights of a
    rule summing to at most [2.001] (they sum to [2]; the slack is what an enclosure of
    the exact weights needs). *)
Definition node_near (T E : R * R) : Prop :=
  rel (fst E) (fst T) u /\ rel (snd E) (snd T) u /\
  1 / 4 <= fst E <= 1 /\ 1 / 1000 <= snd E <= 1 / 2.
Definition table_near : Prop :=
  forall wide, Forall2 node_near (rnodes wide) (exact wide) /\ ssum (map snd (exact wide)) <= 2001 / 1000.

Definition wide_of (s : R) : bool := if Rlt_dec (B kpanel_wide) s then true else false.

(** One panel's exact nodes: (value, mass). *)
Definition panel_pairs (bs hk s : R) : list (R * R) :=
  map (fun E => (s / 4 * snd E * integrand bs hk (s * s * fst E), s / 4 * snd E)) (exact (wide_of s)).

(** The exact rule's sum over the panel of scale [s]: the proof's [g]. *)
Definition rule_sum (bs hk s : R) : R := ssum (map fst (panel_pairs bs hk s)).

Fixpoint panels_pairs (bs hk : R) (fuel : nat) (s : R) : list (R * R) :=
  match fuel with
  | O => []
  | S f => if Rlt_dec (B kpanel_floor) s then panel_pairs bs hk s ++ panels_pairs bs hk f (s / 2) else []
  end.

Hypothesis Htab : table_near.
Variable expT : R -> R.
Hypothesis Hex : forall x, -700 <= x -> x <= 1 -> rel (exp x) (expT x) u.
(** The exact thresholds' [bs] and [hk], and the computed ones. *)
Variables bs hk bsT hkT e0 : R.
Hypothesis Hbs : 0 <= bs.
Hypothesis Hc : - (4 * hk) <= bs.
Hypothesis He0 : 0 <= e0 <= / 10 ^ 200.
Hypothesis Hbs2 : rela bs bsT (31 / 10 * u) e0.
Hypothesis Hhk2 : rela hk hkT u e0.

Lemma floor_above : 3 / 1000 < B kpanel_floor.
Proof. rewrite (proj1 (proj2 exb_kpanel_floor)). lra. Qed.

Lemma panel_accurate s : B kpanel_floor < s -> s <= 381 / 1000 ->
  Forall2 node_ok
    (map (fun xw => node_term expT sqrtF (rndF (s * s)) (fst xw) (snd xw) bsT hkT (s / 4)) (rnodes (wide_of s)))
    (panel_pairs bs hk s)
  /\ ssum (map snd (panel_pairs bs hk s)) <= 2001 / 2000 * (s / 2).
Proof.
  intros Hf Hs1. pose proof floor_above as Hfl.
  assert (Hs : 3 / 1000 < s <= 381 / 1000) by lra.
  destruct (Htab (wide_of s)) as [Hn Hw]. split.
  - unfold panel_pairs. revert Hn. generalize (rnodes (wide_of s)) as t. generalize (exact (wide_of s)) as ex.
    intros ex t Hn. induction Hn as [| T E t ex [Hx [Hwr [Hxr Hwr2]]] Hr IH]; simpl; [constructor |].
    constructor; [| exact IH].
    unfold node_ok. cbn [fst snd].
    assert (Hs2 : rel (s * s) (rndF (s * s)) u).
    { assert (H9 : 9 / 1000000 <= s * s) by nra.
      unfold rel. rewrite (Rabs_pos_eq (s * s)) by nra.
      change (rndF (s * s)) with (rnd (s * s)).
      pose proof (rnd_rel_big (s * s)) as R. rewrite (Rabs_pos_eq (s * s)) in R by nra. apply R.
      apply Rle_trans with (bpow radix2 (-17)); [apply bpow_le; lia |].
      assert (bpow radix2 (-17) = 1 / 131072) by (simpl; lra). lra. }
    pose proof (node_error expT sqrtF
      sqrtF_near Hex s (fst E) (snd E) bs hk (rndF (s * s)) (fst T) (snd T) bsT hkT e0
      Hs Hxr Hwr2 Hbs Hc He0 Hs2 Hx Hwr Hbs2 Hhk2) as H.
    cbv zeta in H. fold (integrand bs hk (s * s * fst E)) in H.
    split.
    + apply Rmult_le_pos; [apply Rmult_le_pos; lra |].
      unfold integrand. apply Rmult_le_pos; [left; apply exp_pos |].
      assert (s * s * fst E <= 1453 / 10000) by nra.
      left. apply Rinv_0_lt_compat. apply sqrt_lt_R0. lra.
    + rewrite (Rmult_comm delta). unfold delta. exact H.
  - unfold panel_pairs. rewrite map_map. cbn [snd].
    assert (E : forall ex : list (R * R), ssum (map (fun E => s / 4 * snd E) ex) = s / 4 * ssum (map snd ex)).
    { intros ex. induction ex as [| e ex IH]; simpl; [ring |]. rewrite IH. ring. }
    rewrite E. assert (0 <= s / 4) by lra. nra.
Qed.

(** The panels of the loop against the exact rule's: every term is accurate, the exact
    sum is the panels' rule sums, the last scale is [s / 2^p], the masses sum to at most
    the length covered, and every panel's scale is above the floor. *)
Lemma panels_accurate fuel : forall s, s <= 381 / 1000 -> 0 <= s ->
  let '(l, sl, p) := panel_terms expT fuel s bsT hkT in
  Forall2 node_ok l (panels_pairs bs hk fuel s)
  /\ ssum (map fst (panels_pairs bs hk fuel s)) = sumn (fun j => rule_sum bs hk (s / 2 ^ j)) p
  /\ sl = s / 2 ^ p
  /\ ssum (map snd (panels_pairs bs hk fuel s)) <= 2001 / 2000 * (s - sl)
  /\ (forall j, (j < p)%nat -> B kpanel_floor < s / 2 ^ j)
  /\ (length l <= 16 * p)%nat
  /\ (p = fuel \/ sl <= B kpanel_floor).
Proof.
  induction fuel as [| f IH]; intros s Hs1 Hs0.
  - cbn [panel_terms panels_pairs map ssum sumn length]. repeat split.
    + constructor.
    + simpl. field.
    + lra.
    + intros j Hj. lia.
    + lia.
    + left; reflexivity.
  - cbn [panel_terms panels_pairs].
    destruct (Rlt_dec (B kpanel_floor) s) as [Hf | Hf].
    2: { cbn [map ssum sumn length]. repeat split.
         - constructor.
         - simpl. field.
         - lra.
         - intros j Hj. lia.
         - lia.
         - right. apply Rnot_lt_le. exact Hf. }
    fold (wide_of s).
    pose proof (panel_accurate s Hf Hs1) as HP.
    pose proof (IH (s / 2) ltac:(lra) ltac:(lra)) as IHr.
    destruct (panel_terms expT f (s / 2) bsT hkT) as [[rest sl] p].
    destruct IHr as [I1 [I2 [I3 [I4 [I5 [I6 I7]]]]]].
    destruct HP as [P1 P2].
    assert (Hhalf : forall j, s / 2 / 2 ^ j = s / 2 ^ S j).
    { intros j. simpl. field. apply pow_nonzero. lra. }
    repeat split.
    + apply Forall2_app; [exact P1 | exact I1].
    + rewrite map_app, ssum_app, I2, sumn_front.
      replace (s / 2 ^ 0) with s by (simpl; field). unfold rule_sum at 1. f_equal.
      apply sumn_ext. intros j. rewrite Hhalf. reflexivity.
    + rewrite I3. apply Hhalf.
    + rewrite map_app, ssum_app. lra.
    + intros [| j] Hj.
      * replace (s / 2 ^ 0) with s by (simpl; field). exact Hf.
      * rewrite <- Hhalf. apply I5. lia.
    + rewrite app_length, map_length. pose proof (rnodes_len (wide_of s)). lia.
    + destruct I7 as [I7 | I7]; [left; lia | right; exact I7].
Qed.
End Exact.

Lemma ts_ideal_exact (x y : R) : fst (ts_ideal x y) = rnd (x + y) /\ fst (ts_ideal x y) + snd (ts_ideal x y) = x + y.
Proof. unfold ts_ideal. cbn [fst snd]. split; [reflexivity | ring]. Qed.

Lemma exb_khk_cutoff : exb khk_cutoff 1400 11.
Proof. unfold khk_cutoff. kconst. Qed.

(** The kernel's integral.  [dh] is the first threshold and [k] the reflected second one
    ([dk], or [-dk] for negative correlation); the exact [bs] and [hk] are [(dh - k)^2] and
    [dh k], and the kernel's are their roundings. *)
Section KernelIntegral.
Variables (L : lib) (expT nc Phi : R -> R) (exact : bool -> list (R * R)) (I : R -> R -> R).
(** The library: the kernel's [exp] and [norm_cdf] are the real functions [expT] and [nc],
    which meet their contracts. *)
Hypothesis Hexp : lib_exp_rel L expT 1 2.
Hypothesis Hnc : lib_ncdf_rel L nc.
Hypothesis Hex7 : forall x, -700 <= x -> x <= 1 -> rel (exp x) (expT x) u.
Hypothesis Hexu : forall x, -1000 <= x -> x < -700 -> 0 <= expT x <= 1 / 10 ^ 300.
Hypothesis Htiny : forall v, Rabs v <= bpow radix2 (-1000) -> expT v = 1.
Hypothesis Hncr : forall x, x <= 0 -> Rabs (nc x - Phi x) <= (u + bpow radix2 (-111)) * Phi x + eta.
(** The normal distribution. *)
Hypothesis PhiA : forall x, x <= 0 -> 0 <= Phi x <= 1 / 2.
Hypothesis PhiL : forall x1 x2, x1 <= 0 -> x2 <= 0 ->
  Rabs (Phi x1 - Phi x2) <= Rabs (x1 - x2) * exp (- (Rmin (- x1) (- x2) * Rmin (- x1) (- x2) / 2)) / (25066 / 10000).
(** The table. *)
Hypothesis Htab : table_near exact.

Variables (dhf kf rhof : f64) (dh k rho : R).
Hypotheses (Hh : exb dhf dh 6) (Hk : exb kf k 6) (Hb1 : Rabs dh <= 39) (Hb2 : Rabs k <= 39).
Hypotheses (Hr : exb rhof rho 0) (Hr0 : 925 / 1000 <= Rabs rho) (Hr1 : Rabs rho <= 1 - u).
(** The kernel's [bs] and [hk]. *)
Variables bsf hkf : f64.
Let bs := (dh - k) * (dh - k).
Let hk := dh * k.
Let bsT := rndF (rndF (dh - k) * rndF (dh - k)).
Let hkT := rndF (dh * k).
Hypotheses (Hbsf : exb bsf bsT 14) (Hhkf : exb hkf hkT 11).
Hypothesis Hcut : flt hkf khk_cutoff = true.

(** The integral of the integrand over [[x, y]], with the cited analysis. *)
Hypothesis Iadd : forall x y z, 0 <= x -> x <= y -> y <= z -> z <= 381 / 1000 -> I x z = I x y + I y z.
Hypothesis Ibd : forall x y, 0 <= x -> x <= y -> y <= 381 / 1000 -> 0 <= I x y <= 10818 / 10000 * (y - x).
(** Each panel's Gauss-Legendre remainder ([BvnHighPanels.panel_constant_15], [_16]). *)
Hypothesis Hgl : forall s, B kpanel_floor < s -> s <= 381 / 1000 ->
  Rabs (rule_sum exact bs hk s - I (s / 2) s) <= s * (63 / 10 ^ 18).
(** The closed form: its truncation below [hk = 100] (claim K); above, its size and the
    integral's (A6); and the integral where it is skipped (A4). *)
Hypothesis Hclaim : forall s, 1 / 10 ^ 8 <= s <= 3000000000000001 / 10 ^ 18 -> hk < 100 ->
  Rabs (I 0 s - closed_x Phi s bs hk) <= 72 / 10 * s ^ 7 / 7.
Hypothesis Hbig : forall s, 1 / 10 ^ 8 <= s <= 3000000000000001 / 10 ^ 18 -> 100 <= hk -> hk < 1400 ->
  bs <= 4001 / 10 * (s * s) -> Rabs (closed_x Phi s bs hk) <= 1 / 10 ^ 24 /\ I 0 s <= 1 / 10 ^ 24.
Hypothesis Hskip : forall s, 1 / 10 ^ 8 <= s <= 3000000000000001 / 10 ^ 18 ->
  1999 / 100 * s <= sqrt bs -> I 0 s <= 1 / 10 ^ 45.

Let Fh : fmtF dh. Proof. rewrite <- (exb_val _ _ _ Hh). apply B_fmt. Qed.
Let Fk : fmtF k. Proof. rewrite <- (exb_val _ _ _ Hk). apply B_fmt. Qed.
Let Hbs : 0 <= bs. Proof. exact (Rle_0_sqr (dh - k)). Qed.
Let Hc : - (4 * hk) <= bs.
Proof. unfold bs, hk. pose proof (bs_hk_identity dh k). pose proof (Rle_0_sqr (dh + k)). unfold Rsqr in *. lra. Qed.
Let HbsT0 : 0 <= bsT. Proof. apply rnd_nonneg0. exact (Rle_0_sqr (rndF (dh - k))). Qed.
Let HbsTf : generic_format radix2 fexp bsT. Proof. exact (rnd_format _). Qed.
Let HcT : - hkT <= bsT. Proof. exact (geom_c dh k Fh Fk). Qed.
Let He0 : 0 <= 1 / 10 ^ 200 <= / 10 ^ 200.
Proof. split; [left; apply e200_pos | right; unfold Rdiv; ring]. Qed.
Let Hbs2 : rela bs bsT (31 / 10 * u) (1 / 10 ^ 200).
Proof. apply (bs_rela (dh - k)). eapply Rle_trans; [apply Rabs_triang |]. rewrite Rabs_Ropp. lra. Qed.
Let Hhk2 : rela hk hkT u (1 / 10 ^ 200). Proof. exact (hk_rela (dh * k)). Qed.
Let HhkT : hkT < 1400.
Proof.
  apply (flt_iff hkf khk_cutoff (exb_fin _ _ _ Hhkf) (exb_fin _ _ _ exb_khk_cutoff)) in Hcut.
  rewrite (exb_val _ _ _ Hhkf), (exb_val _ _ _ exb_khk_cutoff) in Hcut. exact Hcut.
Qed.
Let Hhk1400 : hk < 1400.
Proof.
  apply Rnot_le_lt. intros H. apply (Rlt_not_le _ _ HhkT).
  assert (E : rnd 1400 = 1400).
  { apply rnd_fix. rewrite <- (exb_val _ _ _ exb_khk_cutoff). apply B_fmt. }
  rewrite <- E. exact (rnd_le 1400 (dh * k) H).
Qed.

(** The closed form at the last scale: the kernel's value is within [1.61e-16] of the
    integral over [[0, s]]. *)
Lemma closed_at sf s : exb sf s 0 -> 1 / 10 ^ 8 <= s <= 3000000000000001 / 10 ^ 18 ->
  exists E Cl, (0 <= E <= 100)%Z /\ exb (closed_form L sf bsf hkf) Cl E /\ Rabs (Cl - I 0 s) <= 161 / 10 ^ 18.
Proof.
  intros Hs Hs01. pose proof Hs01 as [Hs0 Hs1].
  assert (Hspos : 0 <= s) by (assert (0 < 1 / 10 ^ 8) by interval; lra).
  assert (HI : 0 <= I 0 s <= 4 / 1000).
  { pose proof (Ibd 0 s (Rle_refl 0) Hspos ltac:(lra)) as H. split; [apply H |].
    assert (10818 / 10000 * (3000000000000001 / 10 ^ 18) <= 4 / 1000) by interval. lra. }
  assert (H20 : exb (k20 *f sf) (rndF (20 * s)) 6).
  { pose proof exb_k20. lift_to. }
  assert (Hsq : exb (fsqrt bsf) (sqrtF bsT) 14).
  { unfold sqrtF. eapply exb_weak; [eapply exb_sqrt; [exact Hbsf | exact HbsT0 | lia] | lia]. }
  destruct (flt (fsqrt bsf) (k20 *f sf)) eqn:Eg.
  2: { exists 0%Z, 0. split; [lia |]. split.
       - unfold closed_form. rewrite Eg. eapply exb_weak; [exact exb_k0 | lia].
       - apply closed_skip. rewrite Rabs_pos_eq by apply HI. apply Hskip; [exact Hs01 |].
         assert (Hge : rndF (20 * s) <= sqrtF bsT).
         { apply Rnot_lt_le. intros H.
           assert (flt (fsqrt bsf) (k20 *f sf) = true).
           { apply (flt_iff _ _ (exb_fin _ _ _ Hsq) (exb_fin _ _ _ H20)).
             rewrite (exb_val _ _ _ Hsq), (exb_val _ _ _ H20). exact H. }
           congruence. }
         pose proof (b_rel sqrtF sqrtF_ok bs bsT (1 / 10 ^ 200) Hbs HbsTf HbsT0 He0) as Hb.
         assert (Hb' : Rabs (bsT - bs) <= 31 / 10 * u * bs + 1 / 10 ^ 200).
         { pose proof Hbs2 as H. unfold rela in H. rewrite (Rabs_pos_eq bs) in H by exact Hbs. exact H. }
         specialize (Hb Hb'). apply Rabs_le_inv in Hb. destruct Hb as [_ Hb].
         assert (Hr20 : 20 * s * (1 - u) <= rndF (20 * s)).
         { change (rndF (20 * s)) with (rnd (20 * s)).
           assert (Hbig20 : bpow radix2 (-1022) <= Rabs (20 * s)).
           { rewrite Rabs_pos_eq by lra. apply Rle_trans with (bpow radix2 (-30)); [apply bpow_le; lia |].
             assert (bpow radix2 (-30) <= 1 / 10 ^ 9) by (simpl; interval). assert (1 / 10 ^ 9 <= 20 * (1 / 10 ^ 8)) by interval. lra. }
           pose proof (rnd_rel_big (20 * s) Hbig20) as H. rewrite (Rabs_pos_eq (20 * s)) in H by lra.
           apply Rabs_le_inv in H. lra. }
         pose proof u_pos as Hu. pose proof u_small as Hus.
         pose proof (sqrt_pos bs) as Hsb.
         apply Rnot_lt_le. intros Hlt.
         assert (H1 : sqrt bs * (1 + 43 / 10 * u) <= 1999 / 100 * s * (1 + 43 / 10 * u))
           by (apply Rmult_le_compat_r; lra).
         assert (H2 : 20 * s * (1 - u) - 1999 / 100 * s * (1 + 43 / 10 * u) >= 5 / 1000 * s).
         { assert (0 <= s * (1 / 200 - u * (20 + 1999 / 100 * (43 / 10)))).
           { apply Rmult_le_pos; [exact Hspos |]. rewrite u_value. interval. }
           lra. }
         assert (H3 : 3 / 10 ^ 100 < 5 / 1000 * (1 / 10 ^ 8)) by interval.
         lra. }
  (* the closed form is evaluated *)
  assert (Hg : sqrtF bsT < 20 * s).
  { apply (flt_iff _ _ (exb_fin _ _ _ Hsq) (exb_fin _ _ _ H20)) in Eg.
    rewrite (exb_val _ _ _ Hsq), (exb_val _ _ _ H20) in Eg.
    apply Rnot_le_lt. intros H. apply (Rlt_not_le _ _ Eg).
    unfold sqrtF. change (rndF (sqrt bsT)) with (rnd (sqrt bsT)). change (rndF (20 * s)) with (rnd (20 * s)).
    assert (E : rnd (sqrt bsT) = sqrtF bsT) by reflexivity.
    assert (F : rnd (sqrtF bsT) = sqrtF bsT) by (apply rnd_fix; unfold sqrtF; apply rnd_format).
    rewrite E, <- F. apply rnd_le. exact H. }
  assert (HbsqT : bsT <= 4001 / 10 * (s * s)).
  { apply (guard_bsq sqrtF s bsT bsT 0 sqrtF_ok HbsTf Hs01 HbsT0 HbsT0).
    - split; [lra |]. left. apply Rinv_0_lt_compat. apply pow_lt. lra.
    - unfold rela. rewrite Rminus_diag_eq by reflexivity. rewrite Rabs_R0.
      pose proof u_pos. pose proof (Rabs_pos bsT). rewrite Rplus_0_r. apply Rmult_le_pos; lra.
    - exact Hg. }
  assert (Hbsq : bs <= 4001 / 10 * (s * s))
    by exact (guard_bsq sqrtF s bs bsT (1 / 10 ^ 200) sqrtF_ok HbsTf Hs01 Hbs HbsT0 He0 Hbs2 Hg).
  destruct (closed_form_ok L expT nc Hexp Hnc Htiny sf bsf hkf s bsT hkT Hs Hs0 Hs1
              (exb_tight _ _ _ 0 Hbsf ltac:(rewrite Rabs_pos_eq by exact HbsT0; change (bpow radix2 0) with 1; nra))
              HbsT0 HbsqT Hhkf HcT HhkT Eg) as [E [r [Hrr Hex]]].
  exists (Z.max 0 (Z.min E 100)), (closed_k2 expT sqrtF nc s bsT hkT r).
  assert (Hval : Rabs (closed_k2 expT sqrtF nc s bsT hkT r - I 0 s) <= 161 / 10 ^ 18).
  { unfold closed_k2. destruct (Rlt_le_dec hk 100) as [H100 | H100].
    - assert (Hce : Rabs (closed_k expT sqrtF nc s bsT hkT - closed_x Phi s bs hk) <= 15 / 10 ^ 17).
      { eapply closed_error with (e0 := 1 / 10 ^ 200); eauto using sqrtF_ok. }
      pose proof (Hclaim s Hs01 H100) as Ht.
      destruct (Rle_dec 16 hkT).
      + eapply closed_total_rem; eauto.
      + eapply closed_total; eauto.
    - destruct (Hbig s Hs01 H100 Hhk1400 Hbsq) as [Hx Hi].
      assert (Hce : Rabs (closed_k expT sqrtF nc s bsT hkT - closed_x Phi s bs hk) <= 1 / 10 ^ 32).
      { eapply closed_error_big with (e0 := 1 / 10 ^ 200); eauto using sqrtF_ok. }
      destruct (Rle_dec 16 hkT).
      + eapply closed_total_big_rem; eauto. split; [apply HI | exact Hi].
      + eapply closed_total_big; eauto. split; [apply HI | exact Hi]. }
  split; [lia |]. split; [| exact Hval].
  eapply exb_tight; [exact Hex |].
  assert (Rabs (closed_k2 expT sqrtF nc s bsT hkT r) <= 1).
  { pose proof (Rabs_triang (closed_k2 expT sqrtF nc s bsT hkT r - I 0 s) (I 0 s)) as T.
    replace (closed_k2 expT sqrtF nc s bsT hkT r - I 0 s + I 0 s) with (closed_k2 expT sqrtF nc s bsT hkT r) in T by ring.
    rewrite (Rabs_pos_eq (I 0 s)) in T by apply HI.
    assert (161 / 10 ^ 18 + 4 / 1000 <= 1) by interval. lra. }
  eapply Rle_trans; [exact H |]. replace 1 with (bpow radix2 0) by reflexivity. apply bpow_le. lia.
Qed.

(** The kernel's [high_integral] is within [9.4e-16] of the integral over [[0, a]],
    [a = sqrt (1 - rho^2)] the exact scale. *)
Theorem high_integral_bound :
  exists J, exb (high_integral L hkf bsf rhof) J 130 /\
    Rabs (J - I 0 (sqrt ((1 - Rabs rho) * (1 + Rabs rho)))) <= 94 / 10 ^ 17.
Proof.
  set (r := Rabs rho).
  assert (Fr : generic_format radix2 fexp r).
  { unfold r. apply generic_format_abs. rewrite <- (exb_val _ _ _ Hr). apply B_fmt. }
  pose proof (a_setup sqrtF sqrtF_ok r Hr0 Hr1 Fr) as Ha. cbv zeta in Ha. destruct Ha as [Hrel [Hae0 Hae1]].
  pose proof (a_range sqrtF sqrtF_ok r Hr0 Hr1 Fr) as [Ha0 Ha1].
  set (ae := sqrt ((1 - r) * (1 + r))) in *. set (a := sqrtF (ass_k r)) in *.
  assert (Hapos : 0 < a) by (assert (0 < 1 / 10 ^ 8) by interval; lra).
  pose proof (panels_accurate exact Htab expT Hex7 bs hk bsT hkT (1 / 10 ^ 200) Hbs Hc He0 Hbs2 Hhk2 64%nat a Ha1 (Rlt_le _ _ Hapos)) as HP.
  destruct (panel_terms expT 64 a bsT hkT) as [[l sl] p] eqn:Ept.
  destruct HP as [P1 [P2 [P3 [P4 [P5 [P6 P7]]]]]].
  pose proof floor_above as Hfl.
  assert (Hp : (p <= 7)%nat).
  { destruct (le_lt_dec p 7) as [Y | N]; [exact Y |]. exfalso.
    pose proof (P5 7%nat N) as H. replace (2 ^ 7) with 128 in H by (simpl; lra). lra. }
  assert (Hsl : sl <= B kpanel_floor) by (destruct P7 as [P7 | P7]; [exfalso; lia | exact P7]).
  assert (Hfloor : B kpanel_floor <= 3000000000000001 / 10 ^ 18).
  { rewrite (proj1 (proj2 exb_kpanel_floor)). interval with (i_prec 80). }
  assert (Hsl0 : 1 / 10 ^ 8 <= sl).
  { destruct p as [| q].
    - rewrite P3. replace (a / 2 ^ 0) with a by (simpl; field). exact Ha0.
    - pose proof (P5 q (Nat.lt_succ_diag_r q)) as H.
      assert (E : sl = a / 2 ^ q / 2) by (rewrite P3; simpl; field; apply pow_nonzero; lra).
      assert (1 / 10 ^ 8 <= 3 / 1000 / 2) by interval. lra. }
  assert (Hsl01 : 1 / 10 ^ 8 <= sl <= 3000000000000001 / 10 ^ 18) by (split; lra).
  assert (Hlen : (length l <= 112)%nat) by lia.
  (* the closed form at the loop's last scale *)
  assert (Hass : exb ((k1 -f fabs rhof) *f (k1 +f fabs rhof)) (ass_k r) 2).
  { unfold ass_k, r. rnd2F. lift_to. }
  assert (Hass0 : 0 <= ass_k r).
  { pose proof (Rabs_pos rho). unfold ass_k, r in *. pose proof u_pos. rnd2F.
    apply rnd_nonneg0. apply Rmult_le_pos; apply rnd_nonneg0; lra. }
  assert (Haf : exb (fsqrt ((k1 -f fabs rhof) *f (k1 +f fabs rhof))) a 0).
  { assert (H2 : exb (fsqrt ((k1 -f fabs rhof) *f (k1 +f fabs rhof))) a 2).
    { unfold a, sqrtF. apply exb_sqrt; [exact Hass | exact Hass0 | lia]. }
    eapply exb_tight; [exact H2 |]. rewrite Rabs_pos_eq by lra. change (bpow radix2 0) with 1. lra. }
  pose proof (panel_sum_ok L expT Hexp bsf hkf bsT hkT Hbsf HbsT0 Hhkf HcT 64%nat 0%nat
    (fsqrt ((k1 -f fabs rhof) *f (k1 +f fabs rhof))) a k0 k0 0 0 5%Z Haf Hapos ltac:(simpl; lra)
    ltac:(eapply exb_weak; [exact exb_k0 | lia]) ltac:(eapply exb_weak; [exact exb_k0 | lia]) ltac:(lia) ltac:(simpl; lia)) as Hps.
  rewrite Ept in Hps. destruct Hps as [_ [_ [Hsf _]]].
  destruct (closed_at _ sl Hsf Hsl01) as [E [Cl [HE [HCl HClv]]]].
  assert (Hr1' : Rabs rho <= 1) by (pose proof u_pos; lra).
  pose proof (high_integral_ok L expT Hexp bsf hkf bsT hkT Hbsf HbsT0 Hhkf HcT rhof rho Cl E Hr Hr1' Hcut Hapos Ha1) as HI.
  assert (Hclh : forall h lo s, panel_sum L 64 (fsqrt ((k1 -f fabs rhof) *f (k1 +f fabs rhof))) bsf hkf k0 k0 = (h, lo, s) ->
     exb (closed_form L s bsf hkf) Cl E).
  { intros h lo s Eps. rewrite Eps in HCl. exact HCl. }
  specialize (HI Hclh HE). fold r in HI. fold a in HI. rewrite Ept in HI.
  eexists. split; [exact HI |].
  assert (Hsc : sc a p = sl) by (unfold sc; symmetry; exact P3).
  apply (J_bound I Iadd Ibd a (conj Hapos Ha1) (fun j => rule_sum exact bs hk (a / 2 ^ j)) (63 / 10 ^ 18)
    ltac:(split; [left; apply Rdiv_lt_0_compat; [lra | apply pow_lt; lra] | lra]) p) with (em := panels_pairs exact bs hk 64 a).
  - intros j Hj. unfold sc.
    replace (a / 2 ^ S j) with (a / 2 ^ j / 2) by (simpl; field; apply pow_nonzero; lra).
    apply Hgl; [exact (P5 j Hj) |]. pose proof (sc_le a (conj Hapos Ha1) j) as H. unfold sc in H. lra.
  - exact ts_ideal_exact.
  - exact P1.
  - exact Hlen.
  - exact P2.
  - lra.
  - rewrite Hsc. exact HClv.
  - unfold rel in Hrel. rewrite (Rabs_pos_eq ae) in Hrel by (unfold ae; apply sqrt_pos). exact Hrel.
  - split; [assert (0 < 14 / 10 ^ 9) by interval; lra | exact Hae1].
Qed.
End KernelIntegral.

(** The cited analysis for one pair of thresholds: [I] the integral of the integrand with
    the exact [bs] and [hk], [a] the exact scale. *)
Record analysis (Phi : R -> R) (exact : bool -> list (R * R)) (I : R -> R -> R)
       (bs hk hkT a : R) : Prop := {
  an_add : forall x y z, 0 <= x -> x <= y -> y <= z -> z <= 381 / 1000 -> I x z = I x y + I y z;
  an_bound : forall x y, 0 <= x -> x <= y -> y <= 381 / 1000 -> 0 <= I x y <= 10818 / 10000 * (y - x);
  an_panel : forall s, B kpanel_floor < s -> s <= 381 / 1000 ->
    Rabs (rule_sum exact bs hk s - I (s / 2) s) <= s * (63 / 10 ^ 18);
  an_claim : forall s, 1 / 10 ^ 8 <= s <= 3000000000000001 / 10 ^ 18 -> hk < 100 ->
    Rabs (I 0 s - closed_x Phi s bs hk) <= 72 / 10 * s ^ 7 / 7;
  an_big : forall s, 1 / 10 ^ 8 <= s <= 3000000000000001 / 10 ^ 18 -> 100 <= hk -> hk < 1400 ->
    bs <= 4001 / 10 * (s * s) -> Rabs (closed_x Phi s bs hk) <= 1 / 10 ^ 24 /\ I 0 s <= 1 / 10 ^ 24;
  an_skip : forall s, 1 / 10 ^ 8 <= s <= 3000000000000001 / 10 ^ 18 ->
    1999 / 100 * s <= sqrt bs -> I 0 s <= 1 / 10 ^ 45;
  (** Where the kernel computes no integral (A3). *)
  an_cutoff : 1400 <= hkT -> I 0 a <= 1 / 10 ^ 300 }.

(** The high-correlation branch: the returned value against [Phi(-max) - J / 2 pi] and its
    reflections, [J] the integral. *)
Section HighBranch.
Variables (L : lib) (expT nc Phi : R -> R) (exact : bool -> list (R * R)).
Hypothesis Hexp : lib_exp_rel L expT 1 2.
Hypothesis Hnc : lib_ncdf_rel L nc.
Hypothesis Hex7 : forall x, -700 <= x -> x <= 1 -> rel (exp x) (expT x) u.
Hypothesis Hexu : forall x, -1000 <= x -> x < -700 -> 0 <= expT x <= 1 / 10 ^ 300.
Hypothesis Htiny : forall v, Rabs v <= bpow radix2 (-1000) -> expT v = 1.
Hypothesis Hncr : forall x, x <= 0 -> Rabs (nc x - Phi x) <= (u + bpow radix2 (-111)) * Phi x + eta.
Hypothesis Hcon : forall x, exists Z, nc x = rnd Z /\ Rabs (Z - Phi x) <= BvnHighFinal.tz.
Hypothesis Hrg : forall x, 0 <= nc x <= 1.
Hypothesis PhiRg : forall x, 0 <= Phi x <= 1.
Hypothesis PhiMono : forall x y, x <= y -> Phi x <= Phi y.
Hypothesis PhiA : forall x, x <= 0 -> 0 <= Phi x <= 1 / 2.
Hypothesis PhiL : forall x1 x2, x1 <= 0 -> x2 <= 0 ->
  Rabs (Phi x1 - Phi x2) <= Rabs (x1 - x2) * exp (- (Rmin (- x1) (- x2) * Rmin (- x1) (- x2) / 2)) / (25066 / 10000).
Hypothesis Htab : table_near exact.

Variables (dhf dkf rhof : f64) (dh dk rho : R).
Hypotheses (Hh : exb dhf dh 6) (Hk : exb dkf dk 6) (Hb1 : Rabs dh <= 39) (Hb2 : Rabs dk <= 39).
Hypotheses (Hr : exb rhof rho 0) (Hr0 : 925 / 1000 <= Rabs rho) (Hr1 : Rabs rho <= 1 - u).
Let a := sqrt ((1 - Rabs rho) * (1 + Rabs rho)).

(** The integral the kernel computes, for either reflection [k] of the second threshold,
    its cutoff included. *)
Lemma integral_any I bsf hkf kf k :
  exb kf k 6 -> Rabs k <= 39 ->
  exb bsf (rndF (rndF (dh - k) * rndF (dh - k))) 14 -> exb hkf (rndF (dh * k)) 11 ->
  analysis Phi exact I ((dh - k) * (dh - k)) (dh * k) (rndF (dh * k)) a ->
  exists J, exb (high_integral L hkf bsf rhof) J 130 /\ Rabs (J - I 0 a) <= 94 / 10 ^ 17
    /\ 0 <= I 0 a <= 21 / 50.
Proof.
  intros Hkk Hk39 Hbsf Hhkf A.
  assert (Fr : generic_format radix2 fexp (Rabs rho)).
  { apply generic_format_abs. rewrite <- (exb_val _ _ _ Hr). apply B_fmt. }
  pose proof (a_setup sqrtF sqrtF_ok (Rabs rho) Hr0 Hr1 Fr) as Ha. cbv zeta in Ha. fold a in Ha.
  destruct Ha as [_ [Ha0 Ha1]].
  assert (Hapos : 0 <= a) by (assert (0 < 14 / 10 ^ 9) by interval; lra).
  assert (HI : 0 <= I 0 a <= 21 / 50).
  { pose proof (an_bound _ _ _ _ _ _ _ A 0 a (Rle_refl 0) Hapos ltac:(lra)) as H. split; [apply H |].
    assert (10818 / 10000 * (38 / 100) <= 21 / 50) by interval. lra. }
  destruct (flt hkf khk_cutoff) eqn:Ec.
  - destruct (high_integral_bound L expT nc Phi exact I Hexp Hnc Hex7 Hexu Htiny Hncr PhiA PhiL Htab
      dhf kf rhof dh k rho Hh Hkk Hb1 Hk39 Hr Hr0 Hr1 bsf hkf Hbsf Hhkf Ec
      (an_add _ _ _ _ _ _ _ A) (an_bound _ _ _ _ _ _ _ A) (an_panel _ _ _ _ _ _ _ A)
      (an_claim _ _ _ _ _ _ _ A) (an_big _ _ _ _ _ _ _ A) (an_skip _ _ _ _ _ _ _ A)) as [J [HJ HJv]].
    exists J. split; [exact HJ |]. split; [exact HJv | exact HI].
  - exists 0. split.
    + unfold high_integral. rewrite Ec. eapply exb_weak; [exact exb_k0 | lia].
    + split; [| exact HI].
      assert (Hge : 1400 <= rndF (dh * k)).
      { apply Rnot_lt_le. intros H.
        assert (flt hkf khk_cutoff = true).
        { apply (flt_iff _ _ (exb_fin _ _ _ Hhkf) (exb_fin _ _ _ exb_khk_cutoff)).
          rewrite (exb_val _ _ _ Hhkf), (exb_val _ _ _ exb_khk_cutoff). exact H. }
        congruence. }
      pose proof (an_cutoff _ _ _ _ _ _ _ A Hge) as H.
      rewrite Rminus_0_l, Rabs_Ropp, Rabs_pos_eq by apply HI.
      assert (1 / 10 ^ 300 <= 94 / 10 ^ 17) by interval. lra.
Qed.

(** [rho > 0]. *)
Theorem high_pos_bound I :
  flt rhof k0 = false -> fgt rhof k0 = true ->
  analysis Phi exact I ((dh - dk) * (dh - dk)) (dh * dk) (rndF (dh * dk)) a ->
  0 <= Phi (- B (fmax dhf dkf)) - I 0 a / (2 * PI) <= 1 ->
  finite (high_correlation L dhf dkf rhof) /\
  Rabs (B (high_correlation L dhf dkf rhof) - (Phi (- B (fmax dhf dkf)) - I 0 a / (2 * PI))) <= 2708 / 10 ^ 19.
Proof.
  intros Hn Hp A HP.
  destruct (integral_any I _ _ dkf dk Hk Hb2 (geom_bs_pos dhf dkf dh dk Hh Hk)
             (geom_hk dhf dkf dh dk Hh Hk Hb1 Hb2) A) as [J [HJ [HJv HI]]].
  pose proof (high_corr_pos L nc Hnc dhf dkf rhof dh dk J 130 Hn Hp Hh Hk HJ ltac:(lia)) as Hres.
  split; [exact (exb_fin _ _ _ Hres) |]. rewrite (exb_val _ _ _ Hres).
  exact (high_pos_end nc Phi Hcon Hrg PhiRg (- B (fmax dhf dkf)) J (I 0 a) HI HJv HP).
Qed.

(** [rho < 0]: the second threshold reflected. *)
Lemma integral_neg I :
  analysis Phi exact I ((dh - - dk) * (dh - - dk)) (dh * - dk) (rndF (dh * - dk)) a ->
  exists J, exb (high_integral L (fneg (dhf *f dkf)) ((dhf -f fneg dkf) *f (dhf -f fneg dkf)) rhof) J 130
    /\ Rabs (J - I 0 a) <= 94 / 10 ^ 17 /\ 0 <= I 0 a <= 21 / 50.
Proof.
  intros A.
  assert (E : rndF (dh * - dk) = - rndF (dh * dk)).
  { replace (dh * - dk) with (- (dh * dk)) by ring.
    change (rnd (- (dh * dk)) = - rnd (dh * dk)). unfold rnd. apply round_NE_opp. }
  apply (integral_any I _ _ (fneg dkf) (- dk) (exb_neg _ _ _ Hk)).
  - rewrite Rabs_Ropp. exact Hb2.
  - exact (geom_bs_neg dhf dkf dh dk Hh Hk).
  - rewrite E. exact (exb_neg _ _ _ (geom_hk dhf dkf dh dk Hh Hk Hb1 Hb2)).
  - exact A.
Qed.

Theorem high_neg_diff_bound I :
  flt rhof k0 = true -> fgt rhof k0 = false -> fgt (fneg dhf) dkf = true ->
  analysis Phi exact I ((dh - - dk) * (dh - - dk)) (dh * - dk) (rndF (dh * - dk)) a ->
  0 <= I 0 a / (2 * PI) + (Phi (- dh) - Phi dk) <= 1 ->
  finite (high_correlation L dhf dkf rhof) /\
  Rabs (B (high_correlation L dhf dkf rhof) - (I 0 a / (2 * PI) + (Phi (- dh) - Phi dk))) <= 3333 / 10 ^ 19.
Proof.
  intros Hn Hp Hd A HP.
  destruct (integral_neg I A) as [J [HJ [HJv HI]]].
  pose proof (high_corr_neg_diff L nc Hnc dhf dkf rhof dh dk J 130 Hn Hp Hd Hh Hk HJ ltac:(lia)) as Hres.
  split; [exact (exb_fin _ _ _ Hres) |]. rewrite (exb_val _ _ _ Hres).
  assert (Hlt : dk < - dh).
  { apply (fgt_iff _ _ (exb_fin _ _ _ (exb_neg _ _ _ Hh)) (exb_fin _ _ _ Hk)) in Hd.
    rewrite (exb_val _ _ _ (exb_neg _ _ _ Hh)), (exb_val _ _ _ Hk) in Hd. exact Hd. }
  exact (high_neg_end_diff nc Phi ts_ideal ts_ideal_exact Hcon Hrg PhiRg
    dh dk J (I 0 a) HI HJv (PhiMono _ _ (Rlt_le _ _ Hlt)) HP).
Qed.

Theorem high_neg_zero_bound I :
  flt rhof k0 = true -> fgt rhof k0 = false -> fgt (fneg dhf) dkf = false ->
  analysis Phi exact I ((dh - - dk) * (dh - - dk)) (dh * - dk) (rndF (dh * - dk)) a ->
  0 <= I 0 a / (2 * PI) <= 1 ->
  finite (high_correlation L dhf dkf rhof) /\
  Rabs (B (high_correlation L dhf dkf rhof) - (I 0 a / (2 * PI) + Rmax 0 (Phi (- dh) - Phi dk))) <= 3333 / 10 ^ 19.
Proof.
  intros Hn Hp Hd A HP.
  destruct (integral_neg I A) as [J [HJ [HJv HI]]].
  pose proof (high_corr_neg_zero L dhf dkf rhof dh dk J 130 Hn Hp Hd Hh Hk HJ ltac:(lia)) as Hres.
  split; [exact (exb_fin _ _ _ Hres) |]. rewrite (exb_val _ _ _ Hres).
  assert (Hle : - dh <= dk).
  { apply Rnot_lt_le. intros H.
    assert (fgt (fneg dhf) dkf = true).
    { apply (fgt_iff _ _ (exb_fin _ _ _ (exb_neg _ _ _ Hh)) (exb_fin _ _ _ Hk)).
      rewrite (exb_val _ _ _ (exb_neg _ _ _ Hh)), (exb_val _ _ _ Hk). exact H. }
    congruence. }
  exact (high_neg_end_zero Phi dh dk J (I 0 a) HI HJv (PhiMono _ _ Hle) HP).
Qed.
End HighBranch.
