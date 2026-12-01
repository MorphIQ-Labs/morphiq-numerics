(** The quadrature regimes' bounds with the tables discharged ([BvnGaussTables.v]): the
    nodes the branch theorems of [BvnPublic.v] take exist for every rule, so what remains
    assumed is the library's contracts and the cited analysis, the latter stated of
    whatever exact Gauss-Legendre nodes meet the stored tables. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List.
Import ListNotations.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Coquelicot Require Import Coquelicot.
From Binary64 Require Import Binary64Add IEEE64.
Require Import BvnKernel BvnTables BvnLift BvnRound BvnQ BvnTrig BvnArg BvnNode BvnLow BvnSum BvnQuadG BvnTail BvnRule BvnEllipse BvnIntegral BvnFinal BvnTop BvnLowRule BvnRules BvnData BvnBudget BvnRefineLow BvnTies BvnGauss BvnGaussTables BvnPublic.
Require BvnHighAssembly BvnHighRound BvnHighFinal BvnHighJoin.
Open Scope R_scope.

Definition rule_order : list nat := [6; 8; 12; 14; 20; 24]%nat.

Lemma rule_tables i Kh : (i < 6)%nat ->
  low_table (nth i rule_order 0%nat) (nth i rule_angle 0) (fst (nth i low_rules ([], [])))
    (snd (nth i low_rules ([], []))) (nth i rule_data []) Kh.
Proof.
  intros H. destruct i as [| [| [| [| [| [| i]]]]]]; [ | | | | | | lia];
    cbn [nth rule_order rule_angle rule_data low_rules fst snd].
  - apply low_table_6.
  - apply low_table_8.
  - apply low_table_12.
  - apply low_table_14.
  - apply low_table_20.
  - apply low_table_24.
Qed.

(** Every low-correlation rule. *)
Theorem bivariate_low_ok (L : lib) (expI sinI ncI Phi : R -> R) (rho x y : f64) :
  lib_exp_rel L expI 0 1 -> lib_sin_rel L sinI -> lib_ncdf_rel L ncI ->
  exp_contract expI -> sin_contract sinI ->
  (forall v, fmtF (ncI v) /\ 0 <= ncI v <= 1 /\ Rabs (ncI v - Phi v) <= eP) ->
  (forall v, 0 <= Phi v <= 1) ->
  finite (lib_asin L rho) /\
    (exists Za, B (lib_asin L rho) = rndF Za /\ Rabs (Za - asin (B rho)) <= bpow radix2 (-62) * Rabs (asin (B rho))) ->
  finite rho -> regime_of rho = Some Low -> inside x y ->
  (* Plackett: the exact value is a probability *)
  0 <= Phi (B x) * Phi (B y) + Iint (B x * B x + B y * B y) (B x * B y) (asin (B rho)) / (2 * PI) <= 1 ->
  (* T1: the Gauss-Legendre remainder of the selected rule *)
  (let i := rule_of rho in let n := nth i rule_order 0%nat in let asr := B (lib_asin L rho) in
   forall nodes,
     nodes_match (rndF (asr / (2 * TAU)))
       (combine (fst (low_correlation_rule rho)) (snd (low_correlation_rule rho))) nodes ->
     List.Forall2 (ok (nth i rule_angle 0) (rndF (asr / (2 * TAU)))) nodes (nth i rule_data []) ->
     List.Forall (gauss_node n) nodes ->
     Rabs (Iint (B x * B x + B y * B y) (B x * B y) asr
           - asr / 2 * sumR (map (fun nd => nW nd * exp (- Qn (B x) (B y) asr nd)) nodes))
     <= trunc_bound (nth i rule_angle 0) (fst (nth i rule_ellipse (0, 0%nat))) (snd (nth i rule_ellipse (0, 0%nat)))) ->
  finite (bivariate_norm_cdf L x y rho) /\
  Rabs (B (bivariate_norm_cdf L x y rho)
        - (Phi (B x) * Phi (B y) + Iint (B x * B x + B y * B y) (B x * B y) (asin (B rho)) / (2 * PI)))
    <= nth (rule_of rho) rule_bound_of 0.
Proof.
  intros Hexp Hsin Hnc Cexp Csin Cnc PhiRg Casin Frho Reg Hin Hprob HT.
  destruct (rule_tables (rule_of rho) (rndF (B (lib_asin L rho) / (2 * TAU))) (rule_of_lt rho))
    as [nodes [Hm [Hok Hg]]].
  change (nth (rule_of rho) low_rules ([], [])) with (low_correlation_rule rho) in Hm.
  exact (public_low_ok L expI sinI ncI Phi rho Hexp Hsin Hnc Cexp Csin Cnc PhiRg Casin Frho Reg
           nodes Hm Hok x y Hin Hprob (HT nodes Hm Hok Hg)).
Qed.

Section High.
Variables (L : lib) (expT nc Phi : R -> R) (I : R -> R -> R) (rho : f64).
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
Hypotheses (Frho : finite rho) (Reg : regime_of rho = Some High).

Let a := sqrt ((1 - Rabs (B rho)) * (1 + Rabs (B rho))).

(** The cited analysis, of whatever exact panel rules meet the stored tables. *)
Definition analysis_of (bs hk hkT : R) : Prop :=
  forall exact, BvnHighJoin.table_near exact ->
    (forall wide : bool, List.Forall (gauss_panel (if wide then 16 else 15)%nat) (exact wide)) ->
    BvnHighJoin.analysis Phi exact I bs hk hkT a.

Theorem bivariate_high_pos_ok x y : inside x y -> 0 < B rho ->
  analysis_of ((- B x - - B y) * (- B x - - B y)) (- B x * - B y) (BvnHighAssembly.rnd (- B x * - B y)) ->
  0 <= Phi (B x) - I 0 a / (2 * PI) <= 1 ->
  finite (bivariate_norm_cdf L x y rho) /\
  Rabs (B (bivariate_norm_cdf L x y rho) - (Phi (B x) - I 0 a / (2 * PI))) <= 2708 / 10 ^ 19.
Proof.
  intros Hin Hr A HP. destruct panel_tables as [exact [Ht Hg]].
  exact (public_high_pos_ok L expT nc Phi exact I rho Hexp Hnc Hex7 Hexu Htiny Hncr Hcon Hrg PhiRg PhiA PhiL Ht Frho Reg
           x y Hin Hr (A exact Ht Hg) HP).
Qed.

Theorem bivariate_high_neg_ok x y : inside x y -> B rho < 0 ->
  analysis_of ((- B x - - - B y) * (- B x - - - B y)) (- B x * - - B y) (BvnHighAssembly.rnd (- B x * - - B y)) ->
  0 <= I 0 a / (2 * PI) + Rmax 0 (Phi (B x) - Phi (- B y)) <= 1 ->
  finite (bivariate_norm_cdf L x y rho) /\
  Rabs (B (bivariate_norm_cdf L x y rho) - (I 0 a / (2 * PI) + Rmax 0 (Phi (B x) - Phi (- B y))))
    <= 3333 / 10 ^ 19.
Proof.
  intros Hin Hr A HP. destruct panel_tables as [exact [Ht Hg]].
  exact (public_high_neg_ok L expT nc Phi exact I rho Hexp Hnc Hex7 Hexu Htiny Hncr Hcon Hrg PhiRg PhiMono PhiA PhiL Ht Frho Reg
           x y Hin Hr (A exact Ht Hg) HP).
Qed.
End High.
