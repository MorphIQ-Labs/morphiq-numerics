(** Conditions of the low-branch theorems derived from the kernel
    ([docs/bivariate_normal.md] §6.5).

    - [low_rule_limit_ok]: the rule the kernel selects by its binary64 limits
      covers the correlation at the decimal limit the rule's theorem
      ([BvnBudget.low_6] to [low_24]) states.
    - [node_ranges_ok]: a node meeting the rule's data ([ok]) has the
      magnitudes [kernel_low_ok] requires. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List.
Import ListNotations.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings RoundingTest.
Require Import BvnKernel BvnRound BvnQ BvnTrig BvnArg BvnNode BvnLow BvnRule BvnRefineLow.
Open Scope R_scope.

(** * The rule limits *)

(** A binary64 number below [y] is at most [y]'s predecessor, [y] less its ulp
    when [y] is not a power of two. *)
Lemma below_limit (x y : f64) (L : R) :
  0 < B y -> B y <> bpow radix2 (mag radix2 (B y) - 1) ->
  B y - ulp radix2 (FLT_exp (-1074) 53) (B y) <= L ->
  0 <= B x < B y -> B x <= L.
Proof.
  intros P N Q [X0 X1]. apply Rle_trans with (2 := Q).
  assert (H : B x <= pred radix2 (FLT_exp (-1074) 53) (B y))
    by (apply pred_ge_gt; [apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53)
      | apply B_fmt | apply B_fmt | exact X1]).
  rewrite pred_eq_pos in H by lra. unfold pred_pos in H.
  rewrite Req_bool_false in H by exact N. exact H.
Qed.

(** A limit [m·2^(e)] with [2^52 <= m < 2^53]: its value and ulp. *)
Lemma limit_below (x : f64) (bits m e : Z) (L : R) :
  B (aw bits) = IZR m * bpow radix2 e -> (2 ^ 52 < m < 2 ^ 53)%Z -> (-1074 <= e)%Z ->
  IZR (m - 1) * bpow radix2 e <= L ->
  0 <= B x < B (aw bits) -> B x <= L.
Proof.
  intros V M E Q H. pose proof (bpow_gt_0 radix2 e) as Pe.
  assert (Mg : Raux.mag radix2 (B (aw bits)) = (53 + e)%Z :> Z).
  { apply mag_unique. rewrite V.
    rewrite Rabs_pos_eq by (apply Rmult_le_pos; [apply IZR_le; lia | lra]).
    replace (53 + e - 1)%Z with (52 + e)%Z by ring. rewrite !bpow_plus.
    change (bpow radix2 52) with (IZR (2 ^ 52)). change (bpow radix2 53) with (IZR (2 ^ 53)).
    split; [apply Rmult_le_compat_r; [lra | apply IZR_le; lia]
           | apply Rmult_lt_compat_r; [lra | apply IZR_lt; lia]]. }
  assert (Pos : 0 < B (aw bits)).
  { rewrite V. apply Rmult_lt_0_compat; [apply IZR_lt; lia | exact Pe]. }
  apply (below_limit x (aw bits)); [exact Pos | | | exact H].
  - rewrite Mg. replace (53 + e - 1)%Z with (52 + e)%Z by ring. rewrite V, bpow_plus.
    change (bpow radix2 52) with (IZR (2 ^ 52)). intros C.
    apply Rmult_eq_reg_r in C; [ | lra]. apply eq_IZR in C. lia.
  - rewrite ulp_neq_0 by lra. unfold cexp, FLT_exp. rewrite Mg.
    replace (Z.max (53 + e - 53) (-1074)) with e by lia.
    rewrite V. rewrite minus_IZR in Q. lra.
Qed.

Lemma limit_value (bits m : Z) (k : nat) :
  binary_float_of_bits_aux 52 11 bits = F754_finite false (Z.to_pos m) (- Z.of_nat k) ->
  (0 < m)%Z -> B (aw bits) = IZR m * bpow radix2 (- Z.of_nat k).
Proof.
  intros D P. change (aw bits) with (b64_of_bits bits).
  rewrite (bits_val bits false (Z.to_pos m) k D). cbn [SpecFloat.cond_Zopp].
  rewrite Z2Pos.id by exact P. rewrite bpow_opp, bpow_powerRZ, <- pow_powerRZ. reflexivity.
Qed.

(** The correlation limits the six rules' theorems state. *)
Definition rule_limits : list R :=
  [2 / 10; 38 / 100; 66 / 100; 75 / 100; 89 / 100; 925 / 1000].

Ltac below bits m k x :=
  apply (limit_below x bits m (- Z.of_nat k));
  [ apply (limit_value bits m k); [vm_compute; reflexivity | lia]
  | split; vm_compute; reflexivity
  | lia
  | rewrite bpow_opp, bpow_powerRZ, <- pow_powerRZ; change (IZR radix2) with 2; interval with (i_prec 100) ].

Theorem low_rule_limit_ok (rho : f64) : finite rho -> regime_of rho = Some Low ->
  bpow radix2 (-52) <= Rabs (B rho) /\
  Rabs (B rho) <= nth (low_rule_index (fabs rho) low_rule_limits) rule_limits 0.
Proof.
  intros F Reg.
  assert (Fa : finite (fabs rho)) by (unfold fabs, b64_abs; rewrite is_finite_Babs; exact F).
  assert (Va : B (fabs rho) = Rabs (B rho)) by (unfold fabs; apply B_abs).
  assert (Below : forall bits, finite (aw bits) -> flt (fabs rho) (aw bits) = true ->
    0 <= B (fabs rho) < B (aw bits)).
  { intros bits Fb H. split; [rewrite Va; apply Rabs_pos | ].
    unfold flt, fcmp in H. rewrite (Bcompare_correct 53 1024 _ _ Fa Fb) in H.
    destruct (Rcompare_spec (B (fabs rho)) (B (aw bits))); [assumption | discriminate | discriminate]. }
  (* what the regime test established *)
  unfold regime_of in Reg.
  destruct (orb (fisnan rho) (fgt (fabs rho) k1)); [discriminate | ].
  destruct (flt (fabs rho) keps) eqn:Small; [discriminate | ].
  destruct (feq rho k1); [discriminate | ]. destruct (feq rho kneg1); [discriminate | ].
  destruct (flt (fabs rho) ksplit) eqn:Split; [ | discriminate].
  split.
  - assert (Fe : finite keps) by reflexivity.
    assert (Ve : B keps = bpow radix2 (-52)).
    { change keps with (aw 4372995238176751616).
      rewrite (limit_value 4372995238176751616 4503599627370496 104) by (try (vm_compute; reflexivity); lia).
      change (IZR 4503599627370496) with (bpow radix2 52). rewrite <- bpow_plus. reflexivity. }
    unfold flt, fcmp in Small. rewrite (Bcompare_correct 53 1024 _ _ Fa Fe), Va, Ve in Small.
    destruct (Rcompare_spec (Rabs (B rho)) (bpow radix2 (-52))); [discriminate | lra | lra].
  - rewrite <- Va. unfold low_rule_limits. cbn [low_rule_index].
    destruct (flt (fabs rho) (aw 4596373779694328218)) eqn:E0.
    { cbn [nth rule_limits]. apply Below in E0; [ | reflexivity]. revert E0.
      below 4596373779694328218%Z 7205759403792794%Z 55%nat (fabs rho). }
    destruct (flt (fabs rho) (aw 4598895795485655695)) eqn:E1.
    { cbn [nth rule_limits]. apply Below in E1; [ | reflexivity]. revert E1.
      below 4598895795485655695%Z 5224175567749775%Z 54%nat (fabs rho). }
    destruct (flt (fabs rho) (aw 4604119971053405471)) eqn:E2.
    { cbn [nth rule_limits]. apply Below in E2; [ | reflexivity]. revert E2.
      below 4604119971053405471%Z 5944751508129055%Z 53%nat (fabs rho). }
    destruct (flt (fabs rho) (aw 4604930618986332160)) eqn:E3.
    { cbn [nth rule_limits]. apply Below in E3; [ | reflexivity]. revert E3.
      below 4604930618986332160%Z 6755399441055744%Z 53%nat (fabs rho). }
    destruct (flt (fabs rho) (aw 4606191626881995899)) eqn:E4.
    { cbn [nth rule_limits]. apply Below in E4; [ | reflexivity]. revert E4.
      below 4606191626881995899%Z 8016407336719483%Z 53%nat (fabs rho). }
    cbn [nth rule_limits]. apply Below in Split; [ | reflexivity]. revert Split.
    change ksplit with (aw 4606506878855911834).
    below 4606506878855911834%Z 8331659310635418%Z 53%nat (fabs rho).
Qed.

(** * [exp] of a negligible argument *)

(** An [exp] meeting the branches' contract returns 1 below [2^-1000]: what
    [BvnRefineHigh.closed_form_ok] assumes of it where the kernel halves an
    exponent. *)
Theorem exp_contract_tiny (expI : R -> R) : exp_contract expI ->
  forall v, Rabs v <= bpow radix2 (-1000) -> expI v = 1.
Proof.
  intros C v H. destruct (C v) as [Z [E D]]. rewrite E.
  assert (T : bpow radix2 (-1000) <= bpow radix2 (-100)) by (apply bpow_le; lia).
  assert (S : bpow radix2 (-100) <= / 10 ^ 30) by interval.
  assert (Ev : 1 - / 10 ^ 29 <= exp v <= 1 + / 10 ^ 29).
  { assert (Hv : - / 10 ^ 30 <= v <= / 10 ^ 30) by (apply Rabs_le_inv; lra).
    split.
    - apply Rle_trans with (exp (- / 10 ^ 30)); [interval with (i_prec 140) | apply BvnRound.exp_mono; lra].
    - apply Rle_trans with (exp (/ 10 ^ 30)); [apply BvnRound.exp_mono; lra | interval with (i_prec 140)]. }
  assert (Near : Rabs (Z - 1) <= / 10 ^ 20).
  { replace (Z - 1) with ((Z - exp v) + (exp v - 1)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _).
    assert (A : Rabs (Z - exp v) <= / 10 ^ 30 * 2).
    { apply Rle_trans with (1 := D). apply Rmult_le_compat; [apply bpow_ge_0 | apply Rlt_le, exp_pos | exact S | ].
      apply Rle_trans with (1 := proj2 Ev). interval. }
    assert (B' : Rabs (exp v - 1) <= / 10 ^ 29) by (apply Rabs_le; lra).
    apply Rle_trans with (/ 10 ^ 30 * 2 + / 10 ^ 29); [lra | interval]. }
  apply Rabs_le_inv in Near.
  assert (V : Valid_exp (FLT_exp (-1074) 53)) by (apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53)).
  assert (M : Monotone_exp (FLT_exp (-1074) 53)) by apply FLT_exp_monotone.
  assert (F1 : generic_format radix2 (FLT_exp (-1074) 53) (bpow radix2 0))
    by (apply generic_format_bpow; unfold FLT_exp; lia).
  assert (Small : / 10 ^ 20 < bpow radix2 (-55)) by interval.
  assert (H55 : bpow radix2 (-53) = 4 * bpow radix2 (-55))
    by (change 4 with (bpow radix2 2); rewrite <- bpow_plus; reflexivity).
  assert (H52 : bpow radix2 (-52) = 8 * bpow radix2 (-55))
    by (change 8 with (bpow radix2 3); rewrite <- bpow_plus; reflexivity).
  pose proof (bpow_gt_0 radix2 (-55)) as P.
  change 1 with (bpow radix2 0). apply Rle_antisym.
  - apply round_N_le_midp; [exact V | exact F1 | ].
    rewrite succ_eq_pos by apply bpow_ge_0. rewrite ulp_bpow.
    change (FLT_exp (-1074) 53 (0 + 1)) with (-52)%Z. change (bpow radix2 0) with 1. lra.
  - apply round_N_ge_midp; [exact V | exact F1 | ].
    rewrite pred_bpow. change (FLT_exp (-1074) 53 0) with (-53)%Z. change (bpow radix2 0) with 1. lra.
Qed.

(** * The node magnitudes *)

Theorem node_ranges_ok (sinI : R -> R) (A asr Kh : R) (n : NodeS) (d : Dat) :
  sin_contract sinI -> bpow radix2 (-53) <= Rabs asr -> Rabs asr <= A -> A <= 6 / 5 ->
  ok A Kh n d -> node_ranges sinI asr n.
Proof.
  intros [_ Hsin] Ha1 Ha2 HA [Enc Dok].
  destruct Enc as [Hsg [Hxs [Htau [Hxh [HW [Hwh _]]]]]].
  destruct Dok as [Htl [Hth [Hw [Hk1 [Hk2 [Hsgk [Hsgs _]]]]]]].
  pose proof u_pos as Hu. pose proof u_val as Huv.
  set (tau := tau_of n) in *.
  assert (Tau : / 4096 <= tau <= 1) by lra.
  assert (Unit : forall v, 0 <= v <= 1 -> Rabs (rndF v) <= 1).
  { intros v Hv. apply abs_round_le_generic;
      [apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53) | apply valid_rnd_N | | apply Rabs_le; lra].
    change 1 with (bpow radix2 0). apply generic_format_bpow. unfold FLT_exp. lia. }
  assert (X : Rabs (nxh n) <= 1) by (rewrite Hxh; apply Unit; lra).
  assert (W : Rabs (nwh n) <= 1).
  { rewrite Hwh. apply Unit. split; [apply Rle_trans with (2 := proj1 HW); lra | lra]. }
  assert (A12 : Rabs asr <= 6 / 5) by lra.
  pose proof (angle_err asr (nsgn n) (nxs n) (nxh n) tau Ha1 A12 Hsg Hxs eq_refl
    (proj1 Tau) (proj2 Tau) Hxh) as Err.
  set (th := angle asr (nsgn n) (nxh n)) in *.
  set (dth := u * A * (dtauhi d + 76 / 100)) in *.
  assert (Dth : Rabs (th - asr * tau) <= dth).
  { apply Rle_trans with (1 := Err). unfold dth. rewrite !Rmult_assoc.
    apply Rmult_le_compat_l; [lra | ].
    apply Rmult_le_compat; [apply Rabs_pos | lra | exact Ha2 | lra]. }
  assert (A0 : 0 <= A) by (apply Rle_trans with (2 := Ha2), Rabs_pos).
  assert (Hi : 0 <= dtauhi d) by lra.
  assert (Bound : Rabs th <= A * dtauhi d + dth).
  { replace th with (asr * tau + (th - asr * tau)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat; [ | exact Dth].
    rewrite Rabs_mult, (Rabs_pos_eq tau) by lra.
    apply Rmult_le_compat; [apply Rabs_pos | lra | exact Ha2 | lra]. }
  assert (Small : A * dtauhi d + dth <= 3 / 2).
  { assert (A * dtauhi d <= 6 / 5) by (rewrite <- (Rmult_1_r (6 / 5)); apply Rmult_le_compat; lra).
    assert (dth <= / 1000).
    { unfold dth. apply Rle_trans with (u * (6 / 5) * (1 + 76 / 100)).
      - apply Rmult_le_compat; [apply Rmult_le_pos; lra | lra | apply Rmult_le_compat_l; lra | lra].
      - rewrite Huv. interval. }
    lra. }
  assert (Th : Rabs th <= 3 / 2) by lra.
  split; [exact X | ]. split; [exact W | ]. split; [exact Th | ].
  (* the sine the library returns *)
  assert (S : Rabs (sin th) <= sin (A * dtauhi d + dth)).
  { rewrite abs_sin_eq by exact Th. apply sin_mono_pos; [apply Rabs_pos | exact Bound | exact Small]. }
  assert (Err2 : Rabs (sinI th - sin th) <= (1 + bpow radix2 (-100)) * bpow radix2 (dk d - 54)).
  { apply Hsin; [exact Th | exact Hk1 | ]. apply Rle_lt_trans with (1 := S). exact Hsgk. }
  change (Rabs (sinI th) <= 99 / 100).
  assert (Split : Rabs (sinI th) <= Rabs (sin th) + Rabs (sinI th - sin th)).
  { pose proof (Rabs_triang (sin th) (sinI th - sin th)) as T.
    replace (sin th + (sinI th - sin th)) with (sinI th) in T by ring. exact T. }
  apply Rle_trans with (1 := Split).
  apply Rle_trans with (sgs_of A d); [unfold sgs_of; fold dth; lra | exact Hsgs].
Qed.
