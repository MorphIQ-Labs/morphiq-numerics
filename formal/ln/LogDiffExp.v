(** [log_diff_exp] (crates/morphiq-numerics/src/log_space/mod.rs), transcribed
    on binary64 over the proved public entries, with its special values and the
    error bound of docs/log_space.md §6. Correct rounding of [exp] and [ln] at
    the arguments that occur rests on their published mantissa distances, taken
    as hypotheses. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core Relative Plus_error IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Eft Encodings.
From Binary64 Require Reduce.
Require Import Exp2 ExpAccurate ExpFast ExpEntry Expm1Tables Expm1 LnEntry.

Open Scope R_scope.

(** * The transcription *)

(** [RN(-ln 2)], the boundary between the regions. *)
Definition ld_T : f64 := b64_of_bits 13827790571168217583.
Definition ld_inf : f64 := b64_of_bits 9218868437227405312.

Definition log_diff_exp (a b : f64) : f64 :=
  if is_nan 53 1024 a then a else
  if is_nan 53 1024 b then b else
  if flt a b then lf_nan else
  if lf_eq a b then (if lf_eq a ld_inf then lf_nan else lf_neg_inf) else
  if lf_eq b lf_neg_inf then a else
  if lf_eq a ld_inf then ld_inf else
  let '(dh, dl) := two_sum64 b (fneg a) in
  if flt ld_T dh then fadd a (ln_entry (fneg (expm1_entry dh)))
  else
    let eh := exp_entry dh in
    if lf_eq eh c_zero then a
    else fadd a (ln1p_entry (fneg (fadd eh (fmul eh dl)))).

(** * §1's special values *)

Theorem log_diff_exp_nan_first a b : is_nan 53 1024 a = true -> log_diff_exp a b = a.
Proof. intros N. unfold log_diff_exp. now rewrite N. Qed.

Theorem log_diff_exp_nan_second a b : is_nan 53 1024 a = false -> is_nan 53 1024 b = true ->
  log_diff_exp a b = b.
Proof. intros Na Nb. unfold log_diff_exp. now rewrite Na, Nb. Qed.

Lemma finite_not_nan x : finite x -> is_nan 53 1024 x = false.
Proof. destruct x; try discriminate; reflexivity. Qed.

Lemma finite_not_infinity a b : finite a -> is_finite 53 1024 b = false -> lf_eq a b = true ->
  is_nan 53 1024 b = false -> False.
Proof.
  intros Fa Fb E N. destruct b as [ | s | | ]; try discriminate.
  destruct a as [s0 | s0 | s0 pl H | s0 m e H]; try discriminate Fa; destruct s; try destruct s0;
    discriminate E.
Qed.

Theorem log_diff_exp_outside a b : finite a -> finite b -> B a < B b -> log_diff_exp a b = lf_nan.
Proof.
  intros Fa Fb L. unfold log_diff_exp. rewrite (finite_not_nan a Fa), (finite_not_nan b Fb).
  now rewrite (proj2 (flt_true _ _ Fa Fb) L).
Qed.

Theorem log_diff_exp_equal a b : finite a -> finite b -> B a = B b -> log_diff_exp a b = lf_neg_inf.
Proof.
  intros Fa Fb E. unfold log_diff_exp. rewrite (finite_not_nan a Fa), (finite_not_nan b Fb).
  rewrite (proj2 (flt_false _ _ Fa Fb) ltac:(lra)).
  rewrite (proj2 (lf_eq_ok _ _ Fa Fb) E).
  destruct (lf_eq a ld_inf) eqn:I; [exfalso | reflexivity].
  apply (finite_not_infinity a ld_inf Fa eq_refl I eq_refl).
Qed.

(** The infinities of §1's table. *)
Definition ld_pos : f64 := B754_infinity 53 1024 false.
Definition ld_neg : f64 := B754_infinity 53 1024 true.

Theorem log_diff_exp_zero_subtrahend a : finite a -> log_diff_exp a ld_neg = a.
Proof. destruct a as [s | s | | s m e H]; try discriminate; intros _; destruct s; lazy; reflexivity. Qed.

Theorem log_diff_exp_infinite_minuend b : finite b -> log_diff_exp ld_pos b = ld_pos.
Proof. destruct b as [s | s | | s m e H]; try discriminate; intros _; destruct s; vm_compute; reflexivity. Qed.

Theorem log_diff_exp_infinities :
  log_diff_exp ld_pos ld_neg = ld_pos /\ log_diff_exp ld_pos ld_pos = lf_nan /\
  log_diff_exp ld_neg ld_neg = lf_neg_inf.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** * §5's reduction *)

Notation u := Reduce.u.
Notation F := fmtF.

(** [(dh, dl) = two_sum(b, -a)] is [b - a] exactly for operands up to
    [2^1020]. *)
Theorem reduction_exact a b : finite a -> finite b ->
  Rabs (B a) <= bpow radix2 1020 -> Rabs (B b) <= bpow radix2 1020 ->
  let '(dh, dl) := two_sum64 b (fneg a) in
  finite dh /\ finite dl /\ B dh = rndF (B b - B a) /\ B dh + B dl = B b - B a.
Proof.
  intros Fa Fb Ha Hb.
  assert (Fn : finite (fneg a)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fa).
  assert (Vn : B (fneg a) = - B a) by (unfold fneg, b64_opp; apply B2R_Bopp).
  pose proof (two_sum_ieee b (fneg a) Fb Fn Hb ltac:(rewrite Vn, Rabs_Ropp; exact Ha)) as T.
  destruct (two_sum64 b (fneg a)) as [dh dl]. rewrite Vn in T. exact T.
Qed.

(** A binary64 value at least [2^e] is a multiple of [2^(e - 52)]. *)
Lemma on_binade v e : F v -> bpow radix2 e <= Rabs v -> exists M : Z, v = IZR M * bpow radix2 (e - 52).
Proof.
  intros Fv Hv.
  assert (Hm : (e + 1 <= mag radix2 v)%Z) by (apply mag_ge_bpow; replace (e + 1 - 1)%Z with e by ring; exact Hv).
  set (c := cexp radix2 (FLT_exp emin prec) v).
  assert (Hc : (e - 52 <= c)%Z) by (unfold c, cexp, FLT_exp, prec; lia).
  exists (Ztrunc (scaled_mantissa radix2 (FLT_exp emin prec) v) * 2 ^ (c - (e - 52)))%Z.
  rewrite Fv at 1. unfold F2R. cbn [Fnum Fexp]. fold c.
  rewrite mult_IZR. change (2 ^ (c - (e - 52)))%Z with (radix2 ^ (c - (e - 52)))%Z.
  rewrite IZR_Zpower by lia. rewrite Rmult_assoc, <- bpow_plus. do 2 f_equal. ring.
Qed.

(** Beyond [2^1020], distinct operands are at least [2^966] apart, so no such
    pair reaches a path that uses the reduction's tail. *)
Lemma huge_gap x y : F x -> F y -> bpow radix2 1020 < Rabs x -> x <> y -> bpow radix2 966 <= Rabs (x - y).
Proof.
  intros Fx Fy Hx Ne. destruct (Rle_or_lt (bpow radix2 966) (Rabs (x - y))) as [H | H]; [exact H | exfalso].
  assert (Hy : bpow radix2 1019 <= Rabs y).
  { assert (E : bpow radix2 1020 = 2 * bpow radix2 1019)
      by (change 2 with (bpow radix2 1); rewrite <- bpow_plus; reflexivity).
    assert (bpow radix2 966 <= bpow radix2 1019) by (apply bpow_le; lia).
    pose proof (Rabs_triang_inv x y). lra. }
  destruct (on_binade x 1019 Fx) as [M EM].
  { apply Rlt_le, Rle_lt_trans with (2 := Hx). apply bpow_le; lia. }
  destruct (on_binade y 1019 Fy Hy) as [N EN].
  replace (1019 - 52)%Z with 967%Z in * by reflexivity.
  assert (P : 0 < bpow radix2 967) by apply bpow_gt_0.
  assert (D : x - y = IZR (M - N) * bpow radix2 967) by (rewrite minus_IZR, EM, EN; ring).
  assert (NZ : (M - N <> 0)%Z).
  { intros Z. apply Ne. rewrite Z in D. lra. }
  assert (One : 1 <= Rabs (IZR (M - N))) by (rewrite <- abs_IZR; apply IZR_le; lia).
  rewrite D, Rabs_mult, (Rabs_pos_eq (bpow radix2 967)) in H by lra.
  assert (bpow radix2 966 <= bpow radix2 967) by (apply bpow_le; lia).
  assert (1 * bpow radix2 967 <= Rabs (IZR (M - N)) * bpow radix2 967) by (apply Rmult_le_compat_r; lra).
  lra.
Qed.

(** * Facts about the real function *)

Definition target (a b : R) : R := ln (exp a - exp b).
Definition gap_log (d : R) : R := ln (1 - exp d).

Lemma target_split a b : b < a -> target a b = a + gap_log (b - a).
Proof.
  intros H. unfold target, gap_log.
  assert (E : exp (b - a) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  replace (exp a - exp b) with (exp a * (1 - exp (b - a))).
  - rewrite ln_mult, ln_exp by (try apply exp_pos; lra). reflexivity.
  - rewrite Rmult_minus_distr_l, Rmult_1_r, <- exp_plus. do 2 f_equal. ring.
Qed.

Lemma ln_upper x : 0 < x -> ln x <= x - 1.
Proof. intros H. pose proof (exp_ineq1_le (ln x)) as E. rewrite exp_ln in E by exact H. lra. Qed.

Lemma ln_le x y : 0 < x -> x <= y -> ln x <= ln y.
Proof.
  intros Hx H. destruct (Rle_lt_or_eq_dec _ _ H) as [K | K]; [left; apply ln_increasing; assumption | rewrite K; apply Rle_refl].
Qed.

Lemma ln_div x y : 0 < x -> 0 < y -> ln (x / y) = ln x - ln y.
Proof.
  intros Hx Hy. unfold Rdiv. rewrite ln_mult, ln_Rinv by (try apply Rinv_0_lt_compat; assumption). ring.
Qed.

(** A dropped mass: [|ln(1 - w)| <= 2 w] for small [w]. *)
Lemma small_gap_log w : 0 < w <= / 2 -> Rabs (ln (1 - w)) <= 2 * w.
Proof.
  intros H.
  assert (U : ln (1 - w) <= - w) by (pose proof (ln_upper (1 - w) ltac:(lra)); lra).
  assert (L : - (2 * w) <= ln (1 - w)).
  { pose proof (ln_upper (/ (1 - w)) ltac:(apply Rinv_0_lt_compat; lra)) as K.
    rewrite ln_Rinv in K by lra.
    assert (/ (1 - w) - 1 <= 2 * w).
    { apply Rmult_le_reg_r with (1 - w); [lra | ].
      rewrite Rmult_minus_distr_r, Rinv_l by lra. nra. }
    lra. }
  rewrite Rabs_left1 by lra. lra.
Qed.

(** §6's inequality [(1 - q) ln(1/(1 - q)) <= q ln(1/q)] on [(0, 1/2]]. *)
Lemma swap_inequality q : 0 < q <= / 2 -> (1 - q) * - ln (1 - q) <= q * - ln q.
Proof.
  intros [Q0 Q1]. destruct (Rle_or_lt q (36 / 100)) as [Low | High].
  - assert (A : - ln (1 - q) <= q / (1 - q)).
    { pose proof (ln_upper (/ (1 - q)) ltac:(apply Rinv_0_lt_compat; lra)) as K.
      rewrite ln_Rinv in K by lra. replace (q / (1 - q)) with (/ (1 - q) - 1) by (field; lra). lra. }
    assert (B1 : 1 <= - ln q).
    { assert (ln q <= ln (36 / 100)) by (apply ln_le; lra).
      assert (ln (36 / 100) <= -1) by interval. lra. }
    apply Rle_trans with q.
    + apply Rle_trans with ((1 - q) * (q / (1 - q))); [apply Rmult_le_compat_l; lra | ].
      right. field. lra.
    + rewrite <- (Rmult_1_r q) at 1. apply Rmult_le_compat_l; lra.
  - set (r := fun t => (1 - t) * ln (1 - t) - t * ln t).
    destruct (Req_dec q (/ 2)) as [Half | Half].
    { rewrite Half. replace (1 - / 2) with (/ 2) by field. apply Rle_refl. }
    assert (D : forall c, q <= c <= / 2 -> derivable_pt_lim r c (- ln (1 - c) - ln c - 2)).
    { intros c Hc.
      assert (D1 : derivable_pt_lim (fct_cte 1 - id)%F c (0 - 1))
        by (apply derivable_pt_lim_minus; [apply derivable_pt_lim_const | apply derivable_pt_lim_id]).
      assert (D2 : derivable_pt_lim (comp ln (fct_cte 1 - id)%F) c (/ (1 - c) * (0 - 1)))
        by (apply derivable_pt_lim_comp; [exact D1 | apply derivable_pt_lim_ln; unfold minus_fct, fct_cte, id; lra]).
      pose proof (derivable_pt_lim_minus _ _ _ _ _
        (derivable_pt_lim_mult _ _ _ _ _ D1 D2)
        (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_id c) (derivable_pt_lim_ln c ltac:(lra)))) as D3.
      replace (- ln (1 - c) - ln c - 2) with
        ((0 - 1) * comp ln (fct_cte 1 - id)%F c + (fct_cte 1 - id)%F c * (/ (1 - c) * (0 - 1))
         - (1 * ln c + id c * / c)).
      - exact D3.
      - unfold comp, minus_fct, fct_cte, id. field. lra. }
    destruct (MVT_cor2 r (fun c => - ln (1 - c) - ln c - 2) q (/ 2) ltac:(lra) D) as [c [E Hc]].
    assert (Slope : - ln (1 - c) - ln c - 2 <= 0).
    { assert (P : 23 / 100 <= c * (1 - c)) by nra.
      assert (ln (23 / 100) <= ln (c * (1 - c))) by (apply ln_le; lra).
      rewrite ln_mult in H by lra.
      assert (-2 <= ln (23 / 100)) by interval. lra. }
    assert (R2 : r (/ 2) = 0) by (unfold r; replace (1 - / 2) with (/ 2) by field; ring).
    assert (Rq : 0 <= r q).
    { rewrite R2 in E.
      assert (0 <= - (- ln (1 - c) - ln c - 2) * (/ 2 - q)) by (apply Rmult_le_pos; lra). lra. }
    unfold r in Rq. lra.
Qed.

(** [(e^x - 1)/x] increases. *)
Lemma expm1_ratio x X : 0 < x <= X -> (exp x - 1) / x <= (exp X - 1) / X.
Proof.
  intros [x0 xX].
  assert (T : exp x * X <= X - x + x * exp X).
  { pose proof (exp_ineq1_le (- x)) as A. pose proof (exp_ineq1_le (X - x)) as C.
    assert (A' : exp x * (1 + - x) <= 1).
    { apply Rle_trans with (exp x * exp (- x)); [apply Rmult_le_compat_l; [left; apply exp_pos | exact A] | ].
      rewrite <- exp_plus, Rplus_opp_r, exp_0. apply Rle_refl. }
    assert (C' : exp x * (1 + (X - x)) <= exp X).
    { apply Rle_trans with (exp x * exp (X - x)); [apply Rmult_le_compat_l; [left; apply exp_pos | exact C] | ].
      rewrite <- exp_plus. right. f_equal. ring. }
    assert (A2 : (X - x) * (exp x * (1 + - x)) <= (X - x) * 1) by (apply Rmult_le_compat_l; lra).
    assert (C2 : x * (exp x * (1 + (X - x))) <= x * exp X) by (apply Rmult_le_compat_l; lra).
    replace (exp x * X) with ((X - x) * (exp x * (1 + - x)) + x * (exp x * (1 + (X - x)))) by ring. lra. }
  apply Rmult_le_reg_r with (x * X); [apply Rmult_lt_0_compat; lra | ].
  replace ((exp x - 1) / x * (x * X)) with (exp x * X - X) by (field; lra).
  replace ((exp X - 1) / X * (x * X)) with (x * exp X - x) by (field; lra). lra.
Qed.

(** * Rounding facts *)

Lemma pow2_neg (n : nat) : / 2 ^ n = bpow radix2 (- Z.of_nat n).
Proof. rewrite bpow_opp, bpow_powerRZ, <- pow_powerRZ. reflexivity. Qed.

Definition ld_t74 : R := bpow radix2 (-1074).
Definition ld_t75 : R := bpow radix2 (-1075).

Lemma t74_75 : ld_t74 = 2 * ld_t75.
Proof. unfold ld_t74, ld_t75. change 2 with (bpow radix2 1). rewrite <- bpow_plus. reflexivity. Qed.

(** Every binary64 value is a multiple of [2^-1074]. *)
Lemma fix_of x : F x -> generic_format radix2 (FIX_exp emin) x.
Proof.
  intros H. destruct (FLT_format_generic radix2 emin prec x H) as [f E M X].
  rewrite E. apply generic_format_F2R. intros _. unfold cexp, FIX_exp. exact X.
Qed.

(** Near a value below [2^-1021], rounding returns it. *)
Lemma rnd_near_tiny x y : F x -> Rabs x < bpow radix2 (-1022) * 2 - ld_t75 -> Rabs (y - x) < ld_t75 -> rndF y = x.
Proof.
  intros Fx Hx Hy.
  assert (E21 : bpow radix2 (-1022) * 2 = bpow radix2 (-1021))
    by (change 2 with (bpow radix2 1); rewrite <- bpow_plus; reflexivity).
  rewrite E21 in Hx.
  assert (Yb : Rabs y < bpow radix2 (-1021)).
  { replace y with (x + (y - x)) by ring. apply Rle_lt_trans with (1 := Rabs_triang _ _). lra. }
  assert (T0 : 0 < ld_t75) by apply bpow_gt_0.
  assert (Xf : generic_format radix2 (FIX_exp emin) x).
  { apply fix_of. exact Fx. }
  set (M := Ztrunc (scaled_mantissa radix2 (FIX_exp emin) x)).
  assert (EM : x = IZR M * bpow radix2 emin) by exact Xf.
  assert (P : 0 < bpow radix2 (- emin)) by apply bpow_gt_0.
  assert (I : bpow radix2 emin * bpow radix2 (- emin) = 1)
    by (rewrite <- bpow_plus, Z.add_opp_diag_r; reflexivity).
  assert (Half : / 2 = ld_t75 * bpow radix2 (- emin)) by (unfold ld_t75; rewrite <- bpow_plus; reflexivity).
  destruct (Req_dec y 0) as [Y0 | Y0].
  { rewrite Y0, round_0 by auto with typeclass_instances. rewrite Y0, Rminus_0_l, Rabs_Ropp in Hy.
    assert (M = 0)%Z.
    { assert (Rabs (IZR M) < 1); [ | rewrite <- abs_IZR in H; apply lt_IZR in H; lia].
      apply Rmult_lt_reg_r with (bpow radix2 emin); [apply bpow_gt_0 | ]. rewrite Rmult_1_l.
      rewrite <- (Rabs_pos_eq (bpow radix2 emin)) at 1 by apply bpow_ge_0. rewrite <- Rabs_mult, <- EM.
      apply Rlt_le_trans with (1 := Hy). apply bpow_le. unfold emin. lia. }
    rewrite EM, H. ring. }
  assert (C : cexp radix2 (FLT_exp emin prec) y = emin).
  { assert (mag radix2 y <= -1021)%Z by (apply mag_le_bpow; assumption).
    unfold cexp, FLT_exp, emin, prec in *. lia. }
  assert (R : Znearest ne (scaled_mantissa radix2 (FLT_exp emin prec) y) = M).
  { apply Znearest_imp. unfold scaled_mantissa. rewrite C.
    replace (y * bpow radix2 (- emin) - IZR M) with ((y - x) * bpow radix2 (- emin)).
    - rewrite Rabs_mult, (Rabs_pos_eq (bpow radix2 (- emin))) by lra. rewrite Half.
      apply Rmult_lt_compat_r; assumption.
    - rewrite Rmult_minus_distr_r. f_equal. rewrite EM, Rmult_assoc, I. ring. }
  unfold round, F2R. cbn [Fnum Fexp]. rewrite R, C. symmetry. exact EM.
Qed.

Lemma nonzero_size x : F x -> x <> 0 -> ld_t74 <= Rabs x.
Proof.
  intros Fx Nx.
  assert (G : generic_format radix2 (FLT_exp emin prec) (Rabs x)) by (apply generic_format_abs; exact Fx).
  apply (generic_format_ge_bpow radix2 (FLT_exp emin prec)); [ | apply Rabs_pos_lt; exact Nx | exact G].
  intros e. unfold FLT_exp, emin. lia.
Qed.

Lemma rnd_model x : exists e n, Rabs e <= u /\ Rabs n <= ld_t75 /\ rndF x = x * (1 + e) + n.
Proof.
  destruct (error_N_FLT radix2 emin prec ltac:(unfold prec; lia) (fun n => negb (Z.even n)) x)
    as [e [n [He [Hn [_ E]]]]].
  exists e, n. split; [ | split; [ | exact E]].
  - apply Rle_trans with (1 := He). right.
    change (bpow radix2 (- prec + 1)) with (/ 4503599627370496). unfold u, Reduce.u. field.
  - apply Rle_trans with (1 := Hn). right. unfold ld_t75.
    change (-1075)%Z with (-1 + emin)%Z. rewrite bpow_plus. reflexivity.
Qed.

(** * Real facts *)

Lemma abs_ln_near t e : Rabs (t - 1) <= e -> e < 1 -> Rabs (ln t) <= e / (1 - e).
Proof.
  intros H He. apply Rabs_le_inv in H.
  assert (e0 : 0 <= e) by lra.
  assert (tpos : 0 < t) by lra.
  assert (U : ln t <= t - 1) by (apply ln_upper; exact tpos).
  assert (L : 1 - / t <= ln t).
  { pose proof (ln_upper (/ t) ltac:(apply Rinv_0_lt_compat; exact tpos)) as K.
    rewrite ln_Rinv in K by exact tpos. lra. }
  assert (K : e <= e / (1 - e)).
  { apply Rmult_le_reg_r with (1 - e); [lra | ]. replace (e / (1 - e) * (1 - e)) with e by (field; lra). nra. }
  assert (L2 : - (e / (1 - e)) <= 1 - / t).
  { assert (/ t <= / (1 - e)) by (apply Rinv_le; lra).
    replace (- (e / (1 - e))) with (1 - / (1 - e)) by (field; lra). lra. }
  apply Rabs_le. lra.
Qed.

Lemma exp_near t : Rabs t <= / 2 -> Rabs (exp t - 1 - t) <= 2 * (t * t).
Proof.
  intros H. pose proof (exp_ineq1_le t) as L. rewrite Rabs_pos_eq by lra.
  apply Rabs_le_inv in H.
  assert (U : exp t * (1 - t) <= 1).
  { pose proof (exp_ineq1_le (- t)) as A.
    apply Rle_trans with (exp t * exp (- t)); [apply Rmult_le_compat_l; [left; apply exp_pos | lra] | ].
    rewrite <- exp_plus, Rplus_opp_r, exp_0. lra. }
  assert (exp t <= 1 + t + 2 * (t * t)); [ | lra].
  apply Rmult_le_reg_r with (1 - t); [lra | ]. apply Rle_trans with (1 := U).
  assert (0 <= t * t * (1 - 2 * t)) by (apply Rmult_le_pos; [nra | lra]). nra.
Qed.

(** The tail's effect on [e^d]: [|e^dl - 1| <= |dl| (1 + 2 |dl|)]. *)
Lemma exp_tail t : Rabs t <= / 2 -> Rabs (exp t - 1) <= Rabs t * (1 + 2 * Rabs t).
Proof.
  intros H. replace (exp t - 1) with (t + (exp t - 1 - t)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  assert (Q : t * t = Rabs t * Rabs t) by (rewrite <- Rabs_mult; symmetry; apply Rabs_pos_eq; nra).
  pose proof (exp_near t H) as E. rewrite Q in E. lra.
Qed.

(** * Region A: [L = ln(1 - e^d)] through [ln(-expm1(dh))] *)

Definition ld_eps_q : R := u + bpow radix2 (-117).
Definition ld_err_q : R := ld_eps_q / (1 - ld_eps_q).
Definition ld_kappa : R := u * (1 + 2 * u) / (1 - 746 * u * (1 + 2 * u)).
Definition ld_rho_a : R := (u + ld_kappa) / (1 - ld_kappa) + ld_err_q * (1 + u) / ((1 - ld_kappa) * ln 2).

Lemma rho_a_bound : 0 <= ld_rho_a <= / 2 /\ (1 + u) * ld_rho_a <= 389 / 100 * u.
Proof. unfold ld_rho_a, ld_err_q, ld_eps_q, ld_kappa, u, Reduce.u. repeat split; interval with (i_prec 200). Qed.

Lemma small_constants : 0 < u <= / 1000 /\ 0 < ld_eps_q <= / 1000 /\ 0 < ld_kappa <= / 1000 /\ 746 * u * (1 + 2 * u) < / 1000.
Proof. unfold ld_eps_q, ld_kappa, u, Reduce.u. repeat split; interval with (i_prec 200). Qed.

(** [RN(-z)] against [q = 1 - e^dh], with [z] within [2^-118] of [e^dh - 1]. *)
Lemma q_hat_error dh z : F dh -> - (7 / 10) < dh < 0 ->
  Rabs (z - (exp dh - 1)) <= / 2 ^ 118 * Rabs (exp dh - 1) ->
  let q := 1 - exp dh in
  Rabs (- rndF z - q) <= ld_eps_q * q /\ - dh <= 17 / 10 * q.
Proof.
  intros Fd Hd Hz q.
  assert (Eq : exp dh < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  assert (qpos : 0 < q) by (unfold q; lra).
  assert (U : exp dh * (1 - dh) <= 1).
  { pose proof (exp_ineq1_le (- dh)) as A.
    apply Rle_trans with (exp dh * exp (- dh)); [apply Rmult_le_compat_l; [left; apply exp_pos | lra] | ].
    rewrite <- exp_plus, Rplus_opp_r, exp_0. lra. }
  assert (Low : - dh <= 17 / 10 * q).
  { assert (exp dh * (17 / 10) <= 17 / 10 + dh).
    { apply Rmult_le_reg_r with (1 - dh); [lra | ].
      replace (exp dh * (17 / 10) * (1 - dh)) with (17 / 10 * (exp dh * (1 - dh))) by ring.
      apply Rle_trans with (17 / 10 * 1); [apply Rmult_le_compat_l; lra | ].
      assert (0 <= - dh * (7 / 10 + dh)) by (apply Rmult_le_pos; lra). nra. }
    unfold q. lra. }
  split; [ | exact Low].
  replace (Rabs (exp dh - 1)) with q in Hz by (unfold q; rewrite Rabs_left by lra; ring).
  replace (z - (exp dh - 1)) with (z + q) in Hz by (unfold q; ring).
  rewrite (pow2_neg 118) in *; change (- Z.of_nat 118)%Z with (-118)%Z in *.
  assert (H117 : bpow radix2 (-117) = 2 * bpow radix2 (-118))
    by (change 2 with (bpow radix2 1); rewrite <- bpow_plus; reflexivity).
  destruct small_constants as [[u0 u1] _].
  assert (B0 : 0 < bpow radix2 (-118)) by apply bpow_gt_0.
  assert (B1 : bpow radix2 (-118) <= / 1000) by (change (bpow radix2 (-118)) with (/ 332306998946228968225951765070086144); lra).
  assert (Zq : Rabs z <= (1 + bpow radix2 (-118)) * q).
  { replace z with ((z + q) + - q) by ring. apply Rle_trans with (1 := Rabs_triang _ _).
    rewrite Rabs_Ropp, (Rabs_pos_eq q) by lra. lra. }
  destruct (Rle_or_lt (bpow radix2 (-1022)) (Rabs z)) as [Normal | Tiny].
  - pose proof (relative_error_N_FLT radix2 emin prec ltac:(unfold prec; lia) ne z Normal) as R.
    change (bpow radix2 (- prec + 1)) with (/ 4503599627370496) in R.
    assert (R' : Rabs (rndF z - z) <= u * Rabs z) by (unfold u, Reduce.u; lra).
    replace (- rndF z - q) with (- (rndF z - z) + - (z + q)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). rewrite !Rabs_Ropp.
    assert (u * Rabs z <= u * ((1 + bpow radix2 (-118)) * q)) by (apply Rmult_le_compat_l; lra).
    assert (u * bpow radix2 (-118) * q <= bpow radix2 (-118) * q).
    { apply Rmult_le_compat_r; [lra | ]. rewrite <- (Rmult_1_l (bpow radix2 (-118))) at 2.
      apply Rmult_le_compat_r; lra. }
    unfold ld_eps_q. rewrite H117. lra.
  - (* a subnormal-scale z: RN(z) is dh itself *)
    set (m := bpow radix2 (-1022)) in *.
    assert (m0 : 0 < m) by apply bpow_gt_0.
    assert (T75 : ld_t75 = m * bpow radix2 (-53)) by (unfold ld_t75, m; rewrite <- bpow_plus; reflexivity).
    assert (qm : q <= 1001 / 1000 * m).
    { assert (q <= Rabs z + bpow radix2 (-118) * q).
      { replace q with (Rabs q) at 1 by (apply Rabs_pos_eq; lra).
        replace q with ((z + q) + - z) at 1 by ring.
        apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
      assert (bpow radix2 (-118) * q <= / 10000 * q).
      { apply Rmult_le_compat_r; [lra | ]. change (bpow radix2 (-118)) with (/ 332306998946228968225951765070086144). lra. }
      lra. }
    assert (dm : - dh <= 171 / 100 * m) by lra.
    assert (Small : - dh <= / 2) by (assert (m <= / 1000) by (unfold m; interval); lra).
    assert (Near : Rabs (exp dh - 1 - dh) <= 2 * (dh * dh)) by (apply exp_near; rewrite Rabs_left by lra; lra).
    assert (Sq : 2 * (dh * dh) <= - dh * (bpow radix2 (-1000))).
    { assert (2 * - dh <= bpow radix2 (-1000)).
      { apply Rle_trans with (4 * m); [lra | ]. unfold m. change 4 with (bpow radix2 2).
        rewrite <- bpow_plus. apply bpow_le. lia. }
      replace (2 * (dh * dh)) with (- dh * (2 * - dh)) by ring. apply Rmult_le_compat_l; lra. }
    assert (B1000 : 0 < bpow radix2 (-1000)) by apply bpow_gt_0.
    assert (R : rndF z = dh).
    { apply rnd_near_tiny; [exact Fd | | ].
      - rewrite Rabs_left by lra. rewrite T75. change (bpow radix2 (-1022)) with m.
        assert (m * bpow radix2 (-53) <= m * / 1000)
          by (apply Rmult_le_compat_l; [lra | change (bpow radix2 (-53)) with (/ 9007199254740992); lra]).
        lra.
      - replace (z - dh) with ((z + q) + (exp dh - 1 - dh)) by (unfold q; ring).
        apply Rle_lt_trans with (1 := Rabs_triang _ _).
        assert (A1 : Rabs (z + q) <= m * (2 * bpow radix2 (-118))).
        { apply Rle_trans with (1 := Hz).
          replace (m * (2 * bpow radix2 (-118))) with (bpow radix2 (-118) * (2 * m)) by ring.
          apply Rmult_le_compat_l; lra. }
        assert (A2 : - dh * bpow radix2 (-1000) <= m * (2 * bpow radix2 (-1000))).
        { replace (m * (2 * bpow radix2 (-1000))) with (2 * m * bpow radix2 (-1000)) by ring.
          apply Rmult_le_compat_r; lra. }
        assert (A3 : 2 * bpow radix2 (-118) + 2 * bpow radix2 (-1000) < bpow radix2 (-53)) by interval with (i_prec 200).
        rewrite T75.
        assert (m * (2 * bpow radix2 (-118) + 2 * bpow radix2 (-1000)) < m * bpow radix2 (-53))
          by (apply Rmult_lt_compat_l; assumption).
        lra. }
    rewrite R. replace (- dh - q) with (exp dh - 1 - dh) by (unfold q; ring).
    apply Rle_trans with (1 := Near). apply Rle_trans with (1 := Sq).
    assert (- dh * bpow radix2 (-1000) <= 2 * q * bpow radix2 (-1000)) by (apply Rmult_le_compat_r; lra).
    assert (2 * bpow radix2 (-1000) <= ld_eps_q) by (unfold ld_eps_q, u, Reduce.u; interval with (i_prec 200)).
    assert (2 * bpow radix2 (-1000) * q <= ld_eps_q * q) by (apply Rmult_le_compat_r; lra).
    lra.
Qed.

Lemma region_a dh dl z : F dh -> - (7 / 10) < dh < 0 -> exp dh > / 2 -> Rabs dl <= u * Rabs dh ->
  Rabs (z - (exp dh - 1)) <= / 2 ^ 118 * Rabs (exp dh - 1) ->
  let qh := - rndF z in
  let L := gap_log (dh + dl) in
  0 < qh < 1 /\ Rabs (rndF (ln qh) - L) <= ld_rho_a * Rabs L /\ Rabs L <= 1000.
Proof.
  intros Fd Hd Half Hdl Hz qh L.
  destruct small_constants as [[u0 u1] [[eq0 eq1] [[k0 k1] K746]]].
  destruct (q_hat_error dh z Fd Hd Hz) as [Qe Low]. fold qh in Qe.
  set (q := 1 - exp dh) in *.
  assert (qpos : 0 < q).
  { unfold q. assert (exp dh < 1) by (rewrite <- exp_0; apply exp_increasing; lra). lra. }
  assert (qhalf : q < / 2) by (unfold q; lra).
  assert (Qb : (1 - ld_eps_q) * q <= qh <= (1 + ld_eps_q) * q) by (apply Rabs_le_inv in Qe; lra).
  assert (QH : 0 < qh < 51 / 100).
  { assert (0 < (1 - ld_eps_q) * q) by (apply Rmult_lt_0_compat; lra).
    assert ((1 + ld_eps_q) * q <= (1001 / 1000) * (/ 2)) by (apply Rmult_le_compat; lra). lra. }
  split; [lra | ].
  set (lq := - ln q).
  assert (lq2 : ln 2 <= lq).
  { unfold lq. rewrite <- ln_Rinv by exact qpos. apply ln_le; [lra | ].
    replace 2 with (/ / 2) by field. apply Rinv_le; lra. }
  assert (L2 : 69 / 100 <= ln 2) by interval.
  assert (Dne : dh <> 0) by lra.
  assert (Dsize : ld_t74 <= - dh) by (rewrite <- (Rabs_left dh) by lra; apply nonzero_size; assumption).
  assert (lqb : lq <= 745).
  { unfold lq. assert (ln (ld_t74 / (17 / 10)) <= ln q).
    { apply ln_le; [apply Rdiv_lt_0_compat; [apply bpow_gt_0 | lra] | ].
      apply Rmult_le_reg_r with (17 / 10); [lra | ].
      replace (ld_t74 / (17 / 10) * (17 / 10)) with ld_t74 by field. lra. }
    assert (-745 <= ln (ld_t74 / (17 / 10))) by (unfold ld_t74; interval with (i_prec 100)). lra. }
  assert (Ab : Rabs dh <= / 1000 * 1000) by (rewrite Rabs_left by lra; lra).
  assert (Dl : Rabs dl <= u) by (apply Rle_trans with (1 := Hdl); rewrite Rabs_left by lra;
    rewrite <- (Rmult_1_r u) at 2; apply Rmult_le_compat_l; lra).
  (* the dropped tail *)
  set (g := (1 - q) * (exp dl - 1)).
  assert (Split : 1 - exp (dh + dl) = q * (1 - g / q)).
  { rewrite exp_plus. unfold g, q. field. fold q. lra. }
  assert (Gq : Rabs (g / q) <= u * (1 + 2 * u) * lq).
  { assert (Dh : - dh = - ln (1 - q)).
    { unfold q. replace (1 - (1 - exp dh)) with (exp dh) by ring. now rewrite ln_exp. }
    assert (Sw : (1 - q) * - dh <= q * lq) by (rewrite Dh; apply swap_inequality; lra).
    assert (Tl : Rabs (exp dl - 1) <= - dh * (u * (1 + 2 * u))).
    { apply Rle_trans with (1 := exp_tail dl ltac:(lra)).
      rewrite (Rabs_left dh) in Hdl by lra.
      apply Rle_trans with ((u * - dh) * (1 + 2 * u)).
      - apply Rmult_le_compat; try apply Rabs_pos; try lra. pose proof (Rabs_pos dl). lra.
      - right. ring. }
    unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ q)) by (left; apply Rinv_0_lt_compat; lra).
    apply Rmult_le_reg_r with q; [exact qpos | ].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
    unfold g. rewrite Rabs_mult, (Rabs_pos_eq (1 - q)) by lra.
    apply Rle_trans with ((1 - q) * (- dh * (u * (1 + 2 * u)))); [apply Rmult_le_compat_l; lra | ].
    replace ((1 - q) * (- dh * (u * (1 + 2 * u)))) with (((1 - q) * - dh) * (u * (1 + 2 * u))) by ring.
    replace (u * (1 + 2 * u) * lq * q) with ((q * lq) * (u * (1 + 2 * u))) by ring.
    apply Rmult_le_compat_r; [apply Rmult_le_pos; lra | exact Sw]. }
  assert (Uu : 0 <= u * (1 + 2 * u)) by (apply Rmult_le_pos; lra).
  assert (Gb : Rabs (g / q) <= 746 * u * (1 + 2 * u)).
  { apply Rle_trans with (1 := Gq). replace (746 * u * (1 + 2 * u)) with (u * (1 + 2 * u) * 746) by ring.
    apply Rmult_le_compat_l; lra. }
  assert (G1 : Rabs (g / q) < / 1000) by lra.
  assert (Pos : 0 < 1 - g / q) by (apply Rabs_lt_inv in G1; lra).
  assert (EL : L = ln q + ln (1 - g / q)) by (unfold L, gap_log; rewrite Split; apply ln_mult; assumption).
  assert (Tail : Rabs (ln (1 - g / q)) <= ld_kappa * lq).
  { apply Rle_trans with (Rabs (g / q) / (1 - Rabs (g / q))).
    - apply abs_ln_near; [ | lra]. replace (1 - g / q - 1) with (- (g / q)) by ring. rewrite Rabs_Ropp. apply Rle_refl.
    - unfold ld_kappa. apply Rle_trans with ((u * (1 + 2 * u) * lq) / (1 - 746 * u * (1 + 2 * u))).
      + unfold Rdiv. apply Rmult_le_compat.
        * apply Rabs_pos.
        * left. apply Rinv_0_lt_compat. lra.
        * exact Gq.
        * apply Rinv_le; lra.
      + right. field. lra. }
  assert (Llow : (1 - ld_kappa) * lq <= Rabs L).
  { rewrite EL. apply Rabs_le_inv in Tail. rewrite Rabs_left1 by (unfold lq in *; nra). unfold lq in *. lra. }
  assert (Lup : Rabs L <= 1000).
  { rewrite EL. apply Rle_trans with (1 := Rabs_triang _ _).
    assert (ld_kappa * lq <= / 1000 * 745) by (apply Rmult_le_compat; lra).
    rewrite (Rabs_left1 (ln q)) by (unfold lq in lq2; lra). unfold lq in *. lra. }
  split; [ | exact Lup].
  (* ln q̂, then its rounding *)
  assert (E1 : Rabs (ln qh - ln q) <= ld_err_q).
  { rewrite <- ln_div by lra. apply abs_ln_near; [ | lra].
    replace (qh / q - 1) with ((qh - q) / q) by (field; lra).
    unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ q)) by (left; apply Rinv_0_lt_compat; lra).
    apply Rmult_le_reg_r with q; [exact qpos | ]. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. exact Qe. }
  assert (e0 : 0 <= ld_err_q) by (apply Rle_trans with (2 := E1); apply Rabs_pos).
  assert (Lnq : Rabs (ln qh) <= lq + ld_err_q).
  { replace (ln qh) with (ln q + (ln qh - ln q)) by ring. apply Rle_trans with (1 := Rabs_triang _ _).
    rewrite (Rabs_left1 (ln q)) by (unfold lq in lq2; lra). unfold lq. lra. }
  assert (Big : bpow radix2 (-1022) <= Rabs (ln qh)).
  { apply Rle_trans with (/ 2); [change (/ 2) with (bpow radix2 (-1)); apply bpow_le; lia | ].
    assert (ln qh <= ln (51 / 100)) by (apply ln_le; lra).
    assert (ln (51 / 100) <= - / 2) by interval.
    rewrite Rabs_left1 by lra. lra. }
  assert (Rn : Rabs (rndF (ln qh) - ln qh) <= u * Rabs (ln qh)).
  { pose proof (relative_error_N_FLT radix2 emin prec ltac:(unfold prec; lia) ne (ln qh) Big) as R.
    change (bpow radix2 (- prec + 1)) with (/ 4503599627370496) in R. unfold u, Reduce.u. lra. }
  assert (Total : Rabs (rndF (ln qh) - L) <= (u + ld_kappa) * lq + ld_err_q * (1 + u)).
  { replace (rndF (ln qh) - L) with ((rndF (ln qh) - ln qh) + ((ln qh - ln q) + - ln (1 - g / q))) by (rewrite EL; ring).
    apply Rle_trans with (1 := Rabs_triang _ _).
    apply Rle_trans with (u * (lq + ld_err_q) + (ld_err_q + ld_kappa * lq)).
    - apply Rplus_le_compat.
      + apply Rle_trans with (1 := Rn). apply Rmult_le_compat_l; lra.
      + apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra.
    - right. ring. }
  apply Rle_trans with (1 := Total). unfold ld_rho_a.
  set (aL := Rabs L) in *.
  assert (K1 : 0 < 1 - ld_kappa) by lra.
  assert (P1 : lq <= aL / (1 - ld_kappa)).
  { apply Rmult_le_reg_r with (1 - ld_kappa); [exact K1 | ]. replace (aL / (1 - ld_kappa) * (1 - ld_kappa)) with aL by (field; lra). lra. }
  assert (P2 : 1 <= aL / ((1 - ld_kappa) * ln 2)).
  { apply Rmult_le_reg_r with ((1 - ld_kappa) * ln 2); [apply Rmult_lt_0_compat; lra | ].
    replace (aL / ((1 - ld_kappa) * ln 2) * ((1 - ld_kappa) * ln 2)) with aL by (field; split; lra).
    rewrite Rmult_1_l. apply Rle_trans with (2 := Llow). apply Rmult_le_compat_l; lra. }
  replace (((u + ld_kappa) / (1 - ld_kappa) + ld_err_q * (1 + u) / ((1 - ld_kappa) * ln 2)) * aL)
    with ((u + ld_kappa) * (aL / (1 - ld_kappa)) + (ld_err_q * (1 + u)) * (aL / ((1 - ld_kappa) * ln 2))) by (field; split; lra).
  apply Rplus_le_compat.
  - apply Rmult_le_compat_l; [lra | exact P1].
  - rewrite <- (Rmult_1_r (ld_err_q * (1 + u))) at 1. apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | exact P2].
Qed.

(** * Region B: [L = ln(1 - w)] through [ln_1p(-ŵ)] *)

Definition ld_big_d : R := 746 * u.
Definition ld_eps_w : R :=
  (((1 + u) * (1 + u) - 1) * (1 + ld_big_d * (1 + u)) + ld_big_d * u + 2 * (ld_big_d * ld_big_d)) / (1 - ld_big_d).
Definition ld_w_max : R := exp (B ld_T * (1 - u)).
Definition ld_den : R := 1 - ld_w_max * (1 + ld_eps_w) - 3 * ld_t75.
Definition ld_big_h : R := ld_w_max / (- ln (1 - ld_w_max) * ld_den).
Definition ld_k_b : R := u * (1 + bpow radix2 (-123)) + bpow radix2 (-123).
Definition ld_rho_b : R := ld_k_b + (1 + ld_k_b) * (ld_eps_w * ld_big_h).

Lemma ld_T_ok : finite ld_T /\ B ld_T = -6243314768165359 / 2 ^ 53.
Proof.
  split.
  - exact (bits_finite 13827790571168217583 true 6243314768165359 (-53) eq_refl).
  - exact (bits_val 13827790571168217583 true 6243314768165359 53 eq_refl).
Qed.

Lemma b_constants :
  0 < ld_eps_w <= / 1000 /\ 49 / 100 <= ld_w_max <= 501 / 1000 /\ 49 / 100 <= ld_den /\
  0 < ld_big_h <= 2 /\ 0 < ld_k_b <= / 1000 /\ 0 <= ld_rho_b <= / 2 /\ (1 + u) * ld_rho_b <= 389 / 100 * u.
Proof.
  destruct ld_T_ok as [_ T].
  assert (T75 : 0 <= ld_t75 <= / 1000000).
  { split; [apply bpow_ge_0 | unfold ld_t75; interval]. }
  unfold ld_rho_b, ld_big_h, ld_den, ld_w_max, ld_k_b, ld_eps_w, ld_big_d. rewrite T. unfold u, Reduce.u.
  repeat split; interval with (i_prec 200).
Qed.

Lemma region_b dh dl eh v : F dh -> F eh -> dh <= B ld_T -> -746 < dh -> Rabs dl <= u * Rabs dh ->
  eh = rndF (exp dh) -> 0 < eh ->
  let wh := rndF (eh + rndF (eh * dl)) in
  let L := gap_log (dh + dl) in
  Rabs (v - ln (1 - wh)) <= / 2 ^ 123 * Rabs (ln (1 - wh)) ->
  0 <= wh <= 51 / 100 /\ Rabs L <= 1 /\
  exists eta, Rabs (rndF v - L) <= ld_rho_b * Rabs L + eta /\ 0 <= eta /\ (1 + u) * eta <= 5 * ld_t74.
Proof.
  intros Fd Fe Hd Hlow Hdl Eh ehpos wh L Hv.
  destruct small_constants as [[u0 u1] _].
  destruct b_constants as [[ew0 ew1] [[wm0 wm1] [dn [[h0 h1] [[kb0 kb1] _]]]]].
  destruct ld_T_ok as [_ TV].
  assert (T75 : 0 < ld_t75 <= / 1000000) by (split; [apply bpow_gt_0 | unfold ld_t75; interval]).
  assert (dneg : dh < 0) by (rewrite TV in Hd; lra).
  assert (D : Rabs dl <= ld_big_d).
  { apply Rle_trans with (1 := Hdl). unfold ld_big_d. rewrite Rabs_left by lra.
    rewrite Rmult_comm. apply Rmult_le_compat_r; lra. }
  assert (D1 : 0 <= ld_big_d <= / 1000) by (unfold ld_big_d, u, Reduce.u; lra).
  set (E := exp dh). assert (Epos : 0 < E) by apply exp_pos.
  set (w := exp (dh + dl)). assert (wpos : 0 < w) by apply exp_pos.
  assert (Ew : w = E * exp dl) by apply exp_plus.
  assert (wb : w <= ld_w_max).
  { unfold w, ld_w_max. assert (X : dh + dl <= B ld_T * (1 - u)).
    { assert (dl <= u * - dh).
      { rewrite (Rabs_left dh) in Hdl by lra. apply Rabs_le_inv in Hdl. lra. }
      assert (dh * (1 - u) <= B ld_T * (1 - u)) by (apply Rmult_le_compat_r; lra). lra. }
    destruct (Rle_lt_or_eq_dec _ _ X) as [K | K]; [left; apply exp_increasing; exact K | rewrite K; apply Rle_refl]. }
  (* the three rounded operations *)
  destruct (rnd_model E) as [e1 [n1 [He1 [Hn1 M1]]]]. unfold E in M1 at 1. rewrite <- Eh in M1. fold E in M1.
  destruct (rnd_model (eh * dl)) as [e2 [n2 [He2 [Hn2 M2]]]].
  set (p := rndF (eh * dl)) in *.
  assert (Fp : F p) by (apply generic_format_round; auto with typeclass_instances).
  pose proof (Reduce.plus_error_u eh p Fe Fp) as A3. fold wh in A3.
  assert (M3 : exists e3, Rabs e3 <= u /\ wh = (eh + p) * (1 + e3)).
  { destruct (Req_dec (eh + p) 0) as [Z | Nz].
    - exists 0. rewrite Rabs_R0. split; [lra | ]. unfold wh. rewrite Z, round_0 by auto with typeclass_instances. ring.
    - exists ((wh - (eh + p)) / (eh + p)). split; [ | field; exact Nz].
      unfold Rdiv. rewrite Rabs_mult, Rabs_Rinv by exact Nz.
      apply Rmult_le_reg_r with (Rabs (eh + p)); [apply Rabs_pos_lt; exact Nz | ].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (apply Rabs_no_R0; exact Nz). exact A3. }
  destruct M3 as [e3 [He3 M3]].
  assert (Pb : Rabs p <= eh).
  { apply abs_round_le_generic; auto with typeclass_instances.
    rewrite Rabs_mult, (Rabs_pos_eq eh) by lra. rewrite <- (Rmult_1_r eh) at 2. apply Rmult_le_compat_l; lra. }
  assert (wh0 : 0 <= wh).
  { unfold wh. apply round_ge_generic; auto with typeclass_instances; [apply generic_format_0 | ].
    apply Rabs_le_inv in Pb. lra. }
  (* ŵ against w *)
  set (r := exp dl - 1 - dl).
  assert (Rr : Rabs r <= 2 * (ld_big_d * ld_big_d)).
  { unfold r. apply Rle_trans with (1 := exp_near dl ltac:(lra)). apply Rmult_le_compat_l; [lra | ].
    replace (dl * dl) with (Rabs dl * Rabs dl) by (rewrite <- Rabs_mult; apply Rabs_pos_eq; nra).
    apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  assert (Ed : exp dl = 1 + dl + r) by (unfold r; ring).
  assert (Edl : 1 - ld_big_d <= exp dl) by (pose proof (exp_ineq1_le dl); apply Rabs_le_inv in D; lra).
  set (rel := (1 + e1) * (1 + e3) * (1 + dl * (1 + e2)) - exp dl).
  set (abs_ := (n1 * (1 + dl * (1 + e2)) + n2) * (1 + e3)).
  assert (Wd : wh - w = E * rel + abs_).
  { rewrite M3. unfold rel, abs_. rewrite M2, M1, Ew. ring. }
  assert (B12 : Rabs (1 + e2) <= 1 + u).
  { apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_R1. lra. }
  assert (Bde : Rabs (dl * (1 + e2)) <= ld_big_d * (1 + u)).
  { rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  assert (Bfac : Rabs (1 + dl * (1 + e2)) <= 1 + ld_big_d * (1 + u)).
  { apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_R1. lra. }
  assert (B13 : Rabs ((1 + e1) * (1 + e3) - 1) <= (1 + u) * (1 + u) - 1).
  { replace ((1 + e1) * (1 + e3) - 1) with (e1 + e3 + e1 * e3) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _).
    apply Rle_trans with ((u + u) + u * u).
    - apply Rplus_le_compat; [apply Rle_trans with (1 := Rabs_triang _ _); lra | ].
      rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption.
    - right. ring. }
  assert (Brel : Rabs rel <= ld_eps_w * exp dl).
  { assert (N : Rabs rel <= ((1 + u) * (1 + u) - 1) * (1 + ld_big_d * (1 + u)) + ld_big_d * u + 2 * (ld_big_d * ld_big_d)).
    { replace rel with (((1 + e1) * (1 + e3) - 1) * (1 + dl * (1 + e2)) + (dl * e2 + - r))
        by (unfold rel; rewrite Ed; ring).
      apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rplus_assoc. apply Rplus_le_compat.
      - rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption.
      - apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp, Rabs_mult.
        apply Rplus_le_compat; [apply Rmult_le_compat; try apply Rabs_pos; assumption | exact Rr]. }
    apply Rle_trans with (1 := N).
    apply Rle_trans with (ld_eps_w * (1 - ld_big_d)).
    - right. unfold ld_eps_w. field. lra.
    - apply Rmult_le_compat_l; lra. }
  assert (B3 : Rabs (1 + e3) <= 1 + u).
  { apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_R1. lra. }
  assert (Babs : Rabs abs_ <= 3 * ld_t75).
  { unfold abs_. rewrite Rabs_mult.
    apply Rle_trans with ((ld_t75 * (1 + ld_big_d * (1 + u)) + ld_t75) * (1 + u)).
    - apply Rmult_le_compat; try apply Rabs_pos; [ | exact B3].
      apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat; [ | exact Hn2].
      rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption.
    - assert (K : ((1 + ld_big_d * (1 + u)) + 1) * (1 + u) <= 3).
      { assert (ld_big_d * (1 + u) <= / 1000 * (1001 / 1000)) by (apply Rmult_le_compat; lra).
        assert ((1 + ld_big_d * (1 + u) + 1) * (1 + u) <= (2 + / 500) * (1001 / 1000)).
        { apply Rmult_le_compat; try lra. assert (0 <= ld_big_d * (1 + u)) by (apply Rmult_le_pos; lra). lra. }
        lra. }
      replace ((ld_t75 * (1 + ld_big_d * (1 + u)) + ld_t75) * (1 + u))
        with (ld_t75 * (((1 + ld_big_d * (1 + u)) + 1) * (1 + u))) by ring.
      rewrite (Rmult_comm 3). apply Rmult_le_compat_l; lra. }
  assert (Werr : Rabs (wh - w) <= ld_eps_w * w + 3 * ld_t75).
  { rewrite Wd. apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat; [ | exact Babs].
    rewrite Rabs_mult, (Rabs_pos_eq E) by lra. rewrite Ew.
    replace (ld_eps_w * (E * exp dl)) with (E * (ld_eps_w * exp dl)) by ring.
    apply Rmult_le_compat_l; lra. }
  set (dw := 1 - w * (1 + ld_eps_w) - 3 * ld_t75).
  assert (Dw : ld_den <= dw).
  { unfold ld_den, dw. assert (w * (1 + ld_eps_w) <= ld_w_max * (1 + ld_eps_w)) by (apply Rmult_le_compat_r; lra). lra. }
  assert (dwpos : 0 < dw) by lra.
  assert (whb : wh <= w * (1 + ld_eps_w) + 3 * ld_t75) by (apply Rabs_le_inv in Werr; lra).
  assert (wh51 : wh <= 51 / 100).
  { assert (w * (1 + ld_eps_w) <= 501 / 1000 * (1001 / 1000)) by (apply Rmult_le_compat; lra). lra. }
  split; [lra | ].
  assert (L1 : L = ln (1 - w)) by reflexivity.
  assert (w1 : w < 1) by lra.
  assert (Lneg : ln (1 - w) < 0) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (aL : Rabs L = - ln (1 - w)) by (rewrite L1; apply Rabs_left; exact Lneg).
  assert (Lb : Rabs L <= 1).
  { rewrite aL. assert (ln (1 - ld_w_max) <= ln (1 - w)) by (apply ln_le; lra).
    assert (-1 <= ln (1 - ld_w_max)).
    { assert (ln (499 / 1000) <= ln (1 - ld_w_max)) by (apply ln_le; lra).
      assert (-1 <= ln (499 / 1000)) by interval. lra. }
    lra. }
  split; [exact Lb | ].
  (* ln(1 - ŵ) against L *)
  set (delta := ld_eps_w * ld_big_h * Rabs L + 3 * ld_t75 / ld_den).
  assert (Prop_ : Rabs (ln (1 - wh) - L) <= delta).
  { assert (Frac : Rabs (ln (1 - wh) - L) <= (ld_eps_w * w + 3 * ld_t75) / dw).
    { rewrite L1, <- ln_div by lra.
      assert (lo : dw <= 1 - wh) by (unfold dw; lra).
      assert (lo2 : dw <= 1 - w).
      { unfold dw. assert (0 <= w * ld_eps_w) by (apply Rmult_le_pos; lra). lra. }
      assert (Two : forall x y, dw <= x -> dw <= y -> ln (x / y) <= Rabs (x - y) / dw).
      { intros x y Hx Hy. rewrite ln_div by lra. rewrite <- ln_div by lra.
        apply Rle_trans with (x / y - 1); [apply ln_upper; apply Rdiv_lt_0_compat; lra | ].
        replace (x / y - 1) with ((x - y) / y) by (field; lra).
        unfold Rdiv. apply Rle_trans with (Rabs (x - y) * / y).
        - apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | apply Rle_abs].
        - apply Rmult_le_compat_l; [apply Rabs_pos | apply Rinv_le; lra]. }
      assert (Abs : Rabs ((1 - wh) - (1 - w)) <= ld_eps_w * w + 3 * ld_t75).
      { replace ((1 - wh) - (1 - w)) with (- (wh - w)) by ring. rewrite Rabs_Ropp. exact Werr. }
      assert (Div : forall x, x <= Rabs ((1 - wh) - (1 - w)) / dw -> x <= (ld_eps_w * w + 3 * ld_t75) / dw).
      { intros x Hx. apply Rle_trans with (1 := Hx). unfold Rdiv.
        apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact dwpos | exact Abs]. }
      apply Rabs_le. split.
      - assert (K : ln ((1 - w) / (1 - wh)) <= (ld_eps_w * w + 3 * ld_t75) / dw).
        { apply Div. rewrite Rabs_minus_sym. apply Two; assumption. }
        rewrite ln_div in K by lra. rewrite ln_div by lra. lra.
      - apply Div. apply Two; assumption. }
    apply Rle_trans with (1 := Frac). unfold delta.
    replace ((ld_eps_w * w + 3 * ld_t75) / dw) with (ld_eps_w * (w / dw) + 3 * ld_t75 / dw) by (field; lra).
    apply Rplus_le_compat.
    - rewrite Rmult_assoc. apply Rmult_le_compat_l; [lra | ].
      (* w / dw <= H |L| *)
      set (x := - ln (1 - w)). set (X := - ln (1 - ld_w_max)).
      assert (xpos : 0 < x) by (unfold x; lra).
      assert (xX : x <= X) by (unfold x, X; assert (ln (1 - ld_w_max) <= ln (1 - w)) by (apply ln_le; lra); lra).
      assert (Xpos : 0 < X) by lra.
      assert (Ex : forall y, y < 1 -> exp (- ln (1 - y)) - 1 = y / (1 - y)).
      { intros y Hy. rewrite exp_Ropp, exp_ln by lra. field. lra. }
      pose proof (expm1_ratio x X (conj xpos xX)) as Ratio.
      unfold x, X in Ratio. rewrite !Ex in Ratio by lra. fold x X in Ratio.
      assert (R1 : w / (1 - w) <= (ld_w_max / (1 - ld_w_max)) / X * x).
      { apply Rmult_le_reg_r with (/ x); [apply Rinv_0_lt_compat; exact xpos | ].
        replace (ld_w_max / (1 - ld_w_max) / X * x * / x) with (ld_w_max / (1 - ld_w_max) / X) by (field; repeat split; lra).
        exact Ratio. }
      assert (R2 : (1 - w) / dw <= (1 - ld_w_max) / ld_den).
      { apply Rmult_le_reg_r with (dw * ld_den); [apply Rmult_lt_0_compat; lra | ].
        replace ((1 - w) / dw * (dw * ld_den)) with ((1 - w) * ld_den) by (field; lra).
        replace ((1 - ld_w_max) / ld_den * (dw * ld_den)) with ((1 - ld_w_max) * dw) by (field; lra).
        unfold dw, ld_den.
        assert (0 <= (ld_w_max - w) * (ld_eps_w + 3 * ld_t75)) by (apply Rmult_le_pos; lra). nra. }
      rewrite aL. fold x.
      replace (w / dw) with ((w / (1 - w)) * ((1 - w) / dw)) by (field; lra).
      apply Rle_trans with (((ld_w_max / (1 - ld_w_max)) / X * x) * ((1 - ld_w_max) / ld_den)).
      + apply Rmult_le_compat; [ | | exact R1 | exact R2].
        * apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
        * apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
      + right. unfold ld_big_h. fold X. field. repeat split; lra.
    - unfold Rdiv. apply Rmult_le_compat_l; [lra | apply Rinv_le; lra]. }
  set (eta := (1 + ld_k_b) * (3 * ld_t75 / ld_den) + ld_t75).
  exists eta.
  assert (Q0 : 0 <= 3 * ld_t75 / ld_den) by (apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]).
  split.
  - destruct (rnd_model v) as [e4 [n4 [He4 [Hn4 M4]]]].
    set (m := Rabs (ln (1 - wh))) in *.
    rewrite (pow2_neg 123) in *; change (- Z.of_nat 123)%Z with (-123)%Z in *.
    assert (B123 : 0 <= bpow radix2 (-123)) by apply bpow_ge_0.
    assert (Vb : Rabs v <= (1 + bpow radix2 (-123)) * m).
    { replace v with (ln (1 - wh) + (v - ln (1 - wh))) by ring. apply Rle_trans with (1 := Rabs_triang _ _).
      fold m. lra. }
    assert (Mb : m <= Rabs L + delta).
    { unfold m. replace (ln (1 - wh)) with (L + (ln (1 - wh) - L)) by ring.
      apply Rle_trans with (1 := Rabs_triang _ _). lra. }
    assert (Step : Rabs (rndF v - L) <= ld_k_b * m + ld_t75 + delta).
    { replace (rndF v - L) with ((v * e4 + n4) + ((v - ln (1 - wh)) + (ln (1 - wh) - L))) by (rewrite M4; ring).
      apply Rle_trans with (1 := Rabs_triang _ _).
      apply Rle_trans with ((u * ((1 + bpow radix2 (-123)) * m) + ld_t75) + (bpow radix2 (-123) * m + delta)).
      - apply Rplus_le_compat.
        + apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat; [ | exact Hn4].
          rewrite Rabs_mult, Rmult_comm. apply Rmult_le_compat; try apply Rabs_pos; assumption.
        + apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat; assumption.
      - right. unfold ld_k_b. ring. }
    apply Rle_trans with (1 := Step).
    apply Rle_trans with (ld_k_b * (Rabs L + delta) + ld_t75 + delta).
    + assert (ld_k_b * m <= ld_k_b * (Rabs L + delta)) by (apply Rmult_le_compat_l; lra). lra.
    + right. unfold ld_rho_b, eta, delta. ring.
  - split.
    + unfold eta. assert (0 <= (1 + ld_k_b) * (3 * ld_t75 / ld_den)) by (apply Rmult_le_pos; lra). lra.
    + assert (Q1 : 3 * ld_t75 / ld_den <= 7 * ld_t75).
      { apply Rmult_le_reg_r with ld_den; [lra | ]. replace (3 * ld_t75 / ld_den * ld_den) with (3 * ld_t75) by (field; lra).
        assert (7 * ld_t75 * (49 / 100) <= 7 * ld_t75 * ld_den) by (apply Rmult_le_compat_l; lra). lra. }
      assert (eta <= 9 * ld_t75).
      { unfold eta. assert ((1 + ld_k_b) * (3 * ld_t75 / ld_den) <= (1001 / 1000) * (7 * ld_t75)) by (apply Rmult_le_compat; lra). lra. }
      assert (0 <= eta).
      { unfold eta. assert (0 <= (1 + ld_k_b) * (3 * ld_t75 / ld_den)) by (apply Rmult_le_pos; lra). lra. }
      assert ((1 + u) * eta <= (1001 / 1000) * (9 * ld_t75)) by (apply Rmult_le_compat; lra).
      rewrite t74_75. lra.
Qed.

(** The reduction's tail is at most [u] times its leading word. *)
Lemma reduction_tail x y dh dl : F x -> F y -> dh = rndF (x - y) -> dh + dl = x - y ->
  Rabs dl <= u * Rabs dh.
Proof.
  intros Fx Fy Ed Es.
  assert (U0 : 0 <= u) by (apply Rlt_le, Reduce.u_pos).
  replace dl with (- (dh - (x - y))) by (clear - Es; lra). rewrite Rabs_Ropp.
  destruct (Rlt_or_le (Rabs (x - y)) (bpow radix2 (-1021))) as [Small | Normal].
  - assert (Exact : rndF (x - y) = x - y).
    { apply round_generic; auto with typeclass_instances. unfold Rminus.
      apply FLT_format_plus_small; auto with typeclass_instances; [apply generic_format_opp; exact Fy | ].
      change (x + - y) with (x - y). apply Rlt_le, Rlt_le_trans with (1 := Small). apply bpow_le. unfold emin, prec. lia. }
    rewrite Ed, Exact, Rminus_diag_eq, Rabs_R0 by reflexivity. apply Rmult_le_pos; [exact U0 | apply Rabs_pos].
  - assert (Big : bpow radix2 (-1021) <= Rabs dh).
    { rewrite Ed. apply abs_round_ge_generic; auto with typeclass_instances.
      apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
    apply Rle_trans with (/ 2 * ulp radix2 (FLT_exp emin prec) dh).
    + rewrite Ed. apply error_le_half_ulp_round; auto with typeclass_instances.
    + pose proof (ulp_FLT_le radix2 emin prec dh) as G.
      assert (K : bpow radix2 (emin + prec - 1) <= Rabs dh).
      { apply Rle_trans with (2 := Big). apply bpow_le. unfold emin, prec. lia. }
      specialize (G K). change (bpow radix2 (1 - prec)) with (/ 4503599627370496) in G.
      unfold u, Reduce.u. lra.
Qed.

(** * The public function *)

Lemma gap_underflow d : exp d <= 2 * ld_t74 -> d < 0 -> Rabs (gap_log d) <= 4 * ld_t74.
Proof.
  intros H N. unfold gap_log.
  assert (T : 0 < ld_t74 <= / 1000) by (split; [apply bpow_gt_0 | unfold ld_t74; interval]).
  apply Rle_trans with (2 * exp d); [apply small_gap_log; split; [apply exp_pos | lra] | lra].
Qed.

(** The shared last step: [RN(a + L̂)] against [a + L]. *)
Lemma finish a l L eta rho : finite a -> finite l -> Rabs (B a) <= bpow radix2 1020 ->
  0 <= rho <= / 2 -> (1 + u) * rho <= 389 / 100 * u -> 0 <= eta -> (1 + u) * eta <= 5 * ld_t74 ->
  Rabs L <= 1000 -> Rabs (B l - L) <= rho * Rabs L + eta ->
  finite (fadd a l) /\
  Rabs (B (fadd a l) - (B a + L)) <= u * Rabs (B a + L) + 389 / 100 * u * Rabs L + 5 * ld_t74.
Proof.
  intros Fa Fl Ha Hr Hrb He Heb HL Hl.
  destruct small_constants as [[u0 u1] _].
  assert (T : 0 < ld_t74 <= / 1000) by (split; [apply bpow_gt_0 | unfold ld_t74; interval]).
  assert (e6 : eta <= 1).
  { assert (eta <= (1 + u) * eta) by (rewrite <- (Rmult_1_l eta) at 1; apply Rmult_le_compat_r; lra). lra. }
  assert (Bl : Rabs (B l) <= 2000).
  { replace (B l) with (L + (B l - L)) by ring. apply Rle_trans with (1 := Rabs_triang _ _).
    assert (rho * Rabs L <= / 2 * 1000) by (apply Rmult_le_compat; try apply Rabs_pos; lra). lra. }
  assert (Room : 2000 <= bpow radix2 1020).
  { apply Rle_trans with (bpow radix2 11); [change (bpow radix2 11) with 2048; lra | apply bpow_le; lia]. }
  destruct (fadd_ok 2 1020 a l Fa Fl ltac:(lia) ltac:(lia)
    ltac:(change (2 ^ (1024 - 1020))%Z with 16%Z; lia) ltac:(lia)) as [Fs Es].
  { unfold bnd. apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  split; [exact Fs | ]. rewrite Es.
  pose proof (Reduce.plus_error_u (B a) (B l) (B_fmt a) (B_fmt l)) as A.
  replace (rndF (B a + B l) - (B a + L)) with ((rndF (B a + B l) - (B a + B l)) + (B l - L)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  assert (S : Rabs (B a + B l) <= Rabs (B a + L) + Rabs (B l - L)).
  { replace (B a + B l) with ((B a + L) + (B l - L)) by ring. apply Rabs_triang. }
  assert (uS : u * Rabs (B a + B l) <= u * (Rabs (B a + L) + Rabs (B l - L)))
    by (apply Rmult_le_compat_l; lra).
  assert (K : (1 + u) * Rabs (B l - L) <= 389 / 100 * u * Rabs L + 5 * ld_t74).
  { apply Rle_trans with ((1 + u) * (rho * Rabs L + eta)); [apply Rmult_le_compat_l; lra | ].
    replace ((1 + u) * (rho * Rabs L + eta)) with (((1 + u) * rho) * Rabs L + (1 + u) * eta) by ring.
    apply Rplus_le_compat; [apply Rmult_le_compat_r; [apply Rabs_pos | exact Hrb] | exact Heb]. }
  lra.
Qed.

Definition log_diff_bound (a y : f64) (b : R) : Prop :=
  Rabs (B y - target (B a) b)
    <= u * Rabs (target (B a) b) + 389 / 100 * u * Rabs (gap_log (b - B a)) + 5 * ld_t74.

(** Returning [a] when the dropped mass is below the underflow term. *)
Lemma drop_mass a b : finite a -> B b < B a -> Rabs (gap_log (B b - B a)) <= 4 * ld_t74 ->
  finite a /\ log_diff_bound a a (B b).
Proof.
  intros Fa Lt H. split; [exact Fa | ]. unfold log_diff_bound. rewrite target_split by exact Lt.
  replace (B a - (B a + gap_log (B b - B a))) with (- gap_log (B b - B a)) by ring. rewrite Rabs_Ropp.
  destruct small_constants as [[u0 u1] _].
  assert (T : 0 < ld_t74) by apply bpow_gt_0.
  assert (0 <= u * Rabs (B a + gap_log (B b - B a))) by (apply Rmult_le_pos; [lra | apply Rabs_pos]).
  assert (0 <= 389 / 100 * u * Rabs (gap_log (B b - B a))) by (apply Rmult_le_pos; [lra | apply Rabs_pos]).
  lra.
Qed.

(** Beyond [2^1020] the difference rounds far below every threshold, or
    overflows to [-∞]. *)
Lemma huge_difference a b : finite a -> finite b -> B b < B a ->
  bpow radix2 966 <= B a - B b ->
  let dh := fst (two_sum64 b (fneg a)) in
  (finite dh /\ B dh <= - bpow radix2 966) \/ dh = B754_infinity 53 1024 true.
Proof.
  intros Fa Fb Lt Gap dh.
  assert (Fn : finite (fneg a)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fa).
  assert (Vn : B (fneg a) = - B a) by (unfold fneg, b64_opp; apply B2R_Bopp).
  change dh with (fadd b (fneg a)). clear dh.
  pose proof (Bplus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE b (fneg a) Fb Fn) as C.
  change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp emin prec) in C. rewrite Vn in C.
  assert (R : round radix2 (FLT_exp emin prec) (round_mode mode_NE) (B b + - B a) <= - bpow radix2 966).
  { apply round_le_generic; auto with typeclass_instances.
    - apply generic_format_opp, generic_format_bpow. unfold FLT_exp, emin, prec. lia.
    - lra. }
  destruct (Rlt_bool _ _).
  - left. destruct C as [C1 [C2 _]]. split; [exact C2 | ]. unfold fadd, b64_plus. rewrite C1. exact R.
  - right. destruct C as [C1 C2].
    assert (Sb : Bsign 53 1024 b = true).
    { rewrite C2. unfold fneg, b64_opp. destruct (Bsign 53 1024 (Bopp 53 1024 _ a)) eqn:S; [reflexivity | exfalso].
      assert (Sbf : Bsign 53 1024 b = false) by (rewrite C2; exact S).
      assert (0 <= B b).
      { destruct b as [s0 | s0 | s0 pl H0 | s0 m0 e0 H0]; try discriminate Fb; simpl in Sbf; subst s0; [apply Rle_refl | ].
        apply F2R_ge_0. simpl. lia. }
      assert (B a <= 0).
      { assert (Sa : Bsign 53 1024 a = true).
        { unfold fneg, b64_opp in S. destruct a as [s0 | s0 | s0 pl H0 | s0 m0 e0 H0]; try discriminate Fa;
            simpl in S; destruct s0; try reflexivity; discriminate. }
        destruct a as [s0 | s0 | s0 pl H0 | s0 m0 e0 H0]; try discriminate Fa; simpl in Sa; subst s0; [apply Rle_refl | ].
        apply F2R_le_0. simpl. lia. }
      lra. }
    unfold fadd, b64_plus. rewrite Sb in C1. unfold binary_overflow in C1. cbn [overflow_to_inf] in C1.
    destruct (Bplus 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE b (fneg a)) as [ | s1 | | ]; try discriminate C1.
    injection C1 as ->. reflexivity.
Qed.

Theorem log_diff_exp_bounded a b : finite a -> finite b -> B b < B a ->
  let dh := fst (two_sum64 b (fneg a)) in
  (finite dh -> B c_x_zero < B dh <= B ld_T -> midpoint_far (exp (B dh)) (/ 2 ^ 113)) ->
  (finite dh -> B ld_T < B dh -> midpoint_far (Rabs (ln (- B (expm1_entry dh)))) (/ 2 ^ 118)) ->
  finite (log_diff_exp a b) /\ log_diff_bound a (log_diff_exp a b) (B b).
Proof.
  intros Fa Fb Lt dh0 FarExp FarLn.
  destruct small_constants as [[u0 u1] _].
  destruct ld_T_ok as [FT VT].
  assert (T : 0 < ld_t74 <= / 1000) by (split; [apply bpow_gt_0 | unfold ld_t74; interval]).
  (* past the screens *)
  assert (Entry : log_diff_exp a b =
    let '(dh, dl) := two_sum64 b (fneg a) in
    if flt ld_T dh then fadd a (ln_entry (fneg (expm1_entry dh)))
    else let eh := exp_entry dh in
      if lf_eq eh c_zero then a else fadd a (ln1p_entry (fneg (fadd eh (fmul eh dl))))).
  { unfold log_diff_exp. rewrite (finite_not_nan a Fa), (finite_not_nan b Fb).
    rewrite (proj2 (flt_false _ _ Fa Fb) ltac:(lra)).
    destruct (lf_eq a b) eqn:E1; [apply lf_eq_ok in E1; try assumption; lra | ].
    destruct (lf_eq b lf_neg_inf) eqn:E2.
    { exfalso. destruct b as [s0 | s0 | s0 pl H0 | s0 m0 e0 H0]; try discriminate Fb; try destruct s0; discriminate E2. }
    destruct (lf_eq a ld_inf) eqn:E3; [exfalso | reflexivity].
    apply (finite_not_infinity a ld_inf Fa eq_refl E3 eq_refl). }
  rewrite Entry. clear Entry.
  assert (Czero : finite c_zero /\ B c_zero = 0) by (split; [exact c_zero_finite | exact c_zero_val]).
  assert (Zlow : B c_x_zero < -700).
  { rewrite c_x_zero_val. interval. }
  destruct (Rle_or_lt (Rabs (B a)) (bpow radix2 1020)) as [Ha | Ha];
    [destruct (Rle_or_lt (Rabs (B b)) (bpow radix2 1020)) as [Hb | Hb] | ].
  2, 3: assert (Gap : bpow radix2 966 <= B a - B b);
    [ rewrite <- (Rabs_pos_eq (B a - B b)) by lra;
      first [ rewrite Rabs_minus_sym; apply huge_gap; [apply B_fmt | apply B_fmt | assumption | lra]
            | apply huge_gap; [apply B_fmt | apply B_fmt | assumption | lra] ]
    | pose proof (huge_difference a b Fa Fb Lt Gap) as Huge; cbv zeta in Huge;
      unfold dh0 in *; destruct (two_sum64 b (fneg a)) as [dh dl]; cbn [fst] in *;
      assert (B966 : 800 <= bpow radix2 966)
        by (apply Rle_trans with (bpow radix2 10); [change (bpow radix2 10) with 1024; lra | apply bpow_le; lia]);
      assert (Zero : flt ld_T dh = false /\ lf_eq (exp_entry dh) c_zero = true);
      [ destruct Huge as [[Fd Vd] | Inf];
        [ split;
          [ apply (proj2 (flt_false _ _ FT Fd)); rewrite VT; lra
          | assert (Below : B dh < B c_x_overflow) by (rewrite c_x_overflow_val; assert (0 < 6243314768165360 / 2 ^ 43) by interval; lra);
            assert (Cz : B dh <= B c_x_zero) by (rewrite c_x_zero_val; assert (-800 <= -6554261109157970 / 2 ^ 43) by interval; lra);
            destruct (exp_entry_finite dh Fd ltac:(intros [K _]; lra)) as [_ V]; destruct (V Below) as [Fe Ve];
            apply (proj2 (lf_eq_ok _ _ Fe (proj1 Czero))); rewrite Ve, (proj2 Czero);
            apply rnd_near_tiny; [apply generic_format_0 | rewrite Rabs_R0; unfold ld_t75; interval with (i_prec 100) | ];
            rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos);
            apply Rle_lt_trans with (exp (-800));
              [ destruct (Req_dec (B dh) (-800)) as [K | K]; [rewrite K; apply Rle_refl | left; apply exp_increasing; lra]
              | unfold ld_t75; interval with (i_prec 100) ] ]
        | subst dh; split; vm_compute; reflexivity ]
      | destruct Zero as [Z1 Z2]; cbv zeta; rewrite Z1, Z2; apply drop_mass; try assumption;
        apply gap_underflow; [ | lra];
        apply Rle_trans with (exp (-1100));
        [ destruct (Req_dec (B b - B a) (-1100)) as [K | K]; [rewrite K; apply Rle_refl | left; apply exp_increasing];
          assert (1200 <= bpow radix2 966)
            by (apply Rle_trans with (bpow radix2 11); [change (bpow radix2 11) with 2048; lra | apply bpow_le; lia]); lra
        | unfold ld_t74; interval with (i_prec 100) ] ] ].
  (* moderate operands: the reduction is exact *)
  pose proof (reduction_exact a b Fa Fb Ha Hb) as R. unfold dh0 in *.
  destruct (two_sum64 b (fneg a)) as [dh dl]. cbn [fst] in *. destruct R as [Fd [Fl [Ed Es]]].
  set (d := B b - B a) in *.
  assert (dneg : d < 0) by (unfold d; lra).
  assert (Fdiff : F d \/ True) by (right; exact I).
  assert (dsize : ld_t74 <= - d).
  { assert (Gd : generic_format radix2 (FIX_exp emin) d).
    { unfold d, Rminus.
      pose proof (fix_of (B b) (B_fmt b)) as Gb. pose proof (fix_of _ (generic_format_opp _ _ _ (B_fmt a))) as Ga.
      rewrite Gb, Ga. unfold F2R. cbn [Fnum Fexp]. unfold cexp, FIX_exp.
      rewrite <- Rmult_plus_distr_r, <- plus_IZR.
      match goal with |- generic_format _ _ (IZR ?k * bpow radix2 emin) =>
        change (IZR k * bpow radix2 emin) with (F2R (Float radix2 k emin)) end.
      apply generic_format_F2R. intros _. unfold cexp, FIX_exp. cbn [Fexp]. lia. }
    rewrite <- (Rabs_left d) by exact dneg.
    apply (generic_format_ge_bpow radix2 (FIX_exp emin)).
    - intros e. unfold FIX_exp, emin. lia.
    - apply Rabs_pos_lt. lra.
    - apply generic_format_abs. exact Gd. }
  assert (dhneg : B dh < 0).
  { rewrite Ed. apply Rle_lt_trans with (- ld_t74); [ | lra].
    apply round_le_generic; auto with typeclass_instances; [ | lra].
    apply generic_format_opp, generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
  assert (Tail : Rabs (B dl) <= u * Rabs (B dh))
    by (apply (reduction_tail (B b) (B a) (B dh) (B dl) (B_fmt b) (B_fmt a) Ed Es)).
  assert (Sum : B dh + B dl = d) by exact Es.
  cbv zeta. destruct (flt ld_T dh) eqn:Reg.
  - (* region A *)
    apply (flt_true _ _ FT Fd) in Reg.
    assert (TL : - (7 / 10) < B ld_T) by (rewrite VT; interval).
    assert (Half : exp (B dh) > / 2).
    { apply Rlt_trans with (exp (B ld_T)); [ | apply exp_increasing; exact Reg].
      rewrite VT. interval with (i_prec 100). }
    assert (Below : B dh < B em_overflow).
    { destruct (Rlt_or_le (B dh) (B em_overflow)) as [K | K]; [exact K | exfalso].
      destruct (proj1 (expm1_entry_finite dh Fd) K) as [_ Over].
      assert (exp (B dh) < 1) by (rewrite <- exp_0; apply exp_increasing; exact dhneg).
      pose proof (bpow_gt_0 radix2 1024). lra. }
    destruct (proj2 (expm1_entry_finite dh Fd) Below) as [Fm [z [Vm Hz]]].
    destruct (region_a (B dh) (B dl) z (B_fmt dh) ltac:(lra) Half Tail Hz) as [Qh [Err Lb]].
    rewrite Sum in Err, Lb. rewrite <- Vm in Qh, Err.
    set (m := expm1_entry dh) in *.
    assert (Fn : finite (fneg m)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fm).
    assert (Vn : B (fneg m) = - B m) by (unfold fneg, b64_opp; apply B2R_Bopp).
    destruct (ln_entry_regular (fneg m) Fn ltac:(rewrite Vn; lra) ltac:(rewrite Vn; lra)) as [Fln Vln].
    { rewrite Vn. apply FarLn; assumption. }
    rewrite Vn in Vln.
    destruct rho_a_bound as [Ra Rab].
    destruct (finish a (ln_entry (fneg m)) (gap_log d) 0 ld_rho_a Fa Fln Ha Ra Rab (Rle_refl 0)
      ltac:(rewrite Rmult_0_r; lra) Lb ltac:(rewrite Vln, Rplus_0_r; exact Err)) as [Fy Bd].
    split; [exact Fy | ]. unfold log_diff_bound. rewrite target_split by exact Lt. exact Bd.
  - (* region B *)
    apply (flt_false _ _ FT Fd) in Reg.
    assert (Below : B dh < B c_x_overflow).
    { rewrite c_x_overflow_val. assert (0 < 6243314768165360 / 2 ^ 43) by interval. lra. }
    destruct (exp_entry_finite dh Fd) as [_ V].
    { intros [K _]. split.
      - intros _. apply FarExp; [exact Fd | split; assumption].
      - intros [_ S]. exfalso. rewrite Rabs_left in S by lra. rewrite VT in Reg.
        assert (/ 2 ^ 30 <= 6243314768165359 / 2 ^ 53) by interval. lra. }
    destruct (V Below) as [Fe Ve]. set (eh := exp_entry dh) in *.
    destruct (lf_eq eh c_zero) eqn:Z.
    + apply (lf_eq_ok _ _ Fe (proj1 Czero)) in Z. rewrite (proj2 Czero) in Z.
      assert (E74 : exp (B dh) < ld_t74).
      { destruct (Rlt_or_le (exp (B dh)) ld_t74) as [K | K]; [exact K | exfalso].
        assert (ld_t74 <= B eh).
        { rewrite Ve. apply round_ge_generic; auto with typeclass_instances.
          apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
        lra. }
      assert (Dlow : B dh < -744).
      { destruct (Rlt_or_le (B dh) (-744)) as [K | K]; [exact K | exfalso].
        assert (exp (-744) <= exp (B dh)).
        { destruct (Req_dec (B dh) (-744)) as [Q | Q]; [rewrite Q; apply Rle_refl | left; apply exp_increasing; lra]. }
        assert (ld_t74 < exp (-744)) by (unfold ld_t74; interval with (i_prec 100)). lra. }
      apply drop_mass; try assumption. fold d. apply gap_underflow; [ | exact dneg].
      (* d <= dh (1 - u), and dh < ln(2^-1074) *)
      assert (Ld : B dh < -1074 * ln 2).
      { rewrite <- (ln_exp (B dh)). replace (-1074 * ln 2) with (ln ld_t74).
        - apply ln_increasing; [apply exp_pos | exact E74].
        - unfold ld_t74. rewrite bpow_exp, ln_exp. reflexivity. }
      assert (Du : d <= -1074 * ln 2 * (1 - u)).
      { assert (d <= B dh * (1 - u)).
        { rewrite (Rabs_left (B dh)) in Tail by exact dhneg. apply Rabs_le_inv in Tail. lra. }
        assert (B dh * (1 - u) <= -1074 * ln 2 * (1 - u)) by (apply Rmult_le_compat_r; lra). lra. }
      apply Rle_trans with (exp (-1074 * ln 2 * (1 - u))).
      * destruct (Rle_lt_or_eq_dec _ _ Du) as [K | K]; [left; apply exp_increasing; exact K | rewrite K; apply Rle_refl].
      * unfold ld_t74, u, Reduce.u. interval with (i_prec 200).
    + assert (Ne : B eh <> 0).
      { intros K. assert (lf_eq eh c_zero = true) by (apply (lf_eq_ok _ _ Fe (proj1 Czero)); rewrite (proj2 Czero); exact K).
        congruence. }
      assert (ehpos : 0 < B eh).
      { assert (0 <= B eh).
        { rewrite Ve. apply round_ge_generic; auto with typeclass_instances; [apply generic_format_0 | left; apply exp_pos]. }
        lra. }
      assert (Dlow : -746 < B dh).
      { destruct (Rlt_or_le (-746) (B dh)) as [K | K]; [exact K | exfalso]. apply Ne. rewrite Ve.
        apply rnd_near_tiny; [apply generic_format_0 | rewrite Rabs_R0; unfold ld_t75; interval with (i_prec 100) | ].
        rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos).
        apply Rle_lt_trans with (exp (-746)).
        - destruct (Req_dec (B dh) (-746)) as [Q | Q]; [rewrite Q; apply Rle_refl | left; apply exp_increasing; lra].
        - unfold ld_t75. interval with (i_prec 100). }
      assert (ehb : B eh <= 1).
      { rewrite Ve. apply round_le_generic; auto with typeclass_instances.
        - change 1 with (bpow radix2 0). apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
        - rewrite <- exp_0. left. apply exp_increasing. exact dhneg. }
      assert (dlb : Rabs (B dl) <= 1).
      { apply Rle_trans with (1 := Tail). rewrite (Rabs_left (B dh)) by exact dhneg.
        apply Rle_trans with (/ 1000 * 746); [apply Rmult_le_compat; lra | lra]. }
      assert (One : forall v, Rabs v <= 1 -> bnd 1 0 v).
      { intros v Hv. unfold bnd. change (bpow radix2 0) with 1. lra. }
      assert (Peh : Rabs (B eh) <= 1) by (rewrite Rabs_pos_eq; lra).
      assert (Pm : Rabs (B eh * B dl) <= 1).
      { rewrite Rabs_mult. rewrite <- (Rmult_1_r 1). apply Rmult_le_compat; try apply Rabs_pos; assumption. }
      destruct (fmul_ok 1 0 eh dl Fe Fl ltac:(lia) ltac:(lia) ltac:(change (2 ^ (1024 - 0))%Z with (2 ^ 1024)%Z;
        apply (Z.pow_gt_1 2 1024); lia) ltac:(lia) (One _ Pm)) as [Fp Vp].
      assert (Pp : Rabs (B (fmul eh dl)) <= 1).
      { rewrite Vp. apply abs_round_le_generic; auto with typeclass_instances.
        change 1 with (bpow radix2 0). apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
      destruct (fadd_ok 2 0 eh (fmul eh dl) Fe Fp ltac:(lia) ltac:(lia) ltac:(change (2 ^ (1024 - 0))%Z with (2 ^ 1024)%Z;
        apply (Z.pow_gt_1 2 1024) || idtac; reflexivity) ltac:(lia)) as [Fw Vw].
      { unfold bnd. change (bpow radix2 0) with 1. apply Rle_trans with (1 := Rabs_triang _ _). lra. }
      set (w := fadd eh (fmul eh dl)) in *. rewrite Vp in Vw.
      assert (Fn : finite (fneg w)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fw).
      assert (Vn : B (fneg w) = - B w) by (unfold fneg, b64_opp; apply B2R_Bopp).
      assert (Dom : -1 < B (fneg w)).
      { destruct (region_b (B dh) (B dl) (B eh) (ln (1 - B w)) (B_fmt dh) (B_fmt eh) Reg Dlow Tail Ve ehpos) as [W _].
        - rewrite <- Vw. rewrite Rminus_diag_eq, Rabs_R0 by reflexivity.
          apply Rmult_le_pos; [left; apply Rinv_0_lt_compat; apply pow_lt; lra | apply Rabs_pos].
        - rewrite <- Vw in W. rewrite Vn. lra. }
      destruct (ln1p_entry_regular (fneg w) Fn Dom) as [Fln [v [Vv Hv]]].
      rewrite Vn in Hv. replace (1 + - B w) with (1 - B w) in Hv by ring.
      destruct (region_b (B dh) (B dl) (B eh) v (B_fmt dh) (B_fmt eh) Reg Dlow Tail Ve ehpos) as [_ [Lb [eta [Err [e0 eb]]]]].
      * rewrite <- Vw. exact Hv.
      * rewrite Sum in Lb, Err. rewrite <- Vv in Err.
        destruct b_constants as [_ [_ [_ [_ [_ [Rb Rbb]]]]]].
        destruct (finish a (ln1p_entry (fneg w)) (gap_log d) eta ld_rho_b Fa Fln Ha Rb Rbb e0 eb
          ltac:(lra) Err) as [Fy Bd].
        split; [exact Fy | ]. unfold log_diff_bound. rewrite target_split by exact Lt. exact Bd.
Qed.
