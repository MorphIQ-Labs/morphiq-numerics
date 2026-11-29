(** [log_norm_pdf] (crates/morphiq-numerics/src/log_norm_pdf/mod.rs),
    transcribed operation for operation on binary64, and its contract
    (docs/log_norm_pdf.md): correctly rounded outside the middle regime,
    within [(1/2 + 2^-50)] ulp inside it, and correctly rounded there wherever
    the rounding test of [exp.md] §8.3 decides. *)

From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core Relative IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul
  IEEE64Eft Encodings RoundingGaps RoundingCore RoundingTest.
Require Import StageGappa NormalConstants.

Open Scope R_scope.

Local Instance prec_53 : Prec_gt_0 53 := eq_refl.

Lemma rnd_rel_f x : bpow radix2 (-1022) <= Rabs x -> Rabs (rndF x - x) <= bpow radix2 (-53) * Rabs x.
Proof. intros H. exact (rnd_rel x H). Qed.

(** * The transcription *)

(** [2^e], a normal power of two, by its encoding. *)
Definition two_to (e : Z) : f64 := b64_of_bits (join_bits 52 11 false 0 (e + 1023)).

Definition C_HI : f64 := normal_ln_sqrt_2pi_hi.
Definition C_LO : f64 := normal_ln_sqrt_2pi_lo.

Definition neg_infinity : f64 := B754_infinity 53 1024 true.

Definition lt64 (x y : f64) : bool :=
  match Bcompare 53 1024 x y with Some Lt => true | _ => false end.
Definition le64 (x y : f64) : bool :=
  match Bcompare 53 1024 x y with Some Lt => true | Some Eq => true | _ => false end.
Definition ge64 (x y : f64) : bool :=
  match Bcompare 53 1024 x y with Some Gt => true | Some Eq => true | _ => false end.
Definition eq64 (x y : f64) : bool :=
  match Bcompare 53 1024 x y with Some Eq => true | _ => false end.

(** §3's double-word [Z = a²/2 + C]. *)
Definition middle_z (a : f64) : f64 * f64 :=
  let '(ph, pl) := two_prod64 a (fmul a (two_to (-1))) in
  let '(ch, cl) := two_sum64 C_HI C_LO in
  add64 ph pl ch cl.

(** §4's scaled result [r]. *)
Definition large_r (a : f64) : f64 :=
  let s := fmul a (two_to (-16)) in
  let '(h, l) := two_prod64 s (fmul s (two_to (-1))) in
  if eq64 l (fmul (ulp_f h) (two_to (-1))) then fadd h (ulp_f h) else h.

Definition log_norm_pdf (x : f64) : f64 :=
  match x with
  | B754_nan _ _ _ => x
  | _ =>
    let a := b64_abs x in
    if lt64 a (two_to (-27)) then fneg C_HI
    else if ge64 a (two_to 513) then neg_infinity
    else if le64 a (two_to 500) then fneg (fst (middle_z a))
    else fneg (fmul (large_r a) (two_to 32))
  end.

(** * The target *)

Definition Cst : R := ln (2 * PI) / 2.

(** [-ln φ(x)]. *)
Definition neg_log_density (x : R) : R := x * x / 2 + Cst.

Lemma log_density x : ln (exp (- (x * x) / 2) / sqrt (2 * PI)) = - neg_log_density x.
Proof.
  assert (P : 0 < 2 * PI) by (pose proof PI_RGT_0; lra).
  assert (Q : 0 < sqrt (2 * PI)) by (apply sqrt_lt_R0; exact P).
  unfold Rdiv at 1. rewrite ln_mult, ln_exp, ln_Rinv by (try apply exp_pos; try apply Rinv_0_lt_compat; exact Q).
  assert (H : ln (sqrt (2 * PI)) = Cst).
  { unfold Cst. assert (E : ln (2 * PI) = ln (sqrt (2 * PI)) + ln (sqrt (2 * PI))).
    { rewrite <- ln_mult by exact Q. f_equal. symmetry. apply sqrt_sqrt. lra. }
    lra. }
  rewrite H. unfold neg_log_density. lra.
Qed.

(** * The constants *)

Lemma two_to_ok e : (-1022 <= e <= 1023)%Z -> finite (two_to e) /\ B (two_to e) = bpow radix2 e.
Proof.
  intros He. destruct (join_val 0 (e + 1023) ltac:(lia) ltac:(lia)) as [F E].
  split; [exact F | ]. unfold two_to. rewrite E.
  replace (IZR (0 + 2 ^ 52)) with (bpow radix2 52) by reflexivity.
  rewrite <- bpow_plus. f_equal. ring.
Qed.

Lemma hi_val : finite C_HI /\ B C_HI = 8277062471433909 / 2 ^ 53.
Proof. exact normal_ln_sqrt_2pi_hi_ok. Qed.

Lemma lo_val : finite C_LO /\ B C_LO = -6292892054189535 / 2 ^ 107.
Proof. exact normal_ln_sqrt_2pi_lo_ok. Qed.

(** [generators/log_norm_pdf_constants.py]'s truncation. *)
Theorem constant_truncation : Rabs (B C_HI + B C_LO - Cst) <= bpow radix2 (-109) * Cst.
Proof.
  destruct hi_val as [_ H], lo_val as [_ L]. rewrite H, L. unfold Cst. bpow_num.
  apply Rabs_le. split; interval with (i_prec 200).
Qed.

Lemma C_range : 0.9 <= Cst <= 0.92.
Proof. unfold Cst. split; interval with (i_prec 60). Qed.

(** [C] lies inside [C_HI]'s rounding interval, with [2^-55] to spare above. *)
Lemma C_below : Cst + bpow radix2 (-55) < B C_HI + bpow radix2 (-54).
Proof. destruct hi_val as [_ H]. rewrite H. unfold Cst. bpow_num. interval with (i_prec 200). Qed.

Lemma C_above : B C_HI - bpow radix2 (-54) < Cst.
Proof. destruct hi_val as [_ H]. rewrite H. unfold Cst. bpow_num. interval with (i_prec 200). Qed.

Lemma C_HI_range : 0.9 <= B C_HI <= 0.92.
Proof. destruct hi_val as [_ H]. rewrite H. split; lra. Qed.

Lemma C_HI_fmt : F64 (B C_HI).
Proof. apply generic_format_B2R. Qed.

Lemma C_HI_ulp : ulp radix2 fexp64 (B C_HI) = bpow radix2 (-53).
Proof.
  pose proof C_HI_range as R. rewrite ulp_neq_0 by lra. unfold cexp.
  rewrite (mag_unique_pos radix2 (B C_HI) 0).
  - reflexivity.
  - change (bpow radix2 (0 - 1)) with (/ 2). change (bpow radix2 0) with 1. lra.
Qed.

Lemma C_HI_succ : succ radix2 fexp64 (B C_HI) = B C_HI + bpow radix2 (-53).
Proof. pose proof C_HI_range. rewrite succ_eq_pos by lra. now rewrite C_HI_ulp. Qed.

Lemma C_HI_pred : pred radix2 fexp64 (B C_HI) = B C_HI - bpow radix2 (-53).
Proof.
  pose proof C_HI_range as R. rewrite pred_eq_pos by lra. unfold pred_pos.
  rewrite (mag_unique_pos radix2 (B C_HI) 0)
    by (change (bpow radix2 (0 - 1)) with (/ 2); change (bpow radix2 0) with 1; lra).
  rewrite Req_bool_false by (change (bpow radix2 (0 - 1)) with (/ 2); lra).
  now rewrite C_HI_ulp.
Qed.

Lemma half_step : bpow radix2 (-53) = 2 * bpow radix2 (-54).
Proof. change 2 with (bpow radix2 1). rewrite <- bpow_plus. reflexivity. Qed.

(** Anything strictly inside [C_HI]'s rounding interval rounds to it. *)
Lemma round_to_C_HI v :
  B C_HI - bpow radix2 (-54) < v < B C_HI + bpow radix2 (-54) -> rndF v = B C_HI.
Proof.
  intros [L U]. change (rndF v) with (RNE v). apply Rle_antisym.
  - apply round_N_le_midp; auto with typeclass_instances; [apply C_HI_fmt | ].
    rewrite C_HI_succ, half_step. lra.
  - apply round_N_ge_midp; auto with typeclass_instances; [apply C_HI_fmt | ].
    rewrite C_HI_pred, half_step. lra.
Qed.

(** * Comparisons *)

Lemma compare_val x y : finite x -> finite y -> Bcompare 53 1024 x y = Some (Rcompare (B x) (B y)).
Proof. intros Fx Fy. exact (Bcompare_correct 53 1024 x y Fx Fy). Qed.

Lemma lt64_val x y : finite x -> finite y -> lt64 x y = Rlt_bool (B x) (B y).
Proof. intros Fx Fy. unfold lt64, Rlt_bool. rewrite compare_val by assumption. now destruct Rcompare. Qed.

Lemma le64_val x y : finite x -> finite y -> le64 x y = Rle_bool (B x) (B y).
Proof. intros Fx Fy. unfold le64, Rle_bool. rewrite compare_val by assumption. now destruct Rcompare. Qed.

Lemma ge64_val x y : finite x -> finite y -> ge64 x y = Rle_bool (B y) (B x).
Proof.
  intros Fx Fy. unfold ge64, Rle_bool. rewrite compare_val by assumption. rewrite (Rcompare_sym (B y)).
  now destruct Rcompare.
Qed.

Lemma eq64_val x y : finite x -> finite y -> eq64 x y = Req_bool (B x) (B y).
Proof. intros Fx Fy. unfold eq64, Req_bool. rewrite compare_val by assumption. now destruct Rcompare. Qed.

(** * Formats *)

(** A binary64 value at least [2^e] is a multiple of [2^(e - 52)]. *)
Lemma grid_of v e : F64 v -> bpow radix2 e <= Rabs v -> exists M : Z, v = IZR M * bpow radix2 (e - 52).
Proof.
  intros Fv Hv.
  assert (Hm : (e + 1 <= mag radix2 v)%Z) by (apply mag_ge_bpow; replace (e + 1 - 1)%Z with e by ring; exact Hv).
  set (c := cexp radix2 fexp64 v).
  assert (Hc : (e - 52 <= c)%Z) by (unfold c, cexp, FLT_exp; lia).
  exists (Ztrunc (scaled_mantissa radix2 fexp64 v) * 2 ^ (c - (e - 52)))%Z.
  rewrite Fv at 1. unfold F2R. cbn [Fnum Fexp]. fold c.
  rewrite mult_IZR. change (2 ^ (c - (e - 52)))%Z with (radix2 ^ (c - (e - 52)))%Z.
  rewrite IZR_Zpower by lia. rewrite Rmult_assoc, <- bpow_plus. do 2 f_equal. ring.
Qed.

(** Scaling by a power of two keeps a value in the format while its lowest bit
    stays at or above [2^-1074]. *)
Lemma fmt_scale v e k : F64 v -> bpow radix2 e <= Rabs v -> (-1074 <= e - 52 + k)%Z -> F64 (v * bpow radix2 k).
Proof.
  intros Fv Hv Hk.
  assert (Hm : (e + 1 <= mag radix2 v)%Z) by (apply mag_ge_bpow; replace (e + 1 - 1)%Z with e by ring; exact Hv).
  set (c := cexp radix2 fexp64 v).
  assert (Hc : (e - 52 <= c)%Z) by (unfold c, cexp, FLT_exp; lia).
  set (M := Ztrunc (scaled_mantissa radix2 fexp64 v)).
  assert (EM : v = IZR M * bpow radix2 c) by exact Fv.
  assert (Nz : v <> 0).
  { intros E. rewrite E, Rabs_R0 in Hv. pose proof (bpow_gt_0 radix2 e). lra. }
  apply generic_format_FLT. apply (FLT_spec radix2 (-1074) 53 _ (Float radix2 M (c + k))).
  - unfold F2R. cbn [Fnum Fexp]. rewrite bpow_plus, <- Rmult_assoc, <- EM. reflexivity.
  - cbn [Fnum]. apply lt_IZR. rewrite abs_IZR.
    apply Rmult_lt_reg_r with (bpow radix2 c); [apply bpow_gt_0 | ].
    replace (Rabs (IZR M) * bpow radix2 c) with (Rabs v)
      by (rewrite EM, Rabs_mult, (Rabs_pos_eq (bpow radix2 c)) by apply bpow_ge_0; reflexivity).
    replace (IZR (radix2 ^ 53)) with (bpow radix2 53) by reflexivity. rewrite <- bpow_plus.
    apply Rlt_le_trans with (1 := bpow_mag_gt radix2 v). apply bpow_le. unfold c, cexp, FLT_exp. lia.
  - cbn [Fexp]. lia.
Qed.

(** [fmul] by a power of two, exact while in range. *)
Lemma mul_pow2 x e k : finite x -> bpow radix2 e <= Rabs (B x) -> (-1074 <= e - 52 + k)%Z ->
  (-1022 <= k <= 1023)%Z -> Rabs (B x * bpow radix2 k) < bpow radix2 1024 ->
  finite (fmul x (two_to k)) /\ B (fmul x (two_to k)) = B x * bpow radix2 k.
Proof.
  intros Fx Hx Hk Rk Hlt. destruct (two_to_ok k Rk) as [Fk Ek].
  destruct (fmul_exact x (two_to k) Fx Fk) as [F E].
  - rewrite Ek. apply (fmt_scale (B x) e k); [apply generic_format_B2R | exact Hx | exact Hk].
  - rewrite Ek. exact Hlt.
  - split; [exact F | ]. now rewrite E, Ek.
Qed.

(** * Regime S *)

Theorem small_correct x : Rabs x < bpow radix2 (-27) -> rndF (neg_log_density x) = B C_HI.
Proof.
  intros H.
  assert (Q : x * x < bpow radix2 (-54)).
  { replace (x * x) with (Rabs x * Rabs x) by (rewrite <- Rabs_mult; apply Rabs_pos_eq; nra).
    replace (-54)%Z with (-27 + -27)%Z by reflexivity. rewrite bpow_plus.
    apply Rmult_le_0_lt_compat; try apply Rabs_pos; exact H. }
  assert (H55 : bpow radix2 (-54) = 2 * bpow radix2 (-55))
    by (change 2 with (bpow radix2 1); rewrite <- bpow_plus; reflexivity).
  apply round_to_C_HI. pose proof C_above. pose proof C_below. unfold neg_log_density.
  assert (0 <= x * x) by nra. split; lra.
Qed.

(** * Regime M *)

Lemma p2 e : bpow radix2 (e + 1) = 2 * bpow radix2 e.
Proof. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. Qed.

(** A representable [y] bounds the rounding of anything it bounds. *)
Lemma rnd_abs_le x y : F64 y -> Rabs x <= y -> Rabs (rndF x) <= y.
Proof. intros Fy H. apply abs_round_le_generic; auto with typeclass_instances. Qed.

Lemma rnd_le_f x y : F64 y -> x <= y -> rndF x <= y.
Proof. intros Fy H. apply round_le_generic; auto with typeclass_instances. Qed.

Lemma rnd_ge_f x y : F64 y -> y <= x -> y <= rndF x.
Proof. intros Fy H. apply round_ge_generic; auto with typeclass_instances. Qed.

(** Rounding moves a sum with a representable term by at most the other term. *)
Lemma rnd_sum_err x y : F64 x -> Rabs (rndF (x + y) - (x + y)) <= Rabs y.
Proof.
  intros Fx.
  destruct (round_N_pt radix2 fexp64 (fun n => negb (Z.even n)) (x + y)) as [_ N].
  specialize (N x Fx). change (round radix2 fexp64 (Znearest (fun n => negb (Z.even n))) (x + y)) with (rndF (x + y)) in N.
  replace (x - (x + y)) with (- y) in N by ring. now rewrite Rabs_Ropp in N.
Qed.

(** [add] of two double-words with positive leading words returns a
    double-word: its last [Fast2Sum] is exact. *)
Lemma add_positive_dw ph pl ch cl :
  finite ph -> finite pl -> finite ch -> finite cl ->
  0 <= B ph <= bpow radix2 999 -> / 2 <= B ch <= 1 ->
  Rabs (B pl) <= bpow radix2 (-52) * B ph -> Rabs (B cl) <= bpow radix2 (-52) * B ch ->
  let '(zh, zl) := add64 ph pl ch cl in B zh = rndF (B zh + B zl).
Proof.
  intros Fph Fpl Fch Fcl Hph Hch Hpl Hcl.
  assert (K : forall k, (k <= 1000)%Z -> bpow radix2 k <= bpow radix2 1020 /\ bpow radix2 k <= bpow radix2 1021)
    by (intros k Hk; split; apply bpow_le; lia).
  assert (H999 : 1 <= bpow radix2 999) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
  assert (E1000 : bpow radix2 1000 = 2 * bpow radix2 999) by (exact (p2 999)).
  assert (H52 : 0 <= bpow radix2 (-52) <= / 1000) by (split; [apply bpow_ge_0 | bpow_num; lra]).
  assert (Bpl : Rabs (B pl) <= bpow radix2 999).
  { apply Rle_trans with (1 := Hpl). apply Rle_trans with (1 * bpow radix2 999); [ | lra].
    apply Rmult_le_compat; lra. }
  assert (Bcl : Rabs (B cl) <= 1).
  { apply Rle_trans with (1 := Hcl). apply Rle_trans with (1 * 1); [ | lra].
    apply Rmult_le_compat; lra. }
  assert (One : 1 <= bpow radix2 1020 /\ 1 <= bpow radix2 1021)
    by (split; change 1 with (bpow radix2 0) at 1; apply bpow_le; lia).
  unfold add64.
  pose proof (two_sum_ieee ph ch Fph Fch
    ltac:(rewrite Rabs_pos_eq by lra; apply Rle_trans with (bpow radix2 999); [lra | apply bpow_le; lia])
    ltac:(rewrite Rabs_pos_eq by lra; apply Rle_trans with 1; [lra | apply One])) as T1.
  destruct (two_sum64 ph ch) as [sh sl]. destruct T1 as [Fsh [Fsl [Esh Sum1]]].
  pose proof (two_sum_ieee pl cl Fpl Fcl
    ltac:(apply Rle_trans with (1 := Bpl); apply bpow_le; lia)
    ltac:(apply Rle_trans with (1 := Bcl); apply One)) as T2.
  destruct (two_sum64 pl cl) as [th tl]. destruct T2 as [Fth [Ftl [Eth Sum2]]].
  set (s := B sh) in *.
  assert (Sch : B ch <= s) by (rewrite Esh; apply rnd_ge_f; [apply generic_format_B2R | lra]).
  assert (Sph : B ph <= s) by (rewrite Esh; apply rnd_ge_f; [apply generic_format_B2R | lra]).
  assert (Shi : s <= bpow radix2 1000).
  { rewrite Esh. apply rnd_le_f; [apply generic_format_bpow; unfold FLT_exp; lia | lra]. }
  assert (Spos : / 2 <= s) by lra.
  assert (Sabs : bpow radix2 (-1) <= Rabs s) by (change (bpow radix2 (-1)) with (/ 2); rewrite Rabs_pos_eq; lra).
  assert (Fs : F64 s) by apply generic_format_B2R.
  assert (Scaled : forall k, (-1000 <= k)%Z -> F64 (s * bpow radix2 k))
    by (intros k Hk; apply (fmt_scale s (-1) k Fs Sabs); lia).
  assert (Low : Rabs (B pl + B cl) <= s * bpow radix2 (-51)).
  { apply Rle_trans with (1 := Rabs_triang _ _).
    replace (-51)%Z with (-52 + 1)%Z by reflexivity. rewrite p2.
    assert (bpow radix2 (-52) * B ph <= bpow radix2 (-52) * s) by (apply Rmult_le_compat_l; lra).
    assert (bpow radix2 (-52) * B ch <= bpow radix2 (-52) * s) by (apply Rmult_le_compat_l; lra). lra. }
  assert (Bt : Rabs (B th) <= s * bpow radix2 (-51))
    by (rewrite Eth; apply rnd_abs_le; [apply Scaled; lia | exact Low]).
  assert (Btl : Rabs (B tl) <= s * bpow radix2 (-51)).
  { replace (B tl) with (- (rndF (B pl + B cl) - (B pl + B cl))) by (rewrite <- Eth; lra).
    rewrite Rabs_Ropp. apply Rle_trans with (2 := Low).
    destruct (round_N_pt radix2 fexp64 (fun n => negb (Z.even n)) (B pl + B cl)) as [_ N].
    specialize (N 0 (generic_format_0 _ _)). rewrite Rminus_0_l, Rabs_Ropp in N. exact N. }
  assert (Bsl : Rabs (B sl) <= s * bpow radix2 (-52)).
  { replace (B sl) with (- (rndF (B ph + B ch) - (B ph + B ch))) by (rewrite <- Esh; fold s; lra).
    rewrite Rabs_Ropp.
    assert (Big : bpow radix2 (-1022) <= Rabs (B ph + B ch)).
    { rewrite Rabs_pos_eq by lra. apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | ].
      change (bpow radix2 (-1)) with (/ 2). lra. }
    pose proof (rnd_rel_f _ Big) as R. rewrite (Rabs_pos_eq (B ph + B ch)) in R by lra.
    apply Rle_trans with (1 := R). replace (-52)%Z with (-53 + 1)%Z by reflexivity. rewrite p2.
    assert (0 <= bpow radix2 (-53)) by apply bpow_ge_0.
    assert (bpow radix2 (-53) * (B ph + B ch) <= bpow radix2 (-53) * (2 * s)) by (apply Rmult_le_compat_l; lra). lra. }
  assert (H50 : s * bpow radix2 (-50) <= s / 1000).
  { assert (bpow radix2 (-50) <= / 1000) by (bpow_num; lra).
    unfold Rdiv. apply Rmult_le_compat_l; lra. }
  assert (E51 : s * bpow radix2 (-51) = 2 * (s * bpow radix2 (-52)))
    by (replace (-51)%Z with (-52 + 1)%Z by reflexivity; rewrite p2; ring).
  assert (E50 : s * bpow radix2 (-50) = 4 * (s * bpow radix2 (-52)))
    by (replace (-50)%Z with (-52 + 1 + 1)%Z by reflexivity; rewrite !p2; ring).
  assert (P52 : 0 <= s * bpow radix2 (-52)) by (apply Rmult_le_pos; [lra | apply bpow_ge_0]).
  assert (Small : forall v, Rabs v <= s -> Rabs v <= bpow radix2 1000) by (intros v Hv; lra).
  assert (Room : forall v, Rabs v <= bpow radix2 1000 -> bnd 1 1000 v) by (intros v Hv; unfold bnd; lra).
  assert (Bc : Rabs (B sl + B th) <= s * bpow radix2 (-50)).
  { apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  destruct (fadd_ok 1 1000 sl th Fsl Fth ltac:(lia) ltac:(lia)
    ltac:(apply (Z.pow_gt_1 2 (1024 - 1000)); lia) ltac:(lia)
    ltac:(apply Room, Small; lra)) as [Fc Ec].
  set (c := fadd sl th) in *.
  assert (Cb : Rabs (B c) <= s * bpow radix2 (-50))
    by (rewrite Ec; apply rnd_abs_le; [apply Scaled; lia | exact Bc]).
  assert (Cs : Rabs (B c) <= s) by lra.
  pose proof (fast_two_sum_ieee sh c Fsh Fc
    ltac:(fold s; rewrite Rabs_pos_eq by lra; apply Rle_trans with (1 := Shi); apply bpow_le; lia)
    ltac:(apply Rle_trans with (1 := Small _ Cs); apply bpow_le; lia)
    ltac:(right; left; fold s; rewrite (Rabs_pos_eq s) by lra; exact Cs)) as T3.
  destruct (fast_two_sum64 sh c) as [vh vl]. destruct T3 as [Fvh [Fvl [Evh Sum3]]]. fold s in Evh, Sum3.
  assert (Vlo : s * bpow radix2 (-1) <= B vh).
  { rewrite Evh. apply rnd_ge_f; [apply Scaled; lia | ]. change (bpow radix2 (-1)) with (/ 2).
    apply Rabs_le_inv in Cs. apply Rabs_le_inv in Cb. lra. }
  change (bpow radix2 (-1)) with (/ 2) in Vlo.
  assert (Bvl : Rabs (B vl) <= s * bpow radix2 (-50)).
  { replace (B vl) with (- (rndF (s + B c) - (s + B c))) by (rewrite <- Evh; lra).
    rewrite Rabs_Ropp. apply Rle_trans with (1 := rnd_sum_err s (B c) Fs). exact Cb. }
  assert (E49 : s * bpow radix2 (-49) = 8 * (s * bpow radix2 (-52)))
    by (replace (-49)%Z with (-52 + 1 + 1 + 1)%Z by reflexivity; rewrite !p2; ring).
  assert (Bw : Rabs (B tl + B vl) <= s * bpow radix2 (-49)).
  { apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  assert (W49 : s * bpow radix2 (-49) <= s / 100).
  { assert (bpow radix2 (-49) <= / 100) by (bpow_num; lra). unfold Rdiv. apply Rmult_le_compat_l; lra. }
  destruct (fadd_ok 1 1000 tl vl Ftl Fvl ltac:(lia) ltac:(lia)
    ltac:(apply (Z.pow_gt_1 2 (1024 - 1000)); lia) ltac:(lia)
    ltac:(apply Room, Small; lra)) as [Fw Ew].
  set (w := fadd tl vl) in *.
  assert (Wb : Rabs (B w) <= s * bpow radix2 (-49))
    by (rewrite Ew; apply rnd_abs_le; [apply Scaled; lia | exact Bw]).
  assert (Vup : B vh <= bpow radix2 1001).
  { rewrite Evh. apply rnd_le_f; [apply generic_format_bpow; unfold FLT_exp; lia | ].
    replace 1001%Z with (1000 + 1)%Z by reflexivity. rewrite p2. apply Rabs_le_inv in Cs. lra. }
  assert (Wv : Rabs (B w) <= Rabs (B vh)) by (rewrite (Rabs_pos_eq (B vh)) by lra; lra).
  pose proof (fast_two_sum_ieee vh w Fvh Fw
    ltac:(rewrite Rabs_pos_eq by lra; apply Rle_trans with (1 := Vup); apply bpow_le; lia)
    ltac:(apply Rle_trans with (bpow radix2 1000); [apply Small; lra | apply bpow_le; lia])
    ltac:(right; left; exact Wv)) as T4.
  destruct (fast_two_sum64 vh w) as [zh zl]. destruct T4 as [_ [_ [Ez Sum4]]].
  now rewrite Sum4.
Qed.

Section Middle.

Variable a : f64.
Hypothesis Fa : finite a.
Hypothesis Ha : bpow radix2 (-27) <= B a <= bpow radix2 500.

Let s := neg_log_density (B a).

Lemma middle_square_bounds : bpow radix2 (-54) <= B a * B a <= bpow radix2 1000.
Proof.
  destruct Ha as [L U]. assert (P : 0 <= bpow radix2 (-27)) by apply bpow_ge_0. split.
  - replace (-54)%Z with (-27 + -27)%Z by reflexivity. rewrite bpow_plus. apply Rmult_le_compat; assumption.
  - replace 1000%Z with (500 + 500)%Z by reflexivity. rewrite bpow_plus. apply Rmult_le_compat; lra.
Qed.

Lemma middle_bounds : bpow radix2 (-55) + Cst <= s <= bpow radix2 999 + Cst.
Proof.
  pose proof middle_square_bounds as [Q1 Q2].
  assert (E1 : bpow radix2 (-54) = 2 * bpow radix2 (-55)) by (exact (p2 (-55))).
  assert (E2 : bpow radix2 1000 = 2 * bpow radix2 999) by (exact (p2 999)).
  unfold s, neg_log_density. split; lra.
Qed.

(** §3: [Z] is a double-word number within [2^-104] of [S]. *)
Theorem middle_error :
  let '(zh, zl) := middle_z a in
  finite zh /\ finite zl /\ B zh = rndF (B zh + B zl) /\
  Rabs (B zh + B zl - s) <= bpow radix2 (-104) * s.
Proof.
  destruct Ha as [L U].
  assert (Apos : 0 < B a) by (pose proof (bpow_gt_0 radix2 (-27)); lra).
  assert (Aabs : Rabs (B a) = B a) by (apply Rabs_pos_eq; lra).
  assert (Hb : B a * bpow radix2 (-1) = B a / 2) by (change (bpow radix2 (-1)) with (/ 2); reflexivity).
  assert (Big : B a < bpow radix2 1024) by (apply Rle_lt_trans with (1 := U); apply bpow_lt; lia).
  destruct (mul_pow2 a (-27) (-1) Fa) as [Fhalf Ehalf].
  { rewrite Aabs. exact L. } { lia. } { lia. }
  { rewrite Hb, Rabs_pos_eq by lra. lra. }
  set (half_a := fmul a (two_to (-1))) in *. rewrite Hb in Ehalf.
  assert (Bhalf : Rabs (B half_a) <= bpow radix2 499).
  { rewrite Ehalf, Rabs_pos_eq by lra.
    assert (E : bpow radix2 500 = 2 * bpow radix2 499) by (exact (p2 499)). lra. }
  pose proof middle_square_bounds as [Q1 Q2].
  assert (E54 : bpow radix2 (-54) = 2 * bpow radix2 (-55)) by (exact (p2 (-55))).
  assert (E1000 : bpow radix2 1000 = 2 * bpow radix2 999) by (exact (p2 999)).
  set (Q := B a * B a / 2).
  assert (QE : B a * B half_a = Q) by (rewrite Ehalf; unfold Q; field).
  assert (Qlo : bpow radix2 (-55) <= Q) by (unfold Q; lra).
  assert (Qhi : Q <= bpow radix2 999) by (unfold Q; lra).
  assert (Qpos : 0 < Q) by (pose proof (bpow_gt_0 radix2 (-55)); lra).
  assert (Dom : in_two_prod_domain (B a) (B half_a)).
  { right. rewrite QE, Rabs_pos_eq by lra. apply Rle_trans with (2 := Qlo). apply bpow_le; lia. }
  pose proof (two_prod_ieee 500 499 a half_a Fa Fhalf ltac:(rewrite Aabs; exact U) Bhalf
    ltac:(lia) ltac:(lia) ltac:(lia) Dom) as P.
  unfold middle_z. fold half_a.
  destruct (two_prod64 a half_a) as [ph pl]. destruct P as [Fph [Fpl [Eph Esq]]].
  rewrite QE in Esq, Eph.
  destruct hi_val as [Fchi Hhi], lo_val as [Fclo Hlo].
  assert (Chi1 : Rabs (B C_HI) <= bpow radix2 0)
    by (pose proof C_HI_range; change (bpow radix2 0) with 1; rewrite Rabs_pos_eq by lra; lra).
  assert (Clo1 : Rabs (B C_LO) <= bpow radix2 0)
    by (rewrite Hlo; change (bpow radix2 0) with 1; apply Rabs_le; split; interval with (i_prec 120)).
  pose proof (two_sum_ieee C_HI C_LO Fchi Fclo
    ltac:(apply Rle_trans with (1 := Chi1); apply bpow_le; lia)
    ltac:(apply Rle_trans with (1 := Clo1); apply bpow_le; lia)) as T.
  destruct (two_sum64 C_HI C_LO) as [ch cl]. destruct T as [Fch [Fcl [Ech Esum]]].
  assert (CHCL : 3 / 4 <= B C_HI + B C_LO <= 1).
  { rewrite Hhi, Hlo. split; interval with (i_prec 120). }
  assert (F34 : F64 (3 / 4)).
  { replace (3 / 4) with (IZR 3 * bpow radix2 (-2)) by (change (bpow radix2 (-2)) with (/ 4); reflexivity).
    apply (bnd_fmt 3 (-2)); lia. }
  assert (F1 : F64 1) by (change 1 with (bpow radix2 0); apply generic_format_bpow; unfold FLT_exp; lia).
  assert (Rch : 3 / 4 <= B ch <= 1).
  { rewrite Ech. split; [apply rnd_ge_f | apply rnd_le_f]; try assumption; apply CHCL. }
  assert (Rph : 0 <= B ph <= bpow radix2 999).
  { rewrite Eph. split.
    - apply rnd_ge_f; [apply generic_format_0 | lra].
    - apply rnd_le_f; [apply generic_format_bpow; unfold FLT_exp; lia | exact Qhi]. }
  assert (H52 : bpow radix2 (-52) = 2 * bpow radix2 (-53)) by (exact (p2 (-53))).
  assert (Low : forall h l v, B h = rndF v -> B h + B l = v -> bpow radix2 (-1022) <= v ->
    Rabs (B l) <= bpow radix2 (-52) * B h).
  { intros h l v Eh Ev Hv.
    assert (Vpos : 0 < v) by (pose proof (bpow_gt_0 radix2 (-1022)); lra).
    pose proof (rnd_rel_f v ltac:(rewrite Rabs_pos_eq by lra; exact Hv)) as R.
    rewrite <- Eh, (Rabs_pos_eq v) in R by lra.
    replace (B h - v) with (- B l) in R by lra. rewrite Rabs_Ropp in R.
    assert (K : bpow radix2 (-53) <= / 1000) by (bpow_num; lra).
    assert (P0 : 0 <= bpow radix2 (-53)) by apply bpow_ge_0.
    assert (V2 : v <= 2 * B h).
    { assert (bpow radix2 (-53) * v <= / 1000 * v) by (apply Rmult_le_compat_r; lra).
      assert (Bl : Rabs (B l) <= / 1000 * v) by lra.
      apply Rabs_le_inv in Bl. lra. }
    apply Rle_trans with (1 := R). rewrite H52.
    replace (2 * bpow radix2 (-53) * B h) with (bpow radix2 (-53) * (2 * B h)) by ring.
    apply Rmult_le_compat_l; assumption. }
  assert (Lph : Rabs (B pl) <= bpow radix2 (-52) * B ph).
  { apply (Low ph pl Q Eph Esq). apply Rle_trans with (2 := Qlo). apply bpow_le; lia. }
  assert (Lch : Rabs (B cl) <= bpow radix2 (-52) * B ch).
  { apply (Low ch cl _ Ech Esum). apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | ].
    change (bpow radix2 (-1)) with (/ 2). lra. }
  pose proof (add_positive_dw ph pl ch cl Fph Fpl Fch Fcl Rph ltac:(lra) Lph Lch) as Norm.
  assert (Dph : B ph = rndF (B ph + B pl)) by (rewrite Esq; exact Eph).
  assert (Dch : B ch = rndF (B ch + B cl)) by (rewrite Esum; exact Ech).
  assert (K : forall v, Rabs v <= bpow radix2 999 -> Rabs v <= bpow radix2 1016)
    by (intros v Hv; apply Rle_trans with (1 := Hv); apply bpow_le; lia).
  assert (H999 : 1 <= bpow radix2 999) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
  assert (S52 : bpow radix2 (-52) <= 1) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
  assert (S0 : 0 <= bpow radix2 (-52)) by apply bpow_ge_0.
  assert (Apl : Rabs (B pl) <= bpow radix2 999).
  { apply Rle_trans with (1 := Lph). apply Rle_trans with (1 * bpow radix2 999); [ | lra].
    apply Rmult_le_compat; lra. }
  assert (Acl : Rabs (B cl) <= 1).
  { apply Rle_trans with (1 := Lch). apply Rle_trans with (1 * 1); [ | lra].
    apply Rmult_le_compat; lra. }
  assert (Total : B ph + B pl + (B ch + B cl) = Q + (B C_HI + B C_LO)) by lra.
  assert (Tpos : 0 < Q + (B C_HI + B C_LO)) by lra.
  pose proof (add_ieee ph pl ch cl Fph Fpl Dph Fch Fcl Dch
    ltac:(apply K; rewrite Rabs_pos_eq by lra; lra) (K _ Apl)
    ltac:(apply K; rewrite Rabs_pos_eq by lra; lra)
    ltac:(apply K; apply Rle_trans with (1 := Acl); exact H999)
    ltac:(rewrite Total; lra)) as A.
  destruct (add64 ph pl ch cl) as [zh zl]. destruct A as [Fzh [Fzl Err]].
  split; [exact Fzh | ]. split; [exact Fzl | ]. split; [exact Norm | ].
  rewrite Total in Err. set (T0 := Q + (B C_HI + B C_LO)) in *.
  set (E := 3 * bpow radix2 (- prec) ^ 2 / (1 - 4 * bpow radix2 (- prec))) in *.
  set (t := bpow radix2 (-109)).
  assert (Epos : 0 <= E) by (apply Rle_trans with (2 := Err); apply Rabs_pos).
  assert (EZ : Rabs (B zh + B zl - T0) <= E * T0).
  { replace (B zh + B zl - T0) with (((B zh + B zl - T0) / T0) * T0) by (field; lra).
    rewrite Rabs_mult, (Rabs_pos_eq T0) by lra. apply Rmult_le_compat_r; lra. }
  pose proof constant_truncation as Tr. fold t in Tr.
  pose proof C_range as [Clo Chi].
  assert (Es : s = Q + Cst) by reflexivity.
  assert (Cs : Cst <= s) by lra.
  assert (tpos : 0 <= t) by apply bpow_ge_0.
  assert (D : Rabs (T0 - s) <= t * s).
  { replace (T0 - s) with (B C_HI + B C_LO - Cst) by (unfold T0; lra).
    apply Rle_trans with (1 := Tr). apply Rmult_le_compat_l; assumption. }
  assert (T0s : T0 <= (1 + t) * s) by (apply Rabs_le_inv in D; lra).
  replace (B zh + B zl - s) with ((B zh + B zl - T0) + (T0 - s)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  apply Rle_trans with ((E * (1 + t) + t) * s).
  - replace ((E * (1 + t) + t) * s) with (E * ((1 + t) * s) + t * s) by ring.
    apply Rplus_le_compat; [ | exact D].
    apply Rle_trans with (1 := EZ). apply Rmult_le_compat_l; assumption.
  - apply Rmult_le_compat_r; [lra | ]. unfold E, t.
    replace (- prec)%Z with (-53)%Z by reflexivity. bpow_num. interval with (i_prec 200).
Qed.

Lemma middle_hi_range :
  B C_HI <= B (fst (middle_z a)) <= bpow radix2 1000.
Proof.
  pose proof middle_error as M. destruct (middle_z a) as [zh zl]. destruct M as [_ [_ [N Err]]]. cbn [fst].
  pose proof middle_bounds as [Slo Shi]. pose proof C_range as [Clo Chi].
  set (e := bpow radix2 (-104)) in *.
  assert (e0 : 0 <= e) by apply bpow_ge_0.
  assert (e1 : e <= / 1000) by (unfold e; bpow_num; lra).
  apply Rabs_le_inv in Err. destruct Err as [E1 E2].
  assert (P55 : 0 < bpow radix2 (-55)) by apply bpow_gt_0.
  split.
  - rewrite N. change (rndF (B zh + B zl)) with (RNE (B zh + B zl)).
    apply round_N_ge_midp; auto with typeclass_instances; [apply C_HI_fmt | ].
    rewrite C_HI_pred, half_step.
    assert (Mono : (bpow radix2 (-55) + Cst) * (1 - e) <= s * (1 - e)) by (apply Rmult_le_compat_r; lra).
    assert (Tiny : (bpow radix2 (-55) + Cst) * e <= bpow radix2 (-55)).
    { unfold e, Cst. bpow_num. interval with (i_prec 200). }
    pose proof C_above. lra.
  - rewrite N. apply rnd_le_f; [apply generic_format_bpow; unfold FLT_exp; lia | ].
    assert (es : e * s <= / 1000 * s) by (apply Rmult_le_compat_r; lra).
    assert (E999 : bpow radix2 1000 = 2 * bpow radix2 999) by (exact (p2 999)).
    assert (H999 : 8 <= bpow radix2 999) by (change 8 with (bpow radix2 3); apply bpow_le; lia).
    lra.
Qed.

(** Where the rounding test of exp.md §8.3 passes at [ε₁ = 2^-80], [Z_hi] is
    the correctly rounded [S]. *)
Theorem middle_decided eps v :
  finite eps -> bpow radix2 (-80) * (1 + bpow radix2 (-50)) <= B eps <= 1 ->
  decide_with (fst (middle_z a)) (snd (middle_z a)) eps = Some v ->
  v = fst (middle_z a) /\ rndF s = B (fst (middle_z a)).
Proof.
  intros Fe He D.
  pose proof middle_error as M. pose proof middle_hi_range as R.
  destruct (middle_z a) as [zh zl]. destruct M as [Fh [Fl [N Err]]]. cbn [fst snd] in *.
  pose proof C_HI_range as [C1 C2].
  pose proof middle_bounds as [Slo _]. pose proof C_range as [Clo _].
  assert (Spos : 0 < s) by (pose proof (bpow_gt_0 radix2 (-55)); lra).
  apply (decide_with_ok zh zl eps s (bpow radix2 (-80)) v Fh Fl Fe); try assumption.
  - rewrite Rabs_pos_eq by lra. split; [ | apply R].
    apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | ]. change (bpow radix2 (-1)) with (/ 2). lra.
  - split; [apply Rle_refl | apply bpow_le; lia].
  - rewrite (Rabs_pos_eq s) by lra. rewrite Rabs_minus_sym. apply Rle_trans with (1 := Err).
    apply Rmult_le_compat_r; [lra | apply bpow_le; lia].
Qed.

(** Whether or not it passes, [Z_hi] is within [(1/2 + 2^-50)] ulp of [S]. *)
Theorem middle_within :
  Rabs (B (fst (middle_z a)) - s) <= (/ 2 + bpow radix2 (-50)) * ulp radix2 fexp64 (B (fst (middle_z a))).
Proof.
  pose proof middle_error as M. pose proof middle_hi_range as R.
  destruct (middle_z a) as [zh zl]. destruct M as [_ [_ [N Err]]]. cbn [fst] in *.
  set (h := B zh) in *. set (z := h + B zl) in *.
  pose proof C_HI_range as [C1 _].
  assert (hpos : 0 < h) by lra.
  assert (Half : Rabs (h - z) <= / 2 * ulp radix2 fexp64 h).
  { rewrite N. apply error_le_half_ulp_round; auto with typeclass_instances. }
  assert (U : h * bpow radix2 (-53) < ulp radix2 fexp64 h).
  { pose proof (ulp_FLT_gt radix2 (-1074) 53 h) as G. rewrite (Rabs_pos_eq h) in G by lra. exact G. }
  assert (zh2 : z <= h * (1 + / 1000)).
  { assert (K : Rabs (h - z) <= h * / 1000).
    { apply Rle_trans with (1 := Half). pose proof (ulp_FLT_le radix2 (-1074) 53 h) as G.
      assert (Big : bpow radix2 (-1074 + 53 - 1) <= Rabs h).
      { rewrite (Rabs_pos_eq h) by lra. apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | ].
        change (bpow radix2 (-1)) with (/ 2). lra. }
      specialize (G Big). try rewrite (Rabs_pos_eq h (Rlt_le _ _ hpos)) in G.
      assert (bpow radix2 (1 - 53) <= / 1000) by (change (1 - 53)%Z with (-52)%Z; bpow_num; lra).
      assert (h * bpow radix2 (1 - 53) <= h * / 1000) by (apply Rmult_le_compat_l; lra). lra. }
    apply Rabs_le_inv in K. lra. }
  set (e := bpow radix2 (-104)) in *.
  assert (e0 : 0 <= e) by apply bpow_ge_0.
  assert (e1 : e <= / 1000) by (unfold e; bpow_num; lra).
  pose proof middle_bounds as [Slo _]. pose proof C_range as [Clo _].
  assert (Spos : 0 < s) by (pose proof (bpow_gt_0 radix2 (-55)); lra).
  assert (s2 : s <= 2 * h).
  { apply Rabs_le_inv in Err. destruct Err as [E1 _].
    assert (e * s <= / 1000 * s) by (apply Rmult_le_compat_r; lra). lra. }
  assert (ES : e * s <= bpow radix2 (-50) * ulp radix2 fexp64 h).
  { apply Rle_trans with (e * (2 * h)); [apply Rmult_le_compat_l; lra | ].
    replace (e * (2 * h)) with (bpow radix2 (-50) * (h * bpow radix2 (-53))).
    - apply Rmult_le_compat_l; [apply bpow_ge_0 | lra].
    - replace (e * (2 * h)) with (h * (e * 2)) by ring.
      replace (bpow radix2 (-50) * (h * bpow radix2 (-53))) with (h * (bpow radix2 (-50) * bpow radix2 (-53))) by ring.
      f_equal. unfold e. rewrite <- bpow_plus. replace (-50 + -53)%Z with (-104 + 1)%Z by reflexivity.
      rewrite p2. ring. }
  replace (h - s) with ((h - z) + (z - s)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). lra.
Qed.

End Middle.

(** * Regime L *)

Section Large.

Variable a : f64.
Hypothesis Fa : finite a.
Hypothesis Ha : bpow radix2 500 < B a < bpow radix2 513.

(** §4: [r] is the rounding of [S·2^-32]; [C] only breaks a tie, upwards. *)
Theorem large_round :
  finite (large_r a) /\
  bpow radix2 967 <= B (large_r a) <= bpow radix2 1000 /\
  rndF (neg_log_density (B a) * bpow radix2 (-32)) = B (large_r a).
Proof.
  destruct Ha as [L U].
  assert (Apos : 0 < B a) by (pose proof (bpow_gt_0 radix2 500); lra).
  assert (Aabs : Rabs (B a) = B a) by (apply Rabs_pos_eq; lra).
  assert (P16 : 0 < bpow radix2 (-16)) by apply bpow_gt_0.
  assert (Slo : bpow radix2 484 <= B a * bpow radix2 (-16)).
  { replace 484%Z with (500 + -16)%Z by reflexivity. rewrite bpow_plus. apply Rmult_le_compat_r; lra. }
  assert (Shi : B a * bpow radix2 (-16) <= bpow radix2 497).
  { replace 497%Z with (513 + -16)%Z by reflexivity. rewrite bpow_plus. apply Rmult_le_compat_r; lra. }
  assert (Spos : 0 < B a * bpow radix2 (-16)) by (apply Rmult_lt_0_compat; assumption).
  destruct (mul_pow2 a 500 (-16) Fa) as [Fs Es].
  { rewrite Aabs. lra. } { lia. } { lia. }
  { rewrite Rabs_pos_eq by lra. apply Rle_lt_trans with (1 := Shi). apply bpow_lt; lia. }
  unfold large_r. set (sc := fmul a (two_to (-16))) in *. rewrite <- Es in Slo, Shi, Spos.
  set (x := B sc) in *.
  assert (Xabs : Rabs x = x) by (apply Rabs_pos_eq; lra).
  assert (Hb : x * bpow radix2 (-1) = x / 2) by (change (bpow radix2 (-1)) with (/ 2); reflexivity).
  destruct (mul_pow2 sc 484 (-1) Fs) as [Fhs Ehs].
  { fold x. rewrite Xabs. exact Slo. } { lia. } { lia. }
  { fold x. rewrite Hb, Rabs_pos_eq by lra. apply Rle_lt_trans with (bpow radix2 497); [lra | apply bpow_lt; lia]. }
  set (hs := fmul sc (two_to (-1))) in *. fold x in Ehs. rewrite Hb in Ehs.
  set (P := x * x / 2).
  assert (PE : x * B hs = P) by (rewrite Ehs; unfold P; field).
  assert (Q1 : bpow radix2 968 <= x * x).
  { replace 968%Z with (484 + 484)%Z by reflexivity. rewrite bpow_plus.
    apply Rmult_le_compat; try apply bpow_ge_0; exact Slo. }
  assert (Q2 : x * x <= bpow radix2 994).
  { replace 994%Z with (497 + 497)%Z by reflexivity. rewrite bpow_plus. apply Rmult_le_compat; lra. }
  assert (Plo : bpow radix2 967 <= P).
  { assert (bpow radix2 968 = 2 * bpow radix2 967) by (exact (p2 967)). unfold P. lra. }
  assert (Phi_ : P <= bpow radix2 993).
  { assert (bpow radix2 994 = 2 * bpow radix2 993) by (exact (p2 993)). unfold P. lra. }
  assert (Ppos : 0 < P) by (pose proof (bpow_gt_0 radix2 967); lra).
  assert (Dom : in_two_prod_domain x (B hs)).
  { right. rewrite PE, Rabs_pos_eq by lra. apply Rle_trans with (2 := Plo). apply bpow_le; lia. }
  assert (Bhs : Rabs (B hs) <= bpow radix2 496).
  { rewrite Ehs, Rabs_pos_eq by lra.
    assert (bpow radix2 497 = 2 * bpow radix2 496) by (exact (p2 496)). lra. }
  pose proof (two_prod_ieee 497 496 sc hs Fs Fhs ltac:(fold x; rewrite Xabs; exact Shi) Bhs
    ltac:(lia) ltac:(lia) ltac:(lia) Dom) as T.
  destruct (two_prod64 sc hs) as [h l]. destruct T as [Fh [Fl [Eh Esum]]]. fold x in Eh, Esum.
  rewrite PE in Eh, Esum.
  assert (Hlo : bpow radix2 967 <= B h)
    by (rewrite Eh; apply rnd_ge_f; [apply generic_format_bpow; unfold FLT_exp; lia | exact Plo]).
  assert (Hhi : B h <= bpow radix2 993)
    by (rewrite Eh; apply rnd_le_f; [apply generic_format_bpow; unfold FLT_exp; lia | exact Phi_]).
  assert (Hpos : 0 < B h) by (pose proof (bpow_gt_0 radix2 967); lra).
  assert (Hn : bpow radix2 (-1022) <= B h) by (apply Rle_trans with (2 := Hlo); apply bpow_le; lia).
  destruct (pos_normal h Fh Hn) as [mx [ex [Hx [Shape [_ [_ [V [Mag [Ulp _]]]]]]]]].
  assert (Ex : (915 <= ex <= 941)%Z).
  { assert (M1 : (968 <= mag radix2 (B h))%Z)
      by (apply mag_ge_bpow; replace (968 - 1)%Z with 967%Z by reflexivity; rewrite Rabs_pos_eq by lra; exact Hlo).
    assert (M2 : (mag radix2 (B h) <= 994)%Z).
    { apply mag_le_bpow; [lra | ]. rewrite Rabs_pos_eq by lra. apply Rle_lt_trans with (1 := Hhi). apply bpow_lt; lia. }
    rewrite Mag in M1, M2. lia. }
  assert (UF : finite (ulp_f h) /\ B (ulp_f h) = bpow radix2 ex).
  { assert (E : ulp_f h = binary_normalize 53 1024 eq_refl eq_refl mode_NE 1 ex false)
      by (rewrite Shape; reflexivity).
    rewrite E. destruct (pow2_f ex ltac:(lia)) as [A A']. split; assumption. }
  destruct UF as [Fu Eu]. set (u := ulp_f h) in *.
  set (g := bpow radix2 ex) in *.
  assert (gpos : 0 < g) by apply bpow_gt_0.
  assert (gh : bpow radix2 (ex - 1) = g / 2).
  { unfold g. replace ex with (ex - 1 + 1)%Z at 2 by ring. rewrite p2. field. }
  destruct (mul_pow2 u ex (-1) Fu) as [Fg Eg].
  { rewrite Eu, Rabs_pos_eq by lra. apply Rle_refl. } { lia. } { lia. }
  { rewrite Eu. change (bpow radix2 (-1)) with (/ 2). rewrite Rabs_pos_eq by lra.
    apply Rle_lt_trans with g; [lra | apply bpow_lt; lia]. }
  rewrite Eu in Eg. change (bpow radix2 (-1)) with (/ 2) in Eg.
  rewrite (eq64_val l _ Fl Fg), Eg. change (g * / 2) with (g / 2).
  (* the constant, below every bit of the square *)
  set (c := Cst * bpow radix2 (-32)).
  pose proof C_range as [Clo Chi].
  assert (cpos : 0 < c) by (apply Rmult_lt_0_compat; [lra | apply bpow_gt_0]).
  assert (c1 : c < 1).
  { apply Rle_lt_trans with (0.92 * bpow radix2 (-32)); [apply Rmult_le_compat_r; [apply bpow_ge_0 | lra] | bpow_num; lra]. }
  assert (Target : neg_log_density (B a) * bpow radix2 (-32) = P + c).
  { unfold neg_log_density, c, P. rewrite Es.
    replace (bpow radix2 (-32)) with (bpow radix2 (-16) * bpow radix2 (-16))
      by (rewrite <- bpow_plus; reflexivity). field. }
  rewrite Target.
  assert (Fh64 : F64 (B h)) by apply generic_format_B2R.
  assert (Succ : succ radix2 fexp64 (B h) = B h + g) by (rewrite succ_eq_pos by lra; now rewrite Ulp).
  assert (HalfErr : Rabs (B h - P) <= g / 2).
  { rewrite Eh. apply Rle_trans with (/ 2 * ulp radix2 fexp64 (rndF P)).
    - apply error_le_half_ulp_round; auto with typeclass_instances.
    - rewrite <- Eh, Ulp. fold g. lra. }
  assert (E1000 : bpow radix2 993 <= bpow radix2 999) by (apply bpow_le; lia).
  assert (E999 : bpow radix2 1000 = 2 * bpow radix2 999) by (exact (p2 999)).
  assert (G999 : g <= bpow radix2 999) by (apply bpow_le; lia).
  destruct (Req_bool_spec (B l) (g / 2)) as [Tie | Off].
  - (* the square is the midpoint above h, and C pushes past it *)
    assert (Fsucc : F64 (B h + g)) by (rewrite <- Succ; apply generic_format_succ; auto with typeclass_instances).
    destruct (fadd_ok 1 1000 h u Fh Fu ltac:(lia) ltac:(lia)
      ltac:(apply (Z.pow_gt_1 2 (1024 - 1000)); lia) ltac:(lia)) as [Fr Er].
    { unfold bnd. rewrite Eu, Rmult_1_l, Rabs_pos_eq by lra. lra. }
    rewrite Eu in Er.
    assert (Exact : B (fadd h u) = B h + g) by (rewrite Er; apply round_generic; auto with typeclass_instances).
    clear Er. rename Exact into Er.
    split; [exact Fr | ]. rewrite Er. split; [split; lra | ].
    assert (PT : P = B h + g / 2) by lra.
    change (rndF (P + c)) with (RNE (P + c)). apply Rle_antisym.
    + apply round_N_le_midp; auto with typeclass_instances.
      assert (Next : g <= ulp radix2 fexp64 (B h + g)).
      { unfold g at 1. fold g. rewrite <- Ulp. fold g. apply ulp_le_pos; auto with typeclass_instances; lra. }
      rewrite (succ_eq_pos radix2 fexp64 (B h + g)) by lra.
      assert (Big : 2 <= g) by (change 2 with (bpow radix2 1); apply bpow_le; lia).
      lra.
    + apply round_N_ge_midp; auto with typeclass_instances.
      rewrite <- Succ, pred_succ by (auto with typeclass_instances). rewrite Succ. lra.
  - split; [exact Fh | ]. split; [split; lra | ].
    change (rndF (P + c)) with (RNE (P + c)). apply Rle_antisym.
    + apply round_N_le_midp; auto with typeclass_instances. rewrite Succ.
      (* below the midpoint, the square is at least 2^863 below it *)
      assert (Gap : P + c < B h + g / 2).
      { destruct (grid_of x 484 (generic_format_B2R _ _ _) ltac:(rewrite Xabs; exact Slo)) as [M EM].
        replace (484 - 52)%Z with 432%Z in EM by reflexivity.
        assert (PG : P = IZR (M * M) * bpow radix2 863).
        { unfold P. rewrite EM, mult_IZR.
          replace (bpow radix2 863) with (bpow radix2 432 * bpow radix2 432 / 2).
          - field.
          - rewrite <- bpow_plus. replace (432 + 432)%Z with (863 + 1)%Z by reflexivity. rewrite p2. field. }
        assert (MG : B h + g / 2 = IZR ((2 * Zpos mx + 1) * 2 ^ (ex - 1 - 863)) * bpow radix2 863).
        { rewrite mult_IZR. change (2 ^ (ex - 1 - 863))%Z with (radix2 ^ (ex - 1 - 863))%Z.
          rewrite IZR_Zpower by lia. rewrite Rmult_assoc, <- bpow_plus.
          replace (ex - 1 - 863 + 863)%Z with (ex - 1)%Z by ring.
          rewrite gh, V. fold g. rewrite plus_IZR, mult_IZR. field. }
        assert (Lt : P < B h + g / 2).
        { apply Rabs_le_inv in HalfErr. destruct (Rle_lt_or_eq_dec P (B h + g / 2)) as [K | K]; [lra | exact K | ].
          exfalso. apply Off. lra. }
        rewrite PG, MG in Lt |- *.
        set (K1 := (M * M)%Z) in *. set (K2 := ((2 * Zpos mx + 1) * 2 ^ (ex - 1 - 863))%Z) in *.
        assert (P863 : 0 < bpow radix2 863) by apply bpow_gt_0.
        assert (KZ : (K1 + 1 <= K2)%Z).
        { apply Rmult_lt_reg_r in Lt; [ | exact P863]. apply lt_IZR in Lt. lia. }
        apply IZR_le in KZ. rewrite plus_IZR in KZ.
        assert (Step : (IZR K1 + 1) * bpow radix2 863 <= IZR K2 * bpow radix2 863)
          by (apply Rmult_le_compat_r; lra).
        assert (One : 1 <= bpow radix2 863) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
        lra. }
      lra.
    + rewrite Eh. apply round_le; auto with typeclass_instances. lra.
Qed.

(** [r·2^32] is the correctly rounded [S], unless it overflows. *)
Theorem large_correct :
  let y := fneg (fmul (large_r a) (two_to 32)) in
  let w := rndF (neg_log_density (B a)) in
  if Rlt_bool w (bpow radix2 1024) then finite y /\ B y = - w else y = neg_infinity.
Proof.
  cbv zeta. destruct large_round as [Fr [[Rlo Rhi] ER]]. set (r := large_r a) in *.
  destruct (two_to_ok 32 ltac:(lia)) as [Ft Et].
  assert (rpos : 0 < B r) by (pose proof (bpow_gt_0 radix2 967); lra).
  assert (Sne : neg_log_density (B a) * bpow radix2 (-32) <> 0).
  { intros Z. rewrite Z in ER. rewrite round_0 in ER by auto with typeclass_instances. lra. }
  assert (W : rndF (neg_log_density (B a)) = B r * bpow radix2 32).
  { set (y := neg_log_density (B a) * bpow radix2 (-32)) in *.
    assert (Y : neg_log_density (B a) = y * bpow radix2 32).
    { unfold y. rewrite Rmult_assoc, <- bpow_plus. simpl. ring. }
    assert (My : (0 <= mag radix2 y)%Z).
    { assert (Ylo : bpow radix2 0 <= y).
      { unfold y, neg_log_density. pose proof C_range as [Clo _]. destruct Ha as [L _].
        assert (Q : bpow radix2 1000 <= B a * B a).
        { replace 1000%Z with (500 + 500)%Z by reflexivity. rewrite bpow_plus.
          apply Rmult_le_compat; try apply bpow_ge_0; lra. }
        replace (bpow radix2 0) with (bpow radix2 32 * bpow radix2 (-32)) by (rewrite <- bpow_plus; reflexivity).
        apply Rmult_le_compat_r; [apply bpow_ge_0 | ].
        assert (bpow radix2 33 <= bpow radix2 1000) by (apply bpow_le; lia).
        assert (bpow radix2 33 = 2 * bpow radix2 32) by (exact (p2 32)). lra. }
      assert ((1 <= mag radix2 y)%Z); [ | lia].
      apply mag_ge_bpow. replace (1 - 1)%Z with 0%Z by reflexivity.
      apply Rle_trans with (1 := Ylo). apply Rle_abs. }
    rewrite Y. rewrite (round_scale y 32 Sne ltac:(lia) ltac:(lia)). now rewrite ER. }
  rewrite W.
  assert (Fm : F64 (B r * B (two_to 32))).
  { rewrite Et. apply (fmt_scale (B r) 967 32); [apply generic_format_B2R | rewrite Rabs_pos_eq by lra; exact Rlo | lia]. }
  pose proof (Bmult_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE r (two_to 32)) as M.
  change (FLT_exp (3 - 1024 - 53) 53) with fexp64 in M.
  rewrite (round_generic radix2 fexp64 (round_mode mode_NE) _ Fm) in M. rewrite Et in M.
  assert (Pos : 0 <= B r * bpow radix2 32) by (apply Rmult_le_pos; [lra | apply bpow_ge_0]).
  rewrite (Rabs_pos_eq _ Pos) in M.
  destruct (Rlt_bool (B r * bpow radix2 32) (bpow radix2 1024)).
  - destruct M as [M1 [M2 _]].
    assert (F : finite (fmul r (two_to 32))) by (unfold fmul, b64_mult; rewrite M2, Fr, Ft; reflexivity).
    split.
    + unfold fneg, b64_opp. rewrite is_finite_Bopp. exact F.
    + unfold fneg, b64_opp. rewrite B2R_Bopp. f_equal. exact M1.
  - assert (Sr : Bsign 53 1024 r = false).
    { assert (Hn : bpow radix2 (-1022) <= B r) by (apply Rle_trans with (2 := Rlo); apply bpow_le; lia).
      destruct (pos_normal r Fr Hn) as [mx [ex [Hx [Shape _]]]]. now rewrite Shape. }
    assert (St : Bsign 53 1024 (two_to 32) = false) by reflexivity.
    rewrite Sr, St in M. cbn [xorb] in M.
    unfold fmul, b64_mult.
    destruct (Bmult 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE r (two_to 32)) as [ | s1 | | ];
      try discriminate M.
    injection M as ->. reflexivity.
Qed.

End Large.

(** * The public function *)

Lemma abs_ok x : finite x -> finite (b64_abs x) /\ B (b64_abs x) = Rabs (B x).
Proof.
  intros F. split.
  - unfold b64_abs. rewrite is_finite_Babs. exact F.
  - apply B2R_Babs.
Qed.

Lemma neg_log_density_abs v : neg_log_density (Rabs v) = neg_log_density v.
Proof.
  unfold neg_log_density. replace (Rabs v * Rabs v) with (v * v); [reflexivity | ].
  rewrite <- Rabs_mult. symmetry. apply Rabs_pos_eq. nra.
Qed.

Lemma entry_finite x : finite x ->
  log_norm_pdf x =
    if Rlt_bool (Rabs (B x)) (bpow radix2 (-27)) then fneg C_HI
    else if Rle_bool (bpow radix2 513) (Rabs (B x)) then neg_infinity
    else if Rle_bool (Rabs (B x)) (bpow radix2 500) then fneg (fst (middle_z (b64_abs x)))
    else fneg (fmul (large_r (b64_abs x)) (two_to 32)).
Proof.
  intros F. destruct (abs_ok x F) as [Fa Ea].
  destruct (two_to_ok (-27) ltac:(lia)) as [F1 E1].
  destruct (two_to_ok 513 ltac:(lia)) as [F2 E2].
  destruct (two_to_ok 500 ltac:(lia)) as [F3 E3].
  assert (D : log_norm_pdf x =
    if lt64 (b64_abs x) (two_to (-27)) then fneg C_HI
    else if ge64 (b64_abs x) (two_to 513) then neg_infinity
    else if le64 (b64_abs x) (two_to 500) then fneg (fst (middle_z (b64_abs x)))
    else fneg (fmul (large_r (b64_abs x)) (two_to 32)))
    by (destruct x; try discriminate; reflexivity).
  rewrite D, (lt64_val _ _ Fa F1), (ge64_val _ _ Fa F2), (le64_val _ _ Fa F3), Ea, E1, E2, E3.
  reflexivity.
Qed.

(** Outside the middle regime the result is the correctly rounded [-S], and
    [-∞] exactly when that overflows. *)
Theorem log_norm_pdf_outer x : finite x ->
  Rabs (B x) < bpow radix2 (-27) \/ bpow radix2 500 < Rabs (B x) ->
  let w := rndF (neg_log_density (B x)) in
  if Rlt_bool w (bpow radix2 1024)
  then finite (log_norm_pdf x) /\ B (log_norm_pdf x) = - w
  else log_norm_pdf x = neg_infinity.
Proof.
  intros F Out. cbv zeta. rewrite (entry_finite x F).
  destruct (Rlt_bool_spec (Rabs (B x)) (bpow radix2 (-27))) as [Small | NotSmall].
  - rewrite (small_correct _ Small).
    pose proof C_HI_range as [_ C2]. destruct hi_val as [Fc _].
    rewrite Rlt_bool_true.
    + split; [unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fc | apply B2R_Bopp].
    + apply Rle_lt_trans with (bpow radix2 0); [change (bpow radix2 0) with 1; lra | apply bpow_lt; lia].
  - assert (Big : bpow radix2 500 < Rabs (B x)).
    { destruct Out as [O | O]; [lra | exact O]. }
    destruct (Rle_bool_spec (bpow radix2 513) (Rabs (B x))) as [Huge | NotHuge].
    + rewrite Rlt_bool_false; [reflexivity | ].
      apply rnd_ge_f; [apply generic_format_bpow; unfold FLT_exp; lia | ].
      rewrite <- neg_log_density_abs. unfold neg_log_density. pose proof C_range as [Clo _].
      assert (Q : bpow radix2 1026 <= Rabs (B x) * Rabs (B x)).
      { replace 1026%Z with (513 + 513)%Z by reflexivity. rewrite bpow_plus.
        apply Rmult_le_compat; try apply bpow_ge_0; exact Huge. }
      assert (bpow radix2 1026 = 2 * bpow radix2 1025) by (exact (p2 1025)).
      assert (bpow radix2 1025 = 2 * bpow radix2 1024) by (exact (p2 1024)).
      pose proof (bpow_gt_0 radix2 1024). lra.
    + rewrite Rle_bool_false by exact Big.
      destruct (abs_ok x F) as [Fa Ea].
      pose proof (large_correct (b64_abs x) Fa ltac:(rewrite Ea; split; assumption)) as L.
      cbv zeta in L. rewrite Ea, neg_log_density_abs in L. exact L.
Qed.

(** Inside it the result is finite and within [(1/2 + 2^-50)] ulp of
    [ln φ(x) = -S]. *)
Theorem log_norm_pdf_middle x : finite x ->
  bpow radix2 (-27) <= Rabs (B x) <= bpow radix2 500 ->
  finite (log_norm_pdf x) /\
  Rabs (B (log_norm_pdf x) - - neg_log_density (B x))
    <= (/ 2 + bpow radix2 (-50)) * ulp radix2 fexp64 (B (log_norm_pdf x)).
Proof.
  intros F [L U]. destruct (abs_ok x F) as [Fa Ea].
  rewrite (entry_finite x F), Rlt_bool_false by exact L.
  rewrite Rle_bool_false by (apply Rle_lt_trans with (1 := U); apply bpow_lt; lia).
  rewrite Rle_bool_true by exact U.
  assert (R : bpow radix2 (-27) <= B (b64_abs x) <= bpow radix2 500) by (rewrite Ea; split; assumption).
  pose proof (middle_error _ Fa R) as M. pose proof (middle_within _ Fa R) as W.
  destruct (middle_z (b64_abs x)) as [zh zl]. destruct M as [Fh _]. cbn [fst] in *.
  split; [unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fh | ].
  unfold fneg, b64_opp. rewrite B2R_Bopp, ulp_opp.
  rewrite Ea, neg_log_density_abs in W.
  replace (- B zh - - neg_log_density (B x)) with (- (B zh - neg_log_density (B x))) by ring.
  rewrite Rabs_Ropp. exact W.
Qed.

(** And correctly rounded wherever the rounding test passes. *)
Theorem log_norm_pdf_middle_decided x eps v : finite x ->
  bpow radix2 (-27) <= Rabs (B x) <= bpow radix2 500 ->
  finite eps -> bpow radix2 (-80) * (1 + bpow radix2 (-50)) <= B eps <= 1 ->
  decide_with (fst (middle_z (b64_abs x))) (snd (middle_z (b64_abs x))) eps = Some v ->
  log_norm_pdf x = fneg v /\ B (log_norm_pdf x) = - rndF (neg_log_density (B x)).
Proof.
  intros F [L U] Fe He D. destruct (abs_ok x F) as [Fa Ea].
  assert (R : bpow radix2 (-27) <= B (b64_abs x) <= bpow radix2 500) by (rewrite Ea; split; assumption).
  destruct (middle_decided _ Fa R eps v Fe He D) as [Ev Er].
  rewrite Ea, neg_log_density_abs in Er.
  assert (Y : log_norm_pdf x = fneg (fst (middle_z (b64_abs x)))).
  { rewrite (entry_finite x F), Rlt_bool_false by exact L.
    rewrite Rle_bool_false by (apply Rle_lt_trans with (1 := U); apply bpow_lt; lia).
    now rewrite Rle_bool_true by exact U. }
  rewrite Y, Ev. split; [reflexivity | ]. unfold fneg, b64_opp. rewrite B2R_Bopp, Er. reflexivity.
Qed.

(** Every finite result is at most [-C_HI]. *)
Theorem log_norm_pdf_upper x : finite x -> finite (log_norm_pdf x) -> B (log_norm_pdf x) <= - B C_HI.
Proof.
  intros F Fy.
  destruct (Rlt_or_le (Rabs (B x)) (bpow radix2 (-27))) as [Small | NotSmall].
  - rewrite (entry_finite x F), Rlt_bool_true by exact Small.
    unfold fneg, b64_opp. rewrite B2R_Bopp. apply Rle_refl.
  - destruct (Rle_or_lt (Rabs (B x)) (bpow radix2 500)) as [Mid | Big].
    + destruct (abs_ok x F) as [Fa Ea].
      assert (R : bpow radix2 (-27) <= B (b64_abs x) <= bpow radix2 500) by (rewrite Ea; split; assumption).
      pose proof (middle_hi_range _ Fa R) as H.
      rewrite (entry_finite x F), Rlt_bool_false by exact NotSmall.
      rewrite Rle_bool_false by (apply Rle_lt_trans with (1 := Mid); apply bpow_lt; lia).
      rewrite Rle_bool_true by exact Mid. unfold fneg, b64_opp. rewrite B2R_Bopp. lra.
    + pose proof (log_norm_pdf_outer x F (or_intror Big)) as O. cbv zeta in O.
      destruct (Rlt_bool (rndF (neg_log_density (B x))) (bpow radix2 1024)).
      * destruct O as [_ E]. rewrite E. apply Ropp_le_contravar.
        apply rnd_ge_f; [apply C_HI_fmt | ].
        pose proof C_HI_range as [_ C2]. pose proof C_range as [Clo _].
        rewrite <- neg_log_density_abs. unfold neg_log_density.
        assert (Q : bpow radix2 1000 <= Rabs (B x) * Rabs (B x)).
        { replace 1000%Z with (500 + 500)%Z by reflexivity. rewrite bpow_plus.
          apply Rmult_le_compat; try apply bpow_ge_0; lra. }
        assert (2 <= bpow radix2 1000) by (change 2 with (bpow radix2 1); apply bpow_le; lia). lra.
      * rewrite O in Fy. discriminate Fy.
Qed.

(** The result depends on [|x|] only. *)
Theorem log_norm_pdf_symmetric x : is_nan 53 1024 x = false -> log_norm_pdf (b64_opp x) = log_norm_pdf x.
Proof. intros N. destruct x; try discriminate; reflexivity. Qed.

Theorem log_norm_pdf_nan x : is_nan 53 1024 x = true -> log_norm_pdf x = x.
Proof. intros N. destruct x; try discriminate; reflexivity. Qed.

Theorem log_norm_pdf_infinities s : log_norm_pdf (B754_infinity 53 1024 s) = neg_infinity.
Proof. destruct s; vm_compute; reflexivity. Qed.
