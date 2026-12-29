(** The obstacle sweep of [linalg::tridiagonal] (docs/tridiagonal.md, "Obstacle
    solves") on the transcription ([TridiagonalOps.v]):

    - [sweep_above]: the output has the matrix's order and is finite and at or
      above the obstacle;
    - [sweep_free]: where no value falls below its obstacle, the sweep is the back
      substitution of [solve_into];
    - [dominant_pivots], [sign_positive]: a dominant matrix with positive diagonal,
      and a matrix of the sign domain, have positive computed pivots;
    - [obstacle_sound]: an admitted output satisfies the complementarity
      conditions of the original matrix within twice the published bound;
    - [obstacle_refusal]: apart from [Range], only a row whose predecessor the
      sweep raised is refused, and a contact row only with a negative exact
      residual;
    - [obstacle_admitted]: where every row following a raised one is at its
      obstacle with a nonnegative exact residual, only [Range] can refuse. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits Relative.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings UlpOps RoundingCore.
Require Import Exp2 LnEntry IntervalOps TridiagonalOps TridiagonalProofs.
Import ListNotations.
Open Scope R_scope.

Local Instance prec_53_obstacle : Prec_gt_0 53 := eq_refl.

Definition uR_ : R := bpow radix2 (-53).
Definition hR : R := bpow radix2 (-1075).
Notation u := uR_.
Notation h := hR.

Lemma u_small : 0 < u <= / 1000000.
Proof.
  split; [apply bpow_gt_0 |]. unfold uR_. change (bpow radix2 (-53)) with (/ IZR (2 ^ 53)).
  apply Rinv_le; [lra |]. apply IZR_le. lia.
Qed.

Lemma h_small : 0 < h <= u / 1000.
Proof.
  split; [apply bpow_gt_0 |]. unfold hR, uR_.
  replace (-1075)%Z with (-53 + -1022)%Z by lia. rewrite bpow_plus.
  unfold Rdiv. apply Rmult_le_compat_l; [apply bpow_ge_0 |].
  apply Rle_trans with (bpow radix2 (-10)); [apply bpow_le; lia |].
  change (bpow radix2 (-10)) with (/ IZR 1024). apply Rinv_le; [lra | apply IZR_le; lia].
Qed.

(** * One rounding *)

Lemma err_in z : Rabs (rndF z - z) <= u * Rabs z + h.
Proof.
  destruct u_small as [U _], h_small as [H _].
  pose proof (Rmult_le_pos u (Rabs z) (Rlt_le _ _ U) (Rabs_pos _)) as P.
  destruct (Rle_or_lt (bpow radix2 (-1022)) (Rabs z)) as [N | S0].
  - pose proof (rnd_rel z N) as R. change (RoundingCore.RNE z) with (rndF z) in R. unfold uR_ in *. lra.
  - pose proof (error_le_half_ulp radix2 (FLT_exp (-1074) 53) (fun n => negb (Z.even n)) z) as E.
    assert (Q : ulp radix2 (FLT_exp (-1074) 53) z = bpow radix2 (-1074)).
    { apply ulp_FLT_small; [exact (eq_refl : Prec_gt_0 53) |].
      apply Rlt_le_trans with (1 := S0). apply bpow_le. lia. }
    assert (Rabs (rndF z - z) <= h).
    { apply Rle_trans with (1 := E). rewrite Q. unfold hR. replace (-1074)%Z with (1 + -1075)%Z by lia.
      rewrite bpow_plus. change (bpow radix2 1) with 2. lra. }
    lra.
Qed.

Lemma err_out z : Rabs (rndF z - z) <= u * Rabs (rndF z) + h.
Proof.
  destruct u_small as [U _], h_small as [H _].
  pose proof (Rmult_le_pos u (Rabs (rndF z)) (Rlt_le _ _ U) (Rabs_pos _)) as P.
  destruct (Rle_or_lt (bpow radix2 (-1022)) (Rabs z)) as [N | S0].
  - pose proof (relative_error_N_FLT_round radix2 (-1074) 53 eq_refl (fun n => negb (Z.even n)) z) as R.
    change (-1074 + 53 - 1)%Z with (-1022)%Z in R. specialize (R N).
    assert (Half : / 2 * bpow radix2 (- (53) + 1) = u).
    { change (- (53) + 1)%Z with (1 + -53)%Z. unfold uR_. rewrite bpow_plus. change (bpow radix2 1) with 2. field. }
    rewrite Half in R. change (RoundingCore.RNE z) with (rndF z) in R. lra.
  - pose proof (error_le_half_ulp radix2 (FLT_exp (-1074) 53) (fun n => negb (Z.even n)) z) as E.
    assert (Q : ulp radix2 (FLT_exp (-1074) 53) z = bpow radix2 (-1074)).
    { apply ulp_FLT_small; [exact (eq_refl : Prec_gt_0 53) |].
      apply Rlt_le_trans with (1 := S0). apply bpow_le. lia. }
    assert (Rabs (rndF z - z) <= h).
    { apply Rle_trans with (1 := E). rewrite Q. unfold hR. replace (-1074)%Z with (1 + -1075)%Z by lia.
      rewrite bpow_plus. change (bpow radix2 1) with 2. lra. }
    lra.
Qed.

Lemma rn_low z : 0 <= z -> (1 - u) * z - h <= rndF z.
Proof.
  intros Z0. pose proof (err_in z) as E. rewrite (Rabs_pos_eq z Z0) in E.
  apply Rabs_le_inv in E. lra.
Qed.

Lemma rn_high z : 0 <= z -> rndF z <= (1 + u) * z + h.
Proof.
  intros Z0. pose proof (err_in z) as E. rewrite (Rabs_pos_eq z Z0) in E.
  apply Rabs_le_inv in E. lra.
Qed.

Lemma rn_nonneg z : 0 <= z -> 0 <= rndF z.
Proof. intros Z0. apply round_ge_generic; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | apply generic_format_0 | exact Z0]. Qed.

(** * One row in real arithmetic *)

(** The factorization, forward and back recurrences around row [i], each value the
    nearest binary64 of its operation: [x1], [x2], [x3] are the outputs of rows
    [i-1], [i] and [i+1], [y1], [y2] forward values, [c1], [c2] normalized uppers,
    [p] the pivot. Absent neighbours are zeros. *)
Section Row.
Variables lo di up b p c1 c2 t s w y1 y2 x1 x2 x3 : R.
Hypothesis Ht : t = rndF (lo * c1).
Hypothesis Hp : p = rndF (di - t).
Hypothesis Hc : Rabs (c2 - up / p) <= u * Rabs c2 + h.
Hypothesis Hs : s = rndF (lo * y1).
Hypothesis Hw : w = rndF (b - s).
Hypothesis Hy : y2 = rndF (w / p).
Hypothesis Np : p <> 0.

Definition M1 := Rabs x1 + Rabs c1 * Rabs x2.
Definition M2 := Rabs x2 + Rabs c2 * Rabs x3.
Definition M := Rabs lo * M1 + Rabs p * M2.
Definition S_ := (1 + Rabs lo + Rabs p) * (1 + Rabs x1 + Rabs x2 + Rabs x3).
Definition residual := lo * x1 + di * x2 + up * x3 - b.

Lemma M1_nonneg : 0 <= M1.
Proof. unfold M1. pose proof (Rmult_le_pos _ _ (Rabs_pos c1) (Rabs_pos x2)). pose proof (Rabs_pos x1). lra. Qed.
Lemma M2_nonneg : 0 <= M2.
Proof. unfold M2. pose proof (Rmult_le_pos _ _ (Rabs_pos c2) (Rabs_pos x3)). pose proof (Rabs_pos x2). lra. Qed.
Lemma M_nonneg : 0 <= M.
Proof.
  unfold M. pose proof (Rmult_le_pos _ _ (Rabs_pos lo) M1_nonneg).
  pose proof (Rmult_le_pos _ _ (Rabs_pos p) M2_nonneg). lra.
Qed.

(** The scale [S_] dominates every term the underflow errors multiply. *)
Lemma scale_terms :
  1 + Rabs lo + Rabs p + Rabs x2 + Rabs x3 + Rabs p * Rabs x3 + Rabs p * Rabs x2 + Rabs lo * Rabs x1 <= S_.
Proof.
  unfold S_. pose proof (Rabs_pos lo) as A. pose proof (Rabs_pos p) as B0. pose proof (Rabs_pos x1) as C.
  pose proof (Rabs_pos x2) as D. pose proof (Rabs_pos x3) as E.
  pose proof (Rmult_le_pos _ _ A C). pose proof (Rmult_le_pos _ _ A D). pose proof (Rmult_le_pos _ _ A E).
  pose proof (Rmult_le_pos _ _ B0 C). pose proof (Rmult_le_pos _ _ B0 D). pose proof (Rmult_le_pos _ _ B0 E).
  replace ((1 + Rabs lo + Rabs p) * (1 + Rabs x1 + Rabs x2 + Rabs x3)) with
    (1 + Rabs x1 + Rabs x2 + Rabs x3 + Rabs lo + Rabs lo * Rabs x1 + Rabs lo * Rabs x2 + Rabs lo * Rabs x3
     + Rabs p + Rabs p * Rabs x1 + Rabs p * Rabs x2 + Rabs p * Rabs x3) by ring.
  lra.
Qed.

Lemma di_error : Rabs (di - (p + lo * c1)) <= u * (Rabs lo * Rabs c1) + u * Rabs p + 2 * h.
Proof.
  pose proof (err_out (di - t)) as E1. rewrite <- Hp in E1.
  pose proof (err_in (lo * c1)) as E2. rewrite <- Ht, Rabs_mult in E2.
  replace (di - (p + lo * c1)) with (- (p - (di - t)) + (t - lo * c1)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra.
Qed.

Lemma up_error : Rabs (up - p * c2) <= u * (Rabs p * Rabs c2) + h * Rabs p.
Proof.
  replace (up - p * c2) with (- (p * (c2 - up / p))) by (field; exact Np).
  rewrite Rabs_Ropp, Rabs_mult.
  apply Rle_trans with (Rabs p * (u * Rabs c2 + h)); [apply Rmult_le_compat_l; [apply Rabs_pos | exact Hc] |].
  apply Req_le. ring.
Qed.

(** A back step that raised nothing. *)
Definition unraised (y c x x' : R) : Prop := x = rndF (y - rndF (c * x')).

Lemma unraised_error y c x x' : unraised y c x x' ->
  Rabs (y - (x + c * x')) <= u * (Rabs x + Rabs c * Rabs x') + 2 * h.
Proof.
  intros E. pose proof (err_out (y - rndF (c * x'))) as E1. rewrite <- E in E1.
  pose proof (err_in (c * x')) as E2. rewrite Rabs_mult in E2.
  replace (y - (x + c * x')) with (- (x - (y - rndF (c * x'))) + (rndF (c * x') - c * x')) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra.
Qed.

Lemma abs_from y z e : Rabs (y - z) <= e -> Rabs y <= Rabs z + e.
Proof. intros H0. replace y with (z + (y - z)) at 1 by ring. apply Rle_trans with (1 := Rabs_triang _ _). lra. Qed.

Lemma residual_split : residual =
  lo * (x1 + c1 * x2 - y1) + p * (x2 + c2 * x3 - y2) + (di - (p + lo * c1)) * x2 + (up - p * c2) * x3
  - (s - lo * y1) - (w - p * y2) - ((b - s) - w).
Proof. unfold residual. ring. Qed.

(** [u] times a nonnegative quantity is a millionth of it at most. *)
Lemma uu z : 0 <= z -> 0 <= u * z /\ u * (u * z) <= / 1000000 * (u * z).
Proof.
  intros Z0. destruct u_small as [U V]. assert (0 <= u * z) by (apply Rmult_le_pos; lra).
  split; [assumption | apply Rmult_le_compat_r; assumption].
Qed.

Lemma hu z : 0 <= z -> 0 <= h * z /\ u * (h * z) <= / 1000000 * (h * z).
Proof.
  intros Z0. destruct u_small as [U V], h_small as [H _].
  assert (0 <= h * z) by (apply Rmult_le_pos; lra).
  split; [assumption | apply Rmult_le_compat_r; assumption].
Qed.

(** The residual when neither this row's step nor its predecessor's raised. *)
Theorem residual_unraised : unraised y1 c1 x1 x2 -> unraised y2 c2 x2 x3 ->
  Rabs residual <= 501 / 100 * (u * M) + 32 / 10 * (h * S_).
Proof.
  intros U1 U2.
  pose proof (unraised_error _ _ _ _ U1) as E1. pose proof (unraised_error _ _ _ _ U2) as E2.
  change (Rabs x1 + Rabs c1 * Rabs x2) with M1 in E1. change (Rabs x2 + Rabs c2 * Rabs x3) with M2 in E2.
  destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  pose proof (Rabs_pos lo) as Al. pose proof (Rabs_pos p) as Ap. pose proof (Rabs_pos x2) as A2.
  pose proof (Rabs_pos x3) as A3. pose proof M1_nonneg as N1. pose proof M2_nonneg as N2.
  assert (X1 : Rabs (x1 + c1 * x2) <= M1).
  { apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_mult. unfold M1. lra. }
  assert (X2 : Rabs (x2 + c2 * x3) <= M2).
  { apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_mult. unfold M2. lra. }
  assert (Y1 : Rabs y1 <= M1 + (u * M1 + 2 * h)).
  { apply Rle_trans with (1 := abs_from _ _ _ E1). lra. }
  assert (Y2 : Rabs y2 <= M2 + (u * M2 + 2 * h)).
  { apply Rle_trans with (1 := abs_from _ _ _ E2). lra. }
  assert (T1 : Rabs (lo * (x1 + c1 * x2 - y1)) <= u * (Rabs lo * M1) + 2 * (h * Rabs lo)).
  { rewrite Rabs_mult. replace (x1 + c1 * x2 - y1) with (- (y1 - (x1 + c1 * x2))) by ring. rewrite Rabs_Ropp.
    apply Rle_trans with (Rabs lo * (u * M1 + 2 * h)); [apply Rmult_le_compat_l; assumption | apply Req_le; ring]. }
  assert (T2 : Rabs (p * (x2 + c2 * x3 - y2)) <= u * (Rabs p * M2) + 2 * (h * Rabs p)).
  { rewrite Rabs_mult. replace (x2 + c2 * x3 - y2) with (- (y2 - (x2 + c2 * x3))) by ring. rewrite Rabs_Ropp.
    apply Rle_trans with (Rabs p * (u * M2 + 2 * h)); [apply Rmult_le_compat_l; assumption | apply Req_le; ring]. }
  assert (T34 : Rabs ((di - (p + lo * c1)) * x2) + Rabs ((up - p * c2) * x3)
                <= u * (Rabs lo * (Rabs c1 * Rabs x2)) + u * (Rabs p * M2) + 2 * (h * Rabs x2) + h * (Rabs p * Rabs x3)).
  { rewrite !Rabs_mult.
    pose proof (Rmult_le_compat_r _ _ _ A2 di_error) as D.
    pose proof (Rmult_le_compat_r _ _ _ A3 up_error) as F. unfold M2.
    replace (u * (Rabs lo * (Rabs c1 * Rabs x2)) + u * (Rabs p * (Rabs x2 + Rabs c2 * Rabs x3))
             + 2 * (h * Rabs x2) + h * (Rabs p * Rabs x3))
      with ((u * (Rabs lo * Rabs c1) + u * Rabs p + 2 * h) * Rabs x2
            + (u * (Rabs p * Rabs c2) + h * Rabs p) * Rabs x3) by ring.
    lra. }
  assert (C1 : u * (Rabs lo * (Rabs c1 * Rabs x2)) <= u * (Rabs lo * M1)).
  { apply Rmult_le_compat_l; [lra |]. apply Rmult_le_compat_l; [assumption |].
    unfold M1. pose proof (Rabs_pos x1). lra. }
  assert (T5 : Rabs (s - lo * y1) <= u * (Rabs lo * (M1 + (u * M1 + 2 * h))) + h).
  { pose proof (err_in (lo * y1)) as E. rewrite <- Hs, Rabs_mult in E.
    apply Rle_trans with (1 := E). apply Rplus_le_compat_r. apply Rmult_le_compat_l; [lra |].
    apply Rmult_le_compat_l; assumption. }
  assert (T6 : Rabs (w - p * y2) <= u * (Rabs p * (M2 + (u * M2 + 2 * h))) + h * Rabs p).
  { replace (w - p * y2) with (- (p * (y2 - w / p))) by (field; exact Np). rewrite Rabs_Ropp, Rabs_mult.
    pose proof (err_out (w / p)) as E. rewrite <- Hy in E.
    apply Rle_trans with (Rabs p * (u * Rabs y2 + h)); [apply Rmult_le_compat_l; assumption |].
    replace (u * (Rabs p * (M2 + (u * M2 + 2 * h))) + h * Rabs p)
      with (Rabs p * (u * (M2 + (u * M2 + 2 * h)) + h)) by ring.
    apply Rmult_le_compat_l; [assumption |]. apply Rplus_le_compat_r. apply Rmult_le_compat_l; lra. }
  assert (W : Rabs w <= Rabs p * (M2 + (u * M2 + 2 * h))
                        + (u * (Rabs p * (M2 + (u * M2 + 2 * h))) + h * Rabs p)).
  { apply Rle_trans with (1 := abs_from _ _ _ T6). apply Rplus_le_compat_r. rewrite Rabs_mult.
    apply Rmult_le_compat_l; assumption. }
  assert (T7 : Rabs (b - s - w) <= u * (Rabs p * (M2 + (u * M2 + 2 * h))
                        + (u * (Rabs p * (M2 + (u * M2 + 2 * h))) + h * Rabs p)) + h).
  { pose proof (err_out (b - s)) as E. rewrite <- Hw in E.
    replace (b - s - w) with (- (w - (b - s))) by ring. rewrite Rabs_Ropp.
    apply Rle_trans with (1 := E). apply Rplus_le_compat_r. apply Rmult_le_compat_l; lra. }
  assert (Sum : Rabs residual <=
     Rabs (lo * (x1 + c1 * x2 - y1)) + Rabs (p * (x2 + c2 * x3 - y2)) + Rabs ((di - (p + lo * c1)) * x2)
     + Rabs ((up - p * c2) * x3) + Rabs (s - lo * y1) + Rabs (w - p * y2) + Rabs (b - s - w)).
  { rewrite residual_split.
    repeat (apply Rle_trans with (1 := Rabs_triang _ _); rewrite ?Rabs_Ropp; apply Rplus_le_compat_r).
    apply Rle_refl. }
  pose proof (Rmult_le_pos _ _ Al N1) as LM. pose proof (Rmult_le_pos _ _ Ap N2) as PM.
  destruct (uu _ LM) as [a1 a2]. destruct (uu _ PM) as [a3 a4].
  destruct (hu _ Al) as [b1 b2]. destruct (hu _ Ap) as [b3 b4].
  assert (a5 : u * (u * (u * (Rabs p * M2))) <= / 1000000 * (u * (Rabs p * M2))).
  { apply Rle_trans with (u * (u * (Rabs p * M2))).
    - rewrite <- (Rmult_1_l (u * (u * (Rabs p * M2)))) at 2. apply Rmult_le_compat_r; [| lra].
      apply Rmult_le_pos; lra.
    - exact a4. }
  assert (b5 : u * (u * (h * Rabs p)) <= / 1000000 * (h * Rabs p)).
  { apply Rle_trans with (u * (h * Rabs p)).
    - rewrite <- (Rmult_1_l (u * (h * Rabs p))) at 2. apply Rmult_le_compat_r; [| lra].
      apply Rmult_le_pos; lra.
    - exact b4. }
  pose proof scale_terms as Sc.
  pose proof (Rmult_le_compat_l h _ _ (Rlt_le _ _ Hp0) Sc) as Sh.
  rewrite !Rmult_plus_distr_l, !Rmult_1_r in Sh.
  destruct (hu _ A2) as [b6 _]. destruct (hu _ A3) as [b7 _].
  destruct (hu _ (Rmult_le_pos _ _ Ap A3)) as [b8 _]. destruct (hu _ (Rmult_le_pos _ _ Ap A2)) as [b9 _].
  destruct (hu _ (Rmult_le_pos _ _ Al (Rabs_pos x1))) as [b10 _].
  unfold M. rewrite Rmult_plus_distr_l.
  rewrite !Rmult_plus_distr_l in T5, T6, T7.
  replace (u * (Rabs lo * M1) + u * (Rabs lo * (u * M1)) + u * (Rabs lo * (2 * h)) + h) with
    (u * (Rabs lo * M1) + u * (u * (Rabs lo * M1)) + 2 * (u * (h * Rabs lo)) + h) in T5 by ring.
  replace (u * (Rabs p * M2) + u * (Rabs p * (u * M2)) + u * (Rabs p * (2 * h)) + h * Rabs p) with
    (u * (Rabs p * M2) + u * (u * (Rabs p * M2)) + 2 * (u * (h * Rabs p)) + h * Rabs p) in T6 by ring.
  match type of T7 with _ <= ?e + h =>
    replace e with (u * (Rabs p * M2) + 2 * (u * (u * (Rabs p * M2))) + u * (u * (u * (Rabs p * M2)))
       + 2 * (u * (h * Rabs p)) + 2 * (u * (u * (h * Rabs p))) + u * (h * Rabs p)) in T7 by ring end.
  lra.
Qed.

(** The residual from below when this row's step raised the value, over a
    positive pivot, and its predecessor's did not. *)
Theorem residual_raised : unraised y1 c1 x1 x2 -> 0 < p -> rndF (y2 - rndF (c2 * x3)) < x2 ->
  fmtF x2 ->
  - (502 / 100 * (u * M) + 203 / 100 * (u * Rabs b) + 32 / 10 * (h * S_)) <= residual.
Proof.
  intros U1 Pp Lt Fx.
  pose proof (unraised_error _ _ _ _ U1) as E1.
  change (Rabs x1 + Rabs c1 * Rabs x2) with M1 in E1.
  destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  pose proof (Rabs_pos lo) as Al. pose proof (Rabs_pos p) as Ap. pose proof (Rabs_pos x2) as A2.
  pose proof (Rabs_pos x3) as A3. pose proof M1_nonneg as N1. pose proof M2_nonneg as N2.
  pose proof (Rabs_pos b) as Ab.
  assert (Below : y2 - rndF (c2 * x3) < x2).
  { destruct (Rlt_or_le (y2 - rndF (c2 * x3)) x2) as [Q | Q]; [exact Q |]. exfalso.
    apply (Rlt_not_le _ _ Lt). apply round_ge_generic;
      [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | exact Fx | exact Q]. }
  assert (Q : Rabs (rndF (c2 * x3) - c2 * x3) <= u * (Rabs c2 * Rabs x3) + h).
  { pose proof (err_in (c2 * x3)) as E. rewrite Rabs_mult in E. exact E. }
  assert (T2 : - (u * (Rabs p * (Rabs c2 * Rabs x3)) + h * Rabs p) <= p * (x2 + c2 * x3 - y2)).
  { assert (L : - (u * (Rabs c2 * Rabs x3) + h) <= x2 + c2 * x3 - y2).
    { apply Rabs_le_inv in Q. lra. }
    apply Rmult_le_compat_l with (r := p) in L; [| lra].
    rewrite (Rabs_pos_eq p) in * by lra.
    replace (- (u * (p * (Rabs c2 * Rabs x3)) + h * p)) with (p * - (u * (Rabs c2 * Rabs x3) + h)) by ring.
    exact L. }
  assert (X1 : Rabs (x1 + c1 * x2) <= M1).
  { apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_mult. unfold M1. lra. }
  assert (Y1 : Rabs y1 <= M1 + (u * M1 + 2 * h)).
  { apply Rle_trans with (1 := abs_from _ _ _ E1). lra. }
  assert (T1 : Rabs (lo * (x1 + c1 * x2 - y1)) <= u * (Rabs lo * M1) + 2 * (h * Rabs lo)).
  { rewrite Rabs_mult. replace (x1 + c1 * x2 - y1) with (- (y1 - (x1 + c1 * x2))) by ring. rewrite Rabs_Ropp.
    apply Rle_trans with (Rabs lo * (u * M1 + 2 * h)); [apply Rmult_le_compat_l; assumption | apply Req_le; ring]. }
  assert (T34 : Rabs ((di - (p + lo * c1)) * x2) + Rabs ((up - p * c2) * x3)
                <= u * (Rabs lo * (Rabs c1 * Rabs x2)) + u * (Rabs p * M2) + 2 * (h * Rabs x2) + h * (Rabs p * Rabs x3)).
  { rewrite !Rabs_mult.
    pose proof (Rmult_le_compat_r _ _ _ A2 di_error) as D.
    pose proof (Rmult_le_compat_r _ _ _ A3 up_error) as F. unfold M2.
    replace (u * (Rabs lo * (Rabs c1 * Rabs x2)) + u * (Rabs p * (Rabs x2 + Rabs c2 * Rabs x3))
             + 2 * (h * Rabs x2) + h * (Rabs p * Rabs x3))
      with ((u * (Rabs lo * Rabs c1) + u * Rabs p + 2 * h) * Rabs x2
            + (u * (Rabs p * Rabs c2) + h * Rabs p) * Rabs x3) by ring.
    lra. }
  assert (C1 : u * (Rabs lo * (Rabs c1 * Rabs x2)) <= u * (Rabs lo * M1)).
  { apply Rmult_le_compat_l; [lra |]. apply Rmult_le_compat_l; [assumption |].
    unfold M1. pose proof (Rabs_pos x1). lra. }
  assert (C2 : u * (Rabs p * (Rabs c2 * Rabs x3)) <= u * (Rabs p * M2)).
  { apply Rmult_le_compat_l; [lra |]. apply Rmult_le_compat_l; [assumption |].
    unfold M2. lra. }
  assert (T5 : Rabs (s - lo * y1) <= u * (Rabs lo * (M1 + (u * M1 + 2 * h))) + h).
  { pose proof (err_in (lo * y1)) as E. rewrite <- Hs, Rabs_mult in E.
    apply Rle_trans with (1 := E). apply Rplus_le_compat_r. apply Rmult_le_compat_l; [lra |].
    apply Rmult_le_compat_l; assumption. }
  (* Without a bound on [y2] through [x2], bound the forward terms through [b]. *)
  assert (S1 : Rabs s <= Rabs lo * (M1 + (u * M1 + 2 * h)) + (u * (Rabs lo * (M1 + (u * M1 + 2 * h))) + h)).
  { apply Rle_trans with (1 := abs_from _ _ _ T5). apply Rplus_le_compat_r. rewrite Rabs_mult.
    apply Rmult_le_compat_l; assumption. }
  assert (Ew : Rabs (b - s - w) <= u * Rabs w + h).
  { pose proof (err_out (b - s)) as E. rewrite <- Hw in E.
    replace (b - s - w) with (- (w - (b - s))) by ring. rewrite Rabs_Ropp. exact E. }
  assert (Wb : Rabs w <= Rabs b + Rabs s + (u * Rabs w + h)).
  { replace w with (b + - s + - (b - s - w)) at 1 by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp.
    apply Rplus_le_compat; [| exact Ew]. apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
  assert (Ey : Rabs (w - p * y2) <= u * (Rabs p * Rabs y2) + h * Rabs p).
  { replace (w - p * y2) with (- (p * (y2 - w / p))) by (field; exact Np). rewrite Rabs_Ropp, Rabs_mult.
    pose proof (err_out (w / p)) as E. rewrite <- Hy in E.
    apply Rle_trans with (Rabs p * (u * Rabs y2 + h)); [apply Rmult_le_compat_l; assumption | apply Req_le; ring]. }
  assert (Yb : Rabs p * Rabs y2 <= Rabs w + (u * (Rabs p * Rabs y2) + h * Rabs p)).
  { rewrite <- Rabs_mult. replace (p * y2) with (w + - (w - p * y2)) at 1 by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp, Rabs_mult. lra. }
  pose proof (Rmult_le_pos _ _ Al N1) as LM. pose proof (Rmult_le_pos _ _ Ap N2) as PM.
  destruct (uu _ LM) as [a1 a2]. destruct (uu _ PM) as [a3 a4]. destruct (uu _ Ab) as [a5 a6].
  destruct (hu _ Al) as [b1 b2]. destruct (hu _ Ap) as [b3 b4].
  assert (S2 : Rabs s <= 1000003 / 1000000 * (Rabs lo * M1) + 3 * (h * Rabs lo) + h).
  { assert (a7 : u * (u * (Rabs lo * M1)) <= / 1000000 * (Rabs lo * M1) * / 1000000).
    { apply Rle_trans with (1 := a2). rewrite (Rmult_comm (_ * _) (/ 1000000)).
      apply Rmult_le_compat_l; [lra |]. apply Rmult_le_compat_r; assumption. }
    assert (a8 : u * (Rabs lo * M1) <= / 1000000 * (Rabs lo * M1)) by (apply Rmult_le_compat_r; assumption).
    rewrite !Rmult_plus_distr_l in S1.
    replace (u * (Rabs lo * M1) + u * (Rabs lo * (u * M1)) + u * (Rabs lo * (2 * h))) with
      (u * (Rabs lo * M1) + u * (u * (Rabs lo * M1)) + 2 * (u * (h * Rabs lo))) in S1 by ring.
    replace (Rabs lo * (u * M1)) with (u * (Rabs lo * M1)) in S1 by ring.
    replace (Rabs lo * (2 * h)) with (2 * (h * Rabs lo)) in S1 by ring.
    lra. }
  pose proof (Rabs_pos w) as Aw. pose proof (Rmult_le_pos _ _ Ap (Rabs_pos y2)) as PY.
  assert (uW : u * Rabs w <= / 1000000 * Rabs w) by (apply Rmult_le_compat_r; assumption).
  assert (uPY : u * (Rabs p * Rabs y2) <= / 1000000 * (Rabs p * Rabs y2)) by (apply Rmult_le_compat_r; assumption).
  assert (W2 : Rabs w <= 100001 / 100000 * (Rabs b + 1000003 / 1000000 * (Rabs lo * M1) + 3 * (h * Rabs lo) + 2 * h)) by lra.
  assert (PY2 : Rabs p * Rabs y2 <= 100001 / 100000 * (Rabs w + h * Rabs p)) by lra.
  assert (Total : Rabs w + Rabs p * Rabs y2 <=
     20001 / 10000 * (Rabs b + Rabs lo * M1) + 7 * (h * Rabs lo) + 5 * h + 2 * (h * Rabs p)) by lra.
  assert (Err : Rabs (w - p * y2) + Rabs (b - s - w) <=
     20001 / 10000 * (u * Rabs b + u * (Rabs lo * M1)) + 7 * (u * (h * Rabs lo)) + 5 * (u * h)
     + 2 * (u * (h * Rabs p)) + h * Rabs p + h).
  { apply Rmult_le_compat_l with (r := u) in Total; [| lra].
    rewrite !Rmult_plus_distr_l in Total.
    replace (u * (20001 / 10000 * Rabs b) ) with (20001 / 10000 * (u * Rabs b)) in * by ring.
    lra. }
  assert (uh : u * h <= / 1000000 * h) by (apply Rmult_le_compat_r; lra).
  pose proof scale_terms as Sc.
  pose proof (Rmult_le_compat_l h _ _ (Rlt_le _ _ Hp0) Sc) as Sh.
  rewrite !Rmult_plus_distr_l, !Rmult_1_r in Sh.
  destruct (hu _ A2) as [b6 _]. destruct (hu _ A3) as [b7 _].
  destruct (hu _ (Rmult_le_pos _ _ Ap A3)) as [b8 _]. destruct (hu _ (Rmult_le_pos _ _ Ap A2)) as [b9 _].
  destruct (hu _ (Rmult_le_pos _ _ Al (Rabs_pos x1))) as [b10 _].
  rewrite !Rmult_plus_distr_l in T5.
  replace (u * (Rabs lo * M1) + u * (Rabs lo * (u * M1)) + u * (Rabs lo * (2 * h)) + h) with
    (u * (Rabs lo * M1) + u * (u * (Rabs lo * M1)) + 2 * (u * (h * Rabs lo)) + h) in T5 by ring.
  assert (Sum : p * (x2 + c2 * x3 - y2)
     - (Rabs (lo * (x1 + c1 * x2 - y1)) + Rabs ((di - (p + lo * c1)) * x2)
        + Rabs ((up - p * c2) * x3) + Rabs (s - lo * y1) + (Rabs (w - p * y2) + Rabs (b - s - w)))
     <= residual).
  { rewrite residual_split.
    pose proof (Rle_abs (- (lo * (x1 + c1 * x2 - y1)))) as r1. rewrite Rabs_Ropp in r1.
    pose proof (Rle_abs (- ((di - (p + lo * c1)) * x2))) as r2. rewrite Rabs_Ropp in r2.
    pose proof (Rle_abs (- ((up - p * c2) * x3))) as r3. rewrite Rabs_Ropp in r3.
    pose proof (Rle_abs (s - lo * y1)) as r4. pose proof (Rle_abs (w - p * y2)) as r5.
    pose proof (Rle_abs (b - s - w)) as r6. lra. }
  unfold M. rewrite Rmult_plus_distr_l. lra.
Qed.

(** The check's evaluation of the residual. *)
Variables a1 a2 a3 s1 s2 rr : R.
Hypothesis Ha1 : a1 = rndF (lo * x1).
Hypothesis Ha2 : a2 = rndF (di * x2).
Hypothesis Ha3 : a3 = rndF (up * x3).
Hypothesis Hs1 : s1 = rndF (a1 + a2).
Hypothesis Hs2 : s2 = rndF (s1 + a3).
Hypothesis Hrr : rr = rndF (s2 - b).

Lemma coefficient_terms :
  Rabs (lo * x1) + Rabs (di * x2) + Rabs (up * x3) <= (1 + u) * M + 2 * (h * S_).
Proof.
  destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  pose proof (Rabs_pos lo) as Al. pose proof (Rabs_pos p) as Ap. pose proof (Rabs_pos x1) as A1.
  pose proof (Rabs_pos x2) as A2. pose proof (Rabs_pos x3) as A3. pose proof (Rabs_pos c1) as C1.
  pose proof (Rabs_pos c2) as C2.
  assert (D : Rabs di <= (1 + u) * (Rabs p + Rabs lo * Rabs c1) + 2 * h).
  { apply Rle_trans with (1 := abs_from _ _ _ di_error).
    pose proof (Rabs_triang p (lo * c1)) as T. rewrite Rabs_mult in T. lra. }
  assert (U : Rabs up <= (1 + u) * (Rabs p * Rabs c2) + h * Rabs p).
  { apply Rle_trans with (1 := abs_from _ _ _ up_error). rewrite Rabs_mult. lra. }
  rewrite !Rabs_mult.
  pose proof (Rmult_le_compat_r _ _ _ A2 D) as D2. pose proof (Rmult_le_compat_r _ _ _ A3 U) as U3.
  assert (L1 : Rabs lo * Rabs x1 <= (1 + u) * (Rabs lo * Rabs x1)).
  { rewrite <- (Rmult_1_l (Rabs lo * Rabs x1)) at 1. apply Rmult_le_compat_r; [apply Rmult_le_pos; assumption | lra]. }
  pose proof scale_terms as Sc.
  pose proof (Rmult_le_compat_l h _ _ (Rlt_le _ _ Hp0) Sc) as Sh.
  rewrite !Rmult_plus_distr_l, !Rmult_1_r in Sh.
  destruct (hu _ Al) as [b1 _]. destruct (hu _ Ap) as [b3 _]. destruct (hu _ A2) as [b6 _]. destruct (hu _ A3) as [b7 _].
  destruct (hu _ (Rmult_le_pos _ _ Ap A3)) as [b8 _]. destruct (hu _ (Rmult_le_pos _ _ Ap A2)) as [b9 _].
  destruct (hu _ (Rmult_le_pos _ _ Al A1)) as [b10 _].
  unfold M, M1, M2. lra.
Qed.

Theorem residual_evaluation :
  Rabs (rr - residual) <= 402 / 100 * (u * (M + Rabs b)) + 61 / 10 * (h * S_).
Proof.
  destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  set (A := Rabs (lo * x1)). set (B0 := Rabs (di * x2)). set (C := Rabs (up * x3)). set (D := Rabs b).
  assert (PA : 0 <= A) by apply Rabs_pos. assert (PB : 0 <= B0) by apply Rabs_pos.
  assert (PC : 0 <= C) by apply Rabs_pos. assert (PD : 0 <= D) by apply Rabs_pos.
  assert (E1 : Rabs (a1 - lo * x1) <= u * A + h) by (rewrite Ha1; apply err_in).
  assert (E2 : Rabs (a2 - di * x2) <= u * B0 + h) by (rewrite Ha2; apply err_in).
  assert (E3 : Rabs (a3 - up * x3) <= u * C + h) by (rewrite Ha3; apply err_in).
  assert (V1 : Rabs a1 <= A + (u * A + h)) by (apply (abs_from _ _ _ E1)).
  assert (V2 : Rabs a2 <= B0 + (u * B0 + h)) by (apply (abs_from _ _ _ E2)).
  assert (V3 : Rabs a3 <= C + (u * C + h)) by (apply (abs_from _ _ _ E3)).
  assert (F1 : Rabs (s1 - (a1 + a2)) <= u * (Rabs a1 + Rabs a2) + h).
  { rewrite Hs1. apply Rle_trans with (1 := err_in _). apply Rplus_le_compat_r.
    apply Rmult_le_compat_l; [lra | apply Rabs_triang]. }
  assert (W1 : Rabs s1 <= Rabs a1 + Rabs a2 + (u * (Rabs a1 + Rabs a2) + h)).
  { apply Rle_trans with (1 := abs_from _ _ _ F1). apply Rplus_le_compat_r. apply Rabs_triang. }
  assert (F2 : Rabs (s2 - (s1 + a3)) <= u * (Rabs s1 + Rabs a3) + h).
  { rewrite Hs2. apply Rle_trans with (1 := err_in _). apply Rplus_le_compat_r.
    apply Rmult_le_compat_l; [lra | apply Rabs_triang]. }
  assert (W2 : Rabs s2 <= Rabs s1 + Rabs a3 + (u * (Rabs s1 + Rabs a3) + h)).
  { apply Rle_trans with (1 := abs_from _ _ _ F2). apply Rplus_le_compat_r. apply Rabs_triang. }
  assert (F3 : Rabs (rr - (s2 - b)) <= u * (Rabs s2 + D) + h).
  { rewrite Hrr. apply Rle_trans with (1 := err_in _). apply Rplus_le_compat_r.
    apply Rmult_le_compat_l; [lra |]. unfold Rminus. apply Rle_trans with (1 := Rabs_triang _ _).
    rewrite Rabs_Ropp. apply Rle_refl. }
  assert (Sum : Rabs (rr - residual) <=
     Rabs (rr - (s2 - b)) + Rabs (s2 - (s1 + a3)) + Rabs (s1 - (a1 + a2))
     + Rabs (a1 - lo * x1) + Rabs (a2 - di * x2) + Rabs (a3 - up * x3)).
  { replace (rr - residual) with
      ((rr - (s2 - b)) + (s2 - (s1 + a3)) + (s1 - (a1 + a2)) + (a1 - lo * x1) + (a2 - di * x2) + (a3 - up * x3))
      by (unfold residual; ring).
    repeat (apply Rle_trans with (1 := Rabs_triang _ _); apply Rplus_le_compat_r). apply Rle_refl. }
  (* Chain the intermediate magnitudes down to the exact terms. *)
  assert (small : forall z, 0 <= z -> u * z <= / 1000000 * z) by (intros; apply Rmult_le_compat_r; assumption).
  pose proof (Rabs_pos a1) as q1. pose proof (Rabs_pos a2) as q2. pose proof (Rabs_pos a3) as q3.
  pose proof (Rabs_pos s1) as q4. pose proof (Rabs_pos s2) as q5.
  assert (uh : u * h <= / 1000000 * h) by (apply small; lra).
  assert (V1' : Rabs a1 <= 1000001 / 1000000 * A + h) by (pose proof (small A PA); lra).
  assert (V2' : Rabs a2 <= 1000001 / 1000000 * B0 + h) by (pose proof (small B0 PB); lra).
  assert (V3' : Rabs a3 <= 1000001 / 1000000 * C + h) by (pose proof (small C PC); lra).
  assert (W1' : Rabs s1 <= 1000003 / 1000000 * (A + B0) + 4 * h).
  { pose proof (small (Rabs a1 + Rabs a2) ltac:(lra)). lra. }
  assert (W2' : Rabs s2 <= 1000005 / 1000000 * (A + B0 + C) + 7 * h).
  { pose proof (small (Rabs s1 + Rabs a3) ltac:(lra)). lra. }
  assert (G1 : u * (Rabs a1 + Rabs a2) <= u * (1000001 / 1000000 * (A + B0) + 2 * h)) by (apply Rmult_le_compat_l; lra).
  assert (G2 : u * (Rabs s1 + Rabs a3) <= u * (1000004 / 1000000 * (A + B0 + C) + 5 * h)) by (apply Rmult_le_compat_l; lra).
  assert (G3 : u * (Rabs s2 + D) <= u * (1000005 / 1000000 * (A + B0 + C) + 7 * h + D)) by (apply Rmult_le_compat_l; lra).
  assert (Terms : A + B0 + C <= (1 + u) * M + 2 * (h * S_)) by (apply coefficient_terms).
  pose proof M_nonneg as NM.
  assert (S1' : 1 <= S_).
  { pose proof scale_terms as Sc. pose proof (Rabs_pos lo). pose proof (Rabs_pos p). pose proof (Rabs_pos x2).
    pose proof (Rabs_pos x3). pose proof (Rmult_le_pos _ _ (Rabs_pos p) (Rabs_pos x3)).
    pose proof (Rmult_le_pos _ _ (Rabs_pos p) (Rabs_pos x2)). pose proof (Rmult_le_pos _ _ (Rabs_pos lo) (Rabs_pos x1)). lra. }
  assert (hS : h <= h * S_). { rewrite <- (Rmult_1_r h) at 1. apply Rmult_le_compat_l; lra. }
  destruct (uu _ NM) as [m1 m2]. destruct (uu _ PD) as [d1 _].
  destruct (hu S_ ltac:(lra)) as [n1 n2].
  apply Rmult_le_compat_l with (r := u) in Terms; [| lra].
  replace (u * ((1 + u) * M + 2 * (h * S_))) with (u * M + u * (u * M) + 2 * (u * (h * S_))) in Terms by ring.
  destruct (uu (A + B0 + C) ltac:(lra)) as [t1 _].
  rewrite Rmult_plus_distr_l.
  assert (u * A <= u * (A + B0 + C)) by (apply Rmult_le_compat_l; lra).
  assert (u * (A + B0) <= u * (A + B0 + C)) by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

(** The check's allowance, evaluated in binary64. *)
Variables k1 k2 k3 k4 k5 k6 fac k7 ro m0 ms n1 n2 ss e1 al : R.
Hypothesis Hk1 : k1 = rndF (Rabs c1 * Rabs x2).
Hypothesis Hk2 : k2 = rndF (Rabs x1 + k1).
Hypothesis Hk3 : k3 = rndF (Rabs lo * k2).
Hypothesis Hk4 : k4 = rndF (Rabs c2 * Rabs x3).
Hypothesis Hk5 : k5 = rndF (Rabs x2 + k4).
Hypothesis Hk6 : k6 = rndF (Rabs p * k5).
Hypothesis Hfac : fac = rndF (k3 + k6).
Hypothesis Hk7 : k7 = rndF (fac + Rabs b).
Hypothesis Hro : ro = rndF (10 * u * k7).
Hypothesis Hm0 : m0 = rndF (1 + Rabs lo).
Hypothesis Hms : ms = rndF (m0 + Rabs p).
Hypothesis Hn1 : n1 = rndF (1 + Rabs x1).
Hypothesis Hn2 : n2 = rndF (n1 + Rabs x2).
Hypothesis Hss : ss = rndF (n2 + Rabs x3).
Hypothesis He1 : e1 = rndF (16 * h * ms).
Hypothesis Hal : al = rndF (e1 * ss).

Definition q_ : R := 999999 / 1000000.
Definition Q_ : R := 1000001 / 1000000.

(** One rounded operation on a nonnegative quantity bounded below, or above. *)
Lemma lb z X a E : 0 <= z -> 0 <= X -> 0 <= a -> 0 <= E -> a * X - E <= z ->
  a * q_ * X - (E + h) <= rndF z.
Proof.
  intros Z0 X0 A0 E0 H0. destruct u_small as [Up Us]. apply Rle_trans with (2 := rn_low z Z0).
  assert (G : (1 - u) * (a * X - E) <= (1 - u) * z) by (apply Rmult_le_compat_l; lra).
  assert (G1 : q_ * (a * X) <= (1 - u) * (a * X)).
  { apply Rmult_le_compat_r; [apply Rmult_le_pos; assumption | unfold q_; lra]. }
  assert (G2 : (1 - u) * E <= E).
  { rewrite <- (Rmult_1_l E) at 2. apply Rmult_le_compat_r; lra. }
  lra.
Qed.

Lemma ub z X a E : 0 <= z -> 0 <= X -> 0 <= a -> 0 <= E -> z <= a * X + E ->
  rndF z <= a * Q_ * X + (E * Q_ + h).
Proof.
  intros Z0 X0 A0 E0 H0. destruct u_small as [Up Us]. apply Rle_trans with (1 := rn_high z Z0).
  assert (G : (1 + u) * z <= (1 + u) * (a * X + E)) by (apply Rmult_le_compat_l; lra).
  assert (G1 : (1 + u) * (a * X) <= Q_ * (a * X)).
  { apply Rmult_le_compat_r; [apply Rmult_le_pos; assumption | unfold Q_; lra]. }
  assert (G2 : (1 + u) * E <= Q_ * E) by (apply Rmult_le_compat_r; [assumption | unfold Q_; lra]).
  lra.
Qed.

Lemma S_terms : 1 + Rabs lo + Rabs p <= S_.
Proof.
  pose proof scale_terms as T. pose proof (Rabs_pos x2). pose proof (Rabs_pos x3).
  pose proof (Rmult_le_pos _ _ (Rabs_pos p) (Rabs_pos x3)). pose proof (Rmult_le_pos _ _ (Rabs_pos p) (Rabs_pos x2)).
  pose proof (Rmult_le_pos _ _ (Rabs_pos lo) (Rabs_pos x1)). lra.
Qed.

Lemma relative_bounds : 999 / 100 * (u * (M + Rabs b)) - 11 / 10 * (h * S_) <= ro
  /\ ro <= 1001 / 100 * (u * (M + Rabs b)) + 11 / 10 * (h * S_) /\ 0 <= ro.
Proof.
  destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  pose proof (Rabs_pos lo) as Al. pose proof (Rabs_pos p) as Ap. pose proof (Rabs_pos x1) as A1.
  pose proof (Rabs_pos x2) as A2. pose proof (Rabs_pos x3) as A3. pose proof (Rabs_pos b) as Ab.
  pose proof M1_nonneg as N1. pose proof M2_nonneg as N2. pose proof M_nonneg as NM.
  set (m1 := Rabs c1 * Rabs x2). set (m2 := Rabs c2 * Rabs x3).
  assert (Pm1 : 0 <= m1) by (apply Rmult_le_pos; [apply Rabs_pos | assumption]).
  assert (Pm2 : 0 <= m2) by (apply Rmult_le_pos; [apply Rabs_pos | assumption]).
  assert (Pq : 0 <= q_) by (unfold q_; lra). assert (PQ : 0 <= Q_) by (unfold Q_; lra).
  assert (K1 : 0 <= k1) by (rewrite Hk1; apply rn_nonneg; exact Pm1).
  assert (K4 : 0 <= k4) by (rewrite Hk4; apply rn_nonneg; exact Pm2).
  assert (K2 : 0 <= k2) by (rewrite Hk2; apply rn_nonneg; lra).
  assert (K5 : 0 <= k5) by (rewrite Hk5; apply rn_nonneg; lra).
  assert (K3 : 0 <= k3) by (rewrite Hk3; apply rn_nonneg; apply Rmult_le_pos; assumption).
  assert (K6 : 0 <= k6) by (rewrite Hk6; apply rn_nonneg; apply Rmult_le_pos; assumption).
  assert (Kf : 0 <= fac) by (rewrite Hfac; apply rn_nonneg; lra).
  assert (K7 : 0 <= k7) by (rewrite Hk7; apply rn_nonneg; lra).
  assert (U10 : 0 <= 10 * u) by lra.
  assert (Kr : 0 <= ro) by (rewrite Hro; apply rn_nonneg; apply Rmult_le_pos; assumption).
  (* lower *)
  assert (L1 : q_ * m1 - h <= k1).
  { pose proof (lb m1 m1 1 0 Pm1 Pm1 ltac:(lra) ltac:(lra) ltac:(lra)) as G.
    rewrite Hk1. change (Rabs c1 * Rabs x2) with m1. lra. }
  assert (L4 : q_ * m2 - h <= k4).
  { pose proof (lb m2 m2 1 0 Pm2 Pm2 ltac:(lra) ltac:(lra) ltac:(lra)) as G. rewrite Hk4. change (Rabs c2 * Rabs x3) with m2. lra. }
  assert (L2 : q_ * q_ * M1 - 2 * h <= k2).
  { assert (G : q_ * M1 - h <= Rabs x1 + k1).
    { unfold M1. fold m1. assert (q_ * Rabs x1 <= Rabs x1).
      { rewrite <- (Rmult_1_l (Rabs x1)) at 2. apply Rmult_le_compat_r; [assumption | unfold q_; lra]. }
      lra. }
    pose proof (lb (Rabs x1 + k1) M1 q_ h ltac:(lra) N1 Pq ltac:(lra) G) as K. rewrite <- Hk2 in K. lra. }
  assert (L5 : q_ * q_ * M2 - 2 * h <= k5).
  { assert (G : q_ * M2 - h <= Rabs x2 + k4).
    { unfold M2. fold m2. assert (q_ * Rabs x2 <= Rabs x2).
      { rewrite <- (Rmult_1_l (Rabs x2)) at 2. apply Rmult_le_compat_r; [assumption | unfold q_; lra]. }
      lra. }
    pose proof (lb (Rabs x2 + k4) M2 q_ h ltac:(lra) N2 Pq ltac:(lra) G) as K. rewrite <- Hk5 in K. lra. }
  assert (L3 : q_ * q_ * q_ * (Rabs lo * M1) - (2 * (h * Rabs lo) + h) <= k3).
  { assert (G : q_ * q_ * (Rabs lo * M1) - 2 * (h * Rabs lo) <= Rabs lo * k2).
    { apply Rmult_le_compat_l with (1 := Al) in L2. lra. }
    pose proof (lb (Rabs lo * k2) (Rabs lo * M1) (q_ * q_) (2 * (h * Rabs lo))
      (Rmult_le_pos _ _ Al K2) (Rmult_le_pos _ _ Al N1) (Rmult_le_pos _ _ Pq Pq)
      ltac:(pose proof (Rmult_le_pos _ _ (Rlt_le _ _ Hp0) Al); lra) G) as K. rewrite <- Hk3 in K. lra. }
  assert (L6 : q_ * q_ * q_ * (Rabs p * M2) - (2 * (h * Rabs p) + h) <= k6).
  { assert (G : q_ * q_ * (Rabs p * M2) - 2 * (h * Rabs p) <= Rabs p * k5).
    { apply Rmult_le_compat_l with (1 := Ap) in L5. lra. }
    pose proof (lb (Rabs p * k5) (Rabs p * M2) (q_ * q_) (2 * (h * Rabs p))
      (Rmult_le_pos _ _ Ap K5) (Rmult_le_pos _ _ Ap N2) (Rmult_le_pos _ _ Pq Pq)
      ltac:(pose proof (Rmult_le_pos _ _ (Rlt_le _ _ Hp0) Ap); lra) G) as K. rewrite <- Hk6 in K. lra. }
  pose proof (Rmult_le_pos _ _ (Rlt_le _ _ Hp0) Al) as hL. pose proof (Rmult_le_pos _ _ (Rlt_le _ _ Hp0) Ap) as hP.
  assert (q3 : 0 <= q_ * q_ * q_) by (apply Rmult_le_pos; repeat (apply Rmult_le_pos; [| assumption]); assumption).
  assert (Lf : q_ * q_ * q_ * q_ * M - (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 3 * h) <= fac).
  { assert (G : q_ * q_ * q_ * M - (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 2 * h) <= k3 + k6) by (unfold M; lra).
    pose proof (lb (k3 + k6) M (q_ * q_ * q_) (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 2 * h)
      ltac:(lra) NM q3 ltac:(lra) G) as K. rewrite <- Hfac in K. lra. }
  assert (q4 : 0 <= q_ * q_ * q_ * q_) by (apply Rmult_le_pos; repeat (apply Rmult_le_pos; [| assumption]); assumption).
  assert (L7 : q_ * q_ * q_ * q_ * q_ * (M + Rabs b) - (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 4 * h) <= k7).
  { assert (G : q_ * q_ * q_ * q_ * (M + Rabs b) - (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 3 * h) <= fac + Rabs b).
    { assert (q_ * q_ * q_ * q_ * Rabs b <= Rabs b).
      { rewrite <- (Rmult_1_l (Rabs b)) at 2. apply Rmult_le_compat_r; [assumption | unfold q_; lra]. }
      lra. }
    pose proof (lb (fac + Rabs b) (M + Rabs b) (q_ * q_ * q_ * q_) (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 3 * h)
      ltac:(lra) ltac:(lra) q4 ltac:(lra) G) as K. rewrite <- Hk7 in K. lra. }
  (* upper *)
  assert (H1 : k1 <= Q_ * m1 + h).
  { pose proof (ub m1 m1 1 0 Pm1 Pm1 ltac:(lra) ltac:(lra) ltac:(lra)) as G.
    rewrite Hk1. change (Rabs c1 * Rabs x2) with m1. lra. }
  assert (H4 : k4 <= Q_ * m2 + h).
  { pose proof (ub m2 m2 1 0 Pm2 Pm2 ltac:(lra) ltac:(lra) ltac:(lra)) as G. rewrite Hk4. change (Rabs c2 * Rabs x3) with m2. lra. }
  assert (H2 : k2 <= Q_ * Q_ * M1 + 201 / 100 * h).
  { assert (G : Rabs x1 + k1 <= Q_ * M1 + h).
    { unfold M1. fold m1. assert (Rabs x1 <= Q_ * Rabs x1).
      { rewrite <- (Rmult_1_l (Rabs x1)) at 1. apply Rmult_le_compat_r; [assumption | unfold Q_; lra]. }
      lra. }
    pose proof (ub (Rabs x1 + k1) M1 Q_ h ltac:(lra) N1 PQ ltac:(lra) G) as K. rewrite <- Hk2 in K.
    unfold Q_ at 3 in K. lra. }
  assert (H5 : k5 <= Q_ * Q_ * M2 + 201 / 100 * h).
  { assert (G : Rabs x2 + k4 <= Q_ * M2 + h).
    { unfold M2. fold m2. assert (Rabs x2 <= Q_ * Rabs x2).
      { rewrite <- (Rmult_1_l (Rabs x2)) at 1. apply Rmult_le_compat_r; [assumption | unfold Q_; lra]. }
      lra. }
    pose proof (ub (Rabs x2 + k4) M2 Q_ h ltac:(lra) N2 PQ ltac:(lra) G) as K. rewrite <- Hk5 in K.
    unfold Q_ at 3 in K. lra. }
  assert (H3 : k3 <= Q_ * Q_ * Q_ * (Rabs lo * M1) + (202 / 100 * (h * Rabs lo) + h)).
  { assert (G : Rabs lo * k2 <= Q_ * Q_ * (Rabs lo * M1) + 201 / 100 * (h * Rabs lo)).
    { apply Rmult_le_compat_l with (1 := Al) in H2. lra. }
    pose proof (ub (Rabs lo * k2) (Rabs lo * M1) (Q_ * Q_) (201 / 100 * (h * Rabs lo))
      (Rmult_le_pos _ _ Al K2) (Rmult_le_pos _ _ Al N1) (Rmult_le_pos _ _ PQ PQ) ltac:(lra) G) as K.
    rewrite <- Hk3 in K. unfold Q_ at 4 in K. lra. }
  assert (H6 : k6 <= Q_ * Q_ * Q_ * (Rabs p * M2) + (202 / 100 * (h * Rabs p) + h)).
  { assert (G : Rabs p * k5 <= Q_ * Q_ * (Rabs p * M2) + 201 / 100 * (h * Rabs p)).
    { apply Rmult_le_compat_l with (1 := Ap) in H5. lra. }
    pose proof (ub (Rabs p * k5) (Rabs p * M2) (Q_ * Q_) (201 / 100 * (h * Rabs p))
      (Rmult_le_pos _ _ Ap K5) (Rmult_le_pos _ _ Ap N2) (Rmult_le_pos _ _ PQ PQ) ltac:(lra) G) as K.
    rewrite <- Hk6 in K. unfold Q_ at 4 in K. lra. }
  assert (Q3 : 0 <= Q_ * Q_ * Q_) by (apply Rmult_le_pos; repeat (apply Rmult_le_pos; [| assumption]); assumption).
  assert (Hf : fac <= Q_ * Q_ * Q_ * Q_ * M + (203 / 100 * (h * Rabs lo) + 203 / 100 * (h * Rabs p) + 302 / 100 * h)).
  { assert (G : k3 + k6 <= Q_ * Q_ * Q_ * M + (202 / 100 * (h * Rabs lo) + 202 / 100 * (h * Rabs p) + 2 * h)) by (unfold M; lra).
    pose proof (ub (k3 + k6) M (Q_ * Q_ * Q_) (202 / 100 * (h * Rabs lo) + 202 / 100 * (h * Rabs p) + 2 * h) ltac:(lra) NM Q3 ltac:(lra) G) as K.
    rewrite <- Hfac in K. unfold Q_ at 5 in K. lra. }
  assert (Q4 : 0 <= Q_ * Q_ * Q_ * Q_) by (apply Rmult_le_pos; repeat (apply Rmult_le_pos; [| assumption]); assumption).
  assert (H7 : k7 <= Q_ * Q_ * Q_ * Q_ * Q_ * (M + Rabs b)
                     + (204 / 100 * (h * Rabs lo) + 204 / 100 * (h * Rabs p) + 404 / 100 * h)).
  { assert (G : fac + Rabs b <= Q_ * Q_ * Q_ * Q_ * (M + Rabs b)
       + (203 / 100 * (h * Rabs lo) + 203 / 100 * (h * Rabs p) + 302 / 100 * h)).
    { assert (Rabs b <= Q_ * Q_ * Q_ * Q_ * Rabs b).
      { rewrite <- (Rmult_1_l (Rabs b)) at 1. apply Rmult_le_compat_r; [assumption | unfold Q_; lra]. }
      lra. }
    pose proof (ub (fac + Rabs b) (M + Rabs b) (Q_ * Q_ * Q_ * Q_)
      (203 / 100 * (h * Rabs lo) + 203 / 100 * (h * Rabs p) + 302 / 100 * h) ltac:(lra) ltac:(lra) Q4 ltac:(lra) G) as K.
    rewrite <- Hk7 in K. unfold Q_ at 6 in K. lra. }
  (* the product with [5 eps] *)
  pose proof S_terms as ST. apply Rmult_le_compat_l with (r := h) in ST; [| lra].
  rewrite !Rmult_plus_distr_l, Rmult_1_r in ST.
  assert (tiny : forall z, 0 <= z -> 10 * u * z <= / 100000 * z).
  { intros z Hz. apply Rmult_le_compat_r; [exact Hz | lra]. }
  assert (MB : 0 <= u * (M + Rabs b)) by (apply Rmult_le_pos; lra).
  split; [| split; [| exact Kr]].
  - pose proof (rn_low (10 * u * k7) (Rmult_le_pos _ _ U10 K7)) as G. rewrite <- Hro in G.
    assert (G1 : 10 * u * (q_ * q_ * q_ * q_ * q_ * (M + Rabs b) - (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 4 * h))
                 <= 10 * u * k7) by (apply Rmult_le_compat_l; assumption).
    pose proof (tiny (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 4 * h) ltac:(lra)) as T.
    assert (G2 : 9999 / 1000 * (u * (M + Rabs b)) <= (1 - u) * (10 * u * (q_ * q_ * q_ * q_ * q_ * (M + Rabs b)))).
    { replace ((1 - u) * (10 * u * (q_ * q_ * q_ * q_ * q_ * (M + Rabs b))))
        with ((10 * ((1 - u) * (q_ * q_ * q_ * q_ * q_))) * (u * (M + Rabs b))) by ring.
      apply Rmult_le_compat_r; [exact MB |].
      assert (q_ * (q_ * q_ * q_ * q_ * q_) <= (1 - u) * (q_ * q_ * q_ * q_ * q_)).
      { apply Rmult_le_compat_r; [apply Rmult_le_pos; repeat (apply Rmult_le_pos; [| assumption]); assumption | unfold q_; lra]. }
      unfold q_ in *. lra. }
    assert (G3 : (1 - u) * (10 * u * (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 4 * h))
                 <= / 100000 * (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 4 * h)).
    { apply Rle_trans with (2 := T). rewrite <- (Rmult_1_l (10 * u * _)) at 2.
      apply Rmult_le_compat_r; [apply Rmult_le_pos; lra | lra]. }
    assert (G4 : (1 - u) * (10 * u * (q_ * q_ * q_ * q_ * q_ * (M + Rabs b) - (2 * (h * Rabs lo) + 2 * (h * Rabs p) + 4 * h)))
                 <= (1 - u) * (10 * u * k7)) by (apply Rmult_le_compat_l; lra).
    rewrite !Rmult_minus_distr_l in G4. lra.
  - pose proof (rn_high (10 * u * k7) (Rmult_le_pos _ _ U10 K7)) as G. rewrite <- Hro in G.
    set (E := 204 / 100 * (h * Rabs lo) + 204 / 100 * (h * Rabs p) + 404 / 100 * h) in *.
    assert (PE : 0 <= E) by (unfold E; lra).
    assert (G1 : 10 * u * k7 <= 10 * u * (Q_ * Q_ * Q_ * Q_ * Q_ * (M + Rabs b) + E)) by (apply Rmult_le_compat_l; assumption).
    assert (G2 : (1 + u) * (10 * u * (Q_ * Q_ * Q_ * Q_ * Q_ * (M + Rabs b))) <= 1001 / 100 * (u * (M + Rabs b))).
    { replace ((1 + u) * (10 * u * (Q_ * Q_ * Q_ * Q_ * Q_ * (M + Rabs b))))
        with ((10 * ((1 + u) * (Q_ * Q_ * Q_ * Q_ * Q_))) * (u * (M + Rabs b))) by ring.
      apply Rmult_le_compat_r; [exact MB |].
      assert ((1 + u) * (Q_ * Q_ * Q_ * Q_ * Q_) <= Q_ * (Q_ * Q_ * Q_ * Q_ * Q_)).
      { apply Rmult_le_compat_r; [apply Rmult_le_pos; repeat (apply Rmult_le_pos; [| assumption]); assumption | unfold Q_; lra]. }
      unfold Q_ in *. lra. }
    assert (G3 : (1 + u) * (10 * u * E) <= 2 * (/ 100000 * E)).
    { apply Rle_trans with (2 * (10 * u * E)).
      - apply Rmult_le_compat_r; [apply Rmult_le_pos; lra | lra].
      - apply Rmult_le_compat_l; [lra | exact (tiny E PE)]. }
    assert (G4 : (1 + u) * (10 * u * k7) <= (1 + u) * (10 * u * (Q_ * Q_ * Q_ * Q_ * Q_ * (M + Rabs b) + E)))
      by (apply Rmult_le_compat_l; lra).
    rewrite !Rmult_plus_distr_l in G4. unfold E in *. lra.
Qed.

Lemma allowance_bounds : 138 / 10 * (h * S_) <= al /\ al <= 182 / 10 * (h * S_).
Proof.
  destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  pose proof (Rabs_pos lo) as Al. pose proof (Rabs_pos p) as Ap. pose proof (Rabs_pos x1) as A1.
  pose proof (Rabs_pos x2) as A2. pose proof (Rabs_pos x3) as A3.
  set (X := 1 + Rabs lo + Rabs p). set (Y := 1 + Rabs x1 + Rabs x2 + Rabs x3).
  assert (PX : 1 <= X) by (unfold X; lra). assert (PY : 1 <= Y) by (unfold Y; lra).
  assert (HS : S_ = X * Y) by reflexivity.
  (* two nested rounded additions of terms at least one *)
  assert (two : forall z v, 1 <= z -> 0 <= v ->
     let m := rndF z in let m' := rndF (m + v) in
     0 <= m /\ 0 <= m' /\ 9999 / 10000 * (z + v) <= m' /\ m' <= 10001 / 10000 * (z + v)).
  { intros z v Hz Hw0 m m'. assert (Pm : 0 <= m) by (apply rn_nonneg; lra).
    assert (Pm' : 0 <= m') by (apply rn_nonneg; lra).
    pose proof (rn_low z ltac:(lra)) as L1. pose proof (rn_high z ltac:(lra)) as H1.
    pose proof (rn_low (m + v) ltac:(lra)) as L2. pose proof (rn_high (m + v) ltac:(lra)) as H2.
    fold m in L1, H1. fold m' in L2, H2.
    assert (uz : u * z <= / 1000000 * z) by (apply Rmult_le_compat_r; lra).
    assert (um : u * m <= / 1000000 * m) by (apply Rmult_le_compat_r; lra).
    assert (uw : u * v <= / 1000000 * v) by (apply Rmult_le_compat_r; lra).
    repeat split; try assumption; lra. }
  assert (Bms : 9999 / 10000 * X <= ms /\ ms <= 10001 / 10000 * X).
  { destruct (two (1 + Rabs lo) (Rabs p) ltac:(lra) Ap) as [_ [_ G]]. rewrite <- Hm0, <- Hms in G. exact G. }
  assert (Bss : 9997 / 10000 * Y <= ss /\ ss <= 10003 / 10000 * Y).
  { destruct (two (1 + Rabs x1) (Rabs x2) ltac:(lra) A2) as [_ [Pn2 [L H0]]]. rewrite <- Hn1, <- Hn2 in *.
    pose proof (rn_low (n2 + Rabs x3) ltac:(lra)) as L2. pose proof (rn_high (n2 + Rabs x3) ltac:(lra)) as H2.
    rewrite <- Hss in L2, H2.
    assert (un : u * n2 <= / 1000000 * n2) by (apply Rmult_le_compat_r; lra).
    assert (uw : u * Rabs x3 <= / 1000000 * Rabs x3) by (apply Rmult_le_compat_r; lra).
    unfold Y. split; lra. }
  assert (hX : h <= h * X). { rewrite <- (Rmult_1_r h) at 1. apply Rmult_le_compat_l; lra. }
  assert (hS : h <= h * S_).
  { rewrite <- (Rmult_1_r h) at 1. apply Rmult_le_compat_l; [lra |]. rewrite HS.
    rewrite <- (Rmult_1_r 1). apply Rmult_le_compat; lra. }
  assert (P16 : 0 <= 16 * h * ms). { apply Rmult_le_pos; [lra | lra]. }
  assert (Be : 149 / 10 * (h * X) <= e1 /\ e1 <= 171 / 10 * (h * X)).
  { pose proof (rn_low _ P16) as L. pose proof (rn_high _ P16) as H0. rewrite <- He1 in L, H0.
    assert (G1 : 16 * h * (9999 / 10000 * X) <= 16 * h * ms) by (apply Rmult_le_compat_l; lra).
    assert (G2 : 16 * h * ms <= 16 * h * (10001 / 10000 * X)) by (apply Rmult_le_compat_l; lra).
    assert (ue : u * (16 * h * ms) <= / 1000000 * (16 * h * ms)) by (apply Rmult_le_compat_r; lra).
    split; lra. }
  assert (Pe : 0 <= e1) by (pose proof (Rmult_le_pos _ _ (Rlt_le _ _ Hp0) (Rle_trans _ _ _ Rle_0_1 PX)); lra).
  assert (Pss : 0 <= ss) by lra.
  assert (hXY : 0 <= h * (X * Y)) by (rewrite <- HS; lra).
  assert (G1 : 149 / 10 * (h * X) * (9997 / 10000 * Y) <= e1 * ss).
  { apply Rmult_le_compat; lra. }
  assert (G2 : e1 * ss <= 171 / 10 * (h * X) * (10003 / 10000 * Y)).
  { apply Rmult_le_compat; lra. }
  replace (149 / 10 * (h * X) * (9997 / 10000 * Y)) with (149 / 10 * (9997 / 10000) * (h * (X * Y))) in G1 by field.
  replace (171 / 10 * (h * X) * (10003 / 10000 * Y)) with (171 / 10 * (10003 / 10000) * (h * (X * Y))) in G2 by field.
  rewrite <- HS in G1, G2.
  pose proof (Rmult_le_pos _ _ Pe Pss) as Pes.
  pose proof (rn_low _ Pes) as L. pose proof (rn_high _ Pes) as H0. rewrite <- Hal in L, H0.
  assert (ue : u * (e1 * ss) <= / 1000000 * (e1 * ss)) by (apply Rmult_le_compat_r; lra).
  split; lra.
Qed.

(** * The three verdicts on a row *)

Definition tau : R := 10 * u * (M + Rabs b) + 16 * h * S_.

Lemma hS_nonneg : 0 <= h * S_.
Proof.
  destruct h_small as [Hp0 _]. apply Rmult_le_pos; [lra |]. pose proof S_terms. pose proof (Rabs_pos lo).
  pose proof (Rabs_pos p). lra.
Qed.

Lemma admit_both : unraised y1 c1 x1 x2 -> unraised y2 c2 x2 x3 -> Rabs rr <= ro + al.
Proof.
  intros U1 U2. pose proof (residual_unraised U1 U2) as R. pose proof residual_evaluation as E.
  destruct relative_bounds as [Ro _]. destruct allowance_bounds as [A _].
  pose proof (abs_from _ _ _ E) as T. destruct (uu (M + Rabs b) ltac:(pose proof M_nonneg; pose proof (Rabs_pos b); lra)) as [N _].
  assert (u * M <= u * (M + Rabs b)).
  { apply Rmult_le_compat_l; [destruct u_small; lra | pose proof (Rabs_pos b); lra]. }
  pose proof hS_nonneg. lra.
Qed.

Lemma admit_raised : unraised y1 c1 x1 x2 -> 0 < p -> rndF (y2 - rndF (c2 * x3)) < x2 -> fmtF x2 ->
  - (ro + al) <= rr.
Proof.
  intros U1 Pp Lt Fx. pose proof (residual_raised U1 Pp Lt Fx) as R. pose proof residual_evaluation as E.
  destruct relative_bounds as [Ro _]. destruct allowance_bounds as [A _].
  apply Rabs_le_inv in E. rewrite Rmult_plus_distr_l in E, Ro.
  destruct (uu M M_nonneg) as [N1 _]. destruct (uu _ (Rabs_pos b)) as [N2 _].
  pose proof hS_nonneg. lra.
Qed.

Lemma admit_contact : 0 <= residual -> - (ro + al) <= rr.
Proof.
  intros R. pose proof residual_evaluation as E.
  destruct relative_bounds as [Ro _]. destruct allowance_bounds as [A _].
  apply Rabs_le_inv in E.
  destruct (uu (M + Rabs b) ltac:(pose proof M_nonneg; pose proof (Rabs_pos b); lra)) as [N _].
  pose proof hS_nonneg. lra.
Qed.

Lemma rounded_bound_high : 0 <= ro + al /\ rndF (ro + al) + (402 / 100 * (u * (M + Rabs b)) + 61 / 10 * (h * S_)) <= 2 * tau.
Proof.
  destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  destruct relative_bounds as [_ [Ro R0]]. destruct allowance_bounds as [A1 A2].
  pose proof hS_nonneg as HS. assert (P : 0 <= ro + al) by lra. split; [exact P |].
  pose proof (rn_high _ P) as G.
  assert (ue : u * (ro + al) <= / 1000000 * (ro + al)) by (apply Rmult_le_compat_r; lra).
  assert (hS : h <= h * S_).
  { rewrite <- (Rmult_1_r h) at 1. apply Rmult_le_compat_l; [lra |]. pose proof S_terms.
    pose proof (Rabs_pos lo). pose proof (Rabs_pos p). lra. }
  destruct (uu (M + Rabs b) ltac:(pose proof M_nonneg; pose proof (Rabs_pos b); lra)) as [N _].
  unfold tau. lra.
Qed.

Lemma sound_below : - rndF (ro + al) <= rr -> - (2 * tau) <= residual.
Proof.
  intros H0. destruct rounded_bound_high as [_ G]. pose proof residual_evaluation as E.
  apply Rabs_le_inv in E. lra.
Qed.

Lemma sound_above : rr <= rndF (ro + al) -> residual <= 2 * tau.
Proof.
  intros H0. destruct rounded_bound_high as [_ G]. pose proof residual_evaluation as E.
  apply Rabs_le_inv in E. lra.
Qed.
End Row.

(** * The transcription's operations *)

Lemma V_add x y : finite (fadd x y) -> finite x /\ finite y /\ B (fadd x y) = rndF (B x + B y).
Proof.
  intros F. destruct (finite_fadd _ _ F) as [Fx Fy]. repeat split; try assumption.
  destruct (fadd_rounds x y Fx Fy) as [[_ [V _]] | [[E _] | [E _]]]; [exact V | |]; rewrite E in F; discriminate.
Qed.

Lemma V_sub x y : finite (fsub x y) -> finite x /\ finite y /\ B (fsub x y) = rndF (B x - B y).
Proof.
  intros F. destruct (finite_fsub _ _ F) as [Fx Fy]. repeat split; try assumption.
  destruct (fsub_rounds x y Fx Fy) as [[_ [V _]] | [[E _] | [E _]]]; [exact V | |]; rewrite E in F; discriminate.
Qed.

Lemma V_mul x y : finite (fmul x y) -> finite x /\ finite y /\ B (fmul x y) = rndF (B x * B y).
Proof.
  intros F. destruct (finite_fmul _ _ F) as [Fx Fy]. repeat split; try assumption.
  destruct (fmul_rounds x y Fx Fy) as [[_ [V _]] | [[E _] | [E _]]]; [exact V | |]; rewrite E in F; discriminate.
Qed.

Lemma V_div x y : finite (fdiv x y) -> finite y -> B y <> 0 -> finite x /\ B (fdiv x y) = rndF (B x / B y).
Proof.
  intros F Fy Ny. destruct (finite_fdiv _ _ F) as [Fx _]. split; [exact Fx |].
  destruct (fdiv_rounds x y Fx Ny) as [[_ [V _]] | [[E _] | [E _]]]; [exact V | |]; rewrite E in F; discriminate.
Qed.

Lemma nonzero x : finite x -> isz x = false -> B x <> 0.
Proof.
  intros Fx Z E. destruct it_zero_ok as [Fz [Vz _]].
  assert (isz x = true) by (apply (proj2 (lf_eq_ok x zero Fx Fz)); unfold zero; rewrite Vz; exact E).
  congruence.
Qed.

Lemma flt_value a b : finite a -> finite b -> (flt a b = true <-> B a < B b).
Proof.
  intros Fa Fb. unfold flt. rewrite Bcompare_correct by assumption.
  destruct (Rcompare_spec (B a) (B b)); split; intros; try reflexivity; try discriminate; lra.
Qed.

Lemma B_zero : finite zero /\ B zero = 0.
Proof. destruct it_zero_ok as [Fz [Vz _]]. split; assumption. Qed.

Lemma at_cons x l i : at_ (x :: l) (S i) = at_ l i.
Proof. reflexivity. Qed.

(** The factor rows: each normalized upper and pivot from the previous pivot. *)
Lemma factor_rows_ok ds : forall i ls us previous ps cs, length ls = length ds -> length us = length ds ->
  factor_rows i ds ls us previous = inr (ps, cs) ->
  length ps = length ds /\ length cs = length ds /\
  forall j, (j < length ds)%nat ->
    at_ cs j = normalized_step (at_ us j) (at_ (previous :: ps) j) /\
    at_ ps j = pivot_step (at_ ds j) (at_ ls j) (at_ cs j) /\
    finite (at_ cs j) /\ finite (at_ ps j) /\ isz (at_ ps j) = false.
Proof.
  induction ds as [| d ds IH]; intros i [| l ls] [| v us] prev ps cs L1 L2 H; try discriminate.
  - cbn in H. injection H as <- <-. repeat split; intros; cbn in *; lia.
  - cbn [factor_rows] in H. set (c := normalized_step v prev) in *.
    destruct (finb c) eqn:Fc; [| discriminate]. cbn [negb] in H.
    set (p := pivot_step d l c) in *. destruct (finb p) eqn:Fpv; [| discriminate]. cbn [negb] in H.
    destruct (isz p) eqn:Z; [discriminate |].
    destruct (factor_rows (S i) ds ls us p) as [e | [ps' cs']] eqn:R; [discriminate |]. cbn [bind] in H.
    injection H as <- <-. cbn [length] in L1, L2.
    destruct (IH (S i) ls us p ps' cs' ltac:(lia) ltac:(lia) R) as [A [C K]].
    repeat split; cbn [length]; try lia.
    all: destruct j as [| j]; [first [reflexivity | exact Fc | exact Fpv | exact Z] |].
    all: cbn [length] in *; destruct (K j ltac:(lia)) as [K1 [K2 [K3 [K4 K5]]]]; rewrite ?at_cons; assumption.
Qed.

(** What a successful factorization establishes about row [i]. *)
Definition factored (a : matrix) (ps cs : list f64) (i : nat) : Prop :=
  finite (at_ ps i) /\ B (at_ ps i) <> 0 /\
  match i with
  | O => at_ ps O = at_ (m_diag a) O
  | S k => at_ ps i = pivot_step (at_ (m_diag a) i) (at_ (m_lower a) k) (at_ cs k)
  end /\
  ((i + 1 < order a)%nat ->
     at_ cs i = normalized_step (at_ (m_upper a) i) (at_ ps i) /\ finite (at_ cs i)).

Lemma factor_ok a ps cs : shaped a = true -> factor a = inr (ps, cs) ->
  length ps = order a /\ length cs = (order a - 1)%nat /\
  forall i, (i < order a)%nat -> factored a ps cs i.
Proof.
  intros Sh H. unfold shaped, order in Sh. apply andb_prop in Sh. destruct Sh as [L1 L2].
  apply Nat.eqb_eq in L1, L2. unfold factored, order. unfold factor in H.
  destruct (m_diag a) as [| d ds] eqn:Ed.
  - injection H as <- <-. repeat split; intros; cbn in *; lia.
  - destruct (finb d) eqn:Fd; [| discriminate]. cbn [negb] in H.
    destruct (isz d) eqn:Z; [discriminate |].
    destruct (factor_rows 1 ds (m_lower a) (m_upper a) d) as [e | [ps' cs']] eqn:R; [discriminate |].
    cbn [bind] in H. injection H as <- <-. cbn [length] in *.
    destruct (factor_rows_ok ds 1 (m_lower a) (m_upper a) d ps' cs' ltac:(lia) ltac:(lia) R) as [A [C K]].
    split; [lia |]. split; [lia |]. intros i Hi.
    assert (Next : (i + 1 < S (length ds))%nat ->
       at_ cs' i = normalized_step (at_ (m_upper a) i) (at_ (d :: ps') i) /\ finite (at_ cs' i)).
    { intros G. destruct (K i ltac:(lia)) as [K1 [_ [K3 _]]]. split; assumption. }
    destruct i as [| k].
    + repeat split; try assumption; [exact (nonzero d Fd Z) | apply Next; assumption | apply Next; assumption].
    + destruct (K k ltac:(lia)) as [_ [K2 [_ [K4 K5]]]]. rewrite at_cons.
      split; [exact K4 |]. split; [exact (nonzero _ K4 K5) |]. split; [exact K2 | exact Next].
Qed.

Lemma forward_rows_ok rs : forall ps ls previous ys, length ps = length rs -> length ls = length rs ->
  forward_rows rs ps ls previous = inr ys ->
  length ys = length rs /\
  forall j, (j < length rs)%nat ->
    at_ ys j = forward_step (at_ rs j) (at_ ls j) (at_ (previous :: ys) j) (at_ ps j) /\ finite (at_ ys j).
Proof.
  induction rs as [| r rs IH]; intros [| p ps] [| l ls] prev ys L1 L2 H; try discriminate.
  - cbn in H. injection H as <-. split; intros; cbn in *; lia.
  - cbn [forward_rows] in H. set (y := forward_step r l prev p) in *.
    destruct (finb y) eqn:Fy; [| discriminate]. cbn [negb] in H.
    destruct (forward_rows rs ps ls y) as [e | ys'] eqn:R; [discriminate |]. cbn [bind] in H.
    injection H as <-. cbn [length] in L1, L2.
    destruct (IH ps ls y ys' ltac:(lia) ltac:(lia) R) as [A K].
    split; [cbn [length]; lia |]. intros [| j] Hj; [split; [reflexivity | exact Fy] |].
    cbn [length] in Hj. destruct (K j ltac:(lia)) as [K1 K2]. rewrite !at_cons. split; assumption.
Qed.

Lemma forward_ok a ps rhs ys : length rhs = order a -> length ps = order a ->
  length (m_lower a) = (order a - 1)%nat -> forward (m_lower a) rhs ps = inr ys ->
  length ys = order a /\
  forall i, (i < order a)%nat -> finite (at_ ys i) /\
    at_ ys i = match i with
               | O => fdiv (at_ rhs O) (at_ ps O)
               | S k => forward_step (at_ rhs i) (at_ (m_lower a) k) (at_ ys k) (at_ ps i)
               end.
Proof.
  intros Lr Lp Ll H. unfold forward in H.
  destruct rhs as [| r rs]; destruct ps as [| p ps']; cbn [length] in *.
  - injection H as <-. split; [cbn; lia | intros; lia].
  - lia.
  - lia.
  - set (y := fdiv r p) in *. destruct (finb y) eqn:Fy; [| discriminate]. cbn [negb] in H.
    destruct (forward_rows rs ps' (m_lower a) y) as [e | ys'] eqn:R; [discriminate |]. cbn [bind] in H.
    injection H as <-.
    destruct (forward_rows_ok rs ps' (m_lower a) y ys' ltac:(lia) ltac:(lia) R) as [A K].
    split; [cbn [length]; lia |]. intros [| k] Hi; [split; [exact Fy | reflexivity] |].
    destruct (K k ltac:(lia)) as [K1 K2]. rewrite !at_cons. split; assumption.
Qed.

(** The value the back substitution computes in row [i], before raising it. *)
Definition unclamped (ys cs x : list f64) (i : nat) : f64 :=
  if Nat.ltb (i + 1) (length ys) then fsub (at_ ys i) (fmul (at_ cs i) (at_ x (i + 1))) else at_ ys i.

Lemma bind_inr {A C} (x : res A) (f : A -> res C) c : bind x f = inr c -> exists v, x = inr v /\ f v = inr c.
Proof. destruct x as [e | v]; cbn; [discriminate |]. intros H. exists v. split; [reflexivity | exact H]. Qed.

Lemma obstacle_cons y y' ys c cs g gs :
  backward_obstacle (y :: y' :: ys) (c :: cs) (g :: gs) =
  bind (backward_obstacle (y' :: ys) cs gs) (fun xs =>
    let x := fsub y (fmul c (hd zero xs)) in if negb (finb x) then inl TdRange else inr (raise x g :: xs)).
Proof. reflexivity. Qed.

Lemma sweep_rows ys : forall cs gs x, ys <> [] -> S (length cs) = length ys -> length gs = length ys ->
  List.Forall (fun y => finite y) ys -> backward_obstacle ys cs gs = inr x ->
  length x = length ys /\
  forall i, (i < length ys)%nat ->
    finite (unclamped ys cs x i) /\ at_ x i = raise (unclamped ys cs x i) (at_ gs i).
Proof.
  induction ys as [| y ys IH]; intros cs gs x Ne Lc Lg Fy H; [congruence |].
  inversion Fy as [| ? ? F0 Frest]; subst.
  destruct ys as [| y' ys'].
  - destruct gs as [| g gs]; [discriminate |].
    assert (E1 : backward_obstacle [y] cs (g :: gs) = inr [raise y g]) by (destruct cs; reflexivity).
    rewrite E1 in H. injection H as <-. split; [reflexivity |]. intros [| i] Hi; [| cbn in Hi; lia]. split; [exact F0 | reflexivity].
  - destruct cs as [| c cs]; [cbn in Lc; lia |]. destruct gs as [| g gs]; [discriminate |].
    rewrite obstacle_cons in H.
    apply bind_inr in H. destruct H as [xs [R H]]. cbv zeta in H.
    set (v := fsub y (fmul c (hd zero xs))) in *. destruct (finb v) eqn:Fv; [| discriminate].
    cbn [negb] in H. injection H as <-.
    destruct (IH cs gs xs ltac:(discriminate) ltac:(cbn [length] in *; lia) ltac:(cbn [length] in *; lia) Frest R) as [A K].
    split; [cbn [length] in *; lia |]. intros [| i] Hi.
    + assert (E : unclamped (y :: y' :: ys') (c :: cs) (raise v g :: xs) 0 = v).
      { unfold unclamped. cbn [length Nat.ltb Nat.leb Nat.add]. unfold v. destruct xs; reflexivity. }
      rewrite E. split; [exact Fv | reflexivity].
    + assert (E : unclamped (y :: y' :: ys') (c :: cs) (raise v g :: xs) (S i)
                  = unclamped (y' :: ys') cs xs i) by reflexivity.
      rewrite E, !at_cons. apply K. cbn [length] in *. lia.
Qed.

Lemma raise_ok v g : finite v -> finite g -> finite (raise v g) /\ B g <= B (raise v g)
  /\ (flt v g = true -> raise v g = g /\ B v < B g) /\ (flt v g = false -> raise v g = v).
Proof.
  intros Fv Fg. unfold raise. destruct (flt v g) eqn:E.
  - apply (flt_value v g Fv Fg) in E. repeat split; try assumption; try lra; intros; discriminate.
  - assert (~ B v < B g) by (intros G; apply (flt_value v g Fv Fg) in G; congruence).
    repeat split; try assumption; try lra; intros; discriminate.
Qed.

Lemma all_finite_at l : all_finite l = true -> List.Forall (fun y => finite y) l.
Proof. intros H. apply List.Forall_forall. intros y I. unfold all_finite in H. rewrite forallb_forall in H. exact (H y I). Qed.

Lemma solve_obstacle_parts a ps cs rhs obstacle x verdict :
  solve_obstacle a ps cs rhs obstacle = inr (x, verdict) ->
  length rhs = order a /\ length obstacle = order a /\ all_finite rhs = true /\ all_finite obstacle = true /\
  (exists ys, forward (m_lower a) rhs ps = inr ys /\ backward_obstacle ys cs obstacle = inr x) /\
  verdict = check_rows (check_row a ps cs rhs obstacle x) (seq 0 (order a)).
Proof.
  unfold solve_obstacle.
  destruct (Nat.eqb (length rhs) (order a) && Nat.eqb (length obstacle) (order a)) eqn:L; [| discriminate].
  cbn [negb]. apply andb_prop in L. destruct L as [L1 L2]. apply Nat.eqb_eq in L1, L2.
  destruct (all_finite rhs && all_finite obstacle) eqn:F; [| discriminate]. cbn [negb].
  apply andb_prop in F. destruct F as [F1 F2].
  destruct (forward (m_lower a) rhs ps) as [e | ys] eqn:Fw; [discriminate |]. cbn [bind].
  destruct (backward_obstacle ys cs obstacle) as [e | x'] eqn:Bw; [discriminate |]. cbn [bind].
  intros H. injection H as <- <-. repeat split; try assumption. exists ys. split; first [exact Fw | reflexivity | exact Bw].
Qed.

(** The sweep, row by row. *)
Lemma sweep_ok a ps cs rhs obstacle x verdict : shaped a = true -> factor a = inr (ps, cs) ->
  solve_obstacle a ps cs rhs obstacle = inr (x, verdict) ->
  length x = order a /\
  exists ys, forward (m_lower a) rhs ps = inr ys /\ length ys = order a /\
    forall i, (i < order a)%nat ->
      finite (unclamped ys cs x i) /\ finite (at_ obstacle i) /\
      at_ x i = raise (unclamped ys cs x i) (at_ obstacle i).
Proof.
  intros Sh Fa So. destruct (factor_ok a ps cs Sh Fa) as [Lp [Lc _]].
  destruct (solve_obstacle_parts _ _ _ _ _ _ _ So) as [Lr [Lg [Fr [Fg [[ys [Fw Bw]] _]]]]].
  pose proof Sh as Sh'. unfold shaped in Sh'. apply andb_prop in Sh'. destruct Sh' as [Ll _].
  apply Nat.eqb_eq in Ll.
  destruct (forward_ok a ps rhs ys Lr Lp Ll Fw) as [Ly Ky].
  destruct (Nat.eq_dec (order a) 0) as [Z | NZ].
  - assert (x = []).
    { rewrite Z in *. destruct ys; [| discriminate]. cbn in Bw. injection Bw as <-. reflexivity. }
    subst x. split; [cbn; lia |]. exists ys. repeat split; try assumption; intros; lia.
  - assert (Fy : List.Forall (fun y => finite y) ys).
    { apply List.Forall_forall. intros y I. destruct (In_nth _ _ zero I) as [i [Hi <-]].
      rewrite Ly in Hi. exact (proj1 (Ky i Hi)). }
    assert (N1 : ys <> []). { intros E. rewrite E in Ly. cbn in Ly. lia. }
    assert (N2 : S (length cs) = length ys). { clear -Lc Ly NZ.  lia. }
    assert (N3 : length obstacle = length ys). { rewrite Ly. exact Lg. }
    destruct (sweep_rows ys cs obstacle x N1 N2 N3 Fy Bw) as [Lx K].
    split; [rewrite Lx; exact Ly |]. exists ys. split; [exact Fw |]. split; [exact Ly |]. intros i Hi.
    assert (Hj : (i < length ys)%nat). { rewrite Ly. exact Hi. }
    destruct (K i Hj) as [K1 K2]. repeat split; try assumption.
    exact (at_finite obstacle i Fg).
Qed.

(** The output is finite and at or above the obstacle. *)
Theorem sweep_above a ps cs rhs obstacle x verdict : shaped a = true -> factor a = inr (ps, cs) ->
  solve_obstacle a ps cs rhs obstacle = inr (x, verdict) ->
  length x = order a /\
  forall i, (i < order a)%nat -> finite (at_ x i) /\ B (at_ obstacle i) <= B (at_ x i).
Proof.
  intros Sh Fa So. destruct (sweep_ok _ _ _ _ _ _ _ Sh Fa So) as [Lx [ys [_ [_ K]]]].
  split; [exact Lx |]. intros i Hi. destruct (K i Hi) as [K1 [K2 K3]].
  destruct (raise_ok _ _ K1 K2) as [R1 [R2 _]]. rewrite K3. split; assumption.
Qed.

(** With no value below its obstacle, the sweep is [solve_into]'s substitution. *)
Theorem sweep_free ys : forall cs gs xs, length gs = length ys -> S (length cs) = length ys ->
  backward ys cs = inr xs ->
  (forall i, (i < length ys)%nat -> flt (at_ xs i) (at_ gs i) = false) ->
  backward_obstacle ys cs gs = inr xs.
Proof.
  induction ys as [| y ys IH]; intros cs gs xs Lg Lc H Free; [cbn in Lc; lia |].
  destruct ys as [| y' ys'].
  - destruct gs as [| g gs]; [discriminate |]. cbn in H. injection H as <-.
    assert (E1 : backward_obstacle [y] cs (g :: gs) = inr [raise y g]) by (destruct cs; reflexivity). rewrite E1.
    pose proof (Free 0%nat ltac:(cbn; lia)) as E. change (flt y g = false) in E. unfold raise. rewrite E. reflexivity.
  - destruct cs as [| c cs]; [cbn in Lc; lia |]. destruct gs as [| g gs]; [discriminate |].
    rewrite backward_cons in H.
    apply bind_inr in H. destruct H as [xs' [R H]]. cbv zeta in H.
    set (v := fsub y (fmul c (hd zero xs'))) in *. destruct (finb v) eqn:Fv; [| discriminate].
    cbn [negb] in H. injection H as <-.
    rewrite obstacle_cons.
    rewrite (IH cs gs xs' ltac:(cbn [length] in *; lia) ltac:(cbn [length] in *; lia) R).
    + cbn [bind]. cbv zeta. fold v. rewrite Fv. cbn [negb].
      pose proof (Free 0%nat ltac:(cbn; lia)) as E. change (flt v g = false) in E. unfold raise. rewrite E. reflexivity.
    + intros i Hi. exact (Free (S i) ltac:(cbn [length] in *; lia)).
Qed.

(** * Positive pivots in the dominant domain *)

Theorem dominant_pivots a m ps cs : dominant_new a = inr m -> factor a = inr (ps, cs) ->
  (forall i, (i < order a)%nat -> 0 < dR a i) ->
  forall i, (i < order a)%nat -> 0 < B (at_ ps i) /\ Rabs (uR a i) <= B (at_ ps i).
Proof.
  intros Dm Fa Pos i Hi.
  assert (N : (0 < order a)%nat) by lia.
  destruct (dominant_sound a m Dm N) as [_ [Mp Row]].
  assert (Sh : shaped a = true /\ finite_matrix a = true).
  { unfold dominant_new in Dm. destruct (shaped a); [| discriminate]. cbn [negb] in Dm.
    destruct (finite_matrix a); [split; reflexivity | discriminate]. }
  destruct Sh as [Sh Fm]. destruct (factor_ok a ps cs Sh Fa) as [_ [_ K]].
  assert (Fmt : forall j, finite (at_ (m_upper a) j)) by (intros j; apply (proj2 (proj2 (finite_parts a Fm j)))).
  revert Hi. induction i as [| k IH]; intros Hi.
  - destruct (K 0%nat Hi) as [Fp [Np [E _]]]. pose proof (Pos 0%nat Hi) as P. pose proof (Row 0%nat Hi) as R.
    unfold dR, lR, uR, left_of in *. rewrite E. pose proof (Rabs_pos (B zero)).
    rewrite (Rabs_pos_eq (B (at_ (m_diag a) 0))) in R by lra. split; lra.
  - destruct (IH ltac:(lia)) as [Pk Uk].
    destruct (K (S k) Hi) as [Fp [Np [E _]]]. destruct (K k ltac:(lia)) as [Fk [Nk [_ C]]].
    destruct (C ltac:(lia)) as [Ec Fc].
    pose proof (Pos (S k) Hi) as P. pose proof (Row (S k) Hi) as R.
    unfold dR, lR, uR, left_of in *. rewrite (Rabs_pos_eq (B (at_ (m_diag a) (S k)))) in R by lra.
    assert (Vc : B (at_ cs k) = rndF (B (at_ (m_upper a) k) / B (at_ ps k))).
    { rewrite Ec in Fc |- *. unfold normalized_step in *.
      exact (proj2 (V_div _ _ Fc Fk Nk)). }
    assert (C1 : Rabs (B (at_ cs k)) <= 1).
    { rewrite Vc. apply abs_round_le_generic; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | |].
      - change 1 with (bpow radix2 0). apply generic_format_bpow. cbv. discriminate.
      - unfold Rdiv. rewrite Rabs_mult, Rabs_Rinv by exact Nk. rewrite (Rabs_pos_eq (B (at_ ps k))) by lra.
        apply Rmult_le_reg_r with (B (at_ ps k)); [exact Pk |]. rewrite Rmult_assoc, Rinv_l by exact Nk. lra. }
    rewrite E in Fp. unfold pivot_step in Fp. destruct (V_sub _ _ Fp) as [Fd [Fm' Vp]].
    destruct (V_mul _ _ Fm') as [Fl [_ Vm]].
    assert (T : Rabs (B (fmul (at_ (m_lower a) k) (at_ cs k))) <= Rabs (B (at_ (m_lower a) k))).
    { rewrite Vm. apply abs_round_le_generic; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | |].
      - apply generic_format_abs, B_fmt.
      - rewrite Rabs_mult. rewrite <- (Rmult_1_r (Rabs (B (at_ (m_lower a) k)))) at 2.
        apply Rmult_le_compat_l; [apply Rabs_pos | exact C1]. }
    assert (Low : Rabs (B (at_ (m_upper a) (S k))) <= B (at_ ps (S k))).
    { rewrite E. unfold pivot_step. rewrite Vp.
      apply round_ge_generic; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | apply generic_format_abs, B_fmt |].
      pose proof (Rle_abs (B (fmul (at_ (m_lower a) k) (at_ cs k)))). lra. }
    split; [| exact Low]. pose proof (Rabs_pos (B (at_ (m_upper a) (S k)))). lra.
Qed.

(** * The check on the transcription *)

Definition lo_of (a : matrix) i := match i with O => zero | S k => at_ (m_lower a) k end.
Definition prev_of (x : list f64) i := match i with O => zero | S k => at_ x k end.
Definition prevc_of (cs : list f64) i := match i with O => zero | S k => at_ cs k end.
Definition up_of (a : matrix) i := if Nat.ltb (i + 1) (order a) then at_ (m_upper a) i else zero.
Definition next_of (a : matrix) x i := if Nat.ltb (i + 1) (order a) then at_ x (i + 1) else zero.
Definition c_of (a : matrix) (cs : list f64) i := if Nat.ltb (i + 1) (order a) then at_ cs i else zero.

(** [(A x - rhs)_i] over the reals. *)
Definition row_residual (a : matrix) (rhs x : list f64) (i : nat) : R :=
  apply a (candidate a x) i - B (at_ rhs i).

(** The published bound [tau[i]], over the reals. *)
Definition published (a : matrix) (ps cs rhs x : list f64) (i : nat) : R :=
  let l := Rabs (B (lo_of a i)) in let d := Rabs (B (at_ ps i)) in
  let x1 := Rabs (B (prev_of x i)) in let x2 := Rabs (B (at_ x i)) in let x3 := Rabs (B (next_of a x i)) in
  5 * bpow radix2 (-52) *
    (l * (x1 + Rabs (B (prevc_of cs i)) * x2) + d * (x2 + Rabs (B (c_of a cs i)) * x3) + Rabs (B (at_ rhs i)))
  + 8 * bpow radix2 (-1074) * ((1 + l + d) * (1 + x1 + x2 + x3)).

Lemma row_residual_split a rhs x i : (i < order a)%nat ->
  row_residual a rhs x i =
  B (lo_of a i) * B (prev_of x i) + dR a i * B (at_ x i) + B (up_of a i) * B (next_of a x i) - B (at_ rhs i)
  \/ shaped a = false.
Proof.
  intros Hi. destruct (shaped a) eqn:Sh; [left | right; reflexivity].
  unfold row_residual, apply, candidate, xR, lR, uR, lo_of, prev_of, up_of, next_of, left_of.
  replace (Nat.ltb i (order a)) with true by (symmetry; apply Nat.ltb_lt; lia).
  unfold shaped in Sh. apply andb_prop in Sh. destruct Sh as [_ Lu]. apply Nat.eqb_eq in Lu.
  destruct B_zero as [_ Z].
  assert (Hn : forall (y : R),
     (if Nat.ltb (i + 1) (order a) then B (at_ (m_upper a) i) * y else 0) =
     (if Nat.ltb (i + 1) (order a) then B (at_ (m_upper a) i) * y else 0)) by reflexivity.
  assert (R : B (at_ (m_upper a) i) * (if Nat.ltb (S i) (order a) then B (at_ x (S i)) else 0)
            = B (if Nat.ltb (i + 1) (order a) then at_ (m_upper a) i else zero) *
              B (if Nat.ltb (i + 1) (order a) then at_ x (i + 1) else zero)).
  { replace (S i) with (i + 1)%nat by lia. destruct (Nat.ltb (i + 1) (order a)) eqn:E; [reflexivity |].
    apply Nat.ltb_ge in E. assert (U : at_ (m_upper a) i = zero) by (apply nth_overflow; lia). rewrite U, Z. ring. }
  rewrite R. clear Hn R. destruct i as [| k].
  - rewrite !Z. destruct (Nat.ltb (0 + 1) (order a)); lra.
  - replace (S k - 1)%nat with k by lia.
    replace (Nat.ltb k (order a)) with true by (symmetry; apply Nat.ltb_lt; lia). cbv iota.
    destruct (Nat.ltb (S k + 1) (order a)); lra.
Qed.

Lemma row_residual_ok a rhs x i : shaped a = true -> (i < order a)%nat ->
  row_residual a rhs x i =
  residual (B (lo_of a i)) (B (at_ (m_diag a) i)) (B (up_of a i)) (B (at_ rhs i))
    (B (prev_of x i)) (B (at_ x i)) (B (next_of a x i)).
Proof.
  intros Sh Hi. destruct (row_residual_split a rhs x i Hi) as [E | E]; [| congruence].
  rewrite E. reflexivity.
Qed.

(** The constants of the check. *)
Lemma constant n k e : (0 <= n < 2047 * 2 ^ 52)%Z -> size (n / 2 ^ 52) (n mod 2 ^ 52) = IZR k * bpow radix2 e ->
  finite (b64_of_bits n) /\ B (b64_of_bits n) = IZR k * bpow radix2 e.
Proof. intros Hn E. destruct (positive_value n Hn) as [F V]. split; [exact F | rewrite V; exact E]. Qed.

Ltac constant_value :=
  apply constant; [lia |]; unfold size;
  match goal with |- context [(?n / 2 ^ 52)%Z] =>
    let q := eval vm_compute in (n / 2 ^ 52)%Z in let r := eval vm_compute in (n mod 2 ^ 52)%Z in
    change (n / 2 ^ 52)%Z with q; change (n mod 2 ^ 52)%Z with r end;
  cbn [Z.eqb];
  match goal with |- IZR ?m * bpow radix2 ?e = _ =>
    let m' := eval vm_compute in m in let e' := eval vm_compute in e in
    change m with m'; change e with e' end.

Lemma kone_ok : finite kone /\ B kone = 1.
Proof.
  assert (H : finite kone /\ B kone = IZR (2 ^ 52) * bpow radix2 (-52)).
  { unfold kone. constant_value. reflexivity. }
  destruct H as [F V]. split; [exact F |]. rewrite V. change (IZR (2 ^ 52)) with (bpow radix2 52).
  rewrite <- bpow_plus. reflexivity.
Qed.

Lemma scaled (m s : Z) (e : Z) (k : Z) : (m = k * 2 ^ s)%Z -> (0 <= s)%Z ->
  IZR m * bpow radix2 e = IZR k * bpow radix2 (s + e).
Proof.
  intros -> Hs. rewrite mult_IZR, bpow_plus. change (2 ^ s)%Z with (Zpower radix2 s).
  rewrite IZR_Zpower by exact Hs. ring.
Qed.

Lemma kfive_ok : finite kfive /\ B kfive = 5.
Proof.
  assert (H : finite kfive /\ B kfive = IZR (5 * 2 ^ 50) * bpow radix2 (-50)).
  { unfold kfive. constant_value. reflexivity. }
  destruct H as [F V]. split; [exact F |]. rewrite V, (scaled _ 50 _ 5) by (reflexivity || lia).
  change (bpow radix2 (50 + -50)) with 1. lra.
Qed.

Lemma keight_ok : finite keight /\ B keight = 8.
Proof.
  assert (H : finite keight /\ B keight = IZR (1 * 2 ^ 52) * bpow radix2 (-49)).
  { unfold keight. constant_value. reflexivity. }
  destruct H as [F V]. split; [exact F |]. rewrite V, (scaled _ 52 _ 1) by (reflexivity || lia).
  change (bpow radix2 (52 + -49)) with 8. lra.
Qed.

Lemma keps_ok : finite keps /\ B keps = bpow radix2 (-52).
Proof.
  assert (H : finite keps /\ B keps = IZR (1 * 2 ^ 52) * bpow radix2 (-104)).
  { unfold keps. constant_value. reflexivity. }
  destruct H as [F V]. split; [exact F |]. rewrite V, (scaled _ 52 _ 1) by (reflexivity || lia).
  change (52 + -104)%Z with (-52)%Z. lra.
Qed.

Lemma keta_ok : finite keta /\ B keta = bpow radix2 (-1074).
Proof.
  assert (H : finite keta /\ B keta = IZR 1 * bpow radix2 (-1074)).
  { unfold keta. constant_value. reflexivity. }
  destruct H as [F V]. split; [exact F |]. rewrite V. lra.
Qed.

Lemma five_eps : finite (fmul kfive keps) /\ B (fmul kfive keps) = 10 * u.
Proof.
  destruct kfive_ok as [F5 V5], keps_ok as [Fe Ve].
  assert (E : B kfive * B keps = IZR 5 * bpow radix2 (-52)) by (rewrite V5, Ve; reflexivity).
  destruct (fmul_ok 5 (-52) kfive keps F5 Fe ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia)) as [F V].
  { unfold bnd. rewrite E, Rabs_pos_eq; [apply Rle_refl |]. apply Rmult_le_pos; [lra | apply bpow_ge_0]. }
  split; [exact F |]. rewrite V, E, round_generic; [| apply valid_rnd_N | apply bnd_fmt; lia].
  unfold uR_. replace (-52)%Z with (1 + -53)%Z by lia. rewrite bpow_plus. change (bpow radix2 1) with 2. lra.
Qed.

Lemma eight_eta : finite (fmul keight keta) /\ B (fmul keight keta) = 16 * h.
Proof.
  destruct keight_ok as [F8 V8], keta_ok as [Fe Ve].
  assert (E : B keight * B keta = IZR 8 * bpow radix2 (-1074)) by (rewrite V8, Ve; reflexivity).
  destruct (fmul_ok 8 (-1074) keight keta F8 Fe ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia)) as [F V].
  { unfold bnd. rewrite E, Rabs_pos_eq; [apply Rle_refl |]. apply Rmult_le_pos; [lra | apply bpow_ge_0]. }
  split; [exact F |]. rewrite V, E, round_generic; [| apply valid_rnd_N | apply bnd_fmt; lia].
  unfold hR. replace (-1074)%Z with (1 + -1075)%Z by lia. rewrite bpow_plus. change (bpow radix2 1) with 2. lra.
Qed.

Lemma top_bound x : Rabs (B x) <= bpow radix2 1024.
Proof. apply Rlt_le. apply abs_B2R_lt_emax. Qed.

(** The full allowance cannot overflow once the scale sums and the relative bound
    are finite. *)
Lemma bound_finite ms ss ro : finite ms -> finite ss -> finite ro -> Rabs (B ro) <= bpow radix2 975 ->
  let al := fmul (fmul (fmul keight keta) ms) ss in
  finite (fmul (fmul keight keta) ms) /\ finite al /\ finite (fadd ro al).
Proof.
  intros Fm Fs Fr Br al. destruct eight_eta as [Fe Ve].
  assert (E16 : 16 * h = bpow radix2 (-1071)).
  { unfold hR. change 16 with (bpow radix2 4). rewrite <- bpow_plus. reflexivity. }
  assert (B1 : bnd 1 (-47) (B (fmul keight keta) * B ms)).
  { unfold bnd. rewrite Ve, E16, Rabs_mult, (Rabs_pos_eq (bpow radix2 (-1071))) by apply bpow_ge_0.
    rewrite Rmult_1_l. replace (-47)%Z with (-1071 + 1024)%Z by lia. rewrite bpow_plus.
    apply Rmult_le_compat_l; [apply bpow_ge_0 | apply top_bound]. }
  destruct (fmul_bnd 1 (-47) _ _ Fe Fm ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia) B1) as [F1 [_ M1']].
  assert (B2 : bnd 1 977 (B (fmul (fmul keight keta) ms) * B ss)).
  { unfold bnd in M1' |- *. rewrite Rabs_mult, Rmult_1_l. rewrite Rmult_1_l in M1'.
    replace 977%Z with (-47 + 1024)%Z by lia. rewrite bpow_plus.
    apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact M1' | apply top_bound]. }
  destruct (fmul_bnd 1 977 _ _ F1 Fs ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia) B2) as [F2 [_ M2']].
  split; [exact F1 |]. split; [exact F2 |].
  assert (B3 : bnd 5 975 (B ro + B al)).
  { unfold bnd in M2' |- *. rewrite Rmult_1_l in M2'. apply Rle_trans with (1 := Rabs_triang _ _).
    assert (Q : bpow radix2 977 = 4 * bpow radix2 975).
    { replace 977%Z with (2 + 975)%Z by lia. rewrite bpow_plus. reflexivity. }
    unfold al. lra. }
  exact (proj1 (fadd_ok 5 975 ro al Fr F2 ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia) B3)).
Qed.

(** [check_row] with its neighbours named. *)
Definition residual_f a rhs x i : f64 :=
  fsub (fadd (fadd (fmul (lo_of a i) (prev_of x i)) (fmul (at_ (m_diag a) i) (at_ x i)))
             (fmul (up_of a i) (next_of a x i))) (at_ rhs i).
Definition factored_f a (ps cs x : list f64) i : f64 :=
  fadd (fmul (b64_abs (lo_of a i)) (fadd (b64_abs (prev_of x i)) (fmul (b64_abs (prevc_of cs i)) (b64_abs (at_ x i)))))
       (fmul (b64_abs (at_ ps i)) (fadd (b64_abs (at_ x i)) (fmul (b64_abs (c_of a cs i)) (b64_abs (next_of a x i))))).
Definition roundoff_f a ps cs rhs x i : f64 :=
  fmul (fmul kfive keps) (fadd (factored_f a ps cs x i) (b64_abs (at_ rhs i))).
Definition matrix_f a (ps : list f64) i : f64 := fadd (fadd kone (b64_abs (lo_of a i))) (b64_abs (at_ ps i)).
Definition solution_f a x i : f64 :=
  fadd (fadd (fadd kone (b64_abs (prev_of x i))) (b64_abs (at_ x i))) (b64_abs (next_of a x i)).

Lemma check_row_named a ps cs rhs obstacle x i :
  check_row a ps cs rhs obstacle x i =
  let residual := residual_f a rhs x i in
  let roundoff := roundoff_f a ps cs rhs x i in
  let matrix_scale := matrix_f a ps i in
  let solution_scale := solution_f a x i in
  if negb (finb residual && finb roundoff && finb matrix_scale && finb solution_scale)
  then inl TdRange else
  let contact := lf_eq (at_ x i) (at_ obstacle i) in
  if flt residual (b64_opp roundoff) || (negb contact && flt roundoff residual) then
    let bound := fadd roundoff (underflow_allowance matrix_scale solution_scale) in
    if flt residual (b64_opp bound) || (negb contact && flt bound residual)
    then inl (TdNotComplementary i) else inr tt
  else inr tt.
Proof.
  unfold check_row, residual_f, roundoff_f, factored_f, matrix_f, solution_f, lo_of, prev_of, prevc_of,
    up_of, next_of, c_of.
  destruct i as [| k]; destruct (Nat.ltb _ (order a)); reflexivity.
Qed.

(** A lane needs scalar replay if a range check or the relative test fails.
    Filtering an arbitrary ordered block preserves the entire verdict, including
    the first refusal's kind and index. The underflow allowance is evaluated
    only by [check_row], including for policy iterates below the obstacle. *)
Definition obstacle_pending a ps cs rhs obstacle x i : bool :=
  let r := residual_f a rhs x i in
  let b := roundoff_f a ps cs rhs x i in
  let contact := lf_eq (at_ x i) (at_ obstacle i) in
  negb (finb r && finb b && finb (matrix_f a ps i) && finb (solution_f a x i)) ||
  (flt r (b64_opp b) || (negb contact && flt b r)).

Theorem obstacle_replay a ps cs rhs obstacle x rows :
  check_rows (check_row a ps cs rhs obstacle x)
    (filter (obstacle_pending a ps cs rhs obstacle x) rows) =
  check_rows (check_row a ps cs rhs obstacle x) rows.
Proof.
  induction rows as [| i rows IH]; [reflexivity |].
  cbn [filter].
  destruct (obstacle_pending a ps cs rhs obstacle x i) eqn:E.
  - cbn [check_rows]. rewrite IH. reflexivity.
  - unfold obstacle_pending in E. cbv zeta in E.
    apply Bool.orb_false_iff in E as [F R].
    cbn [check_rows]. rewrite check_row_named. cbv zeta.
    rewrite F, R. exact IH.
Qed.

Opaque kfive keps keight keta kone fadd fsub fmul fdiv.

(** Row [i]'s verdict in terms of the rounded residual [rr], relative bound [ro]
    and allowance [al], with what each comparison implies exactly. *)
Lemma row_check a ps cs rhs obstacle x i : shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps, cs) -> all_finite rhs = true -> (i < order a)%nat ->
  (forall j, (j < order a)%nat -> finite (at_ x j)) ->
  check_row a ps cs rhs obstacle x i = inl TdRange \/
  exists residual roundoff bound al,
    finite residual /\ finite roundoff /\ finite bound /\
    check_row a ps cs rhs obstacle x i =
      (if flt residual (b64_opp roundoff) || (negb (lf_eq (at_ x i) (at_ obstacle i)) && flt roundoff residual)
       then if flt residual (b64_opp bound) || (negb (lf_eq (at_ x i) (at_ obstacle i)) && flt bound residual)
            then inl (TdNotComplementary i) else inr tt
       else inr tt) /\
    0 <= B roundoff <= B bound /\
    (- B bound <= B residual -> - (2 * published a ps cs rhs x i) <= row_residual a rhs x i) /\
    (B residual <= B bound -> row_residual a rhs x i <= 2 * published a ps cs rhs x i) /\
    (- (B roundoff + al) <= B residual -> - B bound <= B residual) /\
    (Rabs (B residual) <= B roundoff + al -> - B bound <= B residual <= B bound) /\
    (0 <= row_residual a rhs x i -> - (B roundoff + al) <= B residual) /\
    (forall ys, forward (m_lower a) rhs ps = inr ys -> length rhs = order a -> length ys = order a ->
       (forall j, (j < order a)%nat -> finite (unclamped ys cs x j) /\ finite (at_ obstacle j) /\
          at_ x j = raise (unclamped ys cs x j) (at_ obstacle j)) ->
       match i with O => True | S k => flt (unclamped ys cs x k) (at_ obstacle k) = false end ->
       (flt (unclamped ys cs x i) (at_ obstacle i) = false -> Rabs (B residual) <= B roundoff + al) /\
       (flt (unclamped ys cs x i) (at_ obstacle i) = true -> 0 < B (at_ ps i) ->
          - (B roundoff + al) <= B residual)).
Proof.
  intros Sh Fm Fa Fr Hi Fx. rewrite check_row_named. cbv zeta.
  destruct (finb (residual_f a rhs x i)) eqn:F1; [| left; reflexivity].
  destruct (finb (roundoff_f a ps cs rhs x i)) eqn:F2; [| left; reflexivity].
  destruct (finb (matrix_f a ps i)) eqn:F3; [| left; reflexivity].
  destruct (finb (solution_f a x i)) eqn:F4; [| left; reflexivity].
  cbn [andb negb]. right.
  set (residual := residual_f a rhs x i) in *. set (roundoff := roundoff_f a ps cs rhs x i) in *.
  set (ms := matrix_f a ps i) in *. set (ss := solution_f a x i) in *.
  (* the factorization at row [i] *)
  destruct (factor_ok a ps cs Sh Fa) as [Lp [Lc K]].
  destruct (K i Hi) as [Fp [Np [Ep Ec]]].
  destruct five_eps as [Fk Vk]. destruct eight_eta as [Fe Ve]. destruct kone_ok as [F1' V1].
  destruct B_zero as [Fz Vz].
  (* finiteness of every intermediate of the check *)
  unfold residual, residual_f in F1. destruct (V_sub _ _ F1) as [Gs2 [Grhs Vrr]].
  destruct (V_add _ _ Gs2) as [Gs1 [Ga3 Vs2]]. destruct (V_add _ _ Gs1) as [Ga1 [Ga2 Vs1]].
  destruct (V_mul _ _ Ga1) as [Glo [Gx1 Va1]]. destruct (V_mul _ _ Ga2) as [Gd [Gx2 Va2]].
  destruct (V_mul _ _ Ga3) as [Gup [Gx3 Va3]].
  unfold roundoff, roundoff_f in F2. destruct (V_mul _ _ F2) as [_ [Gk7 Vro]].
  destruct (V_add _ _ Gk7) as [Gfac [Gab Vk7]]. unfold factored_f in Gfac, Vk7.
  destruct (V_add _ _ Gfac) as [Gk3 [Gk6 Vfac]].
  destruct (V_mul _ _ Gk3) as [Galo [Gk2 Vk3]]. destruct (V_add _ _ Gk2) as [Gax1 [Gk1 Vk2]].
  destruct (V_mul _ _ Gk1) as [Gac1 [Gax2 Vk1]].
  destruct (V_mul _ _ Gk6) as [Gap [Gk5 Vk6]]. destruct (V_add _ _ Gk5) as [_ [Gk4 Vk5]].
  destruct (V_mul _ _ Gk4) as [Gac2 [Gax3 Vk4]].
  unfold ms, matrix_f in F3. destruct (V_add _ _ F3) as [Gm0 [_ Vms]]. destruct (V_add _ _ Gm0) as [_ [_ Vm0]].
  unfold ss, solution_f in F4. destruct (V_add _ _ F4) as [Gn2 [_ Vss]].
  destruct (V_add _ _ Gn2) as [Gn1 [_ Vn2]]. destruct (V_add _ _ Gn1) as [_ [_ Vn1]].
  assert (Fro : finite roundoff) by exact F2.
  assert (Frr : finite residual) by exact F1.
  assert (Fms : finite ms) by exact F3. assert (Fss : finite ss) by exact F4.
  assert (Fc1 : finite (prevc_of cs i)).
  { destruct (finite_parts a Fm i) as [_ _]. unfold prevc_of. destruct i as [| k]; [exact Fz |].
    destruct (K k ltac:(lia)) as [_ [_ [_ Ck]]]. exact (proj2 (Ck ltac:(lia))). }
  (* absolute values *)
  assert (Ab : forall y, finite y -> B (b64_abs y) = Rabs (B y)) by (intros y Fy; exact (proj2 (abs_ok y Fy))).
  rewrite (Ab _ Glo) in *. rewrite (Ab _ Gx1) in *. rewrite (Ab _ Fc1) in *.
  rewrite (Ab _ Gx2) in *. rewrite (Ab _ Fp) in *. rewrite (Ab _ Gx3) in *. rewrite (Ab _ Grhs) in *.
  assert (Fc2 : finite (c_of a cs i)).
  { unfold c_of. destruct (Nat.ltb (i + 1) (order a)) eqn:E; [| exact Fz].
    apply Nat.ltb_lt in E. exact (proj2 (Ec E)). }
  rewrite (Ab _ Fc2) in *.
  (* the factorization identities *)
  set (lo := B (lo_of a i)) in *. set (di := B (at_ (m_diag a) i)) in *. set (up := B (up_of a i)) in *.
  set (b := B (at_ rhs i)) in *. set (p := B (at_ ps i)) in *.
  set (c1 := B (prevc_of cs i)) in *. set (c2 := B (c_of a cs i)) in *.
  set (x1 := B (prev_of x i)) in *. set (x2 := B (at_ x i)) in *. set (x3 := B (next_of a x i)) in *.
  set (t := rndF (lo * c1)).
  assert (R0 : rndF 0 = 0) by (apply round_0; apply valid_rnd_N).
  assert (Hp : p = rndF (di - t)).
  { unfold t, lo, c1, lo_of, prevc_of. destruct i as [| k].
    - rewrite Vz, Rmult_0_l, R0, Rminus_0_r. unfold p, di. rewrite Ep.
      symmetry. apply round_generic; [apply valid_rnd_N | apply B_fmt].
    - unfold p, di. rewrite Ep in Fp |- *. unfold pivot_step in *.
      destruct (V_sub _ _ Fp) as [_ [Gm V]]. rewrite V. destruct (V_mul _ _ Gm) as [_ [_ V']]. rewrite V'. reflexivity. }
  assert (Last : (i + 1 < order a)%nat \/ (c_of a cs i = zero /\ up_of a i = zero /\ next_of a x i = zero /\ (i + 1 = order a)%nat)).
  { unfold c_of, up_of, next_of. destruct (Nat.ltb (i + 1) (order a)) eqn:E.
    - left. apply Nat.ltb_lt. exact E.
    - right. apply Nat.ltb_ge in E. repeat split. lia. }
  assert (Hc : Rabs (c2 - up / p) <= u * Rabs c2 + h).
  { destruct Last as [L | [Z1 [Z2 _]]].
    - destruct (Ec L) as [Ev Fv]. unfold c2, up, c_of, up_of.
      replace (Nat.ltb (i + 1) (order a)) with true by (symmetry; apply Nat.ltb_lt; exact L).
      rewrite Ev in Fv |- *. unfold normalized_step in *.
      assert (Gu : finite (at_ (m_upper a) i)) by (apply (proj2 (proj2 (finite_parts a Fm i)))).
      destruct (V_div _ _ Fv Fp Np) as [_ V]. rewrite V. apply err_out.
    - unfold c2, up. rewrite Z1, Z2, Vz. unfold Rdiv. rewrite Rmult_0_l, Rminus_0_r, Rabs_R0.
      destruct h_small. lra. }
  (* the check's operations *)
  assert (Va : B residual = rndF (rndF (rndF (rndF (lo * x1) + rndF (di * x2)) + rndF (up * x3)) - b)).
  { unfold residual, residual_f. rewrite Vrr, Vs2, Vs1, Va1, Va2, Va3. reflexivity. }
  assert (Vr : B roundoff = rndF (10 * u * rndF (rndF (rndF (Rabs lo * rndF (Rabs x1 + rndF (Rabs c1 * Rabs x2)))
                 + rndF (Rabs p * rndF (Rabs x2 + rndF (Rabs c2 * Rabs x3)))) + Rabs b))).
  { unfold roundoff, roundoff_f. rewrite Vro, Vk. unfold factored_f. rewrite Vk7, Vfac, Vk3, Vk6, Vk2, Vk5, Vk1, Vk4.
    reflexivity. }
  assert (Vm : B ms = rndF (rndF (1 + Rabs lo) + Rabs p)).
  { unfold ms, matrix_f. rewrite Vms, Vm0, V1. reflexivity. }
  assert (Vs : B ss = rndF (rndF (rndF (1 + Rabs x1) + Rabs x2) + Rabs x3)).
  { unfold ss, solution_f. rewrite Vss, Vn2, Vn1, V1. reflexivity. }
  (* the allowance and the complete bound *)
  assert (Br : Rabs (B roundoff) <= bpow radix2 975).
  { change (B roundoff) with (B (fmul (fmul kfive keps) (fadd (factored_f a ps cs x i) (b64_abs (at_ rhs i))))).
    rewrite Vro, Vk. apply abs_round_le_generic;
      [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | apply generic_format_bpow; cbv; discriminate |].
    rewrite Rabs_mult. replace 975%Z with (-49 + 1024)%Z by lia. rewrite bpow_plus.
    apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | | apply top_bound].
    destruct u_small as [Up _]. rewrite Rabs_pos_eq by lra. unfold uR_.
    apply Rle_trans with (bpow radix2 4 * bpow radix2 (-53)).
    - apply Rmult_le_compat_r; [apply bpow_ge_0 |]. change (bpow radix2 4) with 16. lra.
    - rewrite <- bpow_plus. apply Req_le. reflexivity. }
  destruct (bound_finite ms ss roundoff Fms Fss Fro Br) as [Fe1 [Fal Fbnd]].
  set (alf := fmul (fmul (fmul keight keta) ms) ss) in *.
  set (bnd_ := fadd roundoff alf) in *.
  destruct (V_mul _ _ Fal) as [_ [_ Valf]]. destruct (V_mul _ _ Fe1) as [_ [_ Ve1]].
  destruct (V_add _ _ Fbnd) as [_ [_ Vb]]. fold bnd_ in Vb.
  change (underflow_allowance ms ss) with alf. fold bnd_.
  exists residual, roundoff, bnd_, (B alf).
  split; [exact Frr |]. split; [exact Fro |]. split; [exact Fbnd |]. split; [reflexivity |].
  (* the real quantities *)
  change (fmul (fmul (fmul keight keta) ms) ss) with alf in Valf.
  clearbody residual roundoff ms ss alf bnd_.
  assert (Ve1' : B (fmul (fmul keight keta) ms) = rndF (16 * h * B ms)) by (rewrite Ve1, Ve; reflexivity).
  pose proof (relative_bounds lo b p c1 c2 x1 x2 x3 _ _ _ _ _ _ _ _ (B roundoff)
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Vr) as Rel.
  pose proof (allowance_bounds lo p x1 x2 x3 _ (B ms) _ _ (B ss) _ (B alf)
    eq_refl Vm eq_refl eq_refl Vs Ve1' Valf) as Alw.
  assert (Pro : 0 <= B roundoff) by apply Rel.
  assert (Pal : 0 <= B alf).
  { apply Rle_trans with (2 := proj1 Alw). apply Rmult_le_pos; [lra | apply hS_nonneg]. }
  assert (Mono : forall z z', z <= z' -> rndF z <= rndF z').
  { intros z z' L. apply round_le; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | exact L]. }
  assert (Same : forall y, rndF (B y) = B y) by (intros y; apply round_generic; [apply valid_rnd_N | apply B_fmt]).
  assert (Tau : published a ps cs rhs x i = tau lo b p c1 c2 x1 x2 x3).
  { unfold published, tau, M, M1, M2, S_. cbv zeta. fold lo p x1 x2 x3 c1 c2 b.
    assert (E1 : 5 * bpow radix2 (-52) = 10 * u).
    { unfold uR_. replace (-52)%Z with (1 + -53)%Z by lia. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. }
    assert (E2 : 8 * bpow radix2 (-1074) = 16 * h).
    { unfold hR. replace (-1074)%Z with (1 + -1075)%Z by lia. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. }
    rewrite E1, E2. ring. }
  assert (Res : row_residual a rhs x i = TridiagonalObstacle.residual lo di up b x1 x2 x3).
  { subst lo di up b x1 x2 x3. exact (row_residual_ok a rhs x i Sh Hi). }
  assert (Up : B roundoff <= B bnd_).
  { rewrite Vb. apply Rle_trans with (rndF (B roundoff)); [rewrite Same; apply Rle_refl | apply Mono; lra]. }
  rewrite Tau, Res.
  split; [split; [exact Pro | exact Up] |].
  split.
  { rewrite Vb. intros L. exact (sound_below lo di up b p c1 c2 t x1 x2 x3 eq_refl Hp Hc Np
      _ _ _ _ _ (B residual) eq_refl eq_refl eq_refl eq_refl eq_refl Va
      _ _ _ _ _ _ _ _ (B roundoff) _ (B ms) _ _ (B ss) _ (B alf)
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Vr eq_refl Vm eq_refl eq_refl Vs Ve1' Valf L). }
  split.
  { rewrite Vb. intros L. exact (sound_above lo di up b p c1 c2 t x1 x2 x3 eq_refl Hp Hc Np
      _ _ _ _ _ (B residual) eq_refl eq_refl eq_refl eq_refl eq_refl Va
      _ _ _ _ _ _ _ _ (B roundoff) _ (B ms) _ _ (B ss) _ (B alf)
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Vr eq_refl Vm eq_refl eq_refl Vs Ve1' Valf L). }
  assert (Below : - (B roundoff + B alf) <= B residual -> - B bnd_ <= B residual).
  { intros L. rewrite Vb. apply Rle_trans with (rndF (B residual)); [| rewrite Same; apply Rle_refl].
    rewrite <- round_NE_opp. apply Mono. exact L. }
  split; [exact Below |].
  split.
  { intros L. apply Rabs_le_inv in L. split; [apply Below; lra |].
    rewrite Vb. apply Rle_trans with (rndF (B residual)); [rewrite Same; apply Rle_refl | apply Mono; lra]. }
  split.
  { intros L. exact (admit_contact lo di up b p c1 c2 t x1 x2 x3 eq_refl Hp Hc Np
      _ _ _ _ _ (B residual) eq_refl eq_refl eq_refl eq_refl eq_refl Va
      _ _ _ _ _ _ _ _ (B roundoff) _ (B ms) _ _ (B ss) _ (B alf)
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Vr eq_refl Vm eq_refl eq_refl Vs Ve1' Valf L). }
  intros ys Fw Lr Ly Sw Prev.
  pose proof Sh as Sh'. unfold shaped in Sh'. apply andb_prop in Sh'. destruct Sh' as [Ll _].
  apply Nat.eqb_eq in Ll.
  destruct (forward_ok a ps rhs ys Lr Lp Ll Fw) as [_ Ky].
  destruct (Ky i Hi) as [Fy Ey].
  set (y2 := B (at_ ys i)). set (y1 := B (match i with O => zero | S k => at_ ys k end)).
  set (sv := rndF (lo * y1)). set (w := rndF (b - sv)).
  assert (Hy : y2 = rndF (w / p)).
  { unfold y2, w, sv, y1, lo, lo_of. destruct i as [| k].
    - rewrite Vz, Rmult_0_l, R0, Rminus_0_r. unfold b. rewrite Same.
      rewrite Ey in Fy |- *. exact (proj2 (V_div _ _ Fy Fp Np)).
    - rewrite Ey in Fy |- *. unfold forward_step in *.
      destruct (V_div _ _ Fy Fp Np) as [Gn V]. rewrite V.
      destruct (V_sub _ _ Gn) as [_ [Gm V']]. rewrite V'. destruct (V_mul _ _ Gm) as [_ [_ V'']].
      rewrite V''. reflexivity. }
  assert (U1 : unraised y1 c1 x1 x2).
  { unfold unraised, y1, c1, x1, x2, prevc_of, prev_of. destruct i as [| k].
    - rewrite Vz, Rmult_0_l, R0, Rminus_0_r. symmetry. exact R0.
    - destruct (Sw k ltac:(lia)) as [Fu [Fg Ex]].
      destruct (raise_ok _ _ Fu Fg) as [_ [_ [_ Keep]]]. rewrite (Keep Prev) in Ex.
      assert (E : unclamped ys cs x k = fsub (at_ ys k) (fmul (at_ cs k) (at_ x (S k)))).
      { unfold unclamped. replace (Nat.ltb (k + 1) (length ys)) with true by (symmetry; apply Nat.ltb_lt; lia).
        replace (k + 1)%nat with (S k) by lia. reflexivity. }
      rewrite E in Fu, Ex. rewrite Ex. destruct (V_sub _ _ Fu) as [_ [Gm V]]. rewrite V.
      destruct (V_mul _ _ Gm) as [_ [_ V']]. rewrite V'. reflexivity. }
  destruct (Sw i Hi) as [Fu [Fg Ex]].
  destruct (raise_ok _ _ Fu Fg) as [_ [_ [Raised Keep]]].
  assert (Own : B (unclamped ys cs x i) = rndF (y2 - rndF (c2 * x3))).
  { destruct Last as [L | [Z1 [_ [Z3 L]]]].
    - assert (E : unclamped ys cs x i = fsub (at_ ys i) (fmul (at_ cs i) (at_ x (i + 1)))).
      { unfold unclamped. replace (Nat.ltb (i + 1) (length ys)) with true by (symmetry; apply Nat.ltb_lt; lia).
        reflexivity. }
      rewrite E in Fu |- *. destruct (V_sub _ _ Fu) as [_ [Gm V]]. rewrite V.
      destruct (V_mul _ _ Gm) as [_ [_ V']]. rewrite V'. unfold y2, c2, x3, c_of, next_of.
      replace (Nat.ltb (i + 1) (order a)) with true by (symmetry; apply Nat.ltb_lt; exact L). reflexivity.
    - unfold unclamped. replace (Nat.ltb (i + 1) (length ys)) with false by (symmetry; apply Nat.ltb_ge; lia).
      unfold c2, x3. rewrite Z1, Z3, Vz, Rmult_0_l, R0, Rminus_0_r. unfold y2. symmetry. apply Same. }
  split.
  - intros Nr. assert (U2 : unraised y2 c2 x2 x3).
    { unfold unraised, x2. rewrite Ex, (Keep Nr). exact Own. }
    exact (admit_both lo di up b p c1 c2 t sv w y1 y2 x1 x2 x3 eq_refl Hp Hc eq_refl eq_refl Hy Np
      _ _ _ _ _ (B residual) eq_refl eq_refl eq_refl eq_refl eq_refl Va
      _ _ _ _ _ _ _ _ (B roundoff) _ (B ms) _ _ (B ss) _ (B alf)
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Vr eq_refl Vm eq_refl eq_refl Vs Ve1' Valf U1 U2).
  - intros Ra Pp. destruct (Raised Ra) as [Eg Lt].
    assert (L2 : rndF (y2 - rndF (c2 * x3)) < x2).
    { rewrite <- Own. unfold x2. rewrite Ex, Eg. exact Lt. }
    exact (admit_raised lo di up b p c1 c2 t sv w y1 y2 x1 x2 x3 eq_refl Hp Hc eq_refl eq_refl Hy Np
      _ _ _ _ _ (B residual) eq_refl eq_refl eq_refl eq_refl eq_refl Va
      _ _ _ _ _ _ _ _ (B roundoff) _ (B ms) _ _ (B ss) _ (B alf)
      eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Vr eq_refl Vm eq_refl eq_refl Vs Ve1' Valf
      U1 Pp L2 (B_fmt (at_ x i))).
Qed.

(** * The sweep's contract *)

Lemma check_rows_pass f rows : check_rows f rows = inr tt -> forall i, In i rows -> f i = inr tt.
Proof.
  induction rows as [| r rows IH]; intros H i []; cbn [check_rows] in H;
    destruct (f r) as [e | []] eqn:E; try discriminate; cbn [bind] in H.
  - subst r. exact E.
  - apply IH; assumption.
Qed.

Lemma check_rows_fail f rows e : check_rows f rows = inl e -> exists i, In i rows /\ f i = inl e.
Proof.
  induction rows as [| r rows IH]; cbn [check_rows]; [discriminate |].
  destruct (f r) as [e' | []] eqn:E; cbn [bind].
  - intros H. injection H as <-. exists r. split; [left; reflexivity | exact E].
  - intros H. destruct (IH H) as [i [I F]]. exists i. split; [right; exact I | exact F].
Qed.

Lemma finite_values a ps cs rhs obstacle x verdict : shaped a = true -> factor a = inr (ps, cs) ->
  solve_obstacle a ps cs rhs obstacle = inr (x, verdict) ->
  forall j, (j < order a)%nat -> finite (at_ x j).
Proof. intros Sh Fa So j Hj. exact (proj1 (proj2 (sweep_above _ _ _ _ _ _ _ Sh Fa So) j Hj)). Qed.

(** An admitted output satisfies, at every row of the original matrix, the
    complementarity conditions within twice the published bound. With
    [sweep_above] it is the exact solution of the problem with each right-hand side
    moved by at most [2 tau]. *)
Theorem obstacle_sound a ps cs rhs obstacle x : shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps, cs) -> solve_obstacle a ps cs rhs obstacle = inr (x, inr tt) ->
  forall i, (i < order a)%nat ->
  - (2 * published a ps cs rhs x i) <= row_residual a rhs x i /\
  (B (at_ x i) <> B (at_ obstacle i) -> row_residual a rhs x i <= 2 * published a ps cs rhs x i).
Proof.
  intros Sh Fm Fa So i Hi.
  pose proof (finite_values _ _ _ _ _ _ _ Sh Fa So) as Fx.
  destruct (solve_obstacle_parts _ _ _ _ _ _ _ So) as [_ [_ [Fr [Fg [_ V]]]]].
  assert (Row : check_row a ps cs rhs obstacle x i = inr tt).
  { apply (check_rows_pass _ _ (eq_sym V)). apply in_seq. lia. }
  destruct (row_check a ps cs rhs obstacle x i Sh Fm Fa Fr Hi Fx) as [E | R]; [congruence |].
  destruct R as [res [ro [bd [al [Fres [Fro [Fbd [E [[P0 P1] [Sl [Su _]]]]]]]]]]].
  rewrite Row in E. symmetry in E.
  assert (Fo : forall y, finite y -> finite (b64_opp y) /\ B (b64_opp y) = - B y).
  { intros y Fy. unfold b64_opp. rewrite is_finite_Bopp, B2R_Bopp. split; [exact Fy | reflexivity]. }
  destruct (Fo ro Fro) as [Fro' Vro]. destruct (Fo bd Fbd) as [Fbd' Vbd].
  assert (Contact : B (at_ x i) <> B (at_ obstacle i) -> lf_eq (at_ x i) (at_ obstacle i) = false).
  { intros N. destruct (lf_eq (at_ x i) (at_ obstacle i)) eqn:C; [| reflexivity].
    apply lf_eq_ok in C; [contradiction | apply Fx; exact Hi | apply at_finite; exact Fg]. }
  assert (Ff : forall y z, finite y -> finite z -> flt y z = false -> B z <= B y).
  { intros y z Fy Fz N. destruct (Rle_or_lt (B z) (B y)) as [L | L]; [exact L |].
    apply (flt_value y z Fy Fz) in L. congruence. }
  destruct (flt res (b64_opp ro) || negb (lf_eq (at_ x i) (at_ obstacle i)) && flt ro res) eqn:First.
  - destruct (flt res (b64_opp bd) || negb (lf_eq (at_ x i) (at_ obstacle i)) && flt bd res) eqn:Second;
      [discriminate |].
    apply orb_false_iff in Second. destruct Second as [S1 S2].
    pose proof (Ff _ _ Fres Fbd' S1) as L. rewrite Vbd in L.
    split; [exact (Sl L) |]. intros N. rewrite (Contact N) in S2. cbn [negb andb] in S2.
    exact (Su (Ff _ _ Fbd Fres S2)).
  - apply orb_false_iff in First. destruct First as [S1 S2].
    pose proof (Ff _ _ Fres Fro' S1) as L. rewrite Vro in L.
    split; [apply Sl; lra |]. intros N. rewrite (Contact N) in S2. cbn [negb andb] in S2.
    pose proof (Ff _ _ Fro Fres S2) as L2. apply Su. lra.
Qed.

(** A refusal names a row whose predecessor the sweep raised, and which is either
    off its obstacle or has a negative exact residual. The positivity hypothesis
    holds in the dominant domain with positive diagonal ([dominant_pivots]) and in
    the sign domain ([sign_pivots]). *)
Theorem obstacle_refusal a ps cs rhs obstacle x e : shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps, cs) -> solve_obstacle a ps cs rhs obstacle = inr (x, inl e) ->
  (forall i, (i < order a)%nat -> 0 < B (at_ ps i)) ->
  e = TdRange \/
  exists k ys, forward (m_lower a) rhs ps = inr ys /\ (S k < order a)%nat /\
    e = TdNotComplementary (S k) /\
    flt (unclamped ys cs x k) (at_ obstacle k) = true /\
    (B (at_ x (S k)) = B (at_ obstacle (S k)) -> row_residual a rhs x (S k) < 0).
Proof.
  intros Sh Fm Fa So Pos.
  pose proof (finite_values _ _ _ _ _ _ _ Sh Fa So) as Fx.
  destruct (solve_obstacle_parts _ _ _ _ _ _ _ So) as [Lr [_ [Fr [Fg [_ V]]]]].
  destruct (sweep_ok _ _ _ _ _ _ _ Sh Fa So) as [_ [ys [Fw [Ly Sw]]]].
  destruct (check_rows_fail _ _ _ (eq_sym V)) as [i [I Row]]. apply in_seq in I.
  assert (Hi : (i < order a)%nat) by lia.
  destruct (row_check a ps cs rhs obstacle x i Sh Fm Fa Fr Hi Fx) as [E | R].
  { left. congruence. }
  destruct R as [res [ro [bd [al [Fres [Fro [Fbd [E [[P0 P1] [_ [_ [Below [Both [Cont Sweep]]]]]]]]]]]]]].
  rewrite Row in E.
  destruct (flt res (b64_opp ro) || negb (lf_eq (at_ x i) (at_ obstacle i)) && flt ro res) eqn:First;
    [| discriminate].
  destruct (flt res (b64_opp bd) || negb (lf_eq (at_ x i) (at_ obstacle i)) && flt bd res) eqn:Second;
    [| discriminate].
  injection E as ->.
  assert (Fo : finite (b64_opp bd) /\ B (b64_opp bd) = - B bd).
  { unfold b64_opp. rewrite is_finite_Bopp, B2R_Bopp. split; [exact Fbd | reflexivity]. }
  destruct Fo as [Fbd' Vbd].
  (* The refused comparison, over the reals. *)
  assert (Out : B res < - B bd \/ (B (at_ x i) <> B (at_ obstacle i) /\ B bd < B res)).
  { apply orb_true_iff in Second. destruct Second as [L | L].
    - left. apply (flt_value _ _ Fres Fbd') in L. rewrite Vbd in L. exact L.
    - right. apply andb_prop in L. destruct L as [N L]. apply negb_true_iff in N.
      split; [| apply (flt_value _ _ Fbd Fres); exact L]. intros Q.
      apply lf_eq_ok in Q; [congruence | apply Fx; exact Hi | apply at_finite; exact Fg]. }
  assert (Raised : match i with O => False | S k => flt (unclamped ys cs x k) (at_ obstacle k) = true end).
  { destruct (match i with O => false | S k => flt (unclamped ys cs x k) (at_ obstacle k) end) eqn:Q.
    { destruct i; [discriminate | exact Q]. }
    exfalso.
    assert (Prev : match i with O => True | S k => flt (unclamped ys cs x k) (at_ obstacle k) = false end)
      by (destruct i; [exact Logic.I | exact Q]).
    destruct (Sweep ys Fw Lr Ly Sw Prev) as [Keep Up].
    destruct (flt (unclamped ys cs x i) (at_ obstacle i)) eqn:Own.
    - pose proof (Below (Up eq_refl (Pos i Hi))) as L.
      destruct (Sw i Hi) as [Fu [Fgi Ex]].
      destruct (raise_ok _ _ Fu Fgi) as [_ [_ [Eg _]]]. destruct (Eg Own) as [Eg' _].
      destruct Out as [O | [N _]]; [lra |]. apply N. rewrite Ex, Eg'. reflexivity.
    - pose proof (Both (Keep eq_refl)) as L. destruct Out as [O | [_ O]]; lra. }
  destruct i as [| k]; [contradiction |]. right. exists k, ys.
  split; [exact Fw |]. split; [exact Hi |]. split; [reflexivity |]. split; [exact Raised |].
  intros Q. destruct (Rlt_or_le (row_residual a rhs x (S k)) 0) as [N | N]; [exact N |]. exfalso.
  pose proof (Below (Cont N)) as L. destruct Out as [O | [O _]]; [lra | contradiction].
Qed.

(** In the sign domain every computed pivot is positive. *)
Theorem sign_positive a ps cs : sign_new a = inr tt -> factor a = inr (ps, cs) ->
  forall i, (i < order a)%nat -> 0 < B (at_ ps i).
Proof.
  intros Sg Fa i Hi. pose proof (sign_pivots a Sg) as P. rewrite Fa in P.
  assert (Fd : forall j, (j < order a)%nat -> 0 < B (at_ (m_diag a) j)).
  { unfold sign_new in Sg. destruct (shaped a); [| discriminate]. cbn [negb] in Sg.
    destruct (finite_matrix a) eqn:F; [| discriminate]. cbn [negb] in Sg.
    destruct (first_nonpositive 0 (m_diag a)) eqn:N; [discriminate |]. intros j Hj.
    assert (G : forall l k, (forall n, finite (at_ l n)) -> first_nonpositive k l = None ->
        forall n, (n < length l)%nat -> 0 < B (at_ l n)).
    { induction l as [| d l IH]; intros k Fl H n Hn; [cbn in Hn; lia |].
      cbn [first_nonpositive] in H. destruct (fle d zero) eqn:C; [discriminate |].
      destruct n as [| n].
      - destruct B_zero as [Fz Vz]. change (0 < B d). destruct (Rlt_or_le 0 (B d)) as [Q | Q]; [exact Q |].
        exfalso. assert (fle d zero = true).
        { apply (proj2 (fle_true d zero (Fl 0%nat) Fz)). rewrite Vz. exact Q. }
        congruence.
      - apply (IH (S k)); [intros m; exact (Fl (S m)) | exact H | cbn in Hn; lia]. }
    apply (G _ 0%nat); [intros n; exact (proj1 (finite_parts a F n)) | exact N | exact Hj]. }
  assert (Le : B (at_ (m_diag a) i) <= B (at_ ps i)).
  { unfold order in Hi. unfold at_. clear Fa Fd. revert i Hi.
    induction P as [| p d ps' ds H _ IH]; intros i Hi; [cbn in Hi; lia |].
    destruct i as [| i]; [exact H |]. apply IH. cbn in Hi. lia. }
  pose proof (Fd i Hi). lra.
Qed.

(** The admission guarantee: where every row following a raised one is at its
    obstacle with a nonnegative exact residual, as when the raised rows are one
    final block with [A x - rhs >= 0] on it, only [Range] can refuse. *)
Theorem obstacle_admitted a ps cs rhs obstacle x verdict ys : shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps, cs) -> solve_obstacle a ps cs rhs obstacle = inr (x, verdict) ->
  (forall i, (i < order a)%nat -> 0 < B (at_ ps i)) ->
  forward (m_lower a) rhs ps = inr ys ->
  (forall k, (S k < order a)%nat -> flt (unclamped ys cs x k) (at_ obstacle k) = true ->
     B (at_ x (S k)) = B (at_ obstacle (S k)) /\ 0 <= row_residual a rhs x (S k)) ->
  verdict = inr tt \/ verdict = inl TdRange.
Proof.
  intros Sh Fm Fa So Pos Fw Cond. destruct verdict as [e | []]; [| left; reflexivity]. right.
  destruct (obstacle_refusal a ps cs rhs obstacle x e Sh Fm Fa So Pos) as [-> | K]; [reflexivity |].
  destruct K as [k [ys' [Fw' [Hk [_ [Raised Neg]]]]]].
  rewrite Fw in Fw'. injection Fw' as <-.
  destruct (Cond k Hk Raised) as [At Ge]. pose proof (Neg At). lra.
Qed.
