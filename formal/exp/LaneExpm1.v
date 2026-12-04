(** [expm1] on SIMD lanes (docs/lanes.md §4, crates/morphiq-numerics/src/expm1/lanes.rs). *)

From Coq Require Import ZArith Reals Lia Lra Psatz Classical Bool Btauto.
From Flocq Require Import Core Relative IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Grid Encodings RoundingConstant RoundingTest
  LaneModel LaneDecide LaneTwoProd LaneDw LaneRelative.
From Gappa Require Gappa_definitions Gappa_round_def.
From Interval Require Import Tactic.
Require Import TableCheck.
Require ExpReduction ExpStageTables StageGappa ExpStageReduction ExpStageA ExpStageB ExpFast LaneStaged LaneExp
  Expm1Tables Expm1SmallPoly Expm1SmallSquare Expm1SmallSum Expm1SmallFast Expm1GeneralFast Exp2.
Import ExpStageTables StageGappa ExpStageReduction ExpStageA ExpStageB LaneStaged Expm1Tables Expm1SmallPoly Expm1SmallSquare
  Expm1SmallSum Expm1SmallFast.

Open Scope R_scope.

(** * The small polynomial *)

Section Small.
Variable fma : bool.

Definition ems_w8 (x : vec) : vec := vadd (vsplat em_c8) (vmul x (vsplat em_c9)).
Definition ems_w7 (x : vec) : vec := vadd (vsplat em_c7) (vmul x (ems_w8 x)).
Definition ems_w6 (x : vec) : vec := vadd (vsplat em_c6) (vmul x (ems_w7 x)).
Definition ems_w5 (x : vec) : vec := vadd (vsplat em_c5) (vmul x (ems_w6 x)).
Definition ems_w4 (x : vec) : vec := vadd (vsplat em_c4) (vmul x (ems_w5 x)).
Definition ems_w (x : vec) : vec := vadd (vsplat em_c3) (vmul x (ems_w4 x)).
Definition ems_sq (x : vec) : dwv := vtwo_prod fma x x.
Definition ems_t (x : vec) : vec := vmul (vmul x (fst (ems_sq x))) (ems_w x).
Definition ems_half (x : vec) : dwv :=
  vtwo_sum (vmul (vsplat ExpFast.c_half) (fst (ems_sq x))) (vmul (vsplat ExpFast.c_half) (snd (ems_sq x))).
Definition small_fast (x : vec) : dwv :=
  vadd_f64 (vadd_dw (x, vsplat ExpFast.c_zero) (ems_half x)) (ems_t x).

Lemma efv_eq x : em_small_fast_value x = add_f64_64 (fst (em_small_sum x)) (snd (em_small_sum x)) (em_tail x).
Proof. unfold em_small_fast_value. destruct (em_small_sum x). reflexivity. Qed.

Lemma ess_eq x : em_small_sum x = add64 x ExpFast.c_zero (fst (em_half_square x)) (snd (em_half_square x)).
Proof. unfold em_small_sum. destruct (em_half_square x). reflexivity. Qed.

Lemma ehs_eq x : em_half_square x =
  two_sum64 (fmul ExpFast.c_half (fst (two_prod64 x x))) (fmul ExpFast.c_half (snd (two_prod64 x x))).
Proof. unfold em_half_square. destruct (two_prod64 x x). reflexivity. Qed.

Lemma ems_t_eq (x : vec) i : fst (ems_sq x) i = fmul (x i) (x i) -> ems_t x i = em_tail (x i).
Proof.
  intros H. unfold ems_t, em_tail. cbv [vmul]. rewrite H.
  cbv [ems_w ems_w4 ems_w5 ems_w6 ems_w7 ems_w8 vmul vadd vsplat em_horner]. reflexivity.
Qed.

(** On a lane in the small region the lane's words are [em_small_fast_value]'s. *)
Lemma small_dom (xi : f64) : /2 ^ 54 <= Rabs (B xi) <= /32 -> in_two_prod_domain (B xi) (B xi).
Proof.
  intros X. right. rewrite Rabs_mult.
  apply Rle_trans with (bpow radix2 (-108)); [apply bpow_le; lia | ].
  assert (E : bpow radix2 (-108) = bpow radix2 (-54) * bpow radix2 (-54)) by (rewrite <- bpow_plus; reflexivity).
  assert (P : bpow radix2 (-54) = /2 ^ 54) by exact (bpow_m 54).
  rewrite E. pose proof (Rabs_pos (B xi)). assert (0 < bpow radix2 (-54)) by apply bpow_gt_0. rewrite P in *. nra.
Qed.

Lemma add_f64_64_cong a b c p c' : (a, b) = p -> c = c' -> add_f64_64 a b c = add_f64_64 (fst p) (snd p) c'.
Proof. intros H1 H2. subst. reflexivity. Qed.

Lemma small_fast_lane (x : vec) i : finite (x i) -> /2 ^ 54 <= Rabs (B (x i)) <= /32 ->
  (fst (small_fast x) i, snd (small_fast x) i) = em_small_fast_value (x i).
Proof.
  intros Fx X.
  assert (P5 : bpow radix2 (-5) = /2 ^ 5) by exact (bpow_m 5).
  assert (Ax : Rabs (B (x i)) <= bpow radix2 (-5)) by (rewrite P5; lra).
  pose proof (vtwo_prod_snd fma (-5) (-5) x x i Fx Fx Ax Ax ltac:(lia) ltac:(lia) ltac:(lia) (small_dom (x i) X)) as T.
  assert (Hsh : fst (ems_sq x) i = fmul (x i) (x i)) by (unfold ems_sq; apply vtwo_prod_fst).
  assert (Hsl : snd (ems_sq x) i = snd (two_prod64 (x i) (x i))) by (unfold ems_sq; exact T).
  assert (HH : (fst (ems_half x) i, snd (ems_half x) i) = em_half_square (x i)).
  { unfold ems_half. rewrite vtwo_sum_lane. rewrite ehs_eq. rewrite (two_prod64_fst (x i) (x i)).
    cbv [vmul vsplat]. rewrite Hsh, Hsl. reflexivity. }
  pose proof (f_equal fst HH) as H1. pose proof (f_equal snd HH) as H2. cbn [fst snd] in H1, H2.
  assert (P1 : (fst (vadd_dw (x, vsplat ExpFast.c_zero) (ems_half x)) i, snd (vadd_dw (x, vsplat ExpFast.c_zero) (ems_half x)) i)
               = em_small_sum (x i)).
  { rewrite vadd_dw_lane. cbn [fst snd]. unfold vsplat. rewrite ess_eq, H1, H2. reflexivity. }
  unfold small_fast. rewrite vadd_f64_lane. rewrite efv_eq.
  exact (add_f64_64_cong _ _ _ _ _ P1 (ems_t_eq x i Hsh)).
Qed.

End Small.
