(** [erfcx]'s table stage on lanes ([crates/morphiq-numerics/src/erfcx/lanes.rs],
    [table]): on every lane the pair it returns is the scalar [table_eval64] of
    the lane's argument.

    Each lane reads its table row and reduced argument through the scalar
    [t_reduce] ([table_reduce64]); every operation after that is a lane
    operation applied in the scalar's order, so the pair is the scalar's
    ([table_lane_ok]). *)

From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Mul IEEE64Eft LaneModel LaneInt LaneDw.
Require Import StageGappa ErfcxTableData ErfcxTableCoefficient ErfcxTableSplit ErfcxTableProducts
  ErfcxTableEvaluation ErfcxTableReduction ErfcxTableEntry LaneLn.
Import ListNotations.
Open Scope R_scope.

(** * The model *)

Definition tb_red (x : vec) (i : nat) := table_reduce64 (x i).
Definition tb_idx (x : vec) (i : nat) : nat := Z.to_nat (fst (fst (fst (tb_red x i)))).
Definition tb_h (x : vec) : vec := fun i => snd (fst (tb_red x i)).
Definition tb_e (x : vec) (i : nat) : Z := snd (tb_red x i).
Definition tb_shift (x : vec) : vec :=
  fun i => b64_of_bits (Z.lor (Z.shiftl (1052 + tb_e x i) 52) (2 ^ 51)).
Definition tb_coef (x : vec) (j : nat) : vec := fun i => coef (tb_idx x i) j.
Definition tb_cut (w : Z) (a : vec) : vec := vto_float (vand_u (vto_bits a) (usplat (2 ^ 64 - 2 ^ w))).

Definition tl_hh (x : vec) : vec := vsub (vadd (tb_h x) (tb_shift x)) (tb_shift x).
Definition tl_l (x : vec) : vec := vsub (tb_h x) (tl_hh x).
Definition tl_a1 (x : vec) : vec := tb_cut 18 (tb_coef x 2%nat).
Definition tl_b1 (x : vec) : vec := vadd (vsub (tb_coef x 2%nat) (tl_a1 x)) (tb_coef x 3%nat).
Definition tl_a2 (x : vec) : vec := tb_cut 36 (tb_coef x 4%nat).
Definition tl_b2 (x : vec) : vec := vadd (vsub (tb_coef x 4%nat) (tl_a2 x)) (tb_coef x 5%nat).
Definition tl_p1 (x : vec) : vec := vmul (tl_a1 x) (tl_hh x).
Definition tl_sq (x : vec) : vec := vmul (tl_hh x) (tl_hh x).
Definition tl_p2 (x : vec) : vec := vmul (tl_a2 x) (tl_sq x).
Definition tl_q (x : vec) : vec :=
  let st (c rest : vec) := vadd c (vmul (tb_h x) rest) in
  st (tb_coef x 6%nat) (st (tb_coef x 7%nat) (st (tb_coef x 8%nat) (st (tb_coef x 9%nat)
    (st (tb_coef x 10%nat) (st (tb_coef x 11%nat) (tb_coef x 12%nat)))))).
Definition tl_lh (x : vec) : vec := vmul (tl_l x) (vadd (tb_h x) (tl_hh x)).
Definition tl_h2 (x : vec) : vec := vadd (tl_sq x) (tl_lh x).
Definition tl_t3 (x : vec) : vec := vmul (vmul (tl_h2 x) (tb_h x)) (tl_q x).
Definition tl_r1 (x : vec) : vec := vadd (vmul (tl_a1 x) (tl_l x)) (vmul (tl_b1 x) (tb_h x)).
Definition tl_r2 (x : vec) : vec := vadd (vmul (tb_coef x 4%nat) (tl_lh x)) (vmul (tl_b2 x) (tl_sq x)).
Definition tl_rest (x : vec) : vec := vadd (vadd (vadd (tb_coef x 1%nat) (tl_r1 x)) (tl_r2 x)) (tl_t3 x).

Definition table_lane (x : vec) : dwv :=
  let s1 := vfast_two_sum (tb_coef x 0%nat) (tl_p1 x) in
  let s2 := vfast_two_sum (fst s1) (tl_p2 x) in
  vfast_two_sum (fst s2) (vadd (vadd (snd s1) (snd s2)) (tl_rest x)).

(** * The proof *)

Lemma table_words_range : forallb (fun row => forallb (fun b => (0 <=? b)%Z && (b <? 2 ^ 64)%Z) row) table_words = true.
Proof. vm_compute. reflexivity. Qed.

Lemma table_word_range i k : (i < 177)%nat -> (k < 13)%nat -> (0 <= table_word i k < 2 ^ 64)%Z.
Proof.
  intros I K. pose proof table_words_range as R.
  apply forallb_forall with (x := nth i table_words []) in R.
  - pose proof table_word_checks as C.
    apply forallb_forall with (x := nth i table_words []) in C.
    + apply andb_true_iff in C as [Length _]. apply Nat.eqb_eq in Length.
      apply forallb_forall with (x := table_word i k) in R.
      * apply andb_true_iff in R as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
      * apply nth_In. rewrite Length. exact K.
    + apply nth_In. rewrite table_words_length. exact I.
  - apply nth_In. rewrite table_words_length. exact I.
Qed.

Lemma land_hi b w : (0 <= b < 2 ^ 64)%Z -> (0 <= w <= 64)%Z ->
  Z.land b (2 ^ 64 - 2 ^ w) = Z.land b (Z.lnot (2 ^ w - 1)).
Proof.
  intros Hb Hw.
  assert (M : (2 ^ 64 - 2 ^ w)%Z = Z.land (Z.lnot (2 ^ w - 1)) (Z.ones 64)).
  { rewrite Z.land_ones by lia.
    replace (Z.lnot (2 ^ w - 1)) with (- 2 ^ w)%Z by (pose proof (Z.add_lnot_diag (2 ^ w - 1)); lia).
    assert (Hp : (2 ^ w <= 2 ^ 64)%Z) by (apply Z.pow_le_mono_r; lia).
    assert (Hq : (0 < 2 ^ w)%Z) by (apply Z.pow_pos_nonneg; lia).
    apply Z.mod_unique_pos with (q := (-1)%Z); lia. }
  assert (Hb' : Z.land b (Z.ones 64) = b) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite M.
  transitivity (Z.land (Z.land b (Z.ones 64)) (Z.lnot (2 ^ w - 1))); [ | rewrite Hb'; reflexivity].
  rewrite <- !Z.land_assoc. f_equal. apply Z.land_comm.
Qed.

Lemma coef_bits i k : (i < 177)%nat -> (k < 13)%nat -> bits_of_b64 (coef i k) = table_word i k.
Proof.
  intros I K. unfold coef. apply bits_roundtrip. exact (table_word_range i k I K).
Qed.

Lemma tb_cut_lane w x j i : (tb_idx x i < 177)%nat -> (j < 13)%nat -> (0 <= w <= 64)%Z ->
  tb_cut w (tb_coef x j) i = b64_of_bits (truncated_bits (table_word (tb_idx x i) j) w).
Proof.
  intros I J W. unfold tb_cut, vto_float, vand_u, vto_bits, usplat, tb_coef.
  rewrite coef_bits by assumption. unfold truncated_bits.
  rewrite land_hi by (try assumption; exact (table_word_range _ _ I J)). reflexivity.
Qed.

Lemma tb_shift_lane x i : (0 <= tb_e x i <= 3)%Z -> tb_shift x i = table_shifter (tb_e x i).
Proof.
  intros E. unfold tb_shift, table_shifter.
  assert (C : tb_e x i = 0%Z \/ tb_e x i = 1%Z \/ tb_e x i = 2%Z \/ tb_e x i = 3%Z) by lia.
  destruct C as [C | [C | [C | C]]]; rewrite C; reflexivity.
Qed.

Lemma vfts_fst a b i : fst (vfast_two_sum a b) i = fst (fast_two_sum64 (a i) (b i)).
Proof. exact (f_equal fst (vfast_two_sum_lane a b i)). Qed.
Lemma vfts_snd a b i : snd (vfast_two_sum a b) i = snd (fast_two_sum64 (a i) (b i)).
Proof. exact (f_equal snd (vfast_two_sum_lane a b i)). Qed.

Local Opaque table_words table_word.

Theorem table_lane_ok x i : finite (x i) -> -/2 <= B (x i) < 16 ->
  (fst (table_lane x) i, snd (table_lane x) i) = table_eval64 (x i).
Proof.
  intros Fx X.
  pose proof (table_reduce_ieee (x i) Fx X) as R.
  destruct (table_reduce64 (x i)) as [[[ix c] h] e] eqn:Red.
  cbn [fst snd] in R. destruct R as [I [E _]].
  assert (Ix : (Z.to_nat ix < 177)%nat) by lia.
  assert (Eq : tb_e x i = e) by (unfold tb_e, tb_red; rewrite Red; reflexivity).
  assert (Sh : tb_shift x i = table_shifter e)
    by (rewrite tb_shift_lane; [rewrite Eq; reflexivity | rewrite Eq; exact E]).
  assert (Idx : tb_idx x i = Z.to_nat ix) by (unfold tb_idx, tb_red; rewrite Red; reflexivity).
  assert (Hh : tb_h x i = h) by (unfold tb_h, tb_red; rewrite Red; reflexivity).
  assert (Hc : forall j, tb_coef x j i = coef (Z.to_nat ix) j) by (intro j; unfold tb_coef; rewrite Idx; reflexivity).
  assert (C1 : tl_a1 x i = b64_of_bits (truncated_bits (table_word (Z.to_nat ix) 2) 18))
    by (unfold tl_a1; rewrite tb_cut_lane; [rewrite Idx; reflexivity | rewrite Idx; exact Ix | lia | lia]).
  assert (C2 : tl_a2 x i = b64_of_bits (truncated_bits (table_word (Z.to_nat ix) 4) 36))
    by (unfold tl_a2; rewrite tb_cut_lane; [rewrite Idx; reflexivity | rewrite Idx; exact Ix | lia | lia]).
  assert (Split : (tl_hh x i, tl_l x i) = table_split64 h e).
  { unfold tl_l, tl_hh, table_split64. cbv [vsub vadd]. rewrite Sh, Hh. reflexivity. }
  assert (Lead : table_leading64 (Z.to_nat ix) (tl_hh x i) =
    (tl_a1 x i, tl_b1 x i, coef (Z.to_nat ix) 4, tl_b2 x i, tl_p1 x i, tl_sq x i, tl_p2 x i)).
  { unfold table_leading64, leading64, coefficient64.
    unfold tl_b1, tl_b2, tl_p1, tl_p2, tl_sq. cbv [vadd vsub vmul].
    rewrite C1, C2. rewrite !Hc. unfold coef. reflexivity. }
  assert (Q : tl_q x i = horner64 h (tail_coefs (Z.to_nat ix))).
  { unfold tl_q, tail_coefs. cbn [seq map horner64]. unfold horner_step64. cbv beta zeta delta [vadd vmul]. rewrite ?Hh, ?Hc. reflexivity. }
  assert (Rest : table_rest64 (coef (Z.to_nat ix) 1) (tl_a1 x i) (tl_b1 x i) (coef (Z.to_nat ix) 4) (tl_b2 x i)
                   h (tl_hh x i) (tl_l x i) (tl_sq x i) (horner64 h (tail_coefs (Z.to_nat ix))) = tl_rest x i).
  { unfold table_rest64, tl_rest, tl_r1, tl_r2, tl_t3, tl_h2, tl_lh. cbv [vadd vmul].
    rewrite <- Q. rewrite ?Hh, ?Hc. reflexivity. }
  unfold table_eval64. rewrite Red. unfold table_polynomial64.
  rewrite <- Split. cbv iota beta. rewrite Lead. cbv iota beta zeta. rewrite Rest.
  unfold table_sum64, table_lane. cbv beta zeta.
  rewrite vfast_two_sum_lane. cbv beta delta [vadd].
  repeat (rewrite vfts_fst || rewrite vfts_snd). rewrite ?Hc, ?Rest.
  destruct (fast_two_sum64 (coef (Z.to_nat ix) 0) (tl_p1 x i)) as [s e1]; cbn [fst snd].
  destruct (fast_two_sum64 s (tl_p2 x i)) as [s2 e2]; cbn [fst snd].
  reflexivity.
Qed.
