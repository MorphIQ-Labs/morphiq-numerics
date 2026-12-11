(** The sign bit of a binary64 encoding: setting it negates the value, and
    [Z.land]/[Z.lor] with it read and write the sign.  Shared by the lane
    kernels that copy a sign with integer operations. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 RoundingCore RoundingTest Grid.
From Interval Require Import Tactic.
Open Scope R_scope.

Definition sign_bit : Z := 2 ^ 63.

(** Setting the sign bit negates the value of an encoding. *)
Lemma split_hi n : (0 <= n < 2 ^ 63)%Z ->
  split_bits 52 11 (n + 2 ^ 63) = (true, snd (fst (split_bits 52 11 n)), snd (split_bits 52 11 n)) /\
  fst (fst (split_bits 52 11 n)) = false.
Proof.
  intros H. unfold split_bits. cbn [fst snd].
  assert (E1 : (2 ^ 52 * 2 ^ 11 <=? n + 2 ^ 63)%Z = true) by (apply Z.leb_le; lia).
  assert (E2 : (2 ^ 52 * 2 ^ 11 <=? n)%Z = false) by (apply Z.leb_gt; lia).
  rewrite E1, E2. split; [ | reflexivity].
  assert (M : ((n + 2 ^ 63) mod 2 ^ 52 = n mod 2 ^ 52)%Z).
  { replace (2 ^ 63)%Z with (2 ^ 11 * 2 ^ 52)%Z by reflexivity. rewrite Z.mod_add by lia. reflexivity. }
  assert (D : ((n + 2 ^ 63) / 2 ^ 52 = n / 2 ^ 52 + 2 ^ 11)%Z).
  { replace (2 ^ 63)%Z with (2 ^ 11 * 2 ^ 52)%Z by reflexivity. rewrite Z.div_add by lia. reflexivity. }
  rewrite M, D.
  pose proof (Z.mod_add (n / 2 ^ 52) 1 (2 ^ 11) ltac:(lia)) as Hm. rewrite Z.mul_1_l in Hm. rewrite Hm. reflexivity.
Qed.

Lemma fneg_f2r p z : F2R (Float radix2 (Z.neg p) z) = - F2R (Float radix2 (Z.pos p) z).
Proof. unfold F2R; simpl. replace (IZR (Z.neg p)) with (- IZR (Z.pos p)) by (rewrite <- opp_IZR; reflexivity). ring. Qed.

Lemma fnn p z : 0 <= F2R (Float radix2 (Z.pos p) z).
Proof. apply F2R_ge_0. simpl. lia. Qed.

Lemma bits_sign n : (0 <= n < 2 ^ 63)%Z ->
  (finite (b64_of_bits (n + 2 ^ 63)) <-> finite (b64_of_bits n)) /\
  (finite (b64_of_bits n) -> B (b64_of_bits (n + 2 ^ 63)) = - B (b64_of_bits n) /\ 0 <= B (b64_of_bits n)).
Proof.
  intros H. destruct (split_hi n H) as [S1 S2].
  unfold b64_of_bits, binary_float_of_bits. rewrite !is_finite_FF2B, !B2R_FF2B.
  unfold binary_float_of_bits_aux. rewrite S1.
  destruct (split_bits 52 11 n) as [[s m] e] eqn:Sp. cbn [fst snd] in S2, S1 |- *. subst s.
  destruct (Zeq_bool e 0); [destruct m | destruct (Zeq_bool e (2 ^ 11 - 1)); [destruct m | destruct (m + 2 ^ 52)%Z]];
    cbn [is_finite_FF FF2R cond_Zopp]; (split; [tauto | intros Fn]);
    first [ discriminate Fn | split; [exact (fneg_f2r _ _) | exact (fnn _ _)] | (split; [simpl; lra | simpl; lra]) ].
Qed.

Lemma bits_round x : b64_of_bits (bits_of_b64 x) = x.
Proof. unfold b64_of_bits, bits_of_b64. exact (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl x). Qed.

Lemma bits_range x : (0 <= bits_of_b64 x < 2 ^ 64)%Z.
Proof. exact (bits_of_binary_float_range 52 11 eq_refl eq_refl x). Qed.

Lemma land_sign m : (0 <= m < 2 ^ 63)%Z ->
  Z.land m (2 ^ 63) = 0%Z /\ Z.land (m + 2 ^ 63) (2 ^ 63) = (2 ^ 63)%Z.
Proof.
  intros H. split; apply Z.bits_inj'; intros k Hk; rewrite Z.land_spec, Z.pow2_bits_eqb by lia;
    destruct (63 =? k)%Z eqn:E.
  - apply Z.eqb_eq in E. subst k. rewrite Z.bits_0, Bool.andb_true_r.
    destruct (Z.testbit m 63) eqn:Tb; [ | reflexivity].
    apply Z.testbit_true in Tb; [ | lia]. rewrite Z.div_small in Tb by lia. discriminate Tb.
  - rewrite Bool.andb_false_r. symmetry. apply Z.bits_0.
  - apply Z.eqb_eq in E. subst k. rewrite Bool.andb_true_r.
    apply (proj2 (Z.testbit_true (m + 2 ^ 63) 63 ltac:(lia))).
    replace ((m + 2 ^ 63) / 2 ^ 63)%Z with 1%Z by (apply Z.div_unique_pos with (r := m); [split; lia | lia]).
    reflexivity.
  - rewrite Bool.andb_false_r. reflexivity.
Qed.


Lemma lor_sign v : (0 <= v < 2 ^ 63)%Z -> Z.lor v (2 ^ 63) = (v + 2 ^ 63)%Z.
Proof.
  intros H. destruct (land_sign v H) as [L _]. rewrite <- (Z.lxor_lor v (2 ^ 63) L). symmetry. apply Z.add_nocarry_lxor. exact L.
Qed.


(** [x] is the encoding of [n0], negated when the sign bit is set. *)
Lemma sign_split x : finite x ->
  exists n0, (0 <= n0 < 2 ^ 63)%Z /\ finite (b64_of_bits n0) /\ 0 <= B (b64_of_bits n0) /\
    ((bits_of_b64 x = n0 /\ B x = B (b64_of_bits n0)) \/
     (bits_of_b64 x = (n0 + 2 ^ 63)%Z /\ B x = - B (b64_of_bits n0))).
Proof.
  intros Fx. pose proof (bits_range x) as Hr. set (n := bits_of_b64 x) in *.
  assert (Hx : x = b64_of_bits n) by (symmetry; apply bits_round).
  destruct (Z_lt_ge_dec n (2 ^ 63)) as [Lo | Hi].
  - assert (Fn : finite (b64_of_bits n)) by (rewrite <- Hx; exact Fx).
    exists n. split; [lia | ]. split; [exact Fn | ]. split.
    + exact (proj2 (proj2 (bits_sign n ltac:(lia)) Fn)).
    + left. split; [reflexivity | rewrite Hx; reflexivity].
  - set (n0 := (n - 2 ^ 63)%Z).
    assert (Hn : n = (n0 + 2 ^ 63)%Z) by (unfold n0; lia).
    assert (R0 : (0 <= n0 < 2 ^ 63)%Z) by (unfold n0; lia).
    assert (Fn : finite (b64_of_bits (n0 + 2 ^ 63))) by (rewrite <- Hn, <- Hx; exact Fx).
    destruct (bits_sign n0 R0) as [Hf Hb].
    assert (Fn0 : finite (b64_of_bits n0)) by (apply Hf; exact Fn).
    exists n0. split; [exact R0 | ]. split; [exact Fn0 | ].
    destruct (Hb Fn0) as [Hneg Hnn]. split; [exact Hnn | ].
    right. split; [exact Hn | ]. rewrite Hx, Hn. exact Hneg.
Qed.
