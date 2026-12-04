(** The model of the library's SIMD lanes (docs/lanes.md, docs/arch.md).

    A lane kernel is generic over the backend trait [Simd]; each of its
    operations acts on every lane alone. A vector is therefore a function
    from the lane index to a binary64 (or a 64-bit word, or a flag), and an
    operation is the scalar operation at each index. The model below is the
    whole of that trait the kernels use. What it assumes of the hardware is
    stated in docs/arch.md ("What the proofs assume"): that each backend's
    instruction for an operation returns, in every lane, the IEEE 754
    round-to-nearest-even result of the scalar operation (so [add] is
    [fadd] lane by lane), that an ordered comparison is false when an
    operand is NaN, that the integer instructions are modular on 64 bits,
    and that the floating-point environment is the default one. A lane
    holding a NaN has an unspecified payload in hardware; no kernel reads the
    payload, and the lane theorems never depend on it.

    This file also proves the one fact about encodings every kernel's
    screen needs: [|x| < c] on the float compares as the encodings do. *)

From Coq Require Import Reals ZArith Lia Lra Btauto.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 Encodings RoundingGaps RoundingTest.

Open Scope Z_scope.

(** * Vectors *)

Definition vec := nat -> f64.
Definition words := nat -> Z.
Definition vmask := nat -> bool.

Definition fcmp64 (a b : f64) : option comparison := Bcompare 53 1024 a b.
Definition flt (a b : f64) : bool :=
  match fcmp64 a b with Some Lt => true | _ => false end.
Definition fle (a b : f64) : bool :=
  match fcmp64 a b with Some Lt | Some Eq => true | _ => false end.

Definition two64 : Z := 2 ^ 64.

Section Ops.

Definition vsplat (x : f64) : vec := fun _ => x.
Definition vadd (a b : vec) : vec := fun i => fadd (a i) (b i).
Definition vsub (a b : vec) : vec := fun i => fsub (a i) (b i).
Definition vmul (a b : vec) : vec := fun i => fmul (a i) (b i).
Definition vabs (a : vec) : vec := fun i => b64_abs (a i).
Definition vlt (a b : vec) : vmask := fun i => flt (a i) (b i).
Definition vle (a b : vec) : vmask := fun i => fle (a i) (b i).
Definition vselect (m : vmask) (a b : vec) : vec := fun i => if m i then a i else b i.

Definition usplat (x : Z) : words := fun _ => x.
Definition vto_bits (a : vec) : words := fun i => bits_of_b64 (a i).
Definition vto_float (a : words) : vec := fun i => b64_of_bits (a i).
Definition vand_u (a b : words) : words := fun i => Z.land (a i) (b i).
Definition vsub_u (a b : words) : words := fun i => (a i - b i) mod two64.
Definition veq_u (a b : words) : vmask := fun i => (a i =? b i).

(** [mask_bits] of the first [w] lanes. *)
Fixpoint mask_bits (w : nat) (m : vmask) : Z :=
  match w with
  | O => 0
  | S w' => if m w' then Z.setbit (mask_bits w' m) (Z.of_nat w') else mask_bits w' m
  end.

Lemma mask_bits_test w m i : Z.testbit (mask_bits w m) (Z.of_nat i) = ((i <? w)%nat && m i)%bool.
Proof.
  induction w as [ | w IH]; cbn [mask_bits].
  - rewrite Z.bits_0. reflexivity.
  - assert (L : (i <? S w)%nat = ((i <? w)%nat || (i =? w)%nat)%bool).
    { destruct (Nat.lt_trichotomy i w) as [L | [E | G]].
      - rewrite (proj2 (Nat.ltb_lt i w) L), (proj2 (Nat.ltb_lt i (S w)) ltac:(lia)). reflexivity.
      - subst. rewrite Nat.ltb_irrefl, Nat.eqb_refl, (proj2 (Nat.ltb_lt w (S w)) ltac:(lia)). reflexivity.
      - rewrite (proj2 (Nat.ltb_ge i w) ltac:(lia)), (proj2 (Nat.eqb_neq i w) ltac:(lia)),
          (proj2 (Nat.ltb_ge i (S w)) ltac:(lia)). reflexivity. }
    assert (EQ : forall b, ((i <? S w)%nat && b = ((i <? w)%nat && b) || ((i =? w)%nat && b))%bool).
    { intros b. rewrite L. destruct b, (i <? w)%nat, (i =? w)%nat; reflexivity. }
    rewrite EQ.
    destruct (m w) eqn:Hm; cbv iota.
    + rewrite Z.setbit_spec', Z.lor_spec, IH, Z.pow2_bits_eqb by lia.
      destruct (Nat.eq_dec i w) as [-> | N].
      * rewrite Hm, Z.eqb_refl, Nat.eqb_refl. btauto.
      * assert (E : (Z.of_nat w =? Z.of_nat i) = false) by (apply Z.eqb_neq; lia).
        assert (E2 : (i =? w)%nat = false) by (apply Nat.eqb_neq; lia).
        rewrite E, E2. btauto.
    + rewrite IH. destruct (Nat.eq_dec i w) as [-> | N].
      * rewrite Hm. btauto.
      * assert (E2 : (i =? w)%nat = false) by (apply Nat.eqb_neq; lia).
        rewrite E2. btauto.
Qed.

End Ops.

(** * The magnitude of an encoding *)

(** The magnitude [a = b mod 2^63] of an encoding, below [2047·2^52], is the
    number with integer significand [sig_of a] and exponent [exp_of a]. *)
Definition sig_of (a : Z) : Z := if (a <? 2 ^ 52)%Z then a else (a mod 2 ^ 52 + 2 ^ 52)%Z.
Definition exp_of (a : Z) : Z := (Z.max (a / 2 ^ 52) 1 - 1075)%Z.
Definition Va (a : Z) : R := (IZR (sig_of a) * bpow radix2 (exp_of a))%R.

Lemma Va_fields E M : (0 <= E)%Z -> (0 <= M < 2 ^ 52)%Z ->
  Va (E * 2 ^ 52 + M) = (IZR (if (E =? 0)%Z then M else (M + 2 ^ 52)%Z) * bpow radix2 (Z.max E 1 - 1075))%R.
Proof.
  intros HE HM. unfold Va, sig_of, exp_of.
  assert (Dq : ((E * 2 ^ 52 + M) / 2 ^ 52 = E)%Z).
  { rewrite Z.div_add_l by lia. rewrite (Z.div_small M) by lia. lia. }
  assert (Mq : ((E * 2 ^ 52 + M) mod 2 ^ 52 = M)%Z).
  { rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small. lia. }
  rewrite Dq, Mq.
  destruct (E =? 0)%Z eqn:Ez.
  - apply Z.eqb_eq in Ez. subst E. replace (0 * 2 ^ 52 + M)%Z with M by lia.
    replace (M <? 2 ^ 52)%Z with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - apply Z.eqb_neq in Ez.
    replace ((E * 2 ^ 52 + M) <? 2 ^ 52)%Z with false by (symmetry; apply Z.ltb_ge; nia). reflexivity.
Qed.

Lemma Va_step E M : (0 <= E)%Z -> (0 <= M < 2 ^ 52)%Z ->
  (Va (E * 2 ^ 52 + M) < Va (E * 2 ^ 52 + M + 1))%R.
Proof.
  intros HE HM. destruct (Z.lt_ge_cases (M + 1) (2 ^ 52)) as [L | G].
  - replace (E * 2 ^ 52 + M + 1)%Z with (E * 2 ^ 52 + (M + 1))%Z by lia.
    rewrite Va_fields by lia. rewrite Va_fields by lia.
    destruct (E =? 0)%Z; apply Rmult_lt_compat_r; try apply bpow_gt_0; apply IZR_lt; lia.
  - assert (M1 : (M + 1 = 2 ^ 52)%Z) by lia.
    replace (E * 2 ^ 52 + M + 1)%Z with ((E + 1) * 2 ^ 52 + 0)%Z by lia.
    rewrite Va_fields by lia. rewrite Va_fields by lia.
    assert (Z1 : (E + 1 =? 0)%Z = false) by (apply Z.eqb_neq; lia).
    rewrite Z1.
    assert (Mx : Z.max (E + 1) 1 = (E + 1)%Z) by (apply Z.max_l; lia). rewrite Mx.
    destruct (Z.eq_dec E 0) as [-> | N].
    + change (0 + 1)%Z with 1%Z. change (Z.max 0 1) with 1%Z.
      assert (B1 : (0 < bpow radix2 (1 - 1075))%R) by apply bpow_gt_0.
      change (0 =? 0)%Z with true.
      assert (M0 : (IZR M < IZR (0 + 2 ^ 52))%R) by (apply IZR_lt; lia).
      apply Rmult_lt_compat_r; [exact B1 | exact M0].
    + assert (Ez : (E =? 0)%Z = false) by (apply Z.eqb_neq; exact N). rewrite Ez.
      rewrite (Z.max_l E 1) by lia.
      assert (P : bpow radix2 (E + 1 - 1075) = (2 * bpow radix2 (E - 1075))%R).
      { replace (E + 1 - 1075)%Z with (1 + (E - 1075))%Z by lia. rewrite bpow_plus. reflexivity. }
      rewrite P.
      assert (B1 : (0 < bpow radix2 (E - 1075))%R) by apply bpow_gt_0.
      assert (M0 : (IZR M < IZR (2 ^ 52))%R) by (apply IZR_lt; lia).
      rewrite plus_IZR. rewrite plus_IZR. change (IZR 0) with 0%R.
      change (IZR (2 ^ 52)) with 4503599627370496%R in *.
      nra.
Qed.

Lemma Va_lt a1 a2 : (0 <= a1 /\ a1 < a2 /\ a2 < 2047 * 2 ^ 52)%Z -> (Va a1 < Va a2)%R.
Proof.
  intros [H0 [H1 H2]].
  assert (Key : forall n : nat, (a1 + Z.of_nat (S n) < 2047 * 2 ^ 52)%Z -> (Va a1 < Va (a1 + Z.of_nat (S n)))%R).
  { induction n as [ | n IH]; intros Hn.
    - replace (a1 + Z.of_nat 1)%Z with (a1 + 1)%Z by reflexivity.
      pose proof (Va_step (a1 / 2 ^ 52) (a1 mod 2 ^ 52)) as St.
      assert (Dm : (a1 = a1 / 2 ^ 52 * 2 ^ 52 + a1 mod 2 ^ 52)%Z) by (pose proof (Z.div_mod a1 (2 ^ 52) ltac:(lia)); lia).
      rewrite <- Dm in St. apply St; [apply Z.div_pos; lia | apply Z.mod_pos_bound; lia].
    - assert (Hn' : (a1 + Z.of_nat (S n) < 2047 * 2 ^ 52)%Z) by lia.
      specialize (IH Hn').
      eapply Rlt_trans; [exact IH | ].
      pose proof (Va_step ((a1 + Z.of_nat (S n)) / 2 ^ 52) ((a1 + Z.of_nat (S n)) mod 2 ^ 52)) as St.
      assert (Dm : (a1 + Z.of_nat (S n) = (a1 + Z.of_nat (S n)) / 2 ^ 52 * 2 ^ 52 + (a1 + Z.of_nat (S n)) mod 2 ^ 52)%Z)
        by (pose proof (Z.div_mod (a1 + Z.of_nat (S n)) (2 ^ 52) ltac:(lia)); lia).
      rewrite <- Dm in St.
      replace (a1 + Z.of_nat (S (S n)))%Z with (a1 + Z.of_nat (S n) + 1)%Z by lia.
      apply St; [apply Z.div_pos; lia | apply Z.mod_pos_bound; lia]. }
  destruct (Z.to_nat (a2 - a1)) as [ | n] eqn:Dn; [lia | ].
  assert (Eq : (a2 = a1 + Z.of_nat (S n))%Z) by lia. rewrite Eq. apply Key. lia.
Qed.

Lemma Va_inj a1 a2 : (0 <= a1 < 2047 * 2 ^ 52)%Z -> (0 <= a2 < 2047 * 2 ^ 52)%Z -> Va a1 = Va a2 -> a1 = a2.
Proof.
  intros H1 H2 E. destruct (Z.lt_trichotomy a1 a2) as [L | [Q | G]]; [ | exact Q | ].
  - pose proof (Va_lt a1 a2 ltac:(lia)). lra.
  - pose proof (Va_lt a2 a1 ltac:(lia)). lra.
Qed.

Lemma Va_nonneg a : (0 <= a)%Z -> (0 <= Va a)%R.
Proof.
  intros Ha. unfold Va, sig_of. apply Rmult_le_pos; [ | apply bpow_ge_0].
  apply IZR_le. destruct (a <? 2 ^ 52)%Z; [exact Ha | ].
  pose proof (Z.mod_pos_bound a (2 ^ 52) ltac:(lia)). lia.
Qed.

(** An encoding whose magnitude is below [2047·2^52] is finite; its value is
    [Va] of the magnitude, negative when the sign bit is set. *)
Lemma bits_signed b : (0 <= b < 2 ^ 64)%Z -> (b mod 2 ^ 63 < 2047 * 2 ^ 52)%Z ->
  finite (b64_of_bits b) /\
  B (b64_of_bits b) = (if (2 ^ 63 <=? b)%Z then - Va (b mod 2 ^ 63) else Va (b mod 2 ^ 63))%R.
Proof.
  intros Hb Ha.
  unfold b64_of_bits, binary_float_of_bits, binary_float_of_bits_aux, split_bits.
  rewrite is_finite_FF2B, B2R_FF2B. cbv zeta.
  change (Zpower 2 52) with (2 ^ 52)%Z. change (Zpower 2 11) with (2 ^ 11)%Z.
  change (2 ^ 63)%Z with (2 ^ 52 * 2 ^ 11)%Z.
  remember (Z.leb (2 ^ 52 * 2 ^ 11) b) as s eqn:Hs.
  change (2 ^ 52 * 2 ^ 11)%Z with (2 ^ 63)%Z in Ha |- *.
  remember (b mod 2 ^ 52)%Z as M eqn:HM0. remember ((b / 2 ^ 52) mod 2 ^ 11)%Z as E eqn:HE0.
  assert (HM : (0 <= M < 2 ^ 52)%Z) by (rewrite HM0; apply Z.mod_pos_bound; lia).
  assert (HE : (0 <= E < 2 ^ 11)%Z) by (rewrite HE0; apply Z.mod_pos_bound; lia).
  assert (Ha' : (b mod 2 ^ 63 = E * 2 ^ 52 + M)%Z).
  { pose proof (Z.div_mod b (2 ^ 52) ltac:(lia)) as D1.
    pose proof (Z.div_mod (b / 2 ^ 52) (2 ^ 11) ltac:(lia)) as D2.
    assert (Bq : (b = (E * 2 ^ 52 + M) + (b / 2 ^ 52 / 2 ^ 11) * 2 ^ 63)%Z).
    { rewrite HM0, HE0. change (2 ^ 63)%Z with (2 ^ 11 * 2 ^ 52)%Z. nia. }
    rewrite Bq at 1. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  rewrite Ha' in Ha |- *. rewrite Va_fields by lia. clear HM0 HE0 Ha'.
  assert (E2047 : (E < 2047)%Z) by lia.
  destruct (Zeq_bool E 0) eqn:Z0.
  - apply Zeq_bool_eq in Z0. subst E. change (0 =? 0)%Z with true.
    destruct M as [ | pm | pm]; [ | | lia].
    + split; [reflexivity | ]. simpl FF2R. cbv iota. replace (IZR 0) with 0%R by reflexivity.
      rewrite Rmult_0_l. destruct s; lra.
    + split; [reflexivity | ]. simpl FF2R. unfold F2R. cbn [Fnum Fexp]. cbv iota.
      change (Z.max 0 1) with 1%Z. change (1 - 1075)%Z with (-1074)%Z.
      destruct s; cbn [cond_Zopp]; cbv iota; [rewrite opp_IZR | ]; ring.
  - apply Zeq_bool_neq in Z0.
    assert (N2047 : Zeq_bool E (2 ^ 11 - 1) = false) by (apply Zeq_bool_false; lia).
    rewrite N2047. assert (Ez : (E =? 0)%Z = false) by (apply Z.eqb_neq; exact Z0). rewrite Ez.
    assert (Pos : (0 < M + 2 ^ 52)%Z) by lia.
    destruct (M + 2 ^ 52)%Z as [ | px | px] eqn:HP; [lia | | lia].
    split; [reflexivity | ]. simpl FF2R. unfold F2R. cbn [Fnum Fexp].
    rewrite (Z.max_l E 1) by lia.
    replace (E + -1074 - 1)%Z with (E - 1075)%Z by lia.
    destruct s; cbn [cond_Zopp]; cbv iota; [rewrite opp_IZR | ]; ring.
Qed.

Lemma bits_abs b : (0 <= b < 2 ^ 64)%Z -> (b mod 2 ^ 63 < 2047 * 2 ^ 52)%Z ->
  finite (b64_of_bits b) /\ Rabs (B (b64_of_bits b)) = Va (b mod 2 ^ 63).
Proof.
  intros Hb Ha. destruct (bits_signed b Hb Ha) as [F V]. split; [exact F | ].
  pose proof (Va_nonneg (b mod 2 ^ 63) ltac:(apply Z.mod_pos_bound; lia)) as P.
  rewrite V. destruct (2 ^ 63 <=? b)%Z; [rewrite Rabs_Ropp | ]; apply Rabs_pos_eq; exact P.
Qed.

Lemma bits_nonfinite b : (0 <= b < 2 ^ 64)%Z -> (2047 * 2 ^ 52 <= b mod 2 ^ 63)%Z ->
  is_finite 53 1024 (b64_of_bits b) = false.
Proof.
  intros Hb Ha.
  unfold b64_of_bits, binary_float_of_bits, binary_float_of_bits_aux, split_bits.
  rewrite is_finite_FF2B. cbv zeta.
  change (Zpower 2 52) with (2 ^ 52)%Z. change (Zpower 2 11) with (2 ^ 11)%Z.
  remember (Z.leb (2 ^ 52 * 2 ^ 11) b) as s eqn:Hs.
  remember (b mod 2 ^ 52)%Z as M eqn:HM0. remember ((b / 2 ^ 52) mod 2 ^ 11)%Z as E eqn:HE0.
  assert (HM : (0 <= M < 2 ^ 52)%Z) by (rewrite HM0; apply Z.mod_pos_bound; lia).
  assert (HE : (0 <= E < 2 ^ 11)%Z) by (rewrite HE0; apply Z.mod_pos_bound; lia).
  assert (Ha' : (b mod 2 ^ 63 = E * 2 ^ 52 + M)%Z).
  { pose proof (Z.div_mod b (2 ^ 52) ltac:(lia)) as D1.
    pose proof (Z.div_mod (b / 2 ^ 52) (2 ^ 11) ltac:(lia)) as D2.
    assert (Bq : (b = (E * 2 ^ 52 + M) + (b / 2 ^ 52 / 2 ^ 11) * 2 ^ 63)%Z).
    { rewrite HM0, HE0. change (2 ^ 63)%Z with (2 ^ 11 * 2 ^ 52)%Z. nia. }
    rewrite Bq at 1. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (E2047 : E = 2047%Z) by lia.
  assert (Z0 : Zeq_bool E 0 = false) by (apply Zeq_bool_false; lia).
  rewrite Z0. assert (Z1 : Zeq_bool E (2 ^ 11 - 1) = true) by (apply Zeq_bool_true; lia).
  rewrite Z1. destruct M; reflexivity.
Qed.

(** The screen of a kernel: [|x| < c] compared as the encodings are. *)
Lemma flt_abs_bits x cb : (0 <= cb < 2047 * 2 ^ 52)%Z ->
  flt (b64_abs x) (b64_of_bits cb) = true <-> (Z.land (bits_of_b64 x) 9223372036854775807 < cb)%Z.
Proof.
  intros Hc.
  pose proof (bits_of_binary_float_range 52 11 eq_refl eq_refl x) as Rg.
  change (2 ^ (52 + 11 + 1))%Z with (2 ^ 64)%Z in Rg.
  pose proof (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl x) as Rt.
  change (bits_of_binary_float 52 11 x) with (bits_of_b64 x) in Rg, Rt.
  change (binary_float_of_bits 52 11 eq_refl eq_refl eq_refl (bits_of_b64 x)) with (b64_of_bits (bits_of_b64 x)) in Rt.
  assert (La : Z.land (bits_of_b64 x) 9223372036854775807 = (bits_of_b64 x mod 2 ^ 63)%Z).
  { change 9223372036854775807%Z with (Z.ones 63). rewrite Z.land_ones by lia. reflexivity. }
  rewrite La.
  assert (Cm : (cb mod 2 ^ 63 = cb)%Z) by (apply Z.mod_small; lia).
  destruct (bits_signed cb ltac:(lia) ltac:(rewrite Cm; lia)) as [Fc Vc].
  rewrite Cm in Vc.
  replace (2 ^ 63 <=? cb)%Z with false in Vc by (symmetry; apply Z.leb_gt; lia).
  destruct (Z_lt_ge_dec (bits_of_b64 x mod 2 ^ 63) (2047 * 2 ^ 52)) as [Lt | Ge].
  - destruct (bits_abs (bits_of_b64 x) Rg Lt) as [Fx Vx]. rewrite Rt in Fx, Vx.
    unfold flt, fcmp64.
    assert (FA : is_finite 53 1024 (b64_abs x) = true) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
    assert (BA : B (b64_abs x) = Rabs (B x)) by (unfold b64_abs; apply B2R_Babs).
    rewrite Bcompare_correct by assumption.
    rewrite BA, Vx, Vc.
    assert (Na : (0 <= bits_of_b64 x mod 2 ^ 63)%Z) by (apply Z.mod_pos_bound; lia).
    split.
    + intros H. destruct (Rcompare_spec (Va (bits_of_b64 x mod 2 ^ 63)) (Va cb)) as [L | E | G]; try discriminate.
      destruct (Z.lt_ge_cases (bits_of_b64 x mod 2 ^ 63) cb) as [L2 | G2]; [exact L2 | ].
      destruct (Z.eq_dec (bits_of_b64 x mod 2 ^ 63) cb) as [Q | N].
      * rewrite Q in L. lra.
      * pose proof (Va_lt cb (bits_of_b64 x mod 2 ^ 63) ltac:(lia)). lra.
    + intros H. pose proof (Va_lt (bits_of_b64 x mod 2 ^ 63) cb ltac:(lia)) as V.
      rewrite (Rcompare_Lt _ _ V). reflexivity.
  - assert (NF : is_finite 53 1024 x = false).
    { rewrite <- Rt. apply bits_nonfinite; [exact Rg | lia]. }
    split.
    + intros H. exfalso. unfold flt, fcmp64, b64_abs in H.
      revert Fc H. generalize (b64_of_bits cb). intros c Fc H.
      destruct x as [sx | sx | sx plx Hplx | sx mx ex Hx]; simpl in NF; try discriminate;
        destruct c as [sc | sc | sc plc Hplc | sc mc ec Hc']; simpl in Fc; try discriminate; simpl in H; discriminate.
    + intros H. lia.
Qed.

(** * Scaling by a power of two *)

Lemma strict_of_nonzero (x : f64) : B x <> 0%R -> is_finite_strict 53 1024 x = true.
Proof. intros N. destruct x; try reflexivity; exfalso; apply N; reflexivity. Qed.

Lemma f64_ext (x y : f64) : B x = B y -> B x <> 0%R -> x = y.
Proof.
  intros E N. apply B2R_inj; [apply strict_of_nonzero; exact N | apply strict_of_nonzero; rewrite <- E; exact N | exact E].
Qed.

Lemma Va_norm a : (0 <= a)%Z -> (1 <= a / 2 ^ 52)%Z ->
  Va a = (IZR (a mod 2 ^ 52 + 2 ^ 52) * bpow radix2 (a / 2 ^ 52 - 1075))%R.
Proof.
  intros A0 E1. unfold Va, sig_of, exp_of.
  assert (Ge : (2 ^ 52 <= a)%Z) by (destruct (Z.lt_ge_cases a (2 ^ 52)) as [L | G]; [exfalso; rewrite Z.div_small in E1 by lia; lia | exact G]).
  replace (a <? 2 ^ 52)%Z with false by (symmetry; apply Z.ltb_ge; exact Ge).
  rewrite Z.max_l by lia. reflexivity.
Qed.

(** [low · 2^k], for a positive normal [low] and a normal product, is [low]'s
    encoding plus [k] in the exponent field. *)
Lemma scale_by_pow2 (low : f64) (k : Z) :
  (0 <= bits_of_b64 low < 2 ^ 63)%Z -> (1 <= bits_of_b64 low / 2 ^ 52 <= 2046)%Z ->
  (1 <= bits_of_b64 low / 2 ^ 52 + k <= 2046)%Z -> (-1022 <= k <= 1023)%Z ->
  fmul low (b64_of_bits ((k + 1023) * 2 ^ 52)) = b64_of_bits (bits_of_b64 low + k * 2 ^ 52).
Proof.
  intros [A0 A1] [E1 E2] [F1 F2] [K1 K2].
  pose proof (bits_of_binary_float_range 52 11 eq_refl eq_refl low) as Rg.
  change (2 ^ (52 + 11 + 1))%Z with (2 ^ 64)%Z in Rg.
  pose proof (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl low) as Rt.
  change (bits_of_binary_float 52 11 low) with (bits_of_b64 low) in Rg, Rt.
  change (binary_float_of_bits 52 11 eq_refl eq_refl eq_refl (bits_of_b64 low)) with (b64_of_bits (bits_of_b64 low)) in Rt.
  set (a := bits_of_b64 low) in *.
  assert (Am : (a mod 2 ^ 63 = a)%Z) by (apply Z.mod_small; lia).
  assert (Lt1 : (a mod 2 ^ 63 < 2047 * 2 ^ 52)%Z).
  { rewrite Am. pose proof (Z.div_mod a (2 ^ 52) ltac:(lia)). pose proof (Z.mod_pos_bound a (2 ^ 52) ltac:(lia)). lia. }
  destruct (bits_signed a ltac:(lia) Lt1) as [Fl Vl]. rewrite Rt in Fl, Vl.
  replace (2 ^ 63 <=? a)%Z with false in Vl by (symmetry; apply Z.leb_gt; lia).
  rewrite Am, (Va_norm a A0 E1) in Vl.
  (* the scale *)
  set (sb := ((k + 1023) * 2 ^ 52)%Z).
  assert (Sm : (sb mod 2 ^ 63 = sb)%Z) by (apply Z.mod_small; subst sb; nia).
  assert (SE : (sb / 2 ^ 52 = k + 1023)%Z) by (subst sb; apply Z.div_mul; lia).
  assert (SM : (sb mod 2 ^ 52 = 0)%Z) by (subst sb; apply Z.mod_mul; lia).
  destruct (bits_signed sb ltac:(subst sb; nia) ltac:(rewrite Sm; subst sb; nia)) as [Fs Vs].
  replace (2 ^ 63 <=? sb)%Z with false in Vs by (symmetry; apply Z.leb_gt; subst sb; nia).
  rewrite Sm, (Va_norm sb ltac:(subst sb; nia) ltac:(rewrite SE; lia)), SE, SM in Vs.
  (* the target *)
  set (tb := (a + k * 2 ^ 52)%Z).
  assert (TE : (tb / 2 ^ 52 = a / 2 ^ 52 + k)%Z) by (subst tb; apply Z.div_add; lia).
  assert (TM : (tb mod 2 ^ 52 = a mod 2 ^ 52)%Z) by (subst tb; rewrite Z.add_comm, Z.add_comm; rewrite Z.mod_add by lia; reflexivity).
  assert (Tr : (0 <= tb < 2 ^ 63)%Z).
  { subst tb. pose proof (Z.div_mod a (2 ^ 52) ltac:(lia)). pose proof (Z.mod_pos_bound a (2 ^ 52) ltac:(lia)). nia. }
  assert (Tm : (tb mod 2 ^ 63 = tb)%Z) by (apply Z.mod_small; lia).
  assert (Lt2 : (tb mod 2 ^ 63 < 2047 * 2 ^ 52)%Z).
  { rewrite Tm. assert (tb / 2 ^ 52 <= 2046)%Z by lia.
    pose proof (Z.mod_pos_bound tb (2 ^ 52) ltac:(lia)). pose proof (Z.div_mod tb (2 ^ 52) ltac:(lia)). lia. }
  assert (Tb : (0 <= tb < 2 ^ 64)%Z) by lia.
  destruct (bits_signed tb Tb Lt2) as [Ft Vt].
  replace (2 ^ 63 <=? tb)%Z with false in Vt by (symmetry; apply Z.leb_gt; lia).
  rewrite Tm, (Va_norm tb ltac:(lia) ltac:(rewrite TE; lia)), TE, TM in Vt.
  (* the product *)
  assert (Prod : (B low * B (b64_of_bits sb))%R = B (b64_of_bits tb)).
  { rewrite Vl, Vs, Vt.
    replace (a / 2 ^ 52 + k - 1075)%Z with ((a / 2 ^ 52 - 1075) + (k + 1023 - 1075) + 52)%Z by lia.
    rewrite !bpow_plus. replace (IZR (0 + 2 ^ 52)) with (bpow radix2 52) by reflexivity.
    ring. }
  assert (Pos : (0 < B (b64_of_bits tb))%R).
  { rewrite Vt. apply Rmult_lt_0_compat; [apply IZR_lt; pose proof (Z.mod_pos_bound a (2 ^ 52) ltac:(lia)); lia | apply bpow_gt_0]. }
  assert (Fm : F64 (B low * B (b64_of_bits sb))%R) by (rewrite Prod; apply B_fmt).
  assert (Lim : (Rabs (B low * B (b64_of_bits sb)) < bpow radix2 1024)%R).
  { pose proof (Z.mod_pos_bound a (2 ^ 52) ltac:(lia)) as MB.
    assert (H53 : (2 ^ 53 = 2 * 2 ^ 52)%Z) by reflexivity.
    assert (Zb : (a mod 2 ^ 52 + 2 ^ 52 <= 2 ^ 53)%Z) by lia.
    assert (X0 : (0 <= IZR (a mod 2 ^ 52 + 2 ^ 52))%R) by exact (IZR_le 0 (a mod 2 ^ 52 + 2 ^ 52) ltac:(lia)).
    assert (X1 : (IZR (a mod 2 ^ 52 + 2 ^ 52) < IZR (2 ^ 53))%R) by (apply IZR_lt; lia).
    assert (Y1 : (bpow radix2 (a / 2 ^ 52 + k - 1075) <= bpow radix2 (2046 - 1075))%R) by (apply bpow_le; lia).
    assert (Y0 := bpow_gt_0 radix2 (a / 2 ^ 52 + k - 1075)).
    rewrite Prod, Rabs_pos_eq by lra. rewrite Vt.
    apply Rle_lt_trans with (IZR (a mod 2 ^ 52 + 2 ^ 52) * bpow radix2 (2046 - 1075))%R.
    - apply Rmult_le_compat_l; [exact X0 | exact Y1].
    - apply Rlt_le_trans with (IZR (2 ^ 53) * bpow radix2 (2046 - 1075))%R.
      + apply Rmult_lt_compat_r; [apply bpow_gt_0 | exact X1].
      + replace (IZR (2 ^ 53)) with (bpow radix2 53) by reflexivity. rewrite <- bpow_plus.
        apply bpow_le. lia. }
  destruct (fmul_exact low (b64_of_bits sb) Fl Fs Fm Lim) as [Fp Vp].
  apply f64_ext; [rewrite Vp, Prod; reflexivity | rewrite Vp, Prod; lra].
Qed.

(** A kernel's two-sided screen, [lo <= |x| < hi], as the encodings compare:
    [le(lo, |x|)] and [lt(|x|, hi)] together hold exactly where the magnitude's
    encoding lies in [[lo, hi)] (a NaN fails both). *)
Lemma active_iff x lo hi : (0 <= lo < 2047 * 2 ^ 52)%Z -> (0 <= hi < 2047 * 2 ^ 52)%Z ->
  (fle (b64_of_bits lo) (b64_abs x) && flt (b64_abs x) (b64_of_bits hi))%bool =
  ((lo <=? Z.land (bits_of_b64 x) 9223372036854775807) && (Z.land (bits_of_b64 x) 9223372036854775807 <? hi))%bool.
Proof.
  intros Hlo Hhi.
  pose proof (bits_of_binary_float_range 52 11 eq_refl eq_refl x) as Rg.
  change (2 ^ (52 + 11 + 1))%Z with (2 ^ 64)%Z in Rg.
  pose proof (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl x) as Rt.
  change (bits_of_binary_float 52 11 x) with (bits_of_b64 x) in Rg, Rt.
  change (binary_float_of_bits 52 11 eq_refl eq_refl eq_refl (bits_of_b64 x)) with (b64_of_bits (bits_of_b64 x)) in Rt.
  assert (La : Z.land (bits_of_b64 x) 9223372036854775807 = (bits_of_b64 x mod 2 ^ 63)%Z).
  { change 9223372036854775807%Z with (Z.ones 63). rewrite Z.land_ones by lia. reflexivity. }
  rewrite La.
  pose proof (flt_abs_bits x hi Hhi) as FH. rewrite La in FH.
  destruct (flt (b64_abs x) (b64_of_bits hi)) eqn:Fl.
  - assert (Lt : (bits_of_b64 x mod 2 ^ 63 < hi)%Z) by (apply FH; reflexivity).
    assert (Lt2 : (bits_of_b64 x mod 2 ^ 63 < 2047 * 2 ^ 52)%Z) by lia.
    destruct (bits_abs (bits_of_b64 x) Rg Lt2) as [Fx Vx]. rewrite Rt in Fx, Vx.
    assert (Cm : (lo mod 2 ^ 63 = lo)%Z) by (apply Z.mod_small; lia).
    destruct (bits_signed lo ltac:(lia) ltac:(rewrite Cm; lia)) as [Fc Vc].
    rewrite Cm in Vc. replace (2 ^ 63 <=? lo)%Z with false in Vc by (symmetry; apply Z.leb_gt; lia).
    assert (FA : is_finite 53 1024 (b64_abs x) = true) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
    assert (BA : B (b64_abs x) = Rabs (B x)) by (unfold b64_abs; apply B2R_Babs).
    unfold fle, fcmp64. rewrite Bcompare_correct by assumption. rewrite BA, Vx, Vc.
    assert (Na : (0 <= bits_of_b64 x mod 2 ^ 63)%Z) by (apply Z.mod_pos_bound; lia).
    rewrite Bool.andb_true_r. symmetry. rewrite (proj2 (Z.ltb_lt _ _) Lt). rewrite Bool.andb_true_r.
    destruct (Z.le_gt_cases lo (bits_of_b64 x mod 2 ^ 63)) as [LE | GT].
    + rewrite (proj2 (Z.leb_le _ _) LE).
      destruct (Z.eq_dec lo (bits_of_b64 x mod 2 ^ 63)) as [Q | N].
      * rewrite <- Q. rewrite Rcompare_Eq by reflexivity. reflexivity.
      * rewrite (Rcompare_Lt _ _ (Va_lt lo (bits_of_b64 x mod 2 ^ 63) ltac:(lia))). reflexivity.
    + rewrite (proj2 (Z.leb_gt _ _) GT). rewrite (Rcompare_Gt _ _ (Va_lt (bits_of_b64 x mod 2 ^ 63) lo ltac:(lia))). reflexivity.
  - assert (Ge : ~ (bits_of_b64 x mod 2 ^ 63 < hi)%Z) by (intros H; apply (proj2 FH) in H; congruence).
    rewrite Bool.andb_false_r. symmetry.
    replace (bits_of_b64 x mod 2 ^ 63 <? hi)%Z with false by (symmetry; apply Z.ltb_ge; lia).
    apply Bool.andb_false_r.
Qed.
