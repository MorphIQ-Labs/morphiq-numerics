(** The integer streams and unit uniforms of [random.rs] ([docs/random.md]).

    [rs_] definitions transcribe the Rust on 64-bit words held as [Z];
    extraction compares them with the Rust.

    - [rs_mix_injective], [rs_seed_nonzero]: Mix13 is injective on 64-bit
      words, so seeding never produces the all-zero state;
    - [rs_step_injective_zero]: the engine never reaches the all-zero state
      from another;
    - [rs_jump_ok], [rs_long_jump_ok]: [jump] and [long_jump] return the state
      [2^128] and [2^192] steps ahead;
    - [rs_closed_open_ok], [rs_open_ok], [rs_open_symmetric]: both uniform maps
      are exact and stay in their intervals.

    The engine's period, and so that jumped streams do not overlap, is cited
    (Blackman and Vigna 2021), not proved. *)

From Coq Require Import Reals ZArith NArith Lia Lra Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 XoshiroData.
Import ListNotations.

Open Scope Z_scope.

Definition word (x : Z) : Prop := 0 <= x < 2 ^ 64.
Definition trunc (x : Z) : Z := x mod 2 ^ 64.

(** * The transcription *)

Definition rs_gamma : Z := 11400714819323198485. (* 0x9e3779b97f4a7c15 *)
Definition rs_m1 : Z := 13787848793156543929.    (* 0xbf58476d1ce4e5b9 *)
Definition rs_m2 : Z := 10723151780598845931.    (* 0x94d049bb133111eb *)

Definition xorshift (k z : Z) : Z := Z.lxor z (Z.shiftr z k).

Definition rs_mix (z : Z) : Z :=
  let z := trunc (xorshift 30 z * rs_m1) in
  let z := trunc (xorshift 27 z * rs_m2) in
  xorshift 31 z.

(** [SplitMix64::next_u64]: the new state and the output. *)
Definition rs_splitmix (state : Z) : Z * Z :=
  let state := trunc (state + rs_gamma) in (state, rs_mix state).

Record state := State { s0 : Z; s1 : Z; s2 : Z; s3 : Z }.

Definition rs_new (seed : Z) : state :=
  let '(x1, a) := rs_splitmix seed in
  let '(x2, b) := rs_splitmix x1 in
  let '(x3, c) := rs_splitmix x2 in
  let '(_, d) := rs_splitmix x3 in
  State a b c d.

Definition is_zero (s : state) : bool :=
  Z.lor (Z.lor (Z.lor (s0 s) (s1 s)) (s2 s)) (s3 s) =? 0.

Definition rs_from_state (s : state) : option state := if is_zero s then None else Some s.

Definition rotl (x k : Z) : Z := Z.lor (trunc (Z.shiftl x k)) (Z.shiftr x (64 - k)).

Definition rs_step (s : state) : state :=
  let t := trunc (Z.shiftl (s1 s) 17) in
  let c := Z.lxor (s2 s) (s0 s) in
  let d := Z.lxor (s3 s) (s1 s) in
  let b := Z.lxor (s1 s) c in
  let a := Z.lxor (s0 s) d in
  State a b (Z.lxor c t) (rotl d 45).

Definition rs_output (s : state) : Z :=
  trunc (rotl (trunc (s0 s + s3 s)) 23 + s0 s).

(** [Xoshiro256PlusPlus::next_u64]: the output and the new state. *)
Definition rs_next (s : state) : Z * state := (rs_output s, rs_step s).

Definition sxor (a b : state) : state :=
  State (Z.lxor (s0 a) (s0 b)) (Z.lxor (s1 a) (s1 b))
        (Z.lxor (s2 a) (s2 b)) (Z.lxor (s3 a) (s3 b)).
Definition zero : state := State 0 0 0 0.

(** [apply]'s loop over one polynomial word, from bit [i] for [n] bits. *)
Fixpoint rs_bits (n : nat) (i w : Z) (acc : state * state) : state * state :=
  match n with
  | O => acc
  | S n =>
      let '(sum, s) := acc in
      rs_bits n (i + 1) w (if Z.testbit w i then sxor sum s else sum, rs_step s)
  end.

Definition rs_apply (w0 w1 w2 w3 : Z) (s : state) : state :=
  fst (rs_bits 64 0 w3 (rs_bits 64 0 w2 (rs_bits 64 0 w1 (rs_bits 64 0 w0 (zero, s))))).

Definition rs_jump : state -> state :=
  rs_apply 1733541517147835066 15395012609548302636
           12202545078643706282 4155657270789760540.
Definition rs_long_jump : state -> state :=
  rs_apply 8566230491382795199 14195432079911694259
           8606660816089834049 4111957640723818037.

(** * Bits *)

Definition valid (s : state) : Prop := word (s0 s) /\ word (s1 s) /\ word (s2 s) /\ word (s3 s).

Lemma trunc_word x : word (trunc x).
Proof. apply Z.mod_pos_bound. lia. Qed.

Lemma word_bits x : 0 <= x -> (word x <-> forall i, 64 <= i -> Z.testbit x i = false).
Proof.
  intros P. split.
  - intros [_ H] i Hi. destruct (Z.eq_dec x 0) as [-> | N]; [apply Z.bits_0 | ].
    apply Z.bits_above_log2; [exact P | ].
    apply Z.lt_le_trans with (2 := Hi). apply Z.log2_lt_pow2; lia.
  - intros H. split; [exact P | ]. destruct (Z.lt_ge_cases x (2 ^ 64)) as [L | G]; [exact L | exfalso].
    assert (Q : 0 < x) by lia.
    pose proof (Z.bit_log2 x Q) as T. rewrite H in T; [discriminate | ].
    apply Z.log2_le_pow2; lia.
Qed.

Lemma lxor_word a b : word a -> word b -> word (Z.lxor a b).
Proof.
  intros Ha Hb. assert (P : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; destruct Ha, Hb; tauto).
  apply (word_bits _ P). intros i Hi. rewrite Z.lxor_spec.
  rewrite (proj1 (word_bits a (proj1 Ha)) Ha i Hi), (proj1 (word_bits b (proj1 Hb)) Hb i Hi). reflexivity.
Qed.

Lemma shiftr_word a k : word a -> 0 <= k -> word (Z.shiftr a k).
Proof.
  intros [H L] Hk. rewrite Z.shiftr_div_pow2 by exact Hk.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia | ].
  apply Z.le_lt_trans with (2 := L). apply Z.div_le_upper_bound; [lia | ].
  rewrite <- (Z.mul_1_l a) at 1. apply Z.mul_le_mono_nonneg_r; lia.
Qed.

Lemma xorshift_word k z : word z -> 0 <= k -> word (xorshift k z).
Proof. intros H Hk. apply lxor_word; [exact H | apply shiftr_word; assumption]. Qed.

Lemma trunc_bits x i : 0 <= i -> Z.testbit (trunc x) i = (i <? 64) && Z.testbit x i.
Proof.
  intros Hi. unfold trunc. destruct (Z.ltb_spec i 64) as [L | G]; cbn [andb].
  - apply Z.mod_pow2_bits_low. lia.
  - apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma trunc_lxor x y : trunc (Z.lxor x y) = Z.lxor (trunc x) (trunc y).
Proof.
  apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec, !trunc_bits, Z.lxor_spec by lia.
  destruct (i <? 64); reflexivity.
Qed.

(** Within a word, [rotl]'s two shifts do not overlap. *)
Lemma rotl_xor x k : word x -> 0 < k < 64 ->
  rotl x k = Z.lxor (trunc (Z.shiftl x k)) (Z.shiftr x (64 - k)).
Proof.
  intros H Hk. unfold rotl. apply Z.bits_inj'. intros i Hi.
  rewrite Z.lor_spec, Z.lxor_spec, trunc_bits, Z.shiftl_spec, Z.shiftr_spec by lia.
  destruct (Z.ltb_spec i 64) as [L | G]; cbn [andb].
  - destruct (Z.ltb_spec i k) as [Lk | Gk].
    + rewrite (Z.testbit_neg_r x (i - k)) by lia. destruct (Z.testbit x (i + (64 - k))); reflexivity.
    + rewrite (proj1 (word_bits x (proj1 H)) H (i + (64 - k))) by lia.
      rewrite orb_false_r, xorb_false_r. reflexivity.
  - rewrite (proj1 (word_bits x (proj1 H)) H (i + (64 - k))) by lia. reflexivity.
Qed.

Lemma rotl_word x k : word x -> 0 < k < 64 -> word (rotl x k).
Proof.
  intros H Hk. rewrite rotl_xor by assumption.
  apply lxor_word; [apply trunc_word | apply shiftr_word; [exact H | lia]].
Qed.

Lemma rotl_lxor x y k : word x -> word y -> 0 < k < 64 ->
  rotl (Z.lxor x y) k = Z.lxor (rotl x k) (rotl y k).
Proof.
  intros Hx Hy Hk. rewrite !rotl_xor by (try apply lxor_word; assumption).
  rewrite Z.shiftl_lxor, Z.shiftr_lxor, trunc_lxor.
  apply Z.bits_inj'. intros i Hi. rewrite !Z.lxor_spec.
  destruct (Z.testbit (trunc (Z.shiftl x k)) i), (Z.testbit (trunc (Z.shiftl y k)) i),
    (Z.testbit (Z.shiftr x (64 - k)) i), (Z.testbit (Z.shiftr y (64 - k)) i); reflexivity.
Qed.

(** * Seeding *)

Lemma xorshift_injective k x y : 0 < k -> word x -> word y ->
  xorshift k x = xorshift k y -> x = y.
Proof.
  intros Hk Hx Hy E.
  assert (A : forall n : nat, forall i, 64 - Z.of_nat n <= i -> 0 <= i -> Z.testbit x i = Z.testbit y i).
  { induction n as [ | n IH]; intros i Hi Pi.
    - rewrite (proj1 (word_bits x (proj1 Hx)) Hx i), (proj1 (word_bits y (proj1 Hy)) Hy i) by lia.
      reflexivity.
    - destruct (Z.le_gt_cases (64 - Z.of_nat n) i) as [G | L]; [apply IH; assumption | ].
      apply (f_equal (fun v => Z.testbit v i)) in E. unfold xorshift in E.
      rewrite !Z.lxor_spec, !Z.shiftr_spec in E by lia.
      rewrite (IH (i + k)) in E by lia.
      destruct (Z.testbit x i), (Z.testbit y i), (Z.testbit y (i + k)); try reflexivity; discriminate. }
  apply Z.bits_inj'. intros i Hi. apply (A 64%nat); lia.
Qed.

(** A multiplier with an inverse modulo [2^64] is injective on words. *)
Lemma multiply_injective m inverse x y : trunc (m * inverse) = 1 -> word x -> word y ->
  trunc (x * m) = trunc (y * m) -> x = y.
Proof.
  intros I Hx Hy E.
  assert (U : forall v, word v -> trunc (trunc (v * m) * inverse) = v).
  { intros v Hv. unfold trunc in *. rewrite Z.mul_mod_idemp_l, <- Z.mul_assoc, <- Z.mul_mod_idemp_r by lia.
    rewrite I, Z.mul_1_r. apply Z.mod_small. exact Hv. }
  rewrite <- (U x Hx), <- (U y Hy), E. reflexivity.
Qed.

Lemma rs_mix_word z : word z -> word (rs_mix z).
Proof. intros _. apply xorshift_word; [apply trunc_word | lia]. Qed.

Theorem rs_mix_injective x y : word x -> word y -> rs_mix x = rs_mix y -> x = y.
Proof.
  intros Hx Hy E. unfold rs_mix in E.
  apply xorshift_injective in E; try apply trunc_word; try lia.
  apply (multiply_injective rs_m2 3573116690164977347) in E;
    [ | vm_compute; reflexivity | apply xorshift_word; [apply trunc_word | lia] ..].
  apply xorshift_injective in E; try apply trunc_word; try lia.
  apply (multiply_injective rs_m1 10871156337175269513) in E.
  - apply xorshift_injective in E; assumption || lia.
  - vm_compute. reflexivity.
  - apply xorshift_word; [exact Hx | lia].
  - apply xorshift_word; [exact Hy | lia].
Qed.

Theorem rs_new_valid seed : valid (rs_new seed).
Proof.
  unfold rs_new, rs_splitmix, valid. cbn [s0 s1 s2 s3].
  repeat split; try (apply rs_mix_word, trunc_word).
Qed.

(** Seeding never produces the all-zero state. *)
Theorem rs_seed_nonzero seed : word seed -> is_zero (rs_new seed) = false.
Proof.
  intros H. unfold is_zero. apply Z.eqb_neq. intros E.
  apply Z.lor_eq_0_iff in E as [E _]. apply Z.lor_eq_0_iff in E as [E _].
  apply Z.lor_eq_0_iff in E as [A B].
  unfold rs_new, rs_splitmix in A, B. cbn [s0 s1] in A, B.
  assert (Q : rs_mix (trunc (seed + rs_gamma)) = rs_mix (trunc (trunc (seed + rs_gamma) + rs_gamma)))
    by (rewrite A, B; reflexivity).
  apply rs_mix_injective in Q; try apply trunc_word.
  set (a := trunc (seed + rs_gamma)) in *.
  assert (Ha : word a) by apply trunc_word.
  unfold trunc, word, rs_gamma in *.
  pose proof (Z.div_mod (a + 11400714819323198485) (2 ^ 64) ltac:(lia)) as D.
  rewrite <- Q in D. change (2 ^ 64) with 18446744073709551616 in D, Ha.
  lia.
Qed.

Theorem rs_from_state_spec s : valid s ->
  match rs_from_state s with
  | Some t => t = s /\ s <> zero
  | None => s = zero
  end.
Proof.
  intros _. unfold rs_from_state. destruct (is_zero s) eqn:E; unfold is_zero in E.
  - apply Z.eqb_eq in E. apply Z.lor_eq_0_iff in E as [E D].
    apply Z.lor_eq_0_iff in E as [E C]. apply Z.lor_eq_0_iff in E as [A B].
    destruct s as [a b c d]. cbn [s0 s1 s2 s3] in *. subst. reflexivity.
  - split; [reflexivity | ]. intros ->. discriminate.
Qed.

(** * The engine is linear *)

Lemma rs_step_valid s : valid s -> valid (rs_step s).
Proof.
  intros [A [B [C D]]]. unfold rs_step, valid. cbn [s0 s1 s2 s3].
  split; [apply lxor_word; [exact A | apply lxor_word; assumption] | ].
  split; [apply lxor_word; [exact B | apply lxor_word; assumption] | ].
  split; [apply lxor_word; [apply lxor_word; assumption | apply trunc_word] | ].
  apply rotl_word; [apply lxor_word; assumption | lia].
Qed.

Ltac xor_bits :=
  apply Z.bits_inj'; intros ? ?; rewrite ?Z.lxor_spec;
  repeat match goal with |- context [Z.testbit ?x ?i] => destruct (Z.testbit x i) end;
  reflexivity.

Lemma rs_step_linear a b : valid a -> valid b ->
  rs_step (sxor a b) = sxor (rs_step a) (rs_step b).
Proof.
  intros [A0 [A1 [A2 A3]]] [B0 [B1 [B2 B3]]].
  destruct a as [a0 a1 a2 a3], b as [b0 b1 b2 b3]. cbn [s0 s1 s2 s3] in *.
  unfold rs_step, sxor. cbn [s0 s1 s2 s3]. f_equal.
  - xor_bits.
  - xor_bits.
  - rewrite Z.shiftl_lxor, trunc_lxor. xor_bits.
  - rewrite <- rotl_lxor by (try apply lxor_word; assumption || lia). f_equal. xor_bits.
Qed.

Lemma sxor_valid a b : valid a -> valid b -> valid (sxor a b).
Proof.
  intros [A0 [A1 [A2 A3]]] [B0 [B1 [B2 B3]]]. unfold sxor, valid. cbn [s0 s1 s2 s3].
  repeat split; apply lxor_word; assumption.
Qed.

Lemma zero_valid : valid zero.
Proof. unfold valid, zero, word. cbn [s0 s1 s2 s3]. lia. Qed.

Lemma sxor_comm a b : sxor a b = sxor b a.
Proof. unfold sxor. f_equal; apply Z.lxor_comm. Qed.
Lemma sxor_assoc a b c : sxor (sxor a b) c = sxor a (sxor b c).
Proof. unfold sxor. cbn [s0 s1 s2 s3]. f_equal; apply Z.lxor_assoc. Qed.
Lemma sxor_zero_l a : sxor zero a = a.
Proof. destruct a. unfold sxor, zero. cbn [s0 s1 s2 s3]. rewrite !Z.lxor_0_l. reflexivity. Qed.
Lemma sxor_zero_r a : sxor a zero = a.
Proof. rewrite sxor_comm. apply sxor_zero_l. Qed.
Lemma sxor_self a : sxor a a = zero.
Proof. unfold sxor, zero. f_equal; apply Z.lxor_nilpotent. Qed.
Lemma sxor_swap a b c d : sxor (sxor a b) (sxor c d) = sxor (sxor a c) (sxor b d).
Proof. rewrite !sxor_assoc. f_equal. rewrite <- !sxor_assoc. f_equal. apply sxor_comm. Qed.

(** * Polynomials in the engine

    A polynomial over GF(2) is an [N] whose bit [i] is the coefficient of
    [x^i]; [ev p s] is [p(M) s]. *)

Fixpoint pev (p : positive) (s : state) : state :=
  match p with
  | xH => s
  | xO p => pev p (rs_step s)
  | xI p => sxor s (pev p (rs_step s))
  end.
Definition ev (p : N) (s : state) : state :=
  match p with N0 => zero | Npos p => pev p s end.

Lemma ev_double p s : ev (N.double p) s = ev p (rs_step s).
Proof. destruct p; reflexivity. Qed.

Lemma ev_succ_double p s : ev (N.succ_double p) s = sxor s (ev p (rs_step s)).
Proof. destruct p; [symmetry; apply sxor_zero_r | reflexivity]. Qed.

Lemma pev_valid p : forall s, valid s -> valid (pev p s).
Proof.
  induction p as [p IH | p IH | ]; intros s H; cbn [pev].
  - apply sxor_valid; [exact H | apply IH, rs_step_valid, H].
  - apply IH, rs_step_valid, H.
  - exact H.
Qed.

Lemma ev_valid p s : valid s -> valid (ev p s).
Proof. intros H. destruct p; [apply zero_valid | apply pev_valid, H]. Qed.

Lemma rs_step_zero : rs_step zero = zero.
Proof. reflexivity. Qed.

Lemma ev_step p : forall s, valid s -> ev p (rs_step s) = rs_step (ev p s).
Proof.
  destruct p as [ | p]; [reflexivity | ]. cbn [ev].
  induction p as [p IH | p IH | ]; intros s H; cbn [pev].
  - rewrite IH by (apply rs_step_valid, H).
    rewrite rs_step_linear; [reflexivity | exact H | apply pev_valid, rs_step_valid, H].
  - apply IH, rs_step_valid, H.
  - reflexivity.
Qed.

Lemma ev_linear p : forall a b, valid a -> valid b -> ev p (sxor a b) = sxor (ev p a) (ev p b).
Proof.
  destruct p as [ | p]; [intros; symmetry; apply sxor_zero_l | ]. cbn [ev].
  induction p as [p IH | p IH | ]; intros a b Ha Hb; cbn [pev].
  - rewrite rs_step_linear by assumption.
    rewrite IH by (apply rs_step_valid; assumption). apply sxor_swap.
  - rewrite rs_step_linear by assumption. apply IH; apply rs_step_valid; assumption.
  - reflexivity.
Qed.

Lemma pev_lxor p : forall q s, valid s -> ev (Pos.lxor p q) s = sxor (pev p s) (pev q s).
Proof.
  induction p as [p IH | p IH | ]; intros [q | q | ] s H; cbn [Pos.lxor pev].
  - change (match Pos.lxor p q with N0 => N0 | Npos r => Npos (xO r) end) with (N.double (Pos.lxor p q)).
    rewrite ev_double, IH by (apply rs_step_valid, H).
    rewrite sxor_swap, sxor_self, sxor_zero_l. reflexivity.
  - change (match Pos.lxor p q with N0 => 1%N | Npos r => Npos (xI r) end) with (N.succ_double (Pos.lxor p q)).
    rewrite ev_succ_double, IH by (apply rs_step_valid, H). symmetry. apply sxor_assoc.
  - cbn [ev pev]. rewrite sxor_comm, <- sxor_assoc, sxor_self, sxor_zero_l. reflexivity.
  - change (match Pos.lxor p q with N0 => 1%N | Npos r => Npos (xI r) end) with (N.succ_double (Pos.lxor p q)).
    rewrite ev_succ_double, IH by (apply rs_step_valid, H).
    rewrite <- !sxor_assoc. f_equal. apply sxor_comm.
  - change (match Pos.lxor p q with N0 => N0 | Npos r => Npos (xO r) end) with (N.double (Pos.lxor p q)).
    rewrite ev_double. apply IH, rs_step_valid, H.
  - cbn [ev pev]. apply sxor_comm.
  - cbn [ev pev]. rewrite <- sxor_assoc, sxor_self, sxor_zero_l. reflexivity.
  - reflexivity.
  - cbn [ev pev]. symmetry. apply sxor_self.
Qed.

Lemma ev_lxor p q s : valid s -> ev (N.lxor p q) s = sxor (ev p s) (ev q s).
Proof.
  intros H. destruct p as [ | p], q as [ | q]; cbn [N.lxor].
  - symmetry. apply sxor_self.
  - symmetry. apply sxor_zero_l.
  - symmetry. apply sxor_zero_r.
  - apply pev_lxor, H.
Qed.

(** Carry-less multiplication, composition in the engine. *)
Fixpoint pmul (p : positive) (q : N) : N :=
  match p with
  | xH => q
  | xO p => N.double (pmul p q)
  | xI p => N.lxor q (N.double (pmul p q))
  end.
Definition mul (p q : N) : N := match p with N0 => N0 | Npos p => pmul p q end.

Lemma ev_mul p q s : valid s -> ev (mul p q) s = ev p (ev q s).
Proof.
  destruct p as [ | p]; [reflexivity | ]. cbn [mul ev]. revert s.
  induction p as [p IH | p IH | ]; intros s H; cbn [pmul pev].
  - rewrite ev_lxor, ev_double, IH, ev_step by (try apply rs_step_valid; assumption). reflexivity.
  - rewrite ev_double, IH, ev_step by (try apply rs_step_valid; assumption). reflexivity.
  - reflexivity.
Qed.

(** [n] steps. *)
Definition steps (n : N) (s : state) : state := N.iter n rs_step s.

Lemma steps_valid n s : valid s -> valid (steps n s).
Proof. intros H. unfold steps. apply N.iter_invariant; [intros x Hx; apply rs_step_valid, Hx | exact H]. Qed.

Lemma steps_add a b s : steps (a + b) s = steps a (steps b s).
Proof. apply N.iter_add. Qed.

Lemma steps_succ n s : steps (N.succ n) s = rs_step (steps n s).
Proof. apply N.iter_succ. Qed.

Lemma ev_shift k : forall p s, valid s ->
  ev (N.shiftl p (N.of_nat k)) s = ev p (steps (N.of_nat k) s).
Proof.
  induction k as [ | k IH]; intros p s H; [change (N.of_nat 0) with 0%N; rewrite N.shiftl_0_r; reflexivity | ].
  rewrite Nat2N.inj_succ, N.shiftl_succ_r, ev_double, IH by (apply rs_step_valid, H).
  rewrite steps_succ. unfold steps. rewrite <- N.iter_swap. reflexivity.
Qed.

(** * The characteristic polynomial annihilates the engine *)

Definition at0 (x : Z) := State x 0 0 0.
Definition at1 (x : Z) := State 0 x 0 0.
Definition at2 (x : Z) := State 0 0 x 0.
Definition at3 (x : Z) := State 0 0 0 x.

Definition state_eqb (a b : state) : bool :=
  (s0 a =? s0 b) && (s1 a =? s1 b) && (s2 a =? s2 b) && (s3 a =? s3 b).
Lemma state_eqb_eq a b : state_eqb a b = true -> a = b.
Proof.
  unfold state_eqb. intros H. apply andb_prop in H as [H D]. apply andb_prop in H as [H C].
  apply andb_prop in H as [A B]. apply Z.eqb_eq in A, B, C, D. destruct a, b. cbn in *. subst. reflexivity.
Qed.

Definition basis_vanishes (p : N) : bool :=
  forallb (fun i => let v := 2 ^ Z.of_nat i in
    state_eqb (ev p (at0 v)) zero && state_eqb (ev p (at1 v)) zero &&
    state_eqb (ev p (at2 v)) zero && state_eqb (ev p (at3 v)) zero) (seq 0 64).

Lemma characteristic_basis : basis_vanishes characteristic = true.
Proof. vm_compute. reflexivity. Qed.

(** The low [n] bits of a word, as a word. *)
Lemma low_bits_step x n : 0 <= n ->
  x mod 2 ^ (n + 1) = Z.lxor (x mod 2 ^ n) (if Z.testbit x n then 2 ^ n else 0).
Proof.
  intros Hn. apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec.
  assert (T : Z.testbit (if Z.testbit x n then 2 ^ n else 0) i = (i =? n) && Z.testbit x n).
  { destruct (Z.testbit x n).
    - rewrite andb_true_r, Z.pow2_bits_eqb by exact Hn. apply Z.eqb_sym.
    - rewrite andb_false_r. apply Z.bits_0. }
  rewrite T. destruct (Z.lt_trichotomy i n) as [L | [-> | G]].
  - rewrite !Z.mod_pow2_bits_low by lia. replace (i =? n) with false by (symmetry; apply Z.eqb_neq; lia).
    cbn [andb]. rewrite xorb_false_r. reflexivity.
  - rewrite Z.mod_pow2_bits_low, Z.mod_pow2_bits_high, Z.eqb_refl by lia.
    cbn [andb]. rewrite xorb_false_l. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. replace (i =? n) with false by (symmetry; apply Z.eqb_neq; lia).
    reflexivity.
Qed.

Lemma axis_vanishes (p : N) (axis : Z -> state) :
  axis 0 = zero ->
  (forall a b, axis (Z.lxor a b) = sxor (axis a) (axis b)) ->
  (forall x, word x -> valid (axis x)) ->
  (forall i, (i < 64)%nat -> ev p (axis (2 ^ Z.of_nat i)) = zero) ->
  forall x, word x -> ev p (axis x) = zero.
Proof.
  intros Z0 Add V Basis x Hx.
  assert (Low : forall n, word (x mod 2 ^ Z.of_nat n) \/ (64 < n)%nat).
  { intros n. destruct (le_lt_dec n 64) as [L | G]; [left | right; exact G].
    assert (0 < 2 ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
    pose proof (Z.mod_pos_bound x (2 ^ Z.of_nat n) H).
    assert (2 ^ Z.of_nat n <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia). unfold word. lia. }
  assert (A : forall n, (n <= 64)%nat -> ev p (axis (x mod 2 ^ Z.of_nat n)) = zero).
  { induction n as [ | n IH]; intros Hn.
    - change (2 ^ Z.of_nat 0) with 1. rewrite Z.mod_1_r, Z0. destruct p as [ | p]; [reflexivity | ].
      cbn [ev]. clear. induction p as [p IH | p IH | ]; cbn [pev]; rewrite ?rs_step_zero, ?IH; reflexivity.
    - rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite low_bits_step by lia. rewrite Add.
      assert (W : word (x mod 2 ^ Z.of_nat n)) by (destruct (Low n); [assumption | lia]).
      assert (P : word (if Z.testbit x (Z.of_nat n) then 2 ^ Z.of_nat n else 0)).
      { destruct (Z.testbit x (Z.of_nat n)); [ | unfold word; lia]. split; [apply Z.pow_nonneg; lia | ].
        apply Z.pow_lt_mono_r; lia. }
      rewrite ev_linear by (apply V; assumption). rewrite IH by lia. rewrite sxor_zero_l.
      destruct (Z.testbit x (Z.of_nat n)); [apply Basis; lia | ].
      rewrite Z0. destruct p as [ | p]; [reflexivity | ].
      cbn [ev]. clear. induction p as [p IH | p IH | ]; cbn [pev]; rewrite ?rs_step_zero, ?IH; reflexivity. }
  specialize (A 64%nat (le_n 64)). change (2 ^ Z.of_nat 64) with (2 ^ 64) in A.
  rewrite Z.mod_small in A by exact Hx. exact A.
Qed.

Global Opaque characteristic.

(** Cayley–Hamilton for this engine, checked on the basis. *)
Theorem characteristic_annihilates s : valid s -> ev characteristic s = zero.
Proof.
  intros [H0 [H1 [H2 H3]]]. destruct s as [a b c d]. cbn [s0 s1 s2 s3] in *.
  pose proof characteristic_basis as C. unfold basis_vanishes in C. rewrite forallb_forall in C.
  assert (E : forall i, (i < 64)%nat ->
    ev characteristic (at0 (2 ^ Z.of_nat i)) = zero /\ ev characteristic (at1 (2 ^ Z.of_nat i)) = zero /\
    ev characteristic (at2 (2 ^ Z.of_nat i)) = zero /\ ev characteristic (at3 (2 ^ Z.of_nat i)) = zero).
  { intros i Hi. specialize (C i). rewrite in_seq in C. specialize (C ltac:(lia)). cbv zeta in C.
    apply andb_prop in C as [C D]. apply andb_prop in C as [C B']. apply andb_prop in C as [A B].
    repeat split; apply state_eqb_eq; assumption. }
  assert (W : word 0) by (unfold word; lia).
  assert (S : State a b c d = sxor (sxor (sxor (at0 a) (at1 b)) (at2 c)) (at3 d)).
  { unfold sxor, at0, at1, at2, at3. cbn [s0 s1 s2 s3].
    rewrite ?Z.lxor_0_l, ?Z.lxor_0_r. reflexivity. }
  assert (V0 : forall x, word x -> valid (at0 x)) by (intros; repeat split; cbn; (apply H || apply W)).
  assert (V1 : forall x, word x -> valid (at1 x)) by (intros; repeat split; cbn; (apply H || apply W)).
  assert (V2 : forall x, word x -> valid (at2 x)) by (intros; repeat split; cbn; (apply H || apply W)).
  assert (V3 : forall x, word x -> valid (at3 x)) by (intros; repeat split; cbn; (apply H || apply W)).
  assert (A0 : ev characteristic (at0 a) = zero).
  { apply axis_vanishes; [reflexivity | | exact V0 | intros i Hi; apply (E i Hi) | exact H0].
    intros x y. unfold sxor, at0. cbn [s0 s1 s2 s3]. rewrite ?Z.lxor_0_l. reflexivity. }
  assert (A1 : ev characteristic (at1 b) = zero).
  { apply axis_vanishes; [reflexivity | | exact V1 | intros i Hi; apply (E i Hi) | exact H1].
    intros x y. unfold sxor, at1. cbn [s0 s1 s2 s3]. rewrite ?Z.lxor_0_l. reflexivity. }
  assert (A2 : ev characteristic (at2 c) = zero).
  { apply axis_vanishes; [reflexivity | | exact V2 | intros i Hi; apply (E i Hi) | exact H2].
    intros x y. unfold sxor, at2. cbn [s0 s1 s2 s3]. rewrite ?Z.lxor_0_l. reflexivity. }
  assert (A3 : ev characteristic (at3 d) = zero).
  { apply axis_vanishes; [reflexivity | | exact V3 | intros i Hi; apply (E i Hi) | exact H3].
    intros x y. unfold sxor, at3. cbn [s0 s1 s2 s3]. rewrite ?Z.lxor_0_l. reflexivity. }
  rewrite S.
  rewrite ev_linear by (repeat apply sxor_valid; auto).
  rewrite ev_linear by (repeat apply sxor_valid; auto).
  rewrite ev_linear by auto.
  rewrite A0, A1, A2, A3. rewrite !sxor_zero_l. reflexivity.
Qed.

(** The engine never reaches the all-zero state from another. *)
Theorem rs_step_injective_zero s : valid s -> rs_step s = zero -> s = zero.
Proof.
  intros V E. pose proof (characteristic_annihilates s V) as A.
  assert (Odd : exists q, characteristic = N.succ_double q).
  { exists (N.div2 characteristic). vm_compute. reflexivity. }
  destruct Odd as [q Q]. rewrite Q, ev_succ_double, E in A.
  assert (Z : ev q zero = zero).
  { destruct q as [ | q]; [reflexivity | ]. cbn [ev]. clear.
    induction q as [q IH | q IH | ]; cbn [pev]; rewrite ?rs_step_zero, ?IH; reflexivity. }
  rewrite Z, sxor_zero_r in A. exact A.
Qed.

(** * Jumps *)

(** Reduce modulo the characteristic polynomial, from degree [255 + n] down. *)
Fixpoint reduce (n : nat) (p : N) : N :=
  match n with
  | O => p
  | S n =>
      reduce n (if N.testbit p (256 + N.of_nat n)
                then N.lxor p (N.shiftl characteristic (N.of_nat n)) else p)
  end.

Lemma reduce_ev n : forall p s, valid s -> ev (reduce n p) s = ev p s.
Proof.
  induction n as [ | n IH]; intros p s H; [reflexivity | ]. cbn [reduce]. rewrite IH by exact H.
  destruct (N.testbit p (256 + N.of_nat n)); [ | reflexivity].
  rewrite ev_lxor, ev_shift, characteristic_annihilates, sxor_zero_r by (try apply steps_valid; assumption).
  reflexivity.
Qed.

Definition square (p : N) : N := reduce 256 (mul p p).

Fixpoint power (n : nat) : N := match n with O => 2%N | S n => square (power n) end.

(** [x^(2^n)] modulo the characteristic polynomial advances [2^n] steps. *)
Lemma power_steps n : forall s, valid s -> ev (power n) s = steps (2 ^ N.of_nat n) s.
Proof.
  induction n as [ | n IH]; intros s H.
  - reflexivity.
  - cbn [power]. unfold square. rewrite reduce_ev, ev_mul, (IH s H) by exact H.
    rewrite IH by (apply steps_valid, H). rewrite <- steps_add. f_equal.
    rewrite Nat2N.inj_succ, N.pow_succ_r'. lia.
Qed.

(** * [apply] evaluates its polynomial *)

Fixpoint segment (n : nat) (i w : Z) : N :=
  match n with
  | O => 0%N
  | S n =>
      if Z.testbit w i then N.succ_double (segment n (i + 1) w)
      else N.double (segment n (i + 1) w)
  end.

Lemma rs_bits_ev n : forall i w sum s, valid sum -> valid s ->
  rs_bits n i w (sum, s) = (sxor sum (ev (segment n i w) s), steps (N.of_nat n) s).
Proof.
  induction n as [ | n IH]; intros i w sum s Hsum Hs.
  - cbn [rs_bits segment ev]. rewrite sxor_zero_r. reflexivity.
  - cbn [rs_bits segment]. rewrite IH; [ | destruct (Z.testbit w i); [apply sxor_valid | ]; assumption
      | apply rs_step_valid, Hs].
    f_equal.
    + destruct (Z.testbit w i).
      * rewrite ev_succ_double. apply sxor_assoc.
      * rewrite ev_double. reflexivity.
    + rewrite Nat2N.inj_succ, steps_succ. unfold steps. rewrite <- N.iter_swap. reflexivity.
Qed.

(** The polynomial whose coefficients the four words hold. *)
Definition poly (w0 w1 w2 w3 : Z) : N :=
  N.lxor (segment 64 0 w0)
    (N.shiftl (N.lxor (segment 64 0 w1)
      (N.shiftl (N.lxor (segment 64 0 w2) (N.shiftl (segment 64 0 w3) 64)) 64)) 64).

Lemma rs_apply_ev w0 w1 w2 w3 s : valid s -> rs_apply w0 w1 w2 w3 s = ev (poly w0 w1 w2 w3) s.
Proof.
  intros H. unfold rs_apply, poly. change 64%N with (N.of_nat 64).
  assert (V : forall p t, valid t -> valid (ev p t)) by (intros; apply ev_valid; assumption).
  rewrite (rs_bits_ev 64 0 w0 zero s zero_valid H).
  rewrite rs_bits_ev by (rewrite ?sxor_zero_l; auto using steps_valid).
  rewrite rs_bits_ev by (rewrite ?sxor_zero_l; auto using steps_valid, sxor_valid).
  rewrite rs_bits_ev by (rewrite ?sxor_zero_l; auto 6 using steps_valid, sxor_valid).
  cbn [fst]. rewrite sxor_zero_l.
  repeat (rewrite ev_lxor, ev_shift by (repeat apply steps_valid; assumption)).
  rewrite !sxor_assoc. reflexivity.
Qed.

Lemma jump_polynomial :
  poly 1733541517147835066 15395012609548302636 12202545078643706282 4155657270789760540
  = power 128.
Proof. vm_compute. reflexivity. Qed.

Lemma long_jump_polynomial :
  poly 8566230491382795199 14195432079911694259 8606660816089834049 4111957640723818037
  = power 192.
Proof. vm_compute. reflexivity. Qed.

Theorem rs_jump_ok s : valid s -> rs_jump s = steps (2 ^ 128) s.
Proof.
  intros H. unfold rs_jump. rewrite rs_apply_ev by exact H. rewrite jump_polynomial.
  rewrite power_steps by exact H. reflexivity.
Qed.

Theorem rs_long_jump_ok s : valid s -> rs_long_jump s = steps (2 ^ 192) s.
Proof.
  intros H. unfold rs_long_jump. rewrite rs_apply_ev by exact H. rewrite long_jump_polynomial.
  rewrite power_steps by exact H. reflexivity.
Qed.

(** * Unit uniforms *)

(** [u64 as f64], exact below [2^53]. *)
Definition of_u64 (k : Z) : f64 := binary_normalize 53 1024 eq_refl eq_refl mode_NE k 0 false.
(** [2^-53], [f64::from_bits((1023 - 53) << 52)]. *)
Definition unit53 : f64 := b64_of_bits (Z.shiftl (1023 - 53) 52).

Definition rs_closed_open (w : Z) : f64 := b64_mult mode_NE (of_u64 (Z.shiftr w 11)) unit53.
Definition rs_open (w : Z) : f64 :=
  b64_mult mode_NE (of_u64 (Z.shiftr w 12 * 2 + 1)) unit53.

Local Instance prec_53 : Prec_gt_0 53 := eq_refl.

Lemma scaled_exact k : 0 <= k < 2 ^ 53 ->
  finite (b64_mult mode_NE (of_u64 k) unit53) /\
  B (b64_mult mode_NE (of_u64 k) unit53) = (IZR k * bpow radix2 (-53))%R.
Proof.
  intros Hk.
  assert (F : generic_format radix2 (FLT_exp (-1074) 53) (IZR k)).
  { apply generic_format_FLT. apply FLT_spec with (Float radix2 k 0).
    - unfold F2R. cbn [Fnum Fexp]. rewrite Rmult_1_r. reflexivity.
    - cbn [Fnum]. change (Zpower radix2 53) with (2 ^ 53). lia.
    - cbn [Fexp]. lia. }
  assert (G : generic_format radix2 (FLT_exp (-1074) 53) (IZR k * bpow radix2 (-53))).
  { apply generic_format_FLT. apply FLT_spec with (Float radix2 k (-53)).
    - reflexivity.
    - cbn [Fnum]. change (Zpower radix2 53) with (2 ^ 53). lia.
    - cbn [Fexp]. lia. }
  assert (Small : (0 <= IZR k < bpow radix2 53)%R).
  { split; [apply IZR_le; lia | ]. change (bpow radix2 53) with (IZR (2 ^ 53)). apply IZR_lt. lia. }
  pose proof (binary_normalize_correct 53 1024 eq_refl eq_refl mode_NE k 0 false) as N.
  assert (V : F2R (Float radix2 k 0) = IZR k) by (unfold F2R; cbn [Fnum Fexp]; apply Rmult_1_r).
  rewrite V in N. change (SpecFloat.fexp 53 1024) with (FLT_exp (-1074) 53) in N.
  rewrite (round_generic radix2 _ _ _ F) in N.
  rewrite Rlt_bool_true in N.
  2:{ rewrite Rabs_pos_eq by apply Small. apply Rlt_trans with (1 := proj2 Small). apply bpow_lt. lia. }
  destruct N as [Nv [Nf _]]. fold (of_u64 k) in Nv, Nf.
  assert (U : finite unit53 /\ B unit53 = bpow radix2 (-53)).
  { split; [reflexivity | ].
    change unit53 with (b64_of_bits (join_bits 52 11 false 0 970)).
    unfold b64_of_bits, binary_float_of_bits. rewrite B2R_FF2B.
    unfold binary_float_of_bits_aux. rewrite split_join_bits by (cbn; lia). cbn.
    unfold F2R. cbn [Fnum Fexp]. change (IZR 4503599627370496) with (bpow radix2 52).
    rewrite <- bpow_plus. reflexivity. }
  destruct U as [Uf Uv].
  pose proof (Bmult_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE (of_u64 k) unit53) as M.
  change (SpecFloat.fexp 53 1024) with (FLT_exp (-1074) 53) in M.
  rewrite Nv, Uv in M. rewrite (round_generic radix2 _ _ _ G) in M.
  rewrite Rlt_bool_true in M.
  2:{ pose proof (bpow_gt_0 radix2 (-53)).
      rewrite Rabs_pos_eq by (apply Rmult_le_pos; lra).
      apply Rlt_trans with (bpow radix2 0); [ | apply bpow_lt; lia].
      replace (bpow radix2 0) with (bpow radix2 53 * bpow radix2 (-53))%R by (rewrite <- bpow_plus; reflexivity).
      apply Rmult_lt_compat_r; [assumption | apply Small]. }
  destruct M as [Mv [Mf _]]. split; [ | exact Mv].
  change (b64_mult mode_NE (of_u64 k) unit53)
    with (Bmult 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE (of_u64 k) unit53).
  rewrite Mf, Nf, Uf. reflexivity.
Qed.

(** [[0, 1)]: the top 53 bits, exactly. *)
Theorem rs_closed_open_ok w : word w ->
  finite (rs_closed_open w) /\
  B (rs_closed_open w) = (IZR (w / 2 ^ 11) * bpow radix2 (-53))%R /\
  (0 <= B (rs_closed_open w) < 1)%R.
Proof.
  intros H. unfold rs_closed_open. rewrite Z.shiftr_div_pow2 by lia.
  assert (K : 0 <= w / 2 ^ 11 < 2 ^ 53).
  { unfold word in H. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; [lia | ]].
    change (2 ^ 11 * 2 ^ 53) with (2 ^ 64). lia. }
  destruct (scaled_exact _ K) as [F V]. split; [exact F | ]. split; [exact V | ]. rewrite V.
  pose proof (bpow_gt_0 radix2 (-53)). split; [apply Rmult_le_pos; [apply IZR_le; lia | lra] | ].
  replace 1%R with (IZR (2 ^ 53) * bpow radix2 (-53))%R.
  - apply Rmult_lt_compat_r; [assumption | apply IZR_lt; lia].
  - change (IZR (2 ^ 53)) with (bpow radix2 53). rewrite <- bpow_plus. reflexivity.
Qed.

(** [(0, 1)]: the odd multiples of [2^-53] from the top 52 bits, exactly. *)
Theorem rs_open_ok w : word w ->
  finite (rs_open w) /\
  B (rs_open w) = (IZR (2 * (w / 2 ^ 12) + 1) * bpow radix2 (-53))%R /\
  (0 < B (rs_open w) < 1)%R.
Proof.
  intros H. unfold rs_open. rewrite Z.shiftr_div_pow2 by lia.
  assert (K : 0 <= w / 2 ^ 12 < 2 ^ 52).
  { unfold word in H. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; [lia | ]].
    change (2 ^ 12 * 2 ^ 52) with (2 ^ 64). lia. }
  destruct (scaled_exact (w / 2 ^ 12 * 2 + 1)) as [F V].
  { change (2 ^ 53) with (2 * 2 ^ 52). lia. }
  split; [exact F | ].
  replace (2 * (w / 2 ^ 12) + 1) with (w / 2 ^ 12 * 2 + 1) by ring.
  split; [exact V | ]. rewrite V. pose proof (bpow_gt_0 radix2 (-53)).
  split; [apply Rmult_lt_0_compat; [apply IZR_lt; lia | assumption] | ].
  replace 1%R with (IZR (2 ^ 53) * bpow radix2 (-53))%R.
  - apply Rmult_lt_compat_r; [assumption | apply IZR_lt]. change (2 ^ 53) with (2 * 2 ^ 52). lia.
  - change (IZR (2 ^ 53)) with (bpow radix2 53). rewrite <- bpow_plus. reflexivity.
Qed.

(** The complemented word gives exactly [1 - u]. *)
Theorem rs_open_symmetric w : word w ->
  B (rs_open (2 ^ 64 - 1 - w)) = (1 - B (rs_open w))%R.
Proof.
  intros H. assert (H' : word (2 ^ 64 - 1 - w)) by (unfold word in *; lia).
  rewrite (proj1 (proj2 (rs_open_ok _ H'))), (proj1 (proj2 (rs_open_ok _ H))).
  assert (Q : (2 ^ 64 - 1 - w) / 2 ^ 12 = 2 ^ 52 - 1 - w / 2 ^ 12).
  { symmetry. apply Z.div_unique with (2 ^ 12 - 1 - w mod 2 ^ 12).
    - left. pose proof (Z.mod_pos_bound w (2 ^ 12) ltac:(lia)). lia.
    - pose proof (Z.div_mod w (2 ^ 12) ltac:(lia)) as D.
      change (2 ^ 64) with (2 ^ 12 * 2 ^ 52). lia. }
  rewrite Q.
  replace (2 * (2 ^ 52 - 1 - w / 2 ^ 12) + 1) with (2 ^ 53 - (2 * (w / 2 ^ 12) + 1))
    by (change (2 ^ 53) with (2 * 2 ^ 52); ring).
  rewrite minus_IZR, Rmult_minus_distr_r. change (IZR (2 ^ 53)) with (bpow radix2 53).
  rewrite <- bpow_plus. reflexivity.
Qed.
