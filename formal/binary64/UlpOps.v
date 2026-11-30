(** [ulp.rs] on binary64 encodings ([docs/ulp.md]).

    [u_ulp], [u_ordered] and [u_ulps_between] transcribe [ulp], [ordered_bits]
    and [ulps_between] on the 64-bit word [x.to_bits()]; extraction compares
    them with the Rust.

    - [u_ulp_finite]: a finite [x] gets Flocq's unit in the last place of the
      format, which [u_ulp_binade] states as [2^(max(e, -1022) - 52)];
      [u_ulp_infinite] and [u_ulp_nan] give the other arguments.
    - [u_ordered_compare]: integer order on finite positions is numeric order,
      [u_ordered_onto]: every integer in the finite range is a position, and so
      [u_ordered_adjacent]: consecutive positions are adjacent numbers. *)

From Coq Require Import Reals ZArith Lia Lra Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64.

Open Scope Z_scope.

(** * The transcription *)

Definition u_exponent (n : Z) : Z := Z.land (Z.shiftr n 52) 2047.
Definition u_isnan (n : Z) : bool :=
  (u_exponent n =? 2047) && negb (Z.land n (Z.ones 52) =? 0).
Definition u_infinity : Z := 9218868437227405312. (* 0x7ff0000000000000 *)
Definition u_largest : Z := 9218868437227405311.

Definition u_ulp (n : Z) : Z :=
  let biased := u_exponent n in
  if biased =? 2047 then (if u_isnan n then n else u_infinity)
  else if 52 <? biased then Z.shiftl (biased - 52) 52
  else if biased =? 0 then 1
  else Z.shiftl 1 (biased - 1).

Definition u_ordered (n : Z) : Z :=
  let magnitude := Z.land n (Z.ones 63) in
  if Z.testbit n 63 then - magnitude else magnitude.

Definition u_ulps_between (a b : Z) : option Z :=
  if u_isnan a || u_isnan b then None else Some (Z.abs (u_ordered a - u_ordered b)).

(** * The fields of a word *)

Definition word (n : Z) : Prop := 0 <= n < 2 ^ 64.
Definition trail (n : Z) : Z := n mod 2 ^ 52.
Definition magnitude (n : Z) : Z := n mod 2 ^ 63.

Lemma exponent_eq n : u_exponent n = (n / 2 ^ 52) mod 2 ^ 11.
Proof.
  unfold u_exponent. change 2047 with (Z.ones 11).
  rewrite Z.land_ones, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma exponent_range n : 0 <= u_exponent n < 2048.
Proof. rewrite exponent_eq. change (2 ^ 11) with 2048. apply Z.mod_pos_bound. lia. Qed.

Lemma trail_range n : 0 <= trail n < 2 ^ 52.
Proof. apply Z.mod_pos_bound. lia. Qed.

Lemma isnan_eq n : u_isnan n = (u_exponent n =? 2047) && negb (trail n =? 0).
Proof. unfold u_isnan, trail. rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma magnitude_fields n : magnitude n = u_exponent n * 2 ^ 52 + trail n.
Proof.
  unfold magnitude, trail. rewrite exponent_eq.
  replace (2 ^ 63) with (2 ^ 52 * 2 ^ 11) by reflexivity.
  rewrite Z.rem_mul_r by lia. ring.
Qed.

Lemma sign_fields n : word n -> n = (if Z.testbit n 63 then 2 ^ 63 else 0) + magnitude n.
Proof.
  intros [H0 H1]. unfold magnitude.
  pose proof (Z.div_mod n (2 ^ 63) ltac:(lia)) as D.
  assert (Q : 0 <= n / 2 ^ 63 < 2).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  assert (S : Z.testbit n 63 = negb (n / 2 ^ 63 =? 0)).
  { rewrite Z.testbit_odd, Z.shiftr_div_pow2 by lia.
    assert (C : n / 2 ^ 63 = 0 \/ n / 2 ^ 63 = 1) by lia.
    destruct C as [C | C]; rewrite C; reflexivity. }
  rewrite S. destruct (Z.eqb_spec (n / 2 ^ 63) 0) as [E | E]; cbn [negb].
  - rewrite E in D. lia.
  - assert (Q1 : n / 2 ^ 63 = 1) by lia. rewrite Q1 in D. lia.
Qed.

Lemma join_fields n : word n ->
  n = join_bits 52 11 (Z.testbit n 63) (trail n) (u_exponent n).
Proof.
  intros W. unfold join_bits. rewrite Z.shiftl_mul_pow2 by lia.
  rewrite (sign_fields n W) at 1. rewrite magnitude_fields.
  destruct (Z.testbit n 63); change (Zpower 2 11) with 2048; change (2 ^ 63) with (2048 * 2 ^ 52); ring.
Qed.

(** * The value of a word *)

Definition size (E T : Z) : R :=
  (IZR (T + (if E =? 0 then 0 else 2 ^ 52)) * bpow radix2 (Z.max E 1 - 1075))%R.
Definition signed (s : bool) (r : R) : R := if s then (- r)%R else r.

Lemma decode s T E : 0 <= T < 2 ^ 52 -> 0 <= E < 2047 ->
  finite (b64_of_bits (join_bits 52 11 s T E)) /\
  B (b64_of_bits (join_bits 52 11 s T E)) = signed s (size E T).
Proof.
  intros HT HE. unfold b64_of_bits, binary_float_of_bits. rewrite B2R_FF2B, is_finite_FF2B.
  unfold binary_float_of_bits_aux.
  rewrite split_join_bits by (change (Zpower 2 52) with (2 ^ 52); change (Zpower 2 11) with 2048; lia).
  change (Zpower 2 11 - 1) with 2047.
  replace (Zeq_bool E 2047) with false by (symmetry; apply Zeq_bool_false; lia).
  unfold size. destruct (Z.eqb_spec E 0) as [E0 | E0].
  - subst E. change (Zeq_bool 0 0) with true. cbv iota.
    rewrite Z.add_0_r. change (Z.max 0 1 - 1075) with (-1074).
    destruct T as [ | p | p]; [ | | lia].
    + split; [reflexivity | ]. unfold FF2R, signed. rewrite Rmult_0_l. destruct s; lra.
    + split; [reflexivity | ]. unfold FF2R, F2R, signed. cbn [Fnum Fexp].
      change (3 - 2 ^ (11 - 1) - (52 + 1)) with (-1074).
      destruct s; cbn [cond_Zopp]; [rewrite opp_IZR; ring | reflexivity].
  - replace (Zeq_bool E 0) with false by (symmetry; apply Zeq_bool_false; lia).
    replace (Z.max E 1 - 1075) with (E - 1075) by lia.
    change (Zpower 2 52) with (2 ^ 52).
    destruct (T + 2 ^ 52) as [ | p | p] eqn:Ep; [lia | | lia].
    split; [reflexivity | ]. unfold FF2R, F2R, signed. cbn [Fnum Fexp].
    change (3 - 2 ^ (11 - 1) - (52 + 1)) with (-1074).
    replace (E + -1074 - 1) with (E - 1075) by ring.
    destruct s; cbn [cond_Zopp]; [rewrite opp_IZR; ring | reflexivity].
Qed.

Lemma decode_special s T : 0 <= T < 2 ^ 52 ->
  finite (b64_of_bits (join_bits 52 11 s T 2047)) -> False.
Proof.
  intros HT. unfold b64_of_bits, binary_float_of_bits. rewrite is_finite_FF2B.
  unfold binary_float_of_bits_aux.
  rewrite split_join_bits by (change (Zpower 2 52) with (2 ^ 52); change (Zpower 2 11) with 2048; lia).
  change (Zeq_bool 2047 0) with false. change (Zeq_bool 2047 (Zpower 2 11 - 1)) with true. cbv iota.
  destruct T; discriminate.
Qed.

Theorem word_value n : word n -> u_exponent n < 2047 ->
  finite (b64_of_bits n) /\
  B (b64_of_bits n) = signed (Z.testbit n 63) (size (u_exponent n) (trail n)).
Proof.
  intros W H. pose proof (exponent_range n). pose proof (trail_range n).
  rewrite (join_fields n W) at 1 2. apply decode; lia.
Qed.

(** A finite value is exactly an exponent field below [2047]. *)
Theorem word_finite n : word n -> (finite (b64_of_bits n) <-> u_exponent n < 2047).
Proof.
  intros W. split.
  - intros F. pose proof (exponent_range n). pose proof (trail_range n).
    destruct (Z.eq_dec (u_exponent n) 2047) as [E | E]; [ | lia].
    exfalso. rewrite (join_fields n W), E in F. exact (decode_special _ _ H0 F).
  - intros H. exact (proj1 (word_value n W H)).
Qed.

(** [u_isnan] is binary64's NaN test. *)
Theorem word_nan n : word n -> is_nan 53 1024 (b64_of_bits n) = u_isnan n.
Proof.
  intros W. rewrite isnan_eq.
  pose proof (exponent_range n) as HE. pose proof (trail_range n) as HT.
  rewrite (join_fields n W) at 1. unfold b64_of_bits, binary_float_of_bits.
  rewrite is_nan_FF2B. unfold binary_float_of_bits_aux.
  rewrite split_join_bits by (change (Zpower 2 52) with (2 ^ 52); change (Zpower 2 11) with 2048; lia).
  change (Zpower 2 11 - 1) with 2047.
  destruct (Z.eqb_spec (u_exponent n) 2047) as [E | E].
  - rewrite E. change (Zeq_bool 2047 0) with false. change (Zeq_bool 2047 2047) with true. cbv iota.
    destruct (trail n) as [ | p | p]; [reflexivity | reflexivity | lia].
  - cbn [andb]. replace (Zeq_bool (u_exponent n) 2047) with false by (symmetry; apply Zeq_bool_false; exact E).
    destruct (Zeq_bool (u_exponent n) 0).
    + destruct (trail n) as [ | p | p]; [reflexivity | reflexivity | lia].
    + change (Zpower 2 52) with (2 ^ 52). destruct (trail n + 2 ^ 52) as [ | p | p] eqn:Ep; [lia | reflexivity | lia].
Qed.

(** * [ulp] *)

Lemma power_word E : 0 <= E < 2047 ->
  exists T E', 0 <= T < 2 ^ 52 /\ 0 <= E' < 2047 /\
    (if 52 <? E then Z.shiftl (E - 52) 52 else if E =? 0 then 1 else Z.shiftl 1 (E - 1))
      = join_bits 52 11 false T E' /\
    size E' T = bpow radix2 (Z.max E 1 - 1075).
Proof.
  intros HE. destruct (Z.ltb_spec 52 E) as [H | H].
  - exists 0, (E - 52). split; [lia | ]. split; [lia | ]. split.
    + unfold join_bits. rewrite Z.add_0_l, Z.add_0_r. reflexivity.
    + unfold size. replace (E - 52 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      rewrite Z.add_0_l. change (IZR (2 ^ 52)) with (bpow radix2 52). rewrite <- bpow_plus. f_equal. lia.
  - destruct (Z.eqb_spec E 0) as [E0 | E0].
    + exists 1, 0. split; [lia | ]. split; [lia | ]. split; [reflexivity | ].
      subst E. unfold size. change (0 =? 0) with true. cbv iota. rewrite Rmult_1_l. reflexivity.
    + exists (2 ^ (E - 1)), 0. split.
      { split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]. }
      split; [lia | ]. split.
      * unfold join_bits. change (0 + 0) with 0. rewrite Z.shiftl_0_l, Z.shiftl_mul_pow2 by lia. ring.
      * unfold size. change (0 =? 0) with true. cbv iota. rewrite Z.add_0_r.
        change 2 with (radix_val radix2) at 1. rewrite IZR_Zpower by lia. rewrite <- bpow_plus. f_equal. lia.
Qed.

Lemma u_ulp_value n : word n -> u_exponent n < 2047 ->
  word (u_ulp n) /\ finite (b64_of_bits (u_ulp n)) /\
  B (b64_of_bits (u_ulp n)) = bpow radix2 (Z.max (u_exponent n) 1 - 1075).
Proof.
  intros W H. pose proof (exponent_range n) as HE.
  destruct (power_word (u_exponent n) ltac:(lia)) as [T [E' [HT [HE' [Eq V]]]]].
  assert (U : u_ulp n = join_bits 52 11 false T E').
  { unfold u_ulp. replace (u_exponent n =? 2047) with false by (symmetry; apply Z.eqb_neq; lia). exact Eq. }
  rewrite U. destruct (decode false T E' HT HE') as [F D].
  split; [ | split; [exact F | rewrite D; exact V]].
  unfold word, join_bits. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 64) with (4096 * 2 ^ 52). lia.
Qed.

Lemma size_bounds E T : 0 <= T < 2 ^ 52 -> 0 <= E ->
  ((E <> 0)%Z -> bpow radix2 (E - 1023) <= size E T < bpow radix2 (E - 1022))%R /\
  ((E = 0)%Z -> 0 <= size E T < bpow radix2 (-1022))%R /\
  (size E T < bpow radix2 (Z.max (E + 1) 1 - 1023))%R /\
  (bpow radix2 (Z.max E 1 - 1023) <= size E T \/ (E = 0)%Z)%R.
Proof.
  intros HT HE.
  assert (N : ((E <> 0)%Z -> bpow radix2 (E - 1023) <= size E T < bpow radix2 (E - 1022))%R).
  { intros E0. unfold size. replace (E =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
    replace (Z.max E 1) with E by lia. pose proof (bpow_gt_0 radix2 (E - 1075)) as P.
    replace (E - 1023)%Z with (52 + (E - 1075))%Z by ring. replace (E - 1022)%Z with (53 + (E - 1075))%Z by ring.
    rewrite !bpow_plus. change (bpow radix2 52) with (IZR (2 ^ 52)). change (bpow radix2 53) with (IZR (2 ^ 53)).
    split; [apply Rmult_le_compat_r; [lra | apply IZR_le; lia] | apply Rmult_lt_compat_r; [exact P | apply IZR_lt; lia]]. }
  assert (S : ((E = 0)%Z -> 0 <= size E T < bpow radix2 (-1022))%R).
  { intros E0. subst E. unfold size. change (0 =? 0) with true. cbv iota. rewrite Z.add_0_r.
    change (Z.max 0 1 - 1075)%Z with (-1074)%Z. pose proof (bpow_gt_0 radix2 (-1074)) as P.
    replace (-1022)%Z with (52 + -1074)%Z by reflexivity. rewrite bpow_plus. change (bpow radix2 52) with (IZR (2 ^ 52)).
    split; [apply Rmult_le_pos; [apply IZR_le; lia | lra] | apply Rmult_lt_compat_r; [exact P | apply IZR_lt; lia]]. }
  split; [exact N | ]. split; [exact S | ]. split.
  - destruct (Z.eq_dec E 0) as [E0 | E0].
    + destruct (S E0) as [_ H]. subst E. exact H.
    + destruct (N E0) as [_ H]. replace (Z.max (E + 1) 1 - 1023)%Z with (E - 1022)%Z by lia. exact H.
  - destruct (Z.eq_dec E 0) as [E0 | E0]; [right; exact E0 | left].
    destruct (N E0) as [H _]. replace (Z.max E 1 - 1023)%Z with (E - 1023)%Z by lia. exact H.
Qed.

Lemma size_nonneg E T : 0 <= T < 2 ^ 52 -> 0 <= E -> (0 <= size E T)%R.
Proof.
  intros HT HE. unfold size. apply Rmult_le_pos; [ | apply bpow_ge_0].
  apply IZR_le. destruct (E =? 0); lia.
Qed.

Lemma Rabs_signed s E T : 0 <= T < 2 ^ 52 -> 0 <= E -> Rabs (signed s (size E T)) = size E T.
Proof.
  intros HT HE. pose proof (size_nonneg E T HT HE).
  destruct s; unfold signed; [rewrite Rabs_Ropp | ]; apply Rabs_pos_eq; assumption.
Qed.

Local Instance prec_53 : Prec_gt_0 53 := eq_refl.

(** A finite argument: a finite result equal to the format's unit in the last
    place. *)
Theorem u_ulp_finite n : word n -> finite (b64_of_bits n) ->
  finite (b64_of_bits (u_ulp n)) /\
  B (b64_of_bits (u_ulp n)) = Ulp.ulp radix2 (FLT_exp (-1074) 53) (B (b64_of_bits n)).
Proof.
  intros W F. apply (word_finite n W) in F.
  destruct (u_ulp_value n W F) as [_ [Fu V]]. split; [exact Fu | ]. rewrite V. symmetry.
  destruct (word_value n W F) as [_ X]. rewrite X.
  pose proof (exponent_range n) as HE. pose proof (trail_range n) as HT.
  destruct (size_bounds (u_exponent n) (trail n) HT ltac:(lia)) as [N [S _]].
  destruct (Z.eq_dec (u_exponent n) 0) as [E0 | E0].
  - rewrite ulp_FLT_small.
    + rewrite E0. reflexivity.
    + exact prec_53.
    + rewrite Rabs_signed by lia. destruct (S E0) as [_ H]. apply Rlt_le_trans with (1 := H). apply bpow_le. lia.
  - destruct (N E0) as [L H].
    assert (M : mag radix2 (signed (Z.testbit n 63) (size (u_exponent n) (trail n))) = (u_exponent n - 1022)%Z :> Z).
    { apply mag_unique. rewrite Rabs_signed by lia.
      replace (u_exponent n - 1022 - 1)%Z with (u_exponent n - 1023)%Z by ring. split; assumption. }
    rewrite ulp_neq_0.
    + unfold cexp, FLT_exp. rewrite M. f_equal. lia.
    + intros Z0. apply (f_equal Rabs) in Z0. rewrite Rabs_signed, Rabs_R0 in Z0 by lia.
      pose proof (bpow_gt_0 radix2 (u_exponent n - 1023)). lra.
Qed.

(** The document's form: a nonzero finite [x] in the binade [2^e] has
    [ulp(x) = 2^(max(e, -1022) - 52)]. *)
Theorem u_ulp_binade n e : word n -> finite (b64_of_bits n) ->
  (bpow radix2 e <= Rabs (B (b64_of_bits n)) < bpow radix2 (e + 1))%R ->
  B (b64_of_bits (u_ulp n)) = bpow radix2 (Z.max e (-1022) - 52).
Proof.
  intros W F H. destruct (u_ulp_finite n W F) as [_ V]. rewrite V.
  assert (M : mag radix2 (B (b64_of_bits n)) = (e + 1)%Z :> Z).
  { apply mag_unique. replace (e + 1 - 1)%Z with e by ring. exact H. }
  rewrite ulp_neq_0.
  - unfold cexp, FLT_exp. rewrite M. f_equal. lia.
  - intros Z0. rewrite Z0, Rabs_R0 in H. pose proof (bpow_gt_0 radix2 e). lra.
Qed.

Theorem u_ulp_zero n : word n -> finite (b64_of_bits n) -> B (b64_of_bits n) = 0%R ->
  u_ulp n = 1.
Proof.
  intros W F Z0. apply (word_finite n W) in F.
  destruct (word_value n W F) as [_ X]. rewrite Z0 in X.
  pose proof (exponent_range n) as HE. pose proof (trail_range n) as HT.
  assert (S0 : size (u_exponent n) (trail n) = 0%R).
  { pose proof (f_equal Rabs X) as A. rewrite Rabs_signed, Rabs_R0 in A by lia. symmetry. exact A. }
  assert (E0 : u_exponent n = 0).
  { destruct (Z.eq_dec (u_exponent n) 0) as [E0 | E0]; [exact E0 | exfalso].
    destruct (proj1 (size_bounds (u_exponent n) (trail n) HT ltac:(lia)) E0) as [L _].
    pose proof (bpow_gt_0 radix2 (u_exponent n - 1023)). lra. }
  unfold u_ulp. rewrite E0. reflexivity.
Qed.

Theorem u_ulp_infinite n : u_exponent n = 2047 -> u_isnan n = false -> u_ulp n = u_infinity.
Proof. intros E N. unfold u_ulp. rewrite N, E. reflexivity. Qed.

Theorem u_ulp_nan n : u_isnan n = true -> u_ulp n = n.
Proof.
  intros N. assert (E : u_exponent n = 2047).
  { rewrite isnan_eq in N. apply andb_prop in N as [N _]. apply Z.eqb_eq. exact N. }
  unfold u_ulp. rewrite N, E. reflexivity.
Qed.

(** The infinity word is [+inf]. *)
Theorem u_infinity_value : b64_of_bits u_infinity = B754_infinity 53 1024 false.
Proof. apply B2FF_inj. unfold b64_of_bits, binary_float_of_bits. rewrite B2FF_FF2B. reflexivity. Qed.

(** * [ordered_bits] and [ulps_between] *)

Lemma magnitude_range n : 0 <= magnitude n < 2 ^ 63.
Proof. apply Z.mod_pos_bound. lia. Qed.

Lemma ordered_eq n : u_ordered n = (if Z.testbit n 63 then - magnitude n else magnitude n).
Proof. unfold u_ordered, magnitude. rewrite Z.land_ones by lia. reflexivity. Qed.

(** The position fits [i64], and its negation never overflows. *)
Theorem u_ordered_range n : - (2 ^ 63) < u_ordered n < 2 ^ 63.
Proof. rewrite ordered_eq. pose proof (magnitude_range n). destruct (Z.testbit n 63); lia. Qed.

Lemma finite_magnitude n : word n -> (finite (b64_of_bits n) <-> magnitude n <= u_largest).
Proof.
  intros W. rewrite (word_finite n W), magnitude_fields.
  pose proof (exponent_range n). pose proof (trail_range n).
  change u_largest with (2047 * 2 ^ 52 - 1). lia.
Qed.

Lemma size_increasing n m : u_exponent n < 2047 -> u_exponent m < 2047 ->
  magnitude n < magnitude m ->
  (size (u_exponent n) (trail n) < size (u_exponent m) (trail m))%R.
Proof.
  intros Hn Hm L. rewrite !magnitude_fields in L.
  pose proof (exponent_range n) as En. pose proof (exponent_range m) as Em.
  pose proof (trail_range n) as Tn. pose proof (trail_range m) as Tm.
  destruct (Z.eq_dec (u_exponent n) (u_exponent m)) as [E | E].
  - rewrite E in *. unfold size. apply Rmult_lt_compat_r; [apply bpow_gt_0 | apply IZR_lt; lia].
  - assert (Lt : u_exponent n < u_exponent m) by lia.
    destruct (size_bounds _ _ Tn (proj1 En)) as [_ [_ [Hi _]]].
    destruct (size_bounds _ _ Tm (proj1 Em)) as [_ [_ [_ [Lo | Z0]]]]; [ | lia].
    apply Rlt_le_trans with (1 := Hi). apply Rle_trans with (2 := Lo). apply bpow_le. lia.
Qed.

Lemma size_at_zero n : u_exponent n < 2047 -> magnitude n = 0 ->
  size (u_exponent n) (trail n) = 0%R.
Proof.
  intros _ M. rewrite magnitude_fields in M.
  pose proof (exponent_range n). pose proof (trail_range n).
  assert (u_exponent n = 0) as -> by lia. assert (trail n = 0) as -> by lia.
  unfold size. rewrite Z.add_0_l. change (0 =? 0) with true. cbv iota. apply Rmult_0_l.
Qed.

Lemma ordered_value_lt a b : word a -> word b ->
  finite (b64_of_bits a) -> finite (b64_of_bits b) ->
  u_ordered a < u_ordered b -> (B (b64_of_bits a) < B (b64_of_bits b))%R.
Proof.
  intros Wa Wb Fa Fb L. apply (word_finite a Wa) in Fa. apply (word_finite b Wb) in Fb.
  rewrite (proj2 (word_value a Wa Fa)), (proj2 (word_value b Wb Fb)). rewrite !ordered_eq in L.
  pose proof (magnitude_range a) as Ma. pose proof (magnitude_range b) as Mb.
  pose proof (size_nonneg (u_exponent a) (trail a) (trail_range a) (proj1 (exponent_range a))) as Pa.
  pose proof (size_nonneg (u_exponent b) (trail b) (trail_range b) (proj1 (exponent_range b))) as Pb.
  assert (Pos : forall n, u_exponent n < 2047 -> 0 < magnitude n -> (0 < size (u_exponent n) (trail n))%R).
  { intros n Hn Mn. destruct (Z.eq_dec (u_exponent n) 0) as [E0 | E0].
    - rewrite magnitude_fields, E0 in Mn. unfold size. rewrite E0. change (0 =? 0) with true. cbv iota.
      apply Rmult_lt_0_compat; [apply IZR_lt; lia | apply bpow_gt_0].
    - destruct (proj1 (size_bounds _ _ (trail_range n) (proj1 (exponent_range n))) E0) as [Lo _].
      pose proof (bpow_gt_0 radix2 (u_exponent n - 1023)). lra. }
  destruct (Z.testbit a 63), (Z.testbit b 63); unfold signed.
  - apply Ropp_lt_contravar. apply size_increasing; lia.
  - destruct (Z.eq_dec (magnitude b) 0) as [B0 | B0].
    + rewrite (size_at_zero b Fb B0). pose proof (Pos a Fa ltac:(lia)). lra.
    + pose proof (Pos b Fb ltac:(lia)). lra.
  - lia.
  - apply size_increasing; lia.
Qed.

Lemma ordered_value_eq a b : word a -> word b ->
  finite (b64_of_bits a) -> finite (b64_of_bits b) ->
  u_ordered a = u_ordered b -> B (b64_of_bits a) = B (b64_of_bits b).
Proof.
  intros Wa Wb Fa Fb E. apply (word_finite a Wa) in Fa. apply (word_finite b Wb) in Fb.
  rewrite (proj2 (word_value a Wa Fa)), (proj2 (word_value b Wb Fb)). rewrite !ordered_eq in E.
  pose proof (magnitude_range a) as Ma. pose proof (magnitude_range b) as Mb.
  assert (Same : magnitude a = magnitude b ->
    size (u_exponent a) (trail a) = size (u_exponent b) (trail b)).
  { intros M. rewrite !magnitude_fields in M.
    pose proof (trail_range a). pose proof (trail_range b).
    assert (u_exponent a = u_exponent b) as Q by lia. rewrite Q in M.
    assert (trail a = trail b) as R by lia. rewrite Q, R. reflexivity. }
  destruct (Z.testbit a 63), (Z.testbit b 63); unfold signed.
  - rewrite Same by lia. reflexivity.
  - rewrite (size_at_zero a Fa ltac:(lia)), (size_at_zero b Fb ltac:(lia)). lra.
  - rewrite (size_at_zero a Fa ltac:(lia)), (size_at_zero b Fb ltac:(lia)). lra.
  - apply Same. exact E.
Qed.

(** Finite positions order as their values do; both zeros are position [0]. *)
Theorem u_ordered_compare a b : word a -> word b ->
  finite (b64_of_bits a) -> finite (b64_of_bits b) ->
  Rcompare (B (b64_of_bits a)) (B (b64_of_bits b)) = (u_ordered a ?= u_ordered b).
Proof.
  intros Wa Wb Fa Fb. destruct (Z.compare_spec (u_ordered a) (u_ordered b)) as [E | L | L].
  - apply Rcompare_Eq. exact (ordered_value_eq a b Wa Wb Fa Fb E).
  - apply Rcompare_Lt. exact (ordered_value_lt a b Wa Wb Fa Fb L).
  - apply Rcompare_Gt. exact (ordered_value_lt b a Wb Wa Fb Fa L).
Qed.

(** Every integer in the finite range is some finite number's position. *)
Theorem u_ordered_onto k : - u_largest <= k <= u_largest ->
  exists n, word n /\ finite (b64_of_bits n) /\ u_ordered n = k.
Proof.
  intros H. change u_largest with (2047 * 2 ^ 52 - 1) in H.
  set (n := if k <? 0 then 2 ^ 63 - k else k).
  assert (W : word n).
  { unfold word, n. change (2 ^ 64) with (2 * 2 ^ 63). change (2 ^ 63) with (2048 * 2 ^ 52).
    destruct (Z.ltb_spec k 0); lia. }
  assert (M : magnitude n = Z.abs k /\ Z.testbit n 63 = (k <? 0)).
  { pose proof (sign_fields n W) as S. pose proof (magnitude_range n) as R.
    change (2 ^ 63) with (2048 * 2 ^ 52) in S, R. unfold n in S at 1.
    change (2 ^ 63) with (2048 * 2 ^ 52) in S.
    destruct (Z.ltb_spec k 0), (Z.testbit n 63); split; lia || reflexivity. }
  destruct M as [M S]. exists n. split; [exact W | ]. split.
  - apply (finite_magnitude n W). rewrite M. change u_largest with (2047 * 2 ^ 52 - 1). lia.
  - rewrite ordered_eq, M, S. destruct (Z.ltb_spec k 0); lia.
Qed.

(** Consecutive positions are adjacent numbers: no finite number lies strictly
    between them. *)
Theorem u_ordered_adjacent a b : word a -> word b ->
  finite (b64_of_bits a) -> finite (b64_of_bits b) -> u_ordered b = u_ordered a + 1 ->
  (B (b64_of_bits a) < B (b64_of_bits b))%R /\
  forall c, word c -> finite (b64_of_bits c) ->
    ~ (B (b64_of_bits a) < B (b64_of_bits c) < B (b64_of_bits b))%R.
Proof.
  intros Wa Wb Fa Fb S. split.
  - apply ordered_value_lt; try assumption. lia.
  - intros c Wc Fc [L H].
    apply Rcompare_Lt in L. apply Rcompare_Lt in H.
    rewrite u_ordered_compare in L, H by assumption.
    change (u_ordered a < u_ordered c) in L. change (u_ordered c < u_ordered b) in H. lia.
Qed.

(** The infinities are one position beyond the extreme finite numbers, and the
    NaNs lie outside them. *)
Theorem u_ordered_infinities :
  u_ordered u_infinity = u_ordered u_largest + 1 /\
  u_ordered (2 ^ 63 + u_infinity) = u_ordered (2 ^ 63 + u_largest) - 1.
Proof. split; reflexivity. Qed.

Theorem u_ordered_nan n : u_isnan n = true ->
  if Z.testbit n 63 then u_ordered n < - u_infinity else u_infinity < u_ordered n.
Proof.
  intros N. rewrite isnan_eq in N. apply andb_prop in N as [E T].
  apply Z.eqb_eq in E. apply negb_true_iff, Z.eqb_neq in T. pose proof (trail_range n).
  rewrite ordered_eq, magnitude_fields, E. change u_infinity with (2047 * 2 ^ 52).
  destruct (Z.testbit n 63); lia.
Qed.

(** [None] exactly for a NaN argument; otherwise the distance, which fits
    [u64]. *)
Theorem u_ulps_between_spec a b :
  match u_ulps_between a b with
  | None => u_isnan a = true \/ u_isnan b = true
  | Some d => u_isnan a = false /\ u_isnan b = false /\
      d = Z.abs (u_ordered b - u_ordered a) /\ 0 <= d < 2 ^ 64
  end.
Proof.
  unfold u_ulps_between. destruct (u_isnan a) eqn:Na; [left; reflexivity | ].
  destruct (u_isnan b) eqn:Nb; cbn [orb]; [right; reflexivity | ].
  split; [reflexivity | ]. split; [reflexivity | ].
  pose proof (u_ordered_range a). pose proof (u_ordered_range b).
  change (2 ^ 64) with (2 * 2 ^ 63). split; [lia | lia].
Qed.
