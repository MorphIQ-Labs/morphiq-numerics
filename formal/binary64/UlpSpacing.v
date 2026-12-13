(** [ulp(x)] is the distance from [|x|] to the next binary64 number
    ([docs/ulp.md], [ulp.rs]).

    For a finite [x] below the largest finite magnitude, [|x|] is the word
    [magnitude n] and [f64::next_up] on a nonnegative finite value is the next
    word. [u_ulp_spacing] proves the real difference of the two values is
    [ulp(x)]'s value, and [u_ulp_next_up_sub] that the binary64 subtraction
    [|x|.next_up() - |x|] returns the word [ulp(x)] returns. *)
From Coq Require Import Reals ZArith Lia Lra Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 UlpOps.

Local Instance prec_53 : Prec_gt_0 53 := eq_refl.
Local Open Scope Z_scope.

Lemma u_magnitude_word m : 0 <= m < 2 ^ 63 ->
  word m /\ magnitude m = m /\ Z.testbit m 63 = false.
Proof.
  intros H. assert (M : magnitude m = m) by (unfold magnitude; apply Z.mod_small; lia).
  split; [unfold word; change (2 ^ 64) with (2 * 2 ^ 63); lia | ]. split; [exact M | ].
  apply Z.testbit_false; [lia | ]. rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma u_magnitude_value m : 0 <= m <= u_largest ->
  u_exponent m < 2047 /\ finite (b64_of_bits m) /\
  B (b64_of_bits m) = size (u_exponent m) (trail m).
Proof.
  intros H. unfold u_largest in H.
  destruct (u_magnitude_word m ltac:(change (2 ^ 63) with 9223372036854775808; lia)) as [W [M S]].
  pose proof (magnitude_fields m) as F. rewrite M in F.
  pose proof (exponent_range m). pose proof (trail_range m).
  assert (E : u_exponent m < 2047).
  { destruct (Z_lt_ge_dec (u_exponent m) 2047) as [L | G]; [exact L | exfalso].
    assert (2047 * 2 ^ 52 <= u_exponent m * 2 ^ 52) by (apply Z.mul_le_mono_nonneg_r; lia).
    change (2047 * 2 ^ 52) with 9218868437227405312 in *. lia. }
  split; [exact E | ]. destruct (word_value m W E) as [Fm V]. rewrite S in V. split; assumption.
Qed.

(** The value of the next word exceeds this one by the binade's spacing. *)
Lemma u_size_succ m : 0 <= m < u_largest ->
  (size (u_exponent (m + 1)) (trail (m + 1))
   = size (u_exponent m) (trail m) + bpow radix2 (Z.max (u_exponent m) 1 - 1075))%R.
Proof.
  intros H. unfold u_largest in H.
  destruct (u_magnitude_word m ltac:(change (2 ^ 63) with 9223372036854775808; lia)) as [_ [M _]].
  destruct (u_magnitude_word (m + 1) ltac:(change (2 ^ 63) with 9223372036854775808; lia)) as [_ [M1 _]].
  pose proof (magnitude_fields m) as F. rewrite M in F.
  pose proof (magnitude_fields (m + 1)) as F1. rewrite M1 in F1.
  pose proof (exponent_range m) as He. pose proof (trail_range m) as Ht.
  pose proof (exponent_range (m + 1)). pose proof (trail_range (m + 1)).
  set (E := u_exponent m) in *. set (T := trail m) in *.
  destruct (Z.eq_dec T (2 ^ 52 - 1)) as [C | C].
  - (* carry into the exponent *)
    assert (E' : u_exponent (m + 1) = E + 1 /\ trail (m + 1) = 0).
    { change (2 ^ 52) with 4503599627370496 in *. lia. }
    destruct E' as [-> ->]. unfold size. rewrite C.
    destruct (Z.eqb_spec (E + 1) 0) as [Z0 | _]; [lia | ].
    destruct (Z.eqb_spec E 0) as [E0 | E0].
    + rewrite E0. change (0 + 2 ^ 52) with (2 ^ 52). change (Z.max (0 + 1) 1) with 1.
      change (Z.max 0 1) with 1. rewrite Z.add_0_r, minus_IZR. ring.
    + replace (Z.max (E + 1) 1) with (E + 1) by lia. replace (Z.max E 1) with E by lia.
      replace (E + 1 - 1075) with (1 + (E - 1075)) by ring. rewrite bpow_plus.
      change (bpow radix2 1) with 2%R. change (0 + 2 ^ 52) with (2 ^ 52).
      rewrite plus_IZR, minus_IZR. change (IZR 1) with 1%R. ring.
  - assert (E' : u_exponent (m + 1) = E /\ trail (m + 1) = T + 1).
    { change (2 ^ 52) with 4503599627370496 in *. lia. }
    destruct E' as [-> ->]. unfold size.
    replace (T + 1 + (if E =? 0 then 0 else 2 ^ 52))
      with (T + (if E =? 0 then 0 else 2 ^ 52) + 1) by ring.
    rewrite (plus_IZR _ 1). change (IZR 1) with 1%R. ring.
Qed.

Lemma u_exponent_magnitude n : u_exponent (magnitude n) = u_exponent n.
Proof.
  pose proof (magnitude_range n) as R.
  destruct (u_magnitude_word (magnitude n) R) as [_ [M _]].
  pose proof (magnitude_fields (magnitude n)) as F. rewrite M in F.
  pose proof (magnitude_fields n) as G.
  pose proof (trail_range n). pose proof (trail_range (magnitude n)).
  change (2 ^ 52) with 4503599627370496 in *. lia.
Qed.

(** [next_up(|x|) - |x| = ulp(x)] over the reals. *)
Theorem u_ulp_spacing n : word n -> magnitude n < u_largest ->
  finite (b64_of_bits (magnitude n)) /\ finite (b64_of_bits (magnitude n + 1)) /\
  B (b64_of_bits (magnitude n)) = Rabs (B (b64_of_bits n)) /\
  (B (b64_of_bits (magnitude n + 1)) - B (b64_of_bits (magnitude n)))%R = B (b64_of_bits (u_ulp n)).
Proof.
  intros W L. pose proof (magnitude_range n) as R.
  destruct (u_magnitude_value (magnitude n) ltac:(lia)) as [E [Fm V]].
  destruct (u_magnitude_value (magnitude n + 1) ltac:(lia)) as [_ [Fs Vs]].
  rewrite u_exponent_magnitude in E.
  destruct (u_ulp_value n W E) as [_ [_ U]].
  split; [exact Fm | ]. split; [exact Fs | ]. split.
  - rewrite V, u_exponent_magnitude.
    destruct (word_value n W E) as [_ X]. rewrite X.
    pose proof (trail_range n). pose proof (exponent_range n).
    rewrite Rabs_signed by lia. f_equal.
    pose proof (magnitude_fields (magnitude n)) as F.
    destruct (u_magnitude_word (magnitude n) R) as [_ [M _]]. rewrite M, u_exponent_magnitude in F.
    pose proof (magnitude_fields n). lia.
  - rewrite Vs, V, U.
    rewrite (u_size_succ (magnitude n)) by lia. rewrite u_exponent_magnitude. ring.
Qed.

(** The binary64 subtraction is exact and returns [ulp(x)]'s word. *)
Theorem u_ulp_next_up_sub n : word n -> magnitude n < u_largest ->
  fsub (b64_of_bits (magnitude n + 1)) (b64_of_bits (magnitude n)) = b64_of_bits (u_ulp n).
Proof.
  intros W L. destruct (u_ulp_spacing n W L) as [Fm [Fs [_ D]]].
  pose proof (magnitude_range n) as R.
  destruct (u_magnitude_value (magnitude n) ltac:(lia)) as [E _].
  rewrite u_exponent_magnitude in E.
  destruct (u_ulp_value n W E) as [Wu [Fu U]].
  pose proof (exponent_range n) as He.
  assert (Fmt : fmtF (B (b64_of_bits (u_ulp n)))) by apply B_fmt.
  assert (Bound : bnd 1 (Z.max (u_exponent n) 1 - 1075) (B (b64_of_bits (magnitude n + 1)) - B (b64_of_bits (magnitude n)))).
  { unfold bnd. rewrite D, U, Rabs_pos_eq by apply bpow_ge_0. rewrite Rmult_1_l. apply Rle_refl. }
  destruct (fsub_bnd 1 (Z.max (u_exponent n) 1 - 1075) _ _ Fs Fm ltac:(lia) ltac:(lia)
    ltac:(change 1 with (2 ^ 0); apply Z.pow_lt_mono_r; lia) ltac:(lia) Bound) as [F [V _]].
  rewrite D, (round_generic radix2 _ _ _ Fmt) in V.
  apply B2R_Bsign_inj; try assumption.
  assert (P : (0 < B (b64_of_bits (u_ulp n)))%R) by (rewrite U; apply bpow_gt_0).
  assert (Sign : forall x : f64, finite x -> (0 < B x)%R -> Bsign 53 1024 x = false).
  { intros x Fx Px. destruct x as [s | s | s pl e | s m e e0]; try discriminate Fx.
    - cbn [B2R] in Px. lra.
    - destruct s; [exfalso | reflexivity]. cbn [B2R cond_Zopp] in Px.
      apply (Rlt_not_le _ _ Px), Rlt_le, F2R_lt_0. reflexivity. }
  rewrite (Sign _ F), (Sign _ Fu); try assumption; [reflexivity | rewrite V; exact P].
Qed.
