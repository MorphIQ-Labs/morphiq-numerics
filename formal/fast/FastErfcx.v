(** Bounded erfcx: paired high-word table polynomial and strong fallback. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 RoundingCore RoundingTest.
From Binary64 Require Import UlpOps.
Require Import StageGappa ErfcxReciprocal ErfcxDecision ErfcxGaussianTarget ErfcxTableEntry
  ErfcxTableBound ErfcxTableFast ErfcxTableAnalyticEntry ErfcxPublicModel
  ErfcxPublicEntry ErfcxTableReduction ErfcxTableCertificateModel
  FastErfcxEvaluation FastErfcxCertificates.
Open Scope R_scope.

Definition fast_erfcx_table64 x :=
 let '(i,c,h,e):=table_reduce64 x in fast_table_polynomial64 (Z.to_nat i) h.

(** The AArch64 scalar screen: unsigned wrapping subtraction for the positive
    half-open interval, ordered comparisons for the closed negative one. *)
Definition erfcx_low_word : Z := ((1023 - 33) * 2^52)%Z.
Definition erfcx_high_word : Z := ((1023 + 4) * 2^52)%Z.
Definition fast_erfcx_positive64 x :=
  (((bits_of_b64 x - erfcx_low_word) mod 2^64) <?
    erfcx_high_word - erfcx_low_word)%Z.
Definition fast_erfcx_screen64 x :=
  fast_erfcx_positive64 x ||
  (erfcx_le erfcx_negative_half x && erfcx_le x (b64_opp (erfcx_pow2 (-33)))).
(** The ordered screen used on other targets. *)
Definition erfcx_ordered_screen64 x :=
  erfcx_le erfcx_negative_half x && erfcx_lt x (erfcx_pow2 4) &&
  erfcx_le (erfcx_pow2 (-33)) (b64_abs x).
Definition fast_erfcx_entry64 x :=
  if fast_erfcx_screen64 x then fast_erfcx_table64 x else erfcx_entry64 x.

(** This lemma also covers tiny positive arguments produced by the CDF's
    scaling. Its domain is the table's domain, not the public fast screen. *)
Theorem fast_erfcx_table_ok x : finite x -> -/2<=B x<16 ->
  finite(fast_erfcx_table64 x) /\
  bpow radix2 (-9)<=B(fast_erfcx_table64 x)<=8 /\
  Rabs(B(fast_erfcx_table64 x)-gaussian_erfcx(B x))<=
    bpow radix2 (-51)*gaussian_erfcx(B x).
Proof.
  intros Fx X.
  destruct (table_approximation_ieee x Fx X) as [Positive Approx].
  pose proof (table_reduce_ieee x Fx X) as Reduce.
  pose proof (table_reduce_exponent x Fx X) as Exponent.
  unfold fast_erfcx_table64,table_exact in *.
  destruct (table_reduce64 x) as [[[i c] h] e].
  destruct Reduce as [I [E [Fc [Fh [Exact H]]]]].
  assert (Hm : Rabs (B h)<=/8).
  { apply Rle_trans with (1:=H). change (/8) with (bpow radix2 (-3));apply bpow_le;lia. }
  destruct (fast_table_ieee (Z.to_nat i) h ltac:(lia) (conj Fh Hm)) as [Fy Value].
  destruct (fast_table_certificate (Z.to_nat i) (B h) ltac:(lia) (B_fmt h)
    ltac:(rewrite <-Exponent;exact H)) as [Eval Range].
  split;[exact Fy|]. rewrite Value. split;[bpow_num_all;lra|].
  set (p:=table_polynomial_exact (Z.to_nat i) (B h)) in *.
  set (y:=fast_table_value (Z.to_nat i) (B h)) in *.
  set (f:=gaussian_erfcx (B x)) in *.
  assert (Pid : (p-f)/f*f=p-f) by (field;lra).
  assert (Pbounds : (1-bpow radix2(-69))*f<=p<=(1+bpow radix2(-69))*f).
  { apply Rabs_le_inv in Approx. nra. }
  assert (Ppositive : 0<p) by (bpow_num_all;nra).
  assert (Yid : (y-p)/p*p=y-p) by (field;lra).
  apply Rabs_le. clear - Positive Pbounds Eval Pid Yid Ppositive.
  bpow_num_all;split;nra.

Qed.

Local Lemma erfcx_word_lt a b : word a -> word b ->
  finite (b64_of_bits a) -> finite (b64_of_bits b) ->
  (B (b64_of_bits a) < B (b64_of_bits b) <-> (u_ordered a < u_ordered b)%Z).
Proof.
  intros Wa Wb Fa Fb. rewrite <- Z.compare_lt_iff, <- (u_ordered_compare a b Wa Wb Fa Fb).
  split; [apply Rcompare_Lt | apply Rcompare_Lt_inv].
Qed.

Lemma fast_erfcx_positive_ok x : fast_erfcx_positive64 x = true <->
  finite x /\ bpow radix2 (-33) <= B x < 16.
Proof.
  unfold fast_erfcx_positive64. rewrite Z.ltb_lt.
  set (n := bits_of_b64 x).
  assert (W : word n) by exact (bits_of_binary_float_range 52 11 eq_refl eq_refl x).
  assert (Round : b64_of_bits n = x) by
    exact (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl x).
  assert (Range : ((n - erfcx_low_word) mod 2^64 < erfcx_high_word - erfcx_low_word
                   <-> erfcx_low_word <= n < erfcx_high_word)%Z).
  { unfold erfcx_low_word, erfcx_high_word, word in *.
    destruct (Z_le_gt_dec ((1023-33)*2^52) n).
    - rewrite Z.mod_small by lia. lia.
    - replace (n-(1023-33)*2^52)%Z with
        ((n-(1023-33)*2^52+2^64)+(-1)*2^64)%Z at 1 by ring.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  rewrite Range.
  pose proof (sign_fields n W) as Sign.
  pose proof (magnitude_range n) as Mag.
  destruct (is_finite 53 1024 x) eqn:Fx.
  - assert (Fn : finite (b64_of_bits n)) by (rewrite Round; exact Fx).
    destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fl L].
    destruct (erfcx_pow2_ok 4 ltac:(lia)) as [Fh H].
    pose proof (erfcx_word_lt n erfcx_low_word W ltac:(unfold word, erfcx_low_word; lia) Fn Fl) as Lo.
    pose proof (erfcx_word_lt n erfcx_high_word W ltac:(unfold word, erfcx_high_word; lia) Fn Fh) as Hi.
    change (B (b64_of_bits erfcx_low_word) = bpow radix2 (-33)) in L.
    change (B (b64_of_bits erfcx_high_word) = 16) in H.
    rewrite Round, L in Lo. rewrite Round, H in Hi.
    change (u_ordered erfcx_low_word) with erfcx_low_word in Lo.
    change (u_ordered erfcx_high_word) with erfcx_high_word in Hi.
    assert (Lower : bpow radix2 (-33) <= B x <-> ~ B x < bpow radix2 (-33)) by lra.
    rewrite Lower, Lo, Hi, ordered_eq.
    unfold erfcx_low_word, erfcx_high_word in *.
    destruct (Z.testbit n 63); intuition lia.
  - pose proof (finite_magnitude n W) as F.
    rewrite Round, Fx in F.
    unfold erfcx_low_word, erfcx_high_word, u_largest in *.
    destruct (Z.testbit n 63); intuition lia.
Qed.

Theorem fast_erfcx_screen_finite x : finite x ->
  (fast_erfcx_screen64 x=true <->
    -/2<=B x<16 /\ bpow radix2(-33)<=Rabs(B x)).
Proof.
  intros Fx.
  destruct erfcx_negative_half_ok as[Fn N].
  destruct(erfcx_pow2_ok(-33)ltac:(lia))as[Fmin Vmin].
  assert (Fneg : finite (b64_opp (erfcx_pow2 (-33)))) by
    (unfold b64_opp; rewrite is_finite_Bopp; exact Fmin).
  unfold fast_erfcx_screen64. rewrite orb_true_iff, fast_erfcx_positive_ok, andb_true_iff.
  rewrite (erfcx_le_true _ _ Fn Fx), (erfcx_le_true _ _ Fx Fneg), N.
  assert (Neg : B (b64_opp (erfcx_pow2 (-33))) = - B (erfcx_pow2 (-33))) by apply B2R_Bopp.
  rewrite Neg, Vmin. pose proof (bpow_gt_0 radix2 (-33)).
  destruct (Rcase_abs (B x)); [rewrite Rabs_left | rewrite Rabs_right]; intuition lra.
Qed.

Local Lemma erfcx_ordered_screen_finite x : finite x ->
  (erfcx_ordered_screen64 x=true <->
    -/2<=B x<16 /\ bpow radix2(-33)<=Rabs(B x)).
Proof.
  intros Fx.
  destruct erfcx_negative_half_ok as[Fn N].
  destruct(erfcx_pow2_ok 4 ltac:(lia))as[F16 V16].
  destruct(erfcx_pow2_ok(-33)ltac:(lia))as[Fmin Vmin].
  assert(Fabs : finite(b64_abs x))by(unfold b64_abs;rewrite is_finite_Babs;exact Fx).
  unfold erfcx_ordered_screen64;rewrite !andb_true_iff.
  rewrite(erfcx_le_true _ _ Fn Fx),(erfcx_lt_true _ _ Fx F16),
    (erfcx_le_true _ _ Fmin Fabs),N,V16,Vmin,B_abs.
  change((-/2<=B x /\ B x<16) /\ bpow radix2(-33)<=Rabs(B x) <->
    -/2<=B x<16 /\ bpow radix2(-33)<=Rabs(B x)).
  tauto.
Qed.

Theorem fast_erfcx_screens_agree x :
  fast_erfcx_screen64 x = erfcx_ordered_screen64 x.
Proof.
  destruct (is_finite 53 1024 x) eqn:Fx.
  - apply eq_true_iff_eq. rewrite (fast_erfcx_screen_finite x Fx).
    symmetry. apply erfcx_ordered_screen_finite. exact Fx.
  - unfold fast_erfcx_screen64. destruct (fast_erfcx_positive64 x) eqn:P.
    + apply fast_erfcx_positive_ok in P. destruct P as [F _]. congruence.
    + destruct x as[s|s|s p Hp|s m e Hm];try discriminate.
      * destruct s;reflexivity.
      * reflexivity.
Qed.

Theorem fast_erfcx_entry_ok x : finite x ->
  -/2<=B x<16 -> bpow radix2(-33)<=Rabs(B x) ->
  finite(fast_erfcx_entry64 x) /\
  bpow radix2(-9)<=B(fast_erfcx_entry64 x)<=8 /\
  Rabs(B(fast_erfcx_entry64 x)-gaussian_erfcx(B x))<=
    bpow radix2(-51)*gaussian_erfcx(B x).
Proof.
  intros Fx X Min;unfold fast_erfcx_entry64.
  rewrite(proj2(fast_erfcx_screen_finite x Fx)(conj X Min)).
  apply fast_erfcx_table_ok;assumption.
Qed.

Theorem fast_erfcx_fallback x : fast_erfcx_screen64 x=false ->
  fast_erfcx_entry64 x=erfcx_entry64 x.
Proof. intros Screen;unfold fast_erfcx_entry64;rewrite Screen;reflexivity. Qed.

Theorem fast_erfcx_fallback_contract x : fast_erfcx_screen64 x=false ->
  erfcx_contract x (fast_erfcx_entry64 x).
Proof. intros Screen;rewrite fast_erfcx_fallback by exact Screen;apply erfcx_public_contract. Qed.

Theorem fast_erfcx_nonfinite x : is_finite 53 1024 x=false ->
  fast_erfcx_entry64 x=erfcx_entry64 x.
Proof.
  intros Nonfinite. unfold fast_erfcx_entry64. rewrite fast_erfcx_screens_agree.
  destruct x as[s|s|s p Hp|s m e Hm];try discriminate.
  - destruct s;reflexivity.
  - reflexivity.
Qed.

Theorem fast_erfcx_zeros :
  fast_erfcx_entry64(B754_zero 53 1024 false)=one /\
  fast_erfcx_entry64(B754_zero 53 1024 true)=one.
Proof. split;reflexivity. Qed.
