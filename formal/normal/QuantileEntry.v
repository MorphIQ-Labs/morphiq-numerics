(** Public interior contract at the original binary64 word. The target
    is the unique root of the library's Gaussian CDF, before rounding.
    Endpoints and exceptional words are covered by Quantile. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add SignBits LaneModel.
Require Import Quantile QuantileIndex QuantileLog QuantileCells QuantileMagnitude
  QuantileRoot NormalAccurateCentralCdf NormalTailAnalytic FastLn LnFastValue.
Open Scope R_scope.

Lemma qsteps_reflect fast root z :
  qsteps fast root z -> qsteps fast (-root) (-z).
Proof.
  destruct fast; unfold qsteps; rewrite round_NE_opp_ne.
  - intros E a b c d A B C D L M N H.
    apply (E (-d) (-c) (-b) (-a) (generic_format_opp _ _ _ D)
      (generic_format_opp _ _ _ C) (generic_format_opp _ _ _ B)
      (generic_format_opp _ _ _ A) ltac:(lra) ltac:(lra) ltac:(lra)). lra.
  - intros E a A H. apply (E (-a) (generic_format_opp _ _ _ A)). lra.
Qed.

Lemma quantile_unique x y : normal_cdf x = normal_cdf y -> x = y.
Proof.
  unfold normal_cdf.
  pose proof (normal_tail_complement x). pose proof (normal_tail_complement y).
  intro E. destruct (Rtotal_order x y) as [L|[L|L]]; [|exact L|];
    pose proof (qsurvival_lt _ _ L); lra.
Qed.

Definition qresult fast p :=
  b64_of_bits (quantile_entry fast fast_ln_public64 lf_ln_fast_value p).

Lemma qregular_bits fast p :
  (0 < p < 1023*2^52)%Z -> p <> (1022*2^52)%Z ->
  qresult fast p =
    if (p <? 1022*2^52)%Z then fneg (qmag fast (quantile_q p))
    else qmag fast (quantile_q p).
Proof.
  intros P N. unfold qresult,quantile_entry. rewrite Z.mod_small by lia.
  rewrite (proj2 (Z.ltb_ge (2047*2^52) p) ltac:(lia)),
    (proj2 (Z.eqb_neq p 0) ltac:(lia)),
    (proj2 (Z.eqb_neq p (1023*2^52)) ltac:(lia)),
    (proj2 (Z.eqb_neq p (1022*2^52)) N),
    (proj2 (Z.ltb_ge (1023*2^52) p) ltac:(lia)).
  unfold quantile_regular. cbn zeta. rewrite bits_round. reflexivity.
Qed.

Theorem quantile_entry_ok fast p : (0 < p < 1023*2^52)%Z ->
  let v := qresult fast p in
  finite v /\
  exists root, normal_cdf root = B (b64_of_bits p) /\
    (forall y, normal_cdf y = B (b64_of_bits p) -> y = root) /\
    qsteps fast root (B v).
Proof.
  intro P. cbn zeta. destruct (qbits p ltac:(lia)) as [F V].
  assert (Z : Va 0 = 0) by (change (0*bpow radix2 (-1074)=0); ring).
  assert (H : Va (1022*2^52) = /2)
    by (change (4503599627370496*/9007199254740992 = /2); field).
  assert (O : Va (1023*2^52) = 1)
    by (change (4503599627370496*/4503599627370496 = 1); field).
  pose proof (Va_lt 0 p ltac:(lia)) as A.
  pose proof (Va_lt p (1023*2^52) ltac:(lia)) as U.
  destruct (Z.eq_dec p (1022*2^52)) as [M|N].
  - rewrite M. change (qresult fast (1022*2^52)) with (b64_of_bits 0).
    split; [reflexivity|]. exists 0.
    assert (E : normal_cdf 0 = B (b64_of_bits (1022*2^52))).
    { rewrite M,H in V. unfold normal_cdf.
      pose proof (normal_tail_complement 0). rewrite qsurvival_zero in H0. lra. }
    split; [exact E|]. split; [intros y Y; apply quantile_unique; congruence|].
    change (qsteps fast 0 0). destruct fast; unfold qsteps; rewrite round_0 by exact _;
      intros; lra.
  - rewrite qregular_bits by assumption. unfold quantile_q.
    destruct (Z.ltb_spec p (1022*2^52)) as [L|G].
    + pose proof (Va_lt p (1022*2^52) ltac:(lia)).
      destruct (quantile_magnitude_ok fast _ F ltac:(lra)) as [r [_ [Q [Fm S]]]].
      destruct (qneg _ Fm) as [Fn Y]. split; [exact Fn|]. exists (-r).
      assert (E : normal_cdf (-r) = B (b64_of_bits p)).
      { unfold normal_cdf. rewrite <- normal_tail_negative_cdf. exact Q. }
      split; [exact E|]. split; [intros y D; apply quantile_unique; congruence|].
      rewrite Y. apply qsteps_reflect. exact S.
    + pose proof (Va_lt (1022*2^52) p ltac:(lia)).
      destruct (quantile_upper_exact _ F ltac:(lra)) as [Fc C].
      destruct (quantile_magnitude_ok fast _ Fc ltac:(lra)) as [r [_ [Q [Fm S]]]].
      split; [exact Fm|]. exists r.
      assert (E : normal_cdf r = B (b64_of_bits p)).
      { unfold normal_cdf. rewrite normal_tail_complement in Q. lra. }
      split; [exact E|]. split; [intros y D; apply quantile_unique; congruence|exact S].
Qed.
