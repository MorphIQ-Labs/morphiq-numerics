(** Specialize the two certified logarithms to the quantile input
    range, before choosing a cell with the high word. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add LaneModel Energy.
Require Import Quantile QuantileIndex QuantileIEEE QuantileRounding FastLn LnFastValue.
Open Scope R_scope.

Definition qlog (fast : bool) q := if fast then (fast_ln_public64 q,b64_of_bits 0)
                                   else lf_ln_fast_value q.
Lemma qneg x : finite x -> finite (fneg x) /\ B (fneg x) = - B x.
Proof. intro F. unfold fneg,b64_opp. rewrite is_finite_Bopp,B2R_Bopp. tauto. Qed.

Lemma qlog_range q : bpow radix2 (-1074) <= q < /8 ->
  207/100 <= -ln q <= 745.
Proof.
  intro Q. assert (V : /2^1074 <= q <= /8).
  { change (bpow radix2 (-1074)) with (/ (IZR (2^Z.of_nat 1074))) in Q.
    rewrite <- (pow_IZR 2 1074) in Q. lra. }
  split; interval with (i_prec 80).
Qed.

Lemma qlog_error fast q : finite q -> bpow radix2 (-1074) <= B q < /8 ->
  let z := -ln (B q) in
  let '(a,b) := qlog fast q in
  finite (fneg a) /\ finite (fneg b) /\
  Rabs (z-B (fneg a)) <= 101/100*qu*z /\
  (if fast then B (fneg b) = 0 else Rabs (z-B (fneg a)-B (fneg b)) <= qu/1600*z).
Proof.
  intros F Q z. pose proof (qlog_range _ Q) as Z. fold z in Z.
  assert (P : 0 < B q) by (eapply Rlt_le_trans; [apply bpow_gt_0|exact (proj1 Q)]).
  assert (A : Rabs (ln (B q)) = z) by (unfold z in *; rewrite Rabs_left; lra).
  unfold qlog. destruct fast.
  - destruct (fast_ln_public_ok _ F P) as [Fa E]. destruct (qneg _ Fa) as [Fy Y].
    rewrite A in E. rewrite Y. split; [exact Fy|]. split; [reflexivity|].
    split; [|change (0 = 0); reflexivity].
    change (bpow radix2 (-53)) with qu in E.
    change (bpow radix2 (-65)) with (/36893488147419103232) in E.
    apply Rabs_le_inv in E. apply Rabs_le. unfold z,qu in *. lra.
  - pose proof (lf_ln_fast_value_ok _ F P) as T. destruct (lf_ln_fast_value q) as [a b].
    destruct T as [Fa [Fb [N [_ [_ D]]]]].
    destruct (qneg _ Fa) as [Fy Y]. destruct (qneg _ Fb) as [Fl L].
    rewrite A in D. rewrite Y,L. split; [exact Fy|]. split; [exact Fl|].
    assert (R : Rabs (B a+B b) <= (1001/1000*z)*1).
    { apply Rabs_le_inv in D. apply Rabs_le. unfold z in *. lra. }
    pose proof (qround 1 _ _ ltac:(unfold qscale; lra) R) as E. rewrite <- N in E.
    apply Rabs_le_inv in D,E. split; apply Rabs_le; unfold z,qu in *; lra.
Qed.

Lemma qlog_words y z : finite y -> 207/100 <= z <= 745 ->
  Rabs (z-B y) <= 101/100*qu*z ->
  (1024*2^52 <= bits_of_b64 y < 1032*2^52+8*2^48)%Z.
Proof.
  intros F Z E. apply Rabs_le_inv in E. unfold qu in E.
  destruct (qpositive_bits y F ltac:(lra)) as [L V].
  assert (A : Va (1024*2^52) = 2).
  { change (4503599627370496*/2251799813685248 = 2). field. }
  assert (C : Va (1032*2^52+8*2^48) = 768).
  { change (6755399441055744*/8796093022208 = 768). field. }
  split.
  - destruct (Z_le_gt_dec (1024*2^52) (bits_of_b64 y)); [assumption|].
    pose proof (Va_lt (bits_of_b64 y) (1024*2^52) ltac:(lia)). lra.
  - destruct (Z_lt_ge_dec (bits_of_b64 y) (1032*2^52+8*2^48)); [assumption|].
    destruct (Z.eq_dec (bits_of_b64 y) (1032*2^52+8*2^48)) as [D|D].
    + rewrite D in V. lra.
    + pose proof (Va_lt (1032*2^52+8*2^48) (bits_of_b64 y) ltac:(lia)). lra.
Qed.
