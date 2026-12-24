(** Link the integer intervals to the midpoint and scale in each row. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 SignBits LaneModel.
Require Import Quantile QuantileTable QuantileAnchors QuantileBounds QuantileShape
  QuantileIntervals QuantileCells.
Import ListNotations.
Open Scope R_scope.

Lemma qbits w : (0 <= w < 2047*2^52)%Z ->
  finite (b64_of_bits w) /\ B (b64_of_bits w) = Va w.
Proof.
  intro W. assert (M : (w mod 2^63 = w)%Z) by (apply Z.mod_small; lia).
  pose proof (bits_signed w ltac:(lia) ltac:(lia)) as D.
  rewrite M, (proj2 (Z.leb_gt (2^63) w) ltac:(lia)) in D. exact D.
Qed.

Lemma qpositive_bits x : finite x -> 0 < B x ->
  (0 <= bits_of_b64 x < 2047*2^52)%Z /\ B x = Va (bits_of_b64 x).
Proof.
  intros F P. pose proof (bits_range x) as R. set (w := bits_of_b64 x) in *.
  assert (A : (w mod 2^63 < 2047*2^52)%Z).
  { destruct (Z_lt_ge_dec (w mod 2^63) (2047*2^52)); [assumption|].
    pose proof (bits_nonfinite _ R ltac:(lia)) as N. subst w.
    rewrite bits_round in N. change (is_finite 53 1024 x = true) in F. congruence. }
  pose proof (proj2 (bits_signed _ R A)) as H. unfold w at 1 in H. rewrite bits_round in H.
  destruct (Z.leb_spec (2^63) w).
  - pose proof (Va_nonneg (w mod 2^63) ltac:(apply Z.mod_pos_bound; lia)). lra.
  - rewrite Z.mod_small in A,H by lia. split; [lia|exact H].
Qed.

Lemma qword128_ok w n : qword128 w n = true ->
  finite (b64_of_bits w) /\ B (b64_of_bits w) = IZR n/128.
Proof.
  unfold qword128. destruct (qdecode w) as [f z] eqn:D.
  rewrite andb_true_iff, Z.eqb_eq. intros [F E].
  pose proof (qdecode_ok [0%Z;0%Z;w] 0%nat) as H.
  change (fst (qdecode w) = true -> finite (b64_of_bits w) /\
    B (b64_of_bits w) = qreal (snd (qdecode w))) in H.
  rewrite D in H. specialize (H F). destruct H as [G V].
  split; [exact G|]. rewrite V. cbn [snd]. unfold qreal.
  apply (f_equal IZR) in E. rewrite !mult_IZR in E.
  pose proof qden_pos. apply Rmult_eq_reg_r with (IZR qden); [field_simplify; lra|lra].
Qed.

Lemma qordered a b : (0 <= a /\ a <= b < 2047*2^52)%Z ->
  B (b64_of_bits a) <= B (b64_of_bits b).
Proof.
  intro H. rewrite (proj2 (qbits a ltac:(lia))), (proj2 (qbits b ltac:(lia))).
  destruct (Z.eq_dec a b); [subst; lra|left; apply Va_lt; lia].
Qed.

Definition qmid i := quantile_word (qrow i) 0%nat.
Definition qscale_word i := quantile_word (qrow i) 1%nat.

Theorem quantile_index_ok i y :
  (i < 159)%nat -> (qstart i <= bits_of_b64 y < qstop i)%Z ->
  finite (qmid i) /\ B (qmid i) = qm i /\
  finite (qscale_word i) /\ B (qscale_word i) = bpow radix2 (qexponent i) /\
  (-4 <= qexponent i <= 7)%Z /\ qh i*B (qscale_word i) = 1 /\
  0 < qh i /\ 16*qh i <= qm i <= 1024 /\
  qm i-qh i <= B y < (if qmedian i then qm i else qm i+qh i) /\
  (qtail i = true -> qm i = (IZR (qfactor i)-2)*qh i /\ IZR (qfactor i) <= 65).
Proof.
  intros I Y. pose proof (quantile_interval_check i I) as D.
  unfold qinterval in D. cbn zeta in D. rewrite !andb_true_iff in D.
  destruct D as [[[[[[[[[[[[A B'] C] E] H] F] G] K] L] U] M] S] T].
  apply Z.leb_le in A,C,E,F,G. apply Z.ltb_lt in B',H. apply Z.eqb_eq in K.
  destruct (qword128_ok _ _ M) as [Fm Vm].
  destruct (qword128_ok _ _ S) as [Fs Vs].
  pose proof (proj2 (qword128_ok _ _ L)) as Lo. rewrite minus_IZR in Lo.
  pose proof (proj2 (qword128_ok _ _ U)) as Hi.
  pose proof (qordered (qstart i) (bits_of_b64 y) ltac:(lia)) as Yl.
  assert (Yu : B (b64_of_bits (bits_of_b64 y)) < B (b64_of_bits (qstop i))).
  { rewrite (proj2 (qbits (bits_of_b64 y) ltac:(lia))), (proj2 (qbits (qstop i) ltac:(lia))).
    apply Va_lt. lia. }
  rewrite bits_round, Lo in Yl. rewrite bits_round, Hi in Yu.
  apply IZR_le in C,E. apply IZR_lt in H. rewrite mult_IZR in C,E.
  apply (f_equal IZR) in K. rewrite !mult_IZR in K.
  unfold qmid,qscale_word,qm,qh,quantile_word. rewrite Vs.
  split; [exact Fm|]. split; [exact Vm|]. split; [exact Fs|]. split.
  - change 2%Z with (radix_val radix2) at 1.
    rewrite IZR_Zpower by lia. rewrite bpow_plus. change (bpow radix2 7) with 128. field.
  - split; [lia|]. split; [lra|]. split; [lra|]. split; [lra|]. split.
    + destruct (qmedian i); [lra|rewrite plus_IZR in Yu; lra].
    + intro Tail. rewrite Tail, andb_true_iff, Z.eqb_eq, Z.leb_le in T.
      destruct T as [V N]. apply IZR_le in N. rewrite V,mult_IZR,minus_IZR. split; lra.
Qed.
