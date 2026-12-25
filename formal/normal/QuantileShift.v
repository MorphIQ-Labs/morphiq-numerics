(** Account for the log error on either side of a rounded bin switch.
    The exact coordinate can leave the unit interval by at most 130u. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core IEEE754.Bits.
From Binary64 Require Import IEEE64 Binary64Add.
Require Import Quantile QuantileCompose QuantileReduction QuantileBounds QuantileIndex
  QuantileAnchors QuantileIntervals QuantileReplay QuantileShape QuantileCells
  QuantileIEEE QuantileRounding QuantileAnalytic.
Open Scope R_scope.

Lemma qscale_error z y s k : 207/100 <= z <= 745 -> 0 < s <= 128 ->
  y*s <= k-1 -> k <= 65 ->
  Rabs (z-y) <= 101/100*qu*z ->
  z*s <= 65 /\ Rabs (z*s-y*s) <= k*qu.
Proof.
  intros Z S Y K E. apply Rabs_le_inv in E. unfold qu in *.
  assert (D : -(101/100*/9007199254740992)*(z*s) <= z*s-y*s <=
      101/100*/9007199254740992*(z*s)) by nra.
  assert (B : z*s <= 745*128) by nra.
  split; [lra|]. apply Rabs_le. lra.
Qed.

Lemma qscale_low (fast : bool) z y k l s :
  finite l -> finite s -> 0 < B s ->
  z*B s <= 65 -> k <= 65 -> Rabs (z*B s-y*B s) <= k*qu ->
  (if fast then B l = 0 else Rabs (z-y-B l) <= qu/1600*z) ->
  finite (fmul l s) /\ Rabs (B (fmul l s)) <= /1000000000000 /\
  (if fast then B (fmul l s) = 0
   else Rabs (z*B s-y*B s-B (fmul l s)) <= qu/16).
Proof.
  intros Fl Fs S Z K D E. apply Rabs_le_inv in D.
  destruct fast.
  - destruct (qmul_ok _ _ Fl Fs ltac:(rewrite E,Rmult_0_l,Rabs_R0; lra)) as [F V].
    rewrite V,E,Rmult_0_l. rewrite round_0 by exact _. rewrite Rabs_R0. repeat split; try lra; assumption.
  - apply Rabs_le_inv in E. unfold qu in *.
    assert (A : -(/9007199254740992)/1600*(z*B s) <= (z-y-B l)*B s <=
       (/9007199254740992)/1600*(z*B s)) by nra.
    assert (P : Rabs (B l*B s) <= (1/1000000)*1) by (apply Rabs_le; lra).
    destruct (qmul_ok _ _ Fl Fs ltac:(lra)) as [F V].
    pose proof (qround 1 _ _ ltac:(unfold qscale; lra) P) as R.
    apply Rabs_le_inv in R,P. unfold qu in R. rewrite V. split; [exact F|].
    split; apply Rabs_le; lra.
Qed.

Theorem quantile_shift_ok i (fast : bool) z y l :
  (i < 159)%nat -> qtail i = true ->
  (qstart i <= bits_of_b64 y < qstop i)%Z ->
  finite y -> finite l -> 207/100 <= z <= 745 ->
  Rabs (z-B y) <= 101/100*qu*z ->
  (if fast then B l = 0 else Rabs (z-B y-B l) <= qu/1600*z) ->
  let t := qt i y in let low := fmul l (qscale_word i) in
  qcoordinate (qmedian i) t low /\
  exists x, Rabs x <= qradius true /\ qshift fast i t low x /\
    -z = -qm i-qh i*x.
Proof.
  intros I Tail Y Fy Fl Z E W t low.
  destruct (quantile_reduction_ok i y I Fy Y) as [Ft [T [G [V _]]]].
  rewrite Tail in V. fold t in Ft,T,G,V.
  destruct (quantile_index_ok i y I Y)
    as [_ [_ [Fs [Vs [[K U] [H [P [_ [_ A]]]]]]]]].
  specialize (A Tail). destruct A as [M N].
  set (s := qscale_word i) in *.
  assert (S : 0 < B s <= 128).
  { rewrite Vs. split; [apply bpow_gt_0|].
    change 128 with (bpow radix2 7). apply bpow_le; exact U. }
  assert (J : B y * B s = IZR (qfactor i)-2+B t).
  { rewrite V,M,!Rmult_plus_distr_r, Rmult_assoc, H.
    replace (qh i*B t*B s) with (B t*(qh i*B s)) by ring. rewrite H. ring. }
  destruct (qscale_error z (B y) (B s) (IZR (qfactor i)) Z S
    ltac:(apply Rabs_le_inv in T; lra) N E) as [L D].
  destruct (qscale_low fast z (B y) _ l s Fl Fs (proj1 S) L N D W) as [F [Bnd R]].
  fold low in F,Bnd,R.
  split.
  - unfold qcoordinate. split; [exact Ft|]. split; [exact T|]. split; [exact G|].
    split; [exact F|]. split; [exact Bnd|].
    intro Med. unfold qtail,qmedian in *. apply Nat.eqb_eq in Med.
    apply Nat.leb_le in Tail. lia.
  - exists (B t+(z*B s-B y*B s)).
    assert (X : Rabs (B t+(z*B s-B y*B s)) <= qradius true).
    { eapply Rle_trans; [apply Rabs_triang|]. unfold qradius,qu in *. lra. }
    split; [exact X|]. split.
    + unfold qshift. replace (B t+(z*B s-B y*B s)-B t) with (z*B s-B y*B s) by ring.
      split; [unfold qu in *; lra|]. destruct fast; assumption.
    + replace (-qm i-qh i*(B t+(z*B s-B y*B s))) with
        (-(qm i+qh i*B t)-(z-B y)*(qh i*B s)) by ring.
      rewrite H, <-V. ring.
Qed.
