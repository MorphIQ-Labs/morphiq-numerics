(** Exact reduction to the high coordinate, including the minimum
    nonzero coordinate used by TwoProd. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core Sterbenz IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 Binary64Add Grid.
Require Import Quantile QuantileTable QuantileAnchors QuantileBounds QuantileShape
  QuantileIntervals QuantileCells QuantileIndex QuantileIEEE QuantileRounding.
Open Scope R_scope.

Definition qt i y :=
  fmul (if qtail i then fsub y (qmid i) else fsub (qmid i) y) (qscale_word i).

Lemma qsub_exact x y h : finite x -> finite y ->
  0 < h -> 16*h <= B x -> B x <= 1024 -> Rabs (B x-B y) <= h ->
  finite (fsub x y) /\ B (fsub x y) = B x-B y /\
  finite (fsub y x) /\ B (fsub y x) = B y-B x.
Proof.
  intros Fx Fy H L U D.
  assert (A : Rabs (B y-B x) <= h) by (rewrite Rabs_minus_sym; exact D).
  destruct (fsub_ok 1024 0 _ _ Fx Fy ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as [F V]; [unfold bnd; change (bpow radix2 0) with 1; lra|].
  destruct (fsub_ok 1024 0 _ _ Fy Fx ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as [G W]; [unfold bnd; change (bpow radix2 0) with 1; lra|].
  apply Rabs_le_inv in D. rewrite V,W.
  repeat split; try assumption.
  all: apply round_generic; [exact _|apply sterbenz; [exact _|exact _|apply B_fmt|apply B_fmt|lra]].
Qed.

Lemma qscaled_exact a b k : finite a -> finite b ->
  B b = bpow radix2 k -> (-4 <= k <= 7)%Z ->
  Rabs (B a * B b) <= 1 ->
  (B a * B b = 0 \/ bpow radix2 (-49) <= Rabs (B a * B b)) ->
  finite (fmul a b) /\ B (fmul a b) = B a*B b.
Proof.
  intros Fa Fb E K U L.
  destruct (qmul_ok _ _ Fa Fb ltac:(lra)) as [F V]. split; [exact F|].
  rewrite V. apply round_generic; [exact _|].
  destruct L as [Z|G]; [rewrite Z; apply generic_format_0|].
  rewrite E in G |- *. apply (scaled_fmt_grid _ (-108) k (B_fmt a)); [|lia].
  apply (grid_fmt_bound (FLT_exp emin prec) (-56)); [unfold FLT_exp,prec; lia|apply B_fmt|].
  right. rewrite Rabs_mult,(Rabs_pos_eq (bpow radix2 k)) in G by apply bpow_ge_0.
  apply Rmult_le_reg_r with (bpow radix2 k); [apply bpow_gt_0|].
  rewrite <- bpow_plus. apply Rle_trans with (bpow radix2 (-49)); [apply bpow_le; lia|exact G].
Qed.

Theorem quantile_reduction_ok i y :
  (i < 159)%nat -> finite y -> (qstart i <= bits_of_b64 y < qstop i)%Z ->
  finite (qt i y) /\ Rabs (B (qt i y)) <= 1 /\
  (B (qt i y) = 0 \/ bpow radix2 (-49) <= Rabs (B (qt i y))) /\
  B y = (if qtail i then qm i + qh i*B (qt i y) else qm i - qh i*B (qt i y)) /\
  (qmedian i = true -> 0 < B (qt i y)).
Proof.
  intros I Fy W. destruct (quantile_index_ok i y I W)
    as [Fm [Vm [Fs [Vs [K [P [H [[L U] [[Y Z] _]]]]]]]]].
  assert (Q : 0 < B (qscale_word i)) by (rewrite Vs; apply bpow_gt_0).
  assert (A : Rabs (B (qmid i)-B y) <= qh i)
    by (apply Rabs_le; destruct (qmedian i); lra).
  destruct (qsub_exact _ _ _ Fm Fy H ltac:(lra) ltac:(lra) A) as [F [V [G R]]].
  set (z := if qtail i then fsub y (qmid i) else fsub (qmid i) y).
  assert (Fz : finite z) by (unfold z; destruct (qtail i); assumption).
  assert (E : Rabs (B z*B (qscale_word i)) =
              Rabs (B (qmid i)-B y)*B (qscale_word i)).
  { rewrite Rabs_mult, (Rabs_pos_eq (B (qscale_word i))) by lra.
    unfold z. destruct (qtail i); [rewrite R,Rabs_minus_sym|rewrite V]; reflexivity. }
  assert (D : Rabs (B z * B (qscale_word i)) <= 1) by (rewrite E; nra).
  assert (Dg : B z*B (qscale_word i)=0 \/
    bpow radix2 (-49) <= Rabs (B z*B (qscale_word i))).
  { destruct (Rtotal_order (B (qmid i)) (B y)) as [Lt|[Eq|Gt]].
    - right. rewrite E, Rabs_left by lra.
      pose proof (quantile_gap _ _ (B_fmt (qmid i)) (B_fmt y) ltac:(lra) Lt) as J.
      change (bpow radix2 (-49)) with (/562949953421312). unfold qu in J.
      apply Rmult_le_reg_r with (qh i); [lra|]. rewrite Rmult_assoc,Rmult_comm with
        (r1:=B (qscale_word i)),P. lra.
    - left. unfold z. destruct (qtail i); [rewrite R|rewrite V]; rewrite Eq; ring.
    - right. rewrite E, Rabs_pos_eq by lra.
      pose proof (quantile_gap _ _ (B_fmt y) (B_fmt (qmid i)) ltac:(lra) Gt) as J.
      change (bpow radix2 (-49)) with (/562949953421312). unfold qu in J.
      apply Rmult_le_reg_r with (qh i); [lra|]. rewrite Rmult_assoc,Rmult_comm with
        (r1:=B (qscale_word i)),P. lra. }
  destruct (qscaled_exact _ _ _ Fz Fs Vs K D Dg) as [Ft T].
  unfold qt. fold z. rewrite T. split; [exact Ft|]. split; [exact D|]. split; [exact Dg|].
  split.
  - rewrite Rmult_comm with (r1:=B z), <- Rmult_assoc, P.
    unfold z. destruct (qtail i); [rewrite R|rewrite V]; lra.
  - intro M. rewrite M in Z. unfold z.
    assert (C : qtail i = false) by (apply Nat.eqb_eq in M; subst; reflexivity).
    rewrite C,V. apply Rmult_lt_0_compat; lra.
Qed.
