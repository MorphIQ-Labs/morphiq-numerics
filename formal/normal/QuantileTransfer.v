(** Complete residual-to-root transfer for a row of the actual table. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Coquelicot Require Import Coquelicot.
From Flocq Require Import Core.
From Binary64 Require Import IEEE64.
Require Import QuantileAnalytic QuantilePolynomial QuantileReplay QuantileShape
  QuantileBounds QuantileAnchors QuantileCells QuantileRange QuantileRounding
  QuantileProjection QuantileIEEE NormalTailAnalytic.
Require Import QuantileGeometry.
Open Scope R_scope.

Lemma qgeometry_ok i : (i < 159)%nat ->
  0 < qh i /\
  if qtail i then qreal (qb i) = qh i /\ 1 <= qL (qrow i) (qmedian i) /\ qmedian i = false
  else qreal (qb i) = 0 /\ qh i <= 1/32.
Proof.
  intro I. pose proof (qgeometry_check i I) as H. unfold qgeometry in H.
  rewrite andb_true_iff, Z.ltb_lt in H. destruct H as [P H].
  apply IZR_lt in P. unfold qh. split; [lra|].
  destruct (qtail i).
  - rewrite !andb_true_iff, Z.eqb_eq, negb_true_iff in H.
    destruct H as [[B L] M]. split.
    + apply (f_equal IZR) in B. rewrite !mult_IZR in B.
      unfold qreal. pose proof qden_pos.
      apply Rmult_eq_reg_r with (IZR qden); [field_simplify; lra|lra].
    + unfold qL. apply qreal_le in L. rewrite qreal_mul, qreal_den in L. split; [lra|exact M].
  - rewrite andb_true_iff, Z.eqb_eq, Z.leb_le in H.
    destruct H as [B L]. apply IZR_le in L. rewrite B,qreal_zero. split; lra.
Qed.

Lemma qshape_ok i : (i < 159)%nat ->
  qshape (qwitness i) (qrow i) (qmedian i) (qtail i) (qfactor i) = true.
Proof.
  intro I. pose proof (quantile_shape_check i I) as D.
  unfold qproof in D. cbn zeta in D. apply andb_true_iff in D. exact (proj2 D).
Qed.

Lemma qproject_ok i fast t : (i < 159)%nat -> Rabs (B t) <= 1 ->
  Rabs (qP (qwitness i) (B t)-qideal fast (qrow i) (B t) 0) <=
    qprojected fast*qu*qweight i t.
Proof.
  intros I T. apply (quantile_projection_ok _ _ _ _ _ _ (quantile_table_check i I)); [|exact T].
  pose proof (quantile_shape_check i I) as D.
  unfold qproof in D. cbn zeta in D. rewrite !andb_true_iff in D.
  destruct fast; [exact (proj1 (proj1 D))|exact (proj2 (proj1 D))].
Qed.

Lemma quantile_center_transfer_ok i t root :
  (i < 159)%nat -> qanchor i -> qtail i = false ->
  Rabs (B t) <= 1 -> (qmedian i = true -> 0 <= B t) ->
  Rabs root <= 6/5 -> normal_tail root = qm i - qh i*B t ->
  qweight i t <= qP (qwitness i) (B t) /\
  Rabs (qP (qwitness i) (B t)-root) <= qu/100*qweight i t.
Proof.
  intros I A C T Med R Q.
  pose proof (qgeometry_ok _ I) as [H G]. rewrite C in G. destruct G as [Z U].
  pose proof (qshape_ok _ I) as S. rewrite C in S.
  pose proof (qshape_center _ _ _ _ _ S T) as P.
  split; [apply (qshape_floor _ _ _ _ _ (B t) S ltac:(unfold zr; lra) Med)|].
  unfold qanchor in A. rewrite C in A. cbn zeta in A.
  destruct A as [Ratio Anchor]. rewrite Rmult_1_r in Ratio.
  pose proof (quantile_witness_residual i (fun _ => qh i) I) as D.
  rewrite C,Z in D. specialize (D ltac:(intros; split; [replace (-0*qh i) with 0 by ring;
    apply derivable_pt_lim_const |exact H])).
  pose proof (quantile_center_error _ _ _ _ _ _ _ _ H
    (Rabs_le_inv _ _ T) R P Q Anchor Ratio D) as E.
  pose proof (proj1 (quantile_coeff_ok _ _ _ (quantile_table_check i I))) as L.
  unfold qu, qweight, qd. pose proof (Rabs_pos (B t)).
  destruct (qmedian i); nra.
Qed.

Lemma quantile_tail_transfer_ok i x root :
  (i < 159)%nat -> qanchor i -> qtail i = true ->
  Rabs x <= qradius true -> 1 <= root ->
  normal_tail root = quantile_log_cell (qm i) (qh i) x ->
  qL (qrow i) (qmedian i) <= qP (qwitness i) x /\
  Rabs (qP (qwitness i) x-root) <= qu/100*qL (qrow i) (qmedian i).
Proof.
  intros I A C T R Q.
  pose proof (qgeometry_ok _ I) as [H G]. rewrite C in G. destruct G as [Z [L M]].
  pose proof (qshape_floor _ _ _ _ _ x (qshape_ok i I)
    ltac:(unfold zr,qradius in *; lra) ltac:(congruence)) as P.
  rewrite M, Rmult_1_l in P. rewrite M in L |- *. split; [exact P|].
  unfold qanchor in A. rewrite C in A. cbn zeta in A. destruct A as [Ratio Anchor].
  set (W := fun y => qh i * quantile_log_cell (qm i) (qh i) y).
  pose proof (quantile_witness_residual i W I) as D. rewrite C,Z in D.
  assert (Wok : forall y, derivable_pt_lim W y (-qh i * W y) /\ 0 < W y).
  { intros y. unfold W,quantile_log_cell. split.
    - apply is_derive_Reals. auto_derive; [exact Logic.I|unfold Rminus; ring].
    - apply Rmult_lt_0_compat; [exact H|apply exp_pos]. }
  specialize (D Wok).
  assert (V : Rabs (quantile_ratio (qP (qwitness i)) (qP (zpder (qwitness i))) W 0 - 1)
    <= /2^100).
  { unfold quantile_ratio, W, quantile_log_cell. rewrite Rmult_0_r,Rminus_0_r. exact Ratio. }
  pose proof (quantile_tail_error (qP (qwitness i)) _ _ (qm i) (qh i) (qradius true) x root ltac:(unfold qradius; lra)
    (Rabs_le_inv _ _ T) R ltac:(lra) Q Anchor V D) as E.
  unfold qu. lra.
Qed.
