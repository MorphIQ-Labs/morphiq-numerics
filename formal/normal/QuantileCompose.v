(** Composition at the high and exact coordinates. The strong expansion
    restores c1*l. Only P'-c1 is charged over the full coordinate shift. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core.
From Binary64 Require Import IEEE64.
Require Import Quantile QuantileAnalytic QuantilePolynomial QuantileReplay QuantileShape
  QuantileBounds QuantileAnchors QuantileCells QuantileRange QuantileRounding
  QuantileProjection QuantileIEEE QuantileTransfer NormalTailAnalytic.
Open Scope R_scope.

Definition qshift (fast : bool) i t l x :=
  Rabs (x-B t) <= 130*qu /\
  if fast then Rabs (x-B t) <= IZR (qfactor i)*qu
  else Rabs (x-B t-B l) <= qu/16.

Lemma qslope_gap a c med k x y :
  qtest c med true = true -> qshape a c med true k = true ->
  Rabs x <= zr -> Rabs y <= zr ->
  let b := B (qc c 1%nat) in
  Rabs (qP a x - qP a y - (x-y)*b) <= Rabs (x-y)*(qL c med/1000).
Proof.
  intros F S X Y b. apply Rabs_le_inv in X,Y.
  set (f := fun z => qP a z - z*b).
  assert (D : forall z, derivable_pt_lim f z (qP (zpder a) z-b)).
  { intro z. unfold f. apply derivable_pt_lim_minus; [apply qP_der|].
    eapply derivable_pt_lim_ext with (f:=fun u => b*u); [intro u; ring|].
    pose proof (derivable_pt_lim_scal id b _ _ (derivable_pt_lim_id z)) as T.
    rewrite Rmult_1_r in T. exact T. }
  assert (H : forall u v, -zr <= u <= v -> v <= zr ->
    Rabs (f v-f u) <= Rabs (v-u)*(qL c med/1000)).
  { intros u v [L [Lt|Eq]] U.
    - destruct (MVT_cor2 f _ u v Lt (fun z _ => D z)) as [z [E Z]].
      rewrite E,Rabs_mult,Rmult_comm. apply Rmult_le_compat_l; [apply Rabs_pos|].
      exact (proj2 (qshape_slope a c med k z F S ltac:(apply Rabs_le; lra))).
    - rewrite Eq,!Rminus_diag_eq, Rabs_R0; lra. }
  replace (qP a x-qP a y-(x-y)*b) with (f x-f y) by (unfold f; ring).
  destruct (Rle_dec y x); [apply H; lra|].
  rewrite (Rabs_minus_sym (f x)), (Rabs_minus_sym x). apply H; lra.
Qed.

Lemma quantile_log_shift i fast t l x :
  (i < 159)%nat -> qtail i = true ->
  Rabs (B t) <= 1 -> Rabs x <= qradius true -> qshift fast i t l x ->
  Rabs (qP (qwitness i) x - qideal fast (qrow i) (B t) (B l)) <=
    (qbudget fast true-1/100)*qu*qweight i t.
Proof.
  intros I C T X [D Low].
  pose proof (quantile_table_check i I) as F. rewrite C in F.
  pose proof (qshape_ok i I) as S. rewrite C in S.
  pose proof (qproject_ok i fast t I T) as E.
  pose proof (proj2 (qgeometry_ok i I)) as G. rewrite C in G.
  destruct G as [_ [Pos M]].
  assert (W : qweight i t = qL (qrow i) (qmedian i))
    by (unfold qweight,qd; rewrite M; ring).
  pose proof (qslope_gap _ _ _ _ x (B t) F S ltac:(unfold qradius in X; unfold zr; lra)
    ltac:(unfold zr; lra)) as Gap. cbn zeta in Gap.
  pose proof (proj1 (qshape_slope _ _ _ _ x F S ltac:(unfold zr; unfold qradius in X; lra))) as K.
  pose proof (quantile_coeff_ok _ _ _ F) as Bnd. cbn zeta in Bnd.
  destruct Bnd as [_ [_ [_ [_ [_ [_ [_ [P [_ [N _]]]]]]]]]].
  set (b := B (qc (qrow i) 1%nat)) in *.
  set (L := qL (qrow i) (qmedian i)) in *.
  rewrite W in E |- *.
  assert (G : Rabs (x-B t)*(L/1000) <= 13/100*qu*L) by (unfold qu in *; nra).
  assert (A : qideal fast (qrow i) (B t) (B l) =
     qideal fast (qrow i) (B t) 0 + (if fast then 0 else B l*b)).
  { unfold b. generalize (qrow i). intro c. unfold qideal. destruct fast; ring. }
  rewrite A. apply Rabs_le_inv in Gap,E. apply Rabs_le.
  destruct fast; unfold qbudget,qprojected,qu in *; apply Rabs_le_inv in Low.
  - assert (U : -(125/100)*(/9007199254740992)*L <= (x-B t)*b <=
      125/100*(/9007199254740992)*L) by nra. lra.
  - assert (U : -(/9007199254740992)/8*L <= (x-B t-B l)*b <=
      (/9007199254740992)/8*L) by nra. lra.
Qed.

Theorem quantile_log_steps i fast t l x root :
  (i < 159)%nat -> qanchor i -> qtail i = true ->
  qcoordinate (qmedian i) t l -> Rabs x <= qradius true -> qshift fast i t l x ->
  1 <= root -> normal_tail root = quantile_log_cell (qm i) (qh i) x ->
  finite (quantile_eval fast (qrow i) t l) /\
  qsteps fast root (B (quantile_eval fast (qrow i) t l)).
Proof.
  intros I A C V X D R Q.
  destruct (quantile_tail_transfer_ok i x root I A C X R Q) as [L U].
  pose proof (quantile_log_shift i fast t l x I C (proj1 (proj2 V)) X D) as E.
  pose proof (proj2 (qgeometry_ok i I)) as G. rewrite C in G.
  destruct G as [_ [P M]].
  assert (W : qweight i t = qL (qrow i) (qmedian i))
    by (unfold qweight,qd; rewrite M; ring).
  apply Rabs_le_inv in U,E. apply quantile_cell_steps; try assumption.
  - rewrite W. unfold qu in *. lra.
  - rewrite C,W. rewrite W in E. apply Rabs_le. lra.
Qed.

Theorem quantile_direct_steps i fast t l root :
  (i < 159)%nat -> qanchor i -> qtail i = false ->
  qcoordinate (qmedian i) t l -> B l = 0 -> (qmedian i = true -> 0 <= B t) ->
  Rabs root <= 6/5 -> normal_tail root = qm i - qh i*B t ->
  finite (quantile_eval fast (qrow i) t l) /\
  qsteps fast root (B (quantile_eval fast (qrow i) t l)).
Proof.
  intros I A C V Z M R Q.
  pose proof (proj1 (proj2 V)) as T.
  destruct (quantile_center_transfer_ok i t root I A C T M R Q) as [L U].
  pose proof (qproject_ok i fast t I T) as E.
  pose proof (Rabs_pos (qP (qwitness i) (B t)-root)).
  apply Rabs_le_inv in U,E. apply quantile_cell_steps; try assumption.
  - unfold qu in *. lra.
  - rewrite C,Z. apply Rabs_le. destruct fast; unfold qprojected,qbudget,qu in *; lra.
Qed.
