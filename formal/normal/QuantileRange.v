(** Bounds on the unprojected polynomial and the variation remaining
    after the low-word correction. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core.
From Interval Require Import Tactic.
From Binary64 Require Import IEEE64.
Require Import QuantilePolynomial QuantileProjection QuantileCells QuantileBounds
  QuantileIEEE QuantileRounding QuantileShape.
Import ListNotations.
Open Scope R_scope.

Lemma zptight a x : (length a <= 20)%nat -> Rabs x <= zr ->
  1000*Rabs (zpeval a x) <= 1001*IZR (zpnorm a).
Proof.
  intros L X. pose proof (zpabs a x X) as H.
  assert (P : 0 <= IZR (zpnorm a)).
  { apply IZR_le. clear. induction a; cbn [zpnorm]; lia. }
  assert (U : zr^length a <= zr^20).
  { clear -L. induction L; [lra|]. cbn [pow].
    assert (0<=zr^m) by (apply pow_le; unfold zr; lra). unfold zr in *. lra. }
  assert (V : zr^20 <= 1001/1000) by (unfold zr; interval).
  nra.
Qed.

Lemma qfloor a b x : (length a <= 20)%nat -> Rabs x <= zr ->
  (10*b + 1001*zpnorm (tl a) <=? 1000*hd 0 a)%Z = true ->
  qreal b/100 <= qP a x.
Proof.
  intros L X H. apply Z.leb_le, IZR_le in H. rewrite plus_IZR, !mult_IZR in H.
  unfold qP, qreal. pose proof qden_pos as Q.
  apply Rmult_le_reg_r with (IZR qden); [exact Q|]. field_simplify; try lra.
  destruct a as [|h t].
  - cbn [hd tl zpnorm zpeval] in *. lra.
  - pose proof (zptight (0%Z::t) x L X) as B.
    cbn [zpeval zpnorm] in B. rewrite Z.abs_0, Z.add_0_l in B.
    cbn [hd tl zpeval] in *. pose proof (Rle_abs (-(0+x*zpeval t x))) as Y. rewrite Rabs_Ropp in Y. lra.
Qed.

Lemma qshape_floor a c med tail k x :
  qshape a c med tail k = true -> Rabs x <= zr ->
  (med = true -> 0 <= x) ->
  (if med then Rabs x else 1)*qL c med <= qP a x.
Proof.
  unfold qshape. cbn zeta. rewrite !andb_true_iff,Nat.leb_le.
  intros [[[L Z] D] _] X P. unfold qL. destruct med.
  - specialize (P eq_refl). rewrite Rabs_pos_eq by lra.
    replace (qP a x) with (x*qP (tl a) x).
    + apply Rmult_le_compat_l; [exact P|].
      apply qfloor; try assumption. destruct a; cbn [length tl] in *; lia.
    + unfold qP. destruct a as [|h t]; cbn [hd tl zpeval] in *; unfold Rdiv; [ring|].
      apply Z.eqb_eq in Z. subst h. ring.
  - rewrite Rmult_1_l. apply qfloor; assumption.
Qed.

Lemma qshape_center a c med k x :
  qshape a c med false k = true -> Rabs x <= 1 -> Rabs (qP a x) <= 6/5.
Proof.
  unfold qshape. cbn zeta. rewrite !andb_true_iff, Nat.leb_le.
  intros [[[L _] _] H] X. apply Z.leb_le, IZR_le in H. rewrite !mult_IZR in H.
  pose proof (zptight a x L ltac:(unfold zr; lra)) as T.
  unfold qP,Rdiv. pose proof qden_pos as Q.
  rewrite Rabs_mult,(Rabs_pos_eq (/IZR qden)) by (apply Rlt_le,Rinv_0_lt_compat; lra).
  apply Rmult_le_reg_r with (IZR qden); [exact Q|]. field_simplify; lra.
Qed.

Lemma qshape_slope a c med k x :
  qtest c med true = true -> qshape a c med true k = true -> Rabs x <= zr ->
  IZR k*B (qc c 1%nat) <= 125/100*qL c med /\
  Rabs (qP (zpder a) x-B (qc c 1%nat)) <= qL c med/1000.
Proof.
  intro F. unfold qshape. cbn zeta. rewrite !andb_true_iff, !Nat.leb_le.
  intros [_ [[K L] H]] X.
  assert (V : B (qc c 1%nat) = qreal (qz c 1%nat)).
  { apply qdecode_ok. unfold qtest in F. cbn zeta in F.
    rewrite !andb_true_iff, !forallb_forall in F.
    destruct F as [[[[[[[[[[[[F _] _] _] _] _] _] _] _] _] _] _] _].
    apply F. apply in_seq. lia. }
  rewrite V. unfold qL. split.
  - apply qreal_le in K. rewrite !qreal_mul,mult_IZR in K. lra.
  - apply Z.leb_le, IZR_le in H. rewrite mult_IZR in H.
    pose proof (zptight _ _ L X) as T. rewrite zpadd_eval in T.
    cbn [zpeval] in T. rewrite opp_IZR in T.
    unfold qP,qreal. pose proof qden_pos as Q.
    replace (zpeval (zpder a) x/IZR qden-IZR (qz c 1%nat)/IZR qden)
      with ((zpeval (zpder a) x+(-IZR (qz c 1%nat)+x*0))*/IZR qden) by (unfold Rdiv; ring).
    rewrite Rabs_mult,(Rabs_pos_eq (/IZR qden)) by (apply Rlt_le,Rinv_0_lt_compat; lra).
    apply Rmult_le_reg_r with (IZR qden); [exact Q|]. field_simplify; lra.
Qed.
