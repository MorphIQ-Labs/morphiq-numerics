(** Independent projection checker. Split E(x) into A(x^2)+x B(x^2),
    and recenter each polynomial at 1/2. Unlike the generator this
    argument needs neither Chebyshev coefficients nor trigonometry. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Coquelicot Require Import Coquelicot.
From Flocq Require Import Core.
From Binary64 Require Import IEEE64.
Require Import QuantilePolynomial QuantileCells QuantileBounds QuantileIEEE QuantileRounding.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint zpeo (a : list Z) : list Z * list Z :=
  match a with
  | [] => ([],[])
  | h::t => let '(e,o) := zpeo t in (h::o,e)
  end.

Fixpoint zpshift n a :=
  match n,a with
  | S k,h::t => let p := zpshift k t in
    zpadd [2^Z.of_nat n*h] (zpadd p (0::p))
  | _,_ => []
  end.
Definition zpscore a :=
  let '(e,o) := zpeo a in
  zpnorm (zpshift 10 e) + zpnorm (zpshift 10 o).
Definition qpwords (fast : bool) c :=
  ((qz c 0%nat + if fast then 0 else qz c 12%nat) ::
   (qz c 1%nat + if fast then 0 else qz c 13%nat) ::
   map (qz c) (seq 2 10)).
Definition qdiff a c fast := zpadd a (zpscale (-1) (qpwords fast c)).
Definition qprojection a c med fast :=
  let p := qdiff a c fast in
  Nat.leb (length p) 20 && (if med : bool then hd 0 p =? 0 else true) &&
  (1000*2^53*zpscore (if med then tl p else p) <=?
    (if fast then 9 else 1)*1024*qbase c med).

Open Scope R_scope.

Lemma zpeo_eval a x :
  let '(e,o) := zpeo a in
  zpeval a x = zpeval e (x*x)+x*zpeval o (x*x) /\
  (2*length e <= S (length a))%nat /\ (2*length o <= length a)%nat.
Proof.
  induction a as [|h t IH]; cbn [zpeo zpeval length]; [split; [ring|lia]|].
  destruct (zpeo t) as [e o]. cbn [zpeval length]. destruct IH as [I L].
  rewrite I. split; [ring|lia].
Qed.
Lemma zpshift_eval n a x : (length a <= n)%nat ->
  zpeval (zpshift n a) (2*x-1) = 2^n*zpeval a x.
Proof.
  revert a. induction n as [|n IH]; intros [|h t] L; cbn [length] in L; try lia;
    cbn [zpshift zpeval]; try ring.
  rewrite !zpadd_eval. cbn [zpeval]. rewrite mult_IZR, IH by lia.
  rewrite <- pow_IZR. cbn [pow]. ring.
Qed.

Lemma zpunit a x : Rabs x <= 1 -> Rabs (zpeval a x) <= IZR (zpnorm a).
Proof.
  intro X. induction a as [|h t IH]; cbn [zpeval zpnorm].
  - rewrite Rabs_R0. lra.
  - rewrite plus_IZR, abs_IZR. eapply Rle_trans; [apply Rabs_triang|].
    rewrite Rabs_mult. pose proof (Rabs_pos (zpeval t x)). nra.
Qed.

Lemma zpscore_ok a x : (length a <= 20)%nat -> Rabs x <= 1 ->
  1024*Rabs (zpeval a x) <= IZR (zpscore a).
Proof.
  intros L X. pose proof (zpeo_eval a x) as E.
  unfold zpscore. destruct (zpeo a) as [e o]. destruct E as [E [Le Lo]].
  assert (Y : Rabs (2*(x*x)-1) <= 1) by (apply Rabs_le_inv in X; apply Rabs_le; nra).
  pose proof (zpunit (zpshift 10 e) _ Y) as A.
  pose proof (zpunit (zpshift 10 o) _ Y) as B.
  rewrite zpshift_eval, Rabs_mult, Rabs_pos_eq in A,B by (try lia; lra).
  rewrite E, plus_IZR.
  pose proof (Rabs_triang (zpeval e (x*x)) (x*zpeval o (x*x))) as T.
  rewrite Rabs_mult in T. pose proof (Rabs_pos (zpeval o (x*x))). nra.
Qed.

Lemma qpwords_ok fast c med tail t : qtest c med tail = true ->
  qP (qpwords fast c) t = qideal fast c t 0.
Proof.
  unfold qtest. cbn zeta. rewrite !andb_true_iff, !forallb_forall.
  intros [[[[[[[[[[[[F _] _] _] _] _] _] _] _] _] _] _] _].
  assert (V : forall i, (i < 14)%nat -> B (qc c i) = qreal (qz c i)).
  { intros i I. apply qdecode_ok. apply F. apply in_seq. lia. }
  unfold qP, qpwords, qideal, qpoly. cbn [seq map zpeval Nat.add].
  repeat rewrite V by lia.
  destruct fast; rewrite !plus_IZR; unfold qreal,Rdiv; ring.
Qed.

Lemma qdiff_ok fast a c med tail t : qtest c med tail = true ->
  qP (qdiff a c fast) t = qP a t - qideal fast c t 0.
Proof.
  intro T. rewrite <- (qpwords_ok _ _ _ _ _ T).
  unfold qP, qdiff. rewrite zpadd_eval, zpscale_eval. unfold Rdiv. ring.
Qed.

Definition qprojected (fast : bool) := if fast then 9/10 else 1/10.

Theorem quantile_projection_ok a c med tail fast t :
  qtest c med tail = true -> qprojection a c med fast = true ->
  Rabs (B t) <= 1 ->
  Rabs (qP a (B t) - qideal fast c (B t) 0) <=
    qprojected fast * qu * (qd med t*qL c med).
Proof.
  intros T. unfold qprojection. cbn zeta. rewrite !andb_true_iff, Nat.leb_le, Z.leb_le.
  intros [[L Z] E] X. rewrite <- (qdiff_ok _ _ _ _ _ _ T).
  apply IZR_le in E. rewrite !mult_IZR in E.
  change (IZR (2^53)) with 9007199254740992 in E.
  set (p := qdiff a c fast) in *.
  assert (U : 1024*Rabs (zpeval p (B t)) <= qd med t *
      IZR (zpscore (if med then tl p else p))).
  { unfold qd. destruct med.
    - assert (Y : zpeval p (B t) = B t*zpeval (tl p) (B t)).
      { destruct p as [|h u]; cbn [hd tl zpeval] in *; [ring|].
        apply Z.eqb_eq in Z. subst h. ring. }
      rewrite Y,Rabs_mult. pose proof (zpscore_ok (tl p) _ ltac:(destruct p; cbn in L |- *; lia) X).
      pose proof (Rabs_pos (B t)). nra.
    - rewrite Rmult_1_l. apply zpscore_ok; assumption. }
  assert (D : 0 <= qd med t) by (unfold qd; destruct med; [apply Rabs_pos|lra]).
  apply Rmult_le_compat_l with (r:=qd med t) in E; [|exact D].
  unfold qP,qL,qreal,qu,qprojected.
  pose proof qden_pos as Q. rewrite Rabs_div, (Rabs_pos_eq (IZR qden)) by lra.
  apply Rmult_le_reg_r with (IZR qden); [exact Q|].
  field_simplify; try lra. destruct fast; lra.
Qed.
