(** Lift the table checker to the hypotheses of the IEEE tree. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core.
From Binary64 Require Import IEEE64 Binary64Add.
Require Import Quantile QuantileIEEE QuantileBounds QuantileRounding.
Open Scope R_scope.

Lemma qden_pos : 0 < IZR qden.
Proof. apply IZR_lt. unfold qden. lia. Qed.
Lemma qreal_le a b : (a <=? b)%Z = true -> qreal a <= qreal b.
Proof.
  intros H. apply Z.leb_le in H. unfold qreal, Rdiv.
  apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat, qden_pos|now apply IZR_le].
Qed.
Lemma qreal_mul a b : qreal (a*b) = IZR a*qreal b.
Proof. unfold qreal. rewrite mult_IZR. unfold Rdiv. ring. Qed.
Lemma qreal_add a b : qreal (a+b) = qreal a+qreal b.
Proof. unfold qreal. rewrite plus_IZR. unfold Rdiv. ring. Qed.
Lemma qreal_abs a : qreal (Z.abs a) = Rabs (qreal a).
Proof.
  unfold qreal, Rdiv. rewrite Rabs_mult, abs_IZR.
  rewrite (Rabs_pos_eq (/IZR qden)) by (apply Rlt_le, Rinv_0_lt_compat, qden_pos).
  reflexivity.
Qed.
Lemma qreal_den : qreal qden = 1.
Proof. unfold qreal. field. pose proof qden_pos. lra. Qed.
Lemma qreal_zero : qreal 0 = 0.
Proof. unfold qreal, Rdiv. ring. Qed.

Definition qL c med := qreal (qbase c med)/100.
Definition qd (med : bool) t := if med then Rabs (B t) else 1.
Definition qcost (tail : bool) := IZR (qlead tail)/100.

Ltac qlift H := apply qreal_le in H;
  repeat first [rewrite qreal_mul in H | rewrite qreal_abs in H |
                rewrite qreal_add in H | rewrite qreal_den in H].

Lemma quantile_coeff_ok c med tail : qtest c med tail = true ->
  let L := qL c med in let a := qc c 0%nat in let b := qc c 1%nat in
  /16 <= L <= 64 /\ qcoeff c L /\
  finite a /\ finite b /\ finite (qc c 12%nat) /\ finite (qc c 13%nat) /\
  Rabs (B a) <= 64 /\ /64 <= B b <= 1 /\
  Rabs (B a) <= 2*L /\ B b <= 2*L /\ Rabs (B a)+2*B b <= qcost tail*L /\
  (med = true -> B a = 0 /\ B (qc c 12%nat) = 0) /\
  qsmall L (B (qc c 12%nat)) /\ qsmall L (B (qc c 13%nat)).
Proof.
  unfold qtest. cbn zeta. rewrite !andb_true_iff, !forallb_forall.
  intros [[[[[[[[[[[[F Lo] Hi] A] B1] B2] Am] Bm] T] Z] X] Y] C].
  assert (V : forall i, (i < 14)%nat -> finite (qc c i) /\ B (qc c i) = qreal (qz c i)).
  { intros i I. apply qdecode_ok. apply F. apply in_seq. lia. }
  destruct (V 0%nat ltac:(lia)) as [Fa Va].
  destruct (V 1%nat ltac:(lia)) as [Fb Vb].
  destruct (V 12%nat ltac:(lia)) as [Fx Vx].
  destruct (V 13%nat ltac:(lia)) as [Fy Vy].
  cbn zeta. unfold qL, qsmall, qcost. rewrite Va,Vb,Vx,Vy.
  qlift Lo. qlift Hi. qlift A. qlift B1. qlift B2.
  qlift Am. qlift Bm. qlift T. qlift X. qlift Y.
  split; [lra|]. split.
  - intros i I. specialize (C i ltac:(apply in_seq; lia)).
    destruct (V i ltac:(lia)) as [Fi Vi]. split; [exact Fi|].
    rewrite Vi. destruct (Nat.ltb i 4); qlift C; lra.
  - repeat split; try assumption; try lra; rewrite H, andb_true_iff in Z;
      destruct Z as [Z0 Z1]; apply Z.eqb_eq in Z0,Z1; rewrite ?Z0, ?Z1; apply qreal_zero.
Qed.

Definition qcoordinate med t l :=
  finite t /\ Rabs (B t) <= 1 /\
  (B t = 0 \/ bpow radix2 (-49) <= Rabs (B t)) /\
  finite l /\ Rabs (B l) <= /1000000000000 /\
  (med = true -> B t <> 0 /\ B l = 0).

Theorem quantile_input_ok c med tail t l :
  qtest c med tail = true -> qcoordinate med t l ->
  let L := qL c med in let d := qd med t in
  exists M N, qinput c t L d M N /\ qcomp c t l (d*L) /\ M+2*N <= qcost tail.
Proof.
  intros H [Ft [T [G [Fl [W J]]]]] L d.
  pose proof (quantile_coeff_ok _ _ _ H) as K. cbn zeta in K. fold L in K.
  destruct K as [U [C [Fa [Fb [Fx [Fy [A [P [Am [Bm [Cost [Z [X Y]]]]]]]]]]]]].
  assert (D : /562949953421312 <= d <= 1 /\ Rabs (B t) <= d).
  { subst d. unfold qd. destruct med; [|lra]. specialize (J eq_refl).
    change (bpow radix2 (-49)) with (/562949953421312) in G. destruct G; tauto || lra. }
  assert (SL : qscale L) by (unfold qscale; lra).
  assert (Sd : qscale d) by (unfold qscale; lra).
  assert (S : qscale (d*L)) by (unfold qscale; nra).
  set (a := qc c 0%nat) in *. set (b := qc c 1%nat) in *.
  set (M := Rabs (B a)/L). set (N := B b/L).
  assert (EL : M*L = Rabs (B a)) by (unfold M; field; lra).
  assert (EN : N*L = B b) by (unfold N; field; lra).
  assert (MA : 0 <= M <= 2) by (pose proof (Rabs_pos (B a)); nra).
  assert (NB : 0 <= N <= 2) by nra.
  assert (V : Rabs (B a) <= M*(d*L)).
  { rewrite Rmult_comm, Rmult_assoc, Rmult_comm with (r1:=L), EL.
    subst d. unfold qd. destruct med; [|lra].
    rewrite (proj1 (Z eq_refl)), Rabs_R0. lra. }
  assert (R : Rabs (B t*B b) <= N*(d*L)).
  { rewrite Rabs_mult, (Rabs_pos_eq (B b)) by lra. nra. }
  assert (Cx : qsmall (d*L) (B (qc c 12%nat))).
  { unfold qsmall in *. subst d. unfold qd. destruct med; [|lra].
    rewrite (proj2 (Z eq_refl)), Rabs_R0. unfold qscale, qd in S. cbn beta iota in S. lra. }
  assert (Cy : qsmall (d*L) (B t*B (qc c 13%nat))).
  { unfold qsmall in *. rewrite Rabs_mult.
    apply Rle_trans with (d*(L/100000000)); [|lra].
    apply Rmult_le_compat; auto using Rabs_pos; lra. }
  assert (Cl : qsmall (d*L) (B l*B b)).
  { unfold qsmall. rewrite Rabs_mult, (Rabs_pos_eq (B b)) by lra.
    subst d. unfold qd. destruct med.
    - rewrite (proj2 (J eq_refl)), Rabs_R0. unfold qscale, qd in S. cbn beta iota in S. lra.
    - pose proof (Rabs_pos (B l)). nra. }
  exists M, N. split; [unfold qinput; tauto|].
  split; [unfold qcomp; cbn zeta; fold a b; tauto|]. nra.
Qed.

Definition qweight i t := qd (qmedian i) t * qL (qrow i) (qmedian i).
Definition qbudget (fast tail : bool) :=
  if fast then (if tail then 24/10 else 14/10) else 4/10.
Definition qsteps (fast : bool) root z :=
  if fast then forall a b c d, fmtF a -> fmtF b -> fmtF c -> fmtF d ->
    a < b -> b < c -> c < d ->
    ~ ((rndF root < a /\ d < z) \/ (z < a /\ d < rndF root))
  else forall a, fmtF a -> ~ (rndF root < a < z \/ z < a < rndF root).

Theorem quantile_cell_steps i fast t l root :
  (i < 159)%nat -> qcoordinate (qmedian i) t l ->
  99/100*qweight i t <= root ->
  Rabs (qideal fast (qrow i) (B t) (B l) - root) <=
    qbudget fast (qtail i)*qu*qweight i t ->
  finite (quantile_eval fast (qrow i) t l) /\
  qsteps fast root (B (quantile_eval fast (qrow i) t l)).
Proof.
  intros I X G D.
  destruct (quantile_input_ok _ _ _ _ _ (quantile_table_check i I) X)
    as [M [N [Input [Comp Cost]]]].
  assert (S : qscale (qweight i t)) by exact (proj1 (proj2 (proj2 Input))).
  unfold qscale in S. assert (P : 0 < root) by lra.
  destruct fast.
  - destruct (quantile_fast_eval _ _ l _ _ _ _ Input) as [v [F [E V]]].
    split; [exact F|]. rewrite E. refine (quantile_fast_steps root v P _).
    fold (qweight i t) in V. apply Rabs_le_inv in V,D. apply Rabs_le.
    assert (C : (M+2*N)*qweight i t <= qcost (qtail i)*qweight i t)
      by (apply Rmult_le_compat_r; lra).
    unfold qu, qcost, qbudget, qlead in *.
    destruct (qtail i); cbn iota in C,D; lra.
  - destruct (quantile_strong_eval _ _ _ _ _ _ _ Input Comp) as [v [F [E V]]].
    split; [exact F|]. rewrite E. refine (quantile_strong_steps root v P _).
    fold (qweight i t) in V. apply Rabs_le_inv in V,D. apply Rabs_le.
    unfold qu, qbudget in *. lra.
Qed.
