(** Forward errors for the shared quantile tree. The scale can include
    |t| at the median. Track both the ideal and computed magnitudes so
    multiplication needs no unaccounted second-order terms. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List.
From Flocq Require Import Core.
From Binary64 Require Import Binary64Add IEEE64 Energy.
Require Import Quantile QuantileRounding.
Open Scope R_scope.

Definition qscale s := /1152921504606846976 <= s <= 64.
Definition qtrack s m e a x :=
  finite a /\ Rabs (B a) <= m*s /\ Rabs x <= m*s /\
  Rabs (B a-x) <= e*qu*s.

Lemma qexact s m a : finite a -> Rabs (B a) <= m*s -> qtrack s m 0 a (B a).
Proof.
  intros F M. repeat split; try assumption.
  rewrite Rminus_diag_eq, Rabs_R0; lra.
Qed.

Lemma qround s m z : qscale s -> Rabs z <= m*s ->
  Rabs (rndF z-z) <= (m+1/1000000)*qu*s.
Proof.
  intros S Z. eapply Rle_trans; [apply rounding_error|].
  change (qu * Rabs z + lambda <= (m+1/1000000)*qu*s).
  assert (L : lambda <= /1393796574908163946345982392040522594123776).
  { change (bpow radix2 (-1075) <= bpow radix2 (-140)).
    apply bpow_le. lia. }
  unfold qscale in S. unfold qu. lra.
Qed.

Lemma qstep s m e M E a x z :
  qscale s -> 0 <= m <= 100 -> (1+qu)*m+qu/1000000 <= M ->
  e+m+1/1000000 <= E ->
  (Rabs z <= 6400 -> finite a /\ B a = rndF z) ->
  Rabs z <= m*s -> Rabs x <= m*s -> Rabs (z-x) <= e*qu*s ->
  qtrack s M E a x.
Proof.
  intros S H I J Op Z X D.
  pose proof (qround s m z S Z) as R.
  unfold qscale in S.
  destruct (Op ltac:(nra)) as [F A].
  unfold qtrack. rewrite A. split; [exact F|].
  assert (U : m*s + (m+1/1000000)*qu*s <= M*s).
  { replace (m*s + (m+1/1000000)*qu*s) with (((1+qu)*m+qu/1000000)*s) by field.
    apply Rmult_le_compat_r; lra. }
  split.
  - pose proof (Rabs_triang (rndF z-z) z) as T.
    replace (rndF z-z+z) with (rndF z) in T by ring. lra.
  - split.
    + unfold qu in *. nra.
    + replace (rndF z-x) with (rndF z-z+(z-x)) by ring.
      eapply Rle_trans; [apply Rabs_triang|].
      apply Rle_trans with ((e+m+1/1000000)*qu*s); [lra|].
      apply Rmult_le_compat_r; [lra|]. apply Rmult_le_compat_r; [unfold qu; lra|exact J].
Qed.

Lemma qadd_ok a b : finite a -> finite b -> Rabs (B a+B b) <= 6400 ->
  finite (fadd a b) /\ B (fadd a b) = rndF (B a+B b).
Proof.
  intros A B' C. apply (fadd_ok 6400 0); try assumption; try lia.
  unfold bnd. change (bpow radix2 0) with 1. lra.
Qed.

Lemma qmul_ok a b : finite a -> finite b -> Rabs (B a*B b) <= 6400 ->
  finite (fmul a b) /\ B (fmul a b) = rndF (B a*B b).
Proof.
  intros A B' C. apply (fmul_ok 6400 0); try assumption; try lia.
  unfold bnd. change (bpow radix2 0) with 1. lra.
Qed.

Lemma qadd M E s m e a x n f b y :
  qtrack s m e a x -> qtrack s n f b y -> qscale s ->
  0 <= m+n <= 100 -> (1+qu)*(m+n)+qu/1000000 <= M ->
  e+f+(m+n)+1/1000000 <= E ->
  qtrack s M E (fadd a b) (x+y).
Proof.
  intros [A [Am [Xm Ae]]] [B' [Bn [Yn Bf]]] S H I J.
  apply (qstep _ _ _ _ _ _ _ _ S H I J (qadd_ok a b A B')).
  - eapply Rle_trans; [apply Rabs_triang|]. lra.
  - eapply Rle_trans; [apply Rabs_triang|]. lra.
  - replace (B a+B b-(x+y)) with ((B a-x)+(B b-y)) by ring.
    eapply Rle_trans; [apply Rabs_triang|]. lra.
Qed.

Lemma qmul M E s r t m e a x n f b y :
  qtrack r m e a x -> qtrack t n f b y -> qscale s -> r*t=s ->
  0 <= m*n <= 100 -> (1+qu)*(m*n)+qu/1000000 <= M ->
  e*n+m*f+m*n+1/1000000 <= E ->
  qtrack s M E (fmul a b) (x*y).
Proof.
  intros [A [Am [Xm Ae]]] [B' [Bn [Yn Bf]]] S St H I J.
  apply (qstep _ _ _ _ _ _ _ _ S H I J (qmul_ok a b A B')); rewrite <- St.
  - rewrite Rabs_mult. replace (m*n*(r*t)) with (m*r*(n*t)) by ring.
    apply Rmult_le_compat; auto using Rabs_pos.
  - rewrite Rabs_mult. replace (m*n*(r*t)) with (m*r*(n*t)) by ring.
    apply Rmult_le_compat; auto using Rabs_pos.
  - replace (B a*B b-x*y) with ((B a-x)*B b+x*(B b-y)) by ring.
    eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult.
    replace ((e*n+m*f)*qu*(r*t)) with (e*qu*r*(n*t)+m*r*(f*qu*t)) by ring.
    apply Rplus_le_compat; apply Rmult_le_compat; auto using Rabs_pos.
Qed.

Definition qc cell i := quantile_word cell (2+i)%nat.
Definition qpoly cell t :=
  let c i := B (qc cell i) in
  let pair i := c i + t*c (S i) in
  let four i := pair i + (t*t)*pair (i+2)%nat in
  let t4 := (t*t)*(t*t) in
  (t*t)*pair 2%nat + t4*(four 4%nat + t4*four 8%nat).

Definition qcoeff cell L :=
  forall i, (2 <= i <= 11)%nat ->
  finite (qc cell i) /\
  Rabs (B (qc cell i)) <= (if Nat.ltb i 4 then 11/10000 else 3/1000000)*L.

Ltac qnum := clear; unfold qu; lra.
Ltac qtimes H a b s S m e :=
  pose proof (qmul m e s _ _ _ _ _ _ _ _ _ _ a b S ltac:(ring)
    ltac:(qnum) ltac:(qnum) ltac:(qnum)) as H.
Ltac qplus H a b S m e :=
  pose proof (qadd m e _ _ _ _ _ _ _ _ _ a b S
    ltac:(qnum) ltac:(qnum) ltac:(qnum)) as H.

Theorem quantile_rest_ok cell t L d :
  qscale L -> qscale d -> qscale (d*L) ->
  finite t -> Rabs (B t) <= 1 -> Rabs (B t) <= d ->
  qcoeff cell L ->
  qtrack (d*L) (3/1000) (2/100) (quantile_rest cell t) (qpoly cell (B t)).
Proof.
  intros SL Sd S Ft T D C.
  assert (One : qscale 1) by (unfold qscale; lra).
  pose proof (qexact 1 1 t Ft ltac:(lra)) as T1.
  pose proof (qexact d 1 t Ft ltac:(lra)) as Td.
  qtimes T2 T1 T1 1 One (1001/1000) (1001/1000).
  qtimes D2 T1 Td d Sd (1001/1000) (1001/1000).
  qtimes T4 T2 T2 1 One (101/100) (31/10).
  qtimes D4 T2 D2 d Sd (101/100) (31/10).
  assert (A : forall i, (2 <= i <= 11)%nat ->
    qtrack L (if Nat.ltb i 4 then 11/10000 else 3/1000000) 0 (qc cell i) (B (qc cell i))).
  { intros i I. apply qexact; apply C; exact I. }
  pose proof (A 2%nat ltac:(lia)) as C2.
  pose proof (A 3%nat ltac:(lia)) as C3.
  qtimes M3 T1 C3 L SL (12/10000) (12/10000).
  qplus P2 C2 M3 SL (24/10000) (36/10000).
  qtimes Lower D2 P2 (d*L) S (25/10000) (9/1000).
  assert (P : forall i, (4 <= i <= 10)%nat ->
    qtrack L (9/1000000) (13/1000000)
      (fadd (qc cell i) (fmul t (qc cell (Datatypes.S i))))
      (B (qc cell i)+B t*B (qc cell (Datatypes.S i)))).
  { intros i I. pose proof (A i ltac:(lia)) as X.
    pose proof (A (Datatypes.S i) ltac:(lia)) as Y.
    rewrite (proj2 (Nat.ltb_ge _ _) (proj1 I)) in X.
    rewrite (proj2 (Nat.ltb_ge (Datatypes.S i) 4) ltac:(lia)) in Y.
    qtimes M T1 Y L SL (4/1000000) (4/1000000).
    qplus Pair X M SL (9/1000000) (13/1000000). exact Pair. }
  pose proof (P 4%nat ltac:(lia)) as P4.
  pose proof (P 6%nat ltac:(lia)) as P6.
  pose proof (P 8%nat ltac:(lia)) as P8.
  pose proof (P 10%nat ltac:(lia)) as P10.
  qtimes M6 T2 P6 L SL (10/1000000) (34/1000000).
  qtimes M10 T2 P10 L SL (10/1000000) (34/1000000).
  qplus F4 P4 M6 SL (20/1000000) (70/1000000).
  qplus F8 P8 M10 SL (20/1000000) (70/1000000).
  qtimes M8 T4 F8 L SL (21/1000000) (16/100000).
  qplus U F4 M8 SL (42/1000000) (28/100000).
  qtimes Upper D4 U (d*L) S (45/1000000) (5/10000).
  qplus Rest Lower Upper S (3/1000) (2/100). exact Rest.
Qed.

(** M and N separately charge the two depths of the leading pair.
    The common scale s is the root floor before the analytic error. *)
Lemma qleading s a b t M N :
  qscale s -> finite a -> finite b -> finite t ->
  0 <= M <= 2 -> 0 <= N <= 2 ->
  Rabs (B a) <= M*s -> Rabs (B t*B b) <= N*s ->
  let p := rndF (B t*B b) in
  let z := rndF (B a+p) in
  Rabs (p-B t*B b) <= (N+1/1000)*qu*s /\
  Rabs (z-(B a+p)) <= (M+N+2/1000)*qu*s /\
  Rabs z <= 5*s /\
  finite (fadd a (fmul t b)) /\ B (fadd a (fmul t b)) = z.
Proof.
  intros S Fa Fb Ft MA NB A P p z.
  pose proof (qround s N _ S P) as E. fold p in E.
  pose proof S as D. unfold qscale in D.
  assert (Np : 0 <= N*s <= 2*s) by nra.
  assert (Mp : 0 <= M*s <= 2*s) by nra.
  assert (Bp : Rabs p <= (N+1/1000)*s).
  { pose proof (Rabs_triang (p-B t*B b) (B t*B b)) as J.
    replace (p-B t*B b+B t*B b) with p in J by ring. unfold qu in *. lra. }
  assert (Z : Rabs (B a+p) <= (M+N+1/1000)*s).
  { eapply Rle_trans; [apply Rabs_triang|]. lra. }
  pose proof (qround s _ _ S Z) as R. fold z in R.
  destruct (qmul_ok _ _ Ft Fb ltac:(lra)) as [Fp Vp]. fold p in Vp.
  destruct (qadd_ok _ _ Fa Fp ltac:(rewrite Vp; lra)) as [Fz Vz].
  rewrite Vp in Vz. fold z in Vz.
  pose proof (Rabs_triang (z-(B a+p)) (B a+p)) as J.
  replace (z-(B a+p)+(B a+p)) with z in J by ring.
  unfold qu in *. repeat split; try assumption; lra.
Qed.

Definition qideal (fast : bool) cell t l :=
  let c i := B (qc cell i) in
  c 0%nat + t*c 1%nat + qpoly cell t +
    (if fast then 0 else c 12%nat + (t*c 13%nat + l*c 1%nat)).

Definition qinput cell t L d M N :=
  qscale L /\ qscale d /\ qscale (d*L) /\ finite t /\
  Rabs (B t) <= 1 /\ Rabs (B t) <= d /\ qcoeff cell L /\
  finite (qc cell 0%nat) /\ finite (qc cell 1%nat) /\
  0 <= M <= 2 /\ 0 <= N <= 2 /\
  Rabs (B (qc cell 0%nat)) <= M*(d*L) /\
  Rabs (B t * B (qc cell 1%nat)) <= N*(d*L).

Theorem quantile_fast_eval cell t l L d M N :
  qinput cell t L d M N ->
  exists v, finite (quantile_eval true cell t l) /\
    B (quantile_eval true cell t l) = rndF v /\
    Rabs (v-qideal true cell (B t) (B l)) <= (M+2*N+3/100)*qu*(d*L).
Proof.
  intros [SL [Sd [S [Ft [T [D [C [Fa [Fb [MA [NB [A P]]]]]]]]]]]].
  pose proof (quantile_rest_ok _ _ _ _ SL Sd S Ft T D C) as [Fr [Br [_ Er]]].
  pose proof (qleading _ _ _ _ _ _ S Fa Fb Ft MA NB A P) as H.
  cbn zeta in H. destruct H as [Ep [Ez [Bz [Fz Vz]]]].
  unfold qscale in S.
  destruct (qadd_ok _ _ Fz Fr ltac:(rewrite Vz; eapply Rle_trans;
    [apply Rabs_triang|]; lra)) as [F V].
  eexists. split; [exact F|]. split; [exact V|].
  unfold qideal. cbn zeta. rewrite Vz.
  apply Rabs_le_inv in Ep, Ez, Er. apply Rabs_le. unfold qu in *. lra.
Qed.

Definition qsmall s x := Rabs x <= s/100000000.

Lemma qsmall_mul s a b : qscale s -> finite a -> finite b ->
  qsmall s (B a*B b) ->
  qtrack s (1/10000000) (2/1000000) (fmul a b) (B a*B b).
Proof.
  intros S Fa Fb H. unfold qsmall in H.
  apply (qstep s (1/100000000) 0 (1/10000000) (2/1000000) _ _ _ S ltac:(qnum)
    ltac:(qnum) ltac:(qnum) (qmul_ok a b Fa Fb)); try lra.
  rewrite Rminus_diag_eq, Rabs_R0; lra.
Qed.

Definition qcomp cell t l s :=
  let c i := qc cell i in
  Rabs (B (c 0%nat)) <= 64 /\ /64 <= B (c 1%nat) <= 1 /\
  (B t = 0 \/ bpow radix2 (-49) <= Rabs (B t)) /\
  finite l /\ finite (c 12%nat) /\ finite (c 13%nat) /\
  qsmall s (B (c 12%nat)) /\ qsmall s (B t*B (c 13%nat)) /\
  qsmall s (B l*B (c 1%nat)).

Theorem quantile_strong_eval cell t l L d M N :
  qinput cell t L d M N -> qcomp cell t l (d*L) ->
  exists v, finite (quantile_eval false cell t l) /\
    B (quantile_eval false cell t l) = rndF v /\
    Rabs (v-qideal false cell (B t) (B l)) <= 3/100*qu*(d*L).
Proof.
  intros [SL [Sd [S [Ft [T [D [C [Fa [Fb [MA [NB [A P]]]]]]]]]]]].
  intros [Ab [Bb [G [Fl [F0 [F1 [L0 [L1 Ll]]]]]]]].
  pose proof (quantile_rest_ok _ _ _ _ SL Sd S Ft T D C) as Rest.
  pose proof (qleading _ _ _ _ _ _ S Fa Fb Ft MA NB A P) as H.
  cbn zeta in H. destruct H as [Ep [Ez [Bz _]]].
  pose proof (quantile_linear_exact _ _ _ Fa Fb Ft Ab Bb T G) as R.
  set (s := d*L) in *.
  assert (U : 0 <= M*s <= 2*s /\ 0 <= N*s <= 2*s) by (unfold qscale in S; nra).
  change (finite (qc cell 12%nat)) in F0.
  pose proof (qsmall_mul _ _ _ S Ft F1 L1) as Y.
  pose proof (qsmall_mul _ _ _ S Fl Fb Ll) as W.
  pose proof (qexact s (1/100000000) _ F0 ltac:(unfold qsmall in L0; lra)) as X.
  qplus Low Y W S (1/1000000) (6/1000000).
  qplus Full X Low S (2/1000000) (9/1000000).
  unfold quantile_eval. cbn zeta.
  change (quantile_word cell 2%nat) with (qc cell 0%nat).
  change (quantile_word cell 3%nat) with (qc cell 1%nat).
  destruct (quantile_linear (qc cell 0%nat) (qc cell 1%nat) t) as [[z pe] se].
  destruct R as [Fz [Fpe [Fse [I [Vp Vz]]]]].
  rewrite <- Vz in Bz, Ez.
  assert (Pe : Rabs (B pe) <= 1/100000000*s).
  { rewrite Vp, Rabs_minus_sym. unfold qu in *. lra. }
  assert (Se : Rabs (B se) <= 1/100000000*s).
  { apply Rabs_le_inv in Ez. apply Rabs_le. unfold qu in *. lra. }
  pose proof (qexact _ _ _ Fpe Pe) as E1.
  pose proof (qexact _ _ _ Fse Se) as E2.
  qplus Errors E1 E2 S (1/1000000) (2/1000000).
  qplus Corr Full Errors S (4/1000000) (15/1000000).
  qplus Last Corr Rest S (4/1000) (25/1000).
  destruct Last as [Fv [V [_ E]]]. unfold qscale in S.
  destruct (qadd_ok _ _ Fz Fv ltac:(eapply Rle_trans; [apply Rabs_triang|]; lra)) as [F Bv].
  eexists. split; [exact F|]. split; [exact Bv|].
  unfold qideal. cbn zeta. apply Rabs_le_inv in E. apply Rabs_le. unfold qu in *. lra.
Qed.
