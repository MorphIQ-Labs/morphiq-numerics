From Coq Require Import Reals ZArith Lia Lra List.
From Flocq Require Import Core.
From Binary64 Require Import Binary64Add Reduce Energy.
Require Import FastReduceGraph FastReduceArmDepths FastReduceDepths FastReduceResidues.
Import ListNotations.
Open Scope R_scope.

Definition sadd a b :=
  match a,b with
  | Gzero,g => g
  | g,Gzero => g
  | _,_ => Gadd a b
  end.

Lemma sadd_target a b : target (sadd a b)=target a+target b.
Proof. destruct a,b; cbn [sadd target]; ring. Qed.
Lemma sadd_products a b : products (sadd a b)=(products a+products b)%nat.
Proof. destruct a,b; cbn [sadd products]; lia. Qed.
Lemma sadd_positive a b : positive a -> positive b -> positive (sadd a b).
Proof. destruct a,b; cbn [sadd positive]; tauto. Qed.

Lemma rnd_value g : rndF (value g)=value g.
Proof. apply round_generic; auto using value_format with typeclass_instances. Qed.

Lemma sadd_value a b : value (sadd a b)=rndF (value a+value b).
Proof.
  destruct a,b; cbn [sadd value];
  rewrite ?Rplus_0_l, ?Rplus_0_r;
  try reflexivity; symmetry; apply round_generic;
  auto using generic_format_0, generic_format_round with typeclass_instances.
Qed.

Definition gd g := Z.of_nat (depth g).
Lemma sadd_depth a b : gd (sadd a b)=merge_depth (gd a) (gd b).
Proof.
  destruct a,b; unfold gd; cbn [sadd depth]; unfold merge_depth;
    rewrite ?Nat2Z.inj_succ, ?Nat2Z.inj_max;
    repeat match goal with
    | |- context [if ?x =? ?y then _ else _] => destruct (Z.eqb_spec x y)
    end; try lia.
Qed.

Definition inflate extra h := if Z.eqb h 0 then 0%Z else (h+extra)%Z.

Lemma merge_inflate extra a b : (0<=extra)%Z -> (0<=a)%Z -> (0<=b)%Z ->
  merge_depth (inflate extra a) (inflate extra b)=inflate extra (merge_depth a b).
Proof.
  intros X A B. unfold inflate, merge_depth.
  pose proof (Z.le_max_l a b). pose proof (Z.le_max_r a b).
  destruct (Z.eqb_spec a 0); destruct (Z.eqb_spec b 0).
  all: repeat match goal with
  | |- context [if ?x =? ?y then _ else _] => destruct (Z.eqb_spec x y)
  end; try lia.
  all: try (rewrite <- Z.add_max_distr_r; lia).
Qed.

Lemma add_depth extra count a term :
  (0<=extra)%Z -> (0<=count)%Z ->
  gd a=inflate extra count -> gd term=(extra+1)%Z ->
  gd (sadd a term)=inflate extra (count+1).
Proof.
  intros X C A T. rewrite sadd_depth, A, T.
  unfold inflate, merge_depth.
  destruct (Z.eqb_spec count 0).
  all: repeat match goal with
  | |- context [if ?x =? ?y then _ else _] => destruct (Z.eqb_spec x y)
  end; try lia.
  all: rewrite Z.max_l by lia; lia.
Qed.

Definition state := Z -> graph.
Definition initial : state := fun _ => Gzero.
Definition update (s : state) i term : state :=
  fun r => if Z.eqb r i then sadd (s r) term else s r.
Fixpoint feed i (terms : list graph) (s : state) : state :=
  match terms with
  | [] => s
  | a::rest => feed (i+1)%Z rest (update s (i mod 32)%Z a)
  end.
Fixpoint merge (levels : nat) (s : state) start : graph :=
  match levels with
  | O => s start
  | S k => sadd (merge k s start) (merge k s (start+2^Z.of_nat k)%Z)
  end.
Definition reduction terms := merge 5 (feed 0 terms initial) 0.

Lemma occupancy_step i r : (0<=i)%Z -> (0<=r<32)%Z ->
  occupancy (i+1) r =
    (occupancy i r + if Z.eqb r (i mod 32) then 1 else 0)%Z.
Proof.
  intros I R. unfold occupancy.
  destruct (div_bounds (i+31-r) 32 ltac:(lia)) as [A B].
  destruct (div_bounds (i+1+31-r) 32 ltac:(lia)) as [C D].
  destruct (div_bounds i 32 ltac:(lia)) as [E F].
  rewrite !Z.max_r by lia.
  destruct (Z.eqb_spec r (i mod 32)); lia.
Qed.

Definition invariant extra i (s : state) :=
  forall r, (0<=r<32)%Z -> gd (s r)=inflate extra (occupancy i r).

Lemma initial_invariant extra : invariant extra 0 initial.
Proof.
  intros r R. unfold initial, gd, depth, inflate, occupancy.
  destruct (div_bounds (0+31-r) 32 ltac:(lia)) as [D M].
  assert ((0+31-r)/32=0)%Z by lia.
  rewrite H. reflexivity.
Qed.

Lemma update_invariant extra i s term :
  (0<=extra)%Z -> (0<=i)%Z -> invariant extra i s ->
  gd term=(extra+1)%Z ->
  invariant extra (i+1) (update s (i mod 32) term).
Proof.
  intros X I Inv T r R. unfold update.
  rewrite occupancy_step by assumption.
  destruct (Z.eqb_spec r (i mod 32)).
  - apply add_depth; try assumption; [apply Z.le_max_l | apply Inv, R].
  - rewrite Z.add_0_r. apply Inv, R.
Qed.

Lemma feed_invariant terms extra : (0<=extra)%Z ->
  Forall (fun g=>gd g=(extra+1)%Z) terms ->
  forall i s, (0<=i)%Z -> invariant extra i s ->
  invariant extra (i+Z.of_nat (length terms)) (feed i terms s).
Proof.
  intros X F. induction F; intros i s I Inv; cbn [feed length].
  - rewrite Z.add_0_r. exact Inv.
  - rewrite Nat2Z.inj_succ.
    replace (i+Z.succ (Z.of_nat (length l)))%Z
      with (i+1+Z.of_nat (length l))%Z by lia.
    apply IHF; [lia | apply update_invariant; assumption].
Qed.

Lemma merge_depth_instantiated levels n s start extra :
  (0<=n)%Z -> (0<=extra)%Z -> invariant extra n s ->
  (0<=start /\ start+2^Z.of_nat levels<=32)%Z ->
  gd (merge levels s start)=inflate extra (balanced_depth levels n start).
Proof.
  revert start. induction levels as [|k IH]; intros start N X Inv Range.
  - cbn [merge balanced_depth]. apply Inv. cbn in Range. lia.
  - cbn [merge balanced_depth]. rewrite sadd_depth.
    assert (P : (0<2^Z.of_nat k)%Z) by (apply Z.pow_pos_nonneg; lia).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r in Range by lia.
    rewrite (IH start N X Inv ltac:(lia)).
    rewrite (IH (start+2^Z.of_nat k)%Z N X Inv ltac:(lia)).
    apply merge_inflate; [exact X | |].
    + exact (proj1 (balanced_depth_bound k n start N ltac:(lia))).
    + exact (proj1 (balanced_depth_bound k n (start+2^Z.of_nat k)%Z N ltac:(lia))).
Qed.

Theorem reduction_depth terms extra :
  (0<=extra)%Z ->
  Forall (fun g=>gd g=(extra+1)%Z) terms ->
  terms<>[] ->
  (gd (reduction terms)<=K (Z.of_nat (length terms))+extra)%Z.
Proof.
  intros X F NE.
  pose proof (feed_invariant terms extra X F 0 initial ltac:(lia)
    (initial_invariant extra)) as Inv.
  rewrite Z.add_0_l in Inv.
  unfold reduction.
  rewrite (merge_depth_instantiated 5 (Z.of_nat (length terms))
    (feed 0 terms initial) 0 extra ltac:(lia) X Inv ltac:(vm_compute; easy)).
  assert (N : (0<Z.of_nat (length terms))%Z).
  { destruct terms; [contradiction | cbn [length]; lia]. }
  pose proof (thirtytwo_depth _ N).
  pose proof (balanced_depth_bound 5 (Z.of_nat (length terms)) 0 ltac:(lia) ltac:(lia)).
  unfold inflate.
  destruct (Z.eqb_spec (balanced_depth 5 (Z.of_nat (length terms)) 0) 0); lia.
Qed.

Definition sum_target (s : state) :=
  total (map (fun r=>target (s (Z.of_nat r))) (seq 0 32)).
Definition sum_products (s : state) :=
  fold_right Nat.add 0%nat (map (fun r=>products (s (Z.of_nat r))) (seq 0 32)).

Ltac index_cases i k fuel finish :=
  lazymatch fuel with
  | O => lia
  | S ?rest =>
    let E := fresh "index" in
    let next := eval vm_compute in (k+1)%Z in
    destruct (Z.eq_dec i k) as [E|E];
    [subst i; finish |
     assert (k<i)%Z by lia; index_cases i next rest finish]
  end.

Lemma update_target s i term : (0<=i<32)%Z ->
  sum_target (update s i term)=sum_target s+target term.
Proof.
  intros I.
  index_cases i 0%Z 32%nat ltac:(
    cbv [sum_target update map seq total Z.of_nat Pos.of_succ_nat Pos.succ
         Z.add Pos.add Pos.add_carry Z.eqb Pos.eqb];
    rewrite !sadd_target; ring).
Qed.

Lemma update_products s i term : (0<=i<32)%Z ->
  sum_products (update s i term)=(sum_products s+products term)%nat.
Proof.
  intros I.
  index_cases i 0%Z 32%nat ltac:(
    cbv [sum_products update map seq fold_right Z.of_nat Pos.of_succ_nat Pos.succ
         Z.add Pos.add Pos.add_carry Z.eqb Pos.eqb];
    rewrite !sadd_products; lia).
Qed.

Lemma feed_target terms : forall i s,
  sum_target (feed i terms s)=sum_target s+total (map target terms).
Proof.
  induction terms as [|a rest IH]; intros i s; cbn [feed map total].
  - ring.
  - rewrite IH, update_target by (apply Z.mod_pos_bound; lia). ring.
Qed.

Lemma feed_products terms : forall i s,
  sum_products (feed i terms s)=
    (sum_products s+fold_right Nat.add 0%nat (map products terms))%nat.
Proof.
  induction terms as [|a rest IH]; intros i s; cbn [feed map fold_right].
  - lia.
  - rewrite IH, update_products by (apply Z.mod_pos_bound; lia). lia.
Qed.

Lemma merge_target_full s : target (merge 5 s 0)=sum_target s.
Proof.
  cbn [merge]. rewrite !sadd_target.
  cbn [sum_target seq map total Z.of_nat].
  repeat match goal with
  | |- context [s ?i] =>
    let j := eval vm_compute in i in progress (change (s i) with (s j))
  end.
  ring.
Qed.

Lemma merge_products_full s : products (merge 5 s 0)=sum_products s.
Proof.
  cbn [merge]. rewrite !sadd_products.
  cbn [sum_products seq map fold_right Z.of_nat].
  repeat match goal with
  | |- context [s ?i] =>
    let j := eval vm_compute in i in progress (change (s i) with (s j))
  end.
  lia.
Qed.

Theorem reduction_target terms : target (reduction terms)=total (map target terms).
Proof.
  unfold reduction. rewrite merge_target_full, feed_target.
  assert (sum_target initial=0) by (cbn [sum_target seq map total initial target]; ring).
  rewrite H. ring.
Qed.

Theorem reduction_products terms :
  products (reduction terms)=fold_right Nat.add 0%nat (map products terms).
Proof.
  unfold reduction. rewrite merge_products_full, feed_products.
  assert (sum_products initial=0%nat) by reflexivity. lia.
Qed.

Lemma feed_positive terms : Forall positive terms ->
  forall i s, (forall r, positive (s r)) ->
  forall r, positive (feed i terms s r).
Proof.
  induction 1; intros i s P r; cbn [feed].
  - apply P.
  - apply IHForall. intros j. unfold update.
    destruct (Z.eqb j (i mod 32)); [apply sadd_positive |]; auto.
Qed.

Lemma merge_positive levels s : (forall r, positive (s r)) ->
  forall start, positive (merge levels s start).
Proof.
  intros P. induction levels; intros start; cbn [merge].
  - apply P.
  - apply sadd_positive; apply IHlevels.
Qed.

Theorem reduction_positive terms : Forall positive terms -> positive (reduction terms).
Proof.
  intros P. unfold reduction. apply merge_positive, feed_positive; [exact P |].
  intros r. exact I.
Qed.

Print Assumptions reduction_depth.
Print Assumptions reduction_target.
Print Assumptions reduction_products.
Print Assumptions reduction_positive.
