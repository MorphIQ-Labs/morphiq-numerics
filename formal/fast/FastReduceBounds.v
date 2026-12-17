From Coq Require Import Reals ZArith Lia Lra List.
From Flocq Require Import Core.
From Binary64 Require Import Binary64Add Reduce Energy.
Require Import FastReduceGraph FastReduceTree FastReduceDepths.
Import ListNotations.
Open Scope R_scope.

Definition height {A : Type} (xs : list A) :=
  Z.to_nat (K (Z.of_nat (length xs))).
Definition e_leaf y := Gproduct (y*y).
Definition c_leaf (p : R*R) :=
  Gadd (Gproduct (fst p*fst p)) (Gproduct (snd p*snd p)).
Definition d_leaf (p : R*R) :=
  Gproduct (difference_square (fst p) (snd p)).
Definition e_graph xs := reduction (map e_leaf xs).
Definition c_graph xs := reduction (map c_leaf xs).
Definition d_graph xs := reduction (map d_leaf xs).
Definition e_target xs := total (map (fun y=>y*y) xs).
Definition c_target xs := total (map complex_exact xs).
Definition d_rounded xs := total (map (fun p=>difference_square (fst p) (snd p)) xs).
Definition d_target xs := total (map distance_exact xs).

Lemma instantiated_depth {A} (leaf : A->graph) extra xs :
  (0<=extra)%Z -> (forall a, gd (leaf a)=(extra+1)%Z) ->
  (depth (reduction (map leaf xs))<=height xs+Z.to_nat extra)%nat.
Proof.
  intros X L. destruct xs as [|a rest].
  - cbn [map reduction feed merge sadd initial depth height K].
    lia.
  - assert (F : Forall (fun g=>gd g=(extra+1)%Z) (map leaf (a::rest))).
    { apply Forall_forall. intros g H.
      apply in_map_iff in H as [v [<- _]]. apply L. }
    pose proof (reduction_depth _ extra X F ltac:(discriminate)) as D.
    rewrite map_length in D. unfold gd in D.
    assert (K0 : (0<=K (Z.of_nat (length (a::rest))))%Z).
    { unfold K. FastReduceArmDepths.small_H; try lia.
      destruct (FastReduceArmDepths.div_bounds (Z.of_nat (length (a::rest))+31) 32
        ltac:(lia)) as [Q R]. lia. }
    apply Nat2Z.inj_le. unfold height. rewrite Nat2Z.inj_add, !Z2Nat.id by lia.
    exact D.
Qed.

Lemma e_depth xs : (depth (e_graph xs)<=height xs)%nat.
Proof.
  pose proof (instantiated_depth e_leaf 0 xs ltac:(lia) ltac:(intros; reflexivity)).
  unfold e_graph. cbn [Z.to_nat] in H. lia.
Qed.
Lemma c_depth xs : (depth (c_graph xs)<=height xs+1)%nat.
Proof.
  exact (instantiated_depth c_leaf 1 xs ltac:(lia) ltac:(intros; reflexivity)).
Qed.
Lemma d_depth xs : (depth (d_graph xs)<=height xs)%nat.
Proof.
  pose proof (instantiated_depth d_leaf 0 xs ltac:(lia) ltac:(intros; reflexivity)).
  unfold d_graph. cbn [Z.to_nat] in H. lia.
Qed.

Lemma e_count xs : products (e_graph xs)=length xs.
Proof.
  unfold e_graph. rewrite reduction_products.
  induction xs; cbn [map fold_right e_leaf products length]; lia.
Qed.
Lemma d_count xs : products (d_graph xs)=length xs.
Proof.
  unfold d_graph. rewrite reduction_products.
  induction xs; cbn [map fold_right d_leaf products length]; lia.
Qed.
Lemma c_count xs : products (c_graph xs)=(2*length xs)%nat.
Proof.
  unfold c_graph. rewrite reduction_products.
  induction xs; cbn [map fold_right c_leaf products length]; lia.
Qed.

Lemma e_exact xs : target (e_graph xs)=e_target xs.
Proof. unfold e_graph,e_target. rewrite reduction_target,map_map. reflexivity. Qed.
Lemma d_exact xs : target (d_graph xs)=d_rounded xs.
Proof. unfold d_graph,d_rounded. rewrite reduction_target,map_map. reflexivity. Qed.
Lemma c_exact xs : target (c_graph xs)=c_target xs.
Proof. unfold c_graph,c_target. rewrite reduction_target,map_map. reflexivity. Qed.

Lemma e_positive xs : positive (e_graph xs).
Proof.
  apply reduction_positive, Forall_forall. intros g H.
  apply in_map_iff in H as [y [<- _]]. cbn [e_leaf positive]. nra.
Qed.
Lemma c_positive xs : positive (c_graph xs).
Proof.
  apply reduction_positive, Forall_forall. intros g H.
  apply in_map_iff in H as [p [<- _]]. cbn [c_leaf positive]. split; nra.
Qed.
Lemma d_positive xs : positive (d_graph xs).
Proof.
  apply reduction_positive, Forall_forall. intros g H.
  apply in_map_iff in H as [p [<- _]].
  unfold d_leaf. cbn [positive]. unfold difference_square. nra.
Qed.

Lemma graph_bound_at g h : positive g -> (depth g<=h)%nat -> INR h*u<1 ->
  Rabs(value g-target g)<=gamma h*target g+allowance h (products g).
Proof.
  intros P D H.
  assert (D0 : INR (depth g)*u<1).
  { eapply Rle_lt_trans; [apply ku_mono,D | exact H]. }
  pose proof (positive_graph_bound g P D0).
  pose proof (gamma_mono _ _ D H).
  pose proof (allowance_monotone _ _ (products g) D H).
  pose proof (target_positive g P). nra.
Qed.

Theorem E_bound xs : INR (height xs)*u<1 ->
  Rabs(value (e_graph xs)-e_target xs)<=
    gamma (height xs)*e_target xs+allowance (height xs) (length xs).
Proof.
  intros H. pose proof (graph_bound_at _ _ (e_positive xs) (e_depth xs) H).
  now rewrite e_exact,e_count in H0.
Qed.
Theorem C_bound xs : INR (height xs+1)*u<1 ->
  Rabs(value (c_graph xs)-c_target xs)<=
    gamma (height xs+1)*c_target xs+allowance (height xs+1) (2*length xs).
Proof.
  intros H. pose proof (graph_bound_at _ _ (c_positive xs) (c_depth xs) H).
  now rewrite c_exact,c_count in H0.
Qed.

Lemma subtraction_targets xs :
  Forall (fun p=>fmtF (fst p)/\fmtF (snd p)) xs ->
  Rabs(d_rounded xs-d_target xs)<=gamma 2*d_target xs.
Proof.
  intros F.
  assert (P : Forall (fun p=>0<=distance_exact p /\
    Rabs(difference_square (fst p) (snd p)-distance_exact p)<=
      gamma 2*distance_exact p+0) xs).
  { eapply Forall_impl; [|exact F]. intros [x y] [X Y].
    split; [change (0<=(x-y)*(x-y)); apply Rle_0_sqr |].
    pose proof (difference_square_bound x y X Y).
    unfold distance_exact. cbn [fst snd]. lra. }
  assert (G : 0<=gamma 2) by (apply gamma_pos; unfold u; cbn [INR]; lra).
  pose proof (terms_bounds (fun p=>difference_square (fst p) (snd p))
    distance_exact xs (gamma 2) 0 G ltac:(lra) P) as [E _].
  unfold d_rounded,d_target. nra.
Qed.

Theorem D_bound xs :
  Forall (fun p=>fmtF (fst p)/\fmtF (snd p)) xs ->
  INR (height xs+2)*u<1 ->
  Rabs(value (d_graph xs)-d_target xs)<=
    gamma (height xs+2)*d_target xs+allowance (height xs) (length xs).
Proof.
  intros F H.
  assert (H0 : INR (height xs)*u<1).
  { eapply Rle_lt_trans; [apply ku_mono with (k:=(height xs+2)%nat); lia | exact H]. }
  pose proof (graph_bound_at _ _ (d_positive xs) (d_depth xs) H0) as E.
  rewrite d_exact,d_count in E.
  apply (subtraction_composition (height xs) (length xs) _ (d_rounded xs) _).
  - unfold d_target. apply total_nonnegative, Forall_forall.
    intros [x y] _. change (0<=(x-y)*(x-y)). apply Rle_0_sqr.
  - exact H.
  - apply subtraction_targets,F.
  - exact E.
Qed.

Theorem budget_dominance h k m t :
  (h<=k)%nat -> 0<=t -> INR k*u<1 ->
  gamma h*t+allowance h m<=gamma k*t+allowance k m.
Proof.
  intros HK T K.
  pose proof (gamma_mono h k HK K).
  pose proof (allowance_monotone h k m HK K). nra.
Qed.

Theorem distance_budget_dominance h k m t :
  (h<=k)%nat -> 0<=t -> INR (k+2)*u<1 ->
  gamma (h+2)*t+allowance h m<=gamma (k+2)*t+allowance k m.
Proof.
  intros HK T K.
  assert (K0 : INR k*u<1).
  { eapply Rle_lt_trans; [apply ku_mono with (k:=(k+2)%nat); lia|exact K]. }
  pose proof (gamma_mono (h+2) (k+2) ltac:(lia) K).
  pose proof (allowance_monotone h k m HK K0). nra.
Qed.

Print Assumptions E_bound.
Print Assumptions C_bound.
Print Assumptions D_bound.
Print Assumptions budget_dominance.
Print Assumptions distance_budget_dominance.
