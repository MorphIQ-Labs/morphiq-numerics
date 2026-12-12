From Coq Require Import Reals ZArith Lia.
From Binary64 Require Import Reduce Energy.
Require Import FastReduceGraph FastReduceTree FastReduceBounds FastReduceReferences FastReduceReferenceTargets.
Open Scope R_scope.

Lemma uniform_positive q width p : (forall i,0<=p i) ->
  forall r,positive (uniform q width p r).
Proof. intros P r. apply chain_positive; [exact P|exact I]. Qed.
Lemma haswell_positive q r p : (forall i,0<=p i) -> positive (haswell_dot q r p).
Proof.
  intros P. unfold haswell_dot,haswell_prefix.
  apply chain_positive; [exact P|].
  apply merge_positive. intros j. apply uniform_positive,P.
Qed.
Lemma arm_positive q r p : (forall i,0<=p i) -> positive (arm_dot q r p).
Proof.
  intros P. unfold arm_dot,haswell_prefix.
  apply chain_positive; [exact P|].
  apply merge_positive. intros j. apply uniform_positive,P.
Qed.
Lemma sk_slot_positive q extra p group lane : (forall i,0<=p i) ->
  positive (sk_slot q extra p group lane).
Proof.
  intros P. unfold sk_slot,sk_fold. destruct extra; cbn [positive].
  - split; [apply sadd_positive; apply uniform_positive,P | apply P].
  - apply sadd_positive; apply uniform_positive,P.
Qed.
Lemma skylakex_positive q extra r p : (forall i,0<=p i) ->
  positive (sk_dot q extra r p).
Proof.
  intros P. unfold sk_dot. apply chain_positive; [exact P|].
  unfold sk_prefix,sk_lane.
  repeat apply sadd_positive; apply sk_slot_positive,P.
Qed.
Lemma component_positive q r p c : (forall i,0<=p i) ->
  positive (component_tail q r p c).
Proof.
  intros P. unfold component_tail,component_prefix.
  apply chain_positive; [exact P|]. apply merge_positive.
  intros j. apply chain_positive; [exact P|exact I].
Qed.
Lemma x86_complex_positive q r p : (forall i,0<=p i) ->
  positive (x86_conjugate q r p).
Proof. intros P. apply sadd_positive; apply component_positive,P. Qed.
Lemma arm_complex_positive q r p : (forall i,0<=p i) ->
  positive (arm_complex q r p).
Proof.
  intros P. unfold arm_complex,arm_complex_prefix.
  apply chain_positive; [exact P|]. apply merge_positive.
  intros j. apply uniform_positive,P.
Qed.
Lemma pair_chain_positive q offset p : (forall i,0<=p i) ->
  positive (pair_chain q offset p).
Proof.
  intros P. induction q; cbn [pair_chain]; [exact I|].
  apply sadd_positive; [exact IHq|]. cbn [positive]. split; apply P.
Qed.
Lemma strided_positive q r p : (forall i,0<=p i) ->
  positive (strided_real q r p).
Proof.
  intros P. unfold strided_real. apply sadd_positive.
  - apply chain_positive; [exact P|apply pair_chain_positive,P].
  - apply pair_chain_positive,P.
Qed.

Theorem haswell_reference_bound q r p :
  (0<q)%nat -> (forall i,0<=p i) -> INR (q+4+r)*u<1 ->
  Rabs(value (haswell_dot q r p)-indexed_sum (16*q+r) 0 1 p)<=
    gamma (q+4+r)*indexed_sum (16*q+r) 0 1 p+allowance (q+4+r) (16*q+r).
Proof.
  intros Q P H. destruct (haswell_dot_stats q r p Q) as [D M].
  pose proof (positive_graph_bound _ (haswell_positive q r p P)) as E.
  rewrite D,M,haswell_original_target in E. exact (E H).
Qed.
Theorem arm_reference_bound q r p :
  (0<q)%nat -> (forall i,0<=p i) -> INR (2*q+4+r)*u<1 ->
  Rabs(value (arm_dot q r p)-indexed_sum (32*q+r) 0 1 p)<=
    gamma (2*q+4+r)*indexed_sum (32*q+r) 0 1 p+allowance (2*q+4+r) (32*q+r).
Proof.
  intros Q P H. destruct (arm_dot_stats q r p Q) as [D M].
  pose proof (positive_graph_bound _ (arm_positive q r p P)) as E.
  rewrite D,M,arm_original_target in E. exact (E H).
Qed.
Theorem skylakex_reference_bound q (extra : bool) r p :
  (0<q)%nat -> (forall i,0<=p i) -> INR (q+6+(if extra then 1 else 0)+r)*u<1 ->
  let n:=(32*q+(if extra then 16 else 0)+r)%nat in
  let h:=(q+6+(if extra then 1 else 0)+r)%nat in
  Rabs(value (sk_dot q extra r p)-indexed_sum n 0 1 p)<=
    gamma h*indexed_sum n 0 1 p+allowance h n.
Proof.
  intros Q P H. cbn zeta. destruct (skylakex_dot_stats q extra r p Q) as [D M].
  pose proof (positive_graph_bound _ (skylakex_positive q extra r p P)) as E.
  rewrite D,M,skylakex_original_target in E. exact (E H).
Qed.
Theorem strided_reference_bound q r p :
  (0<q)%nat -> (forall i,0<=p i) -> INR (q+2+r)*u<1 ->
  Rabs(value (strided_real q r p)-indexed_sum (4*q+r) 0 1 p)<=
    gamma (q+2+r)*indexed_sum (4*q+r) 0 1 p+allowance (q+2+r) (4*q+r).
Proof.
  intros Q P H. destruct (strided_real_stats q r p Q) as [D M].
  pose proof (positive_graph_bound _ (strided_positive q r p P)) as E.
  rewrite D,M,strided_real_original_target in E. exact (E H).
Qed.
Theorem arm_conjugate_bound q r p :
  (0<q)%nat -> (forall i,0<=p i) -> INR (2*q+3+2*r)*u<1 ->
  Rabs(value (arm_complex q r p)-indexed_sum (16*q+2*r) 0 1 p)<=
    gamma (2*q+3+2*r)*indexed_sum (16*q+2*r) 0 1 p+
    allowance (2*q+3+2*r) (16*q+2*r).
Proof.
  intros Q P H. destruct (arm_complex_stats q r p Q) as [D M].
  pose proof (positive_graph_bound _ (arm_complex_positive q r p P)) as E.
  rewrite D,M,arm_complex_original_target in E. exact (E H).
Qed.
Theorem x86_conjugate_bound q r p :
  (0<q)%nat -> (forall i,0<=p i) -> INR (q+4+r)*u<1 ->
  let t:=indexed_sum (8*q+r) 0 2 p+indexed_sum (8*q+r) 1 2 p in
  Rabs(value (x86_conjugate q r p)-t)<=gamma (q+4+r)*t+allowance (q+4+r) (16*q+2*r).
Proof.
  intros Q P H. cbn zeta. destruct (x86_conjugate_stats q r p Q) as [D M].
  pose proof (positive_graph_bound _ (x86_complex_positive q r p P)) as E.
  rewrite D,M,x86_conjugate_original_target in E. exact (E H).
Qed.

Theorem scalar_reference_bound n start stride p :
  (forall i,0<=p i) -> INR n*u<1 ->
  Rabs(value (chain n start stride p Gzero)-indexed_sum n start stride p)<=
    gamma n*indexed_sum n start stride p+allowance n n.
Proof.
  intros P H.
  pose proof (positive_graph_bound _ (chain_positive n start stride p Gzero P I)) as E.
  rewrite chain_depth,chain_count,chain_target in E.
  cbn [depth products target] in E.
  rewrite Nat.add_0_r,Rplus_0_l in E. exact (E H).
Qed.

Theorem skylakex_short_bound r p :
  (forall i,0<=p i) -> INR (6+r)*u<1 ->
  Rabs(value (sk_dot 0 true r p)-indexed_sum (16+r) 0 1 p)<=
    gamma (6+r)*indexed_sum (16+r) 0 1 p+allowance (6+r) (16+r).
Proof.
  intros P H.
  pose proof (positive_graph_bound _ (skylakex_positive 0 true r p P)) as E.
  rewrite skylakex_original_target in E.
  assert (D : depth (sk_dot 0 true r p)=(6+r)%nat).
  { unfold sk_dot. rewrite chain_depth,(proj1 (skylakex_short_prefix p)). lia. }
  assert (M : products (sk_dot 0 true r p)=(16+r)%nat).
  { unfold sk_dot. rewrite chain_count,(proj2 (skylakex_short_prefix p)). lia. }
  rewrite D,M in E. exact (E H).
Qed.

Theorem x86_conjugate_scalar_bound n p :
  (0<n)%nat -> (forall i,0<=p i) -> INR (n+1)*u<1 ->
  let t:=indexed_sum n 0 2 p+indexed_sum n 1 2 p in
  Rabs(value (x86_conjugate 0 n p)-t)<=gamma (n+1)*t+allowance (n+1) (2*n).
Proof.
  intros N P H. cbn zeta.
  destruct (x86_conjugate_short n p N) as [D M].
  pose proof (positive_graph_bound _ (x86_complex_positive 0 n p P)) as E.
  rewrite D,M,x86_conjugate_original_target in E. exact (E H).
Qed.

Print Assumptions skylakex_reference_bound.
Print Assumptions strided_reference_bound.
Print Assumptions x86_conjugate_bound.
Print Assumptions scalar_reference_bound.
Print Assumptions skylakex_short_bound.
Print Assumptions x86_conjugate_scalar_bound.
