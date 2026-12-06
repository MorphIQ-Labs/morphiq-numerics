(** Pinned single-threaded reference arithmetic shapes, not a compiler or
    whole-BLAS verification. q is the number of prefix blocks; every source
    scalar FMA introduces its exact product at the indicated logical index. *)
From Coq Require Import Reals ZArith Lia List.
Require Import FastReduceGraph FastReduceTree.
Open Scope R_scope.

Fixpoint chain (q : nat) (start stride : Z) (p : Z->R) acc :=
  match q with
  | O => acc
  | S k => Gfma (chain k start stride p acc) (p (start+stride*Z.of_nat k)%Z)
  end.
Lemma chain_depth q start stride p acc :
  depth (chain q start stride p acc)=(q+depth acc)%nat.
Proof. induction q; cbn [chain depth]; lia. Qed.
Lemma chain_count q start stride p acc :
  products (chain q start stride p acc)=(q+products acc)%nat.
Proof. induction q; cbn [chain products]; lia. Qed.
Lemma chain_positive q start stride p acc :
  (forall i,0<=p i) -> positive acc -> positive (chain q start stride p acc).
Proof. intros P A. induction q; cbn [chain positive]; auto. Qed.

Definition uniform q width p : state := fun r=>chain q r width p Gzero.

(** Haswell's even-lane/odd-lane consolidation is a balanced permutation
    of the sixteen scalar partials. *)
Definition haswell_prefix q p :=
  merge 4 (fun r=>uniform q 16 p
    (if Z.ltb r 8 then 2*r else 2*(r-8)+1)%Z) 0.

Lemma equal_depth_merge levels s start d :
  (0<d)%nat -> (forall r,depth (s r)=d) ->
  depth (merge levels s start)=(d+levels)%nat.
Proof.
  intros D H. revert start. induction levels; intros start; cbn [merge].
  - rewrite H. lia.
  - apply Nat2Z.inj.
    change (gd (sadd (merge levels s start)
      (merge levels s (start+2^Z.of_nat levels)%Z))=Z.of_nat (d+S levels)).
    rewrite sadd_depth. unfold gd. rewrite !IHlevels.
    unfold FastReduceResidues.merge_depth.
    destruct (Z.eqb_spec (Z.of_nat (d+levels)) 0); [lia|].
    rewrite Z.max_id. lia.
Qed.

Lemma merge_count_uniform levels s start m :
  (forall r,products (s r)=m) ->
  products (merge levels s start)=(Nat.pow 2 levels*m)%nat.
Proof.
  intros H. revert start. induction levels; intros start; cbn [merge].
  - rewrite H. cbn [Nat.pow]. lia.
  - rewrite sadd_products,!IHlevels. cbn [Nat.pow]. lia.
Qed.

Theorem haswell_prefix_stats q p : (0<q)%nat ->
  depth (haswell_prefix q p)=(q+4)%nat /\
  products (haswell_prefix q p)=(16*q)%nat.
Proof.
  intros Q. unfold haswell_prefix. split.
  - apply equal_depth_merge; [exact Q|].
    intros r. unfold uniform. rewrite chain_depth. cbn [depth]. lia.
  - apply merge_count_uniform. intros r. unfold uniform.
    rewrite chain_count. cbn [products]. lia.
Qed.

(** VORTEXM4 has sixteen scalar chains updated twice per 32-real prefix
    block, a four-level sum, then scalar FMA remainder updates. A balanced
    lane permutation has the same depth/count and original product multiset. *)
Definition arm_dot q r p :=
  chain r (32*Z.of_nat q)%Z 1 p (haswell_prefix (2*q) p).
Definition haswell_dot q r p :=
  chain r (16*Z.of_nat q)%Z 1 p (haswell_prefix q p).

Theorem arm_dot_stats q r p : (0<q)%nat ->
  depth (arm_dot q r p)=(2*q+4+r)%nat /\
  products (arm_dot q r p)=(32*q+r)%nat.
Proof.
  intros Q. unfold arm_dot.
  destruct (haswell_prefix_stats (2*q) p ltac:(lia)).
  rewrite chain_depth,chain_count,H,H0. split; lia.
Qed.
Theorem haswell_dot_stats q r p : (0<q)%nat ->
  depth (haswell_dot q r p)=(q+4+r)%nat /\
  products (haswell_dot q r p)=(16*q+r)%nat.
Proof.
  intros Q. unfold haswell_dot.
  destruct (haswell_prefix_stats q p Q).
  rewrite chain_depth,chain_count,H,H0. split; lia.
Qed.

(** SkylakeX: four eight-lane groups, 512->256 fold, optional sixteen-real
    update, left-associated group consolidation, two horizontal stages. *)
Definition sk_fold q p group lane :=
  sadd (uniform q 32 p (group+lane)%Z)
       (uniform q 32 p (group+lane+4)%Z).
Definition sk_slot q (extra : bool) p group lane :=
  let a:=sk_fold q p group lane in
  if extra then Gfma a (p (32*Z.of_nat q+group/2+lane)%Z) else a.
Definition sk_lane q extra p lane :=
  sadd (sadd (sadd (sk_slot q extra p 0 lane) (sk_slot q extra p 8 lane))
    (sk_slot q extra p 16 lane)) (sk_slot q extra p 24 lane).
Definition sk_prefix q extra p :=
  sadd (sadd (sk_lane q extra p 0) (sk_lane q extra p 2))
       (sadd (sk_lane q extra p 1) (sk_lane q extra p 3)).
Definition sk_dot q (extra : bool) r p :=
  chain r (32*Z.of_nat q+if extra then 16 else 0)%Z 1 p (sk_prefix q extra p).

Lemma sadd_nonempty_depth a b d e :
  depth a=d -> depth b=e -> (0<d)%nat -> (0<e)%nat ->
  depth (sadd a b)=S (Nat.max d e).
Proof.
  intros A B D E.
  apply Nat2Z.inj. change (gd (sadd a b)=Z.of_nat (S (Nat.max d e))).
  rewrite sadd_depth. unfold gd. rewrite A,B.
  unfold FastReduceResidues.merge_depth.
  destruct (Z.eqb_spec (Z.of_nat d) 0); [lia|].
  destruct (Z.eqb_spec (Z.of_nat e) 0); [lia|].
  rewrite Nat2Z.inj_succ,Nat2Z.inj_max. reflexivity.
Qed.

Lemma sk_slot_stats q extra p group lane : (0<q)%nat ->
  depth (sk_slot q extra p group lane)=(q+1+if extra then 1 else 0)%nat /\
  products (sk_slot q extra p group lane)=(2*q+if extra then 1 else 0)%nat.
Proof.
  intros Q. unfold sk_slot,sk_fold,uniform.
  assert (D : forall r,depth (chain q r 32 p Gzero)=q).
  { intros r. rewrite chain_depth. cbn [depth]. lia. }
  assert (P : forall r,products (chain q r 32 p Gzero)=q).
  { intros r. rewrite chain_count. cbn [products]. lia. }
  destruct extra; cbn [depth products]; rewrite ?sadd_products,?P;
    rewrite (sadd_nonempty_depth _ _ q q (D _) (D _) Q Q);
    rewrite Nat.max_id; split; lia.
Qed.

Lemma sk_lane_stats q extra p lane : (0<q)%nat ->
  depth (sk_lane q extra p lane)=(q+4+if extra then 1 else 0)%nat /\
  products (sk_lane q extra p lane)=(8*q+if extra then 4 else 0)%nat.
Proof.
  intros Q.
  destruct (sk_slot_stats q extra p 0 lane Q) as [D0 P0].
  destruct (sk_slot_stats q extra p 8 lane Q) as [D1 P1].
  destruct (sk_slot_stats q extra p 16 lane Q) as [D2 P2].
  destruct (sk_slot_stats q extra p 24 lane Q) as [D3 P3].
  unfold sk_lane.
  assert (A : depth (sadd (sk_slot q extra p 0 lane) (sk_slot q extra p 8 lane))=
    (q+2+if extra then 1 else 0)%nat).
  { rewrite (sadd_nonempty_depth _ _ _ _ D0 D1 ltac:(lia) ltac:(lia)).
    rewrite Nat.max_id. lia. }
  assert (B : depth (sadd (sadd (sk_slot q extra p 0 lane) (sk_slot q extra p 8 lane))
      (sk_slot q extra p 16 lane))=(q+3+if extra then 1 else 0)%nat).
  { rewrite (sadd_nonempty_depth _ _ _ _ A D2 ltac:(lia) ltac:(lia)).
    rewrite Nat.max_l by lia. lia. }
  rewrite !sadd_products,P0,P1,P2,P3.
  rewrite (sadd_nonempty_depth _ _ _ _ B D3 ltac:(lia) ltac:(lia)).
  rewrite Nat.max_l by lia. destruct extra; split; lia.
Qed.

Theorem skylakex_prefix_stats q extra p : (0<q)%nat ->
  depth (sk_prefix q extra p)=(q+6+if extra then 1 else 0)%nat /\
  products (sk_prefix q extra p)=(32*q+if extra then 16 else 0)%nat.
Proof.
  intros Q.
  destruct (sk_lane_stats q extra p 0 Q) as [D0 P0].
  destruct (sk_lane_stats q extra p 1 Q) as [D1 P1].
  destruct (sk_lane_stats q extra p 2 Q) as [D2 P2].
  destruct (sk_lane_stats q extra p 3 Q) as [D3 P3].
  unfold sk_prefix.
  assert (A : depth (sadd (sk_lane q extra p 0) (sk_lane q extra p 2))=
    (q+5+if extra then 1 else 0)%nat).
  { rewrite (sadd_nonempty_depth _ _ _ _ D0 D2 ltac:(lia) ltac:(lia)).
    rewrite Nat.max_id. lia. }
  assert (B : depth (sadd (sk_lane q extra p 1) (sk_lane q extra p 3))=
    (q+5+if extra then 1 else 0)%nat).
  { rewrite (sadd_nonempty_depth _ _ _ _ D1 D3 ltac:(lia) ltac:(lia)).
    rewrite Nat.max_id. lia. }
  rewrite !sadd_products,P0,P1,P2,P3.
  rewrite (sadd_nonempty_depth _ _ _ _ A B ltac:(lia) ltac:(lia)).
  rewrite Nat.max_id. destruct extra; split; lia.
Qed.

Theorem skylakex_dot_stats q extra r p : (0<q)%nat ->
  depth (sk_dot q extra r p)=(q+6+(if extra then 1 else 0)+r)%nat /\
  products (sk_dot q extra r p)=(32*q+(if extra then 16 else 0)+r)%nat.
Proof.
  intros Q. unfold sk_dot.
  destruct (skylakex_prefix_stats q extra p Q).
  rewrite chain_depth,chain_count,H,H0. split; lia.
Qed.

Theorem skylakex_short_prefix p :
  depth (sk_prefix 0 true p)=6%nat /\ products (sk_prefix 0 true p)=16%nat.
Proof. vm_compute. split; reflexivity. Qed.
Theorem skylakex_empty_prefix p : sk_prefix 0 false p=Gzero.
Proof. reflexivity. Qed.
Theorem haswell_empty_prefix p : haswell_prefix 0 p=Gzero.
Proof. reflexivity. Qed.

Definition component_prefix q p component :=
  merge 3 (fun r=>chain q
    (2*(if Z.ltb r 4 then 2*r else 2*(r-4)+1)+component)%Z 16 p Gzero) 0.
Definition component_tail q r p component :=
  chain r (16*Z.of_nat q+component)%Z 2 p (component_prefix q p component).
Definition x86_conjugate q r p :=
  sadd (component_tail q r p 0) (component_tail q r p 1).

Lemma component_stats q r p component : (0<q)%nat ->
  depth (component_tail q r p component)=(q+3+r)%nat /\
  products (component_tail q r p component)=(8*q+r)%nat.
Proof.
  intros Q. unfold component_tail. rewrite chain_depth,chain_count.
  assert (D : depth (component_prefix q p component)=(q+3)%nat).
  { apply equal_depth_merge; [exact Q|].
    intros j. rewrite chain_depth. cbn [depth]. lia. }
  assert (P : products (component_prefix q p component)=(8*q)%nat).
  { apply merge_count_uniform. intros j. rewrite chain_count. cbn [products]. lia. }
  rewrite D,P. split; lia.
Qed.

Theorem x86_conjugate_stats q r p : (0<q)%nat ->
  depth (x86_conjugate q r p)=(q+4+r)%nat /\
  products (x86_conjugate q r p)=(16*q+2*r)%nat.
Proof.
  intros Q. destruct (component_stats q r p 0 Q) as [D0 P0].
  destruct (component_stats q r p 1 Q) as [D1 P1].
  unfold x86_conjugate.
  rewrite sadd_products,P0,P1.
  rewrite (sadd_nonempty_depth _ _ _ _ D0 D1 ltac:(lia) ltac:(lia)).
  rewrite Nat.max_id. split; lia.
Qed.

Theorem x86_conjugate_short r p : (0<r)%nat ->
  depth (x86_conjugate 0 r p)=(r+1)%nat /\
  products (x86_conjugate 0 r p)=(2*r)%nat.
Proof.
  intros R. unfold x86_conjugate,component_tail.
  assert (Z0 : forall c,component_prefix 0 p c=Gzero) by (intros; reflexivity).
  rewrite !Z0,sadd_products,!chain_count.
  assert (D : forall c,depth (chain r c 2 p Gzero)=r).
  { intros c. rewrite chain_depth. cbn [depth]. lia. }
  rewrite (sadd_nonempty_depth _ _ r r (D _) (D _) R R),Nat.max_id.
  cbn [products]. split; lia.
Qed.

(** The ARM complex-real prefix has eight scalar chains, two products per
    lane per eight-complex block, three merge levels, and a 2*r scalar tail. *)
Definition arm_complex_prefix q p :=
  merge 3 (fun r=>uniform (2*q) 8 p (r/2+4*(r mod 2))%Z) 0.
Definition arm_complex q r p :=
  chain (2*r) (16*Z.of_nat q)%Z 1 p (arm_complex_prefix q p).
Theorem arm_complex_stats q r p : (0<q)%nat ->
  depth (arm_complex q r p)=(2*q+3+2*r)%nat /\
  products (arm_complex q r p)=(16*q+2*r)%nat.
Proof.
  intros Q. unfold arm_complex. rewrite chain_depth,chain_count.
  assert (D : depth (arm_complex_prefix q p)=(2*q+3)%nat).
  { unfold arm_complex_prefix. apply equal_depth_merge; [lia|].
    intros j. unfold uniform. rewrite chain_depth. cbn [depth]. lia. }
  assert (P : products (arm_complex_prefix q p)=(16*q)%nat).
  { unfold arm_complex_prefix.
    replace (16*q)%nat with (Nat.pow 2 3*(2*q))%nat by (cbn; lia).
    apply merge_count_uniform. intros j. unfold uniform.
    rewrite chain_count. cbn [products]. lia. }
  rewrite D,P. split; lia.
Qed.

Fixpoint pair_chain q offset p :=
  match q with
  | O => Gzero
  | S k => sadd (pair_chain k offset p)
      (Gadd (Gproduct (p (4*Z.of_nat k+offset)%Z))
            (Gproduct (p (4*Z.of_nat k+offset+2)%Z)))
  end.
Lemma pair_chain_stats q offset p : (0<q)%nat ->
  depth (pair_chain q offset p)=(q+1)%nat /\
  products (pair_chain q offset p)=(2*q)%nat.
Proof.
  induction q as [|q IH]; intros Q; [lia|].
  destruct q as [|q].
  - split; reflexivity.
  - destruct (IH ltac:(lia)) as [D P].
    change (depth (sadd (pair_chain (S q) offset p)
      (Gadd (Gproduct (p (4*Z.of_nat (S q)+offset)%Z))
            (Gproduct (p (4*Z.of_nat (S q)+offset+2)%Z))))=(S (S q)+1)%nat /\
      products (sadd (pair_chain (S q) offset p)
      (Gadd (Gproduct (p (4*Z.of_nat (S q)+offset)%Z))
            (Gproduct (p (4*Z.of_nat (S q)+offset+2)%Z))))=(2*S (S q))%nat).
    rewrite sadd_products,P.
    assert (T : depth (Gadd (Gproduct (p (4*Z.of_nat (S q)+offset)%Z))
      (Gproduct (p (4*Z.of_nat (S q)+offset+2)%Z)))=2%nat) by reflexivity.
    rewrite (sadd_nonempty_depth _ _ _ 2 D T ltac:(lia) ltac:(lia)).
    cbn [products Nat.max]. split; lia.
Qed.

Definition strided_real q r p :=
  sadd (chain r (4*Z.of_nat q)%Z 1 p (pair_chain q 0 p)) (pair_chain q 1 p).
Theorem strided_real_stats q r p : (0<q)%nat ->
  depth (strided_real q r p)=(q+2+r)%nat /\
  products (strided_real q r p)=(4*q+r)%nat.
Proof.
  intros Q. destruct (pair_chain_stats q 0 p Q) as [D0 P0].
  destruct (pair_chain_stats q 1 p Q) as [D1 P1].
  assert (D : depth (chain r (4*Z.of_nat q)%Z 1 p (pair_chain q 0 p))=(q+1+r)%nat).
  { rewrite chain_depth,D0. lia. }
  unfold strided_real. rewrite sadd_products,chain_count,P0,P1.
  rewrite (sadd_nonempty_depth _ _ _ _ D D1 ltac:(lia) ltac:(lia)).
  rewrite Nat.max_l by lia. split; lia.
Qed.

Print Assumptions arm_dot_stats.
Print Assumptions haswell_dot_stats.
Print Assumptions sk_slot_stats.
Print Assumptions skylakex_dot_stats.
Print Assumptions x86_conjugate_stats.
Print Assumptions strided_real_stats.
