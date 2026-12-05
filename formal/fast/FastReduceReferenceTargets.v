From Coq Require Import Reals ZArith Lia List.
From Binary64 Require Import Reduce.
Require Import FastReduceGraph FastReduceTree FastReduceReferences.
Import ListNotations.
Open Scope R_scope.

Lemma total_append a b : total (a++b)=total a+total b.
Proof. induction a; cbn [app total]; [ring|rewrite IHa; ring]. Qed.

Lemma total_map_plus {A} (f g : A->R) xs :
  total (map (fun x=>f x+g x) xs)=total(map f xs)+total(map g xs).
Proof. induction xs; cbn [map total]; [ring|rewrite IHxs; ring]. Qed.
Lemma total_map_zero {A} (xs : list A) : total (map (fun _=>0) xs)=0.
Proof. induction xs; cbn [map total]; [reflexivity|rewrite IHxs;ring]. Qed.

Definition indexed_sum n start stride (p : Z->R) :=
  total (map (fun i=>p (start+stride*Z.of_nat i)%Z) (seq 0 n)).

Lemma indexed_snoc n start stride p :
  indexed_sum (S n) start stride p=
    indexed_sum n start stride p+p (start+stride*Z.of_nat n)%Z.
Proof.
  unfold indexed_sum. rewrite seq_S,map_app,total_append.
  cbn [map total Nat.add]. ring.
Qed.

Theorem chain_target q start stride p acc :
  target (chain q start stride p acc)=target acc+indexed_sum q start stride p.
Proof.
  induction q; cbn [chain target].
  - unfold indexed_sum. cbn [seq map total]. ring.
  - rewrite IHq,indexed_snoc. ring.
Qed.

Lemma seq_offset len : forall start,
  seq start len=map (fun i=>(start+i)%nat) (seq 0 len).
Proof.
  induction len; intros start; cbn [seq map]; [reflexivity|].
  rewrite Nat.add_0_r. f_equal.
  rewrite (IHlen (S start)), (IHlen 1%nat),map_map.
  apply map_ext. intros i. lia.
Qed.

Lemma indexed_append n m start p :
  indexed_sum (n+m) start 1 p =
    indexed_sum n start 1 p+indexed_sum m (start+Z.of_nat n)%Z 1 p.
Proof.
  unfold indexed_sum. rewrite seq_app,map_app,total_append.
  cbn [Nat.add]. f_equal.
  rewrite (seq_offset m n),map_map. apply f_equal.
  apply map_ext. intros i. rewrite Nat2Z.inj_add. f_equal. lia.
Qed.

Lemma indexed_append_stride n m start stride p :
  indexed_sum (n+m) start stride p =
    indexed_sum n start stride p+
    indexed_sum m (start+stride*Z.of_nat n)%Z stride p.
Proof.
  unfold indexed_sum. rewrite seq_app,map_app,total_append.
  cbn [Nat.add]. f_equal.
  rewrite (seq_offset m n),map_map. apply f_equal.
  apply map_ext. intros i. rewrite Nat2Z.inj_add. f_equal. ring.
Qed.

Lemma chain_affine q start stride p a b acc :
  chain q start stride (fun i=>p (a*i+b)%Z) acc =
    chain q (a*start+b)%Z (a*stride)%Z p acc.
Proof.
  induction q; cbn [chain]; [reflexivity|].
  rewrite IHq. f_equal. f_equal. ring.
Qed.

Definition uniform_target width q p :=
  total (map (fun r=>target (uniform q (Z.of_nat width) p (Z.of_nat r))) (seq 0 width)).

Theorem uniform_original_target width q p :
  uniform_target width q p=indexed_sum (width*q) 0 1 p.
Proof.
  induction q as [|q IH].
  - unfold uniform_target,uniform. cbn [chain target].
    rewrite total_map_zero. replace (width*0)%nat with 0%nat by lia.
    reflexivity.
  - unfold uniform_target,uniform in *.
    cbn [chain target].
    rewrite total_map_plus,IH.
    replace (width*S q)%nat with (width*q+width)%nat by lia.
    rewrite indexed_append. f_equal.
    unfold indexed_sum. apply f_equal. apply map_ext. intros i.
    rewrite Nat2Z.inj_mul. f_equal. lia.
Qed.

Lemma target_fma g p : target (Gfma g p)=target g+p.
Proof. reflexivity. Qed.

Theorem haswell_prefix_target q p :
  target (haswell_prefix q p)=indexed_sum (16*q) 0 1 p.
Proof.
  rewrite <- uniform_original_target.
  unfold haswell_prefix. cbn [merge].
  rewrite !sadd_target.
  unfold uniform_target.
  cbv [seq map total Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add Pos.add_carry
       Z.pow Z.pow_pos Pos.pow Pos.mul Z.mul Z.ltb Z.compare Pos.compare].
  repeat match goal with
  | |- context [uniform ?q ?w ?p ?r] =>
    let s := eval vm_compute in r in
    progress (change (uniform q w p r) with (uniform q w p s))
  end.
  ring.
Qed.

Theorem arm_original_target q r p :
  target (arm_dot q r p)=indexed_sum (32*q+r) 0 1 p.
Proof.
  unfold arm_dot. rewrite chain_target,haswell_prefix_target.
  replace (16*(2*q))%nat with (32*q)%nat by lia.
  rewrite indexed_append. rewrite Nat2Z.inj_mul.
  reflexivity.
Qed.

Theorem haswell_original_target q r p :
  target (haswell_dot q r p)=indexed_sum (16*q+r) 0 1 p.
Proof.
  unfold haswell_dot. rewrite chain_target,haswell_prefix_target,indexed_append.
  rewrite Nat2Z.inj_mul. reflexivity.
Qed.

Lemma p_offset (p : Z->R) base a b :
  p (base+a+b)%Z=p (base+(a+b))%Z.
Proof. f_equal. lia. Qed.

Lemma skylakex_prefix_sum q extra p :
  target (sk_prefix q extra p)=uniform_target 32 q p+
    if extra then indexed_sum 16 (32*Z.of_nat q)%Z 1 p else 0.
Proof.
  unfold sk_prefix,sk_lane,sk_slot,sk_fold.
  destruct extra; cbn [target]; rewrite !sadd_target;
    rewrite ?target_fma; rewrite ?sadd_target.
  all: unfold uniform_target,indexed_sum;
    cbn [seq map total]; rewrite ?Z.mul_1_l.
  all: repeat match goal with
  | |- context [uniform ?q ?w ?p ?r] =>
    let s := eval vm_compute in r in
    progress (change (uniform q w p r) with (uniform q w p s))
  end.
  - rewrite !p_offset.
    repeat match goal with
    | |- context [p (32*Z.of_nat q+?i)%Z] =>
      let j := eval vm_compute in i in
      progress (change (p (32*Z.of_nat q+i)%Z) with (p (32*Z.of_nat q+j)%Z))
    end.
    change (Z.of_nat 32) with 32%Z.
    ring.
  - change (Z.of_nat 32) with 32%Z. ring.
Qed.

Theorem skylakex_prefix_target q extra p :
  target (sk_prefix q extra p)=
    indexed_sum (32*q+if extra then 16 else 0) 0 1 p.
Proof.
  rewrite skylakex_prefix_sum,uniform_original_target.
  destruct extra.
  - rewrite indexed_append,Nat2Z.inj_mul. reflexivity.
  - rewrite Nat.add_0_r. ring.
Qed.

Theorem skylakex_original_target q extra r p :
  target (sk_dot q extra r p)=
    indexed_sum (32*q+(if extra then 16 else 0)+r) 0 1 p.
Proof.
  unfold sk_dot. rewrite chain_target,skylakex_prefix_target.
  rewrite (indexed_append (32*q+if extra then 16 else 0)%nat r 0 p).
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul.
  destruct extra; reflexivity.
Qed.

Theorem arm_complex_prefix_target q p :
  target (arm_complex_prefix q p)=indexed_sum (16*q) 0 1 p.
Proof.
  replace (16*q)%nat with (8*(2*q))%nat by lia.
  rewrite <- uniform_original_target.
  unfold arm_complex_prefix. cbn [merge]. rewrite !sadd_target.
  unfold uniform_target. cbn [seq map total].
  repeat match goal with
  | |- context [uniform ?q ?w ?p ?r] =>
    let s := eval vm_compute in r in
    progress (change (uniform q w p r) with (uniform q w p s))
  end.
  change (Z.of_nat 8) with 8%Z. ring.
Qed.
Theorem arm_complex_original_target q r p :
  target (arm_complex q r p)=indexed_sum (16*q+2*r) 0 1 p.
Proof.
  unfold arm_complex. rewrite chain_target,arm_complex_prefix_target,indexed_append.
  rewrite Nat2Z.inj_mul. reflexivity.
Qed.

Theorem component_prefix_target q p c :
  target (component_prefix q p c)=indexed_sum (8*q) c 2 p.
Proof.
  set (pc := fun i=>p (2*i+c)%Z).
  assert (A : indexed_sum (8*q) c 2 p=indexed_sum (8*q) 0 1 pc).
  { unfold indexed_sum,pc. apply f_equal,map_ext. intros i. f_equal. ring. }
  rewrite A,<-uniform_original_target.
  unfold component_prefix. cbn [merge]. rewrite !sadd_target.
  assert (S : forall r,
    chain q (2*(if Z.ltb r 4 then 2*r else 2*(r-4)+1)+c)%Z 16 p Gzero =
    uniform q 8 pc (if Z.ltb r 4 then 2*r else 2*(r-4)+1)%Z).
  { intros r. unfold uniform,pc. rewrite chain_affine. reflexivity. }
  rewrite !S.
  unfold uniform_target. cbn [seq map total].
  repeat match goal with
  | |- context [uniform ?q ?w ?p ?r] =>
    let s := eval vm_compute in r in
    progress (change (uniform q w p r) with (uniform q w p s))
  end.
  change (Z.of_nat 8) with 8%Z. ring.
Qed.

Theorem component_original_target q r p c :
  target (component_tail q r p c)=indexed_sum (8*q+r) c 2 p.
Proof.
  unfold component_tail. rewrite chain_target,component_prefix_target,indexed_append_stride.
  rewrite Nat2Z.inj_mul.
  replace (c+2*(Z.of_nat 8*Z.of_nat q))%Z with (16*Z.of_nat q+c)%Z by ring.
  reflexivity.
Qed.

Theorem x86_conjugate_original_target q r p :
  target (x86_conjugate q r p)=
    indexed_sum (8*q+r) 0 2 p+indexed_sum (8*q+r) 1 2 p.
Proof.
  unfold x86_conjugate. rewrite sadd_target,!component_original_target.
  reflexivity.
Qed.

Lemma strided_prefix_original q p :
  target (pair_chain q 0 p)+target (pair_chain q 1 p)=indexed_sum (4*q) 0 1 p.
Proof.
  induction q as [|q IH].
  - change (0+0=0). ring.
  - cbn [pair_chain]. rewrite !sadd_target. cbn [target].
    replace (4*S q)%nat with (4*q+4)%nat by lia.
    rewrite indexed_append,<-IH.
    unfold indexed_sum at 1. rewrite Nat2Z.inj_mul.
    cbn [seq map total]. rewrite !Z.mul_1_l,?Z.add_0_l.
    rewrite !p_offset.
    change (Z.of_nat 4) with 4%Z.
    repeat match goal with
    | |- context [p (4*Z.of_nat q+?i)%Z] =>
      let j := eval vm_compute in i in
      progress (change (p (4*Z.of_nat q+i)%Z) with (p (4*Z.of_nat q+j)%Z))
    end.
    ring.
Qed.

Theorem strided_real_original_target q r p :
  target (strided_real q r p)=indexed_sum (4*q+r) 0 1 p.
Proof.
  unfold strided_real. rewrite sadd_target,chain_target.
  rewrite indexed_append,Nat2Z.inj_mul.
  replace (target (pair_chain q 0 p)+indexed_sum r (4*Z.of_nat q) 1 p+
    target (pair_chain q 1 p)) with
    ((target (pair_chain q 0 p)+target (pair_chain q 1 p))+
      indexed_sum r (4*Z.of_nat q) 1 p) by ring.
  rewrite strided_prefix_original. reflexivity.
Qed.

(** A block prefix and its scalar tail cover consecutive original indices.
    Uniform lanes partition a prefix exactly, without duplicated ownership. *)
Theorem prefix_index_ownership width q i :
  (0<width)%Z -> (0<=q)%Z -> (0<=i<width*q)%Z ->
  (0<=i mod width<width /\ 0<=i/width<q /\
   i=width*(i/width)+i mod width)%Z.
Proof.
  intros W Q I.
  pose proof (Z.div_mod i width ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound i width W) as M.
  repeat split; nia.
Qed.
Theorem prefix_index_unique width k r l s :
  (0<width)%Z -> (0<=r<width)%Z -> (0<=s<width)%Z ->
  (width*k+r=width*l+s)%Z -> k=l /\ r=s.
Proof.
  intros W R S E. destruct (Z_lt_ge_dec k l); [exfalso;nia|].
  destruct (Z_lt_ge_dec l k); [exfalso;nia|]. split; nia.
Qed.

Print Assumptions uniform_original_target.
Print Assumptions arm_original_target.
Print Assumptions haswell_original_target.
Print Assumptions prefix_index_ownership.
