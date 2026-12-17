From Coq Require Import Reals ZArith Lia List FunctionalExtensionality.
From Binary64 Require Import IEEE64 Binary64Add Binary64Mul Reduce Energy.
Require Import FastReduceGraph FastReduceTree FastReduceBounds.
Import ListNotations.
Open Scope R_scope.

Inductive tree (A : Type) :=
| Tzero
| Tleaf (a : A)
| Tadd (left right : tree A).
Arguments Tzero {A}.
Arguments Tleaf {A} _.
Arguments Tadd {A} _ _.

Fixpoint evaluate {A} (term : A->f64) (t : tree A) : f64 :=
  match t with
  | Tzero => zero
  | Tleaf a => term a
  | Tadd a b => fadd (evaluate term a) (evaluate term b)
  end.
Fixpoint normalize {A} (leaf : A->graph) (t : tree A) : graph :=
  match t with
  | Tzero => Gzero
  | Tleaf a => leaf a
  | Tadd a b => sadd (normalize leaf a) (normalize leaf b)
  end.
Fixpoint all {A} (P : A->Prop) (t : tree A) : Prop :=
  match t with
  | Tzero => True
  | Tleaf a => P a
  | Tadd a b => all P a /\ all P b
  end.

Definition tstate A := Z->tree A.
Definition tinitial {A} : tstate A := fun _=>Tzero.
Definition tupdate {A} (s : tstate A) i a : tstate A :=
  fun r=>if Z.eqb r i then Tadd (s r) (Tleaf a) else s r.
Fixpoint tfeed {A} i (xs : list A) (s : tstate A) : tstate A :=
  match xs with
  | [] => s
  | a::rest => tfeed (i+1)%Z rest (tupdate s (i mod 32)%Z a)
  end.
Fixpoint tmerge {A} levels (s : tstate A) start : tree A :=
  match levels with
  | O => s start
  | S k => Tadd (tmerge k s start) (tmerge k s (start+2^Z.of_nat k)%Z)
  end.
Definition reduction_tree {A} (xs : list A) := tmerge 5 (tfeed 0 xs tinitial) 0.
Definition core {A} (term : A->f64) xs := evaluate term (reduction_tree xs).

Fixpoint leaves {A} (t : tree A) :=
  match t with Tzero=>[] | Tleaf a=>[a] | Tadd a b=>leaves a++leaves b end.
Fixpoint bucket_order {A} i r (xs : list A) :=
  match xs with
  | [] => []
  | a::rest =>
    if Z.eqb r (i mod 32) then a::bucket_order (i+1)%Z r rest
    else bucket_order (i+1)%Z r rest
  end.

Theorem within_residue_order {A} (xs : list A) :
  forall i s r, leaves (tfeed i xs s r)=leaves (s r)++bucket_order i r xs.
Proof.
  induction xs as [|a rest IH]; intros i s r; cbn [tfeed bucket_order].
  - now rewrite app_nil_r.
  - rewrite IH. unfold tupdate.
    destruct (Z.eqb r (i mod 32)); cbn [leaves].
    + now rewrite <- app_assoc.
    + reflexivity.
Qed.

Lemma normalize_feed {A} (leaf : A->graph) xs :
  forall i s r, normalize leaf (tfeed i xs s r)=
    feed i (map leaf xs) (fun j=>normalize leaf (s j)) r.
Proof.
  induction xs as [|a rest IH]; intros i s r; cbn [tfeed feed map].
  - reflexivity.
  - rewrite IH.
    assert ((fun j=>normalize leaf (tupdate s (i mod 32)%Z a j))=
      update (fun j=>normalize leaf (s j)) (i mod 32)%Z (leaf a)).
    { apply functional_extensionality. intros j. unfold tupdate,update.
      destruct (Z.eqb j (i mod 32)); reflexivity. }
    now rewrite H.
Qed.

Lemma normalize_merge {A} (leaf : A->graph) levels s :
  forall start, normalize leaf (tmerge levels s start)=
    merge levels (fun j=>normalize leaf (s j)) start.
Proof.
  induction levels; intros start; cbn [tmerge merge normalize].
  - reflexivity.
  - now rewrite !IHlevels.
Qed.

Theorem normalize_reduction {A} (leaf : A->graph) xs :
  normalize leaf (reduction_tree xs)=reduction (map leaf xs).
Proof.
  unfold reduction_tree,reduction. rewrite normalize_merge.
  assert ((fun j=>normalize leaf (tfeed 0 xs tinitial j))=
    feed 0 (map leaf xs) initial).
  { apply functional_extensionality. intros j. apply normalize_feed. }
  now rewrite H.
Qed.

Lemma evaluate_real {A} (term : A->f64) (leaf : A->graph) :
  (forall a, finite (term a) -> B (term a)=value (leaf a)) ->
  forall t, finite (evaluate term t) ->
    B (evaluate term t)=value (normalize leaf t).
Proof.
  intros L t. induction t; intros F; cbn [evaluate normalize] in *.
  - reflexivity.
  - apply L,F.
  - destruct (fadd_inv _ _ F) as [Fa [Fb E]].
    rewrite E, (IHt1 Fa), (IHt2 Fb), sadd_value. reflexivity.
Qed.

Lemma evaluate_finite {A} (term : A->f64) t :
  finite (evaluate term t) -> all (fun a=>finite (term a)) t.
Proof.
  induction t; intros F; cbn [evaluate all] in *; auto.
  destruct (fadd_inv _ _ F) as [Fa [Fb _]]. split; auto.
Qed.

Lemma tfeed_all_inv {A} (P : A->Prop) xs :
  forall i s, (forall r, (0<=r<32)%Z -> all P (tfeed i xs s r)) ->
  (forall r, (0<=r<32)%Z -> all P (s r)) /\ Forall P xs.
Proof.
  induction xs as [|a rest IH]; intros i s F; cbn [tfeed] in F.
  - split; [exact F | constructor].
  - destruct (IH (i+1)%Z (tupdate s (i mod 32)%Z a) F) as [U R].
    assert (I : (0<=i mod 32<32)%Z) by (apply Z.mod_pos_bound; lia).
    pose proof (U _ I) as At. unfold tupdate in At.
    rewrite Z.eqb_refl in At. cbn [all] in At.
    split.
    + intros r Rg. specialize (U r Rg). unfold tupdate in U.
      destruct (Z.eqb_spec r (i mod 32)); [subst r; tauto | exact U].
    + constructor; tauto.
Qed.

Lemma tmerge_all_inv {A} (P : A->Prop) (s : tstate A) :
  all P (tmerge 5 s 0) -> forall r, (0<=r<32)%Z -> all P (s r).
Proof.
  cbn [tmerge all]. intros H r R.
  repeat match goal with
  | H : context [s ?i] |- _ =>
    let j := eval vm_compute in i in progress (change (s i) with (s j) in H)
  end.
  index_cases r 0%Z 32%nat ltac:(tauto).
Qed.

Theorem core_finite_terms {A} (term : A->f64) xs :
  finite (core term xs) -> Forall (fun a=>finite (term a)) xs.
Proof.
  intros F. apply evaluate_finite in F.
  pose proof (tmerge_all_inv (fun a=>finite (term a)) (tfeed 0 xs tinitial) F) as All.
  exact (proj2 (tfeed_all_inv (fun a=>finite (term a)) xs 0 tinitial All)).
Qed.

Theorem core_real {A} (term : A->f64) (leaf : A->graph) xs :
  (forall a, finite (term a) -> B (term a)=value (leaf a)) ->
  finite (core term xs) ->
  B (core term xs)=value (reduction (map leaf xs)).
Proof.
  intros L F. unfold core in *.
  rewrite (evaluate_real term leaf L (reduction_tree xs) F),normalize_reduction.
  reflexivity.
Qed.

Local Opaque reduction_tree.

Definition square64 y := fmul y y.
Definition E64 := core square64.
Definition D64 := core distance_term64.
Definition C64 := core complex_term64.

Theorem E64_real ys : finite (E64 ys) ->
  B (E64 ys)=value (e_graph (values ys)).
Proof.
  intros F. unfold e_graph,values. rewrite map_map.
  apply (core_real square64 (fun y=>e_leaf (B y)) ys); [|exact F].
  intros y Y. exact (proj2 (proj2 (fmul_inv y y Y))).
Qed.
Theorem D64_real xs : finite (D64 xs) ->
  B (D64 xs)=value (d_graph (pairs xs)).
Proof.
  intros F. unfold d_graph,pairs. rewrite map_map.
  apply (core_real distance_term64 (fun p=>d_leaf (B (fst p),B (snd p))) xs);
    [|exact F].
  intros p P. apply distance_term64_real,P.
Qed.
Theorem C64_real xs : finite (C64 xs) ->
  B (C64 xs)=value (c_graph (pairs xs)).
Proof.
  intros F. unfold c_graph,pairs. rewrite map_map.
  apply (core_real complex_term64 (fun p=>c_leaf (B (fst p),B (snd p))) xs);
    [|exact F].
  intros p P. apply complex_term64_real,P.
Qed.

Theorem E64_original_finite ys : finite (E64 ys) -> Forall (fun y=>finite y) ys.
Proof.
  intros F. pose proof (core_finite_terms square64 ys F) as Terms.
  eapply Forall_impl; [|exact Terms]. intros y Y.
  exact (proj1 (fmul_inv y y Y)).
Qed.

Theorem D64_original_finite xs : finite (D64 xs) ->
  Forall (fun p=>finite (fst p)/\finite (snd p)) xs.
Proof.
  intros F. pose proof (core_finite_terms distance_term64 xs F) as Terms.
  eapply Forall_impl; [|exact Terms]. intros p P.
  unfold distance_term64 in P.
  destruct (fmul_inv _ _ P) as [D _].
  destruct (fsub_inv _ _ D) as [X [Y _]]. tauto.
Qed.

Theorem C64_original_finite xs : finite (C64 xs) ->
  Forall (fun p=>finite (fst p)/\finite (snd p)) xs.
Proof.
  intros F. pose proof (core_finite_terms complex_term64 xs F) as Terms.
  eapply Forall_impl; [|exact Terms]. intros p P.
  unfold complex_term64 in P.
  destruct (fadd_inv _ _ P) as [X [Y _]].
  split; [exact (proj1 (fmul_inv _ _ X)) | exact (proj1 (fmul_inv _ _ Y))].
Qed.

Print Assumptions core_finite_terms.
Print Assumptions within_residue_order.
Print Assumptions E64_real.
Print Assumptions D64_real.
Print Assumptions C64_real.
