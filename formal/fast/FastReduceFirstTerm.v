(** First-term initialization preserves selected public bits, not arbitrary
    intermediate NaN payload propagation. No FMA or regrouping is introduced. *)
From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 Reduce Energy ReductionBatch.
Require Import FastReduceBinary FastReduceEntry FastReduceViews.
Import ListNotations.

Definition same (a b : f64) :=
  a=b \/ (isnan a=true /\ isnan b=true).
Definition nonnegative_or_nan (a : f64) :=
  isnan a=true \/ Bsign 53 1024 a=false.

Lemma same_refl a : same a a.
Proof. left. reflexivity. Qed.
Lemma add_nan_l a b : isnan a=true -> isnan (fadd a b)=true.
Proof. destruct a,b; cbn [isnan is_nan]; intros N; try discriminate; reflexivity. Qed.
Lemma add_nan_r a b : isnan b=true -> isnan (fadd a b)=true.
Proof. destruct a,b; cbn [isnan is_nan]; intros N; try discriminate; reflexivity. Qed.
Lemma add_same a a' b b' : same a a' -> same b b' ->
  same (fadd a b) (fadd a' b').
Proof.
  intros [A|[A A']] [B|[B B']]; try subst; try apply same_refl;
    right; split; auto using add_nan_l,add_nan_r.
Qed.
Lemma zero_add_same a : nonnegative_or_nan a -> same (fadd zero a) a.
Proof.
  intros [N|S].
  - right. split; auto using add_nan_r.
  - destruct (isnan a) eqn:N; [right; split; auto using add_nan_r|].
    left. destruct a; cbn [isnan is_nan Bsign] in *; try discriminate;
      try (subst; reflexivity).
Qed.
Lemma positive_sign_value a : Bsign 53 1024 a=false -> (0<=B a)%R.
Proof.
  destruct a; cbn [Bsign]; intros S; try (subst; cbn [B2R]; lra).
  subst. cbn [B2R F2R cond_Zopp].
  pose proof (F2R_gt_0 radix2 (Float radix2 (Zpos m) e) ltac:(simpl; lia)).
  lra.
Qed.
Lemma square_nonnegative a : nonnegative_or_nan (fmul a a).
Proof.
  destruct (isnan (fmul a a)) eqn:N; [left; exact N|right].
  pose proof (Bmult_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE a a) as C.
  match type of C with context [if ?p then _ else _] => destruct p eqn:R end.
  - destruct C as [_ [_ S]]. specialize (S N).
    change (Bsign 53 1024 (fmul a a)=xorb (Bsign 53 1024 a) (Bsign 53 1024 a)) in S.
    rewrite S. destruct (Bsign 53 1024 a); reflexivity.
  - change (B2FF 53 1024 (fmul a a)=
      binary_overflow 53 1024 mode_NE (xorb (Bsign 53 1024 a) (Bsign 53 1024 a))) in C.
    assert (X : xorb (Bsign 53 1024 a) (Bsign 53 1024 a)=false)
      by (destruct (Bsign 53 1024 a); reflexivity).
    rewrite X in C. cbn [binary_overflow] in C.
    destruct (fmul a a); cbn [B2FF] in C; try discriminate.
    inversion C. reflexivity.
Qed.
Lemma add_nonnegative a b : nonnegative_or_nan a -> nonnegative_or_nan b ->
  nonnegative_or_nan (fadd a b).
Proof.
  intros [Na|Sa] [Nb|Sb]; try (left; now apply add_nan_l);
    try (left; now apply add_nan_r).
  destruct (is_finite 53 1024 a) eqn:Fa, (is_finite 53 1024 b) eqn:Fb.
  - pose proof (Bplus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE a b Fa Fb) as C.
    match type of C with context [if ?p then _ else _] => destruct p eqn:R end.
    + destruct C as [_ [_ S]]. right.
      pose proof (positive_sign_value a Sa). pose proof (positive_sign_value b Sb).
      rewrite Sa,Sb in S.
      destruct (Rcompare_spec (B a+B b) 0) as [Lt|Eq|Gt]; try lra; exact S.
    + destruct C as [C _]. rewrite Sa in C. cbn [binary_overflow] in C.
      change (B2FF 53 1024 (fadd a b)=F754_infinity false) in C.
      destruct (fadd a b); cbn [B2FF] in C; try discriminate.
      inversion C. right. reflexivity.
  - destruct a,b; cbn [is_finite Bsign] in *; try discriminate;
      try subst; right; reflexivity.
  - destruct a,b; cbn [is_finite Bsign] in *; try discriminate;
      try subst; right; reflexivity.
  - destruct a,b; cbn [is_finite Bsign] in *; try discriminate;
      try subst; first [left; reflexivity | right; reflexivity].
Qed.
Lemma distance_seed p : nonnegative_or_nan (distance_term64 p).
Proof. apply square_nonnegative. Qed.
Lemma complex_seed p : nonnegative_or_nan (complex_term64 p).
Proof. apply add_nonnegative; apply square_nonnegative. Qed.

Definition seed_update {A} (s : tstate A) i a : tstate A :=
  fun r=>if Z.eqb r i then
    match s r with Tzero=>Tleaf a | t=>Tadd t (Tleaf a) end
  else s r.
Fixpoint seed_feed {A} i (xs : list A) (s : tstate A) : tstate A :=
  match xs with
  | []=>s
  | a::rest=>seed_feed (i+1)%Z rest (seed_update s (i mod 32)%Z a)
  end.
Definition seeded_core {A} (term : A->f64) xs :=
  evaluate term (tmerge 5 (seed_feed 0 xs tinitial) 0).

Fixpoint seed_bucket {A} (state : tree A) xs :=
  match xs with
  | []=>state
  | a::rest=>seed_bucket
      (match state with Tzero=>Tleaf a | t=>Tadd t (Tleaf a) end) rest
  end.
Theorem bucket_correspondence {A} (xs : list A) :
  forall i (s : tstate A) r,
  seed_feed i xs s r=seed_bucket (s r) (bucket_order i r xs).
Proof.
  induction xs as [|a rest IH]; intros i s r; cbn [seed_feed bucket_order seed_bucket].
  - reflexivity.
  - rewrite IH. unfold seed_update. destruct (Z.eqb r (i mod 32)).
    + cbn [seed_bucket]. destruct (s r); reflexivity.
    + reflexivity.
Qed.
Lemma populated_bucket_adds {A} (xs : list A) : forall state,
  state<>Tzero ->
  seed_bucket state xs=fold_left (fun t a=>Tadd t (Tleaf a)) xs state.
Proof.
  induction xs as [|a rest IH]; intros state P; cbn [seed_bucket fold_left]; [reflexivity|].
  destruct state; [contradiction|apply IH; discriminate|apply IH; discriminate].
Qed.
Theorem first_term_then_ordered_rest {A} (a : A) rest :
  seed_bucket Tzero (a::rest)=fold_left (fun t a=>Tadd t (Tleaf a)) rest (Tleaf a).
Proof. cbn [seed_bucket]. apply populated_bucket_adds. discriminate. Qed.
Theorem unpopulated_stays_zero {A} : @seed_bucket A Tzero []=Tzero.
Proof. reflexivity. Qed.

Lemma zero_same_left a : same zero a -> a=zero.
Proof. intros [E|[N _]]; [symmetry; exact E|discriminate]. Qed.
Lemma seed_update_same {A} term (s t : tstate A) i a :
  nonnegative_or_nan (term a) ->
  (forall r, same (evaluate term (s r)) (evaluate term (t r))) ->
  forall r, same (evaluate term (seed_update s i a r))
    (evaluate term (tupdate t i a r)).
Proof.
  intros P E r. unfold seed_update,tupdate.
  destruct (Z.eqb r i); [|apply E].
  specialize (E r).
  destruct (s r); cbn [evaluate] in *.
  - apply zero_same_left in E. rewrite E.
    destruct (zero_add_same _ P) as [Q|[Q N]].
    + left. symmetry. exact Q.
    + right. auto.
  - apply add_same; auto using same_refl.
  - apply add_same; auto using same_refl.
Qed.
Lemma seed_feed_same {A} term (xs : list A) :
  Forall (fun a=>nonnegative_or_nan (term a)) xs ->
  forall i s t,
  (forall r, same (evaluate term (s r)) (evaluate term (t r))) ->
  forall r, same (evaluate term (seed_feed i xs s r))
    (evaluate term (tfeed i xs t r)).
Proof.
  intros P. induction P; intros i s t E r; cbn [seed_feed tfeed]; [apply E|].
  apply IHP. apply seed_update_same; assumption.
Qed.
Lemma merge_same {A} term levels (s t : tstate A) :
  (forall r, same (evaluate term (s r)) (evaluate term (t r))) ->
  forall start, same (evaluate term (tmerge levels s start))
    (evaluate term (tmerge levels t start)).
Proof.
  intros E. induction levels; intros start; cbn [tmerge evaluate].
  - apply E.
  - apply add_same; apply IHlevels.
Qed.
Theorem seeded_core_same {A} term (xs : list A) :
  Forall (fun a=>nonnegative_or_nan (term a)) xs ->
  same (seeded_core term xs) (core term xs).
Proof.
  intros P. unfold seeded_core,core,reduction_tree.
  apply merge_same,seed_feed_same; auto using same_refl.
Qed.
Lemma same_finite a b : same a b -> finiteb a=finiteb b.
Proof.
  intros [E|[Na Nb]]; [now subst|].
  destruct a,b; cbn [isnan is_nan finiteb is_finite] in *; try discriminate; reflexivity.
Qed.
Lemma same_finite_bits a b : same a b -> finiteb a=true -> a=b.
Proof.
  intros [E|[Na Nb]] F; [exact E|].
  destruct a; cbn [isnan is_nan finiteb is_finite] in *; discriminate.
Qed.
Lemma selector_same length_allowed a b owner :
  same a b ->
  (if length_allowed && finiteb a then a else owner) =
  (if length_allowed && finiteb b then b else owner).
Proof.
  intros E. destruct length_allowed; cbn [andb]; [|reflexivity].
  rewrite <- (same_finite _ _ E).
  destruct (finiteb a) eqn:F; [apply same_finite_bits; assumption|reflexivity].
Qed.

Theorem seeded_E_same ys : same (seeded_core square64 ys) (E64 ys).
Proof. apply seeded_core_same,Forall_forall. intros. apply square_nonnegative. Qed.
Theorem seeded_D_same xs : same (seeded_core distance_term64 xs) (D64 xs).
Proof. apply seeded_core_same,Forall_forall. intros. apply distance_seed. Qed.
Theorem seeded_C_same xs : same (seeded_core complex_term64 xs) (C64 xs).
Proof. apply seeded_core_same,Forall_forall. intros. apply complex_seed. Qed.

Definition seeded_pair xs :=
  let d:=seeded_core distance_term64 xs in
  let e:=seeded_core square64 (map snd xs) in
  let owner:=distance_energy64 xs in
  (if length_ok xs && finiteb d then d else fst owner,
   if length_ok xs && finiteb e then e else snd owner).
Definition seeded_complex xs :=
  let c:=seeded_core complex_term64 xs in
  if length_ok xs && finiteb c then c else complex64 xs.

Theorem public_pair_bits_unchanged xs : seeded_pair xs=fast_pair xs.
Proof.
  unfold seeded_pair.
  rewrite (selector_same _ _ _ _ (seeded_D_same xs)).
  rewrite (selector_same _ _ _ _ (seeded_E_same (map snd xs))).
  rewrite <- pair_D_selection, <- pair_E_selection. now destruct (fast_pair xs).
Qed.
Lemma add_zero_same a : nonnegative_or_nan a -> same (fadd a zero) a.
Proof.
  intros [N|S].
  - right. split; auto using add_nan_l.
  - destruct (isnan a) eqn:N; [right; split; auto using add_nan_l|].
    left. destruct a; cbn [isnan is_nan Bsign] in *; try discriminate;
      try (subst; reflexivity).
Qed.

Lemma singleton_seeded_core_same {A} (term : A->f64) a :
  nonnegative_or_nan (term a) -> same (seeded_core term [a]) (term a).
Proof.
  intros P.
  assert (Step : forall b, same b (term a) -> same (fadd b zero) (term a)).
  { intros b [E|[N M]].
    - subst. apply add_zero_same, P.
    - right. split; auto using add_nan_l. }
  change (same (fadd (fadd (fadd (fadd (fadd (term a) zero) zero) zero) zero) zero)
    (term a)).
  do 5 apply Step. apply same_refl.
Qed.

Definition singleton_pair x y :=
  let xs := [(x,y)] in
  let d := distance_term64 (x,y) in
  let e := square64 y in
  let owner := distance_energy64 xs in
  (if finiteb d then d else fst owner,
   if finiteb e then e else snd owner).

Theorem singleton_pair_bits_unchanged x y :
  singleton_pair x y = fast_pair [(x,y)].
Proof.
  rewrite <- public_pair_bits_unchanged.
  unfold singleton_pair, seeded_pair. cbn [map snd].
  replace (length_ok [(x,y)]) with true by reflexivity.
  rewrite <- (selector_same true _ _ _ (singleton_seeded_core_same distance_term64 (x,y)
    (distance_seed (x,y)))).
  rewrite <- (selector_same true _ _ _ (singleton_seeded_core_same square64 y
    (square_nonnegative y))).
  reflexivity.
Qed.

Theorem public_complex_bits_unchanged xs : seeded_complex xs=fast_complex xs.
Proof.
  unfold seeded_complex.
  rewrite (selector_same _ _ _ _ (seeded_C_same xs)).
  symmetry. apply complex_selection.
Qed.

Theorem seeded_empty_bits :
  bits_of_b64 (fst (seeded_pair []))=0%Z /\
  bits_of_b64 (snd (seeded_pair []))=0%Z /\
  bits_of_b64 (seeded_complex [])=0%Z.
Proof.
  rewrite !public_pair_bits_unchanged,public_complex_bits_unchanged.
  exact empty_fast_outputs.
Qed.
Theorem seeded_E_independent xs ys : map snd xs=map snd ys ->
  snd (seeded_pair xs)=snd (seeded_pair ys).
Proof.
  rewrite !public_pair_bits_unchanged. apply E_output_independent.
Qed.

Definition seeded_rows real imaginary :=
  map (fun r=>seeded_complex (combine (row real r) (row imaginary r)))
    (seq 0 (row_count real)).
Theorem row_public_bits_unchanged real imaginary :
  seeded_rows real imaginary=complex_rows real imaginary.
Proof.
  unfold seeded_rows,complex_rows. apply map_ext. intros r.
  apply public_complex_bits_unchanged.
Qed.

Print Assumptions public_pair_bits_unchanged.
Print Assumptions singleton_pair_bits_unchanged.
Print Assumptions public_complex_bits_unchanged.
Print Assumptions first_term_then_ordered_rest.
Print Assumptions seeded_empty_bits.
Print Assumptions seeded_E_independent.
Print Assumptions row_public_bits_unchanged.
