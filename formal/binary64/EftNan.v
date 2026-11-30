(** The NaN rule of the public [eft] functions and unchecked [DoubleWord]
    operations ([docs/double-word.md], "Non-finite results").

    Each public function is the proved operation sequence followed by
    [ef_pair], which transcribes [eft::defined_pair] and its one-test gate;
    extraction compares the [ef_] functions with the Rust, NaN bits included.

    - [ef_pair_words]: the rule applies to each word separately;
    - [ef_nan_number], [ef_pair_numbers]: words that are not NaN are the
      operation sequence's, so its theorems hold of the public results;
    - [ef_nan_first], [ef_nan_created]: a NaN word is the first NaN operand
      word, or the canonical quiet NaN when no operand is NaN;
    - [ef_pair_independent]: the result does not depend on which NaN the
      arithmetic produced. *)

From Coq Require Import ZArith List Bool.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 IEEE64Add IEEE64Mul IEEE64Div Reduce.
Import ListNotations.

(** * The transcription *)

Definition ef_nan (inputs : list f64) (word : f64) : f64 :=
  if isnan word
  then match find isnan inputs with Some v => v | None => canonical_nan end
  else word.

Definition ef_pair (inputs : list f64) (z : f64 * f64) : f64 * f64 :=
  if isnan (fst z) || isnan (snd z)
  then (ef_nan inputs (fst z), ef_nan inputs (snd z))
  else z.

Definition ef_two_sum a b := ef_pair [a; b] (two_sum64 a b).
Definition ef_fast_two_sum a b := ef_pair [a; b] (fast_two_sum64 a b).
Definition ef_two_prod a b := ef_pair [a; b] (two_prod64 a b).
Definition ef_add_f64 xh xl y := ef_pair [xh; xl; y] (add_f64_64 xh xl y).
Definition ef_mul_f64 xh xl y := ef_pair [xh; xl; y] (mul_f64_64 xh xl y).
Definition ef_div_f64 xh xl y := ef_pair [xh; xl; y] (div_f64_64 xh xl y).
Definition ef_add xh xl yh yl := ef_pair [xh; xl; yh; yl] (add64 xh xl yh yl).
Definition ef_sub xh xl yh yl := ef_pair [xh; xl; yh; yl] (sub64 xh xl yh yl).
Definition ef_mul xh xl yh yl := ef_pair [xh; xl; yh; yl] (mul64 xh xl yh yl).
Definition ef_div xh xl yh yl := ef_pair [xh; xl; yh; yl] (div64 xh xl yh yl).

(** * What the rule does *)

Lemma ef_nan_number inputs w : isnan w = false -> ef_nan inputs w = w.
Proof. unfold ef_nan. intros ->. reflexivity. Qed.

(** The single gate over both words equals applying the rule to each. *)
Theorem ef_pair_words inputs z :
  ef_pair inputs z = (ef_nan inputs (fst z), ef_nan inputs (snd z)).
Proof.
  unfold ef_pair. destruct (isnan (fst z)) eqn:H, (isnan (snd z)) eqn:L; try reflexivity.
  cbn [orb]. rewrite !ef_nan_number by assumption. apply surjective_pairing.
Qed.

Lemma finite_not_nan w : finite w -> isnan w = false.
Proof. destruct w; unfold isnan; simpl; try discriminate; reflexivity. Qed.

(** On every domain whose theorem gives finite words, the public result is the
    operation sequence's. *)
Theorem ef_pair_numbers inputs z : finite (fst z) -> finite (snd z) -> ef_pair inputs z = z.
Proof.
  destruct z as [h l]. cbn [fst snd]. intros H L. unfold ef_pair. cbn [fst snd].
  assert (Nh : isnan h = false) by (apply finite_not_nan; exact H).
  assert (Nl : isnan l = false) by (apply finite_not_nan; exact L).
  destruct (isnan h || isnan l) eqn:G; [exfalso | reflexivity].
  apply orb_true_iff in G as [G | G]; congruence.
Qed.

Lemma find_first (l : list f64) v : find isnan l = Some v <->
  exists before after, l = before ++ v :: after /\
    isnan v = true /\ forallb (fun w => negb (isnan w)) before = true.
Proof.
  split.
  - induction l as [ | a l IH]; [discriminate | ]. cbn [find]. destruct (isnan a) eqn:A.
    + intros E. injection E as <-. exists [], l. repeat split; assumption.
    + intros E. destruct (IH E) as [p [q [Q [N F]]]]. exists (a :: p), q.
      split; [cbn [app]; rewrite Q; reflexivity | ]. split; [exact N | ].
      cbn [forallb]. rewrite A. exact F.
  - intros [p [q [-> [N F]]]]. induction p as [ | a p IH]; cbn [app find].
    + rewrite N. reflexivity.
    + cbn [forallb] in F. apply andb_prop in F as [A F]. apply negb_true_iff in A.
      rewrite A. apply IH, F.
Qed.

(** A NaN word is the first NaN operand word, unchanged. *)
Theorem ef_nan_first before v after w : isnan w = true -> isnan v = true ->
  forallb (fun x => negb (isnan x)) before = true ->
  ef_nan (before ++ v :: after) w = v.
Proof.
  intros W V F. unfold ef_nan. rewrite W.
  replace (find isnan (before ++ v :: after)) with (Some v); [reflexivity | ].
  symmetry. apply find_first. exists before, after. repeat split; assumption.
Qed.

(** With no NaN operand, a NaN word is the canonical quiet NaN. *)
Theorem ef_nan_created inputs w : isnan w = true -> existsb isnan inputs = false ->
  ef_nan inputs w = canonical_nan.
Proof.
  intros W N. unfold ef_nan. rewrite W.
  destruct (find isnan inputs) as [v | ] eqn:E; [ | reflexivity].
  apply find_some in E as [I V].
  assert (existsb isnan inputs = true) by (apply existsb_exists; exists v; split; assumption).
  congruence.
Qed.

(** Two arithmetics may differ only in which NaN an operation returns. *)
Definition same_number (u v : f64) : Prop := (isnan u = true /\ isnan v = true) \/ u = v.

Lemma same_number_class u v : same_number u v -> isnan u = isnan v.
Proof. intros [[A B] | ->]; [rewrite A, B | ]; reflexivity. Qed.

Lemma ef_nan_independent inputs u v : same_number u v -> ef_nan inputs u = ef_nan inputs v.
Proof.
  intros [[A B] | ->]; [ | reflexivity]. unfold ef_nan. rewrite A, B. reflexivity.
Qed.

Theorem ef_pair_independent inputs z z' :
  same_number (fst z) (fst z') -> same_number (snd z) (snd z') ->
  ef_pair inputs z = ef_pair inputs z'.
Proof.
  intros H L. rewrite !ef_pair_words.
  rewrite (ef_nan_independent inputs _ _ H), (ef_nan_independent inputs _ _ L). reflexivity.
Qed.
