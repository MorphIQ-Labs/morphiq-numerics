(** Checked strided rows and the pointwise lifting of existing reductions.
    The model has no cross-row arithmetic: SIMD packets change execution,
    not the sequence of operations within a logical row. *)
From Coq Require Import Reals ZArith Lia List.
From Binary64 Require Import IEEE64 Binary64Mul Reduce Energy.
Import ListNotations.
Open Scope R_scope.

Record view := {
  storage : list f64;
  row_count : nat;
  column_count : nat;
  row_stride : nat;
  column_stride : nat
}.

Definition offset (v : view) (r c : nat) : nat :=
  r * row_stride v + c * column_stride v.
Definition checked_extent (v : view) : Prop :=
  row_count v = 0%nat \/ column_count v = 0%nat \/
  (offset v (Nat.pred (row_count v)) (Nat.pred (column_count v)) < length (storage v))%nat.

Theorem checked_offset v r c : checked_extent v ->
  (r < row_count v)%nat -> (c < column_count v)%nat ->
  (offset v r c < length (storage v))%nat.
Proof.
  intros [Z | [Z | H]] R C; try lia.
  assert (R' : (r <= Nat.pred (row_count v))%nat) by lia.
  assert (C' : (c <= Nat.pred (column_count v))%nat) by lia.
  unfold offset in *.
  pose proof (Nat.mul_le_mono_r _ _ (row_stride v) R') as Mr.
  pose proof (Nat.mul_le_mono_r _ _ (column_stride v) C') as Mc.
  lia.
Qed.

(** With unit column stride, the exclusive slice end is admitted as well.
    Every sliced row therefore has exactly [column_count] entries. *)
Theorem checked_contiguous_end v r : checked_extent v ->
  column_stride v = 1%nat ->
  (r < row_count v)%nat -> (0 < column_count v)%nat ->
  (r * row_stride v + column_count v <= length (storage v))%nat.
Proof.
  intros H S R C.
  pose proof (checked_offset v r (Nat.pred (column_count v)) H R ltac:(lia)) as B.
  unfold offset in B. rewrite S in B. lia.
Qed.

(** The same upper bound covers the intermediate nonnegative products, so an
    accepted last offset within a machine-sized slice cannot hide overflow. *)
Theorem checked_products v r c limit : checked_extent v ->
  (length (storage v) <= limit)%nat ->
  (r < row_count v)%nat -> (c < column_count v)%nat ->
  (r * row_stride v < limit /\ c * column_stride v < limit /\ offset v r c < limit)%nat.
Proof.
  intros H L R C. pose proof (checked_offset v r c H R C) as B.
  unfold offset in *. lia.
Qed.

(** A full packet stays within the admitted row interval. Instantiate [width]
    with LANES for the remainder, 2*LANES for interleaved sum packets,
    or four for contiguous or strided row groups. The same argument covers column
    pairs with start one and width two after first-term initialization. *)
Theorem packet_end_bound rows start width :
  (start <= rows)%nat -> (0 < width)%nat ->
  (start + (rows - start) / width * width <= rows)%nat.
Proof.
  intros S W.
  pose proof (Nat.div_mod (rows - start) width ltac:(lia)) as D.
  nia.
Qed.

Theorem packet_index_bound rows start width packet lane :
  (start <= rows)%nat -> (0 < width)%nat ->
  (packet < (rows - start) / width)%nat -> (lane < width)%nat ->
  (start + packet * width + lane < rows)%nat.
Proof.
  intros S W P L.
  pose proof (packet_end_bound rows start width S W) as E.
  assert (Next : (Nat.succ packet <= (rows - start) / width)%nat) by exact P.
  pose proof (Nat.mul_le_mono_r (Nat.succ packet) ((rows - start) / width) width Next) as M.
  nia.
Qed.

Theorem paired_column_index_bound columns pair lane :
  (0 < columns)%nat ->
  (pair < (columns - 1) / 2)%nat -> (lane < 2)%nat ->
  (1 + 2 * pair + lane < columns)%nat.
Proof.
  intros C P L.
  pose proof (packet_index_bound columns 1 2 pair lane ltac:(lia) ltac:(lia) P L) as H.
  lia.
Qed.

Fixpoint paired_fold {A B : Type} (step : B -> A -> B) (initial : B)
    (xs : list A) : B :=
  match xs with
  | [] => initial
  | [x] => step initial x
  | x :: y :: rest => paired_fold step (step (step initial x) y) rest
  end.

(** Grouping consecutive steps changes neither their order nor their state.
    No associativity assumption is made, including for binary64 addition. *)
Lemma paired_fold_ordered {A B : Type} (step : B -> A -> B) :
  forall xs initial, paired_fold step initial xs = fold_left step xs initial.
Proof.
  fix IH 1.
  intros [|x [|y rest]] initial; simpl.
  - reflexivity.
  - reflexivity.
  - apply IH.
Qed.

(* Projecting any independent row from an interleaved fold gives that row's
   original fold. No associativity or commutativity of [step] is assumed. *)
Lemma interleaved_fold_row {A B : Type} (step : B -> A -> B)
    (input : nat -> nat -> A) :
  forall columns initial row,
    (fold_left
      (fun totals column => fun lane => step (totals lane) (input lane column))
      columns initial) row =
    fold_left (fun total column => step total (input row column))
      columns (initial row).
Proof.
  induction columns as [|column columns IH]; intros initial row; simpl.
  - reflexivity.
  - apply IH.
Qed.

Definition row (v : view) (r : nat) : list f64 :=
  map (fun c => nth (offset v r c) (storage v) zero) (seq 0 (column_count v)).

Lemma row_length v r : length (row v r) = column_count v.
Proof. unfold row. now rewrite map_length, seq_length. Qed.

Definition rows64 (f : list f64 -> f64) (v : view) : list f64 :=
  map (fun r => f (row v r)) (seq 0 (row_count v)).
Definition sum_rows64 := rows64 sum64.
Definition squares_rows64 := rows64 sum_squares64.
Definition maximum_rows64 := rows64 max_abs64.
Definition dot_rows64 v shared := rows64 (fun x => dot64 x shared) v.
Definition complex_rows64 real imaginary :=
  map (fun r => complex64 (combine (row real r) (row imaginary r)))
      (seq 0 (row_count real)).

Lemma mapped_contract {A B : Type} (f : A -> B) (P : A -> B -> Prop) xs :
  (forall x, In x xs -> P x (f x)) -> Forall2 P xs (map f xs).
Proof.
  intros H. induction xs as [ | x xs IH]; simpl; constructor.
  - apply H. now left.
  - apply IH. intros y Hy. apply H. now right.
Qed.

(** This identity states the numerical contract before specializing bounds.
    Layout addressability is [checked_offset]; source/extraction checks compare
    the Rust execution with the values read at those logical offsets. *)
Theorem row_identity f v :
  Forall2 (fun r result => result = f (row v r))
          (seq 0 (row_count v)) (rows64 f v).
Proof. apply mapped_contract. intros. reflexivity. Qed.

Theorem sum_rows_bound v :
  Forall2 (fun r result =>
    finite result -> INR (column_count v) * u < 1 ->
    Rabs (B result - total (values (row v r))) <=
      gamma (Nat.pred (column_count v)) * atotal (values (row v r)))
    (seq 0 (row_count v)) (sum_rows64 v).
Proof.
  apply mapped_contract. intros r _ F H.
  pose proof (sum_bound (row v r) F) as Bound.
  rewrite row_length in Bound. now apply Bound.
Qed.

Theorem dot_rows_bound v shared : length shared = column_count v ->
  Forall2 (fun r result =>
    finite result -> INR (column_count v) * u < 1 ->
    Forall (fun p => normal_or_zero (product p)) (pairs (combine (row v r) shared)) ->
    Rabs (B result - dot_exact (pairs (combine (row v r) shared))) <=
      gamma (column_count v) * dot_abs (pairs (combine (row v r) shared)))
    (seq 0 (row_count v)) (dot_rows64 v shared).
Proof.
  intros Shape. apply mapped_contract. intros r _ F H Terms.
  pose proof (dot_bound (row v r) shared F) as Bound.
  rewrite combine_length, row_length, Shape, Nat.min_id in Bound.
  now apply Bound.
Qed.

Theorem squares_rows_bound v :
  Forall2 (fun r result =>
    finite result -> INR (column_count v) * u < 1 ->
    Forall (fun p => normal_or_zero (product p)) (pairs (combine (row v r) (row v r))) ->
    Rabs (B result - dot_exact (pairs (combine (row v r) (row v r)))) <=
      gamma (column_count v) * dot_exact (pairs (combine (row v r) (row v r))))
    (seq 0 (row_count v)) (squares_rows64 v).
Proof.
  apply mapped_contract. intros r _ F H Terms.
  pose proof (sum_squares_bound (row v r) F) as Bound.
  rewrite combine_length, !row_length, Nat.min_id, squares_abs in Bound.
  now apply Bound.
Qed.

Theorem maximum_rows_exact v :
  Forall2 (fun r result => Forall (fun x => finite x) (row v r) ->
    finite result /\ Forall (fun x => Rabs (B x) <= B result) (row v r) /\
    (row v r = [] -> result = zero) /\
    (row v r <> [] -> exists x, In x (row v r) /\ B result = Rabs (B x)))
    (seq 0 (row_count v)) (maximum_rows64 v).
Proof. apply mapped_contract. intros r _. apply max_abs_exact. Qed.

Theorem maximum_rows_nan v :
  Forall2 (fun r result => forall payload,
    find isnan (row v r) = Some payload -> result = payload)
    (seq 0 (row_count v)) (maximum_rows64 v).
Proof. apply mapped_contract. intros r _. apply max_abs_nan. Qed.

Theorem complex_rows_bound real imaginary :
  column_count real = column_count imaginary ->
  Forall2 (fun r result =>
    finite result -> INR (column_count real + 1) * u < 1 ->
    let p := combine (row real r) (row imaginary r) in
    Rabs (B result - total (map complex_exact (pairs p))) <=
      gamma (column_count real + 1) * total (map complex_exact (pairs p)) +
      (1 + gamma (column_count real)) * INR (column_count real) * (2 * lambda))
    (seq 0 (row_count real)) (complex_rows64 real imaginary).
Proof.
  intros Shape. apply mapped_contract. intros r _ F H. cbv zeta.
  pose proof (complex_bound (combine (row real r) (row imaginary r)) F) as Bound.
  rewrite combine_length, !row_length, <- Shape, Nat.min_id in Bound.
  now apply Bound.
Qed.
