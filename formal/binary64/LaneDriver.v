(** The slice drivers above the lane kernels
    ([crates/morphiq-numerics/src/lanes/mod.rs] and the kernels' own slice
    engines).

    A driver cuts its input into consecutive segments and writes each from one
    chunk of a kernel, padded where the segment is shorter than the chunk, or
    from the scalar function.  Each chunk theorem says that lane [i] holds the
    scalar function of input [i], so the slice holds the scalar function of
    every input, for every segmentation: every choice of widths, backends,
    packets and remainders ([drive_ok]).  [drive_opt_ok] is the same for a
    kernel that can refuse a chunk, as the tridiagonal solver does.

    What this does not prove is that a Rust driver is such a segmentation:
    that it writes each output from its own input.  The internal cross-check
    compares the public slice functions with [drive], and the lane tests run
    every short length at several offsets. *)

From Coq Require Import List Arith Lia.
Import ListNotations.

Lemma map_nth_seq {A B} (g : A -> B) (d : A) (l : list A) :
  map (fun i => g (nth i l d)) (seq 0 (length l)) = map g l.
Proof.
  induction l as [ | a l IH]; [reflexivity | ].
  cbn [length seq map nth]. f_equal. rewrite <- seq_shift, map_map. exact IH.
Qed.

Lemma nth_firstn_lt {A} (l : list A) : forall n i d,
  (i < n)%nat -> nth i (firstn n l) d = nth i l d.
Proof.
  induction l as [ | a l IH]; intros [ | n] [ | i] d H; cbn; try reflexivity; try lia.
  apply IH. lia.
Qed.

(** * A kernel that always answers *)

Section Total.
  Context {A B : Type} (f : A -> B) (pad : A).
  (** [kernel w x i] is lane [i] of the width-[w] chunk on the inputs [x]. *)
  Variable kernel : nat -> (nat -> A) -> nat -> B.

  (** A segment: the chunk's width and how many of its lanes are inputs.  A
      partly filled chunk has [used < width]; its other lanes hold padding. *)
  Record segment := Segment { width : nat; used : nat }.

  Definition taken (s : segment) : nat := Nat.min (used s) (width s).

  Definition chunk (s : segment) (xs : list A) : list B :=
    map (kernel (width s) (fun j => nth j xs pad)) (seq 0 (length (firstn (taken s) xs))).

  (** The segments in order, then the scalar function on what is left.  A
      scalar element in the middle is a chunk of width one. *)
  Fixpoint drive (plan : list segment) (xs : list A) : list B :=
    match plan with
    | [] => map f xs
    | s :: r => chunk s xs ++ drive r (skipn (taken s) xs)
    end.

  Hypothesis kernel_ok : forall w x i, (i < w)%nat -> kernel w x i = f (x i).

  Lemma chunk_ok s xs : chunk s xs = map f (firstn (taken s) xs).
  Proof.
    unfold chunk. rewrite <- (map_nth_seq f pad (firstn (taken s) xs)).
    apply map_ext_in. intros i Hi. apply in_seq in Hi.
    assert (Hn : (i < taken s)%nat).
    { pose proof (firstn_le_length (taken s) xs). lia. }
    rewrite kernel_ok; [ | unfold taken in Hn; lia].
    rewrite nth_firstn_lt by exact Hn. reflexivity.
  Qed.

  Theorem drive_ok plan : forall xs, drive plan xs = map f xs.
  Proof.
    induction plan as [ | s plan IH]; intros xs; cbn [drive]; [reflexivity | ].
    rewrite chunk_ok, IH, <- map_app, firstn_skipn. reflexivity.
  Qed.
End Total.

(** The cascade of [lanes::map]: every whole chunk of each width the CPU has,
    widest first. *)
Fixpoint cascade (widths : list nat) (n : nat) : list segment :=
  match widths with
  | [] => []
  | w :: r => repeat (Segment w w) (n / w) ++ cascade r (n mod w)
  end.

(** * A kernel that can refuse *)

Section Partial.
  Context {A B : Type} (f : A -> option B).
  (** A chunk refuses or returns every lane. *)
  Variable kernel : nat -> (nat -> A) -> option (nat -> B).
  Variable pad : A.

  Fixpoint all (xs : list A) : option (list B) :=
    match xs with
    | [] => Some []
    | x :: r => match f x, all r with
                | Some y, Some ys => Some (y :: ys)
                | _, _ => None
                end
    end.

  (** Whole chunks only, as the solver takes them; a width that does not fit is
      skipped.  What is left is the scalar function's. *)
  Fixpoint drive_opt (plan : list nat) (xs : list A) : option (list B) :=
    match plan with
    | [] => all xs
    | w :: r =>
        if (w <=? length xs)%nat then
          match kernel w (fun j => nth j xs pad), drive_opt r (skipn w xs) with
          | Some out, Some rest => Some (map out (seq 0 w) ++ rest)
          | _, _ => None
          end
        else drive_opt r xs
    end.

  Hypothesis kernel_some : forall w x out,
    kernel w x = Some out -> forall j, (j < w)%nat -> f (x j) = Some (out j).
  Hypothesis kernel_none : forall w x,
    kernel w x = None -> exists j, (j < w)%nat /\ f (x j) = None.

  Lemma all_app a b : all (a ++ b) =
    match all a, all b with Some x, Some y => Some (x ++ y) | _, _ => None end.
  Proof.
    induction a as [ | x a IH]; cbn [app all].
    - destruct (all b); reflexivity.
    - rewrite IH. destruct (f x), (all a), (all b); reflexivity.
  Qed.

  Lemma all_of (g : nat -> B) (l : list A) :
    (forall i, (i < length l)%nat -> f (nth i l pad) = Some (g i)) ->
    all l = Some (map g (seq 0 (length l))).
  Proof.
    revert g. induction l as [ | a l IH]; intros g H; [reflexivity | ].
    cbn [all length seq map].
    pose proof (H 0%nat ltac:(cbn; lia)) as H0. cbn [nth] in H0. rewrite H0.
    rewrite (IH (fun i => g (S i))).
    - rewrite <- seq_shift, map_map. reflexivity.
    - intros i Hi. apply (H (S i)). cbn. lia.
  Qed.

  Lemma all_refuses (l : list A) : forall i,
    (i < length l)%nat -> f (nth i l pad) = None -> all l = None.
  Proof.
    induction l as [ | a l IH]; intros i Hi H; [cbn in Hi; lia | ].
    cbn [all]. destruct i as [ | i]; cbn [nth] in H.
    - rewrite H. reflexivity.
    - cbn in Hi. rewrite (IH i ltac:(lia) H). destruct (f a); reflexivity.
  Qed.

  Theorem drive_opt_ok plan : forall xs, drive_opt plan xs = all xs.
  Proof.
    induction plan as [ | w plan IH]; intros xs; cbn [drive_opt]; [reflexivity | ].
    destruct (w <=? length xs)%nat eqn:Fit; [ | apply IH].
    apply Nat.leb_le in Fit.
    assert (Len : length (firstn w xs) = w) by (apply firstn_length_le; exact Fit).
    assert (Split : all xs = match all (firstn w xs), all (skipn w xs) with
                             | Some a, Some b => Some (a ++ b)
                             | _, _ => None
                             end)
      by (rewrite <- all_app, firstn_skipn; reflexivity).
    rewrite Split, IH.
    destruct (kernel w (fun j => nth j xs pad)) as [out | ] eqn:K.
    - rewrite (all_of out (firstn w xs)); [rewrite Len; reflexivity | ].
      intros i Hi. rewrite Len in Hi. rewrite nth_firstn_lt by exact Hi.
      exact (kernel_some _ _ _ K i Hi).
    - destruct (kernel_none _ _ K) as [j [Hj Ej]].
      rewrite (all_refuses (firstn w xs) j); [reflexivity | rewrite Len; exact Hj | ].
      rewrite nth_firstn_lt by exact Hj. exact Ej.
  Qed.
End Partial.
