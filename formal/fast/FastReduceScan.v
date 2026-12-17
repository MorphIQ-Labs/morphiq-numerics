(** Uncertified-output selection without ordered recomputation.

    Every fixed-graph term is a square, a sum of two squares, or the
    positive-zero padding. When not NaN, such a value has a clear sign bit, and
    adding two of them never creates a NaN. A NaN tree output therefore has a
    NaN term, so the ordered owner's total is NaN too and the owner returns
    its first original NaN ([first_nan], the model of Rust's [nan_result]) or
    the canonical NaN. [pair_scan_entry] and [complex_scan_entry] select that
    scan directly and keep the ordered owner only for an infinite tree output
    (Rust [fast::reduce::pair_fallback], [pair_row_fallback],
    [complex_row_fallback]). They equal [pair_entry] and [complex_entry], so
    every theorem stated about those entries applies unchanged. *)
From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 Reduce Energy.
Require Import FastReduceBinary FastReduceEntry.
Import ListNotations.

(** Not NaN, with a clear sign bit: [+0], positive, or [+inf]. *)
Definition nn (v : f64) := isnan v = false /\ Bsign 53 1024 v = false.

Lemma finite_not_nan v : is_finite 53 1024 v=true -> is_nan 53 1024 v=false.
Proof. destruct v; easy. Qed.

Lemma zero_nn : nn zero.
Proof. split; vm_compute; reflexivity. Qed.

Lemma finite_positive_nonnegative m e H :
  0 <= B2R 53 1024 (B754_finite 53 1024 false m e H).
Proof. apply F2R_ge_0. simpl. apply Pos2Z.is_nonneg. Qed.

Lemma overflow_positive v : B2FF 53 1024 v = binary_overflow 53 1024 mode_NE false -> nn v.
Proof. destruct v as [s|s|s p H|s m e H]; cbn; intros E; try discriminate. now injection E as ->. Qed.

Lemma fadd_nn a b : nn a -> nn b -> nn (fadd a b).
Proof.
  intros [Na Sa] [Nb Sb].
  destruct a as [sa|sa|sa pa Ha|sa ma ea Ha]; cbn in Na, Sa; try discriminate; subst sa;
  destruct b as [sb|sb|sb pb Hb|sb mb eb Hb]; cbn in Nb, Sb; try discriminate; subst sb;
  try (split; reflexivity).
  unfold fadd, b64_plus.
  pose proof (Bplus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE
    (B754_finite 53 1024 false ma ea Ha) (B754_finite 53 1024 false mb eb Hb) eq_refl eq_refl) as C.
  destruct Rlt_bool.
  - destruct C as [_ [F S]]. split.
    + exact (finite_not_nan _ F).
    + pose proof (finite_positive_nonnegative ma ea Ha) as Pa.
      pose proof (finite_positive_nonnegative mb eb Hb) as Pb.
      destruct (Rcompare_spec (B2R 53 1024 (B754_finite 53 1024 false ma ea Ha) +
        B2R 53 1024 (B754_finite 53 1024 false mb eb Hb)) 0);
        first [exfalso; lra | rewrite S; reflexivity].
  - exact (overflow_positive _ (proj1 C)).
Qed.

Lemma square_nn a : isnan (fmul a a) = false -> nn (fmul a a).
Proof.
  intros N. split; [exact N | ].
  pose proof (Bmult_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE a a) as C.
  unfold fmul, b64_mult, isnan in *.
  destruct Rlt_bool.
  - rewrite (proj2 (proj2 C) N). apply xorb_nilpotent.
  - rewrite xorb_nilpotent in C. exact (proj2 (overflow_positive _ C)).
Qed.

Lemma square_nan a : isnan (fmul a a) = true -> isnan a = true.
Proof.
  intros N. destruct (isnan a) eqn:A; [reflexivity | exfalso].
  pose proof (Bmult_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE a a) as C.
  unfold fmul, b64_mult, isnan in *.
  destruct a as [s|s|s p H|s m e H].
  - revert N; destruct s; vm_compute; intros N; discriminate N.
  - revert N; destruct s; vm_compute; intros N; discriminate N.
  - discriminate A.
  - destruct Rlt_bool.
    + destruct C as [_ [F _]]. cbn [is_finite andb] in F.
      rewrite (finite_not_nan _ F) in N. discriminate.
    + rewrite xorb_nilpotent in C. destruct (overflow_positive _ C) as [M _].
      unfold isnan in M. congruence.
Qed.

Lemma distance_term_nn p : isnan (distance_term64 p) = false -> nn (distance_term64 p).
Proof. apply square_nn. Qed.

Lemma complex_term_nn p : isnan (complex_term64 p) = false -> nn (complex_term64 p).
Proof.
  unfold complex_term64. intros N. apply fadd_nn; apply square_nn.
  - destruct (isnan (fmul (fst p) (fst p))) eqn:A; [|reflexivity].
    now rewrite (fadd_nan_l _ _ A) in N.
  - destruct (isnan (fmul (snd p) (snd p))) eqn:A; [|reflexivity].
    now rewrite (fadd_nan_r _ _ A) in N.
Qed.

Lemma square64_nn y : isnan (square64 y) = false -> nn (square64 y).
Proof. apply square_nn. Qed.

(** Forward invariants of the fixed graph. *)
Lemma evaluate_nn {A} (term : A->f64) t :
  all (fun a=>nn (term a)) t -> nn (evaluate term t).
Proof.
  induction t as [|a|l IHl r IHr]; cbn [evaluate all]; [intros _; exact zero_nn | auto | ].
  intros [L R]. apply fadd_nn; auto.
Qed.

Lemma tfeed_all {A} (P : A->Prop) xs :
  forall i s, (forall r, all P (s r)) -> Forall P xs -> forall r, all P (tfeed i xs s r).
Proof.
  induction xs as [|a rest IH]; intros i s S F; cbn [tfeed]; [exact S | ].
  inversion F as [|? ? Pa Rest]; subst. apply IH; [ | exact Rest].
  intros r. unfold tupdate. destruct (Z.eqb r (i mod 32)); cbn [all]; auto.
Qed.

Lemma tmerge_all {A} (P : A->Prop) (s : tstate A) :
  (forall r, all P (s r)) -> forall levels start, all P (tmerge levels s start).
Proof. intros S levels. induction levels; intros start; cbn [tmerge all]; auto. Qed.

Theorem core_nan_term {A} (term : A->f64) xs :
  (forall a, isnan (term a)=false -> nn (term a)) ->
  isnan (core term xs)=true -> existsb (fun a=>isnan (term a)) xs=true.
Proof.
  intros T N. destruct (existsb (fun a=>isnan (term a)) xs) eqn:E; [reflexivity | exfalso].
  assert (All : Forall (fun a=>nn (term a)) xs).
  { apply Forall_forall. intros a I. apply T.
    destruct (isnan (term a)) eqn:Na; [ | reflexivity].
    assert (existsb (fun a=>isnan (term a)) xs=true) by (apply existsb_exists; eauto).
    congruence. }
  assert (Tn : nn (core term xs)).
  { unfold core, reduction_tree. apply evaluate_nn, tmerge_all.
    apply tfeed_all; [intros r; exact I | exact All]. }
  destruct Tn as [Tn _]. congruence.
Qed.

(** The ordered owners' NaN results. *)
Definition scan_nan (x y : list f64) : f64 :=
  match first_nan x y with Some v => v | None => canonical_nan end.

Lemma terms_nan_term term l :
  existsb (fun p=>isnan (term p)) l=true -> isnan (terms64 term l)=true.
Proof.
  destruct l as [|a l]; [discriminate | ]. cbn [terms64 existsb]. intros H.
  apply fold_fadd_nan. apply orb_true_iff in H as [H|H]; [left; exact H | right].
  apply existsb_exists in H as [p [I N]]. apply existsb_exists.
  exists (term p). split; [apply in_map, I | exact N].
Qed.

Lemma energy_scan term xs :
  existsb (fun p=>isnan (term p)) xs=true ->
  energy64 term xs=scan_nan (map fst xs) (map snd xs).
Proof. intros H. unfold energy64, defined, scan_nan. now rewrite (terms_nan_term term xs H). Qed.

Theorem distance_owner_scan xs : isnan (D64 xs)=true ->
  distance64 xs=scan_nan (map fst xs) (map snd xs).
Proof. intros N. apply energy_scan, (core_nan_term _ _ distance_term_nn N). Qed.

Theorem complex_owner_scan xs : isnan (C64 xs)=true ->
  complex64 xs=scan_nan (map fst xs) (map snd xs).
Proof. intros N. apply energy_scan, (core_nan_term _ _ complex_term_nn N). Qed.

Lemma first_nan_self ys : first_nan ys ys=first_nan ys [].
Proof.
  induction ys as [|a ys IH]; [reflexivity | ]. cbn [first_nan].
  destruct (isnan a); [reflexivity | exact IH].
Qed.

Theorem energy_owner_scan ys : isnan (E64 ys)=true -> sum_squares64 ys=scan_nan ys [].
Proof.
  intros N. pose proof (core_nan_term _ _ square64_nn N) as T.
  apply existsb_exists in T as [y [I Y]]. apply square_nan in Y.
  assert (H : existsb isnan ys=true) by (apply existsb_exists; eauto).
  destruct (first_nan_some ys ys (or_introl H)) as [v V].
  unfold sum_squares64. rewrite (dot_nan ys ys v eq_refl (or_introl H) V).
  unfold scan_nan. rewrite <- first_nan_self, V. reflexivity.
Qed.

(** Native pair storage is interleaved: its first NaN is the pair-order one. *)
Fixpoint interleave (xs : list (f64*f64)) : list f64 :=
  match xs with [] => [] | p :: rest => fst p :: snd p :: interleave rest end.

Theorem interleaved_scan xs :
  scan_nan (interleave xs) []=scan_nan (map fst xs) (map snd xs).
Proof.
  unfold scan_nan. f_equal. induction xs as [|[a b] rest IH]; [reflexivity | ].
  cbn [interleave first_nan map fst snd].
  destruct (isnan a); [reflexivity | ]. destruct (isnan b); [reflexivity | exact IH].
Qed.

(** The implemented selections. *)
Definition pair_scan_entry (xs : list (f64*f64)) : f64*f64 :=
  if length_ok xs then
    let d := D64 xs in
    let e := E64 (map snd xs) in
    if finiteb d && finiteb e then (d,e)
    else
      let ordered := distance_energy64 xs in
      (if finiteb d then d
       else if isnan d then scan_nan (map fst xs) (map snd xs) else fst ordered,
       if finiteb e then e
       else if isnan e then scan_nan (map snd xs) [] else snd ordered)
  else distance_energy64 xs.

Definition complex_scan_entry xs : f64 :=
  if length_ok xs then
    let c := C64 xs in
    if finiteb c then c
    else if isnan c then scan_nan (map fst xs) (map snd xs) else complex64 xs
  else complex64 xs.

Theorem pair_scan_entry_eq xs : pair_scan_entry xs=fast_pair xs.
Proof.
  unfold pair_scan_entry, fast_pair, pair_entry, distance_energy64.
  destruct (length_ok xs); [ | reflexivity]. cbn zeta.
  destruct (finiteb (D64 xs)), (finiteb (E64 (map snd xs))); cbn [andb fst snd]; try reflexivity;
  repeat match goal with
  | |- context [if isnan ?v then _ else _] => destruct (isnan v) eqn:?
  end; f_equal; symmetry;
  first [ now apply distance_owner_scan | now apply energy_owner_scan | reflexivity ].
Qed.

Theorem complex_scan_entry_eq xs : complex_scan_entry xs=fast_complex xs.
Proof.
  unfold complex_scan_entry, fast_complex, complex_entry.
  destruct (length_ok xs); [ | reflexivity]. cbn zeta.
  destruct (finiteb (C64 xs)); [reflexivity | ]. cbn [fst].
  destruct (isnan (C64 xs)) eqn:N; [symmetry; now apply complex_owner_scan | reflexivity].
Qed.

(** The dense predicate may inspect a whole block speculatively. Only its
    Boolean result is used until the first matching block has been chosen. *)
Lemma first_nan_one_append xs ys :
  first_nan (xs ++ ys) [] =
    match first_nan xs [] with Some v => Some v | None => first_nan ys [] end.
Proof.
  induction xs as [|a xs IH]; [reflexivity|].
  cbn [app first_nan]. destruct (isnan a); [reflexivity|exact IH].
Qed.

Lemma first_nan_one_empty xs :
  existsb isnan xs = false -> first_nan xs [] = None.
Proof.
  induction xs as [|a xs IH]; [intros _; reflexivity|].
  cbn [existsb first_nan].
  destruct (isnan a); [discriminate|exact IH].
Qed.

Definition dense_block_scan (blocks : list (list f64)) tail : f64 :=
  match find (existsb isnan) blocks with
  | Some block => scan_nan block []
  | None => scan_nan tail []
  end.

Theorem dense_block_scan_exact blocks tail :
  dense_block_scan blocks tail = scan_nan (concat blocks ++ tail) [].
Proof.
  unfold dense_block_scan, scan_nan.
  induction blocks as [|block rest IH]; [reflexivity|].
  cbn [find concat]. rewrite <- app_assoc, first_nan_one_append.
  destruct (existsb isnan block) eqn:E.
  - destruct (first_nan_some block [] (or_introl E)) as [v V].
    now rewrite V.
  - rewrite (first_nan_one_empty _ E). exact IH.
Qed.

Lemma interleave_append xs ys :
  interleave (xs ++ ys) = interleave xs ++ interleave ys.
Proof. induction xs as [|[a b] rest IH]; cbn; [reflexivity|now rewrite IH]. Qed.

Lemma interleave_block_predicate xs :
  existsb isnan (interleave xs) =
    (existsb isnan (map fst xs) || existsb isnan (map snd xs)).
Proof.
  induction xs as [|[a b] xs IH]; [reflexivity|].
  cbn [interleave existsb map fst snd]. rewrite IH.
  destruct (isnan a), (isnan b),
    (existsb isnan (map fst xs)), (existsb isnan (map snd xs)); reflexivity.
Qed.

(** The OR of two component-block predicates is the interleaved block
    predicate. The first matching block still scans real before imaginary. *)
Theorem dense_paired_block_scan_exact (blocks : list (list (f64*f64))) tail :
  dense_block_scan (map interleave blocks) (interleave tail) =
  scan_nan (map fst (concat blocks ++ tail)) (map snd (concat blocks ++ tail)).
Proof.
  rewrite dense_block_scan_exact.
  assert (Merge : concat (map interleave blocks) = interleave (concat blocks)).
  { induction blocks as [|block rest IH]; cbn [map concat]; [reflexivity|].
    now rewrite interleave_append, IH. }
  rewrite Merge, <- interleave_append.
  apply interleaved_scan.
Qed.

(** A lane marks a column if either component is unordered with itself.
    The least marked lane is the first matching pair. On a miss the next
    block or scalar tail supplies the result. *)
Definition split_lane_scan (block tail : list (f64*f64)) : f64 :=
  match find (fun p => isnan (fst p) || isnan (snd p)) block with
  | Some (a,b) => if isnan a then a else b
  | None => scan_nan (map fst tail) (map snd tail)
  end.

Theorem split_lane_scan_exact block tail :
  split_lane_scan block tail =
  scan_nan (map fst (block ++ tail)) (map snd (block ++ tail)).
Proof.
  unfold split_lane_scan, scan_nan.
  induction block as [|[a b] rest IH]; [reflexivity|].
  cbn [find app map first_nan fst snd].
  destruct (isnan a) eqn:A; [cbn [orb]; now rewrite A|].
  destruct (isnan b); [cbn [orb]; now rewrite A|exact IH].
Qed.
Print Assumptions split_lane_scan_exact.

Print Assumptions core_nan_term.
Print Assumptions pair_scan_entry_eq.
Print Assumptions complex_scan_entry_eq.
Print Assumptions interleaved_scan.
Print Assumptions dense_block_scan_exact.
Print Assumptions dense_paired_block_scan_exact.

(** A leading reference NaN already determines both selected owner outputs,
    independently of the length certificate and every later input. *)
Theorem first_reference_nan_pair x y rest : isnan y = true ->
  fast_pair ((x,y)::rest) = (if isnan x then x else y, y).
Proof.
  intros Y.
  assert (D : finiteb (D64 ((x,y)::rest)) = false).
  { destruct (finiteb (D64 ((x,y)::rest))) eqn:F; [|reflexivity].
    pose proof (D64_original_finite _ F) as H.
    inversion H as [|p ps P T]; subst.
    pose proof (finite_not_nan y (proj2 P)). unfold isnan in Y. congruence. }
  assert (E : finiteb (E64 (map snd ((x,y)::rest))) = false).
  { destruct (finiteb (E64 (map snd ((x,y)::rest)))) eqn:F; [|reflexivity].
    pose proof (E64_original_finite _ F) as H.
    inversion H as [|p ps P T]; subst.
    pose proof (finite_not_nan y P). unfold isnan in Y. congruence. }
  assert (DN : distance64 ((x,y)::rest) = if isnan x then x else y).
  { apply distance_nan.
    - change ((isnan x || isnan y || existsb either_nan rest) = true).
      rewrite Y. now destruct (isnan x).
    - cbn [map fst snd first_nan]. rewrite Y. now destruct (isnan x). }
  assert (EN : sum_squares64 (map snd ((x,y)::rest)) = y).
  { unfold sum_squares64. apply dot_nan; [reflexivity| |].
    - left. cbn [map snd existsb]. now rewrite Y.
    - cbn [map snd first_nan]. now rewrite Y. }
  unfold fast_pair, pair_entry. rewrite D, E.
  destruct (length_ok ((x,y)::rest));
    change (distance_energy64 ((x,y)::rest) = (if isnan x then x else y, y));
    unfold distance_energy64; now rewrite DN, EN.
Qed.
Print Assumptions first_reference_nan_pair.
