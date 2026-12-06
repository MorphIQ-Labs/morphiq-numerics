(** Maximum magnitude by unsigned order on sign-cleared binary64 encodings.
    Integer maxima may be regrouped; original NaN payload order is restored
    from the original row, never inferred from the largest NaN encoding. *)
From Coq Require Import Reals ZArith Lia Lra Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 UlpOps Reduce.
Import ListNotations.
Open Scope Z_scope.

Definition positive_word (n : Z) : Prop := 0 <= n < 2 ^ 63.
Definition peak (xs : list Z) (initial : Z) : Z :=
  fold_left (fun m n => Z.max m (magnitude n)) xs initial.
Definition encoding_maximum (xs : list Z) : Z :=
  let m := peak xs 0 in
  if u_isnan m then
    match find u_isnan xs with Some n => n | None => 9221120237041090560 end
  else m.

Lemma positive_is_word n : positive_word n -> word n.
Proof. unfold positive_word, word. intros; lia. Qed.

Lemma positive_sign n : positive_word n -> Z.testbit n 63 = false.
Proof.
  intros P. pose proof (sign_fields n (positive_is_word n P)) as S.
  pose proof (magnitude_range n) as M.
  unfold positive_word in P. destruct (Z.testbit n 63); [lia | reflexivity].
Qed.

Lemma positive_magnitude n : positive_word n -> magnitude n = n.
Proof. unfold positive_word, magnitude. intros P. apply Z.mod_small. exact P. Qed.

Lemma positive_ordered n : positive_word n -> u_ordered n = n.
Proof.
  intros P. rewrite ordered_eq, (positive_sign n P), (positive_magnitude n P).
  reflexivity.
Qed.

Lemma magnitude_fields_same n :
  u_exponent (magnitude n) = u_exponent n /\ trail (magnitude n) = trail n.
Proof.
  pose proof (magnitude_fields (magnitude n)) as M.
  rewrite (positive_magnitude (magnitude n) (magnitude_range n)) in M.
  pose proof (magnitude_fields n) as N.
  pose proof (trail_range n) as T.
  pose proof (trail_range (magnitude n)) as U.
  assert (E : u_exponent (magnitude n) = u_exponent n) by lia.
  split; [exact E | rewrite E in M; lia].
Qed.

Lemma magnitude_nan n : u_isnan (magnitude n) = u_isnan n.
Proof.
  destruct (magnitude_fields_same n) as [E T].
  rewrite !isnan_eq, E, T. reflexivity.
Qed.

Lemma magnitude_finite n : word n -> finite (b64_of_bits n) ->
  finite (b64_of_bits (magnitude n)).
Proof.
  intros W F. apply (word_finite _ (positive_is_word _ (magnitude_range n))).
  rewrite (proj1 (magnitude_fields_same n)).
  now apply (word_finite n W).
Qed.

Lemma magnitude_value n : word n -> finite (b64_of_bits n) ->
  B (b64_of_bits (magnitude n)) = Rabs (B (b64_of_bits n)).
Proof.
  intros W F.
  pose proof (proj1 (word_finite n W) F) as E.
  destruct (magnitude_fields_same n) as [ME MT].
  rewrite (proj2 (word_value n W E)).
  rewrite (proj2 (word_value (magnitude n)
    (positive_is_word _ (magnitude_range n)) ltac:(rewrite ME; exact E))).
  rewrite (positive_sign _ (magnitude_range n)), ME, MT.
  cbn [signed]. symmetry. apply Rabs_signed.
  - apply trail_range.
  - exact (proj1 (exponent_range n)).
Qed.

Lemma positive_nan n : positive_word n ->
  (u_isnan n = true <-> u_infinity < n).
Proof.
  intros P. rewrite isnan_eq, andb_true_iff, Z.eqb_eq, negb_true_iff, Z.eqb_neq.
  pose proof (magnitude_fields n) as M.
  rewrite (positive_magnitude n P) in M.
  pose proof (exponent_range n) as E. pose proof (trail_range n) as T.
  change u_infinity with (2047 * 2 ^ 52). lia.
Qed.

Lemma positive_max a b : positive_word a -> positive_word b ->
  positive_word (Z.max a b).
Proof.
  intros A B. destruct (Z.max_spec a b) as [[_ E] | [_ E]]; now rewrite E.
Qed.

Lemma maximum_nan a b : positive_word a -> positive_word b ->
  u_isnan (Z.max a b) = u_isnan a || u_isnan b.
Proof.
  intros A B. apply eq_true_iff_eq.
  rewrite (positive_nan _ (positive_max a b A B)), orb_true_iff,
    (positive_nan a A), (positive_nan b B).
  destruct (Z.max_spec a b) as [[L E] | [L E]]; rewrite E; lia.
Qed.

Lemma maximum_finite a b : finite (b64_of_bits a) -> finite (b64_of_bits b) ->
  finite (b64_of_bits (Z.max a b)).
Proof.
  intros A B. destruct (Z.max_spec a b) as [[_ E] | [_ E]]; now rewrite E.
Qed.

Lemma positive_value_le a b : positive_word a -> positive_word b ->
  finite (b64_of_bits a) -> finite (b64_of_bits b) ->
  a <= b -> (B (b64_of_bits a) <= B (b64_of_bits b))%R.
Proof.
  intros A B Fa Fb L. destruct (Z.eq_dec a b) as [-> | N]; [lra | ].
  apply Rlt_le. apply ordered_value_lt; try assumption; try now apply positive_is_word.
  rewrite (positive_ordered a A), (positive_ordered b B). lia.
Qed.

Lemma maximum_value a b : positive_word a -> positive_word b ->
  finite (b64_of_bits a) -> finite (b64_of_bits b) ->
  B (b64_of_bits (Z.max a b)) = Rmax (B (b64_of_bits a)) (B (b64_of_bits b)).
Proof.
  intros A B Fa Fb. destruct (Z.max_spec a b) as [[L E] | [L E]]; rewrite E.
  - symmetry. apply Rmax_right. apply positive_value_le; auto; lia.
  - symmetry. apply Rmax_left. apply positive_value_le; auto.
Qed.

Lemma positive_value_injective a b : positive_word a -> positive_word b ->
  finite (b64_of_bits a) -> finite (b64_of_bits b) ->
  B (b64_of_bits a) = B (b64_of_bits b) -> a = b.
Proof.
  intros A B Fa Fb E.
  assert (C : Rcompare (B2R 53 1024 (b64_of_bits a))
    (B2R 53 1024 (b64_of_bits b)) = Eq) by (now apply Rcompare_Eq).
  rewrite (u_ordered_compare a b (positive_is_word a A) (positive_is_word b B) Fa Fb),
    (positive_ordered a A), (positive_ordered b B) in C.
  now apply Z.compare_eq in C.
Qed.

Lemma peak_first n xs : peak (n :: xs) 0 = peak xs (magnitude n).
Proof.
  cbn [peak fold_left]. rewrite Z.max_r; [reflexivity | exact (proj1 (magnitude_range n))].
Qed.

Lemma peak_positive xs : forall m, positive_word m -> positive_word (peak xs m).
Proof.
  induction xs as [|n xs IH]; intros m M; [exact M | ].
  cbn [peak fold_left]. apply IH, positive_max; [exact M | apply magnitude_range].
Qed.

Lemma peak_nan xs : forall m, positive_word m ->
  u_isnan (peak xs m) = u_isnan m || existsb u_isnan xs.
Proof.
  induction xs as [|n xs IH]; intros m M; cbn [peak fold_left existsb].
  - now rewrite orb_false_r.
  - rewrite IH by (apply positive_max; [exact M | apply magnitude_range]).
    rewrite maximum_nan by (assumption || apply magnitude_range).
    rewrite magnitude_nan, orb_assoc. reflexivity.
Qed.

Lemma peak_finite xs : Forall (fun n => word n /\ finite (b64_of_bits n)) xs ->
  forall m, finite (b64_of_bits m) -> finite (b64_of_bits (peak xs m)).
Proof.
  intros H. induction H as [|n xs [W F] H IH]; intros m M; cbn [peak fold_left].
  - exact M.
  - apply IH, maximum_finite; [exact M | now apply magnitude_finite].
Qed.

Lemma peak_value xs : Forall (fun n => word n /\ finite (b64_of_bits n)) xs ->
  forall m, positive_word m -> finite (b64_of_bits m) ->
  B (b64_of_bits (peak xs m)) =
    fold_left (fun total n => Rmax total (Rabs (B (b64_of_bits n)))) xs (B (b64_of_bits m)).
Proof.
  intros H. induction H as [|n xs [W F] H IH]; intros m M Fm; cbn [peak fold_left].
  - reflexivity.
  - rewrite IH.
    + rewrite maximum_value by
        (assumption || apply magnitude_range || now apply magnitude_finite).
      now rewrite magnitude_value by assumption.
    + apply positive_max; [exact M | apply magnitude_range].
    + apply maximum_finite; [exact Fm | now apply magnitude_finite].
Qed.

Theorem encoding_maximum_finite xs :
  Forall (fun n => word n /\ finite (b64_of_bits n)) xs ->
  positive_word (encoding_maximum xs) /\
  finite (b64_of_bits (encoding_maximum xs)) /\
  B (b64_of_bits (encoding_maximum xs)) =
    fold_left (fun total n => Rmax total (Rabs (B (b64_of_bits n)))) xs 0%R.
Proof.
  intros H. assert (P : positive_word 0) by (unfold positive_word; lia).
  assert (F : finite (b64_of_bits 0)) by exact zero_finite.
  pose proof (peak_finite xs H 0 F) as Fin.
  assert (N : u_isnan (peak xs 0) = false).
  { rewrite <- (word_nan _ (positive_is_word _ (peak_positive xs 0 P))).
    destruct (b64_of_bits (peak xs 0)); cbn in *; congruence. }
  unfold encoding_maximum. rewrite N. split; [now apply peak_positive | ].
  split; [exact Fin | ]. rewrite peak_value by assumption.
  reflexivity.
Qed.

Theorem encoding_maximum_nan xs n : find u_isnan xs = Some n -> encoding_maximum xs = n.
Proof.
  intros H. assert (E : existsb u_isnan xs = true).
  { apply existsb_exists. exists n. now apply find_some in H. }
  unfold encoding_maximum. rewrite peak_nan by (unfold positive_word; lia).
  rewrite E, orb_true_r, H. reflexivity.
Qed.

Lemma peak_lower xs : forall m, m <= peak xs m.
Proof.
  induction xs as [|n xs IH]; intros m; cbn [peak fold_left]; [lia | ].
  eapply Z.le_trans; [apply Z.le_max_l | apply IH].
Qed.

Lemma peak_member xs n : In n xs -> forall m, magnitude n <= peak xs m.
Proof.
  induction xs as [|a xs IH]; intros H m; [contradiction | ].
  cbn [peak fold_left]. destruct H as [-> | H].
  - eapply Z.le_trans; [apply Z.le_max_r | apply peak_lower].
  - now apply IH.
Qed.

Theorem encoding_maximum_infinity xs n :
  existsb u_isnan xs = false -> In n xs -> magnitude n = u_infinity ->
  encoding_maximum xs = u_infinity.
Proof.
  intros N Inx M. assert (P : positive_word 0) by (unfold positive_word; lia).
  pose proof (peak_positive xs 0 P) as Pos.
  pose proof (peak_nan xs 0 P) as Nan. rewrite N in Nan.
  change (u_isnan 0) with false in Nan. cbn in Nan.
  assert (Hi : peak xs 0 <= u_infinity).
  { destruct (Z_le_gt_dec (peak xs 0) u_infinity) as [Hi | Gt]; [exact Hi | ].
    assert (Bad : u_isnan (peak xs 0) = true) by (apply (positive_nan _ Pos); lia).
    congruence. }
  pose proof (peak_member xs n Inx 0) as Lo.
  assert (E : peak xs 0 = u_infinity) by (rewrite M in Lo; lia).
  unfold encoding_maximum. rewrite Nan. exact E.
Qed.

Theorem encoding_maximum_empty : encoding_maximum [] = 0.
Proof. reflexivity. Qed.

(** No floating-point reassociation is used: integer selection is associative. *)
Theorem maximum_encoding_associative a b c :
  Z.max a (Z.max b c) = Z.max (Z.max a b) c.
Proof. apply Z.max_assoc. Qed.
