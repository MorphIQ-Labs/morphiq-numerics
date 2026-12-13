(** [DoubleWord::from_parts] (double_word/kernel.rs) returns its words exactly
    when both are finite and [hi = RN(hi + lo)], and [None] otherwise. *)

From Coq Require Import Reals ZArith Lia Lra Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64.

Open Scope R_scope.

(** IEEE [==]: false when either is a NaN. *)
Definition ieee_eq (x y : f64) : bool :=
  match Bcompare 53 1024 x y with Some Eq => true | _ => false end.

(** [(hi + lo == hi && hi.is_finite() && lo.is_finite()).then_some(..)]. *)
Definition from_parts64 (hi lo : f64) : option (f64 * f64) :=
  if ieee_eq (fadd hi lo) hi && is_finite 53 1024 hi && is_finite 53 1024 lo then Some (hi, lo)
  else None.

Lemma ieee_eq_finite x y : finite x -> finite y -> (ieee_eq x y = true <-> B x = B y).
Proof.
  intros Fx Fy. unfold ieee_eq. rewrite Bcompare_correct by assumption.
  destruct (Rcompare_spec (B x) (B y)); split; intros; try discriminate; try reflexivity; lra.
Qed.

(** For finite words the comparison holds exactly on double words, overflowing
    sums included: they are not double words and compare unequal. *)
Lemma sum_compares_equal hi lo : finite hi -> finite lo ->
  (ieee_eq (fadd hi lo) hi = true <-> B hi = rndF (B hi + B lo)).
Proof.
  intros Fh Fl.
  pose proof (Bplus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE hi lo Fh Fl) as C.
  change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp emin prec) in C.
  change (round_mode mode_NE) with (Znearest ne) in C.
  assert (Hb : Rabs (B hi) < bpow radix2 1024) by apply abs_B2R_lt_emax.
  fold (fadd hi lo) in C. unfold fadd in *.
  destruct (Rlt_bool_spec (Rabs (rndF (B hi + B lo))) (bpow radix2 1024)) as [L | Over].
  - destruct C as [V [F _]]. change (b64_plus mode_NE hi lo) with (Bplus 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE hi lo).
    rewrite (ieee_eq_finite _ _ F Fh), V. split; intros H; symmetry; exact H.
  - destruct C as [Inf _].
    change (b64_plus mode_NE hi lo) with (Bplus 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE hi lo).
    split; intros H; exfalso.
    + unfold ieee_eq in H.
      destruct (Bplus 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE hi lo) as [s | s | s p Hp | s m e He];
        cbn in Inf; unfold binary_overflow, overflow_to_inf in Inf; try discriminate Inf.
      destruct hi as [h | h | h ph Hph | h mh eh Heh]; try discriminate Fh; destruct s; try destruct h;
        discriminate H.
    + rewrite <- H in Over. lra.
Qed.

Theorem from_parts_some hi lo w : from_parts64 hi lo = Some w <->
  finite hi /\ finite lo /\ B hi = rndF (B hi + B lo) /\ w = (hi, lo).
Proof.
  unfold from_parts64. split.
  - destruct (ieee_eq (fadd hi lo) hi && is_finite 53 1024 hi && is_finite 53 1024 lo) eqn:E; [ | discriminate].
    intros H. injection H as <-.
    apply andb_true_iff in E as [E Fl]. apply andb_true_iff in E as [E Fh].
    split; [exact Fh | split; [exact Fl | split; [ | reflexivity]]].
    apply sum_compares_equal; assumption.
  - intros [Fh [Fl [V ->]]].
    assert (Fh' : is_finite 53 1024 hi = true) by exact Fh.
    assert (Fl' : is_finite 53 1024 lo = true) by exact Fl.
    rewrite (proj2 (sum_compares_equal hi lo Fh Fl) V), Fh', Fl'. reflexivity.
Qed.

Theorem from_parts_none hi lo :
  from_parts64 hi lo = None <-> ~ (finite hi /\ finite lo /\ B hi = rndF (B hi + B lo)).
Proof.
  destruct (from_parts64 hi lo) as [w | ] eqn:E; split.
  - discriminate.
  - intros H. exfalso. apply from_parts_some in E as [Fh [Fl [V _]]]. apply H. auto.
  - intros _ [Fh [Fl V]].
    pose proof (proj2 (from_parts_some hi lo (hi, lo)) (conj Fh (conj Fl (conj V eq_refl)))).
    congruence.
  - reflexivity.
Qed.
