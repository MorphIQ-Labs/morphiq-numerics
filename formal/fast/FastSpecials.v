(** Result values of the bounded elementary entries outside their
    approximation domains ([docs/fast.md], [docs/fast_ln.md]): the bounded
    exponentials at the signed zeros, and the bounded logarithm on every
    argument that is not a positive finite number other than one. *)
From Coq Require Import Reals ZArith Lia Lra Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 Encodings.
Require Import ExpFast Exp2 Ln1pReduction LnEntry FastLn FastExp FastExpQuadratic.
Open Scope R_scope.

(** [exp(±0)] is exactly [+1] (its word, [fast_one_value]), whatever the
    strong owner returns. *)
Theorem fast_exp_zeros (negative : bool) strong_result :
  bits_of_b64 (fast_exp_public64 (B754_zero 53 1024 negative) strong_result)
  = 4607182418800017408%Z.
Proof. destruct negative; vm_compute; reflexivity. Qed.

Theorem fast_exp_coarse_zeros (negative : bool) strong_result :
  bits_of_b64 (fast_exp_coarse_public64 (B754_zero 53 1024 negative) strong_result)
  = 4607182418800017408%Z.
Proof. destruct negative; vm_compute; reflexivity. Qed.

Theorem fast_one_value : B (b64_of_bits 4607182418800017408) = 1.
Proof.
  rewrite (bits_val 4607182418800017408 false 4503599627370496 52 eq_refl).
  cbn [SpecFloat.cond_Zopp]. replace ((2:R) ^ 52) with 4503599627370496 by ring. field.
Qed.

(** Zeros, negative numbers, infinities, NaNs and one: the bounded logarithm
    returns the word the strong entry [ln_entry] returns. *)
Theorem fast_ln_outside_domain x : ~ (finite x /\ 0 < B x /\ B x <> 1) ->
  fast_ln_public64 x = ln_entry x.
Proof.
  intros Outside. unfold fast_ln_public64, ln_entry.
  destruct (is_nan 53 1024 x) eqn:Nan; [reflexivity | ].
  destruct (flt x c_zero) eqn:Neg; [reflexivity | ].
  destruct (lf_eq x c_zero) eqn:Zero; [reflexivity | ].
  destruct (lf_infinite x) eqn:Inf; [reflexivity | ].
  (* The two models name the constant one separately; the comparison agrees. *)
  assert (Same : lf_eq x Ln1pReduction.c_one = lf_eq x ExpFast.c_one)
    by (destruct x as [[] | [] | | [] ? ? ?]; reflexivity).
  rewrite Same. destruct (lf_eq x ExpFast.c_one) eqn:One; [reflexivity | exfalso].
  apply Outside.
  assert (Fx : finite x) by (destruct x; try reflexivity; discriminate).
  split; [exact Fx | ].
  assert (P : 0 <= B x).
  { apply (proj1 (flt_false _ _ Fx c_zero_finite)) in Neg. rewrite c_zero_val in Neg. exact Neg. }
  assert (NZ : B x <> 0).
  { intros E. assert (T : lf_eq x c_zero = true).
    { apply lf_eq_ok; [exact Fx | exact c_zero_finite | rewrite c_zero_val; exact E]. }
    congruence. }
  split; [lra | ].
  intros E. assert (T : lf_eq x ExpFast.c_one = true).
  { apply lf_eq_ok; [exact Fx | exact ExpFast.c_one_finite | rewrite ExpFast.c_one_val, E].
    replace ((2:R) ^ 52) with 4503599627370496 by ring. field. }
  congruence.
Qed.
