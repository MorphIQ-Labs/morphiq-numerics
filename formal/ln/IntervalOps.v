(** [interval::FiniteInterval] (crates/morphiq-numerics/src/interval.rs),
    transcribed on binary64: construction, membership, every operation's
    control flow, outward widening, overflow, the refusals and the endpoint
    zero signs. Each successful operation returns a finite ordered interval
    that contains the exact result for every pair of real arguments inside the
    input intervals; each refusal is characterized.

    The elementary operations use the transcribed [exp] and [ln] kernels, whose
    correct rounding at an endpoint is a hypothesis on the published worst-case
    distance, as in ExpEntry.v and LnEntry.v. [exact::sqrt] is transcribed as
    IEEE 754's square root; that the integer root computes it is
    SqrtAlgorithm.v, and that the hardware instruction does is the target
    assumption of docs/sqrt.md. The real propagation rules are
    FiniteInterval.v's. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 Encodings.
From Binary64 Require FiniteInterval IEEE64Sqrt.
Require Import Exp2 ExpAccurate ExpFast ExpEntry LnEntry.

Open Scope R_scope.

Module FI := Binary64.FiniteInterval.

Notation F := fmtF.
Notation top := (bpow radix2 1024).

(** * The transcription *)

Inductive it_error := InvalidBounds | Domain | Range.

Record interval := Iv { lo : f64; hi : f64 }.

Definition outcome : Type := it_error + interval.

Definition it_zero : f64 := b64_of_bits 0.
Definition it_one : f64 := b64_of_bits 4607182418800017408.   (* 0x3ff0000000000000 *)

(** [f64::next_up] and [f64::next_down]. *)
Lemma it_emax : (3 <= 1024)%Z.
Proof. discriminate. Qed.
Definition it_up (x : f64) : f64 :=
  if is_nan 53 1024 x then x
  else Bsucc 53 1024 eq_refl eq_refl it_emax unop_nan_pl64 x.
Definition it_down (x : f64) : f64 :=
  if is_nan 53 1024 x then x
  else Bpred 53 1024 eq_refl eq_refl it_emax unop_nan_pl64 x.

(** [f64::min] and [f64::max] of non-NaN values. Where the operands are equal
    they have the same bits ([same_bits]), so the choice does not matter. *)
Definition it_min (a b : f64) : f64 := if flt b a then b else a.
Definition it_max (a b : f64) : f64 := if flt a b then b else a.

Definition it_new (l u : f64) : outcome :=
  if is_finite 53 1024 l && is_finite 53 1024 u && fle l u
  then inr (Iv l u) else inl InvalidBounds.

Definition it_point (v : f64) : outcome := it_new v v.

Definition it_contains (i : interval) (v : f64) : bool :=
  fle (lo i) v && fle v (hi i).

Definition it_negated (i : interval) : interval :=
  Iv (b64_opp (hi i)) (b64_opp (lo i)).

Definition it_abs (i : interval) : interval :=
  Iv (if fle it_zero (lo i) then b64_abs (lo i)
      else if fle (hi i) it_zero then b64_abs (hi i) else it_zero)
     (it_max (b64_abs (lo i)) (b64_abs (hi i))).

Definition it_max_zero (a b : f64) : f64 :=
  if lf_eq a it_zero && lf_eq b it_zero then it_zero else it_max a b.

Definition it_maximum (i j : interval) : interval :=
  Iv (it_max_zero (lo i) (lo j)) (it_max_zero (hi i) (hi j)).

Definition outward (l u : f64) : outcome :=
  let l := it_down l in
  let u := it_up u in
  if is_finite 53 1024 l && is_finite 53 1024 u then inr (Iv l u) else inl Range.

Definition it_add (i j : interval) : outcome :=
  outward (fadd (lo i) (lo j)) (fadd (hi i) (hi j)).

Definition it_sub (i j : interval) : outcome :=
  outward (fsub (lo i) (hi j)) (fsub (hi i) (lo j)).

Definition it_hull (r c : interval) : interval :=
  Iv (it_min (lo r) (lo c)) (it_max (hi r) (hi c)).

Definition it_corner (r : outcome) (p : f64) : outcome :=
  match r with
  | inl e => inl e
  | inr r => match outward p p with inl e => inl e | inr c => inr (it_hull r c) end
  end.

Definition it_mul (i j : interval) : outcome :=
  let p0 := fmul (lo i) (lo j) in
  let p1 := fmul (lo i) (hi j) in
  let p2 := fmul (hi i) (lo j) in
  let p3 := fmul (hi i) (hi j) in
  it_corner (it_corner (it_corner (outward p0 p0) p1) p2) p3.

Definition it_div (i j : interval) : outcome :=
  if it_contains j it_zero then inl Domain else
  match outward (fdiv it_one (hi j)) (fdiv it_one (lo j)) with
  | inl e => inl e
  | inr r => it_mul i r
  end.

(** [lower.max(0.0)] on a widened result. *)
Definition it_clamp (r : outcome) : outcome :=
  match r with
  | inl e => inl e
  | inr r => inr (Iv (it_max (lo r) it_zero) (hi r))
  end.

Definition it_square (i : interval) : outcome :=
  let m := it_abs i in
  it_clamp (outward (fmul (lo m) (lo m)) (fmul (hi m) (hi m))).

Definition it_ln (i : interval) : outcome :=
  if fle (lo i) it_zero then inl Domain
  else outward (ln_entry (lo i)) (ln_entry (hi i)).

Definition it_exp (i : interval) : outcome :=
  it_clamp (outward (exp_entry (lo i)) (exp_entry (hi i))).

Definition it_sqrt (i : interval) : outcome :=
  if flt (lo i) it_zero then inl Domain
  else it_clamp (outward (IEEE64Sqrt.fsqrt (lo i)) (IEEE64Sqrt.fsqrt (hi i))).

(** * Statements *)

Definition valid (i : interval) : Prop :=
  finite (lo i) /\ finite (hi i) /\ B (lo i) <= B (hi i).

Definition inside (i : interval) (x : R) : Prop := B (lo i) <= x <= B (hi i).

(** A zero lower endpoint is positive: [outward] never returns [-0] below, so
    the minima and maxima it feeds have one possible bit pattern. *)
Definition lower_zero (x : f64) : Prop := B x = 0 -> Bsign 53 1024 x = false.
Definition upper_zero (x : f64) : Prop := B x = 0 -> Bsign 53 1024 x = true.

(** [r] is a successful, ordered interval containing every value in [P], or the
    refusal [Range]. *)
Definition encloses_or_range (r : outcome) (P : R -> Prop) : Prop :=
  match r with
  | inr r => valid r /\ forall z, P z -> inside r z
  | inl e => e = Range
  end.

Definition largest : R := top - bpow radix2 971.

(** * Constants and comparisons *)

Lemma it_zero_ok : finite it_zero /\ B it_zero = 0 /\ Bsign 53 1024 it_zero = false.
Proof. repeat split. Qed.

Lemma it_one_ok : finite it_one /\ B it_one = 1.
Proof.
  split; [exact (bits_finite 4607182418800017408 false 4503599627370496 (-52) eq_refl) | ].
  unfold it_one. rewrite (bits_val 4607182418800017408 false 4503599627370496 52 eq_refl).
  change ((4503599627370496) / 2 ^ 52 = 1). field.
Qed.

Lemma finite_not_nan x : finite x -> is_nan 53 1024 x = false.
Proof. destruct x; simpl; intros; try reflexivity; discriminate. Qed.

Lemma same_bits (x y : f64) : finite x -> finite y -> B x = B y ->
  (B x = 0 -> Bsign 53 1024 x = Bsign 53 1024 y) -> x = y.
Proof.
  intros Fx Fy E Zs. apply B2R_Bsign_inj; try assumption.
  destruct x as [sx | sx | sx px Hx | sx mx ex Hx]; try discriminate;
    destruct y as [sy | sy | sy py Hy | sy my ey Hy]; try discriminate.
  - apply Zs. reflexivity.
  - exfalso. simpl in E. symmetry in E. apply eq_0_F2R in E. destruct sy; discriminate E.
  - exfalso. simpl in E. apply eq_0_F2R in E. destruct sx; discriminate E.
  - simpl in E |- *.
    assert (Sg : forall (s : bool) (m : positive) (e : Z), if s then F2R (Float radix2 (cond_Zopp s (Zpos m)) e) < 0
                              else 0 < F2R (Float radix2 (cond_Zopp s (Zpos m)) e)).
    { intros s m e. destruct s; [apply F2R_lt_0 | apply F2R_gt_0]; reflexivity. }
    pose proof (Sg sx mx ex) as Sx. pose proof (Sg sy my ey) as Sy. rewrite E in Sx.
    destruct sx, sy; try reflexivity; exfalso; lra.
Qed.

Lemma it_min_ok a b : finite a -> finite b ->
  finite (it_min a b) /\ B (it_min a b) = Rmin (B a) (B b) /\
  (it_min a b = a \/ it_min a b = b).
Proof.
  intros Fa Fb. unfold it_min. destruct (flt b a) eqn:C.
  - apply flt_true in C; try assumption. rewrite Rmin_right by lra. tauto.
  - apply flt_false in C; try assumption. rewrite Rmin_left by lra. tauto.
Qed.

Lemma it_max_ok a b : finite a -> finite b ->
  finite (it_max a b) /\ B (it_max a b) = Rmax (B a) (B b) /\
  (it_max a b = a \/ it_max a b = b).
Proof.
  intros Fa Fb. unfold it_max. destruct (flt a b) eqn:C.
  - apply flt_true in C; try assumption. rewrite Rmax_right by lra. tauto.
  - apply flt_false in C; try assumption. rewrite Rmax_left by lra. tauto.
Qed.

(** The order of the operands of a minimum or maximum cannot change its bits
    when equal zeros agree in sign. *)
Theorem it_min_comm a b : finite a -> finite b ->
  (B a = 0 -> B b = 0 -> Bsign 53 1024 a = Bsign 53 1024 b) ->
  it_min a b = it_min b a.
Proof.
  intros Fa Fb Z. destruct (it_min_ok a b Fa Fb) as [F1 [V1 _]].
  destruct (it_min_ok b a Fb Fa) as [F2 [V2 _]].
  unfold it_min in *. destruct (flt b a) eqn:C, (flt a b) eqn:D; try reflexivity.
  - apply flt_true in C; try assumption. apply flt_true in D; try assumption. lra.
  - apply flt_false in C; try assumption. apply flt_false in D; try assumption.
    apply same_bits; try assumption; [lra | intros H; apply Z; lra].
Qed.

Theorem it_max_comm a b : finite a -> finite b ->
  (B a = 0 -> B b = 0 -> Bsign 53 1024 a = Bsign 53 1024 b) ->
  it_max a b = it_max b a.
Proof.
  intros Fa Fb Z. unfold it_max. destruct (flt a b) eqn:C, (flt b a) eqn:D; try reflexivity.
  - apply flt_true in C; try assumption. apply flt_true in D; try assumption. lra.
  - apply flt_false in C; try assumption. apply flt_false in D; try assumption.
    apply same_bits; try assumption; [lra | intros H; apply Z; lra].
Qed.

(** * The largest finite value *)

Lemma fexp_top : FLT_exp emin prec 1024 = 971%Z.
Proof. reflexivity. Qed.

Lemma pred_top : pred radix2 (FLT_exp emin prec) top = largest.
Proof. unfold largest. rewrite pred_bpow, fexp_top. reflexivity. Qed.

Lemma top_format : F top.
Proof.
  apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
Qed.

Lemma largest_format : F largest.
Proof.
  rewrite <- pred_top. apply generic_format_pred; auto with typeclass_instances. apply top_format.
Qed.

Lemma largest_lt_top : largest < top.
Proof. unfold largest. pose proof (bpow_gt_0 radix2 971). lra. Qed.

Lemma largest_pos : 0 < largest.
Proof.
  unfold largest. assert (bpow radix2 971 < top) by (apply bpow_lt; lia). lra.
Qed.

Lemma format_below_top a : F a -> a < top -> a <= largest.
Proof.
  intros Fa H. rewrite <- pred_top.
  apply pred_ge_gt; auto with typeclass_instances. apply top_format.
Qed.

Lemma format_above_bottom a : F a -> - top < a -> - largest <= a.
Proof.
  intros Fa H. assert (- a <= largest) by (apply format_below_top; [now apply generic_format_opp | lra]).
  lra.
Qed.

Lemma pred_neg_largest : pred radix2 (FLT_exp emin prec) (- largest) = - top.
Proof.
  rewrite pred_opp, <- pred_top, succ_pred; auto with typeclass_instances. apply top_format.
Qed.

(** A finite format value has a finite predecessor exactly when it is above the
    lowest finite value. *)
Lemma pred_finite_iff a : F a -> Rabs a < top ->
  (- top < pred radix2 (FLT_exp emin prec) a <-> - largest < a).
Proof.
  intros Fa Ha. apply Rabs_lt_inv in Ha.
  pose proof (format_above_bottom a Fa (proj1 Ha)) as Low.
  split; intros H.
  - destruct Low as [Low | Low]; [exact Low | ].
    rewrite <- Low, pred_neg_largest in H. lra.
  - assert (P : - largest <= pred radix2 (FLT_exp emin prec) a).
    { apply pred_ge_gt; auto with typeclass_instances.
      apply generic_format_opp, largest_format. }
    pose proof largest_lt_top. lra.
Qed.

Lemma succ_finite_iff a : F a -> Rabs a < top ->
  (succ radix2 (FLT_exp emin prec) a < top <-> a < largest).
Proof.
  intros Fa Ha. pose proof (pred_finite_iff (- a) (generic_format_opp _ _ _ Fa)) as H.
  rewrite Rabs_Ropp in H. specialize (H Ha). rewrite pred_opp in H. split; intros; lra.
Qed.

(** * Rounded results with overflow *)

(** [z] is the binary64 result of rounding the real [e]. *)
Definition rounds (z : f64) (e : R) : Prop :=
  (finite z /\ B z = rndF e /\ Rabs (rndF e) < top) \/
  (z = B754_infinity 53 1024 false /\ top <= rndF e) \/
  (z = B754_infinity 53 1024 true /\ rndF e <= - top).

Lemma rounds_finite z e : finite z -> B z = rndF e -> rounds z e.
Proof.
  intros Fz V. left. repeat split; try assumption. rewrite <- V. apply abs_B2R_lt_emax.
Qed.

Lemma infinity_of z s : B2FF 53 1024 z = F754_infinity s -> z = B754_infinity 53 1024 s.
Proof. destruct z; simpl; intros H; try discriminate. injection H as ->. reflexivity. Qed.

Lemma rounds_overflow z e s :
  B2FF 53 1024 z = binary_overflow 53 1024 mode_NE s ->
  (if s then e <= 0 else 0 <= e) -> top <= Rabs (rndF e) -> rounds z e.
Proof.
  intros Z S H. change (binary_overflow 53 1024 mode_NE s) with (F754_infinity s) in Z.
  apply infinity_of in Z. right. destruct s; [right | left]; split; try assumption.
  - assert (rndF e <= 0).
    { apply round_le_generic; auto with typeclass_instances. apply generic_format_0. }
    rewrite Rabs_left1 in H by assumption. lra.
  - assert (0 <= rndF e).
    { apply round_ge_generic; auto with typeclass_instances. apply generic_format_0. }
    rewrite Rabs_pos_eq in H by assumption. exact H.
Qed.

Lemma sign_value (x : f64) : if Bsign 53 1024 x then B x <= 0 else 0 <= B x.
Proof.
  destruct x as [s | s | s p H | s m e H]; simpl; try (destruct s; lra).
  destruct s; [apply Rlt_le, F2R_lt_0 | apply F2R_ge_0]; simpl; lia.
Qed.

Lemma fadd_rounds x y : finite x -> finite y -> rounds (fadd x y) (B x + B y).
Proof.
  intros Fx Fy.
  pose proof (Bplus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y Fx Fy) as C.
  destruct (Rlt_bool_spec (Rabs (round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (B x + B y))) top) as [H | H].
  - destruct C as [V [Fz _]]. apply rounds_finite; assumption.
  - destruct C as [O S]. apply rounds_overflow with (1 := O); [ | exact H].
    pose proof (sign_value x) as Sx. pose proof (sign_value y) as Sy. rewrite <- S in Sy.
    destruct (Bsign 53 1024 x); lra.
Qed.

Lemma fsub_rounds x y : finite x -> finite y -> rounds (fsub x y) (B x - B y).
Proof.
  intros Fx Fy.
  pose proof (Bminus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y Fx Fy) as C.
  destruct (Rlt_bool_spec (Rabs (round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (B x - B y))) top) as [H | H].
  - destruct C as [V [Fz _]]. apply rounds_finite; assumption.
  - destruct C as [O S]. apply rounds_overflow with (1 := O); [ | exact H].
    pose proof (sign_value x) as Sx. pose proof (sign_value y) as Sy.
    destruct (Bsign 53 1024 x), (Bsign 53 1024 y); try discriminate S; lra.
Qed.

Lemma fmul_rounds x y : finite x -> finite y -> rounds (fmul x y) (B x * B y).
Proof.
  intros Fx Fy.
  pose proof (Bmult_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y) as C.
  destruct (Rlt_bool_spec (Rabs (round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (B x * B y))) top) as [H | H].
  - destruct C as [V [Fz _]]. apply rounds_finite; [ | exact V].
    unfold fmul, b64_mult. rewrite Fz, Fx, Fy. reflexivity.
  - apply rounds_overflow with (1 := C); [ | exact H].
    pose proof (sign_value x) as Sx. pose proof (sign_value y) as Sy.
    destruct (Bsign 53 1024 x), (Bsign 53 1024 y); simpl; nra.
Qed.

Lemma fdiv_rounds x y : finite x -> B y <> 0 -> rounds (fdiv x y) (B x / B y).
Proof.
  intros Fx Ny.
  pose proof (Bdiv_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y Ny) as C.
  destruct (Rlt_bool_spec (Rabs (round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (B x / B y))) top) as [H | H].
  - destruct C as [V [Fz _]]. apply rounds_finite; [ | exact V].
    unfold fdiv, b64_div. rewrite Fz. exact Fx.
  - apply rounds_overflow with (1 := C); [ | exact H].
    pose proof (sign_value x) as Sx. pose proof (sign_value y) as Sy. unfold Rdiv.
    destruct (Bsign 53 1024 y) eqn:Y.
    + assert (/ B y < 0) by (apply Rinv_lt_0_compat; lra).
      destruct (Bsign 53 1024 x); simpl; nra.
    + assert (0 < / B y) by (apply Rinv_0_lt_compat; lra).
      destruct (Bsign 53 1024 x); simpl; nra.
Qed.

(** * Outward neighbours *)

Lemma down_infinities :
  (finite (it_down (B754_infinity 53 1024 false)) /\
   B (it_down (B754_infinity 53 1024 false)) = largest /\
   Bsign 53 1024 (it_down (B754_infinity 53 1024 false)) = false) /\
  is_finite 53 1024 (it_down (B754_infinity 53 1024 true)) = false.
Proof.
  split; [ | reflexivity].
  assert (E : finite (it_down (B754_infinity 53 1024 false)) /\
              B (it_down (B754_infinity 53 1024 false))
              = F2R (Float radix2 9007199254740991 971) /\
              Bsign 53 1024 (it_down (B754_infinity 53 1024 false)) = false).
  { repeat split. }
  destruct E as [Fd [Vd Sd]]. repeat split; try assumption.
  rewrite Vd. unfold F2R, largest. cbn [Fnum Fexp].
  replace top with (bpow radix2 53 * bpow radix2 971) by (rewrite <- bpow_plus; reflexivity).
  change (bpow radix2 53) with 9007199254740992. ring.
Qed.

Lemma up_infinities :
  (finite (it_up (B754_infinity 53 1024 true)) /\
   B (it_up (B754_infinity 53 1024 true)) = - largest) /\
  is_finite 53 1024 (it_up (B754_infinity 53 1024 false)) = false.
Proof.
  split; [ | reflexivity].
  assert (E : finite (it_up (B754_infinity 53 1024 true)) /\
              B (it_up (B754_infinity 53 1024 true))
              = F2R (Float radix2 (-9007199254740991) 971)).
  { split; reflexivity. }
  destruct E as [Fu Vu]. split; [exact Fu | ]. rewrite Vu. unfold F2R, largest. cbn [Fnum Fexp].
  replace top with (bpow radix2 53 * bpow radix2 971) by (rewrite <- bpow_plus; reflexivity).
  change (bpow radix2 53) with 9007199254740992. ring.
Qed.

(** A finite predecessor of a rounded result is below the exact value, exists
    exactly when the nearest result is above the lowest finite value, and is
    never [-0]. *)
Lemma down_ok z e : rounds z e ->
  (finite (it_down z) <-> - largest < rndF e) /\
  (finite (it_down z) -> B (it_down z) <= e /\ lower_zero (it_down z)).
Proof.
  pose proof largest_pos as Lp. pose proof largest_lt_top as Lt.
  intros [[Fz [V R]] | [[-> H] | [-> H]]].
  - unfold it_down. rewrite (finite_not_nan z Fz).
    pose proof (Bpred_correct 53 1024 eq_refl eq_refl it_emax unop_nan_pl64 z Fz) as C.
    pose proof (pred_finite_iff (rndF e) ltac:(apply generic_format_round; auto with typeclass_instances) R) as P.
    change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp emin prec) in C.
    destruct (Rlt_bool_spec (- top) (pred radix2 (FLT_exp emin prec) (B z))) as [G | G].
    + destruct C as [Vp [Fp Sp]]. split.
      * split; intros _; [ | exact Fp]. apply P. rewrite <- V. exact G.
      * intros _. split.
        -- rewrite Vp, V.
           apply (pred_round_le_id radix2 (FLT_exp emin prec) (Znearest ne) e).
        -- intros Z. rewrite Sp.
           destruct z as [s | s | s q Hq | s m ex Hm]; try discriminate Fz.
           ++ exfalso. rewrite Vp in Z. change (B (B754_zero 53 1024 s)) with 0 in Z.
              rewrite pred_0, ulp_FLT_0 in Z; auto with typeclass_instances.
              match type of Z with context [bpow radix2 ?k] => pose proof (bpow_gt_0 radix2 k) end. lra.
           ++ simpl. destruct s; [ | reflexivity]. exfalso. rewrite Vp in Z.
              assert (N : B (B754_finite 53 1024 true m ex Hm) < 0) by (apply F2R_lt_0; reflexivity).
              pose proof (pred_le_id radix2 (FLT_exp emin prec) (B (B754_finite 53 1024 true m ex Hm))).
              lra.
    + apply infinity_of in C. rewrite C. split; [split | ].
      * discriminate.
      * intros H. apply P in H. rewrite <- V in H. lra.
      * discriminate.
  - destruct down_infinities as [[Fd [Vd Sd]] _]. split.
    + split; intros _; [lra | exact Fd].
    + intros _. split.
      * rewrite Vd. destruct (Rle_or_lt largest e) as [G | G]; [exact G | exfalso].
        assert (rndF e <= largest).
        { apply round_le_generic; auto with typeclass_instances; [apply largest_format | lra]. }
        lra.
      * intros Z. exact Sd.
  - destruct down_infinities as [_ Nf]. rewrite Nf. split; [split; [discriminate | lra] | discriminate].
Qed.

Lemma up_ok z e : rounds z e ->
  (finite (it_up z) <-> rndF e < largest) /\
  (finite (it_up z) -> e <= B (it_up z)).
Proof.
  pose proof largest_pos as Lp. pose proof largest_lt_top as Lt.
  intros [[Fz [V R]] | [[-> H] | [-> H]]].
  - unfold it_up. rewrite (finite_not_nan z Fz).
    pose proof (Bsucc_correct 53 1024 eq_refl eq_refl it_emax unop_nan_pl64 z Fz) as C.
    pose proof (succ_finite_iff (rndF e) ltac:(apply generic_format_round; auto with typeclass_instances) R) as P.
    change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp emin prec) in C.
    destruct (Rlt_bool_spec (succ radix2 (FLT_exp emin prec) (B z)) top) as [G | G].
    + destruct C as [Vs [Fs _]]. split.
      * split; intros _; [ | exact Fs]. apply P. rewrite <- V. exact G.
      * intros _. rewrite Vs, V.
        apply (succ_round_ge_id radix2 (FLT_exp emin prec) (Znearest ne) e).
    + apply infinity_of in C. rewrite C. split; [split | ].
      * discriminate.
      * intros H. apply P in H. rewrite <- V in H. lra.
      * discriminate.
  - destruct up_infinities as [_ Nf]. rewrite Nf. split; [split; [discriminate | lra] | discriminate].
  - destruct up_infinities as [[Fu Vu] _]. split.
    + split; intros _; [lra | exact Fu].
    + intros _. rewrite Vu. destruct (Rle_or_lt e (- largest)) as [G | G]; [exact G | exfalso].
      assert (- largest <= rndF e).
      { apply round_ge_generic; auto with typeclass_instances;
          [apply generic_format_opp, largest_format | lra]. }
      lra.
Qed.

(** [outward] succeeds exactly when both nearest results are inside the finite
    range with room for a neighbour, and then encloses the exact values. *)
Theorem outward_ok zl zu el eu : rounds zl el -> rounds zu eu -> el <= eu ->
  match outward zl zu with
  | inr r => valid r /\ B (lo r) <= el /\ eu <= B (hi r) /\ lower_zero (lo r) /\
             - largest < rndF el /\ rndF eu < largest
  | inl e => e = Range /\ ~ (- largest < rndF el /\ rndF eu < largest)
  end.
Proof.
  intros Rl Ru O. unfold outward.
  destruct (down_ok zl el Rl) as [Dl Vl]. destruct (up_ok zu eu Ru) as [Du Vu].
  destruct (is_finite 53 1024 (it_down zl)) eqn:El;
    destruct (is_finite 53 1024 (it_up zu)) eqn:Eu; simpl.
  - destruct (Vl eq_refl) as [Hl Zl]. pose proof (Vu eq_refl) as Hu. simpl.
    repeat split; try assumption.
    + apply Rle_trans with el; [exact Hl | apply Rle_trans with eu; assumption].
    + apply Dl. reflexivity.
    + apply Du. reflexivity.
  - split; [reflexivity | ]. intros [_ H]. apply Du in H. discriminate.
  - split; [reflexivity | ]. intros [H _]. apply Dl in H. discriminate.
  - split; [reflexivity | ]. intros [H _]. apply Dl in H. discriminate.
Qed.

Lemma outward_encloses zl zu el eu (P : R -> Prop) :
  rounds zl el -> rounds zu eu -> el <= eu -> (forall z, P z -> el <= z <= eu) ->
  encloses_or_range (outward zl zu) P.
Proof.
  intros Rl Ru O H. pose proof (outward_ok zl zu el eu Rl Ru O) as K.
  unfold encloses_or_range. destruct (outward zl zu) as [e | r]; [exact (proj1 K) | ].
  destruct K as [Vr [L [U _]]]. split; [exact Vr | ].
  intros z Pz. destruct (H z Pz). unfold inside. lra.
Qed.

(** * Construction and exact operations *)

Theorem it_new_ok l u :
  match it_new l u with
  | inr r => r = Iv l u /\ valid r
  | inl e => e = InvalidBounds /\ ~ (finite l /\ finite u /\ B l <= B u)
  end.
Proof.
  unfold it_new.
  destruct (is_finite 53 1024 l) eqn:El; destruct (is_finite 53 1024 u) eqn:Eu; simpl;
    try (split; [reflexivity | intros [A [C _]]; discriminate]).
  destruct (fle l u) eqn:C.
  - apply fle_true in C; try assumption. repeat split; assumption.
  - apply fle_false in C; try assumption. split; [reflexivity | intros [_ [_ H]]; lra].
Qed.

Theorem it_point_ok v :
  match it_point v with
  | inr r => valid r /\ forall z, inside r z <-> z = B v
  | inl e => e = InvalidBounds /\ is_finite 53 1024 v = false
  end.
Proof.
  unfold it_point. pose proof (it_new_ok v v) as H. destruct (it_new v v) as [e | r].
  - destruct H as [E N]. split; [exact E | ].
    destruct (is_finite 53 1024 v) eqn:Fv; [ | reflexivity].
    exfalso. apply N. repeat split. lra.
  - destruct H as [-> Vr]. split; [exact Vr | ]. intros z. unfold inside. simpl. split; intros; lra.
Qed.

Theorem it_contains_ok i v : valid i ->
  (it_contains i v = true <-> finite v /\ inside i (B v)).
Proof.
  intros [Fl [Fh O]]. unfold it_contains, inside. destruct (is_finite 53 1024 v) eqn:Fv.
  - rewrite andb_true_iff, !fle_true by assumption. tauto.
  - split; [ | intros [H _]; discriminate]. intros H. exfalso.
    destruct v as [s | s | s q Hq | s m e Hm]; try discriminate Fv.
    + destruct i as [l h]. simpl in *.
      destruct s; destruct l; try discriminate Fl; destruct h; try discriminate Fh;
        unfold fle, Bcompare in H; simpl in H; discriminate.
    + destruct i as [l h]. simpl in *.
      destruct l; try discriminate Fl; unfold fle, Bcompare in H; simpl in H; discriminate.
Qed.

Theorem it_negated_ok i : valid i ->
  valid (it_negated i) /\ forall z, inside (it_negated i) z <-> inside i (- z).
Proof.
  intros [Fl [Fh O]]. unfold valid, inside, it_negated, b64_opp. simpl.
  rewrite !is_finite_Bopp, !B2R_Bopp. repeat split; try assumption; lra.
Qed.

Lemma it_abs_values i : valid i ->
  finite (lo (it_abs i)) /\ finite (hi (it_abs i)) /\
  B (lo (it_abs i)) = (if Rle_dec 0 (B (lo i)) then B (lo i)
                       else if Rle_dec (B (hi i)) 0 then - B (hi i) else 0) /\
  B (hi (it_abs i)) = Rmax (Rabs (B (lo i))) (Rabs (B (hi i))).
Proof.
  intros [Fl [Fh O]]. destruct it_zero_ok as [Fz [Vz _]].
  assert (Al : finite (b64_abs (lo i)) /\ B (b64_abs (lo i)) = Rabs (B (lo i))).
  { unfold b64_abs. rewrite is_finite_Babs, B2R_Babs. tauto. }
  assert (Ah : finite (b64_abs (hi i)) /\ B (b64_abs (hi i)) = Rabs (B (hi i))).
  { unfold b64_abs. rewrite is_finite_Babs, B2R_Babs. tauto. }
  destruct (it_max_ok _ _ (proj1 Al) (proj1 Ah)) as [Fm [Vm _]].
  unfold it_abs. simpl. rewrite (proj2 Al), (proj2 Ah) in Vm.
  assert (L : finite (if fle it_zero (lo i) then b64_abs (lo i)
                      else if fle (hi i) it_zero then b64_abs (hi i) else it_zero) /\
              B (if fle it_zero (lo i) then b64_abs (lo i)
                 else if fle (hi i) it_zero then b64_abs (hi i) else it_zero)
              = (if Rle_dec 0 (B (lo i)) then B (lo i)
                 else if Rle_dec (B (hi i)) 0 then - B (hi i) else 0)).
  { destruct (fle it_zero (lo i)) eqn:C.
    - apply fle_true in C; try assumption. rewrite Vz in C.
      destruct (Rle_dec 0 (B (lo i))); [ | lra]. split; [apply Al | ].
      rewrite (proj2 Al). apply Rabs_pos_eq. assumption.
    - apply fle_false in C; try assumption. rewrite Vz in C.
      destruct (Rle_dec 0 (B (lo i))); [lra | ].
      destruct (fle (hi i) it_zero) eqn:D.
      + apply fle_true in D; try assumption. rewrite Vz in D.
        destruct (Rle_dec (B (hi i)) 0); [ | lra]. split; [apply Ah | ].
        rewrite (proj2 Ah). apply Rabs_left1. assumption.
      + apply fle_false in D; try assumption. rewrite Vz in D.
        destruct (Rle_dec (B (hi i)) 0); [lra | ]. split; [exact Fz | exact Vz]. }
  repeat split; try apply L; assumption.
Qed.

(** [abs] is the exact range: it contains every [|x|], and both endpoints are
    attained. *)
Theorem it_abs_ok i : valid i ->
  valid (it_abs i) /\
  (forall x, inside i x -> inside (it_abs i) (Rabs x)) /\
  (exists x, inside i x /\ Rabs x = B (lo (it_abs i))) /\
  (exists x, inside i x /\ Rabs x = B (hi (it_abs i))).
Proof.
  intros Vi. destruct (it_abs_values i Vi) as [Fl [Fh [Vl Vh]]].
  destruct Vi as [_ [_ O]].
  assert (Enc : forall x, inside i x -> inside (it_abs i) (Rabs x)).
  { intros x [A C]. unfold inside. rewrite Vl, Vh.
    destruct (Rle_dec 0 (B (lo i))) as [P | P].
    - rewrite (Rabs_pos_eq x) by lra. rewrite (Rabs_pos_eq (B (lo i))), (Rabs_pos_eq (B (hi i))) by lra.
      split; [exact A | apply Rle_trans with (1 := C), Rmax_r].
    - destruct (Rle_dec (B (hi i)) 0) as [Q | Q].
      + rewrite (Rabs_left1 x) by lra. rewrite (Rabs_left1 (B (lo i))), (Rabs_left1 (B (hi i))) by lra.
        split; [lra | apply Rle_trans with (- B (lo i)); [lra | apply Rmax_l]].
      + destruct (FI.abs_crossing (B (lo i)) (B (hi i)) x (conj A C)) as [E1 E2]; [lra | lra | ].
        rewrite (Rabs_left1 (B (lo i))), (Rabs_pos_eq (B (hi i))) by lra. split; assumption. }
  split; [ | split; [exact Enc | split]].
  - repeat split; try assumption. destruct (Enc (B (lo i))) as [A C]; [unfold inside; lra | lra].
  - rewrite Vl. destruct (Rle_dec 0 (B (lo i))) as [P | P].
    + exists (B (lo i)). split; [unfold inside; lra | apply Rabs_pos_eq; assumption].
    + destruct (Rle_dec (B (hi i)) 0) as [Q | Q].
      * exists (B (hi i)). split; [unfold inside; lra | apply Rabs_left1; assumption].
      * exists 0. split; [unfold inside; lra | apply Rabs_R0].
  - rewrite Vh. unfold Rmax. destruct (Rle_dec (Rabs (B (lo i))) (Rabs (B (hi i)))).
    + exists (B (hi i)). split; [unfold inside; lra | reflexivity].
    + exists (B (lo i)). split; [unfold inside; lra | reflexivity].
Qed.

Lemma it_max_zero_ok a b : finite a -> finite b ->
  finite (it_max_zero a b) /\ B (it_max_zero a b) = Rmax (B a) (B b) /\
  (B a = 0 -> B b = 0 -> it_max_zero a b = it_zero).
Proof.
  intros Fa Fb. destruct it_zero_ok as [Fz [Vz _]]. unfold it_max_zero.
  destruct (lf_eq a it_zero && lf_eq b it_zero) eqn:C.
  - apply andb_true_iff in C. destruct C as [Ca Cb].
    apply lf_eq_ok in Ca; try assumption. apply lf_eq_ok in Cb; try assumption.
    rewrite Ca, Cb, Vz. rewrite Rmax_left by lra. repeat split; assumption.
  - destruct (it_max_ok a b Fa Fb) as [F1 [V1 _]]. repeat split; try assumption.
    intros Za Zb. rewrite (proj2 (lf_eq_ok a it_zero Fa Fz)) in C by lra.
    rewrite (proj2 (lf_eq_ok b it_zero Fb Fz)) in C by lra. discriminate.
Qed.

(** [max] is the exact range of the pointwise maximum, with symmetric bits. *)
Theorem it_maximum_ok i j : valid i -> valid j ->
  valid (it_maximum i j) /\
  (forall x y, inside i x -> inside j y -> inside (it_maximum i j) (Rmax x y)) /\
  B (lo (it_maximum i j)) = Rmax (B (lo i)) (B (lo j)) /\
  B (hi (it_maximum i j)) = Rmax (B (hi i)) (B (hi j)).
Proof.
  intros [Fl [Fh O]] [Gl [Gh P]]. unfold it_maximum, valid, inside. simpl.
  destruct (it_max_zero_ok _ _ Fl Gl) as [A [Va _]].
  destruct (it_max_zero_ok _ _ Fh Gh) as [C [Vc _]]. rewrite Va, Vc.
  repeat split; try assumption.
  - apply Rmax_lub; [apply Rle_trans with (1 := O), Rmax_l | apply Rle_trans with (1 := P), Rmax_r].
  - apply FI.max_enclosure with (u := B (hi i)) (b := B (hi j)); assumption.
  - apply FI.max_enclosure with (l := B (lo i)) (a := B (lo j)); assumption.
Qed.

Theorem it_max_zero_comm a b : finite a -> finite b -> it_max_zero a b = it_max_zero b a.
Proof.
  intros Fa Fb. destruct it_zero_ok as [Fz [Vz _]]. unfold it_max_zero.
  rewrite (andb_comm (lf_eq b it_zero)).
  destruct (lf_eq a it_zero && lf_eq b it_zero) eqn:C; [reflexivity | ].
  apply it_max_comm; try assumption. intros Za Zb. exfalso.
  rewrite (proj2 (lf_eq_ok a it_zero Fa Fz)) in C by lra.
  rewrite (proj2 (lf_eq_ok b it_zero Fb Fz)) in C by lra. discriminate.
Qed.

(** * Sum and difference *)

Theorem it_add_ok i j : valid i -> valid j ->
  encloses_or_range (it_add i j)
    (fun z => exists x y, inside i x /\ inside j y /\ z = x + y).
Proof.
  intros [Fl [Fh O]] [Gl [Gh P]]. unfold it_add.
  apply outward_encloses with (B (lo i) + B (lo j)) (B (hi i) + B (hi j));
    try (apply fadd_rounds; assumption); [lra | ].
  intros z (x & y & [A C] & [D E] & ->). lra.
Qed.

Theorem it_sub_ok i j : valid i -> valid j ->
  encloses_or_range (it_sub i j)
    (fun z => exists x y, inside i x /\ inside j y /\ z = x - y).
Proof.
  intros [Fl [Fh O]] [Gl [Gh P]]. unfold it_sub.
  apply outward_encloses with (B (lo i) - B (hi j)) (B (hi i) - B (lo j));
    try (apply fsub_rounds; assumption); [lra | ].
  intros z (x & y & [A C] & [D E] & ->). lra.
Qed.

(** * Product and quotient *)

Definition holds (r : interval) (e : R) : Prop := inside r e /\ lower_zero (lo r).

Lemma corner_ok p e : rounds p e ->
  match outward p p with
  | inr r => valid r /\ holds r e
  | inl er => er = Range
  end.
Proof.
  intros R. pose proof (outward_ok p p e e R R (Rle_refl _)) as K.
  destruct (outward p p) as [er | r]; [exact (proj1 K) | ].
  destruct K as [Vr [L [U [Z _]]]]. repeat split; try assumption; apply Vr.
Qed.

Lemma hull_ok r c : valid r -> valid c -> lower_zero (lo r) -> lower_zero (lo c) ->
  valid (it_hull r c) /\ lower_zero (lo (it_hull r c)) /\
  (forall z, inside r z \/ inside c z -> inside (it_hull r c) z).
Proof.
  intros [Fl [Fh O]] [Gl [Gh P]] Zr Zc. unfold it_hull, valid, inside, lower_zero. simpl.
  destruct (it_min_ok _ _ Fl Gl) as [A [Va Ca]]. destruct (it_max_ok _ _ Fh Gh) as [C [Vc _]].
  repeat split; try assumption.
  - rewrite Va, Vc. apply Rle_trans with (B (lo r)); [apply Rmin_l | ].
    apply Rle_trans with (1 := O), Rmax_l.
  - destruct Ca as [-> | ->]; assumption.
  - rewrite Va. destruct H as [H | H].
    + apply Rle_trans with (B (lo r)); [apply Rmin_l | apply H].
    + apply Rle_trans with (B (lo c)); [apply Rmin_r | apply H].
  - rewrite Vc. destruct H as [H | H].
    + apply Rle_trans with (B (hi r)); [apply H | apply Rmax_l].
    + apply Rle_trans with (B (hi c)); [apply H | apply Rmax_r].
Qed.

(** The running hull holds every corner in [es]. *)
Definition running (r : outcome) (es : R -> Prop) : Prop :=
  match r with
  | inr r => valid r /\ lower_zero (lo r) /\ forall e, es e -> inside r e
  | inl er => er = Range
  end.

Lemma running_start p e : rounds p e -> running (outward p p) (eq e).
Proof.
  intros R. pose proof (corner_ok p e R) as K. unfold running.
  destruct (outward p p) as [er | r]; [exact K | ].
  destruct K as [Vr [H Z]]. split; [exact Vr | split; [exact Z | intros x <-; exact H]].
Qed.

Lemma running_step r es p e : running r es -> rounds p e ->
  running (it_corner r p) (fun z => es z \/ e = z).
Proof.
  intros H R. unfold it_corner. destruct r as [er | r]; [exact H | ].
  destruct H as [Vr [Zr Hr]]. pose proof (corner_ok p e R) as K.
  destruct (outward p p) as [er | c]; [exact K | ].
  destruct K as [Vc [Hc Zc]]. destruct (hull_ok r c Vr Vc Zr Zc) as [Vh [Zh Ih]].
  split; [exact Vh | split; [exact Zh | ]].
  intros z [E | <-]; apply Ih; [left; apply Hr; exact E | right; exact Hc].
Qed.

Theorem it_mul_ok i j : valid i -> valid j ->
  encloses_or_range (it_mul i j)
    (fun z => exists x y, inside i x /\ inside j y /\ z = x * y).
Proof.
  intros [Fl [Fh O]] [Gl [Gh P]].
  pose proof (running_step _ _ _ _ (running_step _ _ _ _ (running_step _ _ _ _
    (running_start _ _ (fmul_rounds _ _ Fl Gl))
    (fmul_rounds _ _ Fl Gh)) (fmul_rounds _ _ Fh Gl)) (fmul_rounds _ _ Fh Gh)) as H.
  fold (it_mul i j) in H. unfold encloses_or_range. unfold running in H.
  destruct (it_mul i j) as [er | r]; [exact H | ].
  destruct H as [Vr [_ Hr]]. split; [exact Vr | ].
  intros z (x & y & X & Y & ->). unfold inside.
  apply (FI.product_corners (B (lo i)) (B (hi i)) (B (lo j)) (B (hi j)) x y);
    try assumption; unfold FI.encloses; apply Hr; tauto.
Qed.

Theorem it_div_ok i j : valid i -> valid j ->
  match it_div i j with
  | inr r => ~ inside j 0 /\ valid r /\
             forall x y, inside i x -> inside j y -> inside r (x / y)
  | inl Domain => inside j 0
  | inl e => ~ inside j 0 /\ e = Range
  end.
Proof.
  intros Vi Vj. destruct it_zero_ok as [Fz [Vz _]]. destruct it_one_ok as [Fo Vo].
  unfold it_div. destruct (it_contains j it_zero) eqn:C.
  - apply it_contains_ok in C; [ | assumption]. rewrite Vz in C. exact (proj2 C).
  - assert (N : ~ inside j 0).
    { intros H. assert (it_contains j it_zero = true).
      { apply it_contains_ok; [assumption | ]. rewrite Vz. tauto. }
      congruence. }
    destruct Vj as [Gl [Gh P]]. unfold inside in N.
    assert (S : 0 < B (lo j) \/ B (hi j) < 0).
    { destruct (Rlt_or_le 0 (B (lo j))); [tauto | right].
      destruct (Rlt_or_le (B (hi j)) 0); [assumption | exfalso; apply N; lra]. }
    assert (Nl : B (lo j) <> 0) by lra. assert (Nh : B (hi j) <> 0) by lra.
    assert (Mono : forall a b, a <= b -> (0 < a \/ b < 0) -> / b <= / a).
    { intros a b AB [A | Bn].
      - apply Rinv_le_contravar; assumption.
      - assert (T : / (- a) <= / (- b)) by (apply Rinv_le_contravar; lra).
        rewrite <- !Ropp_inv_permute in T by lra. lra. }
    assert (Rc : encloses_or_range (outward (fdiv it_one (hi j)) (fdiv it_one (lo j)))
                   (fun z => exists y, inside j y /\ z = / y)).
    { apply outward_encloses with (/ B (hi j)) (/ B (lo j)).
      - replace (/ B (hi j)) with (B it_one / B (hi j)) by (rewrite Vo; unfold Rdiv; ring).
        apply fdiv_rounds; assumption.
      - replace (/ B (lo j)) with (B it_one / B (lo j)) by (rewrite Vo; unfold Rdiv; ring).
        apply fdiv_rounds; assumption.
      - apply Mono; assumption.
      - intros z (y & [A D] & ->). split; apply Mono; try assumption; destruct S; [left | right | left | right]; lra. }
    destruct (outward (fdiv it_one (hi j)) (fdiv it_one (lo j))) as [er | r]; simpl in Rc.
    + rewrite Rc. split; [exact N | reflexivity].
    + destruct Rc as [Vr Hr]. pose proof (it_mul_ok i r Vi Vr) as M.
      unfold encloses_or_range in M. destruct (it_mul i r) as [er | q].
      * rewrite M. split; [exact N | reflexivity].
      * destruct M as [Vq Hq]. split; [exact N | split; [exact Vq | ]].
        intros x y X Y. apply Hq. exists x, (/ y). split; [exact X | split; [ | reflexivity]].
        apply Hr. exists y. tauto.
Qed.

(** * Square, exponential, logarithm and square root *)

Lemma clamp_encloses zl zu el eu (P : R -> Prop) :
  rounds zl el -> rounds zu eu -> el <= eu -> (forall z, P z -> el <= z <= eu /\ 0 <= z) ->
  0 <= eu ->
  encloses_or_range (it_clamp (outward zl zu)) P.
Proof.
  intros Rl Ru O H E. pose proof (outward_ok zl zu el eu Rl Ru O) as K.
  unfold it_clamp, encloses_or_range. destruct (outward zl zu) as [e | r]; [exact (proj1 K) | ].
  destruct K as [[Fl [Fh Or]] [L [U _]]]. destruct it_zero_ok as [Fz [Vz _]].
  destruct (it_max_ok _ _ Fl Fz) as [Fm [Vm _]]. unfold valid, inside. simpl.
  rewrite Vm, Vz. repeat split; try assumption.
  - apply Rmax_lub; [exact Or | lra].
  - destruct (H z H0) as [A C]. apply Rmax_lub; lra.
  - destruct (H z H0) as [A C]. lra.
Qed.

Theorem it_square_ok i : valid i ->
  encloses_or_range (it_square i) (fun z => exists x, inside i x /\ z = x * x).
Proof.
  intros Vi. destruct (it_abs_ok i Vi) as [[Fl [Fh O]] [Enc _]]. unfold it_square.
  assert (Nl : 0 <= B (lo (it_abs i))).
  { destruct (it_abs_values i Vi) as [_ [_ [V _]]]. rewrite V.
    destruct (Rle_dec 0 (B (lo i))); [assumption | ].
    destruct (Rle_dec (B (hi i)) 0); lra. }
  apply clamp_encloses with (B (lo (it_abs i)) * B (lo (it_abs i)))
                            (B (hi (it_abs i)) * B (hi (it_abs i)));
    try (apply fmul_rounds; assumption).
  - apply Rmult_le_compat; assumption.
  - intros z (x & X & ->). destruct (Enc x X) as [A C].
    replace (x * x) with (Rabs x * Rabs x)
      by (rewrite <- Rabs_mult; apply Rabs_pos_eq; apply Rle_0_sqr).
    repeat split; [apply Rmult_le_compat; assumption | | apply Rmult_le_pos; apply Rabs_pos].
    apply Rmult_le_compat; try assumption; apply Rabs_pos.
  - apply Rle_0_sqr.
Qed.

Definition exp_hyp (x : f64) : Prop :=
  B c_x_zero < B x < B c_x_overflow ->
  (/ 2 ^ 30 <= Rabs (B x) -> midpoint_far (exp (B x)) (/ 2 ^ 113)) /\
  (/ 2 ^ 54 <= Rabs (B x) < / 2 ^ 30 -> midpoint_far (exp (B x)) (/ 2 ^ 158)).

Definition ln_hyp (x : f64) : Prop :=
  B x <> 1 -> midpoint_far (Rabs (ln (B x))) (/ 2 ^ 118).

Lemma exp_rounds x : finite x -> exp_hyp x -> rounds (exp_entry x) (exp (B x)).
Proof.
  intros Fx H. destruct (exp_entry_finite x Fx H) as [Over Under].
  destruct (Rle_or_lt (B c_x_overflow) (B x)) as [G | G].
  - destruct (Over G) as [E T]. rewrite E. right. left. split; [vm_compute; reflexivity | ].
    apply round_ge_generic; auto with typeclass_instances. apply top_format.
  - destruct (Under G) as [Fy V]. apply rounds_finite; assumption.
Qed.

Lemma ln_rounds x : finite x -> 0 < B x -> ln_hyp x -> rounds (ln_entry x) (ln (B x)).
Proof.
  intros Fx Px H. destruct (Req_dec (B x) 1) as [E | N].
  - destruct it_one_ok as [Fo Vo].
    assert (x = it_one) as ->.
    { apply same_bits; try assumption; [lra | rewrite E; lra]. }
    assert (L : ln_entry it_one = it_zero) by (vm_compute; reflexivity).
    rewrite L. destruct it_zero_ok as [Fz [Vz _]]. apply rounds_finite; [exact Fz | ].
    rewrite Vz, Vo, ln_1, round_0; auto with typeclass_instances.
  - destruct (ln_entry_regular x Fx Px N (H N)) as [Fy V]. apply rounds_finite; assumption.
Qed.

Theorem it_exp_ok i : valid i -> exp_hyp (lo i) -> exp_hyp (hi i) ->
  encloses_or_range (it_exp i) (fun z => exists x, inside i x /\ z = exp x).
Proof.
  intros [Fl [Fh O]] Hl Hh. unfold it_exp.
  assert (Mono : forall a b, a <= b -> exp a <= exp b).
  { intros a b [L | ->]; [left; apply exp_increasing; exact L | right; reflexivity]. }
  apply clamp_encloses with (exp (B (lo i))) (exp (B (hi i)));
    try (apply exp_rounds; assumption).
  - apply Mono; exact O.
  - intros z (x & [A C] & ->). repeat split; [apply Mono, A | apply Mono, C | apply Rlt_le, exp_pos].
  - apply Rlt_le, exp_pos.
Qed.

Theorem it_ln_ok i : valid i -> ln_hyp (lo i) -> ln_hyp (hi i) ->
  match it_ln i with
  | inr r => 0 < B (lo i) /\ valid r /\ forall x, inside i x -> inside r (ln x)
  | inl Domain => B (lo i) <= 0
  | inl e => 0 < B (lo i) /\ e = Range
  end.
Proof.
  intros [Fl [Fh O]] Hl Hh. destruct it_zero_ok as [Fz [Vz _]]. unfold it_ln.
  destruct (Rle_or_lt (B (lo i)) 0) as [Low | C].
  - assert (K : fle (lo i) it_zero = true) by (apply fle_true; try assumption; lra).
    rewrite K. exact Low.
  - assert (K : fle (lo i) it_zero = false) by (apply fle_false; try assumption; lra).
    rewrite K.
    assert (Mono : forall a b, 0 < a -> a <= b -> ln a <= ln b).
    { intros a b P [L | ->]; [left; apply ln_increasing; assumption | right; reflexivity]. }
    assert (E : encloses_or_range (outward (ln_entry (lo i)) (ln_entry (hi i)))
                  (fun z => exists x, inside i x /\ z = ln x)).
    { apply outward_encloses with (ln (B (lo i))) (ln (B (hi i))).
      - apply ln_rounds; assumption.
      - apply ln_rounds; try assumption. lra.
      - apply Mono; assumption.
      - intros z (x & [A D] & ->). split; apply Mono; lra. }
    destruct (outward (ln_entry (lo i)) (ln_entry (hi i))) as [er | r]; simpl in E.
    + rewrite E. tauto.
    + destruct E as [Vr Hr]. split; [exact C | split; [exact Vr | ]].
      intros x X. apply Hr. exists x. tauto.
Qed.

Theorem it_sqrt_ok i : valid i ->
  match it_sqrt i with
  | inr r => 0 <= B (lo i) /\ valid r /\ forall x, inside i x -> inside r (sqrt x)
  | inl Domain => B (lo i) < 0
  | inl e => 0 <= B (lo i) /\ e = Range
  end.
Proof.
  intros [Fl [Fh O]]. destruct it_zero_ok as [Fz [Vz _]]. unfold it_sqrt.
  destruct (Rlt_or_le (B (lo i)) 0) as [Low | C].
  - assert (K : flt (lo i) it_zero = true) by (apply flt_true; try assumption; lra).
    rewrite K. exact Low.
  - assert (K : flt (lo i) it_zero = false) by (apply flt_false; try assumption; lra).
    rewrite K.
    assert (R : forall x, finite x -> 0 <= B x -> rounds (IEEE64Sqrt.fsqrt x) (sqrt (B x))).
    { intros x Fx Px. destruct (IEEE64Sqrt.sqrt_ieee x) as [V Fs].
      apply rounds_finite; [apply Fs; tauto | exact V]. }
    assert (E : encloses_or_range
                  (it_clamp (outward (IEEE64Sqrt.fsqrt (lo i)) (IEEE64Sqrt.fsqrt (hi i))))
                  (fun z => exists x, inside i x /\ z = sqrt x)).
    { apply clamp_encloses with (sqrt (B (lo i))) (sqrt (B (hi i))).
      - apply R; assumption.
      - apply R; [assumption | lra].
      - apply sqrt_le_1_alt; exact O.
      - intros z (x & [A D] & ->). repeat split; [apply sqrt_le_1_alt, A | apply sqrt_le_1_alt, D | apply sqrt_pos].
      - apply sqrt_pos. }
    destruct (it_clamp (outward (IEEE64Sqrt.fsqrt (lo i)) (IEEE64Sqrt.fsqrt (hi i)))) as [er | r]; simpl in E.
    + rewrite E. tauto.
    + destruct E as [Vr Hr]. split; [exact C | split; [exact Vr | ]].
      intros x X. apply Hr. exists x. tauto.
Qed.
