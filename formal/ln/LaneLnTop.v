(** [ln]'s lane kernel ([crates/morphiq-numerics/src/ln/lanes.rs]): on every
    lane, the word it returns is [ln_entry] of the lane's argument.

    A lane the screen rejects (NaN, [x <= 0], [+inf], 1) takes the scalar
    function's word. The others run the reciprocal stage of [LaneLn.v] and are
    decided where the interval's two ends are equal. An undecided lane is
    finished by the scalar function when it is alone, and otherwise by the
    shared double-word fallback of [LaneLnFallback.v], whose value a relative
    test accepts or sends to the scalar function's accurate path. Which of the
    two finishes an undecided lane depends only on how many lanes are open, so
    the theorem holds for each: [vp] is true when two or more are. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Mul Encodings Grid RoundingTest LaneModel LaneInt LaneDw LaneRelative.
From Q Require Q128.
From Interval Require Import Tactic.
Require Import Ln1pLemmas Ln1pTest LnFastTables LnFastDecision LnFastValue LnEntry LnStage LaneLn LaneLnFallback.
Require LnReduction LnAccurate Exp2 ExpFast.
Open Scope R_scope.

(** * The model *)

Definition ll_zero : f64 := b64_of_bits 0.
Definition ll_one : f64 := b64_of_bits 4607182418800017408.
Definition ll_two : f64 := b64_of_bits 4611686018427387904.
Definition ll_inf : f64 := b64_of_bits 9218868437227405312.

(** [fast_ln]'s screen. *)
Definition ln_fast_mask (x : vec) : vmask :=
  vand_m (vand_m (vlt (vsplat ll_zero) x) (vlt x (vsplat ll_inf)))
         (vnot_m (vand_m (vle x (vsplat ll_one)) (vle (vsplat ll_one) x))).

(** [decide_relative]. *)
Definition ll_relative (y : dwv) (eps : f64) : vmask :=
  let mag := vabs (fst y) in
  let bits := vto_bits mag in
  let exponent := vand_u bits (usplat 9218868437227405312) in
  let ulp := vto_float (vsub_u exponent (usplat (52 * 2 ^ 52))) in
  let power := veq_u (vand_u bits (usplat (2 ^ 52 - 1))) (usplat 0) in
  let g := vselect power (vmul ulp (vsplat half_bits)) ulp in
  vlt (vadd (vabs (snd y)) (vmul (vsplat eps) mag)) (vmul g (vsplat half_bits)).

Lemma ll_relative_lane y eps i : ll_relative y eps i = lane_relative (fst y i) (snd y i) eps.
Proof. reflexivity. Qed.

(** The word lane [i] returns; [vp] says the vector fallback runs. *)
Definition ln_out (fma vp : bool) (x : vec) (i : nat) : f64 :=
  let m := ln_fast_mask x in
  let '(s, lo, eps) := ll_stage fma (vselect m x (vsplat ll_one)) in
  let decided := ll_decided s lo eps in
  let open := vand_m m (vnot_m decided) in
  let fb := ll_fb_ln fma (vselect open x (vsplat ll_two)) in
  if negb (m i) then ln_entry (x i)
  else if decided i then ll_lb s lo eps i
  else if vp then
    (if ll_relative fb lf_eps i then fst fb i else Q128.to_f64 (LnAccurate.ln_acc (x i)))
  else ln_entry (x i).

(** * The screen *)

Lemma ll_zero_ok : finite ll_zero /\ B ll_zero = 0%R.
Proof. split; reflexivity. Qed.

Lemma ll_one_ok : finite ll_one /\ B ll_one = 1%R.
Proof. exact LnReduction.c_one_ok. Qed.

Lemma screen_word w :
  (vand_m (vand_m (vlt (vsplat ll_zero) (fun _ => w)) (vlt (fun _ => w) (vsplat ll_inf)))
          (vnot_m (vand_m (vle (fun _ => w) (vsplat ll_one)) (vle (vsplat ll_one) (fun _ => w)))) 0%nat = true) ->
  finite w /\ (0 < B w)%R /\ B w <> 1%R.
Proof.
  unfold vand_m, vnot_m, vlt, vle, vsplat, flt, fle, fcmp64. intros H.
  rewrite !andb_true_iff, negb_true_iff, andb_false_iff in H. destruct H as [[Hz Hi] Hn].
  assert (Zi : ll_zero = B754_zero 53 1024 false) by reflexivity.
  assert (Ii : ll_inf = B754_infinity 53 1024 false) by reflexivity.
  destruct w as [s | s | s pl Hpl | s mx ex Hx].
  - rewrite Zi in Hz. destruct s; cbn in Hz; discriminate.
  - rewrite Ii in Hi. destruct s; cbn in Hz, Hi; discriminate.
  - cbn in Hz. discriminate.
  - assert (Fx : finite (B754_finite 53 1024 s mx ex Hx)) by reflexivity.
    set (w := B754_finite 53 1024 s mx ex Hx) in *.
    destruct ll_zero_ok as [Fz Bz]. destruct ll_one_ok as [Fo Bo].
    rewrite (Bcompare_correct 53 1024 _ _ Fz Fx) in Hz.
    destruct (Rcompare_spec (B ll_zero) (B w)) as [L | E | G]; [ | discriminate | discriminate ].
    rewrite Bz in L. split; [exact Fx | split; [exact L | ]].
    intros E1. destruct Hn as [Hn | Hn].
    + rewrite (Bcompare_correct 53 1024 _ _ Fx Fo), E1, Bo, Rcompare_Eq in Hn by reflexivity. discriminate.
    + rewrite (Bcompare_correct 53 1024 _ _ Fo Fx), E1, Bo, Rcompare_Eq in Hn by reflexivity. discriminate.
Qed.

Lemma ln_fast_facts x i : ln_fast_mask x i = true ->
  finite (x i) /\ (0 < B (x i))%R /\ B (x i) <> 1%R.
Proof. intros H. exact (screen_word (x i) H). Qed.

(** * The scalar entry on the lanes the screen accepts *)

Lemma ln_entry_fast x : finite x -> (0 < B x)%R -> B x <> 1%R ->
  ln_entry x = match ln_stage x with Some y => y | None =>
    match lf_ln_fast x with Some y => y | None => Q128.to_f64 (LnAccurate.ln_acc x) end end.
Proof.
  intros Fx Px Nx. destruct (lf_finite_screens x Fx) as [Nan Inf].
  assert (Neg : Exp2.flt x ExpFast.c_zero = false) by (apply (proj2 (Exp2.flt_false _ _ Fx ExpFast.c_zero_finite)); rewrite ExpFast.c_zero_val; lra).
  assert (Zero : lf_eq x ExpFast.c_zero = false) by (apply lf_not_eq; try assumption; [exact ExpFast.c_zero_finite | rewrite ExpFast.c_zero_val; lra]).
  assert (One : lf_eq x ExpFast.c_one = false) by (apply lf_not_eq; try assumption; [exact ExpFast.c_one_finite | rewrite ExpFast.c_one_val; intro Z; apply Nx; rewrite Z; field]).
  unfold ln_entry; rewrite Nan, Neg, Zero, Inf, One. reflexivity.
Qed.

Lemma decide_with_hi h l eps v : decide_with h l eps = Some v -> v = h.
Proof. unfold decide_with. destruct (Bcompare 53 1024 _ _) as [[ | | ] | ]; intros H; try discriminate; inversion H; reflexivity. Qed.

Lemma rnd_lower v c : fmtF c -> (0 <= c)%R -> (c <= Rabs v)%R -> (c <= Rabs (rndF v))%R.
Proof.
  intros Fc C0 H.
  destruct (Rle_or_lt 0 v) as [P | N].
  - rewrite Rabs_pos_eq in H by exact P.
    assert (Rd : (c <= rndF v)%R)
      by (unfold rndF; apply round_ge_generic; [typeclasses eauto | typeclasses eauto | exact Fc | exact H]).
    apply Rle_trans with (1 := Rd). apply Rle_abs.
  - rewrite Rabs_left in H by exact N.
    assert (Fo : fmtF (-c)) by (apply generic_format_opp; exact Fc).
    assert (Rd : (rndF v <= -c)%R)
      by (unfold rndF; apply round_le_generic; [typeclasses eauto | typeclasses eauto | exact Fo | lra]).
    rewrite (Rabs_left1 (rndF v)) by lra. lra.
Qed.

(** The fallback's high word is a normal number, so [lane_relative] is the scalar test. *)
Lemma fb_accept x : finite x -> (0 < B x)%R -> B x <> 1%R ->
  let '(h, l) := lf_ln_fast_value x in
  lane_relative h l lf_eps = match lf_ln_fast x with Some _ => true | None => false end.
Proof.
  intros Fx Px Nx.
  pose proof (lf_ln_fast_value_ok x Fx Px) as V. pose proof (lf_ln_away x Fx Px Nx) as Away.
  unfold lf_ln_fast. destruct (lf_ln_fast_value x) as [h l].
  destruct V as [Fh [Fl [Dw [Ah [Al E]]]]].
  rewrite (lane_relative_eq h l lf_eps Fh).
  - reflexivity.
  - assert (Lo : (bpow radix2 (-56) <= Rabs (B h + B l))%R).
    { set (v := (B h + B l)%R) in *.
      assert (T : (Rabs (ln (B x)) <= Rabs v + Rabs (v - ln (B x)))%R).
      { replace (ln (B x)) with (v + (ln (B x) - v))%R at 1 by ring.
        eapply Rle_trans; [apply Rabs_triang | ]. rewrite (Rabs_minus_sym (ln (B x)) v). lra. }
      assert (P : (/ 2 ^ 64 <= / 2)%R) by (interval with (i_prec 64)).
      assert (B55 : (bpow radix2 (-55) = 2 * bpow radix2 (-56))%R).
      { replace (-55)%Z with (-56 + 1)%Z by reflexivity. rewrite bpow_plus. change (bpow radix2 1) with 2%R. ring. }
      pose proof (Rabs_pos (ln (B x))). pose proof (Rabs_pos v).
      assert (E' : (Rabs (v - ln (B x)) <= / 2 ^ 64 * Rabs (ln (B x)))%R) by exact E.
      nra. }
    apply Rle_trans with (bpow radix2 (-56)); [apply bpow_le; lia | ].
    rewrite Dw. apply rnd_lower; [apply fmt_pow; lia | apply bpow_ge_0 | exact Lo].
  - apply Rle_lt_trans with 1024%R; [exact Ah | ].
    apply Rlt_le_trans with (bpow radix2 11); [bpow_num; lra | apply bpow_le; lia].
Qed.

Lemma ln_cold (x a b : f64) : finite x -> (0 < B x)%R -> B x <> 1%R -> (a, b) = lf_ln_fast_value x ->
  (if lane_relative a b lf_eps then a else Q128.to_f64 (LnAccurate.ln_acc x)) =
  match lf_ln_fast x with Some y => y | None => Q128.to_f64 (LnAccurate.ln_acc x) end.
Proof.
  intros Fx Px Nx E. pose proof (fb_accept x Fx Px Nx) as FA.
  unfold lf_ln_fast in FA |- *. rewrite <- E in FA |- *. cbv iota in FA |- *.
  rewrite FA. destruct (decide_with a b lf_eps) as [v | ] eqn:D; [ | reflexivity].
  symmetry. exact (decide_with_hi _ _ _ _ D).
Qed.

(** * The theorem *)

Theorem ln_lanes_ok fma vp (x : vec) i : ln_out fma vp x i = ln_entry (x i).
Proof.
  unfold ln_out.
  destruct (ln_fast_mask x i) eqn:Mi; [ | reflexivity ].
  destruct (ln_fast_facts x i Mi) as [Fx [Px Nx]].
  assert (Xin : vselect (ln_fast_mask x) x (vsplat ll_one) i = x i) by (unfold vselect; rewrite Mi; reflexivity).
  assert (Fx' : finite (vselect (ln_fast_mask x) x (vsplat ll_one) i)) by (rewrite Xin; exact Fx).
  assert (Px' : (0 < B (vselect (ln_fast_mask x) x (vsplat ll_one) i))%R) by (rewrite Xin; exact Px).
  destruct (ll_stage fma (vselect (ln_fast_mask x) x (vsplat ll_one))) as [[s lo] eps] eqn:LS.
  assert (SD : forall v, (ll_decided s lo eps i = true /\ ll_lb s lo eps i = v) <-> ln_stage (x i) = Some v).
  { intros v. pose proof (ll_stage_decide fma (vselect (ln_fast_mask x) x (vsplat ll_one)) i v Fx' Px') as H.
    rewrite Xin in H. rewrite LS in H. exact H. }
  cbv iota beta zeta.
  rewrite (ln_entry_fast (x i) Fx Px Nx).
  destruct (ll_decided s lo eps i) eqn:Dc.
  - cbn [negb]. rewrite (proj1 (SD (ll_lb s lo eps i)) (conj eq_refl eq_refl)). reflexivity.
  - cbn [negb].
    assert (LN : ln_stage (x i) = None).
    { destruct (ln_stage (x i)) as [v | ] eqn:LSx; [ | reflexivity]. exfalso.
      destruct (proj2 (SD v) eq_refl) as [D _]. discriminate D. }
    rewrite LN. destruct vp; [ | reflexivity ].
    pose proof (ll_fb_ln_ok fma (vselect (vand_m (ln_fast_mask x) (vnot_m (ll_decided s lo eps))) x (vsplat ll_two)) i) as FB.
    assert (Xo : vselect (vand_m (ln_fast_mask x) (vnot_m (ll_decided s lo eps))) x (vsplat ll_two) i = x i)
      by (unfold vselect, vand_m, vnot_m; rewrite Mi, Dc; reflexivity).
    rewrite Xo in FB. specialize (FB Fx Px).
    rewrite ll_relative_lane.
    exact (ln_cold (x i) _ _ Fx Px Nx FB).
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem ln_slice_ok fma vp pad plan xs :
  LaneDriver.drive (ln_entry) pad
    (fun _ x => ln_out fma vp x) plan xs
  = List.map (ln_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i _. apply ln_lanes_ok.
Qed.
