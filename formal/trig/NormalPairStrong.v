(** The strong Box–Muller pair, [random::normal_pair] ([docs/random.md]).

    [np_pair] transcribes it over the public entries' transcriptions;
    extraction compares it with the Rust. [np_pair_ok] proves that each result
    is the correctly rounded product the specification defines, under:

    - the published worst-case results, as [TrigSinLM], [TrigCosLM] and
      [NormalPairLnLM];
    - [NormalPairSinChecked], the one fact established by computation and not
      proved here: at the angles between [sin]'s identity threshold and
      [2^-24], which no published result covers, either the fast rounding test
      decides or every value near the accurate result rounds as it does. The
      test [sin_is_correctly_rounded_at_every_small_normal_pair_angle]
      (src/trig/tests.rs) checks all 54,637,168 of them. *)

From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Q Require Import Q256 Q256Real.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Sqrt SqrtAlgorithm
 RoundingTest Encodings RandomStreams.
From Interval Require Import Tactic.
Require Import ExpAccurate LnAccurate LnEntry TrigQuadrant TrigRounding TrigInputContract
 TrigFastSelection TrigFastDecision TrigScreenConstants TrigSinScreen TrigCosScreen TrigEntry
 TrigCorrectRounding.
Open Scope R_scope.

(** * The transcription *)

Definition np_neg_two : f64 := b64_of_bits 13835058055282163712.
Definition np_tau : f64 := b64_of_bits 4618760256179416344. (* 0x401921fb54442d18 *)

(** [rho = sqrt(-2 ln u1)]. *)
Definition np_rho (w1 : Z) : f64 := sqrt_rs (fmul np_neg_two (ln_entry (rs_open w1))).

(** [folded_angle]: the octant of [k] and the angle's integer. *)
Definition np_octant (k : Z) : Z := Z.shiftr k 50.
Definition np_fold (k : Z) : Z :=
  let j := Z.land k (Z.ones 50) in
  if Z.even (np_octant k) then j else (2 ^ 50 - j)%Z.
Definition np_phi (m : Z) : f64 := fmul np_tau (fmul (of_u64 m) unit53).

(** [orient]: the octant's swaps and negations, cosine then sine. *)
Definition np_orient {A} (negate : A -> A) (octant : Z) (s c : A) : A * A :=
  let '(co, si) := if negb (Z.land (octant + 1) 2 =? 0)%Z then (s, c) else (c, s) in
  (if ((2 <=? octant) && (octant <=? 5))%Z%bool then negate co else co,
   if (4 <=? octant)%Z then negate si else si).

Definition np_pair (w1 w2 : Z) : f64 * f64 :=
  let rho := np_rho w1 in
  let k := Z.shiftr w2 11 in
  let '(s, c) := trig_sincos_entry (np_phi (np_fold k)) in
  let '(co, si) := np_orient fneg (np_octant k) s c in
  (fmul rho co, fmul rho si).

(** * Hypotheses *)

(** The published worst cases for [ln], at the uniforms the pair uses. *)
Definition NormalPairLnLM : Prop := forall w, word w ->
  midpoint_far (Rabs (ln (B (rs_open w)))) (/ 2 ^ 118).

(** Computed, not proved: see the header. *)
Definition NormalPairSinChecked : Prop := forall m, (0 <= m <= 2 ^ 50)%Z ->
  let x := np_phi m in
  B trig_sin_is_x < B x < bpow radix2 (-24) ->
  trig_fast_decision (bits_of_b64 (b64_abs x)) (trig_negative x) false <> None \/
  let q := trig_accurate64 (bits_of_b64 (b64_abs x)) (trig_negative x) false in
  forall z, Rabs (z - qval q) <= bpow radix2 (-197) * Rabs (qval q) -> rndF z = rndF (qval q).

(** * Constants *)

Lemma np_bpow_neg (k : nat) : bpow radix2 (- Z.of_nat k) = / 2 ^ k.
Proof. rewrite bpow_opp, bpow_powerRZ, <- pow_powerRZ. reflexivity. Qed.

Lemma np_neg_two_ok : finite np_neg_two /\ B np_neg_two = -2.
Proof.
  split; [exact (bits_finite 13835058055282163712 _ _ _ eq_refl) | ].
  unfold np_neg_two. rewrite (bits_val 13835058055282163712 true 4503599627370496 51 eq_refl).
  cbn [SpecFloat.cond_Zopp]. change (IZR (- 4503599627370496) / 2 ^ 51 = -2). field.
Qed.

Lemma np_tau_ok : finite np_tau /\ B np_tau = 7074237752028440 / 2 ^ 50.
Proof.
  split; [exact (bits_finite 4618760256179416344 _ _ _ eq_refl) | ].
  unfold np_tau. rewrite (bits_val 4618760256179416344 false 7074237752028440 50 eq_refl).
  reflexivity.
Qed.

(** [np_tau] is [RN(2 pi)]. *)
Theorem np_tau_nearest : B np_tau = rndF (2 * PI).
Proof.
  rewrite (proj2 np_tau_ok).
  assert (M : Raux.mag radix2 (2 * PI) = 3%Z :> Z).
  { apply mag_unique. rewrite Rabs_pos_eq by (pose proof PI_RGT_0; lra).
    change (bpow radix2 (3 - 1)) with 4. change (bpow radix2 3) with 8.
    split; interval. }
  assert (C : cexp radix2 (FLT_exp emin prec) (2 * PI) = (-50)%Z).
  { unfold cexp. rewrite M. reflexivity. }
  unfold round, scaled_mantissa. rewrite C.
  rewrite (Znearest_imp (fun n => negb (Z.even n)) _ 7074237752028440%Z); [ | ].
  { unfold F2R. cbn [Fnum Fexp]. change (-50)%Z with (- Z.of_nat 50)%Z.
    rewrite np_bpow_neg. reflexivity. }
  change (bpow radix2 (- -50)) with 1125899906842624. interval with (i_prec 120).
Qed.

(** * The radius *)

Lemma fmt_scaled (k e : Z) : (Z.abs k < 2 ^ 53)%Z -> (-1074 <= e)%Z -> fmtF (IZR k * bpow radix2 e).
Proof.
  intros Hk He. apply generic_format_FLT. apply FLT_spec with (Float radix2 k e).
  - reflexivity.
  - exact Hk.
  - exact He.
Qed.

Lemma np_uniform w : word w ->
  finite (rs_open w) /\ bpow radix2 (-53) <= B (rs_open w) <= 1 - bpow radix2 (-53).
Proof.
  intros W. destruct (rs_open_ok w W) as [F [V _]]. split; [exact F | ].
  assert (K : (0 <= w / 2 ^ 12 <= 2 ^ 52 - 1)%Z).
  { unfold word in W. split; [apply Z.div_pos; lia | ].
    cut (w / 2 ^ 12 < 2 ^ 52)%Z; [lia | ]. apply Z.div_lt_upper_bound; [lia | ].
    change (2 ^ 12 * 2 ^ 52)%Z with (2 ^ 64)%Z. lia. }
  rewrite V. pose proof (bpow_gt_0 radix2 (-53)) as P. split.
  - rewrite <- (Rmult_1_l (bpow radix2 (-53))) at 1. apply Rmult_le_compat_r; [lra | apply IZR_le; lia].
  - replace (1 - bpow radix2 (-53)) with (IZR (2 ^ 53 - 1) * bpow radix2 (-53)).
    + apply Rmult_le_compat_r; [lra | apply IZR_le]. change (2 ^ 53)%Z with (2 * 2 ^ 52)%Z. lia.
    + rewrite minus_IZR. change (IZR (2 ^ 53)) with (bpow radix2 53).
      rewrite Rmult_minus_distr_r, <- bpow_plus. change (bpow radix2 (53 + -53)) with 1. ring.
Qed.

Lemma round_between a b x : fmtF a -> fmtF b -> a <= x <= b -> a <= rndF x <= b.
Proof.
  intros Fa Fb [L H]. split.
  - apply round_ge_generic; try assumption; apply _.
  - apply round_le_generic; try assumption; apply _.
Qed.

Lemma np_ln_le a b : 0 < a -> a <= b -> ln a <= ln b.
Proof.
  intros A [L | ->]; [left; apply ln_increasing; assumption | right; reflexivity].
Qed.

Theorem np_rho_ok w : NormalPairLnLM -> word w ->
  finite (np_rho w) /\
  B (np_rho w) = rndF (sqrt (-2 * rndF (ln (B (rs_open w))))) /\
  bpow radix2 (-26) <= B (np_rho w) <= 1098 / 128.
Proof.
  intros LM W. destruct (np_uniform w W) as [Fu [Ul Uh]].
  set (u := B (rs_open w)) in *.
  pose proof (bpow_gt_0 radix2 (-53)) as P.
  assert (U0 : 0 < u) by lra. assert (U1 : u <> 1) by lra.
  destruct (ln_entry_regular _ Fu U0 U1 (LM w W)) as [Fl Vl]. fold u in Vl.
  assert (Ln : IZR (-147) * bpow radix2 (-2) <= ln u <= IZR (-1) * bpow radix2 (-53)).
  { split.
    - apply Rle_trans with (ln (bpow radix2 (-53))).
      + change (bpow radix2 (-53)) with (/ IZR (2 ^ 53)). change (bpow radix2 (-2)) with (/ 4).
        change (IZR (2 ^ 53)) with 9007199254740992. interval.
      + apply np_ln_le; [exact P | exact Ul].
    - apply Rle_trans with (ln (1 - bpow radix2 (-53))); [apply np_ln_le; lra | ].
      pose proof (exp_ineq1_le (ln (1 - bpow radix2 (-53)))) as E.
      assert (Q : 0 < 1 - bpow radix2 (-53)) by lra.
      rewrite exp_ln in E by exact Q. lra. }
  assert (L : IZR (-147) * bpow radix2 (-2) <= rndF (ln u) <= IZR (-1) * bpow radix2 (-53)).
  { apply round_between; try (apply fmt_scaled; lia). exact Ln. }
  change (bpow radix2 (-2)) with (/ 4) in L.
  destruct np_neg_two_ok as [Fn Vn].
  assert (Prod : bpow radix2 (-52) <= -2 * rndF (ln u) <= 147 / 2).
  { replace (bpow radix2 (-52)) with (2 * bpow radix2 (-53))
      by (change 2 with (bpow radix2 1) at 1; rewrite <- bpow_plus; reflexivity).
    lra. }
  assert (Exact : fmtF (-2 * rndF (ln u))).
  { assert (G : fmtF (rndF (ln u))) by (apply generic_format_round; apply _).
    apply FLT_format_generic in G; [ | exact eq_refl]. destruct G as [f E M Ex].
    apply generic_format_FLT. apply FLT_spec with (Float radix2 (- Fnum f) (Fexp f + 1)).
    - rewrite E. unfold F2R. cbn [Fnum Fexp]. rewrite opp_IZR, bpow_plus.
      change (bpow radix2 1) with 2. ring.
    - cbn [Fnum]. rewrite Z.abs_opp. exact M.
    - cbn [Fexp]. lia. }
  pose proof (bpow_gt_0 radix2 (-52)) as P2.
  destruct (fmul_ok 74 0 np_neg_two (ln_entry (rs_open w)) Fn Fl) as [Fp Vp]; try lia.
  { unfold bnd. rewrite Vn, Vl, Rabs_pos_eq by lra. change (bpow radix2 0) with 1. lra. }
  rewrite Vn, Vl, (round_generic radix2 _ _ _ Exact) in Vp.
  unfold np_rho. rewrite sqrt_rs_ieee.
  destruct (sqrt_ieee (fmul np_neg_two (ln_entry (rs_open w)))) as [Vs Fs].
  rewrite Vp in Vs. split; [apply Fs; split; [exact Fp | rewrite Vp; lra] | ].
  split; [exact Vs | ]. rewrite Vs.
  replace (1098 / 128) with (IZR 549 * bpow radix2 (-6)) by (change (bpow radix2 (-6)) with (/ 64); lra).
  replace (bpow radix2 (-26)) with (IZR 1 * bpow radix2 (-26)) by apply Rmult_1_l.
  apply round_between; try (apply fmt_scaled; lia). rewrite Rmult_1_l. split.
  - replace (bpow radix2 (-26)) with (sqrt (bpow radix2 (-52))).
    + apply sqrt_le_1_alt. lra.
    + change (-52)%Z with (-26 + -26)%Z. rewrite bpow_plus. apply sqrt_square, bpow_ge_0.
  - apply Rle_trans with (sqrt (147 / 2)); [apply sqrt_le_1_alt; lra | ].
    change (bpow radix2 (-6)) with (/ 64). interval.
Qed.

(** * The angle *)

Lemma np_fold_range k : (0 <= np_fold k <= 2 ^ 50)%Z.
Proof.
  unfold np_fold. rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound k (2 ^ 50) ltac:(lia)). destruct (Z.even (np_octant k)); lia.
Qed.

Theorem np_phi_ok m : (0 <= m <= 2 ^ 50)%Z ->
  finite (np_phi m) /\
  B (np_phi m) = rndF (B np_tau * (IZR m * bpow radix2 (-53))) /\
  0 <= B (np_phi m) <= PI / 4.
Proof.
  intros M. destruct (scaled_exact m) as [Fm Vm].
  { change (2 ^ 53)%Z with (8 * 2 ^ 50)%Z. lia. }
  change (b64_mult mode_NE (of_u64 m) unit53) with (fmul (of_u64 m) unit53) in Fm, Vm.
  destruct np_tau_ok as [Ft Vt]. pose proof (bpow_gt_0 radix2 (-53)) as P.
  assert (S : 0 <= IZR m * bpow radix2 (-53) <= / 8).
  { split; [apply Rmult_le_pos; [apply IZR_le; lia | lra] | ].
    replace (/ 8) with (IZR (2 ^ 50) * bpow radix2 (-53)).
    - apply Rmult_le_compat_r; [lra | apply IZR_le; lia].
    - change (IZR (2 ^ 50)) with (bpow radix2 50). rewrite <- bpow_plus. reflexivity. }
  assert (Pr : IZR 0 * bpow radix2 0 <= B np_tau * (IZR m * bpow radix2 (-53))
               <= IZR 7074237752028440 * bpow radix2 (-53)).
  { rewrite Vt. rewrite Rmult_0_l.
    replace (IZR 7074237752028440 * bpow radix2 (-53)) with (7074237752028440 / 2 ^ 50 * / 8)
      by (change (-53)%Z with (- Z.of_nat 53)%Z; rewrite np_bpow_neg;
          change (2 ^ 53) with (2 * (2 * (2 * 2 ^ 50))); field; apply pow_nonzero; lra).
    split; [apply Rmult_le_pos; [ | apply S]; apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat, pow_lt; lra] | ].
    apply Rmult_le_compat_l; [ | apply S].
    apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat, pow_lt; lra]. }
  assert (Top : IZR 7074237752028440 * bpow radix2 (-53) <= PI / 4).
  { change (bpow radix2 (-53)) with (/ IZR (2 ^ 53)). change (IZR (2 ^ 53)) with 9007199254740992.
    interval with (i_prec 100). }
  assert (R : IZR 0 * bpow radix2 0 <= rndF (B np_tau * (IZR m * bpow radix2 (-53)))
              <= IZR 7074237752028440 * bpow radix2 (-53)).
  { apply round_between; try (apply fmt_scaled; lia). exact Pr. }
  destruct (fmul_ok 1 0 np_tau (fmul (of_u64 m) unit53) Ft Fm) as [F V]; try lia.
  { unfold bnd. rewrite Vm. rewrite Rabs_pos_eq by (rewrite Rmult_0_l in Pr; apply Pr).
    change (bpow radix2 0) with 1. rewrite Rmult_1_l. apply Rle_trans with (1 := proj2 Pr).
    apply Rle_trans with (1 := Top). pose proof PI_4. lra. }
  rewrite Vm in V. unfold np_phi. split; [exact F | ]. split; [exact V | ].
  rewrite V. rewrite Rmult_0_l in R. split; [apply R | ].
  apply Rle_trans with (1 := proj2 R). exact Top.
Qed.

(** * Sine and cosine at the angle *)

Lemma np_sin x : TrigSinLM -> finite x -> 0 <= B x <= PI / 4 ->
  (B trig_sin_is_x < B x < bpow radix2 (-24) ->
   trig_fast_decision (bits_of_b64 (b64_abs x)) (trig_negative x) false <> None \/
   let q := trig_accurate64 (bits_of_b64 (b64_abs x)) (trig_negative x) false in
   forall z, Rabs (z - qval q) <= bpow radix2 (-197) * Rabs (qval q) -> rndF z = rndF (qval q)) ->
  finite (trig_sin_entry x) /\ B (trig_sin_entry x) = rndF (sin (B x)).
Proof.
  intros LM F [X0 X1] Checked.
  assert (Abs : Rabs (B x) = B x) by (apply Rabs_pos_eq; exact X0).
  assert (Top : B x <= 2 + 4675 / 8192) by (apply Rle_trans with (1 := X1); interval).
  destruct (Rle_lt_dec (B x) (B trig_sin_is_x)) as [Small | Above].
  { apply trig_sin_entry_correct; try assumption. left. rewrite Abs. exact Small. }
  destruct (Rle_lt_dec (bpow radix2 (-24)) (B x)) as [Large | Between].
  { apply trig_sin_entry_correct; try assumption. right. rewrite Abs. split; assumption. }
  specialize (Checked (conj Above Between)).
  unfold trig_sin_entry. rewrite F.
  assert (Screen : trig_sin_identity x = false)
    by (apply (proj2 (trig_sin_identity_correct x F)); rewrite Abs; exact Above).
  rewrite Screen.
  assert (Floor : bpow radix2 (-63) <= Rabs (B x)).
  { rewrite Abs. apply Rlt_le, Rlt_trans with (2 := Above).
    apply Rle_lt_trans with (bpow radix2 (-26)); [apply bpow_le; lia | apply trig_sin_is_x_bounds]. }
  destruct (trig_fast_decision (bits_of_b64 (b64_abs x)) (trig_negative x) false) as [y | ] eqn:D.
  - destruct (trig_public_finish_decided x false y F Floor D) as [E [Fy V]].
    rewrite E. split; assumption.
  - destruct Checked as [Checked | Checked]; [contradiction Checked; reflexivity | ].
    assert (AbsFinite : finite (b64_abs x)) by (apply trig_abs_finite; exact F).
    pose proof (trig_accurate_value_correct (b64_abs x) (trig_negative x) false AbsFinite
      ltac:(rewrite B_abs; apply Rabs_pos)) as Value.
    cbv zeta in Value, Checked. rewrite (trig_public_argument x F) in Value.
    set (q := trig_accurate64 (bits_of_b64 (b64_abs x)) (trig_negative x) false) in *.
    destruct Value as [Valid Error].
    assert (Mag : Rabs (sin (B x)) <= 1) by (apply Rabs_le, SIN_bound).
    destruct (trig_accurate_round q _ Valid Mag Error) as [Fy V].
    assert (Result : trig_public_finish x false = Q256.to_f64 q).
    { unfold trig_public_finish, trig_finish. rewrite D. reflexivity. }
    rewrite Result. split; [exact Fy | ]. rewrite V. symmetry. apply Checked.
    assert (Small : bpow radix2 (-198) <= / 2) by (change (/ 2) with (bpow radix2 (-1)); apply bpow_le; lia).
    pose proof (Rabs_pos (sin (B x))) as Pv.
    assert (Half : Rabs (sin (B x)) <= 2 * Rabs (qval q)).
    { pose proof (Rabs_triang_inv (sin (B x)) (qval q)) as T.
      rewrite (Rabs_minus_sym (sin (B x))) in T. pose proof (bpow_ge_0 radix2 (-198)). nra. }
    rewrite Rabs_minus_sym. apply Rle_trans with (1 := Error).
    replace (bpow radix2 (-197)) with (bpow radix2 (-198) * 2)
      by (change 2 with (bpow radix2 1) at 1; rewrite <- bpow_plus; reflexivity).
    rewrite Rmult_assoc. apply Rmult_le_compat_l; [apply bpow_ge_0 | exact Half].
Qed.

Lemma np_cos x : TrigCosLM -> finite x -> 0 <= B x <= PI / 4 ->
  finite (trig_cos_entry x) /\ B (trig_cos_entry x) = rndF (cos (B x)).
Proof.
  intros LM F [X0 X1]. apply trig_cos_entry_correct; try assumption.
  rewrite Rabs_pos_eq by exact X0. apply Rle_trans with (1 := X1). interval.
Qed.

(** Neither product of the pair underflows. *)
Theorem np_angle_magnitudes m : (0 <= m <= 2 ^ 50)%Z ->
  (7 / 10 <= cos (B (np_phi m))) /\
  (m = 0%Z /\ B (np_phi m) = 0 \/ bpow radix2 (-51) <= sin (B (np_phi m))).
Proof.
  intros M. destruct (np_phi_ok m M) as [_ [V [X0 X1]]]. split.
  - apply Rle_trans with (cos (PI / 4)); [interval | ].
    pose proof PI_RGT_0. apply cos_decr_1; lra.
  - destruct (Z.eq_dec m 0) as [E | E].
    + left. split; [exact E | ]. rewrite V, E. rewrite Rmult_0_l, Rmult_0_r. apply round_0. apply _.
    + right. destruct np_tau_ok as [_ Vt]. pose proof (bpow_gt_0 radix2 (-53)) as P.
      assert (L : IZR 7074237752028440 * bpow radix2 (-103) <= B (np_phi m)).
      { rewrite V. apply round_ge_generic; [apply _ | apply _ | apply fmt_scaled; lia | ].
        rewrite Vt. change (-103)%Z with (- Z.of_nat 50 + -53)%Z. rewrite bpow_plus, np_bpow_neg.
        replace (IZR 7074237752028440 * (/ 2 ^ 50 * bpow radix2 (-53)))
          with (7074237752028440 / 2 ^ 50 * (1 * bpow radix2 (-53))) by (unfold Rdiv; ring).
        apply Rmult_le_compat_l.
        - apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat, pow_lt; lra].
        - apply Rmult_le_compat_r; [lra | apply IZR_le; lia]. }
      apply Rle_trans with (sin (IZR 7074237752028440 * bpow radix2 (-103))).
      * change (bpow radix2 (-103)) with (/ IZR (2 ^ 103)). change (bpow radix2 (-51)) with (/ IZR (2 ^ 51)).
        change (IZR (2 ^ 103)) with 10141204801825835211973625643008.
        change (IZR (2 ^ 51)) with 2251799813685248. interval with (i_prec 160).
      * pose proof PI_RGT_0. pose proof (bpow_ge_0 radix2 (-103)).
        apply sin_incr_1; [ | | | | exact L]; try lra.
Qed.

(** * The pair *)

Lemma fneg_exact x : finite x -> finite (fneg x) /\ B (fneg x) = - B x.
Proof.
  intros F. unfold fneg, b64_opp. split; [rewrite is_finite_Bopp; exact F | apply B2R_Bopp].
Qed.

Lemma np_orient_ok octant s c : finite s -> finite c -> Rabs (B s) <= 1 -> Rabs (B c) <= 1 ->
  let '(co, si) := np_orient fneg octant s c in
  let '(co', si') := np_orient Ropp octant (B s) (B c) in
  finite co /\ finite si /\ B co = co' /\ B si = si' /\ Rabs co' <= 1 /\ Rabs si' <= 1.
Proof.
  intros Fs Fc Ms Mc. unfold np_orient.
  destruct (negb (Z.land (octant + 1) 2 =? 0)%Z);
  destruct ((2 <=? octant) && (octant <=? 5))%Z%bool, (4 <=? octant)%Z;
  repeat split; try (apply fneg_exact; assumption); try assumption;
  try (rewrite Rabs_Ropp; assumption); try reflexivity.
Qed.

Theorem np_pair_ok w1 w2 :
  TrigSinLM -> TrigCosLM -> NormalPairLnLM -> NormalPairSinChecked -> word w1 -> word w2 ->
  let rho := rndF (sqrt (-2 * rndF (ln (B (rs_open w1))))) in
  let k := Z.shiftr w2 11 in
  let phi := rndF (B np_tau * (IZR (np_fold k) * bpow radix2 (-53))) in
  let '(c, s) := np_orient Ropp (np_octant k) (rndF (sin phi)) (rndF (cos phi)) in
  finite (fst (np_pair w1 w2)) /\ finite (snd (np_pair w1 w2)) /\
  B (fst (np_pair w1 w2)) = rndF (rho * c) /\ B (snd (np_pair w1 w2)) = rndF (rho * s).
Proof.
  intros SinLM CosLM LnLM Checked W1 W2. cbv zeta.
  set (k := Z.shiftr w2 11). pose proof (np_fold_range k) as M.
  destruct (np_phi_ok _ M) as [Fp [Vp Rp]]. rewrite <- Vp.
  destruct (np_sin _ SinLM Fp Rp (Checked _ M)) as [Fs Vs].
  destruct (np_cos _ CosLM Fp Rp) as [Fc Vc].
  destruct (np_rho_ok w1 LnLM W1) as [Fr [Vr [Rl Rh]]]. rewrite <- Vr.
  set (phi := np_phi (np_fold k)) in *.
  assert (Unit : forall v, -1 <= v <= 1 -> Rabs (rndF v) <= 1).
  { intros v Hv. apply abs_round_le_generic; [apply _ | apply _ | | apply Rabs_le, Hv].
    change 1 with (bpow radix2 0). apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
  assert (Ms : Rabs (B (trig_sin_entry phi)) <= 1) by (rewrite Vs; apply Unit, SIN_bound).
  assert (Mc : Rabs (B (trig_cos_entry phi)) <= 1) by (rewrite Vc; apply Unit, COS_bound).
  pose proof (np_orient_ok (np_octant k) _ _ Fs Fc Ms Mc) as O.
  unfold np_pair. fold k. fold phi. rewrite trig_sincos_entry_pair.
  rewrite <- Vs, <- Vc.
  destruct (np_orient fneg (np_octant k) (trig_sin_entry phi) (trig_cos_entry phi)) as [co si].
  destruct (np_orient Ropp (np_octant k) (B (trig_sin_entry phi)) (B (trig_cos_entry phi))) as [co' si'].
  destruct O as [Fco [Fsi [Vco [Vsi [Mco Msi]]]]]. cbn [fst snd].
  assert (Product : forall v, finite v -> Rabs (B v) <= 1 ->
    finite (fmul (np_rho w1) v) /\ B (fmul (np_rho w1) v) = rndF (B (np_rho w1) * B v)).
  { intros v Fv Mv. apply (fmul_ok 9 0); try assumption; try lia.
    unfold bnd. change (bpow radix2 0) with 1. rewrite Rabs_mult.
    pose proof (bpow_gt_0 radix2 (-26)).
    rewrite (Rabs_pos_eq (B (np_rho w1))) by lra. pose proof (Rabs_pos (B v)). nra. }
  destruct (Product co Fco ltac:(rewrite Vco; exact Mco)) as [F1 V1].
  destruct (Product si Fsi ltac:(rewrite Vsi; exact Msi)) as [F2 V2].
  rewrite <- Vco, <- Vsi. repeat split; assumption.
Qed.
