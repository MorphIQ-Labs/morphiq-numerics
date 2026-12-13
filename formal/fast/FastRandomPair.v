(** The bounded pair against the strong pair, over every pair of words
    ([docs/fast_random.md]).

    [fr_pair] transcribes [fast::random::normal_pair]: the shared open uniform
    ([rs_open], [random::unit_open]) and octant fold ([np_fold], [np_phi],
    [random::folded_angle]), the bounded components ([bm_pair64],
    [fast::random::components]) and the shared orientation ([np_orient],
    [random::orient]); extraction compares it with the Rust.

    [fr_pair_ok] composes [bm_pair_ok] with the strong pair's specification
    [np_pair_ok], under the same premises: the published worst-case results
    [TrigSinLM], [TrigCosLM] and [NormalPairLnLM], and the computed
    [NormalPairSinChecked]. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings RandomStreams.
From Interval Require Import Tactic.
Require Import LnAccurate LnEntry TrigQuadrant TrigInputContract TrigFastSelection TrigEntry
 TrigCorrectRounding NormalPairStrong.
Require Import StageGappa FastRandomConstants FastRandomAngular FastRandomBound FastRandomLog FastRandom FastRandomWords.
Open Scope R_scope.

(** * The transcription *)

Definition fr_pair (w1 w2 : Z) : f64 * f64 :=
  let k := Z.shiftr w2 11 in
  let '(c, s) := bm_pair64 (rs_open w1) (np_phi (np_fold k)) in
  np_orient fneg (np_octant k) s c.

(** * Agreement of one component *)

Definition fr_agrees (x y : f64) : Prop :=
  finite x /\ finite y /\ Rabs (B x - B y) <= / 2 ^ 38 /\
  Bsign 53 1024 x = Bsign 53 1024 y /\ (B x = 0 <-> B y = 0).

Lemma fr_bsign_pos (x : f64) : finite x -> 0 < B x -> Bsign 53 1024 x = false.
Proof.
  destruct x as [s | s | s pl e | s m e e0]; intros F P; try discriminate.
  - cbn [B2R] in P. lra.
  - destruct s; [ | reflexivity]. exfalso. cbn [B2R cond_Zopp] in P.
    apply (Rlt_not_le _ _ P). apply Rlt_le, F2R_lt_0. reflexivity.
Qed.

Lemma fr_mul_sign (x y : f64) : finite x -> finite y -> finite (fmul x y) ->
  Bsign 53 1024 (fmul x y) = xorb (Bsign 53 1024 x) (Bsign 53 1024 y).
Proof.
  intros Fx Fy F.
  pose proof (Bmult_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y) as C.
  change (Bmult 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y) with (fmul x y) in C.
  match type of C with context [Rlt_bool ?a ?b] => destruct (Rlt_bool_spec a b) as [_ | _] end.
  - destruct C as [_ [_ C]]. apply C.
    destruct (fmul x y); try discriminate F; reflexivity.
  - exfalso. unfold binary_overflow in C. cbn [overflow_to_inf] in C.
    destruct (fmul x y); try discriminate C; discriminate F.
Qed.

Lemma fr_neg_sign (x : f64) : finite x -> Bsign 53 1024 (fneg x) = negb (Bsign 53 1024 x).
Proof. destruct x; intros F; try discriminate; reflexivity. Qed.

Lemma fr_agrees_neg x y : fr_agrees x y -> fr_agrees (fneg x) (fneg y).
Proof.
  intros (Fx & Fy & D & S & Z0). destruct (fneg_exact x Fx) as [Gx Vx].
  destruct (fneg_exact y Fy) as [Gy Vy]. unfold fr_agrees. rewrite Vx, Vy.
  split; [exact Gx | ]. split; [exact Gy | ]. split.
  { replace (- B x - - B y) with (- (B x - B y)) by ring. rewrite Rabs_Ropp. exact D. }
  split; [rewrite !fr_neg_sign, S by assumption; reflexivity | ].
  split; intros H; lra.
Qed.

Lemma fr_orient octant s s' c c' : fr_agrees s s' -> fr_agrees c c' ->
  fr_agrees (fst (np_orient fneg octant s c)) (fst (np_orient fneg octant s' c')) /\
  fr_agrees (snd (np_orient fneg octant s c)) (snd (np_orient fneg octant s' c')).
Proof.
  intros S C. unfold np_orient.
  destruct (negb (Z.land (octant + 1) 2 =? 0)%Z);
    destruct ((2 <=? octant) && (octant <=? 5))%Z%bool, (4 <=? octant)%Z; cbn [fst snd];
    split; try apply fr_agrees_neg; assumption.
Qed.

(** The strong product by a negated kernel is the negated product. *)
Lemma fr_mul_neg (x y : f64) : finite x -> finite y -> Rabs (B x) <= 1098 / 128 -> Rabs (B y) <= 1 ->
  fmul x (fneg y) = fneg (fmul x y).
Proof.
  intros Fx Fy Mx My. destruct (fneg_exact y Fy) as [Gy Vy].
  assert (M : Rabs (B x * B y) <= 16).
  { rewrite Rabs_mult. apply Rle_trans with (1098 / 128 * 1); [ | lra].
    apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  assert (Bd : forall v, B v = B y \/ B v = - B y -> bnd 1 4 (B x * B v)).
  { intros v [E | E]; unfold bnd; rewrite E; change (bpow radix2 4) with 16; rewrite Rmult_1_l;
      [exact M | rewrite Ropp_mult_distr_r_reverse, Rabs_Ropp; exact M]. }
  destruct (fmul_ok 1 4 x y Fx Fy) as [F1 V1]; try lia; [apply Bd; left; reflexivity | ].
  destruct (fmul_ok 1 4 x (fneg y) Fx Gy) as [F2 V2]; try lia; [apply Bd; right; exact Vy | ].
  destruct (fneg_exact _ F1) as [G1 W1].
  apply B2R_Bsign_inj; try assumption.
  - rewrite V2, W1, V1, Vy, Ropp_mult_distr_r_reverse. apply round_NE_opp.
  - rewrite fr_neg_sign, !fr_mul_sign by assumption. rewrite fr_neg_sign by assumption.
    destruct (Bsign 53 1024 x), (Bsign 53 1024 y); reflexivity.
Qed.

(** * The bounded sine is positive at a positive angle *)

Lemma fr_horner c z q a b r : fmtF b -> fmtF r ->
  Rabs c <= a -> Rabs (z * q) <= b -> a + b <= r -> Rabs (rn (c + rn (z * q))) <= r.
Proof.
  intros Fb Fr C P S.
  assert (Q : Rabs (rn (z * q)) <= b) by (apply abs_round_le_generic; [exact _ | exact _ | exact Fb | exact P]).
  apply abs_round_le_generic; [exact _ | exact _ | exact Fr | ].
  apply Rle_trans with (1 := Rabs_triang _ _). lra.
Qed.

Lemma fr_product z q u v : 0 <= z <= u -> Rabs q <= v -> Rabs (z * q) <= u * v.
Proof.
  intros [Z0 Z1] Q. rewrite Rabs_mult, (Rabs_pos_eq z Z0).
  apply Rmult_le_compat; [exact Z0 | apply Rabs_pos | exact Z1 | exact Q].
Qed.

Lemma fr_sin_value_low x : bpow radix2 (-51) <= x <= bm_limit -> bpow radix2 (-52) <= bm_sin_value x.
Proof.
  intros [X0 X1]. pose proof (bpow_gt_0 radix2 (-51)) as P51.
  assert (F58 : fmtF (5 / 8)).
  { replace (5 / 8) with (IZR 5 * bpow radix2 (-3)) by (change (bpow radix2 (-3)) with (/ 8); lra).
    apply fmt_scaled; lia. }
  assert (Fs : forall k, (Z.abs k < 2 ^ 53)%Z -> fmtF (IZR k * / 64)).
  { intros k K. change (/ 64) with (bpow radix2 (-6)). apply fmt_scaled; [exact K | lia]. }
  unfold bm_sin_value. cbv zeta. set (z := rn (x * x)).
  assert (Z : 0 <= z <= 5 / 8).
  { split.
    - apply round_ge_generic; [exact _ | exact _ | apply generic_format_0 | ].
      apply Rmult_le_pos; lra.
    - apply round_le_generic; [exact _ | exact _ | exact F58 | ].
      apply Rle_trans with (bm_limit * bm_limit).
      + apply Rmult_le_compat; lra.
      + unfold bm_limit. lra. }
  assert (C1 : Rabs (B bm_sin1) <= / 2) by (rewrite bm_sin1_val; interval with (i_prec 60)).
  assert (C2 : Rabs (B bm_sin2) <= / 16) by (rewrite bm_sin2_val; interval with (i_prec 60)).
  assert (C3 : Rabs (B bm_sin3) <= / 32) by (rewrite bm_sin3_val; interval with (i_prec 60)).
  assert (C4 : Rabs (B bm_sin4) <= / 64) by (rewrite bm_sin4_val; interval with (i_prec 60)).
  assert (C5 : Rabs (B bm_sin5) <= / 64) by (rewrite bm_sin5_val; interval with (i_prec 60)).
  assert (Q4 : Rabs (rn (B bm_sin4 + rn (z * B bm_sin5))) <= 4 * / 64).
  { apply (fr_horner _ _ _ (/ 64) (1 * / 64)).
    - apply (Fs 1%Z); lia.
    - apply (Fs 4%Z); lia.
    - exact C4.
    - apply Rle_trans with (1 := fr_product _ _ _ _ Z C5). lra.
    - lra. }
  set (q4 := rn (B bm_sin4 + rn (z * B bm_sin5))) in *.
  assert (Q3 : Rabs (rn (B bm_sin3 + rn (z * q4))) <= 6 * / 64).
  { apply (fr_horner _ _ _ (/ 32) (3 * / 64)).
    - apply (Fs 3%Z); lia.
    - apply (Fs 6%Z); lia.
    - exact C3.
    - apply Rle_trans with (1 := fr_product _ _ _ _ Z Q4). lra.
    - lra. }
  set (q3 := rn (B bm_sin3 + rn (z * q4))) in *.
  assert (Q2 : Rabs (rn (B bm_sin2 + rn (z * q3))) <= 16 * / 64).
  { apply (fr_horner _ _ _ (/ 16) (4 * / 64)).
    - apply (Fs 4%Z); lia.
    - apply (Fs 16%Z); lia.
    - exact C2.
    - apply Rle_trans with (1 := fr_product _ _ _ _ Z Q3). lra.
    - lra. }
  set (q2 := rn (B bm_sin2 + rn (z * q3))) in *.
  assert (Q1 : Rabs (rn (B bm_sin1 + rn (z * q2))) <= 48 * / 64).
  { apply (fr_horner _ _ _ (/ 2) (16 * / 64)).
    - apply (Fs 16%Z); lia.
    - apply (Fs 48%Z); lia.
    - exact C1.
    - apply Rle_trans with (1 := fr_product _ _ _ _ Z Q2). lra.
    - lra. }
  set (q1 := rn (B bm_sin1 + rn (z * q2))) in *.
  assert (Q0 : / 2 <= rn (B bm_sin0 + rn (z * q1))).
  { assert (P : - (30 * / 64) <= rn (z * q1)).
    { apply round_ge_generic; [exact _ | exact _ | apply generic_format_opp, (Fs 30%Z); lia | ].
      assert (A : Rabs (z * q1) <= 30 * / 64)
        by (apply Rle_trans with (1 := fr_product _ _ _ _ Z Q1); lra).
      apply Rabs_le_inv in A. apply A. }
    assert (C0 : 62 * / 64 <= B bm_sin0) by (rewrite bm_sin0_val; interval with (i_prec 60)).
    apply round_ge_generic; [exact _ | exact _ | | lra].
    replace (/ 2) with (IZR 32 * / 64) by lra. apply (Fs 32%Z). lia. }
  apply round_ge_generic; [exact _ | exact _ | | ].
  - apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
  - replace (bpow radix2 (-52)) with (bpow radix2 (-51) * / 2)
      by (change (/ 2) with (bpow radix2 (-1)); rewrite <- bpow_plus; reflexivity).
    apply Rmult_le_compat; [lra | lra | exact X0 | exact Q0].
Qed.

(** * The pair *)

Theorem fr_angle_limit m : (0 <= m <= 2 ^ 50)%Z -> 0 <= B (np_phi m) <= bm_limit.
Proof.
  intros M. destruct (np_phi_ok m M) as [_ [V [P _]]]. split; [exact P | ].
  rewrite V. apply round_le_generic; [exact _ | exact _ | exact FastRandomWords.bm_limit_format | ].
  rewrite (proj2 np_tau_ok). unfold bm_limit.
  apply Rle_trans with (7074237752028440 / 2 ^ 50 * / 8).
  - apply Rmult_le_compat_l.
    + apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat, pow_lt; lra].
    + replace (/ 8) with (IZR (2 ^ 50) * bpow radix2 (-53)).
      * apply Rmult_le_compat_r; [apply bpow_ge_0 | apply IZR_le; lia].
      * change (IZR (2 ^ 50)) with (bpow radix2 50). rewrite <- bpow_plus. reflexivity.
  - replace ((2:R) ^ 50) with 1125899906842624 by ring. lra.
Qed.

(** Both outputs agree with the strong pair's within [2^-38], with the same
    sign bit, and vanish together: in every octant, on every word pair. *)
Theorem fr_pair_ok w1 w2 :
  TrigSinLM -> TrigCosLM -> NormalPairLnLM -> NormalPairSinChecked -> word w1 -> word w2 ->
  fr_agrees (fst (fr_pair w1 w2)) (fst (np_pair w1 w2)) /\
  fr_agrees (snd (fr_pair w1 w2)) (snd (np_pair w1 w2)).
Proof.
  intros SinLM CosLM LnLM Checked W1 W2.
  unfold fr_pair, np_pair. cbv zeta. set (k := Z.shiftr w2 11).
  pose proof (np_fold_range k) as M. set (m := np_fold k) in *.
  destruct (np_phi_ok m M) as [Fp [_ Rp]].
  pose proof (fr_angle_limit m M) as Lp.
  destruct (np_uniform w1 W1) as [Fu [Ul Uh]].
  assert (U : bm_unit <= B (rs_open w1) <= 1 - bm_unit).
  { assert (E : bpow radix2 (-53) = bm_unit).
    { unfold bm_unit. change (bpow radix2 (-53)) with (/ 9007199254740992).
      replace ((2:R) ^ 53) with 9007199254740992 by ring. reflexivity. }
    rewrite E in Ul, Uh. split; assumption. }
  destruct (np_rho_ok w1 LnLM W1) as [Fr [Vr [Rl Rh]]].
  destruct (np_sin _ SinLM Fp Rp (Checked _ M)) as [Fss Vss].
  destruct (np_cos _ CosLM Fp Rp) as [Fsc Vsc].
  set (phi := np_phi m) in *. set (u := rs_open w1) in *. set (rho := np_rho w1) in *.
  pose proof (bm_pair_ok u phi Fu U Fp Lp) as Pair. unfold bm_pair64 in Pair |- *. cbv zeta in Pair |- *.
  destruct Pair as [Ffc [Ffs [Ec Es]]].
  destruct (bm_radius_ok u Fu U) as [Fbr [_ Rmag]].
  destruct (bm_cos_ok phi Fp Lp) as [Fkc Ekc]. destruct (bm_sin_ok phi Fp Lp) as [Fks Eks].
  set (r := bm_radius64 u) in *. set (kc := bm_cos64 phi) in *. set (ks := bm_sin64 phi) in *.
  set (sc := trig_cos_entry phi) in *. set (ss := trig_sin_entry phi) in *.
  rewrite trig_sincos_entry_pair. fold ss sc.
  assert (Unit : forall v, -1 <= v <= 1 -> Rabs (rndF v) <= 1).
  { intros v Hv. apply abs_round_le_generic; [apply _ | apply _ | | apply Rabs_le, Hv].
    change 1 with (bpow radix2 0). apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
  assert (Msc : Rabs (B sc) <= 1) by (rewrite Vsc; apply Unit, COS_bound).
  assert (Mss : Rabs (B ss) <= 1) by (rewrite Vss; apply Unit, SIN_bound).
  pose proof (bpow_gt_0 radix2 (-26)) as P26.
  assert (Mrho : Rabs (B rho) <= 1098 / 128) by (rewrite Rabs_pos_eq by lra; exact Rh).
  (* The strong products. *)
  assert (Product : forall v, finite v -> Rabs (B v) <= 1 ->
    finite (fmul rho v) /\ B (fmul rho v) = rndF (B rho * B v)).
  { intros v Fv Mv. apply (fmul_ok 9 0); try assumption; try lia.
    unfold bnd. change (bpow radix2 0) with 1. rewrite Rabs_mult.
    rewrite (Rabs_pos_eq (B rho)) by lra. pose proof (Rabs_pos (B v)). nra. }
  destruct (Product sc Fsc Msc) as [Fsvc Vsvc]. destruct (Product ss Fss Mss) as [Fsvs Vsvs].
  (* The strong orientation is the orientation of the products. *)
  assert (Oriented : forall octant,
    (let '(co, si) := np_orient fneg octant ss sc in (fmul rho co, fmul rho si))
    = np_orient fneg octant (fmul rho ss) (fmul rho sc)).
  { intros octant. unfold np_orient.
    destruct (negb (Z.land (octant + 1) 2 =? 0)%Z);
      destruct ((2 <=? octant) && (octant <=? 5))%Z%bool, (4 <=? octant)%Z;
      rewrite ?fr_mul_neg by assumption; reflexivity. }
  rewrite Oriented.
  (* The values the bounded pair is compared with are the strong products. *)
  assert (Vsc' : B (fmul rho sc) = bm_strong_component u (cos (B phi))).
  { rewrite Vsvc, Vr, Vsc. reflexivity. }
  assert (Vss' : B (fmul rho ss) = bm_strong_component u (sin (B phi))).
  { rewrite Vsvs, Vr, Vss. reflexivity. }
  rewrite <- Vsc' in Ec. rewrite <- Vss' in Es.
  (* Cosine: both products are positive. *)
  assert (Cos : 11 / 16 <= cos (B phi)).
  { apply Rle_trans with (cos bm_limit); [unfold bm_limit; interval | ].
    assert (L : 0 <= bm_limit <= PI) by (unfold bm_limit; split; interval).
    apply cos_decr_1; lra. }
  assert (F11 : fmtF (11 / 16)).
  { replace (11 / 16) with (IZR 11 * bpow radix2 (-4)) by (change (bpow radix2 (-4)) with (/ 16); lra).
    apply fmt_scaled; lia. }
  assert (Ksc : 11 / 16 <= B sc).
  { rewrite Vsc. apply round_ge_generic; [exact _ | exact _ | exact F11 | exact Cos]. }
  assert (Psc : bpow radix2 (-27) <= B (fmul rho sc)).
  { rewrite Vsvc. apply round_ge_generic; [exact _ | exact _ | | ].
    - apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
    - replace (bpow radix2 (-27)) with (bpow radix2 (-26) * / 2)
        by (change (/ 2) with (bpow radix2 (-1)); rewrite <- bpow_plus; reflexivity).
      apply Rmult_le_compat; [lra | lra | exact Rl | lra]. }
  assert (Kkc : / 2 <= B kc <= 2).
  { apply Rabs_le_inv in Ekc. pose proof (COS_bound (B phi)).
    assert (/ 2 ^ 44 <= / 16) by (replace ((2:R) ^ 44) with 17592186044416 by ring; lra). lra. }
  assert (Small : / 2 ^ 38 < bpow radix2 (-28) /\ bpow radix2 (-27) = 2 * bpow radix2 (-28)).
  { split.
    - change (bpow radix2 (-28)) with (/ 268435456). replace ((2:R) ^ 38) with 274877906944 by ring. lra.
    - replace (bpow radix2 (-27)) with (bpow radix2 1 * bpow radix2 (-28)) by (rewrite <- bpow_plus; reflexivity). reflexivity. }
  assert (Fast : forall v, finite v -> Rabs (B v) <= 2 -> finite (fmul r v) ->
    B (fmul r v) = rndF (B r * B v)).
  { intros v Fv Mv _. apply (fmul_ok 9 1); try assumption; try lia.
    unfold bnd. change (bpow radix2 1) with 2. rewrite Rabs_mult.
    apply Rmult_le_compat; try apply Rabs_pos.
    - exact Rmag.
    - exact Mv. }
  assert (Vfc : B (fmul r kc) = rndF (B r * B kc)).
  { apply Fast; try assumption. apply Rabs_le. lra. }
  assert (Pfc : bpow radix2 (-28) < B (fmul r kc)).
  { apply Rabs_le_inv in Ec. lra. }
  assert (Br : bpow radix2 (-29) <= B r).
  { destruct (Rle_lt_dec (bpow radix2 (-29)) (B r)) as [H | H]; [exact H | exfalso].
    apply (Rlt_irrefl (bpow radix2 (-28))). apply Rlt_le_trans with (1 := Pfc).
    rewrite Vfc. apply round_le_generic; [exact _ | exact _ | | ].
    - apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
    - replace (bpow radix2 (-28)) with (bpow radix2 (-29) * 2)
        by (change 2 with (bpow radix2 1); rewrite <- bpow_plus; reflexivity).
      apply Rle_trans with (bpow radix2 (-29) * B kc).
      + apply Rmult_le_compat_r; lra.
      + apply Rmult_le_compat_l; [apply bpow_ge_0 | lra]. }
  pose proof (bpow_gt_0 radix2 (-29)) as P29.
  assert (Sr : Bsign 53 1024 r = false) by (apply fr_bsign_pos; [exact Fbr | lra]).
  assert (Srho : Bsign 53 1024 rho = false) by (apply fr_bsign_pos; [exact Fr | lra]).
  assert (Cagree : fr_agrees (fmul r kc) (fmul rho sc)).
  { pose proof (bpow_gt_0 radix2 (-27)). pose proof (bpow_gt_0 radix2 (-28)).
    unfold fr_agrees. split; [exact Ffc | ]. split; [exact Fsvc | ]. split; [exact Ec | ]. split.
    - rewrite !fr_mul_sign, Sr, Srho by assumption.
      rewrite (fr_bsign_pos kc), (fr_bsign_pos sc) by (try assumption; lra). reflexivity.
    - split; intros Z0; lra. }
  (* Sine: both vanish at a zero angle and are positive elsewhere. *)
  assert (Sagree : fr_agrees (fmul r ks) (fmul rho ss)).
  { unfold fr_agrees. split; [exact Ffs | ]. split; [exact Fsvs | ]. split; [exact Es | ].
    rewrite !fr_mul_sign, Sr, Srho by assumption. cbn [xorb].
    destruct (np_angle_magnitudes m M) as [_ [[Zm _] | Pos]].
    - assert (Phi : phi = B754_zero 53 1024 false) by (unfold phi; rewrite Zm; vm_compute; reflexivity).
      assert (Ks : ks = B754_zero 53 1024 false) by (unfold ks; rewrite Phi; vm_compute; reflexivity).
      assert (Ss : ss = B754_zero 53 1024 false) by (unfold ss; rewrite Phi; vm_compute; reflexivity).
      split; [rewrite Ks, Ss; reflexivity | ].
      assert (Z1 : B (fmul r ks) = 0).
      { rewrite Fast; [ | exact Fks | rewrite Ks; cbn [B2R]; rewrite Rabs_R0; lra | exact Ffs].
        rewrite Ks. cbn [B2R]. rewrite Rmult_0_r. apply round_0, _. }
      assert (Z2 : B (fmul rho ss) = 0).
      { rewrite Vsvs, Ss. cbn [B2R]. rewrite Rmult_0_r. apply round_0, _. }
      split; intros _; assumption.
    - fold phi in Pos. pose proof (bpow_gt_0 radix2 (-51)) as P51.
      pose proof (bpow_gt_0 radix2 (-52)) as P52.
      assert (Xlow : bpow radix2 (-51) <= B phi).
      { apply Rle_trans with (1 := Pos).
        assert (X1 : B phi <= 1) by (apply Rle_trans with (1 := proj2 Lp); unfold bm_limit; lra).
        assert (Xpi : B phi <= PI) by (pose proof PI2_1; pose proof PI_RGT_0; lra).
        destruct (sin_bound (B phi) 0 (proj1 Lp) Xpi) as [_ H].
        apply Rle_trans with (1 := H).
        unfold sin_approx, sin_term. cbn [sum_f_R0 Nat.mul Nat.add fact pow].
        cbn [INR]. pose proof (proj1 Lp) as X0. set (x := B phi) in *.
        assert (x * x <= 1) by nra.
        assert (0 <= x * x * x) by (apply Rmult_le_pos; [apply Rmult_le_pos | ]; lra).
        assert (x * x * x * (x * x) <= x * x * x) by nra.
        cbn. lra. }
      assert (Vks : bpow radix2 (-52) <= B ks).
      { unfold ks. rewrite (proj2 (bm_sin_ieee phi Fp Lp)).
        apply fr_sin_value_low. split; [exact Xlow | apply Lp]. }
      assert (Vss0 : bpow radix2 (-51) <= B ss).
      { rewrite Vss. apply round_ge_generic; [exact _ | exact _ | | exact Pos].
        apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
      split.
      { rewrite (fr_bsign_pos ks), (fr_bsign_pos ss) by (try assumption; lra). reflexivity. }
      assert (N1 : 0 < B (fmul r ks)).
      { assert (Mks : Rabs (B ks) <= 2).
        { apply Rabs_le_inv in Eks. pose proof (SIN_bound (B phi)).
          assert (/ 2 ^ 44 <= / 16) by (replace ((2:R) ^ 44) with 17592186044416 by ring; lra). apply Rabs_le. lra. }
        rewrite (Fast ks Fks Mks Ffs). apply Rlt_le_trans with (bpow radix2 (-81)); [apply bpow_gt_0 | ].
        apply round_ge_generic; [exact _ | exact _ | | ].
        - apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
        - change (-81)%Z with (-29 + -52)%Z. rewrite bpow_plus.
          apply Rmult_le_compat; try apply bpow_ge_0; assumption. }
      assert (N2 : 0 < B (fmul rho ss)).
      { rewrite Vsvs. apply Rlt_le_trans with (bpow radix2 (-77)); [apply bpow_gt_0 | ].
        apply round_ge_generic; [exact _ | exact _ | | ].
        - apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
        - change (-77)%Z with (-26 + -51)%Z. rewrite bpow_plus.
          apply Rmult_le_compat; try apply bpow_ge_0; assumption. }
      split; intros Z0; lra. }
  apply fr_orient; assumption.
Qed.

(** A zero output of either pair is the same word in the other. *)
Corollary fr_agrees_zero x y : fr_agrees x y -> B y = 0 -> x = y.
Proof.
  intros (Fx & Fy & _ & S & Z0) Zy. apply B2R_Bsign_inj; try assumption.
  rewrite Zy. apply Z0, Zy.
Qed.

Theorem fr_pair_zero_bits w1 w2 :
  TrigSinLM -> TrigCosLM -> NormalPairLnLM -> NormalPairSinChecked -> word w1 -> word w2 ->
  (B (fst (np_pair w1 w2)) = 0 -> fst (fr_pair w1 w2) = fst (np_pair w1 w2)) /\
  (B (snd (np_pair w1 w2)) = 0 -> snd (fr_pair w1 w2) = snd (np_pair w1 w2)).
Proof.
  intros A B0 C D E F. destruct (fr_pair_ok w1 w2 A B0 C D E F) as [G H].
  split; apply fr_agrees_zero; assumption.
Qed.
