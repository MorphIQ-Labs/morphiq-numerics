(** [log_sum_exp] never overflows, at every slice length (docs/log_space.md
    §1): with a finite element and no NaN or [+∞], the result is finite and at
    least the largest element. LogSumExp.v's error bound stops at [2^20 + 1]
    finite elements; this statement has no length limit.

    The streaming Sum2 saturates below [2^54], its total [pi + sigma] never
    goes negative, and so [ln_1p] is taken on [0, 2^55]. The only premise is
    [exp]'s [exp_far], as in [log_sum_exp_bounded]. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core Relative Plus_error IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Encodings.
From Binary64 Require Reduce.
Require Import Exp2 ExpAccurate ExpFast ExpEntry LnEntry LogDiffExp LogSumExp.
Import ListNotations.

Open Scope R_scope.

Notation u := Reduce.u.
Notation F := fmtF.
Notation t74 := ld_t74.
Notation t75 := ld_t75.

(** * Rounding facts *)

Lemma rnd_le_F z f : F f -> z <= f -> rndF z <= f.
Proof. intros Ff H. apply round_le_generic; auto with typeclass_instances. Qed.

Lemma F_le_rnd f z : F f -> f <= z -> f <= rndF z.
Proof. intros Ff H. apply round_ge_generic; auto with typeclass_instances. Qed.

(** A sum of two binary64 numbers rounds with no underflow term. *)
Lemma sum_relative x y : F x -> F y ->
  exists e, Rabs e <= u /\ rndF (x + y) = (x + y) * (1 + e).
Proof.
  intros Fx Fy.
  destruct (FLT_plus_error_N_ex radix2 emin prec (fun n => negb (Z.even n)) x y Fx Fy) as [e [He Hr]].
  exists e. split; [ | exact Hr].
  apply Rle_trans with (1 := He).
  assert (E : u_ro radix2 prec = u).
  { unfold u_ro, u, Reduce.u, prec. change (- (53) + 1)%Z with (-52)%Z.
    change (bpow radix2 (-52)) with (/ 4503599627370496). lra. }
  rewrite E.
  assert (U0 : 0 < u) by (unfold u, Reduce.u; lra).
  unfold Rdiv. apply Rle_trans with (u * 1); [ | lra].
  apply Rmult_le_compat_l; [lra | ]. rewrite <- Rinv_1. apply Rinv_le; lra.
Qed.

(** Rounding at most doubles: zero is representable. *)
Lemma rnd_twice z : Rabs (rndF z) <= 2 * Rabs z.
Proof.
  assert (H : Rabs (rndF z - z) <= Rabs z).
  { pose proof (Reduce.plus_error_term 0 z (generic_format_0 _ _)) as E.
    rewrite Rplus_0_l in E. exact E. }
  replace (rndF z) with (z + (rndF z - z)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). lra.
Qed.

(** A nonnegative number absorbs an addend below [2^-55] of it. *)
Lemma absorb f d : F f -> 0 <= f -> 0 <= d <= bpow radix2 (-55) * f -> rndF (f + d) <= f.
Proof.
  intros Ff Pf Hd.
  destruct (Req_dec f 0) as [Z | Z].
  { assert (d = 0) by (rewrite Z, Rmult_0_r in Hd; lra).
    rewrite Z, H, Rplus_0_l, round_0 by auto with typeclass_instances. lra. }
  assert (P : 0 < f) by lra.
  apply (round_N_le_midp radix2 (FLT_exp emin prec) (fun n => negb (Z.even n)) f (f + d) Ff).
  rewrite succ_eq_pos by exact Pf.
  assert (U : f * bpow radix2 (- prec) < ulp radix2 (FLT_exp emin prec) f).
  { pose proof (ulp_FLT_gt radix2 emin prec f) as G. rewrite (Rabs_pos_eq f Pf) in G. exact G. }
  assert (B55 : bpow radix2 (-55) * f < f * bpow radix2 (- prec) / 2).
  { unfold prec. change (- (53))%Z with (-53)%Z.
    change (bpow radix2 (-55)) with (/ 36028797018963968).
    change (bpow radix2 (-53)) with (/ 9007199254740992). lra. }
  lra.
Qed.

(** * The accumulator never goes negative *)

(** One term's two summands [a = eh], [b = RN(eh·dl)], in real values:
    [0 <= pi] and [- pi <= sigma] are kept. *)
Lemma sum2_pair_nonneg pi sigma a b q1 q2 :
  F pi -> F sigma -> F a -> 0 <= pi -> - pi <= sigma -> 0 < a -> Rabs b <= bpow radix2 (-40) * a ->
  let p1 := rndF (pi + a) in
  let p2 := rndF (p1 + b) in
  F b -> q1 = pi + a - p1 -> q2 = p1 + b - p2 ->
  0 <= p2 /\ - p2 <= rndF (rndF (sigma + q1) + q2).
Proof.
  intros Fp Fs Fa P0 S0 A0 Hb p1 p2 Fb E1 E2.
  assert (B40 : 0 <= bpow radix2 (-40) <= / 1000000).
  { split; [apply bpow_ge_0 | ]. change (bpow radix2 (-40)) with (/ 1099511627776). lra. }
  assert (Hb' : Rabs b <= a / 1000000).
  { apply Rle_trans with (1 := Hb). unfold Rdiv. rewrite (Rmult_comm a).
    apply Rmult_le_compat_r; lra. }
  pose proof (Rabs_le_inv _ _ Hb') as Bb.
  assert (A1 : a <= p1) by (apply F_le_rnd; [exact Fa | lra]).
  assert (F1 : F p1) by apply fmtF_rnd.
  assert (P2 : 0 <= p2) by (apply F_le_rnd; [apply generic_format_0 | lra]).
  assert (F2 : F p2) by apply fmtF_rnd.
  split; [exact P2 | ].
  set (s1 := rndF (sigma + q1)).
  assert (L1 : - p1 <= s1).
  { apply F_le_rnd; [apply generic_format_opp; exact F1 | lra]. }
  destruct (Rle_or_lt 0 b) as [Bp | Bn].
  { apply F_le_rnd; [apply generic_format_opp; exact F2 | lra]. }
  destruct (Rle_or_lt a (bpow radix2 (-16) * p2)) as [Small | Big].
  - (* [b] is far below [p2]'s ulp: the sum cannot round past [- p2] *)
    assert (R : rndF (p2 + - b) <= p2).
    { apply absorb; [exact F2 | exact P2 | ]. split; [lra | ].
      rewrite (Rabs_left b Bn) in Hb. apply Rle_trans with (1 := Hb).
      apply Rle_trans with (bpow radix2 (-40) * (bpow radix2 (-16) * p2)).
      - apply Rmult_le_compat_l; [apply B40 | exact Small].
      - rewrite <- Rmult_assoc. apply Rmult_le_compat_r; [exact P2 | ].
        rewrite <- bpow_plus. apply bpow_le. lia. }
    apply Rle_trans with (rndF (- p2 + b)).
    + replace (- p2 + b) with (- (p2 + - b)) by ring. rewrite round_NE_opp.
      apply Ropp_le_contravar. exact R.
    + apply round_le; auto with typeclass_instances. lra.
  - (* [a] is comparable with [p2]: the margin covers the rounding of [s1] *)
    destruct (sum_relative a (- p1) Fa (generic_format_opp _ _ _ F1)) as [e [He Hr]].
    destruct (sum_relative p1 b F1 Fb) as [e' [He' Hr']]. fold p2 in Hr'.
    assert (U : 0 <= u <= / 1000000) by (unfold u, Reduce.u; lra).
    apply Rabs_le_inv in He. apply Rabs_le_inv in He'.
    assert (p1pos : 0 < p1) by lra.
    assert (L2 : a - p1 - u * p1 <= s1).
    { apply Rle_trans with (rndF (a + - p1)).
      - rewrite Hr. assert (- (u * p1) <= (a + - p1) * e); [ | lra].
        replace ((a + - p1) * e) with (- ((p1 - a) * e)) by ring. apply Ropp_le_contravar.
        rewrite (Rmult_comm u). apply Rle_trans with ((p1 - a) * u).
        + apply Rmult_le_compat_l; lra.
        + apply Rmult_le_compat_r; lra.
      - apply round_le; auto with typeclass_instances. lra. }
    assert (Half : p1 <= 2 * p2).
    { assert (Low : p1 * (/ 2 + / 4) <= p1 + b) by lra.
      assert ((p1 * (/ 2 + / 4)) * (1 - / 1000000) <= (p1 + b) * (1 + e')) by
        (apply Rmult_le_compat; lra).
      lra. }
    assert (Up : u * p1 <= a / 2).
    { assert (Big' : p2 <= 65536 * a).
      { change (bpow radix2 (-16)) with (/ 65536) in Big. lra. }
      apply Rle_trans with (u * (131072 * a)).
      - apply Rmult_le_compat_l; lra.
      - unfold u, Reduce.u. lra. }
    apply F_le_rnd; [apply generic_format_opp; exact F2 | lra].
Qed.

(** * The streaming state *)

Definition big : R := bpow radix2 56.

Definition safe (st : f64 * f64) : Prop :=
  finite (fst st) /\ finite (snd st) /\ 0 <= B (fst st) <= big /\
  - B (fst st) <= B (snd st) <= big.

Lemma big_fmt : F big.
Proof. apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. Qed.

Lemma big_ge : 1 <= big.
Proof. unfold big. change 1 with (bpow radix2 0). apply bpow_le. lia. Qed.

Lemma saturate x y : F x -> Rabs x <= big -> Rabs y <= 1 -> Rabs (rndF (x + y)) <= big.
Proof.
  intros Fx Hx Hy. pose proof big_ge as G.
  assert (A : rndF (big + 1) <= big).
  { apply absorb; [exact big_fmt | lra | ]. split; [lra | ].
    unfold big. rewrite <- bpow_plus. change (-55 + 56)%Z with 1%Z. change (bpow radix2 1) with 2. lra. }
  apply Rabs_le_inv in Hx. apply Rabs_le_inv in Hy. apply Rabs_le. split.
  - apply Rle_trans with (rndF (- (big + 1))).
    + rewrite round_NE_opp. apply Ropp_le_contravar. exact A.
    + apply round_le; auto with typeclass_instances. lra.
  - apply Rle_trans with (2 := A). apply round_le; auto with typeclass_instances. lra.
Qed.

Lemma fadd_57 x y : finite x -> finite y -> Rabs (B x + B y) <= bpow radix2 57 ->
  finite (fadd x y) /\ B (fadd x y) = rndF (B x + B y).
Proof.
  intros Fx Fy H.
  assert (P : (1 < 2 ^ (1024 - 57))%Z).
  { change (1024 - 57)%Z with 967%Z. apply (Z.pow_gt_1 2 967); lia. }
  apply (fadd_ok 1 57 x y Fx Fy ltac:(lia) ltac:(lia) P ltac:(lia)).
  unfold bnd. rewrite Rmult_1_l. exact H.
Qed.

(** One [two_sum] step of the stream. *)
Lemma step_ok pi sigma a : finite pi -> finite sigma -> finite a ->
  Rabs (B pi) <= big -> Rabs (B sigma) <= big -> Rabs (B a) <= 1 ->
  exists p1 s1 q, Reduce.sum2_step (pi, sigma) a = (p1, s1) /\
  finite p1 /\ finite s1 /\ B p1 = rndF (B pi + B a) /\ Rabs (B p1) <= big /\ Rabs (B s1) <= big /\
  q = B pi + B a - rndF (B pi + B a) /\ B s1 = rndF (B sigma + q).
Proof.
  intros Fp Fs Fa Hp Hs Ha.
  assert (Big20 : big <= bpow radix2 1020) by (unfold big; apply bpow_le; lia).
  assert (A20 : Rabs (B a) <= bpow radix2 1020).
  { apply Rle_trans with (1 := Ha). apply Rle_trans with big; [exact big_ge | exact Big20]. }
  pose proof (two_sum_ieee pi a Fp Fa ltac:(lra) A20) as T.
  assert (Step : Reduce.sum2_step (pi, sigma) a
                 = (fst (two_sum64 pi a), fadd sigma (snd (two_sum64 pi a)))).
  { unfold Reduce.sum2_step. cbn [fst snd]. destruct (two_sum64 pi a); reflexivity. }
  rewrite Step. clear Step.
  destruct (two_sum64 pi a) as [next q]. cbn [fst snd]. destruct T as [Fn [Fq [En Ex]]].
  assert (Bn : Rabs (B next) <= big) by (rewrite En; apply saturate; [apply B_fmt | exact Hp | exact Ha]).
  assert (Vq : B q = B pi + B a - rndF (B pi + B a)) by (rewrite <- En; lra).
  assert (Bq : Rabs (B q) <= 1).
  { rewrite Vq. rewrite Rabs_minus_sym. apply Rle_trans with (2 := Ha).
    apply Reduce.plus_error_term. apply B_fmt. }
  assert (Sum : Rabs (B sigma + B q) <= bpow radix2 57).
  { apply Rle_trans with (1 := Rabs_triang _ _).
    replace (bpow radix2 57) with (big + big).
    - pose proof big_ge. lra.
    - unfold big. change (bpow radix2 57) with (2 * bpow radix2 56). ring. }
  destruct (fadd_57 sigma q Fs Fq Sum) as [Fsq Vsq].
  assert (Bs : Rabs (B (fadd sigma q)) <= big).
  { rewrite Vsq. apply saturate; [apply B_fmt | exact Hs | exact Bq]. }
  exists next, (fadd sigma q), (B q). repeat split; assumption.
Qed.

(** A term adds nothing, or [eh] in (0, 1] and a far smaller correction. *)
Definition shape (s : list f64) : Prop :=
  s = [] \/
  exists a b, s = [a; b] /\ finite a /\ finite b /\ 0 < B a <= 1 /\ Rabs (B b) <= bpow radix2 (-40) * B a.

Lemma shape_step s st : shape s -> safe st -> safe (fold_left Reduce.sum2_step s st).
Proof.
  intros [-> | [a [b [-> [Fa [Fb [Ha Hb]]]]]]] S; [exact S | ].
  destruct st as [pi sigma]. destruct S as [Fp [Fs [Hp Hs]]]. cbn [fst snd] in *.
  cbn [fold_left].
  pose proof big_ge as G.
  assert (Ap : Rabs (B pi) <= big) by (rewrite Rabs_pos_eq; lra).
  assert (As : Rabs (B sigma) <= big) by (apply Rabs_le; lra).
  assert (Aa : Rabs (B a) <= 1) by (rewrite Rabs_pos_eq; lra).
  assert (B40 : bpow radix2 (-40) <= 1) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
  assert (Ab : Rabs (B b) <= 1).
  { apply Rle_trans with (1 := Hb). rewrite <- (Rmult_1_r 1).
    apply Rmult_le_compat; [apply bpow_ge_0 | lra | exact B40 | lra]. }
  destruct (step_ok pi sigma a Fp Fs Fa Ap As Aa)
    as [p1 [s1 [q1 [E1 [Fp1 [Fs1 [V1 [Bp1 [Bs1 [Q1 W1]]]]]]]]]].
  unfold f64 in *. rewrite E1.
  destruct (step_ok p1 s1 b Fp1 Fs1 Fb Bp1 Bs1 Ab)
    as [p2 [s2 [q2 [E2 [Fp2 [Fs2 [V2 [Bp2 [Bs2 [Q2 W2]]]]]]]]]].
  rewrite E2.
  rewrite V1 in Q2, V2.
  destruct (sum2_pair_nonneg (B pi) (B sigma) (B a) (B b) q1 q2 (B_fmt pi) (B_fmt sigma) (B_fmt a)
              (proj1 Hp) (proj1 Hs) (proj1 Ha) Hb (B_fmt b) Q1 Q2) as [N1 N2].
  rewrite <- V2 in N1. rewrite <- W1, <- W2, <- V2 in N2.
  unfold safe. cbn [fst snd].
  apply Rabs_le_inv in Bp2. apply Rabs_le_inv in Bs2.
  repeat split; try assumption; lra.
Qed.

Lemma term_shape m v : finite m -> finite v -> B v <= B m -> exp_far (fst (two_sum64 v (fneg m))) ->
  shape (term m v).
Proof.
  intros Fm Fv Le Far.
  pose proof (term_bound m v Fm Fv Le Far) as [Fin _].
  assert (Czero : finite c_zero /\ B c_zero = 0) by (split; [exact c_zero_finite | exact c_zero_val]).
  set (d := B v - B m). assert (dle : d <= 0) by (unfold d; lra).
  assert (Cases :
    (let '(dh, dl) := two_sum64 v (fneg m) in
       finite dh /\ finite dl /\ B dh = rndF d /\ B dh + B dl = d) \/
    lf_eq (exp_entry (fst (two_sum64 v (fneg m)))) c_zero = true).
  { assert (Huge : Rabs (B m) <= bpow radix2 1020 /\ Rabs (B v) <= bpow radix2 1020 \/
                   B v = B m \/ B v < B m /\ bpow radix2 966 <= B m - B v).
    { destruct (Rle_or_lt (Rabs (B m)) (bpow radix2 1020)) as [Hm | Hm];
        [destruct (Rle_or_lt (Rabs (B v)) (bpow radix2 1020)) as [Hv | Hv]; [left; split; assumption | ] | ];
        (destruct (Req_dec (B v) (B m)) as [Q | Q]; [right; left; exact Q | right; right; split; [lra | ]];
         rewrite <- (Rabs_pos_eq (B m - B v)) by lra).
      - rewrite Rabs_minus_sym. apply huge_gap; [apply B_fmt | apply B_fmt | exact Hv | exact Q].
      - apply huge_gap; [apply B_fmt | apply B_fmt | exact Hm | lra]. }
    destruct Huge as [[Hm Hv] | [Q | [Lt Gap]]].
    - left. exact (reduction_exact m v Fm Fv Hm Hv).
    - left. pose proof (equal_reduction v m Fv Fm Q) as R. destruct (two_sum64 v (fneg m)) as [dh dl].
      destruct R as [Fd [Fl [Vd Vl]]]. assert (Z : d = 0) by (unfold d; lra).
      rewrite Z, round_0 by auto with typeclass_instances. repeat split; try assumption. lra.
    - right. pose proof (huge_difference m v Fm Fv Lt Gap) as H. cbv zeta in H.
      assert (B966 : 800 <= bpow radix2 966)
        by (apply Rle_trans with (bpow radix2 10); [change (bpow radix2 10) with 1024; lra | apply bpow_le; lia]).
      destruct H as [[Fd Vd] | Inf]; [ | rewrite Inf; vm_compute; reflexivity].
      set (dh := fst (two_sum64 v (fneg m))) in *.
      assert (Below : B dh < B c_x_overflow)
        by (rewrite c_x_overflow_val; assert (0 < 6243314768165360 / 2 ^ 43) by interval; lra).
      assert (Cz : B dh <= B c_x_zero)
        by (rewrite c_x_zero_val; assert (-800 <= -6554261109157970 / 2 ^ 43) by interval; lra).
      destruct (exp_entry_finite dh Fd ltac:(intros [K _]; lra)) as [_ V]. destruct (V Below) as [Fe Ve].
      apply (proj2 (lf_eq_ok _ _ Fe (proj1 Czero))). rewrite Ve, (proj2 Czero).
      apply rnd_near_tiny; [apply generic_format_0 | rewrite Rabs_R0; unfold ld_t75; interval with (i_prec 100) | ].
      rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos).
      apply Rle_lt_trans with (exp (-800)).
      { destruct (Req_dec (B dh) (-800)) as [K | K]; [rewrite K; apply Rle_refl | left; apply exp_increasing; lra]. }
      unfold ld_t75. interval with (i_prec 100). }
  unfold term in *. destruct (two_sum64 v (fneg m)) as [dh dl] eqn:TS. cbn [fst] in Far, Cases.
  destruct (lf_eq (exp_entry dh) c_zero) eqn:Z; [left; reflexivity | right].
  destruct Cases as [[Fd [Fl [Ed Es]]] | C]; [ | discriminate C].
  exists (exp_entry dh), (fmul (exp_entry dh) dl). split; [reflexivity | ].
  inversion Fin as [ | w s [Fe He] Fin' E0]; subst w s.
  inversion Fin' as [ | w s [Fp Hp] Fin'' E1]; subst w s.
  split; [exact Fe | split; [exact Fp | ]].
  assert (dhle : B dh <= 0).
  { rewrite Ed. apply round_le_generic; auto with typeclass_instances. apply generic_format_0. }
  assert (Below : B dh < B c_x_overflow).
  { rewrite c_x_overflow_val. assert (0 < 6243314768165360 / 2 ^ 43) by interval. lra. }
  destruct (exp_entry_finite dh Fd) as [_ V]. { intros [K _]. exact (Far Fd K). }
  destruct (V Below) as [_ Ve]. set (eh := exp_entry dh) in *.
  assert (Ne : B eh <> 0).
  { intros K. assert (lf_eq eh c_zero = true) by (apply (lf_eq_ok _ _ Fe (proj1 Czero)); rewrite (proj2 Czero); exact K).
    congruence. }
  assert (ehpos : 0 < B eh).
  { assert (0 <= B eh).
    { rewrite Ve. apply round_ge_generic; auto with typeclass_instances; [apply generic_format_0 | left; apply exp_pos]. }
    lra. }
  assert (ehb : B eh <= 1).
  { rewrite Ve. apply round_le_generic; auto with typeclass_instances.
    - change 1 with (bpow radix2 0). apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
    - rewrite <- exp_0. destruct (Rle_lt_or_eq_dec _ _ dhle) as [K | K]; [left; apply exp_increasing; exact K | rewrite K; apply Rle_refl]. }
  split; [split; assumption | ].
  assert (Dlow : -746 < B dh).
  { destruct (Rlt_or_le (-746) (B dh)) as [K | K]; [exact K | exfalso]. apply Ne. rewrite Ve.
    apply rnd_near_tiny; [apply generic_format_0 | rewrite Rabs_R0; unfold ld_t75; interval with (i_prec 100) | ].
    rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos).
    apply Rle_lt_trans with (exp (-746)).
    - destruct (Req_dec (B dh) (-746)) as [Q | Q]; [rewrite Q; apply Rle_refl | left; apply exp_increasing; lra].
    - unfold ld_t75. interval with (i_prec 100). }
  assert (Tail : Rabs (B dl) <= u * Rabs (B dh))
    by (apply (reduction_tail (B v) (B m) (B dh) (B dl) (B_fmt v) (B_fmt m) Ed Es)).
  assert (D : Rabs (B dl) <= bpow radix2 (-41)).
  { apply Rle_trans with (1 := Tail). rewrite (Rabs_left1 (B dh)) by exact dhle.
    apply Rle_trans with (u * 746).
    - apply Rmult_le_compat_l; [unfold u, Reduce.u; lra | lra].
    - change (bpow radix2 (-41)) with (/ 2199023255552). unfold u, Reduce.u. lra. }
  assert (P1 : Rabs (B eh * B dl) <= bpow radix2 (-41) * B eh).
  { rewrite Rabs_mult, (Rabs_pos_eq (B eh)) by lra. rewrite Rmult_comm.
    apply Rmult_le_compat_r; lra. }
  assert (B41 : bpow radix2 (-41) <= 1) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
  assert (Pm : Rabs (B eh * B dl) <= 1).
  { apply Rle_trans with (1 := P1). rewrite <- (Rmult_1_r 1).
    apply Rmult_le_compat; [apply bpow_ge_0 | lra | exact B41 | exact ehb]. }
  destruct (fmul_ok 1 0 eh dl Fe Fl ltac:(lia) ltac:(lia) ltac:(change (2 ^ (1024 - 0))%Z with (2 ^ 1024)%Z;
    apply (Z.pow_gt_1 2 1024); lia) ltac:(lia)) as [_ Vp].
  { unfold bnd. change (bpow radix2 0) with 1. lra. }
  rewrite Vp. apply Rle_trans with (1 := rnd_twice _).
  replace (bpow radix2 (-40)) with (2 * bpow radix2 (-41)).
  - rewrite Rmult_assoc. apply Rmult_le_compat_l; lra.
  - change (bpow radix2 (-40)) with (/ 1099511627776). change (bpow radix2 (-41)) with (/ 2199023255552). lra.
Qed.

Lemma summands_safe m l : finite m ->
  (forall v, In v l -> finite v /\ B v <= B m /\ exp_far (fst (two_sum64 v (fneg m)))) ->
  forall st, safe st -> safe (fold_left Reduce.sum2_step (summands m l) st).
Proof.
  intros Fm. induction l as [ | v l IH]; intros H st S; [exact S | ].
  unfold summands. cbn [flat_map]. fold (summands m l). rewrite fold_left_app.
  apply IH; [intros w Hw; apply H; right; exact Hw | ].
  destruct (H v (or_introl eq_refl)) as [Fv [Le Far]].
  apply shape_step; [apply term_shape; assumption | exact S].
Qed.

Lemma start_safe : safe lse_start.
Proof.
  assert (Z : finite Reduce.zero /\ B Reduce.zero = 0) by (split; vm_compute; reflexivity).
  destruct Z as [Fz Vz]. pose proof big_ge as G.
  unfold safe, lse_start. cbn [fst snd]. rewrite Vz. repeat split; try assumption; lra.
Qed.

(** [ŷ = RN(m + ln_1p(t̂))] for a safe state: finite, at least [m]. *)
Lemma finish_safe m st : finite m -> safe st ->
  finite (lse_finish m (lse_total st)) /\ B m <= B (lse_finish m (lse_total st)).
Proof.
  intros Fm [Fp [Fs [Hp Hs]]]. pose proof big_ge as G.
  assert (Big57 : big + big = bpow radix2 57).
  { unfold big. change (bpow radix2 57) with (2 * bpow radix2 56). ring. }
  assert (Sum : Rabs (B (fst st) + B (snd st)) <= bpow radix2 57).
  { rewrite <- Big57. apply Rabs_le. lra. }
  destruct (fadd_57 _ _ Fp Fs Sum) as [Ft Vt]. fold (lse_total st) in Ft, Vt.
  set (t := lse_total st) in *.
  assert (T0 : 0 <= B t).
  { rewrite Vt. apply F_le_rnd; [apply generic_format_0 | lra]. }
  assert (T1 : B t <= bpow radix2 57).
  { rewrite Vt. apply rnd_le_F; [apply generic_format_bpow; unfold FLT_exp, emin, prec; lia | ].
    rewrite <- Big57. lra. }
  unfold lse_finish. destruct (lf_eq t c_zero); [split; [exact Fm | lra] | ].
  destruct (ln1p_entry_regular t Ft ltac:(lra)) as [Fln [v [Vv Hv]]].
  rewrite (pow2_neg 123) in Hv; change (- Z.of_nat 123)%Z with (-123)%Z in Hv.
  set (M := ln (1 + B t)) in *.
  assert (M0 : 0 <= M) by (unfold M; rewrite <- ln_1; apply ln_le; lra).
  assert (M1 : M <= 40).
  { unfold M. apply Rle_trans with (ln (1 + bpow radix2 57)); [apply ln_le; lra | ].
    change (bpow radix2 57) with 144115188075855872. interval. }
  assert (B123 : 0 <= bpow radix2 (-123) <= / 2).
  { split; [apply bpow_ge_0 | ]. change (/ 2) with (bpow radix2 (-1)). apply bpow_le. lia. }
  rewrite (Rabs_pos_eq M M0) in Hv. apply Rabs_le_inv in Hv.
  assert (Small : bpow radix2 (-123) * M <= / 2 * M) by (apply Rmult_le_compat_r; lra).
  assert (V0 : 0 <= v) by lra. assert (V2 : v <= 64) by lra.
  assert (Lb : 0 <= B (ln1p_entry t) <= 64).
  { rewrite Vv. split.
    - apply F_le_rnd; [apply generic_format_0 | exact V0].
    - apply rnd_le_F; [ | exact V2].
      change 64 with (bpow radix2 6). apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
  destruct (add_finite m (ln1p_entry t) Fm Fln) as [Fy Vy].
  { rewrite Rabs_pos_eq; lra. }
  split; [exact Fy | ]. rewrite Vy. apply F_le_rnd; [apply B_fmt | lra].
Qed.

(** * Every length *)

Theorem log_sum_exp_never_overflows x m : Forall elem x -> In m x -> finite m ->
  (forall v, In v x -> finite v -> B v <= B m) ->
  (forall top v, In top x -> In v x -> finite top -> finite v -> B top = B m ->
     exp_far (fst (two_sum64 v (fneg top)))) ->
  finite (log_sum_exp x) /\ B m <= B (log_sum_exp x).
Proof.
  intros Hx Im Fm Max Far.
  destruct (shift_max x Hx (ex_intro _ m (conj Im Fm))) as [top [j [E [Ft [Hj Mt]]]]].
  assert (It : In top x) by (apply nth_error_In with j; exact Hj).
  assert (Eq : B top = B m) by (apply Rle_antisym; [apply Max; assumption | apply Mt; assumption]).
  rewrite log_sum_exp_general. unfold lse_general. rewrite E, (lse_terms_sum x top Hx), <- Eq.
  apply finish_safe; [exact Ft | ].
  apply summands_safe; [exact Ft | | exact start_safe].
  intros v Hv. destruct (others_in x 0 j v Hv) as [Iv Fv].
  split; [exact Fv | split; [apply Mt; assumption | apply Far; assumption]].
Qed.
