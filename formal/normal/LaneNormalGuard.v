(** The lane kernels' rounding test for the cdf family: the interval
    [h + l +- |h|*2^-64] rounds to one word.  When the candidate's words are
    within [0.9*|h|*2^-64] of a target [Z], a lane that accepts holds [rndF Z],
    for every [|h|] from [2^-1000] to [2] (the guard itself rounds in the
    subnormal range at the bottom of that interval). *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core Mult_error IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul Binary64Grid RoundingConstant RoundingTest Encodings.
Require Import StageGappa ErfcxConstants ErfcxDecision ErfcxGaussianTarget NormalFastDecision NormalTailFirst NormalCentered NormalTailAnalytic NormalTailRange NormalErfcxSensitivity.
Open Scope R_scope.

Theorem guard_decide h l v Z eps : finite h -> finite l -> B h = rndF (B h + B l) ->
  bpow radix2 (-1001) <= Rabs (B h) <= 2 ->
  Rabs (Z - (B h + B l)) <= eps -> eps <= 9 / 10 * (Rabs (B h) * bpow radix2 (-64)) ->
  normal_interval_decide64 h l (fmul (b64_abs h) (erfcx_pow2 (-64))) = Some v ->
  finite v /\ B v = rndF Z.
Proof.
  intros Fh Fl Norm [Ulo Uhi] Err Eps Dec.
  set (u := Rabs (B h)) in *.
  set (t := bpow radix2 (-64)).
  pose proof (bpow_gt_0 radix2 (-1001)) as P1000.
  assert (Upos : 0 < u) by lra.
  assert (Hne : B h <> 0) by (intro Z0; unfold u in Upos; rewrite Z0, Rabs_R0 in Upos; lra).
  pose proof (bpow_mag_le radix2 (B h) Hne) as M1. fold u in M1.
  pose proof (bpow_mag_gt radix2 (B h)) as M2. fold u in M2.
  set (m := mag radix2 (B h)) in *.
  assert (Mlo : (-1000 <= m)%Z) by (apply mag_ge_bpow; replace (-1000 - 1)%Z with (-1001)%Z by lia; exact Ulo).
  assert (Mhi : (m <= 2)%Z).
  { destruct (Z_le_gt_dec m 2) as [H|H]; [exact H|]. exfalso.
    assert (E4 : bpow radix2 2 = 4) by (change (bpow radix2 2) with 4; reflexivity).
    assert (bpow radix2 2 <= bpow radix2 (m - 1)) by (apply bpow_le; lia). lra. }
  assert (B2 : bpow radix2 m = 2 * bpow radix2 (m - 1)).
  { replace (bpow radix2 m) with (bpow radix2 ((m - 1) + 1)) by (f_equal; lia). rewrite bpow_plus. change (bpow radix2 1) with 2. ring. }
  assert (Bm2 : bpow radix2 m <= 2 * u) by lra.
  (* the sum stays below the binade top *)
  set (S := B h + B l) in *.
  assert (Sm : Rabs S <= bpow radix2 m).
  { destruct (Rle_dec (bpow radix2 m) (Rabs S)) as [H | H]; [| lra].
    exfalso.
    assert (Rb : bpow radix2 m <= Rabs (rndF S)).
    { apply abs_round_ge_generic; [exact _ | exact _ | | exact H].
      apply generic_format_bpow; unfold FLT_exp, emin, prec; lia. }
    rewrite <- Norm in Rb. fold u in Rb. lra. }
  pose proof (rnd_err_below S m ltac:(lia) Sm) as Round. rewrite <- Norm in Round.
  assert (Lb : Rabs (B l) <= bpow radix2 (m - 54)).
  { replace (B l) with (-(B h - S)) by (unfold S; ring). rewrite Rabs_Ropp. exact Round. }
  (* the guard word *)
  assert (Fa : finite (b64_abs h)) by (unfold b64_abs; destruct h; exact Fh).
  destruct (erfcx_pow2_ok (-64) ltac:(lia)) as [Fc C].
  assert (Pr : Rabs (B (b64_abs h) * B (erfcx_pow2 (-64))) <= 16).
  { rewrite B_abs, C, Rabs_mult, Rabs_Rabsolu, (Rabs_pos_eq (bpow radix2 (-64))) by apply bpow_ge_0. fold u.
    assert (bpow radix2 (-64) <= bpow radix2 0) by (apply bpow_le; lia). change (bpow radix2 0) with 1 in H.
    pose proof (bpow_gt_0 radix2 (-64)). nra. }
  destruct (fmul16 _ _ Fa Fc Pr) as [Fe Ev].
  set (e := fmul (b64_abs h) (erfcx_pow2 (-64))) in *.
  rewrite B_abs, C in Ev. fold u in Ev. fold t in Ev.
  pose proof (rnd_err_any (u * t)) as Ea. rewrite <- Ev in Ea.
  assert (Tpos : 0 < t) by apply bpow_gt_0.
  set (w := u * t) in *.
  assert (Wpos : 0 < w) by (apply Rmult_lt_0_compat; lra).
  rewrite (Rabs_pos_eq w) in Ea by lra.
  (* numeric facts *)
  assert (T53 : bpow radix2 (-53) = 2048 * t).
  { unfold t. replace (-53)%Z with (11 + -64)%Z by lia. rewrite bpow_plus. replace (bpow radix2 11) with 2048 by (bpow_num; reflexivity). ring. }
  assert (T65 : bpow radix2 (-65) = t / 2).
  { assert (t = 2 * bpow radix2 (-65)) by (unfold t; replace (-64)%Z with (-65 + 1)%Z by lia; rewrite bpow_plus; change (bpow radix2 1) with 2; ring). lra. }
  assert (Tiny : bpow radix2 (-1075) <= w / 1024).
  { unfold w, t. replace (u * bpow radix2 (-64) / 1024) with (u * bpow radix2 (-74)).
    - apply Rle_trans with (bpow radix2 (-1001) * bpow radix2 (-74)).
      + rewrite <- bpow_plus. apply bpow_le. lia.
      + apply Rmult_le_compat_r; [apply bpow_ge_0 | exact Ulo].
    - replace (-74)%Z with (-64 + -10)%Z by lia. rewrite bpow_plus.
      replace (bpow radix2 (-10)) with (/1024) by (bpow_num; reflexivity). unfold Rdiv. ring. }
  assert (T41 : bpow radix2 (-41) <= /1000000) by (bpow_num; interval with (i_prec 64)).
  assert (Lw : Rabs (B l) <= 2048 * w).
  { eapply Rle_trans; [exact Lb |].
    replace (m - 54)%Z with (m + -54)%Z by lia. rewrite bpow_plus.
    replace (bpow radix2 (-54)) with (1024 * t) by (unfold t; replace (-54)%Z with (10 + -64)%Z by lia; rewrite bpow_plus; replace (bpow radix2 10) with 1024 by (bpow_num; reflexivity); ring).
    unfold w. nra. }
  assert (Elo : w - 2048 * t * w - w / 1024 <= B e) by (rewrite T53 in Ea; apply Rabs_le_inv in Ea; destruct Ea as [A _]; nra).
  assert (Ehi : B e <= w + 2048 * t * w + w / 1024) by (rewrite T53 in Ea; apply Rabs_le_inv in Ea; destruct Ea as [_ A]; nra).
  assert (Tsmall : t <= /1000000000) by (unfold t; bpow_num; interval with (i_prec 64)).
  assert (Ebig : w / 2 <= B e) by nra.
  assert (Eup : B e <= 2 * w) by nra.
  assert (Epos : 0 <= B e) by lra.
  assert (EpsW : eps <= 9 / 10 * w) by (unfold w, t in *; exact Eps).
  assert (SumE : Rabs (B l) + B e <= bpow radix2 (m - 52)).
  { replace (m - 52)%Z with (m + -52)%Z by lia. rewrite bpow_plus.
    replace (bpow radix2 (-52)) with (4096 * t) by (unfold t; replace (-52)%Z with (12 + -64)%Z by lia; rewrite bpow_plus; replace (bpow radix2 12) with 4096 by (bpow_num; reflexivity); ring).
    assert (u * t * 4096 <= bpow radix2 m * (4096 * t)) by nra.
    assert (2048 * t * w <= w / 1024) by nra.
    unfold w in *. nra. }
  assert (EmLe : bpow radix2 (m - 52) <= bpow radix2 (Z.max (m - 52) (-1021))) by (apply bpow_le; lia).
  assert (Budget : eps + bpow radix2 (Z.max (m - 52) (-1021) - 54) <= B e).
  { destruct (Z.max_spec (m - 52) (-1021)) as [[H H0] | [H H0]]; rewrite H0.
    - replace (-1021 - 54)%Z with (-1075)%Z by lia. nra.
    - replace (m - 52 - 54)%Z with (m + -106)%Z by lia. rewrite bpow_plus.
      assert (H106 : bpow radix2 (-106) <= bpow radix2 (-64) * bpow radix2 (-41)) by (rewrite <- bpow_plus; apply bpow_le; lia).
      fold t in H106. pose proof (bpow_ge_0 radix2 (-41)) as P41.
      assert (H106b : bpow radix2 (-106) <= t * (/1000000)) by (apply Rle_trans with (t * bpow radix2 (-41)); [exact H106 | apply Rmult_le_compat_l; lra]).
      assert (bpow radix2 m * bpow radix2 (-106) <= 2 * u * (t * (/1000000))) by (apply Rmult_le_compat; [apply bpow_ge_0 | apply bpow_ge_0 | lra | exact H106b]).
      unfold w in *. nra. }
  apply (normal_interval_decide_ok h l e Z eps (Z.max (m - 52) (-1021)) v Fh Fl Fe); try assumption.
  all: first [lia | lra | (fold u; lra)].
Qed.

(** The tail never drops below [2^-1000] on [1/2, 37]. *)
Theorem normal_tail_lower a : /2 <= a <= 37 -> bpow radix2 (-1000) <= normal_tail a.
Proof.
  intros A. pose proof (normal_tail_decreasing a 37 ltac:(lra)) as D.
  assert (Z : 1 <= 37 / sqrt 2) by (interval with (i_prec 80)).
  pose proof (normal_erfcx_large_lower _ Z) as F.
  assert (C : /100 <= inv_sqrt_pi / (2 * (37 / sqrt 2))) by (unfold inv_sqrt_pi; interval with (i_prec 80)).
  assert (E : bpow radix2 (-1000) * 200 <= exp (-37 * 37 / 2)) by (bpow_num; interval with (i_prec 300)).
  unfold normal_tail in D |- *.
  pose proof (exp_pos (-37 * 37 / 2)) as P.
  assert (Tail37 : bpow radix2 (-1000) <= exp (-37 * 37 / 2) * gaussian_erfcx (37 / sqrt 2) / 2).
  { assert (/100 <= gaussian_erfcx (37 / sqrt 2)) by lra. nra. }
  eapply Rle_trans; [exact Tail37 | exact D].
Qed.
