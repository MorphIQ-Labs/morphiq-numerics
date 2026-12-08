(** The central candidates of [cdf] and [centered] on SIMD lanes, and the
    lane kernel's rounding test.  The lanes form the scalar candidate's words
    ([LaneNormalCenter.v]); the kernel then accepts a lane when the interval
    [y ± |y|·2^-64] rounds to one word, which, since the candidate is within
    the scalar's stated error, is the correctly rounded value. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core Mult_error IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul Binary64Grid IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingConstant RoundingTest Encodings
  LaneModel LaneInt LaneDw LaneTwoProd.
Require Import StageGappa ErfcxDecision NormalComparisons NormalConstants NormalCentered NormalAccurateDensity
  NormalCenterCentral NormalTailAnalytic NormalAccurateCentralCdf NormalCdfCentralFast NormalFastDecision NormalDensityDecision NormalCdfRn NormalFastDispatch NormalPublicModel LaneNormalEntry LaneNormalPdf LaneNormalCenter.
Open Scope R_scope.

(** The cdf's central candidate: the series plus one half. *)
Theorem cdf_central_decided x v : finite x -> bpow radix2 (-450) <= Rabs (B x) <= /2 ->
  let '(h, l) := normal_cdf_central_fast64 x in
  normal_interval_decide64 h l (normal_density_guard64 h) = Some v ->
  finite v /\ B v = rndF (normal_cdf (B x)).
Proof.
  intros Fx X. pose proof (normal_cdf_central_fast_ieee x Fx X) as Fast.
  destruct (normal_cdf_central_fast64 x) as [h l].
  destruct Fast as [Fh [Fl [Norm [H [L Err]]]]].
  intros Decision.
  destruct (normal_density_guard_bounds h 0 Fh ltac:(lia) ltac:(change (bpow radix2 0) with 1; lra)) as [Fe [E [Budget Upper]]].
  apply (normal_interval_decide_ok h l (normal_density_guard64 h) (normal_cdf (B x)) (bpow radix2 (-68)) (-53)%Z v);
    try assumption.
  - rewrite Rabs_pos_eq by lra. lra.
  - lia.
  - replace (0 - 61)%Z with (-61)%Z in Upper by ring.
    replace (bpow radix2 (-53)) with (bpow radix2 (-54) * 2) by (replace (-53)%Z with (-54 + 1)%Z by lia; rewrite bpow_plus; change (bpow radix2 1) with 2; ring).
    assert (bpow radix2 (-61) <= bpow radix2 (-54)) by (apply bpow_le; lia). lra.
  - replace (0 - 68)%Z with (-68)%Z in Budget by ring. replace (0 - 75)%Z with (-75)%Z in Budget by ring.
    assert (bpow radix2 (-53 - 54) <= bpow radix2 (-75)) by (apply bpow_le; lia). lra.
  - rewrite Rabs_minus_sym. exact Err.
Qed.

(** Scaling by a power of two is exact. *)
Lemma guard_exact h : finite h -> bpow radix2 (-900) <= Rabs (B h) <= 1 ->
  finite (fmul h (erfcx_pow2 (-64))) /\ B (fmul h (erfcx_pow2 (-64))) = B h * bpow radix2 (-64).
Proof.
  intros F H. destruct (erfcx_pow2_ok (-64) ltac:(lia)) as [Fc C].
  assert (Pr : Rabs (B h * B (erfcx_pow2 (-64))) <= 16).
  { rewrite C, Rabs_mult, (Rabs_pos_eq (bpow radix2 (-64))) by apply bpow_ge_0.
    assert (bpow radix2 (-64) <= 1) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
    pose proof (bpow_gt_0 radix2 (-64)). nra. }
  destruct (fmul16 h (erfcx_pow2 (-64)) F Fc Pr) as [Ff V]. split; [exact Ff|].
  rewrite V, C. apply round_generic; [exact _|].
  apply mult_bpow_exact_FLT; [apply B_fmt|].
  assert (M : (-899 <= mag radix2 (B h))%Z) by (apply mag_ge_bpow; replace (-899 - 1)%Z with (-900)%Z by lia; exact (proj1 H)).
  unfold emin, prec; lia.
Qed.

(** The centered series' lane test: the interval around the scalar candidate. *)
Lemma bpow_split a b : bpow radix2 (a + b) = bpow radix2 a * bpow radix2 b.
Proof. apply bpow_plus. Qed.

Theorem center_central_decided x h l v : finite x -> bpow radix2 (-450) <= Rabs (B x) <= /2 ->
  finite h -> finite l -> B h = rndF (B h + B l) ->
  Rabs ((B h + B l) - normal_center (B x)) <= normal_density_constant * Rabs (B x) * bpow radix2 (-66) ->
  normal_interval_decide64 h l (fmul (b64_abs h) (erfcx_pow2 (-64))) = Some v ->
  finite v /\ B v = rndF (normal_center (B x)).
Proof.
  intros Fx X Fh Fl Norm Err Dec. destruct X as [Xlo Xhi].
  set (c := normal_density_constant) in *.
  set (u := Rabs (B x)) in *.
  assert (C : 39/100 <= c <= 2/5) by (unfold c, normal_density_constant; split; interval with (i_prec 80)).
  pose proof (bpow_gt_0 radix2 (-450)) as P450.
  assert (Upos : 0 < u) by (apply Rlt_le_trans with (bpow radix2 (-450)); [apply bpow_gt_0 | exact Xlo]).
  pose proof (normal_shape_range (B x) Xhi) as Sh.
  assert (Tabs : Rabs (normal_center (B x)) = c * u * normal_shape (B x)).
  { unfold normal_center. fold c. rewrite Rabs_mult, Rabs_mult, (Rabs_pos_eq c) by lra.
    rewrite (Rabs_pos_eq (normal_shape (B x))) by lra. reflexivity. }
  set (S := B h + B l) in *.
  set (T := normal_center (B x)) in *.
  set (q := bpow radix2 (-66)) in *.
  pose proof (bpow_gt_0 radix2 (-66)) as Q. fold q in Q.
  assert (Qs : q <= /1000000) by (unfold q; bpow_num; interval with (i_prec 64)).
  (* the binade of x *)
  assert (Xne : B x <> 0) by (intro Z; unfold u in Upos; rewrite Z, Rabs_R0 in Upos; lra).
  set (m := mag radix2 (B x)).
  pose proof (bpow_mag_le radix2 (B x) Xne) as M1. fold u in M1. fold m in M1.
  pose proof (bpow_mag_gt radix2 (B x)) as M2. fold u in M2. fold m in M2.
  set (p := bpow radix2 (m - 1)) in *.
  assert (P2 : bpow radix2 m = 2 * p).
  { unfold p. assert (E : bpow radix2 m = bpow radix2 (m - 1 + 1)) by (f_equal; lia). rewrite E, bpow_plus. change (bpow radix2 1) with 2. ring. }
  rewrite P2 in M2.
  assert (Ppos : 0 < p) by (unfold p; apply bpow_gt_0).
  assert (Mlo : (-449 <= m)%Z) by (apply mag_ge_bpow; replace (-449 - 1)%Z with (-450)%Z by lia; exact Xlo).
  assert (Mhi : (m <= 0)%Z).
  { destruct (Z_le_gt_dec m 0) as [H|H]; [exact H|]. exfalso.
    assert (1 <= p) by (change 1 with (bpow radix2 0); unfold p; apply bpow_le; lia). lra. }
  (* the value *)
  assert (Sbounds : c * u * (7/8) - c * u * q <= Rabs S <= c * u + c * u * q).
  { pose proof (Rabs_triang_inv S T) as A1. pose proof (Rabs_triang_inv T S) as A2.
    rewrite Rabs_minus_sym in A2. rewrite Tabs in A1, A2.
    assert (Cu : 0 < c * u) by (apply Rmult_lt_0_compat; lra).
    assert (SH1 : c * u * (7/8) <= c * u * normal_shape (B x)) by (apply Rmult_le_compat_l; lra).
    assert (SH2 : c * u * normal_shape (B x) <= c * u * 1) by (apply Rmult_le_compat_l; lra).
    split; lra. }
  assert (CU1 : c * u <= 4/5 * p).
  { assert (c * u <= 2/5 * u) by (apply Rmult_le_compat_r; lra). lra. }
  assert (CU2 : 39/100 * p <= c * u).
  { assert (39/100 * u <= c * u) by (apply Rmult_le_compat_r; lra). lra. }
  assert (CQ : c * u * q <= /1000000 * (c * u)).
  { rewrite (Rmult_comm (/1000000) (c * u)). apply Rmult_le_compat_l; [lra | exact Qs]. }
  assert (Sle : Rabs S <= p) by (destruct Sbounds as [_ H]; lra).
  pose proof (rnd_err_below S (m - 1) ltac:(lia) Sle) as Round. rewrite <- Norm in Round.
  assert (q54 : bpow radix2 (m - 1 - 54) = p * (4096 * q)).
  { unfold p, q. replace (m - 1 - 54)%Z with ((m - 1) + -54)%Z by ring. rewrite bpow_plus.
    replace (-54)%Z with (-66 + 12)%Z by lia. rewrite bpow_plus. replace (bpow radix2 12) with 4096 by (bpow_num; reflexivity). ring. }
  rewrite q54 in Round.
  assert (Lbound : Rabs (B l) <= p * (4096 * q)).
  { replace (B l) with (-(B h - S)) by (unfold S; ring). rewrite Rabs_Ropp. exact Round. }
  assert (PQ : p * (4096 * q) <= p / 100).
  { replace (p * (4096 * q)) with (p * q * 4096) by ring. assert (p * q <= p * /1000000) by (apply Rmult_le_compat_l; lra). lra. }
  assert (Hlo : 3/10 * p <= Rabs (B h)).
  { pose proof (Rabs_triang_inv S (B h)) as H. rewrite Rabs_minus_sym in H.
    destruct Sbounds as [Sl _]. lra. }
  assert (Hhi : Rabs (B h) <= 9/10 * p).
  { pose proof (Rabs_triang_inv (B h) S) as H. destruct Sbounds as [_ Su]. lra. }
  assert (Pbig : bpow radix2 (-900) <= 3/10 * p).
  { assert (b452 : bpow radix2 (-452) <= p) by (unfold p; apply bpow_le; lia).
    assert (b448 : bpow radix2 (-448) <= /4) by (change (/4) with (bpow radix2 (-2)); apply bpow_le; lia).
    pose proof (bpow_gt_0 radix2 (-452)) as P452. pose proof (bpow_gt_0 radix2 (-448)) as P448.
    assert (E : bpow radix2 (-900) = bpow radix2 (-452) * bpow radix2 (-448)) by (rewrite <- bpow_plus; reflexivity).
    assert (bpow radix2 (-452) * bpow radix2 (-448) <= bpow radix2 (-452) * (/4)) by (apply Rmult_le_compat_l; lra).
    lra. }
  assert (Pone : p <= /2).
  { assert (p <= bpow radix2 (-1)) by (unfold p; apply bpow_le; lia). change (bpow radix2 (-1)) with (/2) in H. exact H. }
  assert (Fa : finite (b64_abs h)) by (unfold b64_abs; destruct h; exact Fh).
  assert (Habs : Rabs (B (b64_abs h)) = Rabs (B h)) by (rewrite B_abs; apply Rabs_Rabsolu).
  destruct (guard_exact (b64_abs h) Fa ltac:(rewrite Habs; split; [lra | lra])) as [Fe Ev].
  rewrite B_abs in Ev.
  set (e := fmul (b64_abs h) (erfcx_pow2 (-64))) in *.
  assert (q64 : bpow radix2 (-64) = 4 * q) by (unfold q; replace (-64)%Z with (-66 + 2)%Z by lia; rewrite bpow_plus; change (bpow radix2 2) with 4; ring).
  rewrite q64 in Ev.
  assert (q53 : bpow radix2 (m - 54) = p * (8192 * q)).
  { unfold p, q. replace (m - 54)%Z with ((m - 1) + -53)%Z by ring. rewrite bpow_plus.
    replace (-53)%Z with (-66 + 13)%Z by lia. rewrite bpow_plus. replace (bpow radix2 13) with 8192 by (bpow_num; reflexivity). ring. }
  assert (q107 : bpow radix2 (m - 54 - 54) <= p * (q / 1000000)).
  { unfold p, q. replace (m - 54 - 54)%Z with ((m - 1) + -107)%Z by ring. rewrite bpow_plus.
    apply Rmult_le_compat_l; [apply bpow_ge_0 |].
    replace (-107)%Z with (-66 + -41)%Z by lia. rewrite bpow_plus.
    assert (bpow radix2 (-41) <= /1000000) by (bpow_num; interval with (i_prec 64)).
    pose proof (bpow_gt_0 radix2 (-66)). nra. }
  assert (EH1 : Rabs (B h) * q <= 9/10 * p * q) by (apply Rmult_le_compat_r; lra).
  assert (EH2 : 3/10 * p * q <= Rabs (B h) * q) by (apply Rmult_le_compat_r; lra).
  assert (CPQ : c * u * q <= 4/5 * p * q) by (apply Rmult_le_compat_r; lra).
  assert (PQ' : p * (4096 * q) = 4096 * (p * q)) by ring.
  assert (PQ'' : p * (8192 * q) = 8192 * (p * q)) by ring.
  assert (PQpos : 0 < p * q) by (apply Rmult_lt_0_compat; lra).
  assert (PQ3 : p * (q / 1000000) = p * q / 1000000) by (unfold Rdiv; ring).
  apply (normal_interval_decide_ok h l e T (c * u * q) (m - 54)%Z v Fh Fl Fe);
    try assumption.
  - lra.
  - lia.
  - rewrite Ev; apply Rmult_le_pos; [apply Rabs_pos | lra].
  - rewrite q53, Ev, PQ''. rewrite PQ' in Lbound. nra.
  - rewrite Ev. rewrite PQ3 in q107. nra.
  - rewrite Rabs_minus_sym. exact Err.
Qed.

(** The cdf lane value is the scalar entry's word, which is [rndF Z] for some [Z]
    within [2^-112] of [Phi] ([NormalCdfRn.norm_cdf_rn]): the interval test pins
    the rounding of every such [Z]. *)
Theorem cdf_central_entry x v : finite x -> bpow radix2 (-450) <= Rabs (B x) <= /2 ->
  (let '(h, l) := normal_cdf_central_fast64 x in
   normal_interval_decide64 h l (normal_density_guard64 h) = Some v) ->
  normal_entry64 NormalCdf x = v.
Proof.
  intros Fx X Dec.
  pose proof (normal_cdf_central_fast_ieee x Fx X) as Fast.
  pose proof (norm_cdf_rn x Fx) as [Fy [Z [ZE Yv]]].
  pose proof (normal_central_cdf_range (B x) (proj2 X)) as Range.
  destruct (normal_cdf_central_fast64 x) as [h l].
  destruct Fast as [Fh [Fl [Norm [H [L Err]]]]].
  destruct (normal_density_guard_bounds h 0 Fh ltac:(lia) ltac:(change (bpow radix2 0) with 1; lra)) as [Fe [E [Budget Upper]]].
  replace (0 - 61)%Z with (-61)%Z in Upper by ring.
  replace (0 - 68)%Z with (-68)%Z in Budget by ring. replace (0 - 75)%Z with (-75)%Z in Budget by ring.
  assert (Z112 : bpow radix2 (-112) <= bpow radix2 (-75)) by (apply bpow_le; lia).
  assert (Z1 : Rabs (normal_cdf (B x)) <= 1) by (rewrite Rabs_pos_eq by lra; lra).
  assert (ZErr : Rabs (Z - (B h + B l)) <= bpow radix2 (-68) + bpow radix2 (-112)).
  { pose proof (Rabs_triang (Z - normal_cdf (B x)) (normal_cdf (B x) - (B h + B l))) as T.
    replace (Z - (B h + B l)) with ((Z - normal_cdf (B x)) + (normal_cdf (B x) - (B h + B l))) by ring.
    assert (bpow radix2 (-112) * Rabs (normal_cdf (B x)) <= bpow radix2 (-112)) by (pose proof (bpow_ge_0 radix2 (-112)); nra).
    rewrite Rabs_minus_sym in Err. lra. }
  assert (Vok : finite v /\ B v = rndF Z).
  { apply (normal_interval_decide_ok h l (normal_density_guard64 h) Z (bpow radix2 (-68) + bpow radix2 (-112)) (-53)%Z v);
      try assumption.
    - rewrite Rabs_pos_eq by lra. lra.
    - lia.
    - replace (bpow radix2 (-53)) with (bpow radix2 (-54) * 2) by (replace (-53)%Z with (-54 + 1)%Z by lia; rewrite bpow_plus; change (bpow radix2 1) with 2; ring).
      assert (bpow radix2 (-61) <= bpow radix2 (-54)) by (apply bpow_le; lia). lra.
    - assert (bpow radix2 (-53 - 54) <= bpow radix2 (-107)) by (apply bpow_le; lia).
      assert (bpow radix2 (-107) <= bpow radix2 (-75) / 2) by (replace (-107)%Z with (-75 + -32)%Z by lia; rewrite bpow_plus; assert (bpow radix2 (-32) <= /2) by (change (/2) with (bpow radix2 (-1)); apply bpow_le; lia); pose proof (bpow_gt_0 radix2 (-75)); nra).
      assert (bpow radix2 (-112) <= bpow radix2 (-75) / 2) by (replace (-112)%Z with (-75 + -37)%Z by lia; rewrite bpow_plus; assert (bpow radix2 (-37) <= /2) by (change (/2) with (bpow radix2 (-1)); apply bpow_le; lia); pose proof (bpow_gt_0 radix2 (-75)); nra).
      lra. }
  destruct Vok as [Fv Bv].
  assert (Zpos : /16 <= Z).
  { pose proof (Rabs_le_inv _ _ ZErr) as [Z1' Z2']. apply Rabs_le_inv in L as [L1 L2].
    assert (Sm : bpow radix2 (-54) + bpow radix2 (-68) + bpow radix2 (-112) <= /32) by (bpow_num_all; interval with (i_prec 64)).
    lra. }
  assert (Vpos : bpow radix2 (-4) <= B v).
  { rewrite Bv. apply rndF_ge_bpow; [lia|]. change (bpow radix2 (-4)) with (/16). exact Zpos. }
  pose proof (bpow_gt_0 radix2 (-4)).
  apply f64_ext; [rewrite Yv, Bv; reflexivity | rewrite Yv; rewrite <- Bv; lra].
Qed.
