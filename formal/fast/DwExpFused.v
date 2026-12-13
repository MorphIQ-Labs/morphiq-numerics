(** [exp_split] with a fused error term (double_word/exp.rs, [LaneProduct] on
    x86-64 with runtime FMA, and [two_prod_d] in builds that target FMA)
    returns [dwexp64]'s words.

    Every exact product of the kernel lies on Dekker's domain, where the fused
    [RN(a·b − RN(a·b))] is Dekker's error term (LaneTwoProd.v, [two_prod_fma]).
    The only premise is [DoubleWord]'s own invariant [hi = RN(hi + lo)] on the
    inputs that reach a product. *)

From Coq Require Import Reals ZArith Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft
  Grid Encodings RoundingGaps RoundingCore RoundingTest LaneTwoProd.
From Interval Require Import Tactic.
Require Import TableCheck FastExpTables DwExpConstants DwExp.
Open Scope R_scope.

(** * The kernel over any source of exact products *)

Section Source.
  Variable P : f64 -> f64 -> f64 * f64.

  Definition mul_with (xh xl yh yl : f64) : f64 * f64 :=
    let '(ch, cl1) := P xh yh in
    let tl1 := fmul xh yl in
    let tl2 := fmul xl yh in
    let cl2 := fadd tl1 tl2 in
    let cl3 := fadd cl1 cl2 in
    fast_two_sum64 ch cl3.

  Definition reduce_with (xh xl n : f64) : f64 * f64 :=
    let '(qh, ql) := P n dwx_l3 in
    let '(ah, al) := add_f64_64 xh xl (fneg (fmul n fx_l1)) in
    let '(bh, bl) := add_f64_64 ah al (fneg (fmul n dwx_l2)) in
    let '(ch, cl) := add_f64_64 bh bl (fneg ql) in
    add_f64_64 ch cl (fneg qh).

  Definition step_with (k : nat) (rh rl : f64) (v : f64 * f64) : f64 * f64 :=
    let '(vh, vl) := v in
    let '(mh, ml) := mul_with vh vl rh rl in
    let '(sh, sl) := if (3 <=? k)%nat then add_f64_64 mh ml (dwx_c_lo k) else (mh, ml) in
    let '(wh, wl) := add_f64_64 sh sl (dwx_c_hi k) in
    if dwx_lt (b64_abs wl) dwx_v_floor then (wh, dwx_zero) else (wh, wl).

  Definition horner_with (rh rl : f64) : f64 * f64 :=
    step_with 0 rh rl (step_with 1 rh rl (step_with 2 rh rl (step_with 3 rh rl
      (step_with 4 rh rl (step_with 5 rh rl (step_with 6 rh rl (dwx_c7_hi, dwx_c7_lo))))))).

  Definition exp_with (xh xl : f64) : option (f64 * f64 * Z) :=
    if dwx_lt (b64_abs xh) dwx_limit && is_finite 53 1024 xl then
      if dwx_lt (b64_abs xh) dwx_tiny then
        let '(zh, zl) := add_f64_64 xh xl dwx_c0_hi in Some (zh, zl, 0%Z)
      else
        let '(n, ni) := dwexp_index xh in
        let j := Z.to_nat (Z.land ni 1023) in
        let k := Z.shiftr ni 10 in
        let '(rh, rl) := reduce_with xh xl n in
        if dwx_lt (b64_abs rh) dwx_r_floor then Some (fx_t_hi j, fx_t_lo j, k)
        else
          let rl' := if dwx_lt (b64_abs rl) dwx_low_floor then dwx_zero else rl in
          let '(vh, vl) := horner_with rh rl' in
          let '(zh, zl) := mul_with (fx_t_hi j) (fx_t_lo j) vh vl in
          Some (zh, zl, k)
    else None.
End Source.

Lemma fused_abs v : B (b64_abs v) = Rabs (B v).
Proof. unfold b64_abs. apply B2R_Babs. Qed.

(** Conversion must not evaluate the arithmetic on open words. *)
Local Opaque fadd fsub fmul fneg fma64 two_sum64 fast_two_sum64 add_f64_64
  dwx_lt b64_abs b64_opp is_finite dwexp_index bits_of_b64.

(** With Dekker's product this is the transcription of DwExp.v. *)
Theorem exp_with_dekker xh xl : exp_with two_prod64 xh xl = dwexp64 xh xl.
Proof. reflexivity. Qed.

(** [LaneProduct::two_prod]: the product, and a fused multiply-add of it. *)
Definition fused_prod (a b : f64) : f64 * f64 :=
  (fmul a b, fma64 a b (b64_opp (fmul a b))).

Lemma fused_is_dekker Ea Eb a b : finite a -> finite b ->
  Rabs (B a) <= bpow radix2 Ea -> Rabs (B b) <= bpow radix2 Eb ->
  (-537 <= Ea <= 994)%Z -> (-537 <= Eb <= 994)%Z -> (Ea + Eb <= 1020)%Z ->
  in_two_prod_domain (B a) (B b) -> fused_prod a b = two_prod64 a b.
Proof.
  intros Fa Fb Ba Bb Ha Hb Hab D.
  assert (E : fst (two_prod64 a b) = fmul a b).
  { unfold two_prod64. destruct (split64 a), (split64 b). reflexivity. }
  unfold fused_prod. rewrite <- E, (two_prod_fma Ea Eb a b Fa Fb Ba Bb Ha Hb Hab D).
  symmetry. apply surjective_pairing.
Qed.

Local Opaque two_prod64.

(** One Horner step on the chain's invariants. *)
Lemma fused_step k rh rl vh vl Q A d rho : dwx_inv vh vl Q A d -> dwx_rinv rh rl rho ->
  step_with fused_prod k rh rl (vh, vl) = dwexp_step k rh rl (vh, vl).
Proof.
  intros [Fv [_ [_ [Bv _]]]] [Fr [_ [_ [Br _]]]].
  destruct dwx_floors as [F1 [_ [_ [[Vf0 Vf1] [[Rf0 Rf1] _]]]]].
  assert (E : fused_prod vh rh = two_prod64 vh rh).
  { apply (fused_is_dekker 1 0 vh rh Fv Fr); try lia.
    - change (bpow radix2 1) with 2. lra.
    - change (bpow radix2 0) with 1. lra.
    - right. rewrite Rabs_mult. apply Rle_trans with (/ 10000 * B dwx_r_floor); [exact F1 | ].
      apply Rmult_le_compat; lra. }
  unfold step_with, mul_with. rewrite E. reflexivity.
Qed.

(** The chain of DwExp.v's [dwexp_horner_ok], step by step. *)
Lemma fused_horner rh rl : dwx_rinv rh rl dwx_rho ->
  horner_with fused_prod rh rl = dwexp_horner rh rl.
Proof.
  intros Rinv.
  assert (I7 : dwx_inv dwx_c7_hi dwx_c7_lo (B dwx_c7_hi + B dwx_c7_lo) (1985 / 10000000) 0).
  { unfold dwx_inv. repeat split; try apply dwx_c7_hi_finite; try apply dwx_c7_lo_finite; try apply dwx_c7_norm.
    - rewrite dwx_c7_hi_val. interval with (i_prec 64).
    - rewrite dwx_c7_hi_val. interval with (i_prec 64).
    - right. rewrite dwx_c7_lo_val, dwx_v_floor_val. interval with (i_prec 64).
    - rewrite dwx_c7_hi_val, dwx_c7_lo_val. interval with (i_prec 64).
    - unfold Rminus. rewrite Rplus_opp_r, Rabs_R0. lra.
    - lra. }
  unfold horner_with, dwexp_horner.
  rewrite (fused_step 6 _ _ _ _ _ _ _ _ I7 Rinv).
  pose proof (dwx_chain 6 _ _ rh rl _ _ _ dwx_rho (1389 / 1000000) (28 / 10000 * dwx_u2) I7 Rinv
    ltac:(lra) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric)) as I6.
  destruct (dwexp_step 6 rh rl (dwx_c7_hi, dwx_c7_lo)) as [v6h v6l].
  rewrite (fused_step 5 _ _ _ _ _ _ _ _ I6 Rinv).
  pose proof (dwx_chain 5 _ _ rh rl _ _ _ dwx_rho (8334 / 1000000) (167 / 10000 * dwx_u2) I6 Rinv
    ltac:(rewrite dwx_u2_val; interval with (i_prec 64)) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric)) as I5.
  destruct (dwexp_step 5 rh rl (v6h, v6l)) as [v5h v5l].
  rewrite (fused_step 4 _ _ _ _ _ _ _ _ I5 Rinv).
  pose proof (dwx_chain 4 _ _ rh rl _ _ _ dwx_rho (41670 / 1000000) (835 / 10000 * dwx_u2) I5 Rinv
    ltac:(rewrite dwx_u2_val; interval with (i_prec 64)) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric)) as I4.
  destruct (dwexp_step 4 rh rl (v5h, v5l)) as [v4h v4l].
  rewrite (fused_step 3 _ _ _ _ _ _ _ _ I4 Rinv).
  pose proof (dwx_chain 3 _ _ rh rl _ _ _ dwx_rho (166690 / 1000000) (3336 / 10000 * dwx_u2) I4 Rinv
    ltac:(rewrite dwx_u2_val; interval with (i_prec 64)) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric)) as I3.
  destruct (dwexp_step 3 rh rl (v4h, v4l)) as [v3h v3l].
  rewrite (fused_step 2 _ _ _ _ _ _ _ _ I3 Rinv).
  pose proof (dwx_chain 2 _ _ rh rl _ _ _ dwx_rho (500060 / 1000000) (10008 / 10000 * dwx_u2) I3 Rinv
    ltac:(rewrite dwx_u2_val; interval with (i_prec 64)) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric)) as I2.
  destruct (dwexp_step 2 rh rl (v3h, v3l)) as [v2h v2l].
  rewrite (fused_step 1 _ _ _ _ _ _ _ _ I2 Rinv).
  pose proof (dwx_chain 1 _ _ rh rl _ _ _ dwx_rho (10002 / 10000) (20021 / 10000 * dwx_u2) I2 Rinv
    ltac:(rewrite dwx_u2_val; interval with (i_prec 64)) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric) ltac:(dwx_numeric)) as I1.
  destruct (dwexp_step 1 rh rl (v2h, v2l)) as [v1h v1l].
  apply (fused_step 0 _ _ _ _ _ _ _ _ I1 Rinv).
Qed.

(** * Every input of the public domain *)

Theorem exp_with_fused xh xl :
  (finite xh -> finite xl -> Rabs (B xh) < 1455 -> B xh = rndF (B xh + B xl)) ->
  exp_with fused_prod xh xl = dwexp64 xh xl.
Proof.
  intros Word. rewrite <- exp_with_dekker. unfold exp_with.
  destruct (dwx_lt (b64_abs xh) dwx_limit && is_finite 53 1024 xl) eqn:G; [ | reflexivity].
  apply andb_true_iff in G as [L Fl].
  assert (Fh : finite xh).
  { destruct xh as [s | s | s pl Hpl | s m e He]; try reflexivity; vm_compute in L; discriminate. }
  pose proof fused_abs as Absf.
  assert (Hx : Rabs (B xh) < 1455).
  { apply (dwx_lt_true _ _ (dwx_abs_finite _ Fh) dwx_limit_finite) in L. rewrite Absf in L.
    assert (Lim : B dwx_limit = 1455) by (rewrite dwx_limit_val; apply Rle_antisym; interval with (i_prec 64)).
    lra. }
  pose proof (Word Fh Fl Hx) as E.
  destruct (dwx_lt (b64_abs xh) dwx_tiny); [reflexivity | ].
  pose proof (dwexp_index_ok xh Fh Hx) as I. destruct (dwexp_index xh) as [n ni].
  destruct I as [Fn [Bn [Ni Q]]].
  assert (Prod : fused_prod n dwx_l3 = two_prod64 n dwx_l3).
  { assert (Nr : Rabs (IZR ni) <= 2149501) by (rewrite <- abs_IZR; apply IZR_le; lia).
    apply (fused_is_dekker 22 (-76) n dwx_l3 Fn dwx_l3_finite); try lia.
    - rewrite Bn. change (bpow radix2 22) with 4194304. lra.
    - exact dwx_l3_small.
    - destruct (Z.eq_dec ni 0) as [Z0 | N0]; [left; rewrite Bn, Z0; ring | right].
      rewrite Rabs_mult. pose proof dwx_l3_big as L3b.
      assert (1 <= Rabs (B n)) by (rewrite Bn, <- abs_IZR; apply IZR_le; lia).
      pose proof (Rabs_pos (B dwx_l3)). nra. }
  assert (Red : reduce_with fused_prod xh xl n = reduce_with two_prod64 xh xl n).
  { unfold reduce_with. rewrite Prod. reflexivity. }
  rewrite Red. change (reduce_with two_prod64 xh xl n) with (dwexp_reduce xh xl n).
  pose proof (dwexp_reduce_ok xh xl n ni Fh Fl E Hx Fn Bn Ni Q) as Rd.
  destruct (dwexp_reduce xh xl n) as [rh rl]. destruct Rd as [Frh [Frl [Er [Rr HR]]]].
  destruct (dwx_lt (b64_abs rh) dwx_r_floor) eqn:Rf; [reflexivity | ].
  apply (dwx_lt_false _ _ (dwx_abs_finite _ Frh) dwx_r_floor_finite) in Rf. rewrite Absf in Rf.
  destruct (dwx_scale ni Ni) as [Hj _]. set (j := Z.to_nat (Z.land ni 1023)) in *.
  destruct (dwx_tab j Hj) as [Fth [_ [_ [_ [Th _]]]]].
  pose proof dwx_u2_range as U2.
  destruct dwx_floors as [F1 [F2 [F3 [[Vf0 Vf1] [[Rf0 Rf1] [Lf0 Lf1]]]]]].
  (* the reduced argument as the Horner chain takes it *)
  set (r := B rh + B rl) in *.
  assert (Rb : Rabs r <= 338451 / 1000000000 + 52 / 100 * dwx_u2).
  { set (R := B xh + B xl - IZR ni * dwx_L) in *.
    replace r with (R + (r - R)) by ring. pose proof (Rabs_triang R (r - R)). lra. }
  destruct (dwx_high_bounds rh rl Er) as [_ Hrh]. fold r in Hrh.
  assert (Rh : Rabs (B rh) <= dwx_rho).
  { unfold dwx_rho. eapply Rle_trans; [exact Hrh | ].
    assert (Rabs r * (1 + / 9007199254740992) <= (338451 / 1000000000 + 52 / 100 * dwx_u2) * (1 + / 9007199254740992))
      by (apply Rmult_le_compat_r; lra).
    assert ((338451 / 1000000000 + 52 / 100 * dwx_u2) * (1 + / 9007199254740992) + / 2 * bpow radix2 (-1074)
            <= 3384511 / 10000000000) by (rewrite dwx_u2_val; interval with (i_prec 128)).
    lra. }
  assert (Rho : dwx_rho <= / 1000) by (unfold dwx_rho; lra).
  assert (Rr0 : Rabs r <= dwx_rho)
    by (eapply Rle_trans; [exact Rb | ]; unfold dwx_rho; rewrite dwx_u2_val; interval with (i_prec 128)).
  set (rl' := if dwx_lt (b64_abs rl) dwx_low_floor then dwx_zero else rl).
  assert (Rinv : dwx_rinv rh rl' dwx_rho).
  { unfold rl'. destruct (dwx_lt (b64_abs rl) dwx_low_floor) eqn:Lf.
    - unfold dwx_rinv. change (B dwx_zero) with 0. rewrite Rplus_0_r.
      split; [exact Frh | ]. split; [reflexivity | ]. split; [symmetry; apply dwx_rndF_float | ].
      split; [lra | ]. split; [left; reflexivity | ]. split; lra.
    - apply (dwx_lt_false _ _ (dwx_abs_finite _ Frl) dwx_low_floor_finite) in Lf. rewrite Absf in Lf.
      unfold dwx_rinv. split; [exact Frh | ]. split; [exact Frl | ]. split; [exact Er | ].
      split; [lra | ]. split; [right; exact Lf | ]. split; [exact Rr0 | exact Rho]. }
  cbv zeta. fold rl'. rewrite (fused_horner rh rl' Rinv).
  change (horner_with two_prod64 rh rl') with (dwexp_horner rh rl').
  pose proof (dwexp_horner_ok rh rl' Rinv) as Hh.
  destruct (dwexp_horner rh rl') as [vh vl]. destruct Hh as [Fvh [_ [_ [Bv _]]]].
  assert (Last : fused_prod (fx_t_hi j) vh = two_prod64 (fx_t_hi j) vh).
  { apply (fused_is_dekker 2 1 (fx_t_hi j) vh Fth Fvh); try lia.
    - change (bpow radix2 2) with 4. rewrite Rabs_pos_eq by lra. lra.
    - change (bpow radix2 1) with 2. lra.
    - right. rewrite Rabs_mult, (Rabs_pos_eq (B (fx_t_hi j))) by lra.
      assert (bpow radix2 (-969) <= / 10000) by (interval with (i_prec 64)).
      assert (1 * / 10000 <= B (fx_t_hi j) * Rabs (B vh)) by (apply Rmult_le_compat; lra). lra. }
  unfold mul_with. rewrite Last. reflexivity.
Qed.
