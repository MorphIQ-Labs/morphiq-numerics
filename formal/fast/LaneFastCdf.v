(** The bounded standard-normal cdf on SIMD lanes (docs/lanes.md,
    crates/morphiq-numerics/src/fast/lanes.rs, [Cdf], and fast/cdf.rs,
    [lanes] and [far_lanes]): every lane of a chunk holds
    [fast_cdf_saturated_split64] of its argument, the scalar entry's word. *)

From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft
  Encodings RoundingGaps RoundingTest LaneModel LaneInt LaneDecide LaneTwoProd.
Require Import NormalComparisons NormalFastDispatch NormalPublicModel NormalConstants NormalGaussianKernel
  NormalTailThresholdConstants ErfcxPublicModel ErfcxDecision ErfcxReciprocal ErfcxEntryTables
  FastExp FastNormalArgument FastCdfConstants FastCdf FastCdfFarConstants FastCdfFarArithmetic
  FastCdfFar LaneFastExp.
Open Scope R_scope.

(* The proofs never evaluate the float operations. *)
Local Opaque fadd fsub fmul fdiv two_prod64 fma64.

(** * The model *)

Definition lfc_min : f64 := erfcx_pow2 (-33).
Definition lfc_8 : f64 := erfcx_pow2 3.

Definition vmask_and (a b : vmask) : vmask := fun i => (a i && b i)%bool.
Definition vmask_not (a : vmask) : vmask := fun i => negb (a i).

Definition lfc_two_prod (fma : bool) (a : vec) : vec * vec :=
  vtwo_prod fma (vmul (vsplat erfcx_negative_half) a) a.

Definition lfc_estrin9 (y y2 y4 y8 : vec) : vec :=
  let a0 := vadd (vsplat cdf_num_0) (vmul y (vsplat cdf_num_1)) in
  let a1 := vadd (vsplat cdf_num_2) (vmul y (vsplat cdf_num_3)) in
  let a2 := vadd (vsplat cdf_num_4) (vmul y (vsplat cdf_num_5)) in
  let a3 := vadd (vsplat cdf_num_6) (vmul y (vsplat cdf_num_7)) in
  vadd (vadd (vadd a0 (vmul y2 a1)) (vmul y4 (vadd a2 (vmul y2 a3)))) (vmul y8 (vsplat cdf_num_8)).

Definition lfc_estrin10 (y y2 y4 y8 : vec) : vec :=
  let a0 := vadd (vsplat cdf_den_0) (vmul y (vsplat cdf_den_1)) in
  let a1 := vadd (vsplat cdf_den_2) (vmul y (vsplat cdf_den_3)) in
  let a2 := vadd (vsplat cdf_den_4) (vmul y (vsplat cdf_den_5)) in
  let a3 := vadd (vsplat cdf_den_6) (vmul y (vsplat cdf_den_7)) in
  let a4 := vadd (vsplat cdf_den_8) (vmul y (vsplat cdf_den_9)) in
  vadd (vadd (vadd a0 (vmul y2 a1)) (vmul y4 (vadd a2 (vmul y2 a3)))) (vmul y8 a4).

Definition vfdiv (a b : vec) : vec := fun i => fdiv (a i) (b i).

(** [body_lanes]. *)
Definition lfc_body (x y : vec) : vec :=
  let s := vmul y y in
  let s2 := vmul s s in
  let s4 := vmul s2 s2 in
  let pair := fun a b => vadd (vsplat a) (vmul s (vsplat b)) in
  let p := vadd (vadd (vadd (pair cdf_body_0 cdf_body_1) (vmul s2 (pair cdf_body_2 cdf_body_3)))
                      (vmul s4 (vadd (pair cdf_body_4 cdf_body_5) (vmul s2 (pair cdf_body_6 cdf_body_7)))))
                (vmul (vmul s4 s4) (vsplat cdf_body_8)) in
  vadd (vsplat cdf_half)
    (vmul (vsplat cdf_half) (vmul (vmul x (vsplat normal_inv_sqrt2_hi)) p)).

(** [outer_lanes]. *)
Definition lfc_outer (fma : bool) (x safe ys : vec) : vec :=
  let pe := lfc_two_prod fma safe in
  let exponential := lfe_cubic (fst pe) in
  let y2 := vmul ys ys in
  let y4 := vmul y2 y2 in
  let y8 := vmul y4 y4 in
  let r := vfdiv (lfc_estrin9 ys y2 y4 y8) (lfc_estrin10 ys y2 y4 y8) in
  let lower := vmul (vmul (vsplat cdf_half) exponential) (vadd r (vmul r (snd pe))) in
  vselect (vlt x (vsplat normal_zero)) lower (vsub (vsplat (erfcx_pow2 0)) lower).

Definition lfc_any (w : nat) (m : vmask) : bool := negb (mask_bits w m =? 0)%Z.
Definition lfc_all (w : nat) (m : vmask) : bool := (mask_bits w m =? Z.ones (Z.of_nat w))%Z.

Definition lfc_y (x : vec) : vec := vmul (vabs x) (vsplat normal_inv_sqrt2_hi).

(** [cdf::lanes]. *)
Definition lfc_near (fma : bool) (w : nat) (x : vec) (active : vmask) : vec :=
  let a := vabs x in
  let y := lfc_y x in
  let body := vmask_and active (vle y (vsplat cdf_limit)) in
  let quarter := vsplat (erfcx_pow2 (-2)) in
  if lfc_all w body then lfc_body x y
  else
    let out := if lfc_any w body
               then vselect body (lfc_body (vselect body x quarter) (vselect body y quarter))
                      (vsplat normal_zero)
               else vsplat normal_zero in
    let outer := vmask_and active (vmask_not body) in
    if lfc_all w outer then lfc_outer fma x a y
    else if lfc_any w outer
         then vselect outer
                (lfc_outer fma x (vselect outer a (vsplat (erfcx_pow2 0))) (vselect outer y (vsplat (erfcx_pow2 0)))) out
         else out.

(** [far_ratio_lanes]. *)
Definition lfc_far_ratio (a : vec) : vec :=
  let inverse := vfdiv (vsplat one) a in
  let t := vmul inverse inverse in
  let t2 := vmul t t in
  let t4 := vmul t2 t2 in
  let pair := fun c d => vadd (vsplat c) (vmul t (vsplat d)) in
  let poly :=
    vadd (vadd (vadd (pair cdf_far_p0 cdf_far_p1) (vmul t2 (pair cdf_far_p2 cdf_far_p3)))
               (vmul t4 (vadd (pair cdf_far_p4 cdf_far_p5) (vmul t2 (pair cdf_far_p6 cdf_far_p7)))))
         (vmul (vmul t4 t4) (vadd (pair cdf_far_p8 cdf_far_p9) (vmul t2 (vsplat cdf_far_p10)))) in
  vmul (vmul inverse (vsplat cdf_far_scale)) poly.

(** [far_lanes]. *)
Definition lfc_far (fma : bool) (x : vec) (active : vmask) : vec :=
  let a := vselect active (vabs x) (vsplat lfc_8) in
  let pe := lfc_two_prod fma a in
  let exponential := lfe_cubic (fst pe) in
  let r := lfc_far_ratio a in
  vmul (vmul (vsplat cdf_half) exponential) (vadd r (vmul r (snd pe))).

Definition lfc_active (x : vec) : vmask :=
  vmask_and (vle (vsplat lfc_min) (vabs x)) (vle (vabs x) (vsplat lfc_8)).
Definition lfc_saturated (x : vec) : vmask := vle (vsplat normal_cdf_one) x.
Definition lfc_far_mask (x : vec) : vmask :=
  vmask_and (vle (vsplat (fneg cdf_far_limit)) x) (vlt x (vsplat (fneg lfc_8))).

(** [Cdf::lanes], with [FinishCdf]; the elements neither path takes go to the
    scalar entry. *)
Definition lfc_out (fma : bool) (w : nat) (x : vec) (i : nat) : f64 :=
  let active := lfc_active x in
  let y := if lfc_any w active then lfc_near fma w x active else vsplat normal_zero in
  if lfc_all w active then y i
  else
    let saturated := lfc_saturated x in
    let ready := fun j => (active j || saturated j)%bool in
    let y1 := vselect saturated (vsplat (erfcx_pow2 0)) y in
    if lfc_all w ready then y1 i
    else
      let far := lfc_far_mask x in
      if lfc_any w far then
        let out := vselect far (lfc_far fma x far) y1 in
        if (ready i || far i)%bool then out i else normal_entry64 NormalCdf (x i)
      else if ready i then y1 i else normal_entry64 NormalCdf (x i).

(** * Masks *)

Lemma lfc_all_lane w m i : (i < w)%nat -> lfc_all w m = true -> m i = true.
Proof.
  intros Hi H. apply Z.eqb_eq in H.
  assert (T : Z.testbit (mask_bits w m) (Z.of_nat i) = true).
  { rewrite H. apply Z.ones_spec_low. lia. }
  rewrite mask_bits_test in T. apply andb_true_iff in T. exact (proj2 T).
Qed.

Lemma lfc_any_lane w m i : (i < w)%nat -> m i = true -> lfc_any w m = true.
Proof.
  intros Hi H. unfold lfc_any. apply negb_true_iff, Z.eqb_neq. intros E.
  assert (T : Z.testbit (mask_bits w m) (Z.of_nat i) = true).
  { rewrite mask_bits_test, H, andb_true_r. apply Nat.ltb_lt. exact Hi. }
  rewrite E, Z.bits_0 in T. discriminate.
Qed.

(** * Ranges *)

(** A word between two finite bounds is finite, with its value between them. *)
Lemma lfc_between lo hi w : finite lo -> finite hi -> fle lo w = true -> fle w hi = true ->
  finite w /\ B lo <= B w <= B hi.
Proof.
  intros Fl Fh Hl Hh.
  assert (F : finite w).
  { unfold fle, fcmp64 in Hl, Hh.
    destruct w as [s | s | s pl H | s m e H]; try reflexivity; exfalso.
    - destruct lo as [sl | sl | sl pll Hll | sl ml el Hll]; try discriminate Fl;
        destruct hi as [sh | sh | sh plh Hlh | sh mh eh Hlh]; try discriminate Fh;
        destruct s; cbn in Hl, Hh; try discriminate;
        try (destruct sl; cbn in Hl; discriminate); destruct sh; cbn in Hh; discriminate.
    - destruct lo as [sl | sl | sl pll Hll | sl ml el Hll]; try discriminate Fl; cbn in Hl; discriminate. }
  split; [exact F | ].
  unfold fle, fcmp64 in Hl, Hh.
  rewrite (Bcompare_correct 53 1024 _ _ Fl F) in Hl. rewrite (Bcompare_correct 53 1024 _ _ F Fh) in Hh.
  split.
  - destruct (Rcompare_spec (B lo) (B w)) as [L | E | G]; try discriminate Hl; lra.
  - destruct (Rcompare_spec (B w) (B hi)) as [L | E | G]; try discriminate Hh; lra.
Qed.

Lemma lfc_abs w : finite (b64_abs w) -> finite w /\ B (b64_abs w) = Rabs (B w).
Proof.
  intros F. split; [ | unfold b64_abs; apply B2R_Babs].
  unfold b64_abs in F. rewrite is_finite_Babs in F. exact F.
Qed.

Lemma lfc_active_facts x i : lfc_active x i = true ->
  finite (x i) /\ bpow radix2 (-33) <= Rabs (B (x i)) <= 8.
Proof.
  unfold lfc_active, vmask_and, vle, vabs, vsplat. rewrite andb_true_iff. intros [L H].
  destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [F1 V1]. destruct (erfcx_pow2_ok 3 ltac:(lia)) as [F8 V8].
  destruct (lfc_between _ _ _ F1 F8 L H) as [Fa R].
  destruct (lfc_abs _ Fa) as [F A]. unfold lfc_min, lfc_8 in R. rewrite A, V1, V8 in R.
  split; [exact F | exact R].
Qed.

Lemma lfc_far_facts x i : lfc_far_mask x i = true ->
  finite (x i) /\ 8 <= Rabs (B (x i)) <= 45/2 /\ lfc_active x i = false /\ lfc_saturated x i = false.
Proof.
  unfold lfc_far_mask, vmask_and, vle, vlt, vsplat. rewrite andb_true_iff. intros [L H].
  destruct cdf_far_limit_ok as [Fm Vm]. destruct (erfcx_pow2_ok 3 ltac:(lia)) as [F8 V8].
  change (bpow radix2 3) with 8 in V8.
  assert (Nm : finite (fneg cdf_far_limit)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fm).
  assert (N8 : finite (fneg lfc_8)) by (unfold fneg, b64_opp, lfc_8; rewrite is_finite_Bopp; exact F8).
  assert (Vnm : B (fneg cdf_far_limit) = -(45/2)) by (unfold fneg, b64_opp; rewrite B2R_Bopp, Vm; reflexivity).
  assert (Vn8 : B (fneg lfc_8) = -8) by (unfold fneg, b64_opp, lfc_8; rewrite B2R_Bopp, V8; reflexivity).
  assert (Lt : flt (x i) (fneg lfc_8) = true) by exact H.
  assert (Le : fle (x i) (fneg lfc_8) = true)
    by (unfold fle; unfold flt in Lt; destruct (fcmp64 (x i) (fneg lfc_8)) as [[ | | ] | ]; try discriminate; reflexivity).
  destruct (lfc_between _ _ _ Nm N8 L Le) as [F R]. rewrite Vnm, Vn8 in R.
  assert (S : B (x i) < -8).
  { unfold flt, fcmp64 in Lt. rewrite (Bcompare_correct 53 1024 _ _ F N8), Vn8 in Lt.
    destruct (Rcompare_spec (B (x i)) (-8)) as [Q | Q | Q]; try discriminate Lt. exact Q. }
  split; [exact F | ]. split; [rewrite Rabs_left by lra; lra | ]. split.
  - destruct (lfc_active x i) eqn:A; [ | reflexivity].
    destruct (lfc_active_facts x i A) as [_ [_ U]]. rewrite Rabs_left in U by lra. lra.
  - unfold lfc_saturated, vle, vsplat, fle, fcmp64.
    destruct normal_cdf_one_ok as [Fo Vo]. rewrite (Bcompare_correct 53 1024 _ _ Fo F).
    rewrite Vo. rewrite Rcompare_Gt; [reflexivity | ].
    assert (0 < 4668184281381965 / 2 ^ 49) by (simpl; lra). lra.
Qed.

Lemma lfc_active_not_saturated x i : lfc_active x i = true -> lfc_saturated x i = false.
Proof.
  intros A. destruct (lfc_active_facts x i A) as [F R].
  unfold lfc_saturated, vle, vsplat, fle, fcmp64.
  destruct normal_cdf_one_ok as [Fo Vo]. rewrite (Bcompare_correct 53 1024 _ _ Fo F).
  rewrite Vo. rewrite Rcompare_Gt; [reflexivity | ].
  pose proof (Rabs_le_inv _ _ (proj2 R)). assert (8 < 4668184281381965 / 2 ^ 49) by (simpl; lra). lra.
Qed.

(** * The two_prod of the half square *)

Lemma lfc_half_square fma (a : vec) i : finite (a i) -> bpow radix2 (-33) <= B (a i) <= 39 ->
  (fst (lfc_two_prod fma a) i, snd (lfc_two_prod fma a) i) =
  two_prod64 (fmul erfcx_negative_half (a i)) (a i).
Proof.
  intros F X.
  assert (Domain : bpow radix2 (-400) <= B (a i) <= 39).
  { split; [apply Rle_trans with (bpow radix2 (-33)); [apply bpow_le; lia | exact (proj1 X)] | lra]. }
  destruct (normal_negative_half (a i) F Domain) as [Fhalf Half].
  change neg_half with erfcx_negative_half in Fhalf, Half.
  assert (Xp : 0 < B (a i)) by (pose proof (bpow_gt_0 radix2 (-33)); lra).
  assert (Dom : in_two_prod_domain (B (fmul erfcx_negative_half (a i))) (B (a i))).
  { right. rewrite Half, Rabs_mult, (Rabs_pos_eq (B (a i))) by lra.
    rewrite Rabs_left by lra.
    apply Rle_trans with (bpow radix2 (-801)).
    - apply bpow_le; lia.
    - replace (bpow radix2 (-801)) with (bpow radix2 (-400) * bpow radix2 (-400) / 2).
      + pose proof (bpow_gt_0 radix2 (-400)). nra.
      + unfold Rdiv. change (/2) with (bpow radix2 (-1)). rewrite <- !bpow_plus. reflexivity. }
  pose proof (vtwo_prod_snd fma 5 6 (vmul (vsplat erfcx_negative_half) a) a i Fhalf F
    ltac:(change (B ((vmul (vsplat erfcx_negative_half) a) i)) with (B (fmul erfcx_negative_half (a i)));
          rewrite Half; change (bpow radix2 5) with 32; rewrite Rabs_left; lra)
    ltac:(change (bpow radix2 6) with 64; rewrite Rabs_pos_eq; lra)
    ltac:(lia) ltac:(lia) ltac:(lia) Dom) as SP.
  change (vmul (vsplat erfcx_negative_half) a i) with (fmul erfcx_negative_half (a i)) in SP.
  unfold lfc_two_prod. rewrite SP, vtwo_prod_fst.
  change (vmul (vmul (vsplat erfcx_negative_half) a) a i)
    with (fmul (fmul erfcx_negative_half (a i)) (a i)).
  rewrite <- two_prod64_fst. symmetry. apply surjective_pairing.
Qed.

(** * The two lower tails *)

(** What a lane of [outer_lanes] holds, in scalar terms. *)
Lemma lfc_outer_word fma (x safe ys : vec) i :
  lfc_outer fma x safe ys i =
  let r := fast_cdf_ratio64 (ys i) in
  let lower := fmul (fmul cdf_half (lfe_cubic (fst (lfc_two_prod fma safe)) i))
                    (fadd r (fmul r (snd (lfc_two_prod fma safe) i))) in
  if normal_lt (x i) normal_zero then lower else fsub (erfcx_pow2 0) lower.
Proof. reflexivity. Qed.

Lemma lfc_outer_lane fma (x safe ys : vec) i : finite (safe i) -> bpow radix2 (-33) <= B (safe i) <= 39 ->
  safe i = b64_abs (x i) -> ys i = fast_normal_argument64 (safe i) ->
  lfc_outer fma x safe ys i = fast_cdf_outer64 (x i).
Proof.
  intros F R S Y.
  pose proof (lfc_half_square fma safe i F R) as H.
  rewrite lfc_outer_word, lfe_cubic_lane, Y.
  unfold fast_cdf_outer64, fast_cdf_lower64. cbv zeta. rewrite <- S.
  destruct (two_prod64 (fmul erfcx_negative_half (safe i)) (safe i)) as [p e].
  rewrite (f_equal fst H : fst (lfc_two_prod fma safe) i = p),
    (f_equal snd H : snd (lfc_two_prod fma safe) i = e).
  reflexivity.
Qed.

Lemma lfc_far_ratio_lane a i : lfc_far_ratio a i = fast_cdf_far_ratio64 (a i).
Proof. reflexivity. Qed.

(** What a lane of [far_lanes] holds. *)
Lemma lfc_far_word fma (x : vec) (m : vmask) i :
  lfc_far fma x m i =
  let a := vselect m (vabs x) (vsplat lfc_8) in
  let r := fast_cdf_far_ratio64 (a i) in
  fmul (fmul cdf_half (lfe_cubic (fst (lfc_two_prod fma a)) i))
       (fadd r (fmul r (snd (lfc_two_prod fma a) i))).
Proof. reflexivity. Qed.

Lemma lfc_far_lane fma x i : lfc_far_mask x i = true ->
  lfc_far fma x (lfc_far_mask x) i = fast_cdf_far_lower64 (b64_abs (x i)).
Proof.
  intros M. destruct (lfc_far_facts x i M) as [F [R _]].
  rewrite lfc_far_word. cbv zeta.
  set (a := vselect (lfc_far_mask x) (vabs x) (vsplat lfc_8)).
  assert (A : a i = b64_abs (x i)) by (unfold a, vselect; rewrite M; reflexivity).
  assert (Fa : finite (a i)) by (rewrite A; unfold b64_abs; rewrite is_finite_Babs; exact F).
  assert (Ra : bpow radix2 (-33) <= B (a i) <= 39).
  { rewrite A. unfold b64_abs. rewrite B2R_Babs.
    assert (bpow radix2 (-33) <= 8) by (change 8 with (bpow radix2 3); apply bpow_le; lia). lra. }
  pose proof (lfc_half_square fma a i Fa Ra) as H.
  rewrite lfe_cubic_lane. unfold fast_cdf_far_lower64. rewrite <- A.
  destruct (two_prod64 (fmul erfcx_negative_half (a i)) (a i)) as [p e].
  rewrite (f_equal fst H : fst (lfc_two_prod fma a) i = p),
    (f_equal snd H : snd (lfc_two_prod fma a) i = e).
  reflexivity.
Qed.

(** * The body *)

(** The lanes square [|x|/sqrt 2]; the scalar model squares [x/sqrt 2]. *)
Lemma lfc_square x : finite x -> bpow radix2 (-33) <= Rabs (B x) <= 8 ->
  fmul (fmul (b64_abs x) normal_inv_sqrt2_hi) (fmul (b64_abs x) normal_inv_sqrt2_hi) =
  fmul (fmul x normal_inv_sqrt2_hi) (fmul x normal_inv_sqrt2_hi).
Proof.
  intros F R.
  destruct normal_inv_sqrt2_hi_ok as [Fc Vc].
  assert (C : /2 <= B normal_inv_sqrt2_hi <= 1) by (rewrite Vc; simpl; lra).
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; rewrite is_finite_Babs; exact F).
  assert (Va : B (b64_abs x) = Rabs (B x)) by (unfold b64_abs; apply B2R_Babs).
  set (c := normal_inv_sqrt2_hi) in *.
  assert (Bnd : forall v, Rabs v <= 8 -> Rabs (v * B c) <= 8).
  { intros v Hv. rewrite Rabs_mult, (Rabs_pos_eq (B c)) by lra. pose proof (Rabs_pos v). nra. }
  assert (Mul : forall v, finite v -> Rabs (B v) <= 8 ->
    finite (fmul v c) /\ B (fmul v c) = rndF (B v * B c)).
  { intros v Fv Hv. apply (fmul_ok 1 3 v c Fv Fc ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia)).
    unfold bnd. change (IZR 1 * bpow radix2 3) with (1 * 8). rewrite Rmult_1_l. apply Bnd. exact Hv. }
  destruct (Mul (b64_abs x) Fa ltac:(rewrite Va, Rabs_Rabsolu; lra)) as [F1 V1].
  destruct (Mul x F (proj2 R)) as [F2 V2].
  assert (M : B (fmul (b64_abs x) c) = Rabs (B (fmul x c))).
  { rewrite V1, V2, Va. change (rndF (Rabs (B x) * B c) = Rabs (rndF (B x * B c))).
    rewrite <- (Rabs_pos_eq (B c)) at 1 by lra. rewrite <- Rabs_mult.
    apply round_NE_abs. apply FLT_exp_valid. exact eq_refl. }
  assert (Lo : bpow radix2 (-34) <= B (fmul (b64_abs x) c)).
  { rewrite V1, Va. apply round_ge_generic; [apply FLT_exp_valid; exact eq_refl | apply valid_rnd_N | | ].
    - apply generic_format_bpow. unfold FLT_exp, emin, prec; lia.
    - replace (bpow radix2 (-34)) with (bpow radix2 (-33) * /2)
        by (change (/2) with (bpow radix2 (-1)); rewrite <- bpow_plus; reflexivity).
      apply Rmult_le_compat; [apply bpow_ge_0 | lra | exact (proj1 R) | exact (proj1 C)]. }
  assert (Hi : Rabs (B (fmul (b64_abs x) c)) <= 8).
  { rewrite V1, Va. apply abs_round_le_generic; [apply FLT_exp_valid; exact eq_refl | apply valid_rnd_N | | ].
    - change 8 with (bpow radix2 3). apply generic_format_bpow. unfold FLT_exp, emin, prec; lia.
    - apply Bnd. rewrite Rabs_Rabsolu. exact (proj2 R). }
  set (p := fmul (b64_abs x) c) in *. set (q := fmul x c) in *.
  assert (Q : Rabs (B q) <= 8) by (rewrite M, Rabs_Rabsolu in Hi; exact Hi).
  assert (Sq : forall v, finite v -> Rabs (B v) <= 8 ->
    finite (fmul v v) /\ B (fmul v v) = rndF (B v * B v)).
  { intros v Fv Hv. apply (fmul_ok 1 6 v v Fv Fv ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia)).
    unfold bnd. change (IZR 1 * bpow radix2 6) with (1 * 64). rewrite Rmult_1_l, Rabs_mult.
    pose proof (Rabs_pos (B v)). nra. }
  destruct (Sq p F1 Hi) as [Fp Vp]. destruct (Sq q F2 Q) as [Fq Vq].
  assert (E : B p * B p = B q * B q).
  { rewrite M. rewrite <- Rabs_mult, Rabs_pos_eq; [reflexivity | ]. apply Rle_0_sqr. }
  apply f64_ext; [rewrite Vp, Vq, E; reflexivity | ].
  assert (bpow radix2 (-68) <= B (fmul p p)).
  { rewrite Vp. apply round_ge_generic; [apply FLT_exp_valid; exact eq_refl | apply valid_rnd_N | | ].
    - apply generic_format_bpow. unfold FLT_exp, emin, prec; lia.
    - change (-68)%Z with (-34 + -34)%Z. rewrite bpow_plus.
      apply Rmult_le_compat; try apply bpow_ge_0; exact Lo. }
  pose proof (bpow_gt_0 radix2 (-68)). lra.
Qed.

(** * The near domain *)

Lemma lfc_body_lane x i : finite (x i) -> bpow radix2 (-33) <= Rabs (B (x i)) <= 8 ->
  lfc_body x (lfc_y x) i = fast_cdf_body64 (x i).
Proof.
  intros F R. pose proof (lfc_square (x i) F R) as S.
  unfold lfc_body, fast_cdf_body64, lfc_y. cbv zeta. unfold vadd, vmul, vsplat, vabs.
  rewrite S. reflexivity.
Qed.

Lemma lfc_body_pointwise x y x' y' i : x i = x' i -> y i = y' i -> lfc_body x y i = lfc_body x' y' i.
Proof. intros X Y. unfold lfc_body. cbv zeta. unfold vadd, vmul, vsplat. rewrite X, Y. reflexivity. Qed.

Lemma lfc_near_lane fma w x i : (i < w)%nat -> lfc_active x i = true ->
  lfc_near fma w x (lfc_active x) i = fast_cdf64 (x i).
Proof.
  intros Hi A. destruct (lfc_active_facts x i A) as [F R].
  assert (Fa : finite (b64_abs (x i))) by (unfold b64_abs; rewrite is_finite_Babs; exact F).
  assert (Ra : bpow radix2 (-33) <= B (b64_abs (x i)) <= 39).
  { unfold b64_abs. rewrite B2R_Babs. lra. }
  unfold lfc_near. cbv zeta.
  set (body := vmask_and (lfc_active x) (vle (lfc_y x) (vsplat cdf_limit))).
  set (outer := vmask_and (lfc_active x) (vmask_not body)).
  assert (Body : body i = normal_le (fast_normal_argument64 (b64_abs (x i))) cdf_limit).
  { unfold body, vmask_and. rewrite A. reflexivity. }
  unfold fast_cdf64. rewrite <- Body.
  destruct (body i) eqn:Bi.
  - assert (Outer : outer i = false) by (unfold outer, vmask_and, vmask_not; rewrite Bi, andb_false_r; reflexivity).
    destruct (lfc_all w body) eqn:AllB; [apply lfc_body_lane; assumption | ].
    rewrite (lfc_any_lane w body i Hi Bi).
    assert (V : vselect body (lfc_body (vselect body x (vsplat (erfcx_pow2 (-2))))
              (vselect body (lfc_y x) (vsplat (erfcx_pow2 (-2))))) (vsplat normal_zero) i =
              fast_cdf_body64 (x i)).
    { unfold vselect at 1. rewrite Bi.
      rewrite (lfc_body_pointwise _ _ x (lfc_y x) i).
      - apply lfc_body_lane; assumption.
      - unfold vselect. rewrite Bi. reflexivity.
      - unfold vselect. rewrite Bi. reflexivity. }
    destruct (lfc_all w outer) eqn:AllO.
    + pose proof (lfc_all_lane w outer i Hi AllO). congruence.
    + destruct (lfc_any w outer); [ | exact V].
      unfold vselect at 1. rewrite Outer. exact V.
  - assert (Outer : outer i = true) by (unfold outer, vmask_and, vmask_not; rewrite A, Bi; reflexivity).
    destruct (lfc_all w body) eqn:AllB; [pose proof (lfc_all_lane w body i Hi AllB); congruence | ].
    destruct (lfc_all w outer) eqn:AllO.
    + apply lfc_outer_lane; try reflexivity; assumption.
    + rewrite (lfc_any_lane w outer i Hi Outer). unfold vselect at 1. rewrite Outer.
      apply lfc_outer_lane; unfold vselect; rewrite ?Outer; try reflexivity; assumption.
Qed.

(** * The kernel *)

Theorem lfc_out_ok fma w x i : (i < w)%nat -> lfc_out fma w x i = fast_cdf_saturated_split64 (x i).
Proof.
  intros Hi.
  assert (Screen : fast_cdf_bits_screen64 (x i) = lfc_active x i) by (rewrite fast_cdf_bits_screen_eq; reflexivity).
  assert (Sat : normal_le normal_cdf_one (x i) = lfc_saturated x i) by reflexivity.
  assert (Far : fast_cdf_far_only_screen64 (x i) = lfc_far_mask x i) by reflexivity.
  unfold lfc_out, fast_cdf_saturated_split64. cbv zeta. rewrite Screen, Sat, Far.
  set (y := if lfc_any w (lfc_active x) then lfc_near fma w x (lfc_active x) else vsplat normal_zero).
  set (ready := fun j => (lfc_active x j || lfc_saturated x j)%bool).
  set (y1 := vselect (lfc_saturated x) (vsplat (erfcx_pow2 0)) y).
  assert (Rd : ready i = (lfc_active x i || lfc_saturated x i)%bool) by reflexivity.
  destruct (lfc_active x i) eqn:A.
  - pose proof (lfc_active_not_saturated x i A) as S.
    assert (Y : y i = fast_cdf64 (x i)).
    { unfold y. rewrite (lfc_any_lane w _ i Hi A). apply lfc_near_lane; assumption. }
    assert (Y1 : y1 i = fast_cdf64 (x i)) by (unfold y1, vselect; rewrite S; exact Y).
    cbn [orb] in Rd.
    destruct (lfc_all w (lfc_active x)); [exact Y | ].
    destruct (lfc_all w ready); [exact Y1 | ].
    destruct (lfc_any w (lfc_far_mask x)); unfold ready; cbv beta; rewrite ?A, ?S; cbn [orb]; [ | exact Y1].
    unfold vselect. destruct (lfc_far_mask x i) eqn:M; [ | exact Y1].
    destruct (lfc_far_facts x i M) as [_ [_ [N _]]]. congruence.
  - destruct (lfc_all w (lfc_active x)) eqn:AllA;
      [pose proof (lfc_all_lane w _ i Hi AllA); congruence | ].
    cbn [orb] in Rd.
    destruct (lfc_saturated x i) eqn:S.
    + assert (Y1 : y1 i = erfcx_pow2 0) by (unfold y1, vselect; rewrite S; reflexivity).
      destruct (lfc_all w ready); [exact Y1 | ].
      destruct (lfc_any w (lfc_far_mask x)); unfold ready; cbv beta; rewrite ?A, ?S; cbn [orb]; [ | exact Y1].
      unfold vselect. destruct (lfc_far_mask x i) eqn:M; [ | exact Y1].
      destruct (lfc_far_facts x i M) as [_ [_ [_ N]]]. congruence.
    + destruct (lfc_all w ready) eqn:AllR;
        [pose proof (lfc_all_lane w _ i Hi AllR); congruence | ].
      destruct (lfc_far_mask x i) eqn:M.
      * rewrite (lfc_any_lane w _ i Hi M). unfold ready; cbv beta; rewrite ?A, ?S; cbn [orb]. unfold vselect. rewrite M.
        apply lfc_far_lane. exact M.
      * destruct (lfc_any w (lfc_far_mask x)); unfold ready; cbv beta; rewrite ?A, ?S; reflexivity.
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem fast_cdf_slice_ok fma pad plan xs :
  LaneDriver.drive (fast_cdf_saturated_split64) pad
    (fun w x => lfc_out fma w x) plan xs
  = List.map (fast_cdf_saturated_split64) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply lfc_out_ok, H.
Qed.
