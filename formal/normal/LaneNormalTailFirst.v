(** The CDF family's tail first stage on SIMD lanes (normal_distribution/lanes.rs,
    [tail_first_parts] and [tail_first]): each lane is the scalar
    [tail_first_parts], word for word, and its rounding test decides exactly
    when the scalar one does, with the scalar value. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Grid Encodings RoundingConstant RoundingTest
  LaneModel LaneInt LaneDw LaneTwoProd SignBits.
Require Import StageGappa ExpStageTables ExpStageReduction ExpStageA ExpStageADw ErfcxDecision ErfcxGaussianTarget NormalComparisons
  NormalGaussianKernel NormalErfcxFastScaled NormalTailAnalytic NormalTailRange NormalTailScale NormalFastDecision NormalFastDispatch ExpFast
  NormalConstants NormalTailFirst NormalPublicModel ErfcxReflectionExp LaneStaged LaneExp LaneErfcxReflect LaneNormalPdf LaneNormalOuterLane
  LaneNormalTail LaneNormalFirst.
Open Scope R_scope.

Section TailFirst.
Variable fma : bool.

(** [exp::lanes::stage_a_double_word] at the exact half square. *)
Definition tf_r (a : vec) : vec := pf_r (fst (np_sq fma a)) (snd (np_sq fma a)).
Definition tf_y (a : vec) : vec :=
  let s := fst (np_sq fma a) in vshare (lane_a_y (rf_hi s) (rf_lo s) (tf_r a)).
Definition tf_l (a : vec) : vec :=
  let s := fst (np_sq fma a) in vshare (lane_a_l (rf_hi s) (rf_lo s) (tf_r a)).
Definition tf_scale (a : vec) : vec :=
  vshare (vmul (tab_scale (rf_t (fst (np_sq fma a))) 0%Z) (vsplat (erfcx_pow2 (-1)))).

(** [tail_first_parts]. *)
Definition tf_parts (a : vec) : dwv :=
  let y := tf_y a in let l := tf_l a in let f := nt_e fma a in let s := tf_scale a in
  let p := vtwo_prod fma y (fst f) in
  let pl := vadd (snd p) (vadd (vmul y (snd f)) (vmul l (fst f))) in
  (vshare (vmul (fst p) s), vshare (vmul pl s)).

(** [tail_first]: the value words and guard of each operation. *)
Definition tf_e (q : dwv) : vec := vmul (fst q) (vsplat normal_tail_first_e).
Definition tf_one (q : dwv) : vec := vadd (tf_e q) (vsplat normal_tail_first_one).
Definition tf_complement (c : f64) (q : dwv) : dwv :=
  let st := vfast_two_sum (vsplat c) (vneg (fst q)) in (fst st, vsub (snd st) (snd q)).
Definition tf_neg (x : vec) : vmask := vlt x (vsplat normal_zero).
Definition tf_y_cdf (x : vec) (q : dwv) : dwv := vsel_dw (tf_neg x) q (tf_complement (erfcx_pow2 0) q).
Definition tf_e_cdf (x : vec) (q : dwv) : vec := vselect (tf_neg x) (tf_e q) (tf_one q).
Definition tf_y_cent (x : vec) (q : dwv) : dwv :=
  let c := tf_complement (erfcx_pow2 (-1)) q in vsel_dw (tf_neg x) (vneg_dw c) c.
End TailFirst.

(** The Gaussian's stage-A words on [1/2 < a <= 36]: exponent and mantissa range. *)
Lemma tf_gauss_range a : finite a -> /2 < B a <= 36 ->
  let '(h, l) := normal_half_square64 a in
  let '(ye, le, k) := stage_a_dw_value h l in
  (-936 <= k <= -1)%Z /\ finite ye /\ 0.89 <= B ye <= 2.2.
Proof.
  intros Fa X.
  assert (Xa : bpow radix2 (-400) <= B a <= 39).
  { split; [apply Rle_trans with (/2); [bpow_num; lra | lra] | lra]. }
  pose proof (normal_half_square_exact a Fa Xa) as Sq.
  revert Sq. generalize (normal_half_square64 a). intros [h l] Sq.
  destruct Sq as [Fh [Fl [HL [_ Hl]]]].
  assert (Hsum : - 648 <= B h + B l < - / 8) by (rewrite HL; split; nra).
  assert (Hh : Rabs (B h) < 704).
  { change (bpow radix2 (-44)) with (/ 17592186044416) in Hl. apply Rabs_le_inv in Hl. apply Rabs_def1; lra. }
  assert (Hl' : Rabs (B l) <= bpow radix2 (-42)) by (apply Rle_trans with (1 := Hl); apply bpow_le; lia).
  pose proof (stage_a_dw_value_ok h l Fh Hh Fl Hl') as SA.
  revert SA. generalize (stage_a_dw_value h l). intros [[ye le] k] SA.
  destruct SA as [ni [j [Nk [Hj [Hk [Fye [Fle [Hye [Hle [HR HZ]]]]]]]]]].
  set (R := B h + B l - IZR ni * L) in *.
  set (Z := exp (INR j * ln 2 / 512) * exp R) in *.
  assert (Zr : 9 / 10 <= Z <= 21 / 10) by (apply z_range_dw; [exact Hj | lra]).
  assert (Lr : 0.0013537 <= L <= 0.0013539) by (unfold L; split; interval with (i_prec 64)).
  assert (NiL : - 648.001 <= IZR ni * L <= - / 8 + 0.000677).
  { apply Rabs_le_inv in HR. unfold R in HR. split; lra. }
  split; [| split; [exact Fye |]].
  - assert (N1 : (-478700 <= ni)%Z).
    { apply le_IZR. apply Rle_trans with (- 648.001 / L); [ | apply Rmult_le_reg_r with L; [lra | ]; unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; lra].
      apply Rmult_le_reg_r with L; [lra | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra. }
    assert (N2 : (ni <= -1)%Z).
    { assert (Hn : IZR ni < IZR 0) by (simpl; nra). apply lt_IZR in Hn. lia. }
    lia.
  - apply Rabs_le_inv in HZ. change (bpow radix2 (-17)) with (/ 131072) in Hle.
    change (bpow radix2 (-65)) with (/ 36893488147419103232) in HZ.
    apply Rabs_le_inv in Hle. split; lra.
Qed.

(** [stage_a_double_word] on lanes is the scalar stage at the lane's words. *)
Lemma tf_stage_lane fma (a : vec) i h l : fst (np_sq fma a) i = h -> snd (np_sq fma a) i = l ->
  let '(y, w, k) := stage_a_dw_value h l in
  tf_y fma a i = y /\ tf_l fma a i = w /\ tab_scale (rf_t (fst (np_sq fma a))) 0%Z i = pow2_word k.
Proof.
  intros H1 H2. set (s := fst (np_sq fma a)) in *.
  unfold stage_a_dw_value. rewrite stage_of_eq. cbv iota beta.
  assert (Hnint : tab_nint (rf_t s) 0%Z i = sx_ni h) by (rewrite tab_nint_zero, <- H1; reflexivity).
  assert (Hhi : rf_hi s i = st_t_hi (Z.to_nat (Z.land (sx_ni h) 511)))
    by (unfold rf_hi, tab_hi; rewrite Hnint; reflexivity).
  assert (Hlo : rf_lo s i = st_t_lo (Z.to_nat (Z.land (sx_ni h) 511)))
    by (unfold rf_lo, tab_lo; rewrite Hnint; reflexivity).
  assert (Hr : tf_r fma a i = fadd (fsub (sx_r1 h) (fmul (sx_n h) st_l2d)) l)
    by (rewrite <- H1, <- H2; reflexivity).
  pose proof (lane_a_pair _ _ (tf_r fma a) _ i Hhi Hlo) as PA.
  rewrite Hr in PA. rewrite PA. cbv iota beta.
  split; [reflexivity | split; [reflexivity |]].
  unfold tab_scale. rewrite Hnint. reflexivity.
Qed.

Lemma pow2_word_erfcx k : (-1016 <= k <= 1016)%Z -> pow2_word k = erfcx_pow2 k.
Proof. intros K. rewrite (pow2_word_eq k K). unfold erfcx_pow2. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.

(** Each lane's words are the scalar [tail_first_parts]. *)
Theorem tf_parts_lane fma (a : vec) i x : finite x -> a i = b64_abs x -> /2 < Rabs (B x) <= 36 ->
  dw_at (tf_parts fma a) i = normal_tail_first_parts64 x.
Proof.
  intros Fx Ha X.
  assert (Fa : finite (a i)) by (rewrite Ha; unfold b64_abs; destruct x; exact Fx).
  assert (Ba : B (a i) = Rabs (B x)) by (rewrite Ha; apply B_abs).
  assert (X1 : bpow radix2 (-33) <= B (a i) <= 39).
  { rewrite Ba. split; [apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | change (bpow radix2 (-1)) with (/2); lra] | lra]. }
  assert (X2 : /2 <= B (a i) <= 39) by (rewrite Ba; lra).
  pose proof (half_square_lane fma a i Fa X1) as HL.
  pose proof (tf_gauss_range (a i) Fa ltac:(rewrite Ba; exact X)) as GR.
  pose proof (nt_e_lane fma a i Fa X2) as EL.
  pose proof (normal_erfcx_fast_scaled_ieee_extended (a i) Fa X2) as Er.
  unfold normal_tail_first_parts64. rewrite <- Ha.
  destruct (normal_half_square64 (a i)) as [h l].
  destruct (dw_inj _ _ _ _ HL) as [H1 H2].
  pose proof (tf_stage_lane fma a i h l H1 H2) as ST.
  destruct (stage_a_dw_value h l) as [[ye le] k].
  destruct ST as [Y1 [Y2 Y3]]. destruct GR as [Kr [Fye Yr]].
  destruct (normal_erfcx_fast_scaled64 (a i)) as [fh fl].
  destruct (dw_inj _ _ _ _ EL) as [E1 E2].
  destruct Er as [Ffh [_ [_ [Fh _]]]].
  assert (Sc : tf_scale fma a i = erfcx_pow2 (k - 1)).
  { unfold tf_scale, vshare, vmul, vsplat. rewrite Y3, pow2_word_erfcx by lia. apply half_pow2. lia. }
  assert (Fh' : / 512 <= B fh <= 2) by (change (bpow radix2 (-9)) with (/512) in Fh; exact Fh).
  pose proof (tp_lane fma (tf_y fma a) (fst (nt_e fma a)) i 2 1
    ltac:(rewrite Y1; exact Fye) ltac:(rewrite E1; exact Ffh)
    ltac:(rewrite Y1, Rabs_pos_eq by lra; change (bpow radix2 2) with 4; lra)
    ltac:(rewrite E1, Rabs_pos_eq by lra; change (bpow radix2 1) with 2; lra)
    ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(rewrite Y1, E1; apply LaneNormalPdf.dom_of; rewrite Rabs_pos_eq by nra; nra)) as TP.
  rewrite Y1, E1 in TP.
  destruct (two_prod64 ye fh) as [p pe]. destruct (dw_inj _ _ _ _ TP) as [P1 P2].
  unfold dw_at, tf_parts. cbv zeta. cbn [fst snd]. unfold vshare, vmul, vadd.
  rewrite P1, P2, Sc, Y1, Y2, E1, E2. reflexivity.
Qed.

Lemma tf_neg_sign x : finite x -> B x <> 0 -> normal_lt x normal_zero = Bsign 53 1024 x.
Proof.
  intros F Nz. pose proof (fin_sign x F Nz) as S.
  assert (Fz : finite normal_zero) by reflexivity.
  destruct (Bsign 53 1024 x) eqn:E.
  - apply (normal_lt_true _ _ F Fz). change (B normal_zero) with 0. apply S. reflexivity.
  - apply (normal_lt_false _ _ F Fz). change (B normal_zero) with 0.
    destruct (Rle_lt_dec 0 (B x)) as [H | H]; [exact H |]. apply S in H. discriminate.
Qed.

Local Opaque fadd fsub fmul fneg bits_of_b64 b64_of_bits normal_tail_first_parts64.

Theorem tf_cdf_lane fma (x a : vec) i : finite (x i) -> a i = b64_abs (x i) -> /2 < Rabs (B (x i)) <= 36 ->
  let y := tf_y_cdf x (tf_parts fma a) in let e := tf_e_cdf x (tf_parts fma a) in
  normal_tail_first64 NormalCdf (x i) = if cfa_ok y e i then Some (cfa_low y e i) else None.
Proof.
  intros F Ha X y e. rewrite <- cfa_decide. subst y e.
  pose proof (tf_parts_lane fma a i (x i) F Ha X) as P.
  unfold normal_tail_first64. rewrite <- P. unfold dw_at. cbv iota beta zeta.
  unfold tf_y_cdf, tf_e_cdf, vsel_dw, vselect. cbn [fst snd].
  change (tf_neg x i) with (normal_lt (x i) normal_zero).
  destruct (normal_lt (x i) normal_zero); reflexivity.
Qed.

Theorem tf_cent_lane fma (x a : vec) i : finite (x i) -> a i = b64_abs (x i) -> /2 < Rabs (B (x i)) <= 36 ->
  let y := tf_y_cent x (tf_parts fma a) in let e := tf_one (tf_parts fma a) in
  normal_tail_first64 NormalCentered (x i) = if cfa_ok y e i then Some (cfa_low y e i) else None.
Proof.
  intros F Ha X y e. rewrite <- cfa_decide. subst y e.
  pose proof (tf_parts_lane fma a i (x i) F Ha X) as P.
  assert (Nz : B (x i) <> 0) by (intro Z0; rewrite Z0, Rabs_R0 in X; lra).
  unfold normal_tail_first64. rewrite <- P. unfold dw_at. cbv iota beta zeta.
  unfold tf_y_cent, vsel_dw, vselect. cbn [fst snd].
  change (tf_neg x i) with (normal_lt (x i) normal_zero). rewrite (tf_neg_sign (x i) F Nz).
  destruct (Bsign 53 1024 (x i)); reflexivity.
Qed.

(** * Both regions, by lane

    [cdf_first]: a central lane holds the central first stage of its argument
    and an outer lane the tail first stage of its magnitude; the other
    region's kernel sees a harmless substitute. *)
Section Both.
Variable fma : bool.
Variable op : normal_operation.      (* NormalCdf or NormalCentered *)

Definition cs_mid (x : vec) : vmask := vle (vabs x) (vsplat (erfcx_pow2 (-1))).
Definition cs_c (x : vec) : dwv := cf_parts fma (vselect (cs_mid x) x (vsplat quarter)).
Definition cs_t (x : vec) : dwv := tf_parts fma (vselect (cs_mid x) (vsplat (erfcx_pow2 0)) (vabs x)).
Definition cs_y (x : vec) : dwv :=
  let c := cs_c x in let t := cs_t x in
  vsel_dw (cs_mid x) (match op with NormalCentered => c | _ => cfa_cdf c end)
    (match op with NormalCentered => tf_y_cent x t | _ => tf_y_cdf x t end).
Definition cs_e (x : vec) : vec :=
  let t := cs_t x in
  vselect (cs_mid x) (cfa_e (cs_c x)) (match op with NormalCentered => tf_one t | _ => tf_e_cdf x t end).
End Both.

Lemma thirty_six_ok : finite normal_thirty_six /\ B normal_thirty_six = 36.
Proof.
  split; [exact (bits_finite 4630263366890291200 false 5066549580791808 (-47) eq_refl) |].
  change (5066549580791808 * bpow radix2 (-47) = 36). bpow_num. field.
Qed.

Lemma first_stage_tail op x : (op = NormalCdf \/ op = NormalCentered) -> finite x ->
  /2 < Rabs (B x) <= 36 -> normal_first64 op x = normal_tail_first64 op x.
Proof.
  intros Op F X. destruct thirty_six_ok as [F36 V36].
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact F).
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv]. change (bpow radix2 (-1)) with (/2) in Hv.
  assert (E1 : normal_lt normal_thirty_six (b64_abs x) = false).
  { apply (normal_lt_false _ _ F36 Fa). rewrite B_abs, V36. lra. }
  assert (E2 : normal_le (b64_abs x) (erfcx_pow2 (-1)) = false).
  { apply (normal_le_false _ _ Fa Fh). rewrite B_abs, Hv. lra. }
  destruct Op as [-> | ->]; unfold normal_first64; rewrite E1, E2; reflexivity.
Qed.

(** Each lane in the first stages' domain decides as the scalar first stage
    does, with its value. *)
Theorem cs_lane fma op x i : (op = NormalCdf \/ op = NormalCentered) -> finite (x i) ->
  bpow radix2 (-33) <= Rabs (B (x i)) <= 36 ->
  normal_first64 op (x i) =
    if cfa_ok (cs_y fma op x) (cs_e fma op x) i then Some (cfa_low (cs_y fma op x) (cs_e fma op x) i) else None.
Proof.
  intros Op F X. rewrite <- cfa_decide.
  assert (Fa : finite (b64_abs (x i))) by (unfold b64_abs; destruct (x i); exact F).
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv]. change (bpow radix2 (-1)) with (/2) in Hv.
  unfold cs_y, cs_e. cbv zeta.
  destruct (cs_mid x i) eqn:M.
  - assert (Xc : Rabs (B (x i)) <= /2).
    { change (normal_le (b64_abs (x i)) (erfcx_pow2 (-1)) = true) in M.
      apply (normal_le_true _ _ Fa Fh) in M. rewrite B_abs, Hv in M. exact M. }
    set (xc := vselect (cs_mid x) x (vsplat quarter)).
    assert (Rx : xc i = x i) by (unfold xc, vselect; rewrite M; reflexivity).
    assert (E : forall a b : vec, vselect (cs_mid x) a b i = a i) by (intros; unfold vselect; rewrite M; reflexivity).
    rewrite E. destruct Op as [-> | ->]; cbv beta iota.
    + transitivity (normal_interval_decide64 (fst (cfa_cdf (cs_c fma x)) i) (snd (cfa_cdf (cs_c fma x)) i) (cfa_e (cs_c fma x) i)); [| unfold vsel_dw, vselect; cbn [fst snd]; rewrite M; reflexivity].
      rewrite cfa_decide. pose proof (cf_first_cdf fma xc i ltac:(rewrite Rx; exact F) ltac:(rewrite Rx; split; [exact (proj1 X) | exact Xc])) as C. rewrite Rx in C. exact C.
    + transitivity (normal_interval_decide64 (fst (cs_c fma x) i) (snd (cs_c fma x) i) (cfa_e (cs_c fma x) i)); [| unfold vsel_dw, vselect; cbn [fst snd]; rewrite M; reflexivity].
      rewrite cfa_decide. pose proof (cf_first_cent fma xc i ltac:(rewrite Rx; exact F) ltac:(rewrite Rx; split; [exact (proj1 X) | exact Xc])) as C. rewrite Rx in C. exact C.
  - assert (Xo : /2 < Rabs (B (x i)) <= 36).
    { split; [| exact (proj2 X)].
      change (normal_le (b64_abs (x i)) (erfcx_pow2 (-1)) = false) in M.
      apply (normal_le_false _ _ Fa Fh) in M. rewrite B_abs, Hv in M. exact M. }
    assert (Ra : vselect (cs_mid x) (vsplat (erfcx_pow2 0)) (vabs x) i = b64_abs (x i))
      by (unfold vselect; rewrite M; reflexivity).
    assert (E : forall a b : vec, vselect (cs_mid x) a b i = b i) by (intros; unfold vselect; rewrite M; reflexivity).
    rewrite E, (first_stage_tail op (x i) Op F Xo). destruct Op as [-> | ->]; cbv beta iota.
    + transitivity (normal_interval_decide64 (fst (tf_y_cdf x (cs_t fma x)) i) (snd (tf_y_cdf x (cs_t fma x)) i) (tf_e_cdf x (cs_t fma x) i)); [| unfold vsel_dw, vselect; cbn [fst snd]; rewrite M; reflexivity].
      rewrite cfa_decide. exact (tf_cdf_lane fma x _ i F Ra Xo).
    + transitivity (normal_interval_decide64 (fst (tf_y_cent x (cs_t fma x)) i) (snd (tf_y_cent x (cs_t fma x)) i) (tf_one (cs_t fma x) i)); [| unfold vsel_dw, vselect; cbn [fst snd]; rewrite M; reflexivity].
      rewrite cfa_decide. exact (tf_cent_lane fma x _ i F Ra Xo).
Qed.
