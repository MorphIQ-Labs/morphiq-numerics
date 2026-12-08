(** The finite-tail candidate and its rounding test on SIMD lanes
    (crates/morphiq-numerics/src/normal_distribution/finite_tail.rs, [lanes]),
    for the density.  Each lane is [normal_finite_density64] of the scalar
    function: the same candidate words and the same final-grid test. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Grid Encodings RoundingConstant RoundingTest
  LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
Require Import ExpStageReduction ExpStageA ExpStageB ExpStageTables LaneStaged.
Require Import StageGappa ErfcxDecision NormalConstants NormalComparisons NormalAccurateDensity NormalDensityMantissa
  NormalFiniteScale NormalFiniteRound NormalFiniteDensity NormalUnderflowCandidate NormalUnderflowRound
  LaneErfcxReflect LaneNormalEntry LaneNormalPdf.
Open Scope R_scope.

(** The relative rounding test on words, as [lanes::decide_relative] writes it. *)
Definition vdecide_relative (y : dwv) (eps : f64) : vmask :=
  let mag := vabs (fst y) in
  let bits := vto_bits mag in
  let exponent := vand_u bits (usplat 9218868437227405312) in
  let ulp := vto_float (vsub_u exponent (usplat (52 * 2 ^ 52))) in
  let power := veq_u (vand_u bits (usplat (2 ^ 52 - 1))) (usplat 0) in
  let g := vselect power (vmul ulp (vsplat half_bits)) ulp in
  vlt (vadd (vabs (snd y)) (vmul (vsplat eps) mag)) (vmul g (vsplat half_bits)).

Lemma vdecide_relative_lane y eps i : vdecide_relative y eps i = lane_relative (fst y i) (snd y i) eps.
Proof. reflexivity. Qed.

Definition ft_down : f64 := erfcx_pow2 (-600).
Definition ft_up : f64 := erfcx_pow2 600.
Definition ft_half : f64 := erfcx_pow2 (-475).
Definition ft_guard : f64 := erfcx_pow2 (-65).
Definition ft_abs_guard : f64 := erfcx_pow2 (-520).

Section Finite.
Variable fma : bool.
Variable a : vec.

Definition ft_sc : vec := fun i => erfcx_pow2 (np_k fma a i + 600).
Definition ft_h : vec := vmul (fst (np_p fma a)) ft_sc.
Definition ft_l : vec := vmul (snd (np_p fma a)) ft_sc.
Definition ft_normal : vmask := vle (vsplat normal_finite_split) ft_h.
Definition ft_ordinary : vmask := vdecide_relative (ft_h, ft_l) ft_guard.
Definition ft_initial : vec := vabs (vmul ft_h (vsplat ft_down)).
Definition ft_residual : vec := vadd (vsub ft_h (vmul ft_initial (vsplat ft_up))) ft_l.
Definition ft_plus : vec := vto_float (vsub_u (vto_bits ft_initial) (usplat (2 ^ 64 - 1))).
Definition ft_minus : vec := vto_float (vsub_u (vto_bits ft_initial) (usplat 1)).
Definition ft_go_down : vmask :=
  vand_m (vlt ft_residual (vsplat (fneg ft_half))) (vlt (vsplat normal_zero) ft_initial).
Definition ft_c : vec := vselect (vlt (vsplat ft_half) ft_residual) ft_plus (vselect ft_go_down ft_minus ft_initial).
Definition ft_distance : vec := vabs (vadd (vsub ft_h (vmul ft_c (vsplat ft_up))) ft_l).
Definition ft_error : vec := vadd (vmul ft_h (vsplat ft_guard)) (vsplat ft_abs_guard).
Definition ft_accept_u : vmask := vlt (vadd ft_distance ft_error) (vsplat ft_half).
Definition ft_value : vec := vselect ft_normal ft_initial ft_c.
Definition ft_accepted (i : nat) : bool := if ft_normal i then ft_ordinary i else ft_accept_u i.

End Finite.

(** * The scaled words *)

Lemma ft_scaled_lane fma (a : vec) i : finite (a i) -> bpow radix2 (-33) <= B (a i) <= 39 ->
  let '(h, l, k) := normal_density_mantissa64 (a i) in
  (ft_h fma a i, ft_l fma a i) = normal_finite_scaled64 h l (k + 600).
Proof.
  intros F X. pose proof (np_mant fma a i F X) as M.
  destruct (normal_density_mantissa64 (a i)) as [[h l] k].
  destruct M as [M K]. unfold dw_at in M. destruct (dw_inj _ _ _ _ M) as [P1 P2].
  assert (Sc : ft_sc fma a i = erfcx_pow2 (k + 600)) by (unfold ft_sc; rewrite K; reflexivity).
  unfold normal_finite_scaled64.
  exact (f_equal2 pair (f_equal2 fmul P1 Sc) (f_equal2 fmul P2 Sc)).
Qed.

(** * The normal branch *)

Lemma decide_with_hi' h l eps v : decide_with h l eps = Some v -> v = h.
Proof. unfold decide_with. destruct (Bcompare 53 1024 _ _) as [[ | | ] | ]; intros H; try discriminate; inversion H; reflexivity. Qed.

Lemma ft_normal_branch h l : finite h -> 3 * bpow radix2 (-423) <= B h <= 4 ->
  normal_finite_normal64 h l = if lane_relative h l ft_guard then Some (b64_abs (fmul h ft_down)) else None.
Proof.
  intros F H.
  assert (Lo : bpow radix2 (-900) <= Rabs (B h)).
  { rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-423)); lra).
    apply Rle_trans with (bpow radix2 (-423)); [apply bpow_le; lia | pose proof (bpow_gt_0 radix2 (-423)); lra]. }
  assert (Hi : Rabs (B h) < bpow radix2 1024).
  { rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-423)); lra).
    apply Rle_lt_trans with 4; [lra | change (bpow radix2 1024) with (bpow radix2 1024); apply Rlt_le_trans with (bpow radix2 3); [change (bpow radix2 3) with 8; lra | apply bpow_le; lia]]. }
  rewrite (lane_relative_eq h l ft_guard F Lo Hi).
  unfold normal_finite_normal64. fold ft_guard.
  destruct (decide_with h l ft_guard) as [v|] eqn:D; [|reflexivity].
  apply decide_with_hi' in D. subst v.
  destruct (erfcx_pow2_ok (-600) ltac:(lia)) as [Fd Dv].
  pose proof (bpow_gt_0 radix2 (-600)) as P600. pose proof (bpow_gt_0 radix2 (-423)) as P423.
  assert (Prod : Rabs (B h * B ft_down) <= 16).
  { unfold ft_down. rewrite Dv, Rabs_mult, (Rabs_pos_eq (B h)), (Rabs_pos_eq (bpow radix2 (-600))) by lra.
    assert (bpow radix2 (-600) <= /1000000) by (bpow_num; interval with (i_prec 64)). nra. }
  destruct (fmul16 h ft_down F Fd Prod) as [Ff V].
  assert (Pos : 0 < B (fmul h ft_down)).
  { rewrite V. apply Rlt_le_trans with (bpow radix2 (-1022)); [apply bpow_gt_0|].
    apply rndF_ge_bpow; [lia|].
    unfold ft_down. rewrite Dv.
    assert (E : bpow radix2 (-423) * bpow radix2 (-600) = bpow radix2 (-1023)) by (rewrite <- bpow_plus; reflexivity).
    assert (G : bpow radix2 (-1022) = 2 * bpow radix2 (-1023))
      by (replace (-1022)%Z with (-1023 + 1)%Z by lia; rewrite bpow_plus; change (bpow radix2 1) with 2; ring).
    pose proof (bpow_gt_0 radix2 (-1023)). nra. }
  rewrite (b64_abs_pos _ Pos). reflexivity.
Qed.

(** * The underflow branch *)

Definition uw_c (h l : f64) : f64 :=
  let c0 := b64_abs (fmul h ft_down) in
  let r := fadd (fsub h (fmul c0 ft_up)) l in
  if flt ft_half r then b64_of_bits ((bits_of_b64 c0 - (2 ^ 64 - 1)) mod two64)
  else if (flt r (fneg ft_half) && flt normal_zero c0)%bool then b64_of_bits ((bits_of_b64 c0 - 1) mod two64)
  else c0.

Local Opaque fadd fsub fmul fneg flt fle b64_abs bits_of_b64 b64_of_bits.

Lemma ft_c_lane fma a i : ft_c fma a i = uw_c (ft_h fma a i) (ft_l fma a i).
Proof.
  unfold ft_c, ft_go_down, ft_plus, ft_minus, ft_residual, ft_initial, uw_c, vselect, vlt, vand_m, vsplat, vabs, vmul, vadd, vsub, vto_float, vto_bits, vsub_u, usplat.
  reflexivity.
Qed.

Local Transparent fadd fsub fmul fneg flt fle b64_abs bits_of_b64 b64_of_bits.

Lemma opt_flt (x y c : f64) :
  (match Bcompare 53 1024 x y with Some Lt => Some c | _ => None end) = if flt x y then Some c else None.
Proof. unfold flt, fcmp64. destruct (Bcompare 53 1024 x y) as [[ | | ] | ]; reflexivity. Qed.

Lemma ft_under_branch h l : finite h -> 0 <= B h < 3 * bpow radix2 (-423) ->
  normal_underflow_fast64 h l =
  if flt (fadd (b64_abs (fadd (fsub h (fmul (uw_c h l) ft_up)) l)) (fadd (fmul h ft_guard) ft_abs_guard)) ft_half
  then Some (uw_c h l) else None.
Proof.
  intros F H.
  assert (H' : 0 <= B h <= 3 * bpow radix2 (-423)) by lra.
  destruct (normal_underflow_initial_ieee h F H') as [Fi [Sign [I Error]]].
  destruct (normal_nonnegative_encoding (normal_underflow_initial64 h) Fi Sign
    ltac:(split; [lra | apply Rle_lt_trans with (7 * bpow radix2 (-1024)); [exact (proj2 I) | bpow_num_all; interval with (i_prec 64)]])) as [N Venc].
  unfold normal_underflow_fast64, normal_underflow_accept64, normal_underflow_candidate64.
  unfold uw_c, ErfcxSubnormal.subnormal_residual64.
  change (b64_abs (fmul h ft_down)) with (normal_underflow_initial64 h).
  change ft_up with (erfcx_pow2 600). change ft_half with (erfcx_pow2 (-475)).
  change ft_guard with (erfcx_pow2 (-65)). change ft_abs_guard with (erfcx_pow2 (-520)).
  set (c0 := normal_underflow_initial64 h) in *.
  set (r := fadd (fsub h (fmul c0 (erfcx_pow2 600))) l).
  assert (Plus : ((bits_of_b64 c0 - (2 ^ 64 - 1)) mod two64)%Z = (bits_of_b64 c0 + 1)%Z).
  { unfold two64. replace (bits_of_b64 c0 - (2 ^ 64 - 1))%Z with (bits_of_b64 c0 + 1 + (-1) * 2 ^ 64)%Z by ring.
    rewrite Z.mod_add by (apply Z.pow_nonzero; lia). apply Z.mod_small. lia. }
  assert (Swap : Bcompare 53 1024 (erfcx_pow2 (-475)) r = match Bcompare 53 1024 r (erfcx_pow2 (-475)) with Some c => Some (CompOpp c) | None => None end)
    by apply Bcompare_swap.
  assert (First : flt (erfcx_pow2 (-475)) r = match Bcompare 53 1024 r (erfcx_pow2 (-475)) with Some Gt => true | _ => false end).
  { unfold flt, fcmp64. rewrite Swap. destruct (Bcompare 53 1024 r (erfcx_pow2 (-475))) as [[ | | ] | ]; reflexivity. }
  rewrite First, Plus.
  assert (Minus : normal_lt normal_zero c0 = true -> ((bits_of_b64 c0 - 1) mod two64)%Z = (bits_of_b64 c0 - 1)%Z).
  { intros Lt. apply (normal_lt_true _ _ (eq_refl : finite normal_zero) Fi) in Lt.
    change (B normal_zero) with 0 in Lt.
    assert (Pos : 0 < IZR (bits_of_b64 c0)).
    { rewrite Venc in Lt. pose proof (bpow_gt_0 radix2 (-1074)).
      destruct (Rlt_or_le 0 (IZR (bits_of_b64 c0))) as [G|G]; [exact G | nra]. }
    apply lt_0_IZR in Pos. unfold two64. apply Z.mod_small. lia. }
  assert (Cand : (match Bcompare 53 1024 r (erfcx_pow2 (-475)) with
      | Some Gt => b64_of_bits (bits_of_b64 c0 + 1)
      | _ => match Bcompare 53 1024 r (fneg (erfcx_pow2 (-475))) with
             | Some Lt => if normal_lt normal_zero c0 then b64_of_bits (bits_of_b64 c0 - 1) else c0
             | _ => c0 end end) =
    (if match Bcompare 53 1024 r (erfcx_pow2 (-475)) with Some Gt => true | _ => false end
     then b64_of_bits (bits_of_b64 c0 + 1)
     else if (flt r (fneg (erfcx_pow2 (-475))) && flt normal_zero c0)%bool
          then b64_of_bits ((bits_of_b64 c0 - 1) mod two64) else c0)).
  { destruct (Bcompare 53 1024 r (erfcx_pow2 (-475))) as [[ | | ] | ] eqn:C1; try reflexivity;
    unfold flt, fcmp64; fold (normal_lt normal_zero c0);
    destruct (Bcompare 53 1024 r (fneg (erfcx_pow2 (-475)))) as [[ | | ] | ] eqn:C2; cbv iota; try reflexivity;
    destruct (normal_lt normal_zero c0) eqn:Z; cbv iota; try reflexivity;
    rewrite (Minus eq_refl); reflexivity. }
  rewrite Cand. unfold normal_underflow_guard64.
  rewrite opt_flt. reflexivity.
Qed.

(** * One lane *)

Local Opaque fadd fsub fmul fneg flt fle b64_abs bits_of_b64 b64_of_bits.

Lemma ft_accepted_lane fma a i :
  ft_accepted fma a i =
  if fle normal_finite_split (ft_h fma a i) then lane_relative (ft_h fma a i) (ft_l fma a i) ft_guard
  else flt (fadd (b64_abs (fadd (fsub (ft_h fma a i) (fmul (uw_c (ft_h fma a i) (ft_l fma a i)) ft_up)) (ft_l fma a i)))
            (fadd (fmul (ft_h fma a i) ft_guard) ft_abs_guard)) ft_half.
Proof.
  unfold ft_accepted, ft_normal, ft_ordinary, ft_accept_u, ft_distance, ft_error.
  rewrite vdecide_relative_lane. cbn [fst snd].
  unfold vle, vsplat, vlt, vadd, vabs, vsub, vmul.
  rewrite (ft_c_lane fma a i).
  reflexivity.
Qed.

Local Transparent fadd fsub fmul fneg flt fle b64_abs bits_of_b64 b64_of_bits.

(** A lane's finite-tail test and value are [normal_finite_density64]. *)
Theorem ft_lane fma (a : vec) i : finite (a i) -> 37 <= B (a i) <= 39 ->
  normal_finite_density64 (a i) = if ft_accepted fma a i then Some (ft_value fma a i) else None.
Proof.
  intros F X.
  assert (X' : bpow radix2 (-33) <= B (a i) <= 39).
  { split; [|lra]. apply Rle_trans with 1; [|lra]. change 1 with (bpow radix2 0). apply bpow_le. lia. }
  pose proof (ft_scaled_lane fma a i F X') as SL.
  pose proof (normal_density_mantissa_extended_ieee (a i) F X') as Ext.
  pose proof (normal_finite_density_exponent (a i) F X) as Ex.
  unfold normal_finite_density64, normal_finite_scaled_fast64.
  destruct (normal_density_mantissa64 (a i)) as [[h l] k].
  destruct Ext as [Fh [Fl [Kr [Hb [Ratio [Norm Err]]]]]].
  assert (Low1 : Rabs (B l) <= bpow radix2 (-51) * B h) by (apply normal_finite_low_ratio; lra || exact Ratio).
  assert (Hb2 : bpow radix2 (-10) <= B h <= 4) by (bpow_num_all; split; lra).
  pose proof (normal_finite_normalized_low _ _ Hb2 Low1 Norm) as Low2. 
  assert (K : (-501 <= k + 600 <= 0)%Z) by lia.
  pose proof (normal_finite_scaled_ieee h l (k + 600) (normal_density (B (a i)) / bpow radix2 k) Fh Fl Hb2 Low2 K) as Sc.
  assert (Errh : Rabs (normal_density (B (a i)) / bpow radix2 k - (B h + B l)) <= 11 * bpow radix2 (-69) * B h).
  { rewrite Rabs_minus_sym. apply Rle_trans with (bpow radix2 (-69)); [exact Err|].
    pose proof (bpow_gt_0 radix2 (-69)). nra. }
  specialize (Sc Errh).
  unfold normal_finite_scaled64 in SL, Sc.
  set (A := fmul h (erfcx_pow2 (k + 600))) in *. set (Bw := fmul l (erfcx_pow2 (k + 600))) in *.
  destruct Sc as [FA [FB [Aval [Arange _]]]].
  injection SL as HA HB.
  unfold normal_finite_scaled64. cbv iota. fold A Bw. unfold normal_finite_grid64. rewrite ft_accepted_lane.
  unfold ft_value, vselect. rewrite (ft_c_lane fma a i).
  unfold ft_normal, ft_initial, vle, vsplat, vabs, vmul. rewrite HA, HB.
  destruct normal_finite_split_ok as [Fs Sv].
  assert (Pos : 0 < B A).
  { rewrite Aval. pose proof (bpow_gt_0 radix2 (k + 600)). nra. }
  assert (Pw : bpow radix2 (k + 600) <= 1) by (change 1 with (bpow radix2 0); apply bpow_le; lia).
  destruct (normal_le normal_finite_split A) eqn:Br.
  - apply (normal_le_true _ _ Fs FA) in Br. rewrite Sv in Br.
    assert (E : fle normal_finite_split A = true).
    { unfold fle, fcmp64. rewrite Bcompare_correct by assumption.
      destruct (Rcompare_spec (B normal_finite_split) (B A)) as [G|G|G]; try reflexivity. rewrite Sv in G. lra. }
    rewrite E.
    rewrite (ft_normal_branch A Bw FA).
    + reflexivity.
    + split; [exact Br | rewrite Aval; apply Rle_trans with (4 * bpow radix2 (k + 600)); [|nra]; destruct Arange as [_ R]; rewrite Aval in R; exact R].
  - apply (normal_le_false _ _ Fs FA) in Br. rewrite Sv in Br.
    assert (E : fle normal_finite_split A = false).
    { unfold fle, fcmp64. rewrite Bcompare_correct by assumption.
      destruct (Rcompare_spec (B normal_finite_split) (B A)) as [G|G|G]; try reflexivity; rewrite Sv in G; lra. }
    rewrite E.
    rewrite (ft_under_branch A Bw FA).
    + reflexivity.
    + split; lra.
Qed.
