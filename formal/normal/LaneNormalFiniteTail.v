(** The finite tail of the cdf family on lanes: the same final-grid test as the
    density ([LaneNormalFinite.v]) on the tail product, against [normal_finite_tail64]. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Grid Encodings RoundingConstant RoundingTest
  LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
Require Import ExpStageReduction ExpStageA ExpStageB ExpStageTables LaneStaged.
Require Import StageGappa ErfcxDecision NormalConstants NormalComparisons NormalAccurateDensity NormalDensityMantissa
  NormalFiniteScale NormalFiniteRound NormalFiniteDensity NormalUnderflowCandidate NormalUnderflowRound
  LaneErfcxReflect LaneNormalEntry LaneNormalPdf LaneNormalFinite NormalTailFastMantissa NormalFiniteTail NormalFiniteLog NormalFiniteRound NormalFiniteScale NormalTailAnalytic LaneNormalTail ErfcxProduct.
Open Scope R_scope.

Local Opaque fadd fsub fmul fneg flt fle b64_abs bits_of_b64 b64_of_bits.

Section FiniteTail.
Variable P : dwv.
Variable S : vec.

Definition ftt_h : vec := vmul (fst P) S.
Definition ftt_l : vec := vmul (snd P) S.
Definition ftt_normal : vmask := vle (vsplat normal_finite_split) ftt_h.
Definition ftt_ordinary : vmask := vdecide_relative (ftt_h, ftt_l) ft_guard.
Definition ftt_initial : vec := vabs (vmul ftt_h (vsplat ft_down)).
Definition ftt_residual : vec := vadd (vsub ftt_h (vmul ftt_initial (vsplat ft_up))) ftt_l.
Definition ftt_plus : vec := vto_float (vsub_u (vto_bits ftt_initial) (usplat (2 ^ 64 - 1))).
Definition ftt_minus : vec := vto_float (vsub_u (vto_bits ftt_initial) (usplat 1)).
Definition ftt_go_down : vmask :=
  vand_m (vlt ftt_residual (vsplat (fneg ft_half))) (vlt (vsplat normal_zero) ftt_initial).
Definition ftt_c : vec := vselect (vlt (vsplat ft_half) ftt_residual) ftt_plus (vselect ftt_go_down ftt_minus ftt_initial).
Definition ftt_distance : vec := vabs (vadd (vsub ftt_h (vmul ftt_c (vsplat ft_up))) ftt_l).
Definition ftt_error : vec := vadd (vmul ftt_h (vsplat ft_guard)) (vsplat ft_abs_guard).
Definition ftt_accept_u : vmask := vlt (vadd ftt_distance ftt_error) (vsplat ft_half).
Definition ftt_value : vec := vselect ftt_normal ftt_initial ftt_c.
Definition ftt_accepted (i : nat) : bool := if ftt_normal i then ftt_ordinary i else ftt_accept_u i.

End FiniteTail.

Lemma ftt_c_lane P S i : ftt_c P S i = uw_c (ftt_h P S i) (ftt_l P S i).
Proof.
  unfold ftt_c, ftt_go_down, ftt_plus, ftt_minus, ftt_residual, ftt_initial, uw_c, vselect, vlt, vand_m, vsplat, vabs, vmul, vadd, vsub, vto_float, vto_bits, vsub_u, usplat.
  reflexivity.
Qed.


Lemma ftt_accepted_lane P S i :
  ftt_accepted P S i =
  if fle normal_finite_split (ftt_h P S i) then lane_relative (ftt_h P S i) (ftt_l P S i) ft_guard
  else flt (fadd (b64_abs (fadd (fsub (ftt_h P S i) (fmul (uw_c (ftt_h P S i) (ftt_l P S i)) ft_up)) (ftt_l P S i)))
            (fadd (fmul (ftt_h P S i) ft_guard) ft_abs_guard)) ft_half.
Proof.
  unfold ftt_accepted, ftt_normal, ftt_ordinary, ftt_accept_u, ftt_distance, ftt_error.
  rewrite vdecide_relative_lane. cbn [fst snd].
  unfold vle, vsplat, vlt, vadd, vabs, vsub, vmul.
  rewrite (ftt_c_lane P S i).
  reflexivity.
Qed.


Local Transparent fadd fsub fmul fneg flt fle b64_abs bits_of_b64 b64_of_bits.

Theorem ftt_core P S i h l k z : finite h -> finite l -> bpow radix2 (-10) <= B h <= 4 -> Rabs (B l) <= bpow radix2 (-51) * B h ->
  B h = rndF (B h + B l) -> (-501 <= k + 600 <= 0)%Z -> Rabs (z - (B h + B l)) <= 11 * bpow radix2 (-69) * B h ->
  (ftt_h P S i, ftt_l P S i) = normal_finite_scaled64 h l (k + 600) ->
  normal_finite_scaled_fast64 h l (k + 600) = if ftt_accepted P S i then Some (ftt_value P S i) else None.
Proof.
  intros Fh Fl Hb2 Low1 Norm K Errh SL.
  pose proof (normal_finite_normalized_low _ _ Hb2 Low1 Norm) as Low2.
  pose proof (normal_finite_scaled_ieee h l (k + 600) z Fh Fl Hb2 Low2 K Errh) as Sc.
  unfold normal_finite_scaled_fast64.
  unfold normal_finite_scaled64 in SL, Sc.
  set (A := fmul h (erfcx_pow2 (k + 600))) in *. set (Bw := fmul l (erfcx_pow2 (k + 600))) in *.
  destruct Sc as [FA [FB [Aval [Arange _]]]].
injection SL as HA HB.
  unfold normal_finite_scaled64. cbv iota. fold A Bw. unfold normal_finite_grid64. rewrite ftt_accepted_lane.
  unfold ftt_value, vselect. rewrite (ftt_c_lane P S i).
  unfold ftt_normal, ftt_initial, vle, vsplat, vabs, vmul. rewrite HA, HB.
  destruct normal_finite_split_ok as [Fs Sv].
  assert (Pos : 0 < B A).
  { rewrite Aval. pose proof (bpow_gt_0 radix2 (k + 600)). pose proof (bpow_gt_0 radix2 (-10)). destruct Hb2. nra. }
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

(** The tail's scale: [2^(k+600)] halved, as [gaussian_scaled::<K, 600>] and [k.mul(scale, 0.5)] write it. *)
Definition ftt_sc fma (a : vec) : vec :=
  vmul (fun i => erfcx_pow2 (np_k fma a i + 600)) (vsplat (erfcx_pow2 (-1))).

Theorem ft_tail_lane fma (a : vec) i : finite (a i) -> 37 <= B (a i) <= 39 ->
  normal_finite_tail64 (a i) = if ftt_accepted (nt_p fma a) (ftt_sc fma a) i
    then Some (ftt_value (nt_p fma a) (ftt_sc fma a) i) else None.
Proof.
  intros F X.
  assert (X1 : /2 <= B (a i) <= 39) by lra.
  pose proof (normal_tail_fast_mantissa_extended_ieee (a i) F X1) as Ext.
  pose proof (normal_finite_tail_exponent (a i) F X) as Ex.
  pose proof (normal_finite_tail_range (B (a i)) (proj1 X)) as Target.
  pose proof (nt_mant_lane fma a i F X1) as ML.
  unfold normal_finite_tail64.
  destruct (normal_tail_fast_mantissa64 (a i)) as [[h l] k] eqn:TM.
  destruct ML as [M GK]. destruct (dw_inj _ _ _ _ M) as [P1 P2].
  destruct Ext as [Fh [Fl [Kr [Norm [H [Ratio Error]]]]]].
  assert (Low : Rabs (B l) <= bpow radix2 (-51) * B h).
  { apply normal_finite_low_ratio; [pose proof (bpow_gt_0 radix2 (-10)); lra |].
    replace (bpow radix2 (-51)) with (/2^51) by (bpow_num; field). exact Ratio. }
  assert (Z : 0 < normal_tail (B (a i)) / bpow radix2 k) by (apply Rdiv_lt_0_compat; [lra | apply bpow_gt_0]).
  rewrite Rabs_minus_sym in Error.
  destruct (normal_finite_tail_budget (B h) (B l) _ ltac:(pose proof (bpow_gt_0 radix2 (-10)); lra) Z Low Error) as [_ Budget].
  assert (Hb2 : bpow radix2 (-10) <= B h <= 4) by exact H.
  assert (Errh : Rabs (normal_tail (B (a i)) / bpow radix2 k - (B h + B l)) <= 11 * bpow radix2 (-69) * B h).
  { eapply Rle_trans; [exact Budget |]. bpow_num_all. pose proof (bpow_gt_0 radix2 (-10)). nra. }
  assert (Sc : ftt_sc fma a i = erfcx_pow2 (k + 600)).
  { unfold ftt_sc, vmul, vsplat. rewrite GK.
    replace (k + 1 + 600)%Z with ((k + 600) + 1)%Z by lia.
    replace (k + 600)%Z with ((k + 600 + 1) - 1)%Z at 2 by lia. apply half_pow2. lia. }
  assert (K : (-501 <= k + 600 <= 0)%Z) by lia.
  assert (SL : (ftt_h (nt_p fma a) (ftt_sc fma a) i, ftt_l (nt_p fma a) (ftt_sc fma a) i) = normal_finite_scaled64 h l (k + 600)).
  { unfold normal_finite_scaled64, ftt_h, ftt_l, vmul. rewrite Sc, P1, P2. reflexivity. }
  exact (ftt_core _ _ i h l k _ Fh Fl Hb2 Low Norm K Errh SL).
Qed.
