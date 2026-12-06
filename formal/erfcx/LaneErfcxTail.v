(** [erfcx]'s large positive tail on lanes ([reciprocal] in
    [crates/morphiq-numerics/src/erfcx/lanes.rs]): on every lane with
    [512 <= x] the pair it returns is the scalar [tail64] of the lane's argument
    (or [scaled_quotient64] where [x] is above the scaling limit), and the scale
    is [1] (or [2^-600]). *)

From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingTest LaneModel LaneInt LaneDw LaneTwoProd.
Require Import StageGappa ErfcxReciprocal ErfcxEntryTables ErfcxQuotient ErfcxQuotientScale ErfcxTailCorrection
  ErfcxTailValue ErfcxScaledAnalytic ErfcxPublicModel LaneLn1p LaneErfcxMiddle.
Open Scope R_scope.

Section Lanes.
Variable fma : bool.

Definition er_quot (xs : vec) : dwv :=
  let q := vdiv (vsplat cs) xs in
  let sp := vtwo_prod fma q xs in
  (q, vdiv (vadd (vsub (vsub (vsplat cs) (fst sp)) (snd sp)) (vsplat csl)) xs).

Definition er_corr (x : vec) : vec :=
  let y := vdiv (vsplat one) x in
  let t := vmul y y in
  vmul t (vadd (vsplat neg_half) (vmul t (vsub (vsplat three_quarters) (vmul (vsplat fifteen_eighths) t)))).

Definition er_large (x : vec) : vmask := vlt (vsplat erfcx_scaled_limit) x.
Definition er_scale (x : vec) : vec := vselect (er_large x) (vsplat scale600) (vsplat one).

Definition er_rec (x : vec) : dwv :=
  let xs := vmul x (er_scale x) in
  let qd := er_quot xs in
  let u := er_corr (vselect (er_large x) (vsplat erfcx_five_twelve) x) in
  let tail := vselect (er_large x) (snd qd) (vadd (snd qd) (vmul (fst qd) u)) in
  vfast_two_sum (fst qd) tail.
End Lanes.

Lemma fmul_one x : finite x -> B x <> 0 -> fmul x one = x.
Proof.
  intros Fx Nz. destruct one_ok as [Fo Bo].
  destruct (fmul_exact x one Fx Fo ltac:(rewrite Bo, Rmult_1_r; apply B_fmt)
    ltac:(rewrite Bo, Rmult_1_r; exact (abs_B2R_lt_emax 53 1024 x))) as [Fv V].
  symmetry. apply f64_ext; [ | exact Nz]. rewrite V, Bo. ring.
Qed.

Lemma er_quot_lane fma xs i : finite (xs i) -> 512 <= B (xs i) <= bpow radix2 897 ->
  dw_at (er_quot fma xs) i = quotient64 (xs i).
Proof.
  intros Fx X.
  pose proof (quotient_ieee (xs i) Fx X) as Q.
  unfold quotient64 in Q |- *.
  destruct (two_prod64 (fdiv cs (xs i)) (xs i)) as [p pe] eqn:TP.
  cbn iota in Q. destruct Q as [Fq [Fql [_ [_ [Q1 Q2]]]]].
  destruct X as [X1 X2].
  pose proof (vtwo_prod_snd fma (-9) 897 (vdiv (vsplat cs) xs) xs i Fq Fx
    (abs_le_pos (B (fdiv cs (xs i))) (-9) (bpow radix2 (-9)) ltac:(reflexivity) ltac:(split; [pose proof (bpow_gt_0 radix2 (-899)); pose proof (bpow_le radix2 (-899) (-9) ltac:(lia)); lra | exact Q2]))
    (abs_le_pos (B (xs i)) 897 (bpow radix2 897) ltac:(reflexivity) ltac:(split; lra))
    ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(right; apply Rle_trans with (bpow radix2 (-899)); [apply bpow_le; lia | ];
          change (B (vdiv (vsplat cs) xs i)) with (B (fdiv cs (xs i)));
          rewrite Rabs_mult, (Rabs_pos_eq (B (fdiv cs (xs i)))), (Rabs_pos_eq (B (xs i)));
          [ | lra | pose proof (bpow_gt_0 radix2 (-899)); lra ];
          pose proof (bpow_gt_0 radix2 (-899));
          nra)) as SP.
  pose proof (two_prod64_fst (fdiv cs (xs i)) (xs i)) as PF. rewrite TP in PF. cbn [fst] in PF.
  change (vdiv (vsplat cs) xs i) with (fdiv cs (xs i)) in SP.
  assert (L : dw_at (er_quot fma xs) i = (fdiv cs (xs i),
    fdiv (fadd (fsub (fsub cs (fmul (fdiv cs (xs i)) (xs i))) (snd (vtwo_prod fma (vdiv (vsplat cs) xs) xs) i)) csl) (xs i)))
    by reflexivity.
  rewrite L, SP, TP. cbn [snd]. rewrite PF. reflexivity.
Qed.

Lemma limit_le_897 : B erfcx_scaled_limit <= bpow radix2 897.
Proof.
  destruct erfcx_scaled_limit_ok as [_ [V _]]. rewrite V.
  replace (bpow radix2 897) with (bpow radix2 53 * bpow radix2 844) by (rewrite <- bpow_plus; reflexivity).
  apply Rmult_le_compat_r; [apply bpow_ge_0 | ].
  change (bpow radix2 53) with 9007199254740992. lra.
Qed.

Lemma er_large_iff x i : finite (x i) -> (er_large x i = true <-> B erfcx_scaled_limit < B (x i)).
Proof.
  intros Fx. destruct erfcx_scaled_limit_ok as [Fl _]. unfold er_large, vlt. exact (flt_iff _ _ Fl Fx).
Qed.

Lemma er_rec_pair fma x i : dw_at (er_rec fma x) i =
  let qd := er_quot fma (vmul x (er_scale x)) in
  fast_two_sum64 (fst qd i)
    (vselect (er_large x) (snd qd)
       (vadd (snd qd) (vmul (fst qd) (er_corr (vselect (er_large x) (vsplat erfcx_five_twelve) x)))) i).
Proof. reflexivity. Qed.

Lemma vadd_at a b i : vadd a b i = fadd (a i) (b i). Proof. reflexivity. Qed.
Lemma vmul_at a b i : vmul a b i = fmul (a i) (b i). Proof. reflexivity. Qed.

Lemma er_corr_lane z i : er_corr z i = tail_correction64 (z i).
Proof. reflexivity. Qed.

Lemma er_rec_small fma x i : finite (x i) -> 512 <= B (x i) -> er_large x i = false ->
  er_scale x i = one /\ dw_at (er_rec fma x) i = tail64 (x i).
Proof.
  intros Fx X L.
  assert (Le : B (x i) <= B erfcx_scaled_limit).
  { destruct (Rle_dec (B (x i)) (B erfcx_scaled_limit)) as [H | H]; [exact H | exfalso].
    pose proof (proj2 (er_large_iff x i Fx) ltac:(lra)) as T. rewrite L in T. discriminate. }
  pose proof limit_le_897 as Lim.
  assert (Sc : er_scale x i = one) by (unfold er_scale, vselect; rewrite L; reflexivity).
  split; [exact Sc | ].
  assert (Nz : B (x i) <> 0) by lra.
  assert (Hxs : vmul x (er_scale x) i = x i) by (unfold vmul; rewrite Sc; exact (fmul_one _ Fx Nz)).
  pose proof (er_quot_lane fma (vmul x (er_scale x)) i ltac:(rewrite Hxs; exact Fx)
    ltac:(rewrite Hxs; split; lra)) as Q.
  rewrite Hxs in Q. destruct (quotient64 (x i)) as [q ql] eqn:QQ. try rewrite QQ in Q. destruct (dw_inj _ _ _ _ Q) as [Q1 Q2].
  rewrite er_rec_pair. cbv zeta. cbv beta delta [vselect]. rewrite L.
  rewrite vadd_at, vmul_at, er_corr_lane. cbv beta. rewrite L. rewrite Q1, Q2.
  unfold tail64, tail_reconstruct64. rewrite QQ. reflexivity.
Qed.

Lemma er_rec_large fma x i : finite (x i) -> er_large x i = true ->
  er_scale x i = scale600 /\ dw_at (er_rec fma x) i = scaled_quotient64 (x i).
Proof.
  intros Fx L.
  destruct erfcx_scaled_limit_ok as [Fl [_ Lower]].
  pose proof (proj1 (er_large_iff x i Fx) L) as G.
  assert (X : bpow radix2 896 <= B (x i)).
  { apply Rle_trans with (3 * bpow radix2 895); [ | lra].
    replace (bpow radix2 896) with (2 * bpow radix2 895)
      by (change 2 with (bpow radix2 1); rewrite <- bpow_plus; reflexivity).
    pose proof (bpow_gt_0 radix2 895). lra. }
  assert (Sc : er_scale x i = scale600) by (unfold er_scale, vselect; rewrite L; reflexivity).
  split; [exact Sc | ].
  destruct (scale_input_ieee (x i) Fx X) as (Fs & Bs & R1 & R2).
  assert (Hxs : vmul x (er_scale x) i = fmul (x i) scale600) by (unfold vmul; rewrite Sc; reflexivity).
  pose proof (er_quot_lane fma (vmul x (er_scale x)) i ltac:(rewrite Hxs; exact Fs)
    ltac:(rewrite Hxs; split;
      [apply Rle_trans with (bpow radix2 296); [change (bpow radix2 296) with (bpow radix2 296); apply Rle_trans with (bpow radix2 9); [change (bpow radix2 9) with 512; lra | apply bpow_le; lia] | exact R1]
      | apply Rle_trans with (bpow radix2 424); [exact R2 | apply bpow_le; lia]])) as Q.
  rewrite Hxs in Q. destruct (quotient64 (fmul (x i) scale600)) as [q ql] eqn:QQ. try rewrite QQ in Q. destruct (dw_inj _ _ _ _ Q) as [Q1 Q2].
  rewrite er_rec_pair. cbv zeta. cbv beta delta [vselect]. rewrite L, Q1, Q2.
  unfold scaled_quotient64, normalized_quotient64. rewrite QQ. reflexivity.
Qed.
