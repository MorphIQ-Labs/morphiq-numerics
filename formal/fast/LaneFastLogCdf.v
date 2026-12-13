(** The bounded log-cdf on SIMD lanes (docs/lanes.md,
    crates/morphiq-numerics/src/fast/lanes.rs, [LogCdf], and erfcx/bounded.rs,
    [lanes]): every lane of a chunk holds [fast_logcdf_entry64] of its
    argument, the scalar entry's word. *)

From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul
  Encodings RoundingTest LaneModel LaneInt.
Require Import NormalComparisons NormalFastDispatch NormalPublicModel NormalConstants ErfcxDecision ErfcxPublicModel
  ErfcxTableReduction ErfcxTableEntry FastExp FastNormalArgument FastNormal FastErfcx FastErfcxEvaluation FastLn FastLogCdf
  LaneFastExp LaneFastLn LaneFastCdf.
Open Scope R_scope.

(* The proofs never evaluate the float operations. *)
Local Opaque fadd fsub fmul fdiv.

(** * The model *)

(** [erfcx::bounded::lanes]: each lane reduces its argument with the scalar
    [t_reduce] and gathers its row; every later operation is on lanes. *)
Definition llc_row (x : vec) (i : nat) : nat :=
  let '(n, _, _, _) := table_reduce64 (x i) in Z.to_nat n.
Definition llc_h (x : vec) : vec := fun i => let '(_, _, h, _) := table_reduce64 (x i) in h.

Definition llc_table (x : vec) : vec :=
  let a := fun j => (fun i => coef (llc_row x i) j) : vec in
  let h := llc_h x in
  let h2 := vmul h h in
  let p0 := vadd (a 0%nat) (vmul h (a 2%nat)) in
  let p1 := vadd (a 4%nat) (vmul h (a 6%nat)) in
  let p2 := vadd (a 7%nat) (vmul h (a 8%nat)) in
  let p3 := vadd (a 9%nat) (vmul h (a 10%nat)) in
  let p4 := vadd (a 11%nat) (vmul h (a 12%nat)) in
  vadd p0 (vmul h2 (vadd p1 (vmul h2 (vadd p2 (vmul h2 (vadd p3 (vmul h2 p4))))))).

Lemma llc_table_lane x i : llc_table x i = fast_erfcx_table64 (x i).
Proof.
  unfold llc_table, fast_erfcx_table64, llc_h, llc_row, vadd, vmul. cbv zeta.
  destruct (table_reduce64 (x i)) as [[[n c] h] e]. reflexivity.
Qed.

Definition llc_negative (x : vec) : vmask := vlt x (vsplat normal_zero).
Definition llc_active (x : vec) : vmask :=
  let a := vabs x in
  let in_negative := vmask_and (llc_negative x) (vle a (vsplat fast_logcdf_limit)) in
  let in_positive := vmask_and (vmask_not (llc_negative x)) (vle a (vsplat lfc_8)) in
  vmask_and (vle (vsplat lfc_min) a) (fun i => (in_negative i || in_positive i)%bool).

(** The accelerated lanes of [LogCdf::lanes]. *)
Definition llc_value (fma : bool) (x : vec) : vec :=
  let a := vabs x in
  let negative := llc_negative x in
  let active := llc_active x in
  let safe := vselect active a (vsplat (erfcx_pow2 0)) in
  let t := vmul (vmul (vsplat erfcx_negative_half) safe) safe in
  let scaled := vmul safe (vsplat normal_inv_sqrt2_hi) in
  let f := llc_table scaled in
  let positive := vmask_and active (vmask_not negative) in
  let exp_arg := vselect positive t (vsplat erfcx_negative_half) in
  let q := vmul (vmul (vsplat (erfcx_pow2 (-1))) (lfe_cubic exp_arg)) f in
  let w := vsub (vsplat (erfcx_pow2 0)) q in
  let g := lfl_positive fma (vselect negative f w) in
  let neg_value := vsub (vadd t g) (vsplat normal_ln2_hi) in
  let pos_value := vmul g (vfdiv q (vsub (vsplat (erfcx_pow2 0)) w)) in
  vselect negative neg_value pos_value.

Definition llc_out (fma : bool) (w : nat) (x : vec) (i : nat) : f64 :=
  let active := llc_active x in
  let out := if lfc_any w active then llc_value fma x else vsplat normal_zero in
  if lfc_all w active then out i
  else if active i then out i else normal_entry64 NormalLogCdf (x i).

(** * The screen *)

Lemma llc_screen x i : fast_logcdf_screen64 (x i) = llc_active x i.
Proof.
  unfold fast_logcdf_screen64, llc_active, llc_negative, vmask_and, vmask_not, vlt, vle, vabs, vsplat.
  change (normal_le (erfcx_pow2 (-33)) (b64_abs (x i))) with (fle lfc_min (b64_abs (x i))).
  change (normal_lt (x i) normal_zero) with (flt (x i) normal_zero).
  change (normal_le (b64_abs (x i)) fast_logcdf_limit) with (fle (b64_abs (x i)) fast_logcdf_limit).
  change (normal_le (b64_abs (x i)) (erfcx_pow2 3)) with (fle (b64_abs (x i)) lfc_8).
  destruct (flt (x i) normal_zero); cbn [negb andb orb]; rewrite ?orb_false_r; reflexivity.
Qed.

Lemma llc_active_facts x i : llc_active x i = true ->
  finite (b64_abs (x i)) /\ bpow radix2 (-33) <= B (b64_abs (x i)) /\
  B (b64_abs (x i)) <= (if llc_negative x i then 45/2 else 8).
Proof.
  intros A. rewrite <- llc_screen in A. unfold fast_logcdf_screen64 in A.
  change (normal_lt (x i) normal_zero) with (llc_negative x i) in A.
  apply andb_true_iff in A. destruct A as [L H].
  destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [F1 V1].
  destruct (erfcx_pow2_ok 3 ltac:(lia)) as [F8 V8]. change (bpow radix2 3) with 8 in V8.
  destruct fast_logcdf_limit_ok as [Fm Vm].
  destruct (llc_negative x i).
  - destruct (lfc_between _ _ _ F1 Fm L H) as [F R]. rewrite V1, Vm in R. split; [exact F | exact R].
  - destruct (lfc_between _ _ _ F1 F8 L H) as [F R]. rewrite V1, V8 in R. split; [exact F | exact R].
Qed.

(** * An accelerated lane *)

Lemma llc_value_lane fma x i : llc_active x i = true ->
  llc_value fma x i =
  (if llc_negative x i then fast_logcdf_negative64 (b64_abs (x i))
   else fast_logcdf_positive64 (b64_abs (x i))).
Proof.
  intros A. destruct (llc_active_facts x i A) as [Fa [Lo Hi]].
  set (safe := vselect (llc_active x) (vabs x) (vsplat (erfcx_pow2 0))).
  assert (S : safe i = b64_abs (x i)) by (unfold safe, vselect; rewrite A; reflexivity).
  set (f := llc_table (vmul safe (vsplat normal_inv_sqrt2_hi))).
  assert (Fv : f i = fast_erfcx_table64 (fast_normal_argument64 (b64_abs (x i)))).
  { unfold f. rewrite llc_table_lane. unfold vmul, vsplat. rewrite S. reflexivity. }
  unfold llc_value. cbv zeta. fold safe. fold f.
  set (positive := vmask_and (llc_active x) (vmask_not (llc_negative x))).
  assert (P : positive i = negb (llc_negative x i)) by (unfold positive, vmask_and, vmask_not; rewrite A; reflexivity).
  set (t := vmul (vmul (vsplat erfcx_negative_half) safe) safe).
  assert (Tv : t i = fast_normal_exponent64 (b64_abs (x i))) by (unfold t, vmul, vsplat; rewrite S; reflexivity).
  set (exp_arg := vselect positive t (vsplat erfcx_negative_half)).
  set (q := vmul (vmul (vsplat (erfcx_pow2 (-1))) (lfe_cubic exp_arg)) f).
  set (w := vsub (vsplat (erfcx_pow2 0)) q).
  set (arg := vselect (llc_negative x) f w).
  destruct (llc_negative x i) eqn:N.
  - (* negative: the logarithm of the table value *)
    destruct (fast_logcdf_argument_ok (b64_abs (x i)) Fa ltac:(lra)) as [Fz [Z _]].
    assert (Zpos : 0 < B (fast_normal_argument64 (b64_abs (x i)))).
    { pose proof (bpow_gt_0 radix2 (-34)). lra. }
    destruct (fast_erfcx_table_ok _ Fz ltac:(lra)) as [Ff _].
    destruct (fast_logcdf_table_range _ Fz ltac:(lra)) as [Fr _].
    assert (Av : arg i = f i) by (unfold arg, vselect; rewrite N; reflexivity).
    assert (G : lfl_positive fma arg i = fast_ln_regular64 (f i)).
    { assert (Fa1 : finite (arg i)) by (rewrite Av, Fv; exact Ff).
      assert (Pa : 0 < B (arg i)).
      { rewrite Av, Fv. pose proof (bpow_gt_0 radix2 (-9)). lra. }
      rewrite (lfl_positive_lane fma arg i Fa1 Pa), Av. reflexivity. }
    unfold vselect at 1. rewrite N. unfold fast_logcdf_negative64. cbv zeta.
    unfold vsub at 1, vadd at 1, vsplat at 1. rewrite G, Fv, Tv. reflexivity.
  - (* positive: the corrected logarithm of the complement *)
    destruct (fast_logcdf_lower_relative (b64_abs (x i)) Fa ltac:(lra)) as [Fq [Qr _]].
    assert (E : exp_arg i = fast_normal_exponent64 (b64_abs (x i))).
    { unfold exp_arg, vselect. rewrite P. exact Tv. }
    assert (Qv : q i = fast_normal_lower64 (b64_abs (x i))).
    { unfold q, fast_normal_lower64. cbv zeta. unfold vmul, vsplat. rewrite lfe_cubic_lane, E, Fv. reflexivity. }
    assert (Wv : w i = fsub (erfcx_pow2 0) (fast_normal_lower64 (b64_abs (x i)))).
    { unfold w, vsub, vsplat. rewrite Qv. reflexivity. }
    destruct (erfcx_pow2_ok 0 ltac:(lia)) as [Fone One]. change (bpow radix2 0) with 1 in One.
    set (qh := fast_normal_lower64 (b64_abs (x i))) in *.
    pose proof (bpow_gt_0 radix2 (-52)) as P52.
    assert (Wbound : bnd 1 0 (B (erfcx_pow2 0) - B qh)).
    { rewrite One. unfold bnd. rewrite Rmult_1_l. change (bpow radix2 0) with 1. apply Rabs_le. lra. }
    destruct (fsub_bnd 1 0 (erfcx_pow2 0) qh Fone Fq ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Wbound)
      as [Fw [W _]].
    assert (Wpos : 0 < B (fsub (erfcx_pow2 0) qh)).
    { rewrite W, One. apply Rlt_le_trans with (/4); [lra | ].
      change (/4) with (bpow radix2 (-2)). apply round_ge_generic;
        [apply FLT_exp_valid; exact eq_refl | apply valid_rnd_N | | ].
      - apply generic_format_bpow. unfold FLT_exp, emin, prec; lia.
      - change (bpow radix2 (-2)) with (/4). lra. }
    assert (Av : arg i = w i) by (unfold arg, vselect; rewrite N; reflexivity).
    assert (G : lfl_positive fma arg i = fast_ln_regular64 (fsub (erfcx_pow2 0) qh)).
    { assert (E1 : arg i = fsub (erfcx_pow2 0) qh) by (rewrite Av; exact Wv).
      assert (Fa1 : finite (arg i)) by (rewrite E1; exact Fw).
      assert (Pa : 0 < B (arg i)) by (rewrite E1; exact Wpos).
      rewrite (lfl_positive_lane fma arg i Fa1 Pa), E1. reflexivity. }
    unfold vselect at 1. rewrite N. unfold fast_logcdf_positive64. cbv zeta. fold qh.
    unfold vmul at 1, vfdiv, vsub at 1, vsplat at 1. rewrite G, Qv, Wv. reflexivity.
Qed.

(** * The kernel *)

Theorem llc_out_ok fma w x i : (i < w)%nat -> llc_out fma w x i = fast_logcdf_entry64 (x i).
Proof.
  intros Hi. unfold llc_out. cbv zeta.
  assert (V : llc_active x i = true ->
    (if lfc_any w (llc_active x) then llc_value fma x else vsplat normal_zero) i = fast_logcdf_entry64 (x i)).
  { intros A. rewrite (lfc_any_lane w _ i Hi A), (llc_value_lane fma x i A).
    unfold fast_logcdf_entry64. rewrite llc_screen, A. reflexivity. }
  destruct (lfc_all w (llc_active x)) eqn:All; [exact (V (lfc_all_lane w _ i Hi All)) | ].
  destruct (llc_active x i) eqn:A; [exact (V eq_refl) | ].
  unfold fast_logcdf_entry64. rewrite llc_screen, A. reflexivity.
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem fast_log_cdf_slice_ok fma pad plan xs :
  LaneDriver.drive (fast_logcdf_entry64) pad
    (fun w x => llc_out fma w x) plan xs
  = List.map (fast_logcdf_entry64) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply llc_out_ok, H.
Qed.
