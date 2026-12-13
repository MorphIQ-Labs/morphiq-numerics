(** The bounded logarithm on SIMD lanes (docs/lanes.md,
    crates/morphiq-numerics/src/ln/lanes.rs): [bounded_positive] and
    [bounded_normal] give each lane [fast_ln_regular64] of its argument, so a
    chunk of the slice engine holds the public entry's word in every lane.
    [bounded_normal_pair] and [bounded_normal_quad] run [bounded_normal]'s
    operations on two and four chunks. *)

From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings RoundingTest LaneModel LaneInt.
Require Import LnReduction Ln1pReduction Ln1pLemmas Ln1pTest LnNormalized LnStageEvaluation
  LnEntry LaneLn LaneLnTop FastLn.
Require ExpFast.
Open Scope R_scope.

(** * The kernels *)

(** [bounded_positive]: the reduction, with its subnormal scaling, the
    reciprocal stage and [s + lo]. *)
Definition lfl_positive (fma : bool) (x : vec) : vec :=
  let '(s, lo, _) := ll_stage fma x in vadd s lo.

(** [reduce_normal]: the same without the subnormal selects. *)
Definition lfl_reduce_normal (x : vec) : vec * vec :=
  let bits := vto_bits x in (ll_y bits, ll_e bits (vsplat ll_off_1024)).

Definition lfl_normal (fma : bool) (x : vec) : vec :=
  let y := fst (lfl_reduce_normal x) in
  let e := snd (lfl_reduce_normal x) in
  let '(s, lo, _) := ll_eval (ll_z fma y) (ll_ln1 y e) (ll_ln0 y e) in vadd s lo.

(** * A positive finite lane *)

Lemma lfl_positive_lane fma x i : finite (x i) -> 0 < B (x i) ->
  lfl_positive fma x i = fast_ln_regular64 (x i).
Proof.
  intros Fx Px.
  pose proof (ll_stage_ok fma x i Fx Px) as S.
  pose proof (reduced_stage_exponent_zero (x i)) as Z0.
  unfold fast_ln_regular64, lfl_positive.
  destruct (LnReduction.reduce (x i)) as [[[e k] h] r].
  destruct Z0 as [E0 _]. rewrite E0, Z.add_0_r.
  destruct (ll_stage fma x) as [[s lo] eps].
  rewrite <- S. reflexivity.
Qed.

Lemma lfl_normal_eq fma x i : ll_tiny x i = false -> lfl_normal fma x i = lfl_positive fma x i.
Proof.
  intros T.
  assert (Y : fst (lfl_reduce_normal x) i = fst (ll_reduce x) i /\
              snd (lfl_reduce_normal x) i = snd (ll_reduce x) i).
  { unfold lfl_reduce_normal, ll_reduce, ll_input, ll_offset, ll_y, ll_u, ll_e, ll_biased, vshare,
      vselect, vto_bits, vsub_u, vand_u, vto_float, vshr_u, vadd_u, vor_u, vsub, usplat, vsplat.
    cbn [fst snd]. unfold ll_u, vsub_u, vadd_u, usplat. rewrite T. split; reflexivity. }
  destruct Y as [Y E].
  unfold lfl_normal, lfl_positive, ll_stage.
  set (yn := fst (lfl_reduce_normal x)) in *. set (en := snd (lfl_reduce_normal x)) in *.
  set (ys := fst (ll_reduce x)) in *. set (es := snd (ll_reduce x)) in *.
  cbv [ll_eval vshare ll_z ll_rs ll_pair ll_index ll_cell ll_hh ll_ln1 ll_ln0 ll_th ll_tl
    vadd vsub vmul vfma vabs vsplat vto_float vto_bits vand_u vshr_u vshl_u vsub_u vor_u usplat
    vgather_pair_first vgather_pair_second].
  destruct fma; rewrite Y, E; reflexivity.
Qed.

(** * The screens *)

Lemma lfl_positive_screen w : flt ll_zero w = true -> flt w ll_inf = true -> finite w /\ 0 < B w.
Proof.
  unfold flt, fcmp64. intros Hz Hi.
  assert (Zi : ll_zero = B754_zero 53 1024 false) by reflexivity.
  assert (Ii : ll_inf = B754_infinity 53 1024 false) by reflexivity.
  destruct w as [s | s | s pl Hpl | s mx ex Hx].
  - rewrite Zi in Hz. destruct s; cbn in Hz; discriminate.
  - rewrite Ii in Hi. rewrite Zi in Hz. destruct s; cbn in Hz, Hi; discriminate.
  - cbn in Hz. discriminate.
  - assert (Fx : finite (B754_finite 53 1024 s mx ex Hx)) by reflexivity.
    split; [exact Fx | ].
    set (w := B754_finite 53 1024 s mx ex Hx) in *.
    destruct ll_zero_ok as [Fz Bz].
    rewrite (Bcompare_correct 53 1024 _ _ Fz Fx) in Hz.
    destruct (Rcompare_spec (B ll_zero) (B w)) as [L | E | G]; [ | discriminate | discriminate ].
    rewrite Bz in L. exact L.
Qed.

Lemma lfl_normal_screen w : fle c_min_pos w = true -> flt w ll_inf = true ->
  finite w /\ 0 < B w /\ flt w c_min_pos = false.
Proof.
  unfold fle, flt, fcmp64. intros Hm Hi.
  destruct c_min_pos_ok as [Fm Bm].
  assert (Fx : finite w).
  { assert (Ii : ll_inf = B754_infinity 53 1024 false) by reflexivity.
    destruct w as [s | s | s pl Hpl | s mx ex Hx]; try reflexivity; exfalso.
    - rewrite Ii in Hi. destruct s; vm_compute in Hm, Hi; discriminate.
    - vm_compute in Hm. discriminate. }
  rewrite (Bcompare_correct 53 1024 _ _ Fm Fx) in Hm.
  assert (Le : B c_min_pos <= B w).
  { destruct (Rcompare_spec (B c_min_pos) (B w)) as [L | E | G]; try discriminate Hm; lra. }
  pose proof (bpow_gt_0 radix2 (-1022)).
  split; [exact Fx | split; [lra | ]].
  rewrite (Bcompare_correct 53 1024 _ _ Fx Fm).
  destruct (Rcompare_spec (B w) (B c_min_pos)) as [L | E | G]; [lra | reflexivity | reflexivity].
Qed.

(** * The public entry on a positive lane *)

Lemma lfl_public_positive x : finite x -> 0 < B x -> fast_ln_public64 x = fast_ln_regular64 x.
Proof.
  intros Fx Px. destruct (lf_finite_screens x Fx) as [Nan Inf].
  assert (Neg : Exp2.flt x ExpFast.c_zero = false)
    by (apply (proj2 (Exp2.flt_false _ _ Fx ExpFast.c_zero_finite)); rewrite ExpFast.c_zero_val; lra).
  assert (Zero : lf_eq x ExpFast.c_zero = false)
    by (apply lf_not_eq; try assumption; [exact ExpFast.c_zero_finite | rewrite ExpFast.c_zero_val; lra]).
  unfold fast_ln_public64. rewrite Nan, Neg, Zero, Inf.
  destruct (lf_eq x c_one) eqn:One; [ | reflexivity].
  pose proof (proj1 (lf_eq_ok x c_one Fx ExpFast.c_one_finite) One) as V.
  rewrite (proj2 Ln1pReduction.c_one_ok) in V.
  assert (X : x = b64_of_bits 4607182418800017408).
  { destruct ll_one_ok as [_ Bo]. unfold ll_one in Bo. apply f64_ext; rewrite V; [rewrite Bo; reflexivity | lra]. }
  rewrite X. symmetry. exact fast_ln_regular_one.
Qed.

(** * A chunk of the slice engine

    A chunk enters the lanes only under a mask that every lane passes;
    otherwise its elements take the scalar entry (a chunk the normal mask
    refuses takes the general path, chunk by chunk). *)

Definition lfl_all (w : nat) (m : vmask) : bool := (mask_bits w m =? Z.ones (Z.of_nat w))%Z.

Definition lfl_general_mask (x : vec) : vmask :=
  vand_m (vlt (vsplat ll_zero) x) (vlt x (vsplat ll_inf)).
Definition lfl_normal_mask (x : vec) : vmask :=
  vand_m (vle (vsplat c_min_pos) x) (vlt x (vsplat ll_inf)).

Definition lfl_general_out (fma : bool) (w : nat) (x : vec) (i : nat) : f64 :=
  if lfl_all w (lfl_general_mask x) then lfl_positive fma x i else fast_ln_public64 (x i).

Definition lfl_normal_out (fma : bool) (w : nat) (x : vec) (i : nat) : f64 :=
  if lfl_all w (lfl_normal_mask x) then lfl_normal fma x i else lfl_general_out fma w x i.

Lemma lfl_all_lane w m i : (i < w)%nat -> lfl_all w m = true -> m i = true.
Proof.
  intros Hi H. apply Z.eqb_eq in H.
  assert (T : Z.testbit (mask_bits w m) (Z.of_nat i) = true).
  { rewrite H. apply Z.ones_spec_low. lia. }
  rewrite mask_bits_test in T. apply andb_true_iff in T. exact (proj2 T).
Qed.

Theorem lfl_general_out_ok fma w x i : (i < w)%nat ->
  lfl_general_out fma w x i = fast_ln_public64 (x i).
Proof.
  intros Hi. unfold lfl_general_out. destruct (lfl_all w (lfl_general_mask x)) eqn:A; [ | reflexivity].
  pose proof (lfl_all_lane w _ i Hi A) as M.
  unfold lfl_general_mask, vand_m, vlt, vsplat in M. apply andb_true_iff in M. destruct M as [Mz Mi].
  destruct (lfl_positive_screen (x i) Mz Mi) as [Fx Px].
  rewrite (lfl_positive_lane fma x i Fx Px). symmetry. exact (lfl_public_positive (x i) Fx Px).
Qed.

Theorem lfl_normal_out_ok fma w x i : (i < w)%nat ->
  lfl_normal_out fma w x i = fast_ln_public64 (x i).
Proof.
  intros Hi. unfold lfl_normal_out. destruct (lfl_all w (lfl_normal_mask x)) eqn:A;
    [ | exact (lfl_general_out_ok fma w x i Hi)].
  pose proof (lfl_all_lane w _ i Hi A) as M.
  unfold lfl_normal_mask, vand_m, vle, vlt, vsplat in M. apply andb_true_iff in M. destruct M as [Mm Mi].
  destruct (lfl_normal_screen (x i) Mm Mi) as [Fx [Px T]].
  rewrite (lfl_normal_eq fma x i T), (lfl_positive_lane fma x i Fx Px).
  symmetry. exact (lfl_public_positive (x i) Fx Px).
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem fast_ln_slice_ok fma pad plan xs :
  LaneDriver.drive (fast_ln_public64) pad
    (fun w x => lfl_general_out fma w x) plan xs
  = List.map (fast_ln_public64) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply lfl_general_out_ok, H.
Qed.

Theorem fast_ln_normal_slice_ok fma pad plan xs :
  LaneDriver.drive (fast_ln_public64) pad
    (fun w x => lfl_normal_out fma w x) plan xs
  = List.map (fast_ln_public64) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply lfl_normal_out_ok, H.
Qed.
