(** [ln]'s lane kernel (docs/lanes.md, section 5): the reduction, the table
    gather, the reciprocal stage and its interval test, on every lane of a
    chunk, as [crates/morphiq-numerics/src/ln/lanes.rs] writes them. The
    statements below say that on every lane the stage returns the words the
    scalar [ln_parts] returns for the lane's own argument, and that the lane
    is decided exactly when the scalar [ln_stage] decides it. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings Grid LaneModel LaneInt.
Require Import Ln1pCheck Ln1pTables Ln1pReduction Ln1pStageH Ln1pStageB Ln1pLemmas
 LnNormalized LnExactFma LnStageEvaluation LnStage Ln1pTest.
Require LnReduction.
From Q Require Q128Mul.
Open Scope Z_scope.

(** * The model *)

Definition ll_off_1024 : f64 := b64_of_bits 4841369599423284224.
Definition ll_off_1078 : f64 := b64_of_bits 4841369599423284278.
Definition ll_two52_bits : Z := 4841369599423283200.
Definition ll_not_fraction : Z := 18442240474082181120.
Definition ll_not_1023 : Z := 18446744073709550592.

(** [reduce]: the subnormal scaling, then [normalized_bits]. *)
Definition ll_tiny (x : vec) : vmask := vlt x (vsplat LnReduction.c_min_pos).
Definition ll_input (x : vec) : vec := vselect (ll_tiny x) (vmul x (vsplat LnReduction.c_two_54)) x.
Definition ll_offset (x : vec) : vec := vselect (ll_tiny x) (vsplat ll_off_1078) (vsplat ll_off_1024).
Definition ll_u (bits : words) : words := vsub_u bits (usplat st_off).
Definition ll_y (bits : words) : vec :=
  vto_float (vsub_u bits (vand_u (ll_u bits) (usplat ll_not_fraction))).
Definition ll_biased (bits : words) : words := vshr_u (vadd_u (ll_u bits) (usplat (1024 * 2 ^ 52))) 52.
Definition ll_e (bits : words) (offset : vec) : vec :=
  vsub (vto_float (vor_u (ll_biased bits) (usplat ll_two52_bits))) offset.
Definition ll_reduce (x : vec) : vec * vec :=
  let bits := vshare (vto_bits (ll_input x)) in
  (vshare (ll_y bits), vshare (ll_e bits (ll_offset x))).

(** [reduce_normal]: the same without the subnormal selects. *)
Definition ll_reduce_normal (x : vec) : vec * vec :=
  let bits := vto_bits x in (ll_y bits, ll_e bits (vsplat ll_off_1024)).

(** The packed table: word [2i] is [TH[i] | R[i]'s ten fraction bits], word
    [2i+1] is [TL[i]]. *)
Definition ll_packed (j : Z) : Z :=
  let i := Z.to_nat (j / 2) in
  if Z.even j
  then Z.lor (fst (nth i st_t_bits (0, 0))) (Z.land (Z.shiftr (nth i st_r_bits 0) 43) 1023)
  else snd (nth i st_t_bits (0, 0)).

(** [stage_fields::<_, true>] with [fma] saying whether the backend fuses. *)
Section Stage.
Variable fma : bool.

Definition ll_cell (y : vec) : words := vsub_u (vto_bits y) (usplat st_off).
Definition ll_index (y : vec) : words := vshl_u (vand_u (vshr_u (ll_cell y) 43) (usplat 511)) 1.
Definition ll_pair (y : vec) : words := vgather_pair_first ll_packed 1024 (ll_index y).
Definition ll_rs (y : vec) : vec :=
  vto_float (vor_u (vshl_u (vand_u (ll_pair y) (usplat 1023)) 43) (usplat (1022 * 2 ^ 52))).
Definition ll_th (y : vec) : vec := vto_float (vand_u (ll_pair y) (usplat ll_not_1023)).
Definition ll_tl (y : vec) : vec := vto_float (vgather_pair_second ll_packed 1024 (ll_index y)).
Definition ll_hh (y : vec) : vec := vto_float (vand_u (vto_bits y) (usplat ll_not_1023)).
Definition ll_z (y : vec) : vec :=
  if fma then vfma y (ll_rs y) (vsplat (b64_of_bits 13830554455654793216))
  else
    let hl := vsub y (ll_hh y) in
    vadd (vsub (vmul (ll_hh y) (ll_rs y)) (vsplat LnReduction.c_one)) (vmul hl (ll_rs y)).

Definition ll_ln1 (y e : vec) : vec := vadd (vmul e (vsplat st_l1)) (ll_th y).
Definition ll_ln0 (y e : vec) : vec := vadd (vmul e (vsplat st_l0)) (ll_tl y).

(** [evaluate_stage]: [(s, lo, eps)]. *)
Definition ll_eval (z ln1 ln0 : vec) : vec * vec * vec :=
  let z2 := vshare (vmul z z) in
  let t0 := vshare (vsub (vmul z (vsplat (st_hc 0))) (vsplat c_half)) in
  let t1 := vshare (vadd (vmul z (vsplat (st_hc 2))) (vsplat (st_hc 1))) in
  let a1 := vshare (vadd (vmul z2 (vsplat (st_hc 3))) t1) in
  let p := vshare (vadd (vmul z2 a1) t0) in
  let q := vshare (vmul z2 p) in
  let s := vshare (vadd ln1 z) in
  let e1 := vshare (vsub z (vsub s ln1)) in
  let pre := vshare (vadd e1 ln0) in
  let lo := vshare (vadd pre q) in
  let eps := vadd (vmul z2 (vsplat c_kh)) (vadd (vmul (vabs s) (vsplat c_k2h)) (vsplat c_ah)) in
  (s, lo, eps).

Definition ll_stage (x : vec) : vec * vec * vec :=
  let y := fst (ll_reduce x) in
  let e := snd (ll_reduce x) in
  ll_eval (vshare (ll_z y)) (vshare (ll_ln1 y e)) (vshare (ll_ln0 y e)).
(** [normal_parts] omits subnormal scaling, retaining the unrounded words. *)
Definition ll_normal_parts (x : vec) : vec * vec * vec :=
  let y := fst (ll_reduce_normal x) in
  let e := snd (ll_reduce_normal x) in
  ll_eval (ll_z y) (ll_ln1 y e) (ll_ln0 y e).
End Stage.

(** [finish]: the lower and upper bounds and the lanes where they are equal. *)
Definition ll_lb (s lo eps : vec) : vec := vadd s (vsub lo eps).
Definition ll_ub (s lo eps : vec) : vec := vadd s (vadd lo eps).
Definition ll_decided (s lo eps : vec) : vmask :=
  vand_m (vle (ll_lb s lo eps) (ll_ub s lo eps)) (vle (ll_ub s lo eps) (ll_lb s lo eps)).

(** * Integer facts about the encodings *)

Lemma bits_high u m n : 0 <= u < 2 ^ m -> m <= n -> Z.testbit u n = false.
Proof.
  intros [H0 H1] Hn. destruct (Z.eq_dec u 0) as [-> | Nz]; [apply Z.bits_0 | ].
  assert (Hm : 0 <= m) by (destruct (Z.lt_ge_cases m 0) as [N | N]; [rewrite (Z.pow_neg_r 2 m N) in H1; lia | exact N]).
  apply Z.bits_above_log2; [lia | ]. apply (proj1 (Z.log2_lt_pow2 u n ltac:(lia))).
  apply Z.lt_le_trans with (2 ^ m); [exact H1 | apply Z.pow_le_mono_r; lia].
Qed.

(** Masking an encoding with [2^m − 2^k] clears its low [k] bits. *)
Lemma land_high u k m : 0 <= k -> k <= m -> 0 <= u < 2 ^ m ->
  Z.land u (2 ^ m - 2 ^ k) = (u / 2 ^ k) * 2 ^ k.
Proof.
  intros Hk Hm Hu.
  assert (Mask : 2 ^ m - 2 ^ k = Z.shiftl (Z.ones (m - k)) k).
  { rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.ones_equiv.
    assert (P : 2 ^ m = 2 ^ (m - k) * 2 ^ k) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    rewrite P. unfold Z.pred. ring. }
  rewrite <- (Z.shiftr_div_pow2 u k Hk), <- (Z.shiftl_mul_pow2 _ k Hk).
  apply Z.bits_inj'. intros n Hn. rewrite Mask, Z.land_spec.
  destruct (Z.lt_ge_cases n k) as [L | G].
  - rewrite !Z.shiftl_spec_low by lia. apply Bool.andb_false_r.
  - rewrite !Z.shiftl_spec by lia. rewrite Z.shiftr_spec by lia.
    replace (n - k + k) with n by ring.
    rewrite Z.testbit_ones_nonneg by lia.
    destruct (Z.ltb_spec (n - k) (m - k)) as [Lt | Ge].
    + apply Bool.andb_true_r.
    + rewrite (bits_high u m n Hu) by lia. reflexivity.
Qed.

Lemma ll_not_fraction_eq : ll_not_fraction = 2 ^ 64 - 2 ^ 52.
Proof. reflexivity. Qed.
Lemma ll_not_1023_eq : ll_not_1023 = 2 ^ 64 - 2 ^ 10.
Proof. reflexivity. Qed.

(** * The exponent word *)

Lemma ll_magic f : 0 <= f < 2 ^ 52 ->
  finite (b64_of_bits (Z.lor f ll_two52_bits)) /\
  B (b64_of_bits (Z.lor f ll_two52_bits)) = IZR (f + 2 ^ 52).
Proof.
  intros H.
  assert (E : ll_two52_bits = Z.shiftl 1075 52) by reflexivity. rewrite E, Z.lor_comm.
  destruct (LnReduction.build 1075 f ltac:(lia) H) as [F V]. split; [exact F | ].
  rewrite V. change (1075 - 1075) with 0. change (bpow radix2 0) with 1%R. apply Rmult_1_r.
Qed.

Lemma ll_off_ok k off : (k = 1024 /\ off = ll_off_1024 \/ k = 1078 /\ off = ll_off_1078) ->
  finite off /\ B off = IZR (k + 2 ^ 52).
Proof.
  intros [[-> ->] | [-> ->]].
  - assert (E : ll_off_1024 = b64_of_bits (Z.lor 1024 ll_two52_bits)) by reflexivity.
    rewrite E. exact (ll_magic 1024 ltac:(lia)).
  - assert (E : ll_off_1078 = b64_of_bits (Z.lor 1078 ll_two52_bits)) by reflexivity.
    rewrite E. exact (ll_magic 1078 ltac:(lia)).
Qed.

(** [E] as the exponent lane computes it: the biased word, embedded below
    [2^52], less the offset. *)
Lemma ll_e_ok c k off : 0 <= c < 4096 -> (k = 1024 /\ off = ll_off_1024 \/ k = 1078 /\ off = ll_off_1078) ->
  fsub (b64_of_bits (Z.lor c ll_two52_bits)) off = of_int (c - k).
Proof.
  intros Hc Hk.
  destruct (ll_magic c ltac:(lia)) as [Fa Va].
  destruct (ll_off_ok k off Hk) as [Fo Vo].
  assert (Kr : k = 1024 \/ k = 1078) by (destruct Hk as [[K _] | [K _]]; [left | right]; exact K).
  assert (Rng : (Z.abs (c - k) < 2 ^ 53)%Z) by (destruct Kr; subst; lia).
  destruct (of_int_ok (c - k) Rng) as [Fi Vi].
  destruct (fsub_ok 4096 0 (b64_of_bits (Z.lor c ll_two52_bits)) off Fa Fo ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Fs Vs].
  { unfold bnd. rewrite Va, Vo. rewrite <- minus_IZR. change (bpow radix2 0) with 1%R. rewrite Rmult_1_r.
    change (IZR 4096) with 4096%R. apply Rabs_le. split;
    [apply Rle_trans with (IZR (-4096)); [change (IZR (-4096)) with (-4096)%R; lra | apply IZR_le; destruct Kr; subst; lia]
    | apply Rle_trans with (IZR 4096); [apply IZR_le; destruct Kr; subst; lia | lra]]. }
  assert (Vz : B (fsub (b64_of_bits (Z.lor c ll_two52_bits)) off) = IZR (c - k)).
  { rewrite Vs, Va, Vo, <- minus_IZR.
    replace (c + 2 ^ 52 - (k + 2 ^ 52)) with (c - k) by ring.
    apply round_generic; [typeclasses eauto | ].
    apply generic_format_FLT. exists (Float radix2 (c - k) 0); [unfold F2R; simpl; ring | simpl; lia | simpl; unfold emin; lia]. }
  destruct (Z.eq_dec (c - k) 0) as [Z0 | NZ].
  - destruct Hk as [[-> ->] | [-> ->]]; [assert (c = 1024) by lia | assert (c = 1078) by lia]; subst c;
      vm_compute; reflexivity.
  - apply f64_ext; [rewrite Vz, Vi; reflexivity | rewrite Vz; apply not_0_IZR; exact NZ].
Qed.

(** * The reduction of a positive normal word *)

Lemma ll_core v s off k : finite v -> (bpow radix2 (-1022) <= B v)%R ->
  (s = 0 /\ k = 1024 /\ off = ll_off_1024 \/ s = 54 /\ k = 1078 /\ off = ll_off_1078) ->
  let bits := bits_of_b64 v in
  let fraction := Z.land bits (2 ^ 52 - 1) in
  let i := Z.to_nat (Z.shiftr fraction 45) in
  let '(y, e) :=
    if (i <? 53)%nat then (b64_of_bits (Z.lor (Z.shiftl 1023 52) fraction), (Z.shiftr bits 52 - 1023 - s)%Z)
    else (b64_of_bits (Z.lor (Z.shiftl 1022 52) fraction), (Z.shiftr bits 52 - 1022 - s)%Z) in
  b64_of_bits ((bits - Z.land ((bits - st_off) mod two64) ll_not_fraction) mod two64) = y /\
  fsub (b64_of_bits (Z.lor (Z.shiftr (((bits - st_off) mod two64 + 1024 * 2 ^ 52) mod two64) 52) ll_two52_bits))
    off = of_int e.
Proof.
  intros Fv Hv Cs. cbv zeta.
  destruct (pos_normal v Fv Hv) as [mx [ex [Hx [_ [Mx [Ex [_ [_ [_ Bits]]]]]]]]].
  set (biased := (ex + 1075)%Z). set (f := (Zpos mx - 2 ^ 52)%Z).
  assert (Hb : 1 <= biased <= 2046) by (unfold biased; lia).
  assert (Hf : 0 <= f < 2 ^ 52) by (unfold f; lia).
  assert (BitsE : bits_of_b64 v = biased * 2 ^ 52 + f) by (rewrite Bits, join_eq; reflexivity).
  rewrite BitsE.
  assert (Sh : Z.shiftr (biased * 2 ^ 52 + f) 52 = biased).
  { rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. ring. }
  assert (La : Z.land (biased * 2 ^ 52 + f) (2 ^ 52 - 1) = f).
  { change (2 ^ 52 - 1) with (Z.ones 52). rewrite Z.land_ones by lia.
    rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small. lia. }
  rewrite Sh, La.
  destruct (fused_normalization biased f Hb Hf) as [Y E]. cbv zeta in Y, E.
  unfold rd_u in Y, E.
  assert (U : 0 <= (biased * 2 ^ 52 + f - st_off) mod two64 < 2 ^ 64)
    by (unfold two64; apply Z.mod_pos_bound; lia).
  rewrite ll_not_fraction_eq, (land_high _ 52 64 ltac:(lia) ltac:(lia) U).
  unfold two64 in *.
  rewrite Z.shiftr_div_pow2 by lia.
  assert (Iq : (Z.to_nat (f / 2 ^ 45) <? 53)%nat = (f / 2 ^ 45 <? 53)%Z).
  { destruct (Z.ltb_spec (f / 2 ^ 45) 53);
      [apply Nat.ltb_lt | apply Nat.ltb_ge];
      pose proof (Z.div_pos f (2 ^ 45) ltac:(lia) ltac:(lia)); lia. }
  rewrite Iq.
  unfold normalized_exponent in E. unfold normalized_bits in Y.
  assert (Cb : 0 <= ((biased * 2 ^ 52 + f - st_off) mod 2 ^ 64 + 1024 * 2 ^ 52) mod 2 ^ 64 / 2 ^ 52 < 4096).
  { split; [apply Z.div_pos; [apply Z.mod_pos_bound; lia | lia] | ].
    apply Z.div_lt_upper_bound; [lia | ]. pose proof (Z.mod_pos_bound ((biased * 2 ^ 52 + f - st_off) mod 2 ^ 64 + 1024 * 2 ^ 52) (2 ^ 64) ltac:(lia)). lia. }
  destruct (Z.ltb (f / 2 ^ 45) 53) eqn:Q; cbv beta iota; split.
  - rewrite Z.lor_comm, Q128Mul.lor_disjoint_low by lia. rewrite Y. f_equal. ring.
  - rewrite Z.shiftr_div_pow2 by lia.
    destruct Cs as [(S0 & K0 & O0) | (S0 & K0 & O0)]; subst s k off.
    + rewrite (ll_e_ok _ 1024 _ Cb (or_introl (conj eq_refl eq_refl))). f_equal. lia.
    + rewrite (ll_e_ok _ 1078 _ Cb (or_intror (conj eq_refl eq_refl))). f_equal. lia.
  - rewrite Z.lor_comm, Q128Mul.lor_disjoint_low by lia. rewrite Y. f_equal. ring.
  - rewrite Z.shiftr_div_pow2 by lia.
    destruct Cs as [(S0 & K0 & O0) | (S0 & K0 & O0)]; subst s k off.
    + rewrite (ll_e_ok _ 1024 _ Cb (or_introl (conj eq_refl eq_refl))). f_equal. lia.
    + rewrite (ll_e_ok _ 1078 _ Cb (or_intror (conj eq_refl eq_refl))). f_equal. lia.
Qed.

(** A subnormal argument scaled by [2^54] is a positive normal, exactly. *)
Lemma scaled_normal x : finite x -> (0 < B x)%R ->
  Bcompare 53 1024 x LnReduction.c_min_pos = Some Lt ->
  finite (fmul x LnReduction.c_two_54) /\
  (bpow radix2 (-1022) <= B (fmul x LnReduction.c_two_54))%R.
Proof.
  intros Fx Px L0.
  destruct LnReduction.c_min_pos_ok as [Fm Bm]. destruct LnReduction.c_two_54_ok as [F54 B54].
  rewrite (Bcompare_correct 53 1024 x LnReduction.c_min_pos Fx Fm), Bm in L0.
  assert (L : (B x < bpow radix2 (-1022))%R).
  { destruct (Rcompare_spec (B x) (bpow radix2 (-1022))) as [L | E | G]; [exact L | discriminate | discriminate]. }
  assert (Gx : on_grid (-1074) (B x)).
  { apply (grid_le (cexp radix2 (FLT_exp emin prec) (B x))).
    - unfold cexp, FLT_exp, emin. lia.
    - apply grid_fmt. apply B_fmt. }
  destruct Gx as [m Hm].
  pose proof (bpow_gt_0 radix2 (-1074)) as P1074.
  assert (M1 : (1 <= m)%Z).
  { cut (0 < m)%Z; [lia | ]. apply lt_IZR. apply Rmult_lt_reg_r with (bpow radix2 (-1074)); [exact P1074 | ].
    rewrite <- Hm, Rmult_0_l. exact Px. }
  assert (M2 : (m < 2 ^ 52)%Z).
  { apply lt_IZR. apply Rmult_lt_reg_r with (bpow radix2 (-1074)); [exact P1074 | ].
    rewrite <- Hm. change (IZR (2 ^ 52)) with (bpow radix2 52). rewrite <- bpow_plus. exact L. }
  assert (Fmt : generic_format radix2 (FLT_exp (-1074) 53) (B x * B LnReduction.c_two_54)).
  { rewrite B54, Hm, Rmult_assoc, <- bpow_plus. apply generic_format_FLT.
    exists (Float radix2 m (-1074 + 54)); [reflexivity | simpl; lia | simpl; lia]. }
  assert (Ov : (Rabs (B x * B LnReduction.c_two_54) < bpow radix2 1024)%R).
  { rewrite B54, Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 54); nra).
    apply Rlt_trans with (bpow radix2 (-1022) * bpow radix2 54)%R; [apply Rmult_lt_compat_r; [apply bpow_gt_0 | exact L] | ].
    rewrite <- bpow_plus. apply bpow_lt. lia. }
  destruct (RoundingTest.fmul_exact x LnReduction.c_two_54 Fx F54 Fmt Ov) as [Fv Bv].
  split; [exact Fv | ].
  rewrite Bv, B54, Hm, Rmult_assoc, <- bpow_plus.
  apply Rle_trans with (1%R * bpow radix2 (-1074 + 54))%R.
  - rewrite Rmult_1_l. apply bpow_le. lia.
  - apply Rmult_le_compat_r; [apply bpow_ge_0 | apply IZR_le; exact M1].
Qed.

Lemma unscaled_normal x : finite x ->
  Bcompare 53 1024 x LnReduction.c_min_pos <> Some Lt ->
  (bpow radix2 (-1022) <= B x)%R.
Proof.
  intros Fx N. destruct LnReduction.c_min_pos_ok as [Fm Bm].
  rewrite (Bcompare_correct 53 1024 x LnReduction.c_min_pos Fx Fm), Bm in N.
  destruct (Rcompare_spec (B x) (bpow radix2 (-1022))) as [L | E | G]; [exfalso; apply N; reflexivity | lra | lra].
Qed.

Lemma ll_reduce_ok (x : vec) i : finite (x i) -> (0 < B (x i))%R ->
  let '(e, _, y, _) := LnReduction.reduce (x i) in
  fst (ll_reduce x) i = y /\ snd (ll_reduce x) i = of_int e.
Proof.
  intros Fx Px.
  unfold LnReduction.reduce, ll_reduce, ll_input, ll_offset, ll_tiny, ll_e, ll_y, ll_u, ll_biased,
    vselect, vlt, flt, fcmp64, vsplat, vmul, vto_bits, vto_float, vsub_u, vand_u, vshr_u, vadd_u, vor_u,
    usplat, vsub, vshare. cbn [fst snd]. unfold ll_u, vsub_u, usplat, vadd_u. cbv beta.
  destruct (Bcompare 53 1024 (x i) LnReduction.c_min_pos) as [[ | | ] | ] eqn:Cmp.
  - pose proof (unscaled_normal (x i) Fx ltac:(rewrite Cmp; intro H; discriminate H)) as Hv.
    pose proof (ll_core (x i) 0 ll_off_1024 1024 Fx Hv (or_introl (conj eq_refl (conj eq_refl eq_refl)))) as C.
    cbv beta iota zeta in C |- *. revert C.
    match goal with |- context [if ?c then ?a else ?b] => destruct (if c then a else b) as [y e] end.
    intros C. exact C.
  - destruct (scaled_normal (x i) Fx Px Cmp) as [Fv Hv].
    pose proof (ll_core _ 54 ll_off_1078 1078 Fv Hv (or_intror (conj eq_refl (conj eq_refl eq_refl)))) as C.
    cbv beta iota zeta in C |- *. revert C.
    match goal with |- context [if ?c then ?a else ?b] => destruct (if c then a else b) as [y e] end.
    intros C. exact C.
  - pose proof (unscaled_normal (x i) Fx ltac:(rewrite Cmp; intro H; discriminate H)) as Hv.
    pose proof (ll_core (x i) 0 ll_off_1024 1024 Fx Hv (or_introl (conj eq_refl (conj eq_refl eq_refl)))) as C.
    cbv beta iota zeta in C |- *. revert C.
    match goal with |- context [if ?c then ?a else ?b] => destruct (if c then a else b) as [y e] end.
    intros C. exact C.
  - exfalso. rewrite (Bcompare_correct 53 1024 (x i) LnReduction.c_min_pos Fx (proj1 LnReduction.c_min_pos_ok)) in Cmp. discriminate.
Qed.

(** * The packed tables *)

Definition ll_entry_ok (e : Z * (Z * Z)) : bool :=
  let '(r, (th, tl)) := e in
  let packed := Z.lor th (Z.land (Z.shiftr r 43) 1023) in
  (0 <=? th) && (th <? 2 ^ 64) && (0 <=? tl) && (tl <? 2 ^ 64) && (0 <=? r) && (r <? 2 ^ 64) &&
  Z.eqb (Z.land packed (2 ^ 64 - 1024)) th &&
  Z.eqb (Z.lor (Z.shiftl (Z.land packed 1023) 43) (1022 * 2 ^ 52)) r.

Lemma ll_certificate : forallb ll_entry_ok (combine st_r_bits st_t_bits) = true.
Proof. vm_compute; reflexivity. Qed.

Lemma ll_lengths : length st_r_bits = 512%nat /\ length st_t_bits = 512%nat.
Proof. split; vm_compute; reflexivity. Qed.

Lemma ll_entry i : (i < 512)%nat ->
  let r := nth i st_r_bits 0 in
  let th := fst (nth i st_t_bits (0, 0)) in
  let tl := snd (nth i st_t_bits (0, 0)) in
  let packed := Z.lor th (Z.land (Z.shiftr r 43) 1023) in
  0 <= th < 2 ^ 64 /\ 0 <= tl < 2 ^ 64 /\ 0 <= r < 2 ^ 64 /\
  Z.land packed (2 ^ 64 - 1024) = th /\
  Z.lor (Z.shiftl (Z.land packed 1023) 43) (1022 * 2 ^ 52) = r.
Proof.
  intros I. cbv zeta.
  destruct ll_lengths as [Lr Lt].
  pose proof ll_certificate as C. rewrite forallb_forall in C.
  assert (In1 : In (nth i (combine st_r_bits st_t_bits) (0, (0, 0))) (combine st_r_bits st_t_bits)).
  { apply nth_In. rewrite combine_length, Lr, Lt. lia. }
  specialize (C _ In1). rewrite combine_nth in C by (rewrite Lr, Lt; reflexivity).
  destruct (nth i st_t_bits (0, 0)) as [th tl] eqn:Nt. cbn [fst snd] in *.
  unfold ll_entry_ok in C. rewrite !andb_true_iff in C.
  destruct C as [[[[[[[A1 A2] A3] A4] A5] A6] A7] A8].
  rewrite Z.leb_le in A1. rewrite Z.ltb_lt in A2. rewrite Z.leb_le in A3. rewrite Z.ltb_lt in A4.
  rewrite Z.leb_le in A5. rewrite Z.ltb_lt in A6. rewrite Z.eqb_eq in A7, A8.
  repeat split; assumption.
Qed.

Lemma bits_range (h : f64) : 0 <= bits_of_b64 h < 2 ^ 64.
Proof. exact (bits_of_binary_float_range 52 11 eq_refl eq_refl h). Qed.

(** The cell of the word's table entry, and the lane's gather index. *)
Lemma ll_index_ok (y : vec) i :
  ll_index y i = (2 * Z.of_nat (rd_i (bits_of_b64 (y i))))%Z /\
  (rd_i (bits_of_b64 (y i)) < 512)%nat.
Proof.
  unfold ll_index, vshl_u, vand_u, vshr_u, ll_cell, vsub_u, vto_bits, usplat, two64.
  change ((bits_of_b64 (y i) - st_off) mod 2 ^ 64) with (rd_u (bits_of_b64 (y i))).
  unfold rd_i. set (a := Z.land (Z.shiftr (rd_u (bits_of_b64 (y i))) 43) 511).
  assert (A : 0 <= a < 512).
  { unfold a. change 511 with (Z.ones 9). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  rewrite Z2Nat.id by lia.
  split.
  - rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by (change (2 ^ 1) with 2; unfold two64; lia).
    change (2 ^ 1) with 2. lia.
  - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. simpl. lia.
Qed.

Lemma ll_gather_index n : (n < 512)%nat -> Z.land (2 * Z.of_nat n) (1024 - 2) = (2 * Z.of_nat n)%Z.
Proof.
  intros N. change (1024 - 2) with (2 ^ 10 - 2 ^ 1).
  rewrite (land_high (2 * Z.of_nat n) 1 10) by lia.
  change (2 ^ 1) with 2.
  assert (D : 2 * Z.of_nat n / 2 = Z.of_nat n) by (rewrite Z.mul_comm; apply Z.div_mul; lia).
  rewrite D. ring.
Qed.

Lemma ll_pair_first y i :
  ll_pair y i =
  Z.lor (fst (nth (rd_i (bits_of_b64 (y i))) st_t_bits (0, 0)))
        (Z.land (Z.shiftr (nth (rd_i (bits_of_b64 (y i))) st_r_bits 0) 43) 1023).
Proof.
  destruct (ll_index_ok y i) as [Ix N]. set (n := rd_i (bits_of_b64 (y i))) in *.
  unfold ll_pair, vgather_pair_first. rewrite Ix, (ll_gather_index n N).
  unfold ll_packed. rewrite Z.even_mul. cbn [Z.even orb]. cbv iota.
  replace (Z.to_nat (2 * Z.of_nat n / 2)) with n; [reflexivity | ].
  rewrite Z.mul_comm, Z.div_mul by lia. lia.
Qed.

Lemma ll_pair_second y i :
  vgather_pair_second ll_packed 1024 (ll_index y) i =
  snd (nth (rd_i (bits_of_b64 (y i))) st_t_bits (0, 0)).
Proof.
  destruct (ll_index_ok y i) as [Ix N]. set (n := rd_i (bits_of_b64 (y i))) in *.
  unfold vgather_pair_second. rewrite Ix, (ll_gather_index n N).
  unfold ll_packed.
  assert (Odd : Z.even (2 * Z.of_nat n + 1) = false) by (rewrite Z.even_add, Z.even_mul; reflexivity).
  rewrite Odd.
  replace (Z.to_nat ((2 * Z.of_nat n + 1) / 2)) with n; [reflexivity | ].
  replace ((2 * Z.of_nat n + 1) / 2) with (Z.of_nat n) by (apply (Z.div_unique_pos _ 2 _ 1); lia).
  lia.
Qed.

(** The lane's reciprocal, and the high and low table terms. *)
Lemma ll_rs_ok y i :
  ll_rs y i = st_r (rd_i (bits_of_b64 (y i))).
Proof.
  destruct (ll_index_ok y i) as [_ N].
  destruct (ll_entry _ N) as [_ [_ [_ [_ R]]]]. cbv zeta in R.
  unfold ll_rs, vto_float, vor_u, vshl_u, vand_u, usplat. rewrite ll_pair_first.
  unfold st_r. f_equal.
  rewrite Z.mod_small; [exact R | ].
  split; [apply Z.shiftl_nonneg; apply Z.land_nonneg; right; lia | ].
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Lo : 0 <= Z.land (Z.lor (fst (nth (rd_i (bits_of_b64 (y i))) st_t_bits (0, 0)))
    (Z.land (Z.shiftr (nth (rd_i (bits_of_b64 (y i))) st_r_bits 0) 43) 1023)) 1023 < 1024).
  { change 1023 with (Z.ones 10). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  unfold two64. nia.
Qed.

Lemma ll_th_ok y i :
  ll_th y i = st_th (rd_i (bits_of_b64 (y i))).
Proof.
  destruct (ll_index_ok y i) as [_ N].
  destruct (ll_entry _ N) as [_ [_ [_ [Th _]]]]. cbv zeta in Th.
  unfold ll_th, vto_float, vand_u, usplat. rewrite ll_pair_first, ll_not_1023_eq.
  unfold st_th. f_equal. exact Th.
Qed.

Lemma ll_tl_ok y i :
  ll_tl y i = st_tl (rd_i (bits_of_b64 (y i))).
Proof.
  unfold ll_tl, vto_float. rewrite ll_pair_second. reflexivity.
Qed.

(** * The stage *)

Definition ll_core3 (z ln1 ln0 : f64) : f64 * f64 * f64 :=
  let z2 := fmul z z in
  let t0 := fsub (fmul z (st_hc 0)) c_half in
  let t1 := fadd (fmul z (st_hc 2)) (st_hc 1) in
  let a1 := fadd (fmul z2 (st_hc 3)) t1 in
  let p := fadd (fmul z2 a1) t0 in
  let q := fmul z2 p in
  let s := fadd ln1 z in
  let e1 := fsub z (fsub s ln1) in
  let pre := fadd e1 ln0 in
  let lo := fadd pre q in
  let eps := fadd (fmul z2 c_kh) (fadd (fmul (b64_abs s) c_k2h) c_ah) in
  (s, lo, eps).

Lemma ln_parts_core E h : ln_parts E h =
  ll_core3 (rd_z h) (fadd (fmul (of_int E) st_l1) (st_th (rd_i (bits_of_b64 h))))
    (fadd (fmul (of_int E) st_l0) (st_tl (rd_i (bits_of_b64 h)))).
Proof. reflexivity. Qed.

Lemma ll_eval_lane z ln1 ln0 i :
  (let '(s, lo, eps) := ll_eval z ln1 ln0 in (s i, lo i, eps i)) = ll_core3 (z i) (ln1 i) (ln0 i).
Proof. reflexivity. Qed.

Lemma land_lnot_1023 hb : 0 <= hb < 2 ^ 64 -> Z.land hb (2 ^ 64 - 1024) = Z.land hb (Z.lnot 1023).
Proof.
  intros H. change 1024 with (2 ^ 10). rewrite (land_high hb 10 64 ltac:(lia) ltac:(lia) H).
  change 1023 with (Z.ones 10). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma ll_rd_rs h : rd_e (bits_of_b64 h) = 0 ->
  rd_rs (bits_of_b64 h) = st_r (rd_i (bits_of_b64 h)).
Proof.
  intros E0. unfold rd_rs, st_r. rewrite E0, Z.mul_0_l, Z.sub_0_r. f_equal.
  destruct (Nat.lt_ge_cases (rd_i (bits_of_b64 h)) 512) as [L | G].
  - destruct (ll_entry _ L) as [_ [_ [R _]]]. cbv zeta in R. apply Z.mod_small. lia.
  - rewrite nth_overflow by (destruct ll_lengths as [Lr _]; lia). reflexivity.
Qed.

Lemma ll_z_ok fma (y : vec) i h : y i = h -> finite h -> (rd_i (bits_of_b64 h) < 512)%nat ->
  rd_e (bits_of_b64 h) = 0 -> reciprocal_fma h = rd_z h ->
  ll_z fma y i = rd_z h.
Proof.
  intros Y Fh N E0 FM. subst h. unfold ll_z. destruct fma.
  - unfold vfma. rewrite ll_rs_ok. rewrite <- (ll_rd_rs _ E0). exact FM.
  - unfold rd_z. unfold vadd, vsub, vmul, vsplat. rewrite ll_rs_ok. rewrite <- (ll_rd_rs _ E0).
    unfold ll_hh, vto_float, vand_u, vto_bits, usplat. rewrite ll_not_1023_eq.
    rewrite (land_lnot_1023 _ (bits_range _)). reflexivity.
Qed.

Lemma ll_normal_parts_eq fma x i : ll_tiny x i = false ->
  let '(s, t, eps) := ll_normal_parts fma x in
  let '(a, b, err) := ll_stage fma x in
  (s i, t i, eps i) = (a i, b i, err i).
Proof.
  intros T.
  assert (Y : fst (ll_reduce_normal x) i = fst (ll_reduce x) i /\
              snd (ll_reduce_normal x) i = snd (ll_reduce x) i).
  { unfold ll_reduce_normal, ll_reduce, ll_input, ll_offset, ll_y, ll_u, ll_e, ll_biased, vshare,
      vselect, vto_bits, vsub_u, vand_u, vto_float, vshr_u, vadd_u, vor_u, vsub, usplat, vsplat.
    cbn [fst snd]. unfold ll_u, vsub_u, vadd_u, usplat. rewrite T. split; reflexivity. }
  destruct Y as [Y E].
  unfold ll_normal_parts, ll_stage.
  set (yn := fst (ll_reduce_normal x)) in *. set (en := snd (ll_reduce_normal x)) in *.
  set (ys := fst (ll_reduce x)) in *. set (es := snd (ll_reduce x)) in *.
  cbv [ll_eval vshare ll_z ll_rs ll_pair ll_index ll_cell ll_hh ll_ln1 ll_ln0 ll_th ll_tl
    vadd vsub vmul vfma vabs vsplat vto_float vto_bits vand_u vshr_u vshl_u vsub_u vor_u usplat
    vgather_pair_first vgather_pair_second].
  destruct fma; rewrite Y, E; reflexivity.
Qed.

Lemma ll_stage_ok fma (x : vec) i : finite (x i) -> (0 < B (x i))%R ->
  let '(e, _, h, _) := LnReduction.reduce (x i) in
  let '(s, lo, eps) := ll_stage fma x in
  (s i, lo i, eps i) = ln_parts e h.
Proof.
  intros Fx Px.
  pose proof (ll_reduce_ok x i Fx Px) as R.
  pose proof (reduced_stage_exponent_zero (x i)) as Z0.
  pose proof (reduced_fma_identical (x i) Fx Px) as FM.
  pose proof (LnReduction.reduce_ok (x i) Fx Px) as RO.
  revert R Z0 FM RO.
  destruct (LnReduction.reduce (x i)) as [[[e k] h] r] eqn:Red. intros R Z0 FM RO.
  destruct R as [Y E]. destruct Z0 as [E0 _]. cbv beta iota zeta in FM, RO.
  destruct RO as [Hk [_ [Fh _]]].
  unfold ll_stage. cbn [fst snd] in Y, E.
  set (yv := fst (ll_reduce x)) in *. set (ev := snd (ll_reduce x)) in *.
  refine (eq_trans (ll_eval_lane _ _ _ i) _). rewrite ln_parts_core.
  assert (N : (rd_i (bits_of_b64 h) < 512)%nat) by (destruct (ll_index_ok yv i) as [_ N]; rewrite Y in N; exact N).
  unfold vshare. rewrite (ll_z_ok fma yv i h Y Fh N E0 FM).
  unfold ll_ln1, ll_ln0, vadd, vmul, vsplat. rewrite ll_th_ok, ll_tl_ok, Y, E.
  f_equal.
Qed.

(** * The interval test *)

Lemma bcompare_eq_iff (a b : f64) : (fle a b && fle b a = true) <-> Bcompare 53 1024 a b = Some Eq.
Proof.
  unfold fle, fcmp64. pose proof (Bcompare_swap 53 1024 a b) as Sw.
  destruct (Bcompare 53 1024 a b) as [[ | | ] | ]; rewrite Sw; simpl; split; intros H;
    try discriminate; try reflexivity.
Qed.

Lemma ll_decide_ok s lo eps i v :
  (ll_decided s lo eps i = true /\ ll_lb s lo eps i = v) <->
  decide (s i) (lo i) (eps i) = Some v.
Proof.
  unfold ll_decided, vand_m, vle, ll_lb, ll_ub, vadd, vsub, decide.
  set (a := fadd (s i) (fsub (lo i) (eps i))). set (b := fadd (s i) (fadd (lo i) (eps i))).
  pose proof (bcompare_eq_iff a b) as Q.
  destruct (Bcompare 53 1024 a b) as [c | ] eqn:C.
  - destruct c.
    + split; [intros [D L]; subst; reflexivity | intros H; inversion H; split; [apply Q; reflexivity | reflexivity]].
    + split; [intros [D _]; apply Q in D; discriminate D | discriminate].
    + split; [intros [D _]; apply Q in D; discriminate D | discriminate].
  - split; [intros [D _]; apply Q in D; discriminate D | discriminate].
Qed.

Lemma ll_stage_decide fma (x : vec) i v : finite (x i) -> (0 < B (x i))%R ->
  let '(s, lo, eps) := ll_stage fma x in
  ((ll_decided s lo eps i = true /\ ll_lb s lo eps i = v) <-> ln_stage (x i) = Some v).
Proof.
  intros Fx Px.
  pose proof (ll_stage_ok fma x i Fx Px) as S.
  pose proof (reduced_stage_exponent_zero (x i)) as Z0.
  unfold ln_stage. revert S Z0.
  destruct (LnReduction.reduce (x i)) as [[[e k] h] r] eqn:Red.
  destruct (ll_stage fma x) as [[s lo] eps] eqn:LS. intros S [E0 _].
  rewrite E0, Z.add_0_r.
  destruct (ln_parts e h) as [[s' lo'] eps'] eqn:LP.
  inversion S. subst. apply ll_decide_ok.
Qed.

(** * The fallback's table index *)

Lemma bits_roundtrip b : 0 <= b < 2 ^ 64 -> bits_of_b64 (b64_of_bits b) = b.
Proof. intros H. apply bits_of_binary_float_of_bits, H. Qed.

Lemma idx_calc f c : 0 <= f < 2 ^ 52 -> 0 <= c <= 2047 ->
  Z.land (Z.shiftr (c * 2 ^ 52 + f) 45) 127 = Z.shiftr f 45.
Proof.
  intros Hf Hc. rewrite !Z.shiftr_div_pow2 by lia.
  replace (c * 2 ^ 52 + f) with (f + (c * 2 ^ 7) * 2 ^ 45) by (change (2 ^ 52) with (2 ^ 7 * 2 ^ 45); ring).
  rewrite Z.div_add by lia. change 127 with (Z.ones 7). rewrite Z.land_ones by lia.
  replace (f / 2 ^ 45 + c * 2 ^ 7) with (f / 2 ^ 45 + c * 2 ^ 7) by ring.
  rewrite Z.mod_add by lia. apply Z.mod_small. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
Qed.

(** The index [Reduced::of] returns is the lane's, [(bits(y) >> 45) & 127]. *)
Lemma ll_y_index v : finite v -> (bpow radix2 (-1022) <= B v)%R ->
  let bits := bits_of_b64 v in
  let fraction := Z.land bits (2 ^ 52 - 1) in
  Z.land (Z.shiftr (bits_of_b64 (b64_of_bits ((bits - Z.land ((bits - st_off) mod two64) ll_not_fraction) mod two64))) 45) 127
  = Z.shiftr fraction 45.
Proof.
  intros Fv Hv. cbv zeta.
  destruct (pos_normal v Fv Hv) as [mx [ex [Hx [_ [Mx [Ex [_ [_ [_ Bits]]]]]]]]].
  set (biased := (ex + 1075)%Z). set (f := (Zpos mx - 2 ^ 52)%Z).
  assert (Hb : 1 <= biased <= 2046) by (unfold biased; lia).
  assert (Hf : 0 <= f < 2 ^ 52) by (unfold f; lia).
  assert (BitsE : bits_of_b64 v = biased * 2 ^ 52 + f) by (rewrite Bits, join_eq; reflexivity).
  rewrite BitsE.
  assert (La : Z.land (biased * 2 ^ 52 + f) (2 ^ 52 - 1) = f).
  { change (2 ^ 52 - 1) with (Z.ones 52). rewrite Z.land_ones by lia.
    rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small. lia. }
  rewrite La.
  destruct (fused_normalization biased f Hb Hf) as [Y E]. cbv zeta in Y, E.
  unfold rd_u in Y. unfold two64 in *.
  assert (U : 0 <= (biased * 2 ^ 52 + f - st_off) mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  rewrite ll_not_fraction_eq, (land_high _ 52 64 ltac:(lia) ltac:(lia) U), Y.
  pose proof (normalized_interval f Hf) as Nb. unfold st_off in Nb.
  unfold normalized_bits in *.
  destruct (f / 2 ^ 45 <? 53).
  - rewrite bits_roundtrip by (unfold st_off; lia). apply idx_calc; lia.
  - rewrite bits_roundtrip by (unfold st_off; lia). apply idx_calc; lia.
Qed.

Lemma ll_reduce_index (x : vec) i : finite (x i) -> (0 < B (x i))%R ->
  let '(_, k, _, _) := LnReduction.reduce (x i) in
  Z.land (Z.shiftr (bits_of_b64 (fst (ll_reduce x) i)) 45) 127 = Z.of_nat k.
Proof.
  intros Fx Px.
  unfold LnReduction.reduce, ll_reduce, ll_input, ll_tiny, ll_y, ll_u,
    vselect, vlt, flt, fcmp64, vsplat, vmul, vto_bits, vto_float, vsub_u, vand_u, usplat, vshare.
  cbn [fst snd]. cbv beta.
  assert (Idx : forall v, finite v -> (bpow radix2 (-1022) <= B v)%R ->
    Z.land (Z.shiftr (bits_of_b64 (b64_of_bits ((bits_of_b64 v - Z.land ((bits_of_b64 v - st_off) mod two64) ll_not_fraction) mod two64))) 45) 127
    = Z.of_nat (Z.to_nat (Z.shiftr (Z.land (bits_of_b64 v) (2 ^ 52 - 1)) 45))).
  { intros v Fv Hv. rewrite Z2Nat.id; [exact (ll_y_index v Fv Hv) | ].
    apply Z.shiftr_nonneg. apply Z.land_nonneg. right. lia. }
  destruct (Bcompare 53 1024 (x i) LnReduction.c_min_pos) as [[ | | ] | ] eqn:Cmp.
  - pose proof (Idx _ Fx (unscaled_normal (x i) Fx ltac:(rewrite Cmp; intro H; discriminate H))) as C.
    cbv beta iota zeta.
    match goal with |- context [if ?c then ?a else ?b] => destruct (if c then a else b) as [y e] end.
    exact C.
  - destruct (scaled_normal (x i) Fx Px Cmp) as [Fv Hv].
    pose proof (Idx _ Fv Hv) as C. cbv beta iota zeta.
    match goal with |- context [if ?c then ?a else ?b] => destruct (if c then a else b) as [y e] end.
    exact C.
  - pose proof (Idx _ Fx (unscaled_normal (x i) Fx ltac:(rewrite Cmp; intro H; discriminate H))) as C.
    cbv beta iota zeta.
    match goal with |- context [if ?c then ?a else ?b] => destruct (if c then a else b) as [y e] end.
    exact C.
  - exfalso. rewrite (Bcompare_correct 53 1024 (x i) LnReduction.c_min_pos Fx (proj1 LnReduction.c_min_pos_ok)) in Cmp. discriminate.
Qed.
