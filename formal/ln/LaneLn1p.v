(** [ln_1p]'s stage H on lanes ([crates/morphiq-numerics/src/ln/lanes.rs],
    [stage_h]): the screen, the split [1 + x = s0 + l], the table loads, the
    polynomial and the interval test, on every lane of a chunk. The statements
    below say that on every lane the stage returns the words the scalar
    [stage_h_parts] returns for the lane's own argument, that the lane's screen
    is the scalar [h_screen], and that the lane is decided exactly when the
    scalar [stage_h] decides it. The table loads read one word of a table at
    an index each lane holds. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings Grid RoundingTest LaneModel LaneInt.
From Binary64 Require Import LaneDw LaneTwoProd LaneRelative RoundingTest.
From Q Require Q128.
From Interval Require Import Tactic.
Require Import Ln1pCheck Ln1pTables Ln1pReduction Ln1pStageH Ln1pStageB Ln1pLemmas Ln1pScreen
 LnStageEvaluation Ln1pTest Ln1p LnFastTables LnFastDecision LnFastValue Ln1pFast Ln1pFastGeneral LnFastKernel LnEntry
 LaneLn LaneLnFallback LaneLnTop.
Require LnReduction LnAccurate Exp2 ExpFast.
Open Scope Z_scope.

(** * The model *)

Definition l1_gather {A : Type} (t : nat -> A) (idx : words) : nat -> A :=
  fun i => t (Z.to_nat (idx i)).

Definition l1_minus_one : f64 := b64_of_bits 13830554455654793216.
Definition l1_two_m46 : f64 := b64_of_bits 4400016835940974592.
Definition l1_two_53 : f64 := b64_of_bits 4845873199050653696.

(** The stage-H screen, [stage_h]'s first lines. *)
Definition l1_mask (x : vec) : vmask :=
  vand_m (vand_m (vle (vsplat l1_two_m46) (vabs x)) (vlt x (vsplat l1_two_53)))
         (vlt (vsplat l1_minus_one) x).

(** [1 + x = s0 + l]. *)
Definition l1_s0 (x : vec) : vec := vshare (vadd (vsplat Ln1pReduction.c_one) x).
Definition l1_l (x : vec) : vec :=
  vshare (vsub x (vsub (l1_s0 x) (vsplat Ln1pReduction.c_one))).
Definition l1_hb (x : vec) : words := vshare (vto_bits (l1_s0 x)).
Definition l1_u (x : vec) : words := vshare (vsub_u (l1_hb x) (usplat st_off)).
Definition l1_ix (x : vec) : words := vshare (vand_u (vshr_u (l1_u x) 43) (usplat 511)).
Definition l1_ex (x : vec) : words :=
  vshare (vand_u (vadd_u (vshr_u (l1_u x) 52) (usplat 64)) (usplat 127)).
Definition l1_rs (x : vec) : vec :=
  vshare (vto_float (vsub_u (vto_bits (l1_gather st_r (l1_ix x)))
                            (vand_u (l1_u x) (usplat ll_not_fraction)))).
Definition l1_hh (x : vec) : vec :=
  vto_float (vand_u (l1_hb x) (usplat ll_not_1023)).
Definition l1_z (x : vec) : vec :=
  vshare (vadd (vsub (vmul (l1_hh x) (l1_rs x)) (vsplat Ln1pReduction.c_one))
               (vmul (vsub (l1_s0 x) (l1_hh x)) (l1_rs x))).
Definition l1_ln1 (x : vec) : vec :=
  vshare (vadd (l1_gather st_eh (l1_ex x)) (l1_gather st_th (l1_ix x))).
Definition l1_ln0 (x : vec) : vec :=
  vshare (vadd (l1_gather st_el (l1_ex x)) (l1_gather st_tl (l1_ix x))).
Definition l1_lr (x : vec) : vec := vshare (vmul (l1_l x) (l1_rs x)).

(** The polynomial and the error bound. *)
Definition l1_eval (z ln1 ln0 lr : vec) : vec * vec * vec :=
  let z2 := vshare (vmul z z) in
  let t0 := vshare (vsub (vmul z (vsplat (st_hc 0))) (vsplat c_half)) in
  let t1 := vshare (vadd (vmul z (vsplat (st_hc 2))) (vsplat (st_hc 1))) in
  let a1 := vshare (vadd (vmul z2 (vsplat (st_hc 3))) t1) in
  let p := vshare (vadd (vmul z2 a1) t0) in
  let q := vshare (vmul z2 p) in
  let s := vshare (vadd ln1 z) in
  let e1 := vshare (vsub z (vsub s ln1)) in
  let pre := vshare (vadd e1 (vadd (vmul lr (vsub (vsplat Ln1pReduction.c_one) z)) ln0)) in
  let lo := vshare (vadd pre q) in
  let eps := vadd (vmul z2 (vsplat c_kh)) (vadd (vmul (vabs s) (vsplat c_k2h)) (vsplat c_ah)) in
  (s, lo, eps).

Definition l1_stage (x : vec) : vec * vec * vec :=
  l1_eval (l1_z x) (l1_ln1 x) (l1_ln0 x) (l1_lr x).

(** The scalar stage on its pieces. *)
Definition h_core (z ln1 ln0 lr : f64) : f64 * f64 * f64 :=
  let z2 := fmul z z in
  let t0 := fsub (fmul z (st_hc 0)) c_half in
  let t1 := fadd (fmul z (st_hc 2)) (st_hc 1) in
  let a1 := fadd (fmul z2 (st_hc 3)) t1 in
  let p := fadd (fmul z2 a1) t0 in
  let q := fmul z2 p in
  let s := fadd ln1 z in
  let e1 := fsub z (fsub s ln1) in
  let pre := fadd e1 (fadd (fmul lr (fsub c_one z)) ln0) in
  let lo := fadd pre q in
  let eps := fadd (fmul z2 c_kh) (fadd (fmul (b64_abs s) c_k2h) c_ah) in
  (s, lo, eps).

Lemma stage_h_parts_core x :
  let s0 := split_s0 x in
  let hb := bits_of_b64 s0 in
  let k := Z.to_nat (Z.land (rd_e hb + 64) 127) in
  stage_h_parts x = h_core (rd_z s0) (fadd (st_eh k) (st_th (rd_i hb)))
    (fadd (st_el k) (st_tl (rd_i hb))) (fmul (split_l x) (rd_rs hb)).
Proof. reflexivity. Qed.

Lemma l1_eval_lane z ln1 ln0 lr i :
  (let '(s, lo, eps) := l1_eval z ln1 ln0 lr in (s i, lo i, eps i)) =
  h_core (z i) (ln1 i) (ln0 i) (lr i).
Proof. reflexivity. Qed.

(** * The lane's fields are the scalar's *)

Lemma shr_u_range u : 0 <= u < 2 ^ 64 -> 0 <= Z.shiftr u 52 < 4096.
Proof.
  intros [H0 H1]. rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia | ].
  apply Z.div_lt_upper_bound; [lia | ]. change (4096 * 2 ^ 52) with (2 ^ 64). lia.
Qed.

(** The exponent index: the unsigned top twelve bits of [u] and the signed
    [E] differ by a multiple of 4096. *)
Lemma l1_ex_eq u : 0 <= u < 2 ^ 64 ->
  Z.land (Z.shiftr u 52 + 64) 127 =
  Z.land (((if u <? 2 ^ 63 then u else u - 2 ^ 64) / 2 ^ 52) + 64) 127.
Proof.
  intros Hu. destruct (shr_u_range u Hu) as [S0 S1].
  change 127 with (Z.ones 7). rewrite !Z.land_ones by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.ltb_spec u (2 ^ 63)) as [L | G]; [reflexivity | ].
  replace (u - 2 ^ 64) with (u + (-4096) * 2 ^ 52) by (change (2 ^ 64) with (4096 * 2 ^ 52); ring).
  rewrite Z.div_add by lia.
  replace (u / 2 ^ 52 + -4096 + 64) with ((u / 2 ^ 52 + 64) + (-32) * 2 ^ 7) by (change (2 ^ 7) with 128; ring).
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma l1_rs_eq u r : 0 <= u < 2 ^ 64 ->
  (r - Z.land u (2 ^ 64 - 2 ^ 52)) mod 2 ^ 64 =
  (r - ((if u <? 2 ^ 63 then u else u - 2 ^ 64) / 2 ^ 52) * 2 ^ 52) mod 2 ^ 64.
Proof.
  intros Hu. rewrite (land_high u 52 64 ltac:(lia) ltac:(lia) Hu).
  destruct (Z.ltb_spec u (2 ^ 63)) as [L | G]; [reflexivity | ].
  replace (u - 2 ^ 64) with (u + (-4096) * 2 ^ 52) by (change (2 ^ 64) with (4096 * 2 ^ 52); ring).
  rewrite Z.div_add by lia.
  replace (r - (u / 2 ^ 52 + -4096) * 2 ^ 52) with (r - u / 2 ^ 52 * 2 ^ 52 + 1 * 2 ^ 64)
    by (change (2 ^ 64) with (4096 * 2 ^ 52); ring).
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma bits_in_range (h : f64) : 0 <= bits_of_b64 h < 2 ^ 64.
Proof. exact (bits_range h). Qed.

Section Fields.
Variable x : vec.
Variable i : nat.

Local Notation s0 := (split_s0 (x i)).
Local Notation hb := (bits_of_b64 (split_s0 (x i))).

Lemma l1_s0_eq : l1_s0 x i = s0.
Proof. reflexivity. Qed.

Lemma l1_l_eq : l1_l x i = split_l (x i).
Proof. reflexivity. Qed.

Lemma l1_u_eq : l1_u x i = rd_u hb.
Proof. reflexivity. Qed.

Lemma rd_u_range : 0 <= rd_u hb < 2 ^ 64.
Proof. unfold rd_u. apply Z.mod_pos_bound. lia. Qed.

Lemma l1_ix_eq : l1_ix x i = Z.of_nat (rd_i hb).
Proof.
  unfold rd_i. rewrite Z2Nat.id; [reflexivity | ].
  apply Z.land_nonneg. right. lia.
Qed.

Lemma l1_ex_k : Z.to_nat (l1_ex x i) = Z.to_nat (Z.land (rd_e hb + 64) 127).
Proof.
  f_equal. unfold l1_ex, vshare, vand_u, vadd_u, vshr_u, usplat. rewrite l1_u_eq.
  pose proof rd_u_range as R. unfold rd_e.
  rewrite <- (l1_ex_eq (rd_u hb) R).
  f_equal. apply Z.mod_small. change two64 with (2 ^ 64). destruct (shr_u_range _ R) as [A B]. change (2 ^ 64) with 18446744073709551616. lia.
Qed.

Lemma l1_gather_ix {A} (t : nat -> A) : l1_gather t (l1_ix x) i = t (rd_i hb).
Proof. unfold l1_gather. rewrite l1_ix_eq, Nat2Z.id. reflexivity. Qed.

Lemma l1_gather_ex {A} (t : nat -> A) : l1_gather t (l1_ex x) i = t (Z.to_nat (Z.land (rd_e hb + 64) 127)).
Proof. unfold l1_gather. rewrite l1_ex_k. reflexivity. Qed.

Lemma l1_rs_ok : (rd_i hb < 512)%nat -> l1_rs x i = rd_rs hb.
Proof.
  intros N. unfold l1_rs, vshare, vto_float, vsub_u, vto_bits, vand_u, usplat.
  rewrite l1_gather_ix, l1_u_eq. unfold rd_rs.
  destruct (ll_entry _ N) as [_ [_ [R _]]]. cbv zeta in R.
  unfold st_r. rewrite (bits_roundtrip _ R). f_equal.
  change two64 with (2 ^ 64). rewrite ll_not_fraction_eq.
  rewrite (l1_rs_eq (rd_u hb) _ rd_u_range). unfold rd_e. reflexivity.
Qed.

Lemma l1_z_ok : (rd_i hb < 512)%nat -> l1_z x i = rd_z s0.
Proof.
  intros N. unfold l1_z, vshare, vadd, vsub, vmul, vsplat. rewrite l1_s0_eq, l1_rs_ok by exact N.
  unfold rd_z. unfold l1_hh, vto_float, vand_u, vto_bits, usplat. rewrite ll_not_1023_eq.
  unfold l1_hb, vshare, vto_bits. rewrite l1_s0_eq.
  rewrite (land_lnot_1023 _ (bits_range _)). reflexivity.
Qed.

Lemma l1_ln1_ok : l1_ln1 x i = fadd (st_eh (Z.to_nat (Z.land (rd_e hb + 64) 127))) (st_th (rd_i hb)).
Proof. unfold l1_ln1, vshare, vadd. rewrite l1_gather_ex, l1_gather_ix. reflexivity. Qed.

Lemma l1_ln0_ok : l1_ln0 x i = fadd (st_el (Z.to_nat (Z.land (rd_e hb + 64) 127))) (st_tl (rd_i hb)).
Proof. unfold l1_ln0, vshare, vadd. rewrite l1_gather_ex, l1_gather_ix. reflexivity. Qed.

Lemma l1_lr_ok : (rd_i hb < 512)%nat -> l1_lr x i = fmul (split_l (x i)) (rd_rs hb).
Proof. intros N. unfold l1_lr, vshare, vmul. rewrite l1_l_eq, l1_rs_ok by exact N. reflexivity. Qed.
End Fields.

(** * The screen *)

Lemma Va_pow E : (1 <= E <= 2046)%Z -> Va (E * 2 ^ 52) = bpow radix2 (E - 1023).
Proof.
  intros H. rewrite Va_norm by (rewrite ?Z.div_mul by lia; try apply Z.mul_nonneg_nonneg; lia).
  rewrite Z.div_mul by lia. rewrite Z.mod_mul by lia. rewrite Z.add_0_l.
  rewrite IZR_pow2' by lia. rewrite <- bpow_plus. f_equal. lia.
Qed.

Lemma Va_le a1 a2 : (0 <= a1 /\ a1 <= a2 /\ a2 < 2047 * 2 ^ 52)%Z -> (Va a1 <= Va a2)%R.
Proof.
  intros H. destruct (Z.eq_dec a1 a2) as [E | N]; [subst; apply Rle_refl | left; apply Va_lt; lia].
Qed.

Lemma Va_ge a1 a2 : (0 <= a1 < 2047 * 2 ^ 52)%Z -> (0 <= a2 < 2047 * 2 ^ 52)%Z ->
  (Va a1 <= Va a2)%R -> (a1 <= a2)%Z.
Proof.
  intros H1 H2 V. destruct (Z.le_gt_cases a1 a2) as [L | G]; [exact L | exfalso].
  pose proof (Va_lt a2 a1 ltac:(lia)). lra.
Qed.

Lemma Va_gt a1 a2 : (0 <= a1 < 2047 * 2 ^ 52)%Z -> (0 <= a2 < 2047 * 2 ^ 52)%Z ->
  (Va a1 < Va a2)%R -> (a1 < a2)%Z.
Proof.
  intros H1 H2 V. destruct (Z.lt_ge_cases a1 a2) as [L | G]; [exact L | exfalso].
  pose proof (Va_le a2 a1 ltac:(lia)). lra.
Qed.

Lemma screen_complete lo hi x : (1 <= lo)%Z -> (lo < hi <= 2046)%Z -> finite x ->
  (bpow radix2 (lo - 1023) <= Rabs (B x))%R -> (-1 < B x < bpow radix2 (hi - 1023))%R ->
  screen lo hi x = true.
Proof.
  intros Hlo Hhi Fx Lo [Ng Pg].
  set (b := bits_of_b64 x).
  assert (Hb : (0 <= b < 2 ^ 64)%Z) by (unfold b; apply bits_range).
  assert (Xb : b64_of_bits b = x).
  { unfold b, b64_of_bits, bits_of_b64. exact (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl x). }
  assert (Mr : (0 <= b mod 2 ^ 63 < 2 ^ 63)%Z) by (apply Z.mod_pos_bound; lia).
  assert (Mfin : (b mod 2 ^ 63 < 2047 * 2 ^ 52)%Z).
  { destruct (Z_lt_ge_dec (b mod 2 ^ 63) (2047 * 2 ^ 52)) as [L | G]; [exact L | exfalso].
    pose proof (bits_nonfinite b Hb ltac:(lia)) as NF. rewrite Xb in NF. congruence. }
  assert (Mb : (0 <= b mod 2 ^ 63 < 2047 * 2 ^ 52)%Z) by lia.
  destruct (bits_signed b Hb Mfin) as [_ V]. rewrite Xb in V.
  destruct (bits_abs b Hb Mfin) as [_ A]. rewrite Xb in A.
  set (M := (b mod 2 ^ 63)%Z) in *.
  assert (LoM : (lo * 2 ^ 52 <= M)%Z).
  { apply Va_ge; [lia | lia | ]. rewrite Va_pow by lia. rewrite <- A. exact Lo. }
  assert (Hv : (hi * 2 ^ 52 < 2047 * 2 ^ 52)%Z) by lia.
  unfold screen. fold b.
  destruct (Z.ltb_spec b (2 ^ 63)) as [Pos | Neg].
  - assert (Mb' : M = b) by (unfold M; apply Z.mod_small; lia).
    assert (S1 : (b <? 2 ^ 63 = true)%Z) by (apply Z.ltb_lt; lia).
    assert (S2 : (2 ^ 63 <=? b = false)%Z) by (apply Z.leb_gt; lia).
    rewrite S2 in V.
    assert (UpM : (M < hi * 2 ^ 52)%Z).
    { apply Va_gt; [lia | lia | ]. rewrite Va_pow by lia. rewrite <- V. exact Pg. }
    unfold sgn64. rewrite S1.
    assert (E2 : ((2 * b) mod 2 ^ 64 = 2 * b)%Z) by (apply Z.mod_small; lia).
    rewrite E2. rewrite !andb_true_iff. repeat split; apply Z.leb_le || apply Z.ltb_lt; lia.
  - assert (S1 : (b <? 2 ^ 63 = false)%Z) by (apply Z.ltb_ge; lia).
    assert (S2 : (2 ^ 63 <=? b = true)%Z) by (apply Z.leb_le; lia).
    rewrite S2 in V.
    assert (Mb' : M = (b - 2 ^ 63)%Z).
    { unfold M. replace b with ((b - 2 ^ 63) + 1 * 2 ^ 63)%Z at 1 by ring.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    assert (UpM : (M < 1023 * 2 ^ 52)%Z).
    { apply Va_gt; [lia | lia | ].
      replace (1023 * 2 ^ 52)%Z with (1023 * 2 ^ 52)%Z by reflexivity.
      rewrite (Va_pow 1023) by lia. change (1023 - 1023)%Z with 0%Z. change (bpow radix2 0) with 1%R.
      rewrite <- A in *. rewrite V in Ng. lra. }
    unfold sgn64. rewrite S1.
    assert (E2 : ((2 * b) mod 2 ^ 64 = 2 * M)%Z).
    { replace (2 * b)%Z with (2 * M + 1 * 2 ^ 64)%Z by (rewrite Mb'; ring).
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite E2. rewrite !andb_true_iff. repeat split; apply Z.leb_le || apply Z.ltb_lt; lia.
Qed.

Lemma flt_iff a b : finite a -> finite b -> (flt a b = true <-> (B a < B b)%R).
Proof.
  intros Fa Fb. unfold flt, fcmp64. rewrite (Bcompare_correct _ _ a b Fa Fb).
  destruct (Rcompare_spec (B a) (B b)); split; intros; try reflexivity; try discriminate; lra.
Qed.

Lemma fle_iff a b : finite a -> finite b -> (fle a b = true <-> (B a <= B b)%R).
Proof.
  intros Fa Fb. unfold fle, fcmp64. rewrite (Bcompare_correct _ _ a b Fa Fb).
  destruct (Rcompare_spec (B a) (B b)); split; intros; try reflexivity; try discriminate; lra.
Qed.

Lemma l1_two_m46_ok : finite l1_two_m46 /\ B l1_two_m46 = bpow radix2 (-46).
Proof. exact (enc_pow2 (-46) ltac:(lia)). Qed.
Lemma l1_two_53_ok : finite l1_two_53 /\ B l1_two_53 = bpow radix2 53.
Proof. exact (enc_pow2 53 ltac:(lia)). Qed.
Lemma l1_minus_one_ok : finite l1_minus_one /\ B l1_minus_one = (-1)%R.
Proof.
  split; [exact (bits_finite 13830554455654793216 true 4503599627370496 (-52) eq_refl) | ].
  unfold l1_minus_one. rewrite (bits_val 13830554455654793216 true 4503599627370496 52 eq_refl).
  change ((-4503599627370496)/2^52= -1)%R. field.
Qed.

Lemma l1_mask_iff x i : l1_mask x i = true <-> h_screen (x i) = true.
Proof.
  destruct l1_two_m46_ok as [F46 V46]. destruct l1_two_53_ok as [F53 V53].
  destruct l1_minus_one_ok as [Fm Vm].
  unfold l1_mask, vand_m, vle, vlt, vsplat, vabs. rewrite !andb_true_iff. split.
  - intros [[A B1] C].
    assert (Fx : finite (x i)).
    { destruct (x i) as [s | s | s pl Hpl | s mx ex Hx] eqn:Ex; try reflexivity;
        exfalso; destruct s; vm_compute in B1; discriminate. }
    assert (Fa : finite (b64_abs (x i))) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
    rewrite (fle_iff _ _ F46 Fa), V46, B_abs in A. rewrite (flt_iff _ _ Fx F53), V53 in B1.
    rewrite (flt_iff _ _ Fm Fx), Vm in C.
    apply (screen_complete 977 1076 (x i)); [lia | lia | exact Fx | exact A | split; assumption].
  - intros H. destruct (h_screen_ok _ H) as [Fx [A [C1 C2]]].
    assert (Fa : finite (b64_abs (x i))) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
    repeat split.
    + apply (fle_iff _ _ F46 Fa). rewrite V46, B_abs. exact A.
    + apply (flt_iff _ _ Fx F53). rewrite V53. exact C2.
    + apply (flt_iff _ _ Fm Fx). rewrite Vm. exact C1.
Qed.

(** * The stage *)

Lemma l1_stage_ok x i : h_screen (x i) = true ->
  (let '(s, lo, eps) := l1_stage x in (s i, lo i, eps i)) = stage_h_parts (x i).
Proof.
  intros H. destruct (h_screen_ok _ H) as [Fx [Ax Rg]].
  pose proof (split_ok (x i) Fx Rg) as SP. cbv zeta in SP.
  destruct SP as [Fs0 [Fl [Bs0 [Sum [[S0l S0u] Lb]]]]].
  assert (S0u' : (B (split_s0 (x i)) <= bpow radix2 1020)%R)
    by (apply Rle_trans with (1 := S0u); apply bpow_le; lia).
  pose proof (reduce_ok (split_s0 (x i)) Fs0 (conj S0l S0u')) as RD. cbv zeta in RD.
  destruct RD as [_ [N _]].
  unfold l1_stage. rewrite l1_eval_lane, stage_h_parts_core.
  rewrite (l1_z_ok x i N), l1_ln1_ok, l1_ln0_ok, (l1_lr_ok x i N). reflexivity.
Qed.

Lemma l1_stage_decide x i v : h_screen (x i) = true ->
  (let '(s, lo, eps) := l1_stage x in
   ((ll_decided s lo eps i = true /\ ll_lb s lo eps i = v) <-> stage_h (x i) = Some v)).
Proof.
  intros H. pose proof (l1_stage_ok x i H) as S. unfold stage_h. revert S.
  destruct (l1_stage x) as [[s lo] eps] eqn:LS.
  destruct (stage_h_parts (x i)) as [[s' lo'] eps'] eqn:LP. intros S. inversion S. subst.
  apply ll_decide_ok.
Qed.

(** * The double-word fallback *)

Definition vdiv (a b : vec) : vec := fun i => fdiv (a i) (b i).
Definition l1_two_m8 : f64 := b64_of_bits 4571153621781053440.

Definition l1_small (x : vec) : vmask := vlt (vabs x) (vsplat LnAccurate.c_two_m7).
Definition l1_xg (x : vec) : vec := vselect (l1_small x) (vsplat LnReduction.c_one) x.
Definition l1_modest (x : vec) : vmask := vlt (l1_xg x) (vsplat LnAccurate.c_two_53).
Definition l1_hl (x : vec) : dwv :=
  vtwo_sum (vsplat LnReduction.c_one) (vselect (l1_modest x) (l1_xg x) (vsplat LnReduction.c_one)).
Definition l1_hv (x : vec) : vec := vshare (vselect (l1_modest x) (fst (l1_hl x)) (l1_xg x)).
Definition l1_lv (x : vec) : vec := vshare (vselect (l1_modest x) (snd (l1_hl x)) (vsplat LnReduction.c_one)).

Section Fallback.
Variable fma : bool.
Definition l1_polyv (x : vec) : dwv :=
  ll_poly fma (vselect (l1_small x) x (vsplat l1_two_m8), vsplat ExpFast.c_zero).
Definition l1_genv (x : vec) : dwv :=
  vadd_f64 (ll_fb_ln fma (l1_hv x)) (vdiv (l1_lv x) (l1_hv x)).
Definition l1_fb (x : vec) : dwv :=
  (vselect (l1_small x) (fst (l1_polyv x)) (fst (l1_genv x)),
   vselect (l1_small x) (snd (l1_polyv x)) (snd (l1_genv x))).
End Fallback.

Lemma l1_small_eq x : finite x -> flt (b64_abs x) LnAccurate.c_two_m7 = LnAccurate.small7 x.
Proof.
  intros Fx. destruct LnAccurate.c_two_m7_ok as [F7 V7].
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
  apply Bool.eq_iff_eq_true. rewrite (flt_iff _ _ Fa F7), (LnAccurate.small7_ok x Fx), B_abs, V7. tauto.
Qed.

(** Off the small branch, lane [i]'s [(h, l)] is [split]'s. *)
Lemma l1_split_lane x i : LnAccurate.small7 (x i) = false -> finite (x i) ->
  (l1_hv x i, l1_lv x i) = LnAccurate.split (x i).
Proof.
  intros S Fx.
  assert (Sm : l1_small x i = false)
    by (unfold l1_small, vlt, vabs, vsplat; rewrite l1_small_eq by exact Fx; exact S).
  assert (Xg : l1_xg x i = x i) by (unfold l1_xg, vselect; rewrite Sm; reflexivity).
  assert (Md : l1_modest x i = match Bcompare 53 1024 (x i) LnAccurate.c_two_53 with Some Lt => true | _ => false end)
    by (unfold l1_modest, vlt, vsplat, flt, fcmp64; rewrite Xg; reflexivity).
  unfold LnAccurate.split.
  destruct (Bcompare 53 1024 (x i) LnAccurate.c_two_53) as [[ | | ] | ] eqn:C; cbv iota in Md;
    unfold l1_hv, l1_lv, vshare, vselect; rewrite Md; try (rewrite Xg; reflexivity).
  unfold l1_hl. rewrite (vtwo_sum_lane (vsplat LnReduction.c_one)
    (vselect (l1_modest x) (l1_xg x) (vsplat LnReduction.c_one)) i).
  unfold vsplat, vselect. rewrite Md, Xg. reflexivity.
Qed.

Lemma l1_fb_small fma x i : finite (x i) -> (-1 < B (x i))%R -> (bpow radix2 (-54) <= Rabs (B (x i)))%R ->
  LnAccurate.small7 (x i) = true ->
  (fst (l1_fb fma x) i, snd (l1_fb fma x) i) = lf_polynomial (x i) ExpFast.c_zero.
Proof.
  intros Fx Gt Ge S7.
  assert (Sm : l1_small x i = true)
    by (unfold l1_small, vlt, vabs, vsplat; rewrite l1_small_eq by exact Fx; exact S7).
  unfold l1_fb. cbn [fst snd]. unfold vselect at 1 2. rewrite Sm. unfold l1_polyv.
  apply (LnAccurate.small7_ok (x i) Fx) in S7.
  assert (Vz : vselect (l1_small x) x (vsplat l1_two_m8) i = x i) by (unfold vselect; rewrite Sm; reflexivity).
  apply (ll_poly_ok fma (vselect (l1_small x) x (vsplat l1_two_m8), vsplat ExpFast.c_zero) (x i) ExpFast.c_zero i
    Vz eq_refl Fx).
  - right. apply Rle_trans with (2 := Ge). apply bpow_le. lia.
  - apply Rlt_le. exact S7.
Qed.

Lemma l1_fb_pick fma x i : l1_small x i = false ->
  (fst (l1_fb fma x) i, snd (l1_fb fma x) i) = (fst (l1_genv fma x) i, snd (l1_genv fma x) i).
Proof. intros Sm. unfold l1_fb. cbn [fst snd]. unfold vselect at 1 2. rewrite Sm. reflexivity. Qed.

Lemma l1_genv_lane fma x i :
  (fst (l1_genv fma x) i, snd (l1_genv fma x) i) =
  add_f64_64 (fst (ll_fb_ln fma (l1_hv x)) i) (snd (ll_fb_ln fma (l1_hv x)) i) (fdiv (l1_lv x i) (l1_hv x i)).
Proof. reflexivity. Qed.

Lemma gen_abstract (hv lv : vec) (F : dwv) i (h l a b : f64) :
  hv i = h -> lv i = l -> (fst F i, snd F i) = (a, b) ->
  add_f64_64 (fst F i) (snd F i) (fdiv (lv i) (hv i)) = add_f64_64 a b (fdiv l h).
Proof.
  intros Hh Hl E. pose proof (f_equal fst E) as Ea. pose proof (f_equal snd E) as Eb. cbn [fst snd] in Ea, Eb.
  rewrite Ea, Eb, Hh, Hl. reflexivity.
Qed.

Lemma gen_value (x h l : f64) (a b : f64) :
  LnAccurate.split x = (h, l) -> lf_ln_fast_value h = (a, b) ->
  lf_ln1p_general_value x = add_f64_64 a b (fdiv l h).
Proof.
  intros Sp LV. unfold lf_ln1p_general_value. rewrite Sp, LV. reflexivity.
Qed.

Lemma l1_fb_general fma x i : finite (x i) -> (-1 < B (x i))%R ->
  LnAccurate.small7 (x i) = false ->
  (fst (l1_fb fma x) i, snd (l1_fb fma x) i) = lf_ln1p_general_value (x i).
Proof.
  intros Fx Gt S7.
  assert (Sm : l1_small x i = false)
    by (unfold l1_small, vlt, vabs, vsplat; rewrite l1_small_eq by exact Fx; exact S7).
  pose proof (l1_split_lane x i S7 Fx) as SL.
  pose proof (LnAccurate.split_ok (x i) Fx Gt) as SO.
  destruct (LnAccurate.split (x i)) as [h l] eqn:Sp.
  pose proof (f_equal fst SL) as Hh. pose proof (f_equal snd SL) as Hl. cbn [fst snd] in Hh, Hl. clear SL.
  destruct SO as [Fh [Fl [Sum [Ph _]]]].
  pose proof (ll_fb_ln_ok fma (l1_hv x) i ltac:(rewrite Hh; exact Fh) ltac:(rewrite Hh; exact Ph)) as FB.
  rewrite Hh in FB.
  destruct (lf_ln_fast_value h) as [a b] eqn:LV.
  rewrite (l1_fb_pick fma x i Sm), (l1_genv_lane fma x i).
  rewrite (gen_value (x i) h l a b Sp LV).
  exact (gen_abstract (l1_hv x) (l1_lv x) (ll_fb_ln fma (l1_hv x)) i h l a b Hh Hl FB).
Qed.

Lemma l1_fb_ok fma x i : finite (x i) -> (-1 < B (x i))%R -> (bpow radix2 (-54) <= Rabs (B (x i)))%R ->
  (fst (l1_fb fma x) i, snd (l1_fb fma x) i) = lf_ln1p_fast_value (x i).
Proof.
  intros Fx Gt Ge. unfold lf_ln1p_fast_value.
  destruct (LnAccurate.small7 (x i)) eqn:S7.
  - exact (l1_fb_small fma x i Fx Gt Ge S7).
  - exact (l1_fb_general fma x i Fx Gt S7).
Qed.

(** * The acceptance test *)

Lemma ln1p_accept x : finite x -> (-1 < B x)%R -> (bpow radix2 (-54) <= Rabs (B x))%R ->
  let '(h, l) := lf_ln1p_fast_value x in
  lane_relative h l lf_eps = match lf_ln1p_fast x with Some _ => true | None => false end.
Proof.
  intros Fx Gt Ge.
  pose proof (lf_ln1p_fast_value_ok x Fx Gt Ge) as V. pose proof (ln1p_away (B x) Gt Ge) as Away.
  unfold lf_ln1p_fast. destruct (lf_ln1p_fast_value x) as [h l].
  destruct V as [Fh [Fl [Dw [Ah [Al E]]]]].
  rewrite (lane_relative_eq h l lf_eps Fh).
  - reflexivity.
  - assert (Lo : (bpow radix2 (-56) <= Rabs (B h + B l))%R).
    { set (v := (B h + B l)%R) in *.
      assert (T : (Rabs (ln (1 + B x)) <= Rabs v + Rabs (v - ln (1 + B x)))%R).
      { replace (ln (1 + B x)) with (v + (ln (1 + B x) - v))%R at 1 by ring.
        eapply Rle_trans; [apply Rabs_triang | ]. rewrite (Rabs_minus_sym (ln (1 + B x)) v). lra. }
      assert (P : (/ 2 ^ 63 <= / 2)%R) by (interval with (i_prec 64)).
      assert (B55 : (bpow radix2 (-55) = 2 * bpow radix2 (-56))%R).
      { replace (-55)%Z with (-56 + 1)%Z by reflexivity. rewrite bpow_plus. change (bpow radix2 1) with 2%R. ring. }
      pose proof (Rabs_pos (ln (1 + B x))). pose proof (Rabs_pos v).
      assert (E' : (Rabs (v - ln (1 + B x)) <= / 2 ^ 63 * Rabs (ln (1 + B x)))%R) by exact E.
      nra. }
    apply Rle_trans with (bpow radix2 (-56)); [apply bpow_le; lia | ].
    rewrite Dw. apply rnd_lower; [apply fmt_pow; lia | apply bpow_ge_0 | exact Lo].
  - apply Rle_lt_trans with 2048%R; [exact Ah | ].
    apply Rlt_le_trans with (bpow radix2 12); [bpow_num; lra | apply bpow_le; lia].
Qed.

Lemma ln1p_cold x a b : finite x -> (-1 < B x)%R -> (bpow radix2 (-54) <= Rabs (B x))%R ->
  (a, b) = lf_ln1p_fast_value x ->
  (if lane_relative a b lf_eps then a else Q128.to_f64 (LnAccurate.ln_1p_acc x)) =
  match lf_ln1p_fast x with Some y => y | None => Q128.to_f64 (LnAccurate.ln_1p_acc x) end.
Proof.
  intros Fx Gt Ge E. pose proof (ln1p_accept x Fx Gt Ge) as FA.
  unfold lf_ln1p_fast in FA |- *. rewrite <- E in FA |- *. cbv iota in FA |- *.
  rewrite FA. destruct (decide_with a b lf_eps) as [v | ] eqn:D; [ | reflexivity].
  symmetry. exact (decide_with_hi _ _ _ _ D).
Qed.

Lemma ln1p_reference_fast x : finite x -> (-1 < B x)%R -> Exp2.flt (b64_abs x) lf_tiny = false ->
  ln1p_reference_entry x =
  match lf_ln1p_fast x with Some y => y | None => Q128.to_f64 (LnAccurate.ln_1p_acc x) end.
Proof.
  intros Fx Gt T. destruct (lf_finite_screens x Fx) as [Nan Inf].
  destruct lf_minus_one_ok as [Fm Vm].
  assert (Neg : Exp2.flt x lf_minus_one = false) by (apply (proj2 (Exp2.flt_false _ _ Fx Fm)); rewrite Vm; lra).
  assert (Minus : lf_eq x lf_minus_one = false) by (apply lf_not_eq; try assumption; rewrite Vm; lra).
  unfold ln1p_reference_entry. rewrite Nan, Neg, Minus, Inf, T. reflexivity.
Qed.

(** * The lanes the scalar function finishes *)

Definition l1_special (x : f64) : bool :=
  orb (negb (andb (flt l1_minus_one x) (flt x ll_inf))) (flt (b64_abs x) lf_tiny).

Lemma l1_nonspecial x : l1_special x = false ->
  finite x /\ (-1 < B x)%R /\ (bpow radix2 (-54) <= Rabs (B x))%R /\ Exp2.flt (b64_abs x) lf_tiny = false.
Proof.
  destruct lf_tiny_ok as [Ft Vt]. destruct l1_minus_one_ok as [Fm Vm].
  unfold l1_special. rewrite orb_false_iff, negb_false_iff, andb_true_iff. intros [[A B1] T].
  assert (Fx : finite x).
  { destruct x as [s | s | s pl Hpl | s mx ex Hx]; try reflexivity; exfalso.
    - destruct s; vm_compute in A, B1; congruence.
    - vm_compute in A, B1; congruence. }
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
  rewrite (flt_iff _ _ Fm Fx), Vm in A.
  assert (Tg : (B lf_tiny <= B (b64_abs x))%R).
  { destruct (Rle_lt_dec (B lf_tiny) (B (b64_abs x))) as [L | L]; [exact L | exfalso].
    pose proof (proj2 (flt_iff _ _ Fa Ft) L) as Tr. rewrite Tr in T. discriminate. }
  rewrite B_abs, Vt in Tg.
  repeat split; [exact Fx | exact A | | ].
  - apply Rle_trans with (2 := Tg). interval with (i_prec 100).
  - apply (proj2 (Exp2.flt_false _ _ Fa Ft)). rewrite B_abs, Vt. exact Tg.
Qed.

(** * The lane kernel *)

Definition l1_xs (x : vec) : vec := vselect (l1_mask x) x (vsplat Ln1pReduction.c_one).
Definition l1_dec (x : vec) : vmask :=
  let '(s, lo, eps) := l1_stage (l1_xs x) in ll_decided s lo eps.
Definition l1_lb (x : vec) : vec :=
  let '(s, lo, eps) := l1_stage (l1_xs x) in ll_lb s lo eps.
Definition l1_after_b (xi : f64) : option f64 := if b_screen xi then stage_b xi else None.
Definition l1_open (x : vec) : vmask := fun j =>
  andb (negb (andb (l1_mask x j) (l1_dec x j)))
       (match l1_after_b (x j) with Some _ => false | None => negb (l1_special (x j)) end).

(** The word lane [i] returns; [vp] says the vector fallback runs. *)
Definition ln1p_out (fma vp : bool) (x : vec) (i : nat) : f64 :=
  if andb (l1_mask x i) (l1_dec x i) then l1_lb x i
  else match l1_after_b (x i) with
       | Some y => y
       | None =>
         if l1_special (x i) then ln1p_reference_entry (x i)
         else if vp then
           (let fb := l1_fb fma (vselect (l1_open x) x (vsplat Ln1pReduction.c_one)) in
            if ll_relative fb lf_eps i then fst fb i else Q128.to_f64 (LnAccurate.ln_1p_acc (x i)))
         else ln1p_reference_entry (x i)
       end.

Lemma l1_dec_ok x i v : l1_mask x i = true ->
  ((l1_dec x i = true /\ l1_lb x i = v) <-> stage_h (x i) = Some v).
Proof.
  intros M. pose proof (proj1 (l1_mask_iff x i) M) as HS.
  assert (Xi : l1_xs x i = x i) by (unfold l1_xs, vselect; rewrite M; reflexivity).
  pose proof (l1_stage_decide (l1_xs x) i v ltac:(rewrite Xi; exact HS)) as D.
  rewrite Xi in D. unfold l1_dec, l1_lb.
  destruct (l1_stage (l1_xs x)) as [[s lo] eps]. exact D.
Qed.

Lemma l1_entry_h x v : h_screen x = true -> stage_h x = Some v -> ln1p_entry x = v.
Proof. intros Hs Sh. unfold ln1p_entry, ln_1p_stages. rewrite Hs, Sh. reflexivity. Qed.

Lemma l1_entry_nh x : (if h_screen x then stage_h x else None) = None ->
  ln1p_entry x = match l1_after_b x with Some y => y | None => ln1p_reference_entry x end.
Proof.
  intros H. unfold ln1p_entry, ln_1p_stages, l1_after_b. rewrite H.
  destruct (if b_screen x then stage_b x else None); reflexivity.
Qed.

Theorem ln1p_lanes_ok fma vp (x : vec) i : ln1p_out fma vp x i = ln1p_entry (x i).
Proof.
  unfold ln1p_out.
  destruct (andb (l1_mask x i) (l1_dec x i)) eqn:MD.
  - apply andb_true_iff in MD as [M D].
    pose proof (proj1 (l1_dec_ok x i (l1_lb x i) M) (conj D eq_refl)) as Sh.
    symmetry. exact (l1_entry_h (x i) _ (proj1 (l1_mask_iff x i) M) Sh).
  - assert (SH : (if h_screen (x i) then stage_h (x i) else None) = None).
    { destruct (h_screen (x i)) eqn:Hs; [ | reflexivity].
      assert (M : l1_mask x i = true) by (apply l1_mask_iff; exact Hs).
      rewrite M, Bool.andb_true_l in MD.
      destruct (stage_h (x i)) as [v | ] eqn:Sv; [exfalso | reflexivity].
      destruct (proj2 (l1_dec_ok x i v M) Sv) as [D _]. congruence. }
    rewrite (l1_entry_nh (x i) SH).
    destruct (l1_after_b (x i)) as [y | ] eqn:AB; [reflexivity | ].
    destruct (l1_special (x i)) eqn:Sp; [reflexivity | ].
    destruct vp; [ | reflexivity].
    destruct (l1_nonspecial _ Sp) as [Fx [Gt [Ge T]]].
    assert (Xo : vselect (l1_open x) x (vsplat Ln1pReduction.c_one) i = x i).
    { unfold vselect, l1_open. rewrite MD, AB, Sp. reflexivity. }
    pose proof (l1_fb_ok fma (vselect (l1_open x) x (vsplat Ln1pReduction.c_one)) i) as FB.
    rewrite Xo in FB. specialize (FB Fx Gt Ge).
    rewrite (ln1p_reference_fast (x i) Fx Gt T).
    cbv zeta. rewrite ll_relative_lane.
    exact (ln1p_cold (x i) _ _ Fx Gt Ge FB).
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem ln1p_slice_ok fma vp pad plan xs :
  LaneDriver.drive (ln1p_entry) pad
    (fun _ x => ln1p_out fma vp x) plan xs
  = List.map (ln1p_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i _. apply ln1p_lanes_ok.
Qed.
