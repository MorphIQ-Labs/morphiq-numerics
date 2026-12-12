(** Stage B's value on lanes (crates/morphiq-numerics/src/ln/lanes/stage_b.rs,
    [value]), the first two words [stages::stage_b_parts] returns, for composed
    kernels such as the normal log-cdf's complement.  The model follows the
    lane code operation for operation; the statements below say that on every
    lane the words are the scalar [stage_b_parts] words for the lane's own
    argument, wherever the screen [2^-54 <= |x|], [-1 < x < 2^1020] holds. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Encodings Grid RoundingTest LaneModel LaneInt LaneDw LaneTwoProd.
From Interval Require Import Tactic.
Require Import Ln1pCheck Ln1pTables Ln1pReduction Ln1pStageB Ln1pLemmas Ln1pScreen LaneLn LaneLnTop LaneLn1p.
Open Scope Z_scope.

(** The lane model *)

Definition sb_point001 : f64 := b64_of_bits 4562254508917369340.
Definition sb_quarter : f64 := b64_of_bits 4598175219545276416.

Definition vhorner_b (z : vec) : vec :=
  let a := vadd (vmul z (vsplat (st_bc 5))) (vsplat (st_bc 4)) in
  let a := vadd (vmul z a) (vsplat (st_bc 3)) in
  let a := vadd (vmul z a) (vsplat (st_bc 2)) in
  let a := vadd (vmul z a) (vsplat (st_bc 1)) in
  vadd (vmul z a) (vsplat (st_bc 0)).

Section StageBLane.
Variable fma : bool.
Variable x : vec.

Definition sb_small : vmask := vlt (vabs x) (vsplat c_two_m9).

(** The small-argument branch. *)
Definition sb_z : vec := vselect sb_small x (vsplat sb_point001).
Definition sb_pp : vec * vec := vtwo_prod fma sb_z sb_z.
Definition sb_m : vec := vmul (vsplat c_mhalf) (fst sb_pp).
Definition sb_s : vec := vadd sb_z sb_m.
Definition sb_e1 : vec := vsub sb_m (vsub sb_s sb_z).
Definition sb_tail : vec := vmul (vmul sb_z (fst sb_pp)) (vhorner_b sb_z).
Definition sb_small_lo : vec := vadd sb_e1 (vadd (vmul (vsplat c_mhalf) (snd sb_pp)) sb_tail).

(** The table branch. *)
Definition sb_x : vec := vselect sb_small (vsplat sb_quarter) x.
Definition sb_big : vmask := vle (vsplat c_two_53) sb_x.
Definition sb_s0 : vec := vadd (vsplat c_one) sb_x.
Definition sb_l0 : vec := vsub sb_x (vsub sb_s0 (vsplat c_one)).
Definition sb_h : vec := vselect sb_big sb_x sb_s0.
Definition sb_l : vec := vselect sb_big (vsplat c_one) sb_l0.
Definition sb_hb : words := vto_bits sb_h.
Definition sb_u : words := vsub_u sb_hb (usplat st_off).
Definition sb_ix : words := vand_u (vshr_u sb_u 43) (usplat 511).
Definition sb_ef : vec := fun i => of_int (rd_e (sb_hb i)).
Definition sb_rs : vec :=
  vto_float (vsub_u (vto_bits (l1_gather st_r sb_ix)) (vand_u sb_u (usplat ll_not_fraction))).
Definition sb_hh : vec := vto_float (vand_u sb_hb (usplat ll_not_1023)).
Definition sb_hl : vec := vsub sb_h sb_hh.
Definition sb_zt : vec := vadd (vsub (vmul sb_hh sb_rs) (vsplat c_one)) (vmul sb_hl sb_rs).
Definition sb_lr : vec := vmul sb_l sb_rs.
Definition sb_ln1 : vec := vadd (vmul sb_ef (vsplat st_l1)) (l1_gather st_th sb_ix).
Definition sb_ln0 : vec := vadd (vmul sb_ef (vsplat st_l0)) (l1_gather st_tl sb_ix).
Definition sb_pt : vec * vec := vtwo_prod fma sb_zt sb_zt.
Definition sb_s1 : vec := vadd sb_ln1 sb_zt.
Definition sb_te1 : vec := vsub sb_zt (vsub sb_s1 sb_ln1).
Definition sb_tm : vec := vmul (vsplat c_mhalf) (fst sb_pt).
Definition sb_ts : vec := vadd sb_s1 sb_tm.
Definition sb_te2 : vec := vsub sb_tm (vsub sb_ts sb_s1).
Definition sb_zp : vec := vmul sb_zt (fst sb_pt).
Definition sb_ttail : vec := vmul sb_zp (vhorner_b sb_zt).
Definition sb_lrt : vec := vmul sb_lr (vsub (vadd (vsub (vsplat c_one) sb_zt) (fst sb_pt)) sb_zp).
Definition sb_tlo : vec :=
  vadd (vadd sb_te1 sb_te2)
       (vadd (vadd sb_ln0 sb_lrt) (vadd (vmul (vsplat c_mhalf) (snd sb_pt)) sb_ttail)).

Definition stage_b_value : dwv :=
  (vselect sb_small sb_s sb_ts, vselect sb_small sb_small_lo sb_tlo).

End StageBLane.

(** * The lane's fields are the scalar's *)

Lemma rd_u_range_g hb : 0 <= rd_u hb < 2 ^ 64.
Proof. unfold rd_u. apply Z.mod_pos_bound. lia. Qed.

Section Fields.
Variable x : vec.
Variable i : nat.
Variable h : f64.
Hypothesis Hh : sb_h x i = h.
Local Notation hb := (bits_of_b64 h).

Lemma sb_hb_eq : sb_hb x i = hb.
Proof. unfold sb_hb, vto_bits. rewrite Hh. reflexivity. Qed.

Lemma sb_u_eq : sb_u x i = rd_u hb.
Proof. unfold sb_u, vsub_u, usplat, rd_u. rewrite sb_hb_eq. reflexivity. Qed.

Lemma sb_ix_eq : sb_ix x i = Z.of_nat (rd_i hb).
Proof.
  unfold sb_ix, vand_u, vshr_u, usplat. rewrite sb_u_eq. unfold rd_i. rewrite Z2Nat.id; [reflexivity | ].
  apply Z.land_nonneg. right. lia.
Qed.

Lemma sb_gather_ix {A} (t : nat -> A) : l1_gather t (sb_ix x) i = t (rd_i hb).
Proof. unfold l1_gather. rewrite sb_ix_eq, Nat2Z.id. reflexivity. Qed.

Lemma sb_rs_ok : (rd_i hb < 512)%nat -> sb_rs x i = rd_rs hb.
Proof.
  intros N. unfold sb_rs, vto_float, vsub_u, vto_bits, vand_u, usplat.
  rewrite sb_gather_ix, sb_u_eq. unfold rd_rs.
  destruct (ll_entry _ N) as [_ [_ [R _]]]. cbv zeta in R.
  unfold st_r. rewrite (bits_roundtrip _ R). f_equal.
  change two64 with (2 ^ 64). rewrite ll_not_fraction_eq.
  rewrite (l1_rs_eq (rd_u hb) _ (rd_u_range_g hb)). unfold rd_e. reflexivity.
Qed.

Lemma sb_hh_eq : sb_hh x i = rd_hh hb.
Proof.
  unfold sb_hh, vto_float, vand_u, usplat, rd_hh. rewrite sb_hb_eq. rewrite ll_not_1023_eq.
  rewrite (land_lnot_1023 _ (bits_range _)). reflexivity.
Qed.

Lemma sb_z_ok : (rd_i hb < 512)%nat -> sb_zt x i = rd_z h.
Proof.
  intros N. unfold sb_zt, vadd, vsub, vmul, vsplat. rewrite sb_rs_ok by exact N.
  unfold sb_hl, vsub. rewrite sb_hh_eq, Hh. reflexivity.
Qed.
End Fields.

Local Opaque fadd fsub fmul two_prod64.
Open Scope R_scope.

(** The table branch: the lane's words are [stage_b_core]'s. *)
Lemma sb_table_lane fma x i h l : finite h -> bpow radix2 (-53) <= B h <= bpow radix2 1020 ->
  sb_h x i = h -> sb_l x i = l ->
  (sb_ts fma x i, sb_tlo fma x i) = let '(s, lo, _) := stage_b_core h l in (s, lo).
Proof.
  intros Fh Hr Hh Hl.
  unfold stage_b_core. cbv zeta.
  pose proof (reduce_ok h Fh Hr) as RD. cbv zeta in RD.
  destruct RD as (Er & Hi & RR & Yr & Yi & Frs & Brs & Fz & Bz & Zg & Zex & _).
  destruct Zex as [zi [Zi [Zz _]]].
  set (hb := bits_of_b64 h) in *.
  assert (Ez : sb_zt x i = rd_z h) by (apply (sb_z_ok x i h Hh); exact Hi).
  assert (Ers : sb_rs x i = rd_rs hb) by (apply (sb_rs_ok x i h Hh); exact Hi).
  assert (Eef : sb_ef x i = of_int (rd_e hb)) by (unfold sb_ef; rewrite (sb_hb_eq x i h Hh); reflexivity).
  assert (Ethi : l1_gather st_th (sb_ix x) i = st_th (rd_i hb)) by (apply (sb_gather_ix x i h Hh)).
  assert (Etli : l1_gather st_tl (sb_ix x) i = st_tl (rd_i hb)) by (apply (sb_gather_ix x i h Hh)).
  set (z := rd_z h) in *.
  assert (Domz : in_two_prod_domain (B z) (B z)).
  { unfold in_two_prod_domain. destruct Zg as [Z0 | Zg']; [left; rewrite Z0; ring | right].
    rewrite Rabs_mult. apply Rle_trans with (bpow radix2 (-62) * bpow radix2 (-62));
      [rewrite <- bpow_plus; apply bpow_le; lia | apply Rmult_le_compat; try apply bpow_ge_0; exact Zg']. }
  assert (Zb : Rabs (B z) <= bpow radix2 (-9)) by (apply Rle_trans with zi; [exact Zz | apply Rle_trans with (/ 2 ^ 9); [exact Zi | change (bpow radix2 (-9)) with (/ 512); simpl; lra]]).
  pose proof (vtwo_prod_snd fma (-9) (-9) (sb_zt x) (sb_zt x) i) as SP.
  assert (Sp : snd (vtwo_prod fma (sb_zt x) (sb_zt x)) i = snd (two_prod64 z z)).
  { rewrite Ez in SP. exact (SP Fz Fz Zb Zb ltac:(lia) ltac:(lia) ltac:(lia) Domz). }
  pose proof (two_prod64_fst z z) as PF.
  destruct (two_prod64 z z) as [p pl] eqn:TP. cbn [fst snd] in PF, Sp. subst p.
  pose proof (vtwo_prod_fst fma (sb_zt x) (sb_zt x) i) as Fs.
  cbv [sb_ts sb_tlo sb_s1 sb_te1 sb_tm sb_te2 sb_zp sb_ttail sb_lrt sb_ln1 sb_ln0 sb_lr sb_pt vhorner_b vadd vsub vmul vsplat].
  rewrite Fs, Sp, Ez, Ers, Eef, Ethi, Etli, Hl.
  cbv beta iota zeta. reflexivity.
Qed.

(** The small branch. *)
Lemma sb_small_lane fma x i : finite (x i) -> bpow radix2 (-54) <= Rabs (B (x i)) <= bpow radix2 (-9) ->
  sb_small x i = true ->
  (sb_s fma x i, sb_small_lo fma x i) = let '(s, lo, _) := stage_b_small_parts (x i) in (s, lo).
Proof.
  intros Fx [Xl Xu] Sm.
  assert (Ez : sb_z x i = x i) by (unfold sb_z, vselect; rewrite Sm; reflexivity).
  assert (Dom : in_two_prod_domain (B (x i)) (B (x i))).
  { unfold in_two_prod_domain. right. rewrite Rabs_mult.
    apply Rle_trans with (bpow radix2 (-54) * bpow radix2 (-54));
      [rewrite <- bpow_plus; apply bpow_le; lia | apply Rmult_le_compat; try apply bpow_ge_0; exact Xl]. }
  pose proof (vtwo_prod_snd fma (-9) (-9) (sb_z x) (sb_z x) i) as SP.
  rewrite Ez in SP.
  assert (Sp : snd (vtwo_prod fma (sb_z x) (sb_z x)) i = snd (two_prod64 (x i) (x i))).
  { exact (SP Fx Fx Xu Xu ltac:(lia) ltac:(lia) ltac:(lia) Dom). }
  pose proof (vtwo_prod_fst fma (sb_z x) (sb_z x) i) as Fs. rewrite Ez in Fs.
  pose proof (two_prod64_fst (x i) (x i)) as PF.
  unfold stage_b_small_parts.
  destruct (two_prod64 (x i) (x i)) as [p pl] eqn:TP. cbn [fst snd] in PF, Sp. subst p.
  cbv [sb_s sb_small_lo sb_e1 sb_m sb_tail sb_pp vhorner_b vadd vsub vmul vsplat].
  rewrite Fs, Sp, Ez. cbv beta iota zeta. reflexivity.
Qed.

(** The table branch from the argument: the split, then the core. *)
Lemma sb_table_top fma x i : finite (x i) -> -1 < B (x i) < bpow radix2 1020 -> sb_small x i = false ->
  (sb_ts fma x i, sb_tlo fma x i) = let '(s, lo, _) := stage_b_table_parts (x i) in (s, lo).
Proof.
  intros Fx Hr Sm.
  destruct c_two_53_ok as [F53 B53].
  pose proof (b_split (x i) Fx Hr) as SP. cbv zeta in SP.
  set (big0 := match Bcompare 53 1024 (x i) c_two_53 with Some Lt => false | _ => true end) in *.
  destruct SP as [Fh [Fl [Sum [Hb [Lb _]]]]].
  assert (Xi : sb_x x i = x i) by (unfold sb_x, vselect; rewrite Sm; reflexivity).
  assert (Bg : sb_big x i = big0).
  { unfold sb_big, vle, vsplat. rewrite Xi.
    pose proof (fle_iff c_two_53 (x i) F53 Fx) as Fe. rewrite B53 in Fe.
    unfold big0. rewrite (Bcompare_correct 53 1024 (x i) c_two_53 Fx F53), B53.
    destruct (Rcompare_spec (B (x i)) (bpow radix2 53)) as [L | E | G]; cbv beta iota;
      destruct (fle c_two_53 (x i)); destruct Fe as [Fe1 Fe2]; try reflexivity.
    - pose proof (Fe1 eq_refl); lra.
    - exfalso; assert (bpow radix2 53 <= B (x i)) by lra; pose proof (Fe2 H); discriminate.
    - exfalso; assert (bpow radix2 53 <= B (x i)) by lra; pose proof (Fe2 H); discriminate. }
  assert (S0 : sb_s0 x i = split_s0 (x i)) by (unfold sb_s0, vadd, vsplat, split_s0; rewrite Xi; reflexivity).
  assert (L0 : sb_l0 x i = split_l (x i)) by (unfold sb_l0, vsub, vsplat, split_l; rewrite Xi, S0; reflexivity).
  assert (Hh : sb_h x i = if big0 then x i else split_s0 (x i)).
  { unfold sb_h, vselect. rewrite Bg. destruct big0; [exact Xi | exact S0]. }
  assert (Hl : sb_l x i = if big0 then c_one else split_l (x i)).
  { unfold sb_l, vselect. rewrite Bg. destruct big0; [reflexivity | exact L0]. }
  pose proof (sb_table_lane fma x i _ _ Fh Hb Hh Hl) as T.
  unfold stage_b_table_parts. exact T.
Qed.

(** The lane's words are the scalar [stage_b_parts] words on every lane the screen lets through. *)
Theorem stage_b_value_ok fma x i : b_screen (x i) = true ->
  (fst (stage_b_value fma x) i, snd (stage_b_value fma x) i) =
  let '(s, lo, _) := stage_b_parts (x i) in (s, lo).
Proof.
  intros Sc. destruct (b_screen_ok _ Sc) as [Fx [Xl Xr]].
  destruct c_two_m9_ok as [F9 B9]. destruct c_two_53_ok as [F53 B53].
  pose proof (is_finite_Babs 53 1024 unop_nan_pl64 (x i)) as Fax. fold (b64_abs (x i)) in Fax. rewrite Fx in Fax.
  assert (Bax : B (b64_abs (x i)) = Rabs (B (x i))) by apply B_abs.
  assert (SmI : sb_small x i = flt (b64_abs (x i)) c_two_m9) by reflexivity.
  pose proof (flt_iff _ _ Fax F9) as Fl0. rewrite Bax, B9 in Fl0.
  assert (Fl : sb_small x i = true <-> Rabs (B (x i)) < bpow radix2 (-9)) by (rewrite SmI; exact Fl0).
  unfold stage_b_parts. rewrite (Bcompare_correct 53 1024 (b64_abs (x i)) c_two_m9 Fax F9), Bax, B9.
  unfold stage_b_value. cbn [fst snd].
  destruct (Rcompare_spec (Rabs (B (x i))) (bpow radix2 (-9))) as [L | E | G]; cbv beta iota.
  - assert (Sm : sb_small x i = true) by (apply Fl; exact L).
    unfold vselect. rewrite Sm.
    exact (sb_small_lane fma x i Fx (conj Xl (Rlt_le _ _ L)) Sm).
  - assert (Sm : sb_small x i = false).
    { destruct (sb_small x i) eqn:Q; [|reflexivity]. pose proof (proj1 Fl eq_refl); lra. }
    unfold vselect. rewrite Sm.
    exact (sb_table_top fma x i Fx (conj (proj1 Xr) (proj2 Xr)) Sm).
  - assert (Sm : sb_small x i = false).
    { destruct (sb_small x i) eqn:Q; [|reflexivity]. pose proof (proj1 Fl eq_refl); lra. }
    unfold vselect. rewrite Sm.
    exact (sb_table_top fma x i Fx (conj (proj1 Xr) (proj2 Xr)) Sm).
Qed.
