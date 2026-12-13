(** [atan2]'s lane kernel ([crates/morphiq-numerics/src/atan2/lanes.rs]): on every
    lane, the word it returns is [atan2_entry] of the lane's pair.

    A lane the screen rejects (a NaN, a zero or infinity, a larger magnitude
    outside [[2^-100, 2^900]], a ratio below [2^-900]) takes the scalar function's
    word, as does a lane the relative test does not accept. The others run the
    scaled double-word ratio, [atan]'s table and series and the angle's form on
    lanes, each lane's words the scalar's ([at_ratio_lane], [at_series_lane],
    [at_post_lane]); the relative test is the scalar rounding test on the
    angle's high word; and the sign of [y] is or'd into the encoding. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft IEEE64Sqrt Encodings Grid RoundingCore RoundingTest LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
From Interval Require Import Tactic.
Require Import Ln1pLemmas LnFastTables AsinTables AsinKernel AsinSqrtStep AsinSegment AsinNormal AsinRecip AsinSeriesSmall AsinSmall AsinPath AsinEntry
  Atan2Tables Atan2Kernel Atan2Ratio Atan2Segment Atan2SeriesSmall Atan2Fast Atan2FastPath Atan2Tiny
  Atan2Forms Atan2Approx Atan2Angle Atan2Angle2 Atan2Within LaneLn LaneLnTop LaneLn1p LaneAsin.
Import ListNotations.
Open Scope R_scope.

(** * The model *)

Section Lanes.
Variable fma : bool.

Definition at_row (i : vec) (k : nat) : vec :=
  fun j => aw (nth k (nth (Z.to_nat (Z.min (Z.max (asin_index (i j)) 1) 64 - 1)%Z) atan2_segments []) 0%Z).

Definition at_table (th tl c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : vec) : dwv :=
  let horner (cc rest : vec) := vadd cc (vmul th rest) in
  let g := horner c4 (horner c5 (horner c6 (horner c7 (horner c8 (horner c9 (horner c10 (horner c11 c12))))))) in
  let pp := vtwo_prod fma th c2 in
  let tail := vadd (vadd (snd pp) (vadd (vmul th c3) (vmul tl c2))) (vmul (vmul th th) g) in
  vadd_dw (vtwo_sum c0 c1) (vfast_two_sum (fst pp) tail).

Definition at_series (z : dwv) : dwv :=
  let zh := fst z in let zl := snd z in
  let i := vshare (as_i zh) in
  let below := vlt i (vsplat asin_half) in
  let z2 := vmul zh zh in
  let q (k : nat) := vsplat (aw (nth k atan2_poly0 0%Z)) in
  let p := vadd (q 0%nat) (vmul z2 (vadd (q 1%nat) (vmul z2 (vadd (q 2%nat) (vmul z2 (q 3%nat)))))) in
  let small := vadd_f64 (zh, zl) (vmul (vmul zh z2) p) in
  let t := vtwo_sum (vsub zh (vmul i (vsplat asin_inv64))) zl in
  let c := at_row i in
  let table := at_table (fst t) (snd t) (c 0%nat) (c 1%nat) (c 2%nat) (c 3%nat) (c 4%nat) (c 5%nat) (c 6%nat)
                 (c 7%nat) (c 8%nat) (c 9%nat) (c 10%nat) (c 11%nat) (c 12%nat) in
  (vselect below (fst small) (fst table), vselect below (snd small) (snd table)).
End Lanes.

(** * The series on lanes *)

Local Opaque fadd fsub fmul fdiv fsqrt two_sum64 add64 add_f64_64 two_prod64 fast_two_sum64 mul_f64_64 sub64.

Lemma bits_half_one n : (4602678819172646912 <= n <= 4607182418800017408)%Z ->
  finite (aw n) /\ 1 / 2 <= B (aw n) <= 1.
Proof.
  intros [L U]. destruct (Z.eq_dec n 4607182418800017408) as [E | N].
  - subst n. pose proof (bits_in_one_two 4607182418800017408 ltac:(lia)) as [F [B1 B2]]. split; [exact F | ].
    pose proof one_val as [V1 F1]. unfold asin_one in V1.
    assert (Bone : B (aw 4607182418800017408) = 1).
    { pose proof (join_val 0 1023 ltac:(lia) ltac:(lia)) as [F' V']. assert (E' : (join_bits 52 11 false 0 1023 = 4607182418800017408)%Z) by (rewrite join_eq; lia).
      rewrite E' in V'. unfold aw. rewrite V'. replace (1023 - 1075)%Z with (-52)%Z by reflexivity. replace (0 + 2 ^ 52)%Z with (2 ^ 52)%Z by lia.
      assert (P : bpow radix2 (-52) = / IZR (2 ^ 52)) by (bpow_num; reflexivity). rewrite P.
      assert (Hp : 0 < IZR (2 ^ 52)) by (apply IZR_lt; lia). field. lra. }
    rewrite Bone. split; lra.
  - set (m := (n - 4602678819172646912)%Z).
    assert (Hm : (0 <= m < 2 ^ 52)%Z) by (unfold m; lia).
    pose proof (join_val m 1022 Hm ltac:(lia)) as [F V].
    assert (E : (join_bits 52 11 false m 1022 = n)%Z) by (rewrite join_eq; unfold m; lia).
    rewrite E in F, V. unfold aw. split; [exact F | rewrite V].
    replace (1022 - 1075)%Z with (-53)%Z by reflexivity.
    assert (P : bpow radix2 (-53) = / IZR (2 ^ 53)) by (bpow_num; reflexivity). rewrite P.
    assert (H1 : (2 ^ 52 <= m + 2 ^ 52 < 2 ^ 53)%Z) by lia.
    assert (Hp : 0 < IZR (2 ^ 53)) by (apply IZR_lt; lia).
    split.
    + apply Rmult_le_reg_r with (IZR (2 ^ 53)); [exact Hp | ]. rewrite Rmult_assoc, Rinv_l by lra.
      rewrite Rmult_1_r. assert (E53 : IZR (2 ^ 53) = 2 * IZR (2 ^ 52)) by (rewrite <- mult_IZR; f_equal; reflexivity).
      replace (1 / 2 * IZR (2 ^ 53)) with (IZR (2 ^ 52)) by (rewrite E53; field).
      apply IZR_le. lia.
    + apply Rmult_le_reg_r with (IZR (2 ^ 53)); [exact Hp | ]. rewrite Rmult_assoc, Rinv_l by lra.
      rewrite Rmult_1_r, Rmult_1_l. apply IZR_le. lia.
Qed.

Lemma atan2_slopes : forallb (fun row =>
  (4602678819172646912 <=? nth 2 row 0)%Z && (nth 2 row 0 <=? 4607182418800017408)%Z) atan2_segments = true.
Proof. vm_compute. reflexivity. Qed.

Lemma atan2_segments_length : length atan2_segments = 64%nat.
Proof. reflexivity. Qed.

Lemma at_row_slope k : (1 <= k <= 64)%Z ->
  finite (aw (nth 2 (nth (Z.to_nat (k - 1)) atan2_segments []) 0%Z)) /\
  1 / 2 <= B (aw (nth 2 (nth (Z.to_nat (k - 1)) atan2_segments []) 0%Z)) <= 1.
Proof.
  intros Hk. pose proof atan2_slopes as S. rewrite forallb_forall in S.
  assert (In (nth (Z.to_nat (k - 1)) atan2_segments []) atan2_segments).
  { apply nth_In. rewrite atan2_segments_length. lia. }
  specialize (S _ H). apply andb_prop in S. destruct S as [S1 S2].
  apply Z.leb_le in S1. apply Z.leb_le in S2. apply bits_half_one. split; assumption.
Qed.

Lemma at_row_eq a j k kk : asin_index (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) = k -> (1 <= k <= 64)%Z ->
  at_row (vshare (as_i a)) kk j = aw (nth kk (nth (Z.to_nat (k - 1)) atan2_segments []) 0%Z).
Proof.
  intros Ix Hk. unfold at_row, vshare, as_i, vsub, vadd, vmul, vsplat. cbv beta. rewrite Ix.
  replace (Z.min (Z.max k 1) 64 - 1)%Z with (k - 1)%Z by lia. reflexivity.
Qed.

Lemma at_table_lane fma th tl c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 j :
  (fst (at_table fma th tl c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) j,
   snd (at_table fma th tl c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) j) =
  as_table_s (th j) (tl j) (c0 j) (c1 j) (c2 j) (c3 j) (c4 j) (c5 j) (c6 j) (c7 j) (c8 j) (c9 j) (c10 j) (c11 j) (c12 j)
    (fmul (th j) (c2 j)) (snd (vtwo_prod fma th c2) j).
Proof. reflexivity. Qed.

Lemma znearest_range64 y : / 2 < y -> y <= 64 -> (1 <= Znearest ne y <= 64)%Z.
Proof.
  intros L U. pose proof (Znearest_half ne y) as N. set (n := Znearest ne y) in *.
  apply Rabs_le_inv in N. destruct N as [N1 N2].
  assert (P : 0 < IZR n) by lra. assert (Q : IZR n < 65) by lra.
  apply lt_0_IZR in P. assert (Q' : (n < 65)%Z) by (apply lt_IZR; exact Q). lia.
Qed.

Lemma i_cases_a z : finite z -> bpow radix2 (-905) <= B z -> B z <= 1 ->
  let i := fsub (fadd (fmul z asin_64) asin_shifter) asin_shifter in
  (finite i /\ B i = 0 /\ asin_cmp i asin_zero = Some Eq) \/
  (exists k, (1 <= k <= 64)%Z /\ finite i /\ B i = IZR k /\ asin_cmp i asin_zero = Some Gt /\ asin_index i = k /\
    finite (fsub z (fmul i asin_inv64)) /\ B (fsub z (fmul i asin_inv64)) = B z - IZR k / 64 /\
    on_grid (-59) (B z - IZR k / 64) /\ Rabs (B z - IZR k / 64) <= / 128).
Proof.
  intros Fz L U. cbv zeta.
  destruct (Rle_or_lt (B z) (/ 128)) as [S | G].
  - left. assert (U7 : B z <= bpow radix2 (-7)) by (bpow_num; lra).
    pose proof (index_zero_a z Fz L U7) as C. destruct (cmp_zero_eq _ C) as [F0 B0].
    split; [exact F0 | split; [exact B0 | exact C]].
  - right. destruct (index_value z Fz ltac:(lra) U) as [Fi Bi].
    assert (Hr : (1 <= Znearest ne (B z * 64) <= 64)%Z) by (apply znearest_range64; lra).
    set (k := Znearest ne (B z * 64)) in *.
    destruct (segment_reduction_a z k Hr Fz ltac:(lra) U eq_refl) as [Cgt [Ix [Fa [Ea [Fs [Es [Gr Hd]]]]]]].
    exists k. repeat split; try assumption; lia.
Qed.

Lemma at_series_small fma a b j : finite (a j) -> finite (b j) ->
  asin_cmp (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) asin_zero = Some Eq ->
  B (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) = 0 ->
  finite (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) ->
  (fst (at_series fma (a, b)) j, snd (at_series fma (a, b)) j) = atan2_series (a j) (b j).
Proof.
  intros Fh Fl Ce B0 Fi.
  destruct half_val as [Bh Fhf].
  assert (Hb : vlt (vshare (as_i a)) (vsplat asin_half) j = true).
  { unfold vlt, flt, fcmp64, vsplat. change (vshare (as_i a) j) with (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter).
    rewrite (Bcompare_correct 53 1024 _ _ Fi Fhf), B0, Bh. rewrite (Rcompare_Lt 0 (/ 2) ltac:(lra)). reflexivity. }
  unfold at_series. cbv zeta. cbn [fst snd]. rewrite !vsel_t by exact Hb.
  unfold atan2_series. cbv zeta. rewrite Ce. cbv iota. reflexivity.
Qed.

Lemma at_series_table fma a b j k : (1 <= k <= 64)%Z -> finite (a j) -> finite (b j) ->
  Rabs (B (b j)) <= bpow radix2 (-53) -> on_grid (-211) (B (b j)) ->
  finite (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) ->
  B (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) = IZR k ->
  asin_cmp (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) asin_zero = Some Gt ->
  asin_index (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) = k ->
  finite (fsub (a j) (fmul (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) asin_inv64)) ->
  B (fsub (a j) (fmul (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) asin_inv64)) = B (a j) - IZR k / 64 ->
  on_grid (-59) (B (a j) - IZR k / 64) -> Rabs (B (a j) - IZR k / 64) <= / 128 ->
  (fst (at_series fma (a, b)) j, snd (at_series fma (a, b)) j) = atan2_series (a j) (b j).
Proof.
  intros Hk Fh Fl Hl Hg Fi Bi Cg Ix Fs Es Gr Hd.
  destruct half_val as [Bh Fhf].
  assert (Hb : vlt (vshare (as_i a)) (vsplat asin_half) j = false).
  { unfold vlt, flt, fcmp64, vsplat. change (vshare (as_i a) j) with (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter).
    rewrite (Bcompare_correct 53 1024 _ _ Fi Fhf), Bi, Bh.
    assert (H1 : 1 <= IZR k) by (apply IZR_le; lia).
    rewrite (Rcompare_Gt (IZR k) (/ 2) ltac:(lra)). reflexivity. }
  set (x' := fsub (a j) (fmul (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) asin_inv64)) in *.
  assert (Hx' : Rabs (B x') <= / 128) by (rewrite Es; exact Hd).
  assert (Hxn : on_grid (-59) (B x')) by (rewrite Es; exact Gr).
  pose proof (t_split_a x' (b j) Fs Fl Hx' Hxn Hl Hg) as TS.
  assert (TL : (fst (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b) j,
                snd (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b) j) = two_sum64 x' (b j))
    by exact (vtwo_sum_lane _ _ j).
  destruct (two_sum64 x' (b j)) as [th tl] eqn:Ets.
  destruct TS as [Fth [Ftl [Eth [Esum [Th [Tl2 [Tn Tl1]]]]]]].
  pose proof (f_equal fst TL) as TH. cbn [fst] in TH.
  destruct (at_row_slope k Hk) as [Fc Cb].
  rewrite <- (at_row_eq a j k 2%nat Ix ltac:(lia)) in Fc, Cb.
  assert (Bth : Rabs (B (fst (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b) j)) <= bpow radix2 (-6)).
  { rewrite TH. apply Rle_trans with 0.0078126; [exact Th | bpow_num; lra]. }
  assert (Bc : Rabs (B (at_row (vshare (as_i a)) 2%nat j)) <= bpow radix2 1).
  { rewrite Rabs_pos_eq by lra. change (bpow radix2 1) with 2. lra. }
  assert (Dom : in_two_prod_domain (B (fst (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b) j))
                                   (B (at_row (vshare (as_i a)) 2%nat j))).
  { rewrite TH. destruct Tn as [T0 | T9]; [left; rewrite T0; ring | right].
    rewrite Rabs_mult, (Rabs_pos_eq (B (at_row (vshare (as_i a)) 2%nat j))) by lra.
    assert (P899 : bpow radix2 (-899) = 2 * bpow radix2 (-900))
      by (replace (-899)%Z with (-900 + 1)%Z by reflexivity; rewrite bpow_plus; change (bpow radix2 1) with 2; ring).
    pose proof (bpow_gt_0 radix2 (-900)) as P900.
    apply Rle_trans with (bpow radix2 (-900)); [apply bpow_le; lia | ].
    destruct Cb as [Cb1 Cb2]. pose proof (Rabs_pos (B th)) as Pa. nra. }
  pose proof (vtwo_prod_snd fma (-6) 1 (fst (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b))
    (at_row (vshare (as_i a)) 2%nat) j ltac:(rewrite TH; exact Fth) Fc Bth Bc ltac:(lia) ltac:(lia) ltac:(lia) Dom) as SP.
  rewrite TH in SP.
  unfold at_series. cbv zeta. cbn [fst snd]. rewrite !vsel_f by exact Hb.
  rewrite at_table_lane. rewrite SP.
  pose proof (two_prod64_fst (fst (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b) j) (at_row (vshare (as_i a)) 2%nat j)) as PF.
  rewrite TH in PF |- *.
  pose proof (f_equal snd TL) as TL2. cbn [snd] in TL2.
  rewrite TL2.
  rewrite !(at_row_eq a j k _ Ix ltac:(lia)).
  unfold atan2_series. cbv zeta. rewrite Cg. cbv iota. rewrite Ix. unfold as_table_s.
  unfold x' in Ets. rewrite Ets. cbv iota zeta. simpl Z.to_nat. cbv [Pos.to_nat Pos.iter_op Nat.add].
  destruct (two_prod64 th (aw (nth 2 (nth (Z.to_nat (k - 1)) atan2_segments []) 0%Z))) as [ph pl] eqn:EP.
  rewrite (at_row_eq a j k 2%nat Ix ltac:(lia)) in PF. cbn [fst snd] in PF |- *. rewrite <- PF. rewrite EP. cbn [fst snd].
  reflexivity.
Qed.


Lemma at_series_lane fma a b j : finite (a j) -> finite (b j) -> bpow radix2 (-905) <= B (a j) -> B (a j) <= 1 ->
  Rabs (B (b j)) <= bpow radix2 (-53) -> (bpow radix2 (-7) < B (a j) -> on_grid (-211) (B (b j))) ->
  (fst (at_series fma (a, b)) j, snd (at_series fma (a, b)) j) = atan2_series (a j) (b j).
Proof.
  intros Fh Fl L U Hl Hg.
  destruct (i_cases_a (a j) Fh L U) as [[Fi [B0 Ce]] | [k [Hk [Fi [Bi [Cg [Ix [Fs [Es [Gr Hd]]]]]]]]]].
  - exact (at_series_small fma a b j Fh Fl Ce B0 Fi).
  - assert (G : on_grid (-211) (B (b j))).
    { apply Hg. destruct (Rle_or_lt (B (a j)) (bpow radix2 (-7))) as [S | S]; [exfalso | exact S].
      pose proof (index_zero_a (a j) Fh L S) as C. rewrite C in Cg. discriminate Cg. }
    exact (at_series_table fma a b j k Hk Fh Fl Hl G Fi Bi Cg Ix Fs Es Gr Hd).
Qed.

Lemma at_series_lane' fma z j : finite (fst z j) -> finite (snd z j) -> bpow radix2 (-905) <= B (fst z j) ->
  B (fst z j) <= 1 -> Rabs (B (snd z j)) <= bpow radix2 (-53) ->
  (bpow radix2 (-7) < B (fst z j) -> on_grid (-211) (B (snd z j))) ->
  (fst (at_series fma z) j, snd (at_series fma z) j) = atan2_series (fst z j) (snd z j).
Proof. destruct z as [A B]. exact (at_series_lane fma A B j). Qed.

(** * The ratio and the angle's forms *)

Definition at_two_m100 : f64 := aw 0x39b0000000000000.
Definition at_two_900 : f64 := aw 0x7830000000000000.
Definition at_tiny898 : f64 := aw 0x07d0000000000000.

Definition at_scale (d : vec) : vec :=
  vto_float (vsub_u (usplat (2046 * 2 ^ 52)) (vand_u (vto_bits d) (usplat 0x7ff0000000000000))).

Section Lanes2.
Variable fma : bool.

(** The scaled double-word quotient. *)
Definition at_ratio (n d : vec) : dwv :=
  let scale := at_scale d in
  let ns := vmul n scale in let ds := vmul d scale in
  let q := vdiv ns ds in
  let pe := vtwo_prod fma q ds in
  let residual := vsub (vsub ns (fst pe)) (snd pe) in
  vfast_two_sum q (vdiv residual ds).

(** The four forms. *)
Definition at_pi (hp : dwv) : dwv :=
  let cp := vtwo_prod fma (fst hp) (vsplat asin_two) in
  let t1 := vfast_two_sum (fst cp) (vmul (snd hp) (vsplat asin_two)) in
  vfast_two_sum (fst t1) (vadd (snd t1) (snd cp)).

Definition at_angle (phi : dwv) (minus_l plus_l pi_l : vmask) : dwv :=
  let hp := vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi))) in
  let minus := vadd_dw hp (avneg (fst phi), avneg (snd phi)) in
  let plus := vadd_dw hp phi in
  let pim := vadd_dw (at_pi hp) (avneg (fst phi), avneg (snd phi)) in
  let hi1 := vselect minus_l (fst minus) (fst phi) in
  let lo1 := vselect minus_l (snd minus) (snd phi) in
  let hi2 := vselect plus_l (fst plus) hi1 in
  let lo2 := vselect plus_l (snd plus) lo1 in
  (vselect pi_l (fst pim) hi2, vselect pi_l (snd pim) lo2).

Definition at_live (y x : vec) : vmask :=
  let a := vabs y in let b := vabs x in
  let swap := vlt b a in
  let n := vselect swap b a in
  let d := vselect swap a b in
  vand_m (vand_m (vand_m (vle (vsplat at_two_m100) d) (vle d (vsplat at_two_900)))
                 (vle (vmul d (vsplat at_tiny898)) n)) (vle n d).

Definition atan2_out (y x : vec) (i : nat) : f64 :=
  let a := vabs y in let b := vabs x in
  let swap := vlt b a in
  let n := vselect swap b a in
  let d := vselect swap a b in
  let live := at_live y x in
  let n' := vselect live n (vsplat asin_one) in
  let d' := vselect live d (vsplat asin_one) in
  let phi := at_series fma (at_ratio n' d') in
  let sign_bit := usplat asin_sign_bit in
  let negative := veq_u (vand_u (vto_bits x) sign_bit) sign_bit in
  let angle := at_angle phi (vand_m swap (vnot_m negative)) (vand_m swap negative) (vand_m (vnot_m swap) negative) in
  if andb (ll_relative angle atan2_eps i) (live i)
  then vto_float (vor_u (vto_bits (fst angle)) (vand_u (vto_bits y) sign_bit)) i
  else atan2_entry (y i) (x i).
End Lanes2.

(** * The scale *)

Lemma land_expmask n : (0 <= n < 2 ^ 63)%Z -> Z.land n 0x7ff0000000000000 = (n / 2 ^ 52 * 2 ^ 52)%Z.
Proof.
  intros H.
  assert (Hm : 0x7ff0000000000000%Z = Z.shiftl (Z.ones 11) 52) by reflexivity.
  apply Z.bits_inj_iff'. intros k Hk. rewrite Z.land_spec, Hm.
  destruct (Z_lt_ge_dec k 52) as [Lk | Gk].
  - rewrite Z.shiftl_spec_low by lia. rewrite andb_false_r.
    rewrite <- Z.shiftl_mul_pow2 by lia. rewrite Z.shiftl_spec_low by lia. reflexivity.
  - rewrite Z.shiftl_spec_high by lia. rewrite <- Z.shiftl_mul_pow2 by lia. rewrite Z.shiftl_spec_high by lia.
    rewrite Z.div_pow2_bits by lia. replace (k - 52 + 52)%Z with k by lia.
    destruct (Z_lt_ge_dec k 63) as [L63 | G63].
    + rewrite Z.testbit_ones_nonneg by lia.
      replace (k - 52 <? 11)%Z with true by (symmetry; apply Z.ltb_lt; lia). rewrite andb_true_r. reflexivity.
    + assert (Hf : Z.testbit n k = false).
      { apply Z.bits_above_log2; [lia | ]. destruct (Z.eq_dec n 0) as [Z0 | NZ]; [subst; simpl; lia | ].
        apply (proj1 (Z.log2_lt_pow2 n k ltac:(lia))). apply Z.lt_le_trans with (2 ^ 63)%Z; [lia | apply Z.pow_le_mono_r; lia]. }
      rewrite Hf. reflexivity.
Qed.

Lemma abs_bits_lt w : finite w -> B w <> 0 -> (0 <= bits_of_b64 (b64_abs w) < 2 ^ 63)%Z /\
  bits_of_b64 (b64_abs w) = Z.land (bits_of_b64 w) (asin_sign_bit - 1).
Proof.
  intros Fw Nz. rewrite (b64_abs_scalar w Fw Nz). unfold aw.
  assert (Hl : (0 <= Z.land (bits_of_b64 w) (asin_sign_bit - 1) < 2 ^ 63)%Z).
  { pose proof (AsinEntry.bits_range w) as Hr.
    assert (Hm : Z.land (bits_of_b64 w) (asin_sign_bit - 1) = (bits_of_b64 w mod 2 ^ 63)%Z)
      by (unfold asin_sign_bit; replace (2 ^ 63 - 1)%Z with (Z.ones 63) by reflexivity; apply Z.land_ones; lia).
    rewrite Hm. apply Z.mod_pos_bound. lia. }
  rewrite bits_roundtrip; [ | lia]. split; [exact Hl | reflexivity].
Qed.

(** The lane scale of a normal positive [d] is [2^-e] with [e = atan2_exponent d]. *)
Lemma at_scale_value j (d : vec) e : finite (d j) -> 0 < B (d j) -> (0 <= bits_of_b64 (d j) < 2 ^ 63)%Z ->
  atan2_exponent (d j) = e -> (-1022 <= e <= 1022)%Z ->
  at_scale d j = atan2_pow2 (- e).
Proof.
  intros Fd Pd Hb He Hr. unfold at_scale, vto_float, vsub_u, vand_u, vto_bits, usplat.
  unfold atan2_exponent in He.
  set (n := bits_of_b64 (d j)) in *.
  assert (Hsh : Z.shiftr n 52 = (n / 2 ^ 52)%Z) by (apply Z.shiftr_div_pow2; lia).
  rewrite Hsh in He.
  assert (Hlog : (Z.log2 (Z.land n (2 ^ 52 - 1)) <= 51)%Z).
  { assert (Hl : Z.land n (2 ^ 52 - 1) = (n mod 2 ^ 52)%Z)
      by (replace (2 ^ 52 - 1)%Z with (Z.ones 52) by reflexivity; apply Z.land_ones; lia).
    rewrite Hl. pose proof (Z.mod_pos_bound n (2 ^ 52) ltac:(lia)) as Hmb.
    set (r := (n mod 2 ^ 52)%Z) in *.
    destruct (Z.eq_dec r 0) as [Z0 | NZ]; [rewrite Z0; simpl; lia | ].
    assert (Hr0 : (0 < r)%Z) by lia.
    pose proof (proj1 (Z.log2_lt_pow2 r 52 Hr0) (proj2 Hmb)). lia. }
  destruct (n / 2 ^ 52 =? 0)%Z eqn:Hne; [exfalso; lia | ].
  assert (Hbd : (n / 2 ^ 52 < 2048)%Z) by (apply Z.div_lt_upper_bound; lia).
  rewrite land_expmask by lia. unfold two64.
  unfold atan2_pow2.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hmod : ((2046 * 2 ^ 52 - n / 2 ^ 52 * 2 ^ 52) mod 2 ^ 64 = 2046 * 2 ^ 52 - n / 2 ^ 52 * 2 ^ 52)%Z).
  { apply Z.mod_small. split; nia. }
  rewrite Hmod, <- He. unfold aw.
  assert (Eq : (2046 * 2 ^ 52 - n / 2 ^ 52 * 2 ^ 52)%Z = ((1023 + - (n / 2 ^ 52 - 1023)) * 2 ^ 52)%Z) by ring.
  rewrite Eq. reflexivity.
Qed.

(** * The ratio on lanes *)

Lemma at_ratio_lane fma n d j : finite (n j) -> finite (d j) -> 0 < B (n j) -> B (n j) <= B (d j) ->
  bpow radix2 (-100) <= B (d j) -> B (d j) <= bpow radix2 900 -> bpow radix2 (-900) * B (d j) <= B (n j) ->
  (0 <= bits_of_b64 (d j) < 2 ^ 63)%Z ->
  (fst (at_ratio fma n d) j, snd (at_ratio fma n d) j) = atan2_ratio (n j) (d j).
Proof.
  intros Fn Fd Pn Hnd Dlo Dhi Hq Hb.
  assert (Pd : 0 < B (d j)) by lra.
  destruct (exponent_ok (d j) Fd Pd) as [e [He [Hek [E1 E2]]]].
  assert (Elo : (-100 <= e)%Z).
  { destruct (Z_lt_ge_dec e (-100)) as [L | G]; [exfalso | lia].
    assert (bpow radix2 (e + 1) <= bpow radix2 (-100)) by (apply bpow_le; lia). lra. }
  assert (Ehi : (e <= 900)%Z).
  { destruct (Z_le_gt_dec e 900) as [L | G]; [exact L | exfalso].
    assert (bpow radix2 901 <= bpow radix2 e) by (apply bpow_le; lia).
    assert (bpow radix2 900 < bpow radix2 901) by (apply bpow_lt; lia). lra. }
  pose proof (at_scale_value j d e Fd Pd Hb He ltac:(lia)) as SC.
  pose proof (bpow_cancel e) as BC.
  assert (Pe : 0 < bpow radix2 e) by apply bpow_gt_0.
  assert (Pme : 0 < bpow radix2 (- e)) by apply bpow_gt_0.
  assert (E2e : bpow radix2 (e + 1) * bpow radix2 (- e) = 2).
  { rewrite <- bpow_plus. replace (e + 1 + - e)%Z with 1%Z by ring. reflexivity. }
  assert (Hdn : 1 <= B (d j) * bpow radix2 (- e) < 2).
  { split; [rewrite <- BC; apply Rmult_le_compat_r; lra | rewrite <- E2e; apply Rmult_lt_compat_r; lra]. }
  pose proof (bpow_gt_0 radix2 (-900)) as P900.
  assert (Hnn : bpow radix2 (-900) <= B (n j) * bpow radix2 (- e) <= 2).
  { destruct Hdn as [Hd1 Hd2]. split.
    - assert (H1 : bpow radix2 (-900) * (B (d j) * bpow radix2 (- e)) <= B (n j) * bpow radix2 (- e)).
      { replace (bpow radix2 (-900) * (B (d j) * bpow radix2 (- e))) with ((bpow radix2 (-900) * B (d j)) * bpow radix2 (- e)) by ring.
        apply Rmult_le_compat_r; [lra | exact Hq]. }
      nra.
    - nra. }
  assert (Hrg : (-1022 <= - e <= 1023)%Z) by lia.
  assert (B2 : 2 <= bpow radix2 1000) by (apply Rle_trans with (bpow radix2 1); [change (bpow radix2 1) with 2; lra | apply bpow_le; lia]).
  assert (P1022 : bpow radix2 (-1022) <= bpow radix2 (-900)) by (apply bpow_le; lia).
  destruct Hnn as [Hn1 Hn2]. destruct Hdn as [Hd1 Hd2].
  assert (P1022' : bpow radix2 (-1022) <= 1) by (apply Rle_trans with (bpow radix2 (-900)); [exact P1022 | apply Rle_trans with (bpow radix2 0); [apply bpow_le; lia | simpl; lra]]).
  assert (Hn3 : bpow radix2 (-1000) <= B (n j) * bpow radix2 (- e)) by (apply Rle_trans with (bpow radix2 (-900)); [apply bpow_le; lia | exact Hn1]).
  assert (Hd3 : bpow radix2 (-1000) <= B (d j) * bpow radix2 (- e)) by (apply Rle_trans with 1; [apply Rle_trans with (bpow radix2 (-900)); [apply bpow_le; lia | apply Rle_trans with (bpow radix2 0); [apply bpow_le; lia | simpl; lra]] | lra]).
  assert (Hn0 : 0 <= B (n j)) by lra.
  assert (Hnu : B (n j) * bpow radix2 (- e) <= bpow radix2 1000) by lra.
  assert (Hnl : bpow radix2 (-1022) <= B (n j) * bpow radix2 (- e)) by lra.
  assert (Hd0 : 0 <= B (d j)) by lra.
  assert (Hdu : B (d j) * bpow radix2 (- e) <= bpow radix2 1000) by lra.
  assert (Hdl : bpow radix2 (-1022) <= B (d j) * bpow radix2 (- e)) by lra.
  destruct (mul_pow2_exact (n j) (- e) Fn Hrg Hn0 Hnu (or_intror Hnl)) as [Fns Vns].
  destruct (mul_pow2_exact (d j) (- e) Fd Hrg Hd0 Hdu (or_intror Hdl)) as [Fds Vds].
  destruct (scale_exact (n j) e Fn ltac:(lra) ltac:(lia) Hn3 Hn2) as [Fsn Vsn].
  destruct (scale_exact (d j) e Fd ltac:(lra) ltac:(lia) Hd3 ltac:(lra)) as [Fsd Vsd].
  assert (NS : fmul (n j) (atan2_pow2 (- e)) = atan2_scale (n j) e) by (apply f64_ext; [rewrite Vns, Vsn; reflexivity | rewrite Vns; intro Z; lra]).
  assert (DS : fmul (d j) (atan2_pow2 (- e)) = atan2_scale (d j) e) by (apply f64_ext; [rewrite Vds, Vsd; reflexivity | rewrite Vds; intro Z; lra]).
  set (QV := vdiv (vmul n (at_scale d)) (vmul d (at_scale d))) in *.
  set (DV := vmul d (at_scale d)) in *.
  assert (QJ : QV j = fdiv (atan2_scale (n j) e) (atan2_scale (d j) e))
    by (unfold QV, DV, vdiv, vmul; cbv beta; rewrite SC, NS, DS; reflexivity).
  assert (DJ : DV j = atan2_scale (d j) e) by (unfold DV, vmul; cbv beta; rewrite SC, DS; reflexivity).
  assert (Tq : B (atan2_scale (n j) e) / B (atan2_scale (d j) e) = B (n j) / B (d j)).
  { rewrite Vsn, Vsd. field. split; lra. }
  assert (Hq1 : bpow radix2 (-900) <= B (n j) / B (d j) <= 1).
  { split.
    - apply Rmult_le_reg_r with (B (d j)); [exact Pd | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra.
    - apply Rmult_le_reg_r with (B (d j)); [exact Pd | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
  destruct (fdiv_ok 1 0 (atan2_scale (n j) e) (atan2_scale (d j) e) Fsn ltac:(rewrite Vsd; lra) ltac:(split; [lia | apply Z.pow_gt_1; lia])
    ltac:(lia) ltac:(apply Z.pow_gt_1; lia) ltac:(lia) ltac:(apply bnd0; rewrite Tq; rewrite Rabs_pos_eq by lra; change (IZR 1) with 1; lra)) as [Fq Bq].
  rewrite Tq in Bq.
  assert (Bq_lo : bpow radix2 (-900) <= B (fdiv (atan2_scale (n j) e) (atan2_scale (d j) e))) by (rewrite Bq; apply rndF_bpow_le; [lia | lra]).
  assert (Bq_hi : B (fdiv (atan2_scale (n j) e) (atan2_scale (d j) e)) <= 1).
  { rewrite Bq. apply Rle_trans with (bpow radix2 0); [ | simpl; lra]. apply round_le_generic; [exact _ | exact _ | apply fmt_bpow; lia | simpl; lra]. }
  assert (Dom : in_two_prod_domain (B (QV j)) (B (DV j))).
  { right. rewrite QJ, DJ, Vsd. rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-900)); nra).
    apply Rle_trans with (bpow radix2 (-900)); [apply bpow_le; lia | nra]. }
  pose proof (vtwo_prod_snd fma 0 1 QV DV j ltac:(rewrite QJ; exact Fq) ltac:(rewrite DJ; exact Fsd)
    ltac:(rewrite QJ, Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-900)); lra); change (bpow radix2 0) with 1; lra)
    ltac:(rewrite DJ, Vsd, Rabs_pos_eq by lra; change (bpow radix2 1) with 2; lra)
    ltac:(lia) ltac:(lia) ltac:(lia) Dom) as SP.
  rewrite QJ, DJ in SP.
  pose proof (two_prod64_fst (fdiv (atan2_scale (n j) e) (atan2_scale (d j) e)) (atan2_scale (d j) e)) as PF.
  assert (Sk : (fst (at_ratio fma n d) j, snd (at_ratio fma n d) j) =
    fast_two_sum64 (QV j) (fdiv (fsub (fsub (fmul (n j) (at_scale d j)) (fmul (QV j) (DV j))) (snd (vtwo_prod fma QV DV) j)) (DV j)))
    by reflexivity.
  rewrite Sk, SP, QJ, DJ, SC, NS.
  unfold atan2_ratio. rewrite He. cbv zeta.
  destruct (two_prod64 (fdiv (atan2_scale (n j) e) (atan2_scale (d j) e)) (atan2_scale (d j) e)) as [pp pe] eqn:EP.
  cbn [fst snd] in PF |- *. rewrite <- PF. reflexivity.
Qed.
(** * The forms on lanes *)

Definition at_y (hh hl ph pl : f64) (f : form) : f64 * f64 :=
  match f with
  | Phi => (ph, pl)
  | HalfPiMinus => sub64 hh hl ph pl
  | HalfPiPlus => add64 hh hl ph pl
  | PiMinus => let '(mh, ml) := mul_f64_64 hh hl asin_two in sub64 mh ml ph pl
  end.

Lemma atan2_post_y th tl f ph pl hh hl :
  atan2_series th tl = (ph, pl) -> two_sum64 (aw (fst atan2_half_pi)) (aw (snd atan2_half_pi)) = (hh, hl) ->
  fst (atan2_post th tl f) = at_y hh hl ph pl f.
Proof. intros Hs Hh. unfold atan2_post. rewrite Hs, Hh. destruct f; reflexivity. Qed.

Definition mask_form (m p q : bool) (f : form) : Prop :=
  match f with
  | Phi => m = false /\ p = false /\ q = false
  | HalfPiMinus => m = true /\ p = false /\ q = false
  | HalfPiPlus => m = false /\ p = true /\ q = false
  | PiMinus => m = false /\ p = false /\ q = true
  end.

Definition at_pi_s (hl ph pl : f64) : f64 * f64 :=
  let cl2 := fmul hl asin_two in
  let '(th, tl1) := fast_two_sum64 ph cl2 in
  fast_two_sum64 th (fadd tl1 pl).

Lemma at_pi_lane fma hp j : (fst (at_pi fma hp) j, snd (at_pi fma hp) j) =
  at_pi_s (snd hp j) (fmul (fst hp j) asin_two) (snd (vtwo_prod fma (fst hp) (vsplat asin_two)) j).
Proof. reflexivity. Qed.

Local Transparent mul_f64_64 sub64.

Lemma at_angle_lane fma phi ml pl_ pil j hh hl ph pl f :
  two_sum64 (aw (fst atan2_half_pi)) (aw (snd atan2_half_pi)) = (hh, hl) ->
  finite hh -> 1 <= B hh <= 2 ->
  fst phi j = ph -> snd phi j = pl -> mask_form (ml j) (pl_ j) (pil j) f ->
  (fst (at_angle fma phi ml pl_ pil) j, snd (at_angle fma phi ml pl_ pil) j) = at_y hh hl ph pl f.
Proof.
  intros Hh Fh Bh Ph Pl Mf. subst ph pl.
  assert (Hp : (fst (vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi)))) j,
                snd (vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi)))) j) = (hh, hl))
    by (rewrite <- Hh; exact (vtwo_sum_lane _ _ j)).
  assert (HH : fst (vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi)))) j = hh) by exact (f_equal fst Hp).
  assert (HL : snd (vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi)))) j = hl) by exact (f_equal snd Hp).
  assert (Pair : (fst (at_angle fma phi ml pl_ pil) j, snd (at_angle fma phi ml pl_ pil) j) =
    (vselect pil (fst (vadd_dw (at_pi fma (vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi)))))
        (avneg (fst phi), avneg (snd phi))))
       (vselect pl_ (fst (vadd_dw (vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi)))) phi))
          (vselect ml (fst (vadd_dw (vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi))))
             (avneg (fst phi), avneg (snd phi)))) (fst phi))) j,
     vselect pil (snd (vadd_dw (at_pi fma (vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi)))))
        (avneg (fst phi), avneg (snd phi))))
       (vselect pl_ (snd (vadd_dw (vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi)))) phi))
          (vselect ml (snd (vadd_dw (vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi))))
             (avneg (fst phi), avneg (snd phi)))) (snd phi))) j)) by reflexivity.
  rewrite Pair.
  set (HP := vtwo_sum (vsplat (aw (fst atan2_half_pi))) (vsplat (aw (snd atan2_half_pi)))) in *.
  set (NP := (avneg (fst phi), avneg (snd phi))) in *.
  assert (Lm : (fst (vadd_dw HP NP) j, snd (vadd_dw HP NP) j) = sub64 hh hl (fst phi j) (snd phi j)).
  { rewrite (vadd_dw_lane HP NP j). rewrite HH, HL. unfold NP, avneg, sub64, IEEE64Add.fneg. cbn [fst snd]. reflexivity. }
  assert (Lp : (fst (vadd_dw HP phi) j, snd (vadd_dw HP phi) j) = add64 hh hl (fst phi j) (snd phi j)).
  { rewrite (vadd_dw_lane HP phi j). rewrite HH, HL. reflexivity. }
  assert (Lpi : (fst (vadd_dw (at_pi fma HP) NP) j, snd (vadd_dw (at_pi fma HP) NP) j) =
                let '(mh, ml) := mul_f64_64 hh hl asin_two in sub64 mh ml (fst phi j) (snd phi j)).
  { rewrite (vadd_dw_lane (at_pi fma HP) NP j).
    assert (Pj : (fst (at_pi fma HP) j, snd (at_pi fma HP) j) =
      at_pi_s hl (fmul hh asin_two) (snd (vtwo_prod fma (fst HP) (vsplat asin_two)) j)).
    { rewrite at_pi_lane, HH, HL. reflexivity. }
    destruct two_val as [Bt Ft].
    assert (Dom : in_two_prod_domain (B (fst HP j)) (B (vsplat asin_two j))).
    { right. rewrite HH. unfold vsplat. rewrite Bt, Rabs_mult, (Rabs_pos_eq (B hh)), (Rabs_pos_eq 2) by lra.
      apply Rle_trans with 1; [apply Rle_trans with (bpow radix2 0); [apply bpow_le; lia | simpl; lra] | lra]. }
    pose proof (vtwo_prod_snd fma 1 1 (fst HP) (vsplat asin_two) j ltac:(rewrite HH; exact Fh) Ft
      ltac:(rewrite HH, Rabs_pos_eq by lra; change (bpow radix2 1) with 2; lra)
      ltac:(unfold vsplat; rewrite Bt, Rabs_pos_eq by lra; change (bpow radix2 1) with 2; lra)
      ltac:(lia) ltac:(lia) ltac:(lia) Dom) as SP.
    rewrite HH in SP.
    pose proof (two_prod64_fst hh asin_two) as PF.
    pose proof (f_equal fst Pj) as Pj1. pose proof (f_equal snd Pj) as Pj2.
    unfold NP, avneg, sub64, IEEE64Add.fneg. cbn [fst snd] in *.
    rewrite Pj1, Pj2. unfold at_pi_s. rewrite SP. unfold vsplat. cbv beta. unfold mul_f64_64.
    destruct (two_prod64 hh asin_two) as [ch cl1] eqn:EP. cbn [fst snd] in PF |- *. rewrite <- PF. reflexivity. }
  destruct f; cbn in Mf; destruct Mf as [M1 [M2 M3]].
  - rewrite !(vsel_f pil _ _ j M3), !(vsel_f pl_ _ _ j M2), !(vsel_f ml _ _ j M1). reflexivity.
  - rewrite !(vsel_f pil _ _ j M3), !(vsel_f pl_ _ _ j M2), !(vsel_t ml _ _ j M1). exact Lm.
  - rewrite !(vsel_t pil _ _ j M3). exact Lpi.
  - rewrite !(vsel_f pil _ _ j M3), !(vsel_t pl_ _ _ j M2). exact Lp.
Qed.

(** * The screen *)

Lemma fle_finite a b : fle a b = true -> finite a -> finite b -> B a <= B b.
Proof.
  intros H Fa Fb. unfold fle, fcmp64 in H. rewrite (Bcompare_correct 53 1024 _ _ Fa Fb) in H.
  destruct (Rcompare_spec (B a) (B b)) as [L | E | G]; [lra | lra | discriminate].
Qed.

Lemma abs_fle_fin v c : finite c -> fle (b64_abs v) c = true -> finite v /\ Rabs (B v) <= B c.
Proof.
  intros Fc H. unfold fle, fcmp64 in H.
  destruct v as [s | s | s pl Hpl | s mx ex Hx].
  - split; [reflexivity | ]. change (B (B754_zero 53 1024 s)) with 0. rewrite Rabs_R0.
    change (b64_abs (B754_zero 53 1024 s)) with (B754_zero 53 1024 false) in H.
    assert (Fz : finite (B754_zero 53 1024 false)) by reflexivity.
    rewrite (Bcompare_correct 53 1024 _ _ Fz Fc) in H. change (B (B754_zero 53 1024 false)) with 0 in H.
    destruct (Rcompare_spec 0 (B c)) as [L | E | G]; [lra | lra | discriminate].
  - exfalso. change (b64_abs (B754_infinity 53 1024 s)) with (B754_infinity 53 1024 false) in H.
    destruct c; first [discriminate Fc | discriminate H].
  - exfalso. unfold b64_abs, Babs in H. cbn in H. destruct c; discriminate H.
  - assert (Fx : finite (B754_finite 53 1024 s mx ex Hx)) by reflexivity.
    assert (FA : finite (b64_abs (B754_finite 53 1024 s mx ex Hx))) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
    split; [exact Fx | ].
    rewrite (Bcompare_correct 53 1024 _ _ FA Fc) in H. rewrite B_abs in H.
    destruct (Rcompare_spec (Rabs (B (B754_finite 53 1024 s mx ex Hx))) (B c)) as [L | E | G]; [lra | lra | discriminate].
Qed.

Lemma fle_abs_abs u v : finite v -> fle (b64_abs u) (b64_abs v) = true -> finite u /\ Rabs (B u) <= Rabs (B v).
Proof.
  intros Fv H. assert (Fa : finite (b64_abs v)) by (unfold b64_abs; rewrite is_finite_Babs; exact Fv).
  destruct (abs_fle_fin u (b64_abs v) Fa H) as [Fu L]. split; [exact Fu | ]. rewrite B_abs in L. exact L.
Qed.

Lemma at_const_vals :
  (finite at_two_m100 /\ B at_two_m100 = bpow radix2 (-100)) /\
  (finite at_two_900 /\ B at_two_900 = bpow radix2 900) /\
  (finite at_tiny898 /\ B at_tiny898 = bpow radix2 (-898)).
Proof.
  split; [exact (pow2_val (-100) ltac:(lia)) | split; [exact (pow2_val 900 ltac:(lia)) | exact (pow2_val (-898) ltac:(lia))]].
Qed.

Lemma live_core n0 d0 U V : n0 = b64_abs U -> d0 = b64_abs V ->
  (fle at_two_m100 d0 && fle d0 at_two_900 && fle (fmul d0 at_tiny898) n0 && fle n0 d0)%bool = true ->
  finite U /\ finite V /\ B U <> 0 /\ B V <> 0 /\ bpow radix2 (-100) <= Rabs (B V) /\ Rabs (B V) <= bpow radix2 900 /\
  Rabs (B V) * bpow radix2 (-898) <= Rabs (B U) /\ Rabs (B U) <= Rabs (B V).
Proof.
  intros Hn Hd H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  destruct at_const_vals as [[Fm Bm] [[F9 B9] [Ft Bt]]].
  subst n0 d0.
  destruct (abs_fle_fin V at_two_900 F9 H2) as [FV V9]. rewrite B9 in V9.
  destruct (fle_abs_abs U V FV H4) as [FU UV].
  assert (FAV : finite (b64_abs V)) by (unfold b64_abs; rewrite is_finite_Babs; exact FV).
  assert (FAU : finite (b64_abs U)) by (unfold b64_abs; rewrite is_finite_Babs; exact FU).
  pose proof (fle_finite _ _ H1 Fm FAV) as VL. rewrite B_abs, Bm in VL.
  assert (Pv : 0 < Rabs (B V)) by (apply Rlt_le_trans with (bpow radix2 (-100)); [apply bpow_gt_0 | exact VL]).
  assert (H0 : 0 <= B (b64_abs V)) by (rewrite B_abs; apply Rabs_pos).
  assert (Hu : B (b64_abs V) * bpow radix2 (-898) <= bpow radix2 1000).
  { rewrite B_abs. apply Rle_trans with (bpow radix2 900 * 1); [apply Rmult_le_compat; [apply Rabs_pos | apply bpow_ge_0 | exact V9 | ] | ].
    - apply Rle_trans with (bpow radix2 0); [apply bpow_le; lia | simpl; lra].
    - rewrite Rmult_1_r. apply bpow_le; lia. }
  assert (Hl : bpow radix2 (-1022) <= B (b64_abs V) * bpow radix2 (-898)).
  { rewrite B_abs. apply Rle_trans with (bpow radix2 (-100) * bpow radix2 (-898)); [rewrite <- bpow_plus; apply bpow_le; lia | apply Rmult_le_compat_r; [apply bpow_ge_0 | exact VL]]. }
  destruct (mul_pow2_exact (b64_abs V) (-898) FAV ltac:(lia) H0 Hu (or_intror Hl)) as [Fp Vp].
  assert (Hp : fmul (b64_abs V) at_tiny898 = fmul (b64_abs V) (atan2_pow2 (-898))) by reflexivity.
  rewrite Hp in H3.
  pose proof (fle_finite _ _ H3 Fp FAU) as PU. rewrite Vp, B_abs, B_abs in PU.
  assert (Pu : 0 < Rabs (B U)).
  { apply Rlt_le_trans with (Rabs (B V) * bpow radix2 (-898)); [apply Rmult_lt_0_compat; [exact Pv | apply bpow_gt_0] | exact PU]. }
  repeat split; try assumption.
  - intro Z. rewrite Z, Rabs_R0 in Pu. lra.
  - intro Z. rewrite Z, Rabs_R0 in Pv. lra.
Qed.

(** * The pipeline on lanes *)

Lemma at_pipeline fma n0 d0 live ml pl_ pil i f :
  live i = true -> finite (n0 i) -> finite (d0 i) -> 0 < B (n0 i) -> B (n0 i) <= B (d0 i) ->
  bpow radix2 (-100) <= B (d0 i) -> B (d0 i) <= bpow radix2 900 -> bpow radix2 (-898) * B (d0 i) <= B (n0 i) ->
  (0 <= bits_of_b64 (d0 i) < 2 ^ 63)%Z -> mask_form (ml i) (pl_ i) (pil i) f ->
  (fst (at_angle fma (at_series fma (at_ratio fma (vselect live n0 (vsplat asin_one)) (vselect live d0 (vsplat asin_one)))) ml pl_ pil) i,
   snd (at_angle fma (at_series fma (at_ratio fma (vselect live n0 (vsplat asin_one)) (vselect live d0 (vsplat asin_one)))) ml pl_ pil) i) =
  fst (atan2_fast (n0 i) (d0 i) f).
Proof.
  intros Lv Fn Fd Pn Hnd Dlo Dhi Hq Hb Mf.
  assert (Vn : vselect live n0 (vsplat asin_one) i = n0 i) by (apply vsel_t; exact Lv).
  assert (Vd : vselect live d0 (vsplat asin_one) i = d0 i) by (apply vsel_t; exact Lv).
  assert (Pd : 0 < B (d0 i)) by lra.
  assert (P898 : bpow radix2 (-901) <= B (n0 i) / B (d0 i)).
  { apply Rle_trans with (bpow radix2 (-898)); [apply bpow_le; lia | ].
    apply Rmult_le_reg_r with (B (d0 i)); [exact Pd | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
  assert (RL := at_ratio_lane fma (vselect live n0 (vsplat asin_one)) (vselect live d0 (vsplat asin_one)) i
    ltac:(rewrite Vn; exact Fn) ltac:(rewrite Vd; exact Fd) ltac:(rewrite Vn; exact Pn) ltac:(rewrite Vn, Vd; exact Hnd)
    ltac:(rewrite Vd; exact Dlo) ltac:(rewrite Vd; exact Dhi)
    ltac:(rewrite Vn, Vd; apply Rle_trans with (bpow radix2 (-898) * B (d0 i)); [apply Rmult_le_compat_r; [lra | apply bpow_le; lia] | exact Hq])
    ltac:(rewrite Vd; exact Hb)).
  rewrite Vn, Vd in RL.
  destruct (ratio_stage (n0 i) (d0 i) Fn Fd Pn Hnd P898) as [th [tl [Hr [Fth [Ftl [Dw [Rl [Rl2 [Th1 [Th2 [Er Gr]]]]]]]]]]].
  rewrite Hr in RL.
  assert (RH : fst (at_ratio fma (vselect live n0 (vsplat asin_one)) (vselect live d0 (vsplat asin_one))) i = th) by exact (f_equal fst RL).
  assert (RZ : snd (at_ratio fma (vselect live n0 (vsplat asin_one)) (vselect live d0 (vsplat asin_one))) i = tl) by exact (f_equal snd RL).
  set (t := B (n0 i) / B (d0 i)) in *.
  apply Rabs_le_inv in Er. destruct Er as [Er1 Er2].
  assert (Hb104 : bpow radix2 (-104) <= / 1000000000000) by (bpow_num; interval with (i_prec 100)).
  assert (Hb52 : bpow radix2 (-52) <= / 1000000000000) by (bpow_num; interval with (i_prec 100)).
  pose proof (bpow_gt_0 radix2 (-104)) as P104. pose proof (bpow_gt_0 radix2 (-52)) as P52.
  pose proof (bpow_gt_0 radix2 (-902)) as P902.
  assert (Pt : 0 < t) by (pose proof (bpow_gt_0 radix2 (-901)); lra).
  assert (Gc : bpow radix2 (-7) < B th -> on_grid (-211) (B tl)).
  { intros Hg. apply Gr. apply Rabs_le_inv in Rl2.
    assert (Hl : Rabs (B tl) <= bpow radix2 (-52) * B th) by exact Rl. apply Rabs_le_inv in Hl.
    assert (Hth : bpow radix2 (-7) = / 128) by (bpow_num; reflexivity).
    assert (Hb8 : bpow radix2 (-8) = / 256) by (bpow_num; reflexivity).
    rewrite Hb8. nra. }
  assert (SL := at_series_lane' fma (at_ratio fma (vselect live n0 (vsplat asin_one)) (vselect live d0 (vsplat asin_one))) i
    (eq_ind_r (fun v => finite v) Fth RH) (eq_ind_r (fun v => finite v) Ftl RZ)
    (eq_ind_r (fun v => bpow radix2 (-905) <= B v) (Rle_trans _ _ _ (bpow_le radix2 (-905) (-902) ltac:(lia)) Th2) RH)
    (eq_ind_r (fun v => B v <= 1) Th1 RH)
    (eq_ind_r (fun v => Rabs (B v) <= bpow radix2 (-53)) Rl2 RZ)
    (fun H => eq_ind_r (fun v => on_grid (-211) (B v)) (Gc (eq_ind (fst _ i) (fun v => bpow radix2 (-7) < B v) H th RH)) RZ)).
  assert (SL2 := eq_trans SL (f_equal2 atan2_series RH RZ)). clear SL.
  destruct half_pi_dw as [hh [hl [Hh [Fhh [Fhl [Dhh [Phh [Bhh Hhl]]]]]]]].
  destruct (atan2_series th tl) as [ph pl] eqn:ES.
  assert (PH : fst (at_series fma (at_ratio fma (vselect live n0 (vsplat asin_one)) (vselect live d0 (vsplat asin_one)))) i = ph) by exact (f_equal fst SL2).
  assert (PL : snd (at_series fma (at_ratio fma (vselect live n0 (vsplat asin_one)) (vselect live d0 (vsplat asin_one)))) i = pl) by exact (f_equal snd SL2).
  rewrite (at_angle_lane fma _ ml pl_ pil i hh hl ph pl f Hh Fhh Bhh PH PL Mf).
  rewrite atan2_fast_split, Hr. cbv zeta iota. symmetry. exact (atan2_post_y th tl f ph pl hh hl ES Hh).
Qed.

(** * The theorem *)

Lemma mask_form_ok s ng : mask_form (s && negb ng)%bool (s && ng)%bool (negb s && ng)%bool (angle_form s ng).
Proof. destruct s, ng; cbn; repeat split; reflexivity. Qed.

Lemma land_sign_bool x : finite x ->
  (Z.land (bits_of_b64 x) asin_sign_bit =? asin_sign_bit)%Z = negb (Z.land (bits_of_b64 x) asin_sign_bit =? 0)%Z.
Proof.
  intros Fx. destruct (abs_split x Fx) as [n0 [R0 [_ [_ [_ [[Hb _] | [Hb _]]]]]]].
  - assert (L : Z.land (bits_of_b64 x) asin_sign_bit = 0%Z) by (rewrite Hb; unfold asin_sign_bit; exact (proj1 (land_sign n0 R0))).
    rewrite L. reflexivity.
  - assert (L : Z.land (bits_of_b64 x) asin_sign_bit = asin_sign_bit) by (rewrite Hb; unfold asin_sign_bit; exact (proj2 (land_sign n0 R0))).
    rewrite L. rewrite Z.eqb_refl. unfold asin_sign_bit. reflexivity.
Qed.

Lemma facts_of U V : finite U -> finite V -> B U <> 0 -> B V <> 0 ->
  bpow radix2 (-100) <= Rabs (B V) -> Rabs (B V) <= bpow radix2 900 ->
  Rabs (B V) * bpow radix2 (-898) <= Rabs (B U) -> Rabs (B U) <= Rabs (B V) ->
  finite (b64_abs U) /\ finite (b64_abs V) /\ 0 < B (b64_abs U) /\ B (b64_abs U) <= B (b64_abs V) /\
  bpow radix2 (-100) <= B (b64_abs V) /\ B (b64_abs V) <= bpow radix2 900 /\
  bpow radix2 (-898) * B (b64_abs V) <= B (b64_abs U) /\ (0 <= bits_of_b64 (b64_abs V) < 2 ^ 63)%Z.
Proof.
  intros FU FV NU NV L1 L2 L3 L4.
  assert (Pv : 0 < Rabs (B V)) by (apply Rlt_le_trans with (bpow radix2 (-100)); [apply bpow_gt_0 | exact L1]).
  assert (Pu : 0 < Rabs (B U)).
  { apply Rlt_le_trans with (Rabs (B V) * bpow radix2 (-898)); [apply Rmult_lt_0_compat; [exact Pv | apply bpow_gt_0] | exact L3]. }
  repeat split.
  - unfold b64_abs; rewrite is_finite_Babs; exact FU.
  - unfold b64_abs; rewrite is_finite_Babs; exact FV.
  - rewrite B_abs; exact Pu.
  - rewrite !B_abs; exact L4.
  - rewrite B_abs; exact L1.
  - rewrite B_abs; exact L2.
  - rewrite !B_abs; rewrite Rmult_comm; exact L3.
  - exact (proj1 (proj1 (abs_bits_lt V FV NV))).
  - exact (proj2 (proj1 (abs_bits_lt V FV NV))).
Qed.

Lemma yh_lower f t yh yl : bpow radix2 (-898) <= t -> t <= 1 -> B yh = rndF (B yh + B yl) ->
  Rabs (B yh + B yl - form_value f (atan t)) <= bpow radix2 (-62) * form_value f (atan t) ->
  bpow radix2 (-900) <= B yh.
Proof.
  intros T1 T2 Dw Er.
  pose proof (bpow_gt_0 radix2 (-898)) as P898.
  assert (Ht0 : 0 < t) by lra.
  pose proof (atan_half t Ht0 T2) as Ha.
  assert (Ha4 : atan t <= PI / 4) by (rewrite <- atan_1; apply atan_le; exact T2).
  pose proof (atan_pos t Ht0) as Ap. pose proof pi_bounds as [Pi1 Pi2].
  assert (B899 : bpow radix2 (-899) = bpow radix2 (-898) / 2)
    by (replace (-899)%Z with (-898 + -1)%Z by reflexivity; rewrite bpow_plus; change (bpow radix2 (-1)) with (/ 2); field).
  assert (B900 : bpow radix2 (-900) = bpow radix2 (-899) / 2)
    by (replace (-900)%Z with (-899 + -1)%Z by reflexivity; rewrite bpow_plus; change (bpow radix2 (-1)) with (/ 2); field).
  assert (Hb62 : bpow radix2 (-62) <= / 2) by (apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | change (bpow radix2 (-1)) with (/ 2); lra]).
  assert (Hfv : bpow radix2 (-899) <= form_value f (atan t)).
  { assert (Hs : bpow radix2 (-899) <= / 2) by (apply Rle_trans with (bpow radix2 (-1)); [apply bpow_le; lia | change (bpow radix2 (-1)) with (/ 2); lra]).
    destruct f; cbn [form_value]; lra. }
  apply Rabs_le_inv in Er. destruct Er as [Er1 Er2].
  assert (Hsum : bpow radix2 (-900) <= B yh + B yl).
  { pose proof (bpow_gt_0 radix2 (-62)) as P62. nra. }
  rewrite Dw. apply rndF_bpow_le; [lia | exact Hsum].
Qed.

Lemma abs_neq0 w : finite w -> B w <> 0 -> atan2_cmp_is (b64_abs w) asin_zero Eq = false.
Proof.
  intros Fw Nz. destruct (atan2_cmp_is (b64_abs w) asin_zero Eq) eqn:E; [exfalso | reflexivity].
  assert (FA : finite (b64_abs w)) by (unfold b64_abs; rewrite is_finite_Babs; exact Fw).
  destruct zero_val as [Z0 Fz].
  apply (proj1 (cmp_val _ _ Eq FA Fz)) in E. apply Rcompare_Eq_inv in E. rewrite B_abs, Z0 in E.
  exact (Rabs_no_R0 _ Nz E).
Qed.

Lemma abs_ninf w : finite w -> atan2_cmp_is (b64_abs w) atan2_infinity Eq = false.
Proof.
  intros Fw. assert (I : atan2_infinity = B754_infinity 53 1024 false) by (vm_compute; reflexivity).
  unfold atan2_cmp_is, asin_cmp. rewrite I.
  destruct w as [s | s | s pl Hpl | s mx ex Hx]; first [discriminate Fw | reflexivity].
Qed.

Lemma swap_eq u v : finite u -> finite v -> atan2_cmp_is (b64_abs u) (b64_abs v) Gt = flt (b64_abs v) (b64_abs u).
Proof.
  intros Fu Fv.
  assert (FU : finite (b64_abs u)) by (unfold b64_abs; rewrite is_finite_Babs; exact Fu).
  assert (FV : finite (b64_abs v)) by (unfold b64_abs; rewrite is_finite_Babs; exact Fv).
  unfold atan2_cmp_is, asin_cmp, flt, fcmp64.
  rewrite (Bcompare_correct 53 1024 _ _ FU FV), (Bcompare_correct 53 1024 _ _ FV FU).
  destruct (Rcompare_spec (B (b64_abs u)) (B (b64_abs v))) as [L | E | G].
  - rewrite (Rcompare_Gt _ _ L). reflexivity.
  - rewrite E, (Rcompare_Eq (B (b64_abs v)) (B (b64_abs v)) eq_refl). reflexivity.
  - rewrite (Rcompare_Lt _ _ G). reflexivity.
Qed.

Lemma not_tiny N D : finite N -> finite D -> 0 < B N -> B N <= B D -> bpow radix2 (-898) * B D <= B N ->
  atan2_cmp_is (fdiv N D) atan2_tiny Lt = false.
Proof.
  intros Fn Fd Pn Hnd Hq. assert (Pd : 0 < B D) by lra.
  assert (Ht1 : B N / B D <= 1).
  { apply Rmult_le_reg_r with (B D); [exact Pd | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. lra. }
  assert (Ht2 : bpow radix2 (-898) <= B N / B D).
  { apply Rmult_le_reg_r with (B D); [exact Pd | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. lra. }
  pose proof (bpow_gt_0 radix2 (-898)) as P898.
  destruct (fdiv_ok 1 0 N D Fn ltac:(lra) ltac:(split; [lia | apply Z.pow_gt_1; lia]) ltac:(lia) ltac:(apply Z.pow_gt_1; lia) ltac:(lia)
    ltac:(apply bnd0; rewrite Rabs_pos_eq by lra; change (IZR 1) with 1; lra)) as [Fq Bq].
  destruct tiny_val as [Ft Bt].
  destruct (atan2_cmp_is (fdiv N D) atan2_tiny Lt) eqn:E; [exfalso | reflexivity].
  apply (proj1 (cmp_val _ _ Lt Fq Ft)) in E. apply Rcompare_Lt_inv in E.
  rewrite Bq, Bt in E.
  assert (Hr : bpow radix2 (-900) <= rndF (B N / B D)) by (apply rndF_bpow_le; [lia | apply Rle_trans with (bpow radix2 (-898)); [apply bpow_le; lia | exact Ht2]]).
  lra.
Qed.

Theorem atan2_lanes_ok fma y x i : atan2_out fma y x i = atan2_entry (y i) (x i).
Proof.
  unfold atan2_out. cbv zeta.
  destruct (at_live y x i) eqn:Lv; [ | rewrite andb_false_r; reflexivity].
  rewrite andb_true_r.
  set (swp := vlt (vabs x) (vabs y)) in *.
  set (n0 := vselect swp (vabs x) (vabs y)) in *.
  set (d0 := vselect swp (vabs y) (vabs x)) in *.
  assert (Hlive : (fle at_two_m100 (d0 i) && fle (d0 i) at_two_900 && fle (fmul (d0 i) at_tiny898) (n0 i) && fle (n0 i) (d0 i))%bool = true)
    by exact Lv.
  assert (Facts : finite (y i) /\ finite (x i) /\ B (y i) <> 0 /\ B (x i) <> 0 /\ finite (n0 i) /\ finite (d0 i) /\
    0 < B (n0 i) /\ B (n0 i) <= B (d0 i) /\ bpow radix2 (-100) <= B (d0 i) /\ B (d0 i) <= bpow radix2 900 /\
    bpow radix2 (-898) * B (d0 i) <= B (n0 i) /\ (0 <= bits_of_b64 (d0 i) < 2 ^ 63)%Z).
  { destruct (swp i) eqn:Sw.
    - assert (Nn : n0 i = b64_abs (x i)) by (apply vsel_t; exact Sw).
      assert (Dd : d0 i = b64_abs (y i)) by (apply vsel_t; exact Sw).
      rewrite Nn, Dd in Hlive. destruct (live_core _ _ (x i) (y i) eq_refl eq_refl Hlive) as [FU [FV [NU [NV [L1 [L2 [L3 L4]]]]]]].
      destruct (facts_of (x i) (y i) FU FV NU NV L1 L2 L3 L4) as [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 G9]]]]]]]].
      rewrite Nn, Dd. repeat split; assumption.
    - assert (Nn : n0 i = b64_abs (y i)) by (apply vsel_f; exact Sw).
      assert (Dd : d0 i = b64_abs (x i)) by (apply vsel_f; exact Sw).
      rewrite Nn, Dd in Hlive. destruct (live_core _ _ (y i) (x i) eq_refl eq_refl Hlive) as [FU [FV [NU [NV [L1 [L2 [L3 L4]]]]]]].
      destruct (facts_of (y i) (x i) FU FV NU NV L1 L2 L3 L4) as [G1 [G2 [G3 [G4 [G5 [G6 [G7 [G8 G9]]]]]]]].
      rewrite Nn, Dd. repeat split; assumption. }
  destruct Facts as [Fy [Fx [Ny [Nx [Fn [Fd [Pn [Hnd [Dlo [Dhi [Hq Hb]]]]]]]]]]].
  set (negv := veq_u (vand_u (vto_bits x) (usplat asin_sign_bit)) (usplat asin_sign_bit)) in *.
  assert (Hf0 : finite (n0 i)) by exact Fn.
  assert (PP := at_pipeline fma n0 d0 (at_live y x) (vand_m swp (vnot_m negv)) (vand_m swp negv) (vand_m (vnot_m swp) negv) i
    (angle_form (swp i) (negv i)) Lv Fn Fd Pn Hnd Dlo Dhi Hq Hb (mask_form_ok (swp i) (negv i))).
  assert (P901 : bpow radix2 (-901) <= B (n0 i) / B (d0 i)).
  { assert (Pd : 0 < B (d0 i)) by lra.
    apply Rle_trans with (bpow radix2 (-898)); [apply bpow_le; lia | ].
    apply Rmult_le_reg_r with (B (d0 i)); [exact Pd | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
  destruct (atan2_fast_ok (n0 i) (d0 i) (angle_form (swp i) (negv i)) Fn Fd Pn Hnd P901)
    as [yh [yl [ph [pl [Hf [Fyh [Fyl [Fph [Fpl [Dy [Dp [Ly [Uy [Ey [Ep [Hph0 [Hpl Hs]]]]]]]]]]]]]]]]].
  rewrite Hf in PP. cbn [fst] in PP.
  assert (Hq1 : B (n0 i) / B (d0 i) <= 1).
  { assert (Pd : 0 < B (d0 i)) by lra.
    apply Rmult_le_reg_r with (B (d0 i)); [exact Pd | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
  assert (P898 : bpow radix2 (-898) <= B (n0 i) / B (d0 i)).
  { assert (Pd : 0 < B (d0 i)) by lra.
    apply Rmult_le_reg_r with (B (d0 i)); [exact Pd | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
  pose proof (yh_lower _ _ yh yl P898 Hq1 Dy Ey) as Yl900.
  set (AN := at_angle fma (at_series fma (at_ratio fma (vselect (at_live y x) n0 (vsplat asin_one)) (vselect (at_live y x) d0 (vsplat asin_one))))
    (vand_m swp (vnot_m negv)) (vand_m swp negv) (vand_m (vnot_m swp) negv)) in *.
  assert (AH : fst AN i = yh) by exact (f_equal fst PP).
  assert (AL : snd AN i = yl) by exact (f_equal snd PP).
  rewrite ll_relative_lane, AH, AL.
  assert (Acc : lane_relative yh yl atan2_eps = match decide_with yh yl atan2_eps with Some _ => true | None => false end).
  { apply lane_relative_eq; [exact Fyh | | ].
    - rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-900)); lra). exact Yl900.
    - rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-900)); lra).
      apply Rle_lt_trans with 4; [exact Uy | apply Rlt_le_trans with (bpow radix2 3); [change (bpow radix2 3) with 8; lra | apply bpow_le; lia]]. }
  destruct (lane_relative yh yl atan2_eps) eqn:LR; [ | reflexivity].
  destruct (decide_with yh yl atan2_eps) as [r | ] eqn:Dc; [ | discriminate Acc].
  pose proof (decide_with_hi _ _ _ _ Dc) as Rh. subst r.
  assert (Pyh : 0 < B yh) by (apply Rlt_le_trans with (bpow radix2 (-900)); [apply bpow_gt_0 | exact Yl900]).
  unfold atan2_entry.
  assert (Hn1 : asin_is_nan (y i) = false) by (destruct (y i); first [reflexivity | discriminate Fy]).
  assert (Hn2 : asin_is_nan (x i) = false) by (destruct (x i); first [reflexivity | discriminate Fx]).
  rewrite Hn1, Hn2. cbv zeta iota.
  rewrite <- (b64_abs_scalar (y i) Fy Ny), <- (b64_abs_scalar (x i) Fx Nx).
  rewrite <- (land_sign_bool (x i) Fx).
  rewrite (abs_neq0 (y i) Fy Ny), (abs_neq0 (x i) Fx Nx), (abs_ninf (y i) Fy), (abs_ninf (x i) Fx).
  cbv iota.
  rewrite angle_unfold. rewrite (swap_eq (y i) (x i) Fy Fx).
  assert (Nn : (if flt (b64_abs (x i)) (b64_abs (y i)) then b64_abs (x i) else b64_abs (y i)) = n0 i) by reflexivity.
  assert (Dd : (if flt (b64_abs (x i)) (b64_abs (y i)) then b64_abs (y i) else b64_abs (x i)) = d0 i) by reflexivity.
  rewrite Nn, Dd.
  assert (Fl : flt (b64_abs (x i)) (b64_abs (y i)) = swp i) by reflexivity.
  rewrite Fl. unfold angle_body. cbv zeta.
  rewrite (not_tiny (n0 i) (d0 i) Fn Fd Pn Hnd Hq). unfold atan2_main.
  assert (Hf' : atan2_fast (n0 i) (d0 i) (angle_form (swp i) (Z.land (bits_of_b64 (x i)) asin_sign_bit =? asin_sign_bit)%Z) = ((yh, yl), (ph, pl))) by exact Hf.
  rewrite Hf'. cbv iota. unfold atan2_decide. cbn [fst snd]. rewrite Dc.
  unfold asin_with_sign. rewrite (land_pos yh Fyh Pyh).
  change (vto_float (vor_u (vto_bits (fst AN)) (vand_u (vto_bits y) (usplat asin_sign_bit))) i)
    with (b64_of_bits (Z.lor (bits_of_b64 (fst AN i)) (Z.land (bits_of_b64 (y i)) asin_sign_bit))).
  rewrite AH. reflexivity.
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem atan2_slice_ok fma pad plan xs :
  LaneDriver.drive (fun p => atan2_entry (fst p) (snd p)) pad
    (fun _ q => atan2_out fma (fun i => fst (q i)) (fun i => snd (q i))) plan xs
  = List.map (fun p => atan2_entry (fst p) (snd p)) xs.
Proof.
  apply LaneDriver.drive_ok. intros w q i _. apply atan2_lanes_ok.
Qed.
