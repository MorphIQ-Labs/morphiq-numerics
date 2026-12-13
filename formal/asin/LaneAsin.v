(** [asin]'s lane kernel ([crates/morphiq-numerics/src/asin/lanes.rs]): on every
    lane, the word it returns is [asin_entry] of the lane's argument.

    A lane the screen rejects (a NaN, [|x| >= 1], [|x| < ASIN_IS_X]) takes the
    scalar function's word, as does a lane the relative test does not accept.
    The others run [Reduced::of], the series and [Reduced::fast] on lanes,
    each lane's words the scalar's ([as_reduce_lane], [as_series_lane],
    [as_fast_lane]); the relative test is the scalar rounding test on the fast
    value's high word; and the sign is or'd into the encoding. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft IEEE64Sqrt Encodings Grid RoundingCore RoundingTest LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
From Interval Require Import Tactic.
Require Import Ln1pLemmas LnFastTables AsinTables AsinKernel AsinSqrtStep AsinSegment AsinNormal AsinRecip AsinPath
  AsinSeriesSmall AsinSmall AsinWithin AsinFacts AsinEntry AsinCorrect LaneLn LaneLnFallback LaneLnTop LaneLn1p.
Import ListNotations.
Open Scope R_scope.

(** * The model *)

Definition avsqrt (a : vec) : vec := fun i => fsqrt (a i).
Definition avneg (a : vec) : vec := fun i => b64_opp (a i).

Section Lanes.
Variable fma : bool.

(** [reduce]: [z] of [Reduced::of], by [comp]. *)
Definition as_u (a : vec) : vec := vmul (vsub (vsplat asin_one) a) (vsplat asin_half).

Definition as_reduce (a : vec) (comp : vmask) : dwv :=
  let u := as_u a in
  let s : vec := fun j => if comp j then fsqrt (u j) else asin_one in
  let sp := vtwo_prod fma s s in
  let residual := vsub (vsub u (fst sp)) (snd sp) in
  let r := vtwo_sum s (vdiv residual (vmul (vsplat asin_two) s)) in
  (vselect comp (fst r) a, vselect comp (snd r) (vsplat asin_zero)).

(** [series]: the table row a lane reads, and both branches. *)
Definition as_i (zh : vec) : vec :=
  vsub (vadd (vmul zh (vsplat asin_64)) (vsplat asin_shifter)) (vsplat asin_shifter).

Definition as_row (i : vec) (k : nat) : vec :=
  fun j => aw (nth k (nth (Z.to_nat (Z.max (asin_index (i j)) 1 - 1)%Z) asin_segments []) 0%Z).

Definition as_table (th tl c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : vec) : dwv :=
  let horner (cc rest : vec) := vadd cc (vmul th rest) in
  let g := horner c4 (horner c5 (horner c6 (horner c7 (horner c8 (horner c9 (horner c10 (horner c11 c12))))))) in
  let pp := vtwo_prod fma th c2 in
  let tail := vadd (vadd (snd pp) (vadd (vmul th c3) (vmul tl c2))) (vmul (vmul th th) g) in
  vadd_dw (vtwo_sum c0 c1) (vfast_two_sum (fst pp) tail).

Definition as_series (z : dwv) : dwv :=
  let zh := fst z in let zl := snd z in
  let i := vshare (as_i zh) in
  let below := vlt i (vsplat asin_half) in
  let z2 := vmul zh zh in
  let q (k : nat) := vsplat (aw (nth k asin_poly0 0%Z)) in
  let p := vadd (q 0%nat) (vmul z2 (vadd (q 1%nat) (vmul z2 (vadd (q 2%nat) (vmul z2 (q 3%nat)))))) in
  let small := vadd_f64 (zh, zl) (vmul (vmul zh z2) p) in
  let t := vtwo_sum (vsub zh (vmul i (vsplat asin_inv64))) zl in
  let c := as_row i in
  let table := as_table (fst t) (snd t) (c 0%nat) (c 1%nat) (c 2%nat) (c 3%nat) (c 4%nat) (c 5%nat) (c 6%nat)
                 (c 7%nat) (c 8%nat) (c 9%nat) (c 10%nat) (c 11%nat) (c 12%nat) in
  (vselect below (fst small) (fst table), vselect below (snd small) (snd table)).

(** [Reduced::fast]'s [y]. *)
Definition as_comp (s0 s1 : vec) : dwv :=
  let cp := vtwo_prod fma s0 (vsplat asin_two) in
  let t1 := vfast_two_sum (fst cp) (vmul s1 (vsplat asin_two)) in
  let delta := vfast_two_sum (fst t1) (vadd (snd t1) (snd cp)) in
  let hp := vtwo_sum (vsplat (aw (fst asin_half_pi))) (vsplat (aw (snd asin_half_pi))) in
  vadd_dw hp (avneg (fst delta), avneg (snd delta)).

Definition as_fast (z : dwv) (comp : vmask) : dwv :=
  let s := as_series z in
  let y := as_comp (fst s) (snd s) in
  (vselect comp (fst y) (fst s), vselect comp (snd y) (snd s)).

Definition as_live (a : vec) : vmask :=
  vand_m (vlt a (vsplat asin_one)) (vnot_m (vlt a (vsplat asin_is_x))).

Definition asin_out (x : vec) (i : nat) : f64 :=
  let a := vabs x in
  let live := as_live a in
  let a' := vselect live a (vsplat asin_half) in
  let comp := vlt (vsplat asin_split) a' in
  let y := as_fast (as_reduce a' comp) comp in
  if andb (ll_relative y asin_eps i) (live i)
  then vto_float (vor_u (vto_bits (fst y)) (vand_u (vto_bits x) (usplat asin_sign_bit))) i
  else asin_entry (x i).
End Lanes.

(** * The segment table's leading slopes *)

Lemma bits_in_one_two n : (4607182418800017408 <= n < 4611686018427387904)%Z ->
  finite (aw n) /\ 1 <= B (aw n) <= 2.
Proof.
  intros [L U]. set (m := (n - 4607182418800017408)%Z).
  assert (Hm : (0 <= m < 2 ^ 52)%Z) by (unfold m; lia).
  pose proof (join_val m 1023 Hm ltac:(lia)) as [F V].
  assert (E : (join_bits 52 11 false m 1023 = n)%Z) by (rewrite join_eq; unfold m; lia).
  rewrite E in F, V. unfold aw. split; [exact F | rewrite V].
  replace (1023 - 1075)%Z with (-52)%Z by reflexivity.
  assert (P : bpow radix2 (-52) = / IZR (2 ^ 52)) by (bpow_num; reflexivity).
  rewrite P.
  assert (H1 : (2 ^ 52 <= m + 2 ^ 52 < 2 ^ 53)%Z) by lia.
  assert (Hp : 0 < IZR (2 ^ 52)) by (apply IZR_lt; lia).
  split.
  - apply Rmult_le_reg_r with (IZR (2 ^ 52)); [exact Hp | ]. rewrite Rmult_assoc, Rinv_l by lra.
    rewrite Rmult_1_r, Rmult_1_l. apply IZR_le. lia.
  - apply Rmult_le_reg_r with (IZR (2 ^ 52)); [exact Hp | ]. rewrite Rmult_assoc, Rinv_l by lra.
    rewrite Rmult_1_r. replace (2 * IZR (2 ^ 52)) with (IZR (2 * 2 ^ 52)) by (rewrite mult_IZR; reflexivity).
    apply IZR_le. lia.
Qed.

Lemma segments_slopes : forallb (fun row =>
  (4607182418800017408 <=? nth 2 row 0)%Z && (nth 2 row 0 <? 4611686018427387904)%Z) asin_segments = true.
Proof. vm_compute. reflexivity. Qed.

Lemma segments_length : length asin_segments = 45%nat.
Proof. reflexivity. Qed.

Lemma row_slope k : (1 <= k <= 45)%Z ->
  finite (aw (nth 2 (nth (Z.to_nat (k - 1)) asin_segments []) 0%Z)) /\
  1 <= B (aw (nth 2 (nth (Z.to_nat (k - 1)) asin_segments []) 0%Z)) <= 2.
Proof.
  intros Hk. pose proof segments_slopes as S. rewrite forallb_forall in S.
  assert (In (nth (Z.to_nat (k - 1)) asin_segments []) asin_segments).
  { apply nth_In. rewrite segments_length. lia. }
  specialize (S _ H). apply andb_prop in S. destruct S as [S1 S2].
  apply Z.leb_le in S1. apply Z.ltb_lt in S2. apply bits_in_one_two. split; assumption.
Qed.

(** * The index of a series argument *)

Lemma vsel_t m u v i : m i = true -> vselect m u v i = u i.
Proof. intros H. unfold vselect. rewrite H. reflexivity. Qed.
Lemma vsel_f m u v i : m i = false -> vselect m u v i = v i.
Proof. intros H. unfold vselect. rewrite H. reflexivity. Qed.

Lemma cmp_zero_eq i : asin_cmp i asin_zero = Some Eq -> finite i /\ B i = 0.
Proof.
  intros H. unfold asin_cmp in H. destruct zero_val as [Z0 Fz].
  destruct i as [s | s | s pl Hpl | s mx ex Hx].
  - split; reflexivity.
  - destruct s; vm_compute in H; discriminate.
  - vm_compute in H. discriminate.
  - assert (Fx : finite (B754_finite 53 1024 s mx ex Hx)) by reflexivity.
    rewrite (Bcompare_correct 53 1024 _ _ Fx Fz) in H. rewrite Z0 in H.
    injection H as H. apply Rcompare_Eq_inv in H. split; [exact Fx | exact H].
Qed.

Lemma znearest_range y : / 2 < y -> y <= 45.3 -> (1 <= Znearest ne y <= 45)%Z.
Proof.
  intros L U. pose proof (Znearest_half ne y) as N. set (n := Znearest ne y) in *.
  apply Rabs_le_inv in N. destruct N as [N1 N2].
  assert (P : 0 < IZR n) by lra. assert (Q : IZR n < 46) by lra.
  apply lt_0_IZR in P. assert (Q' : (n < 46)%Z) by (apply lt_IZR; exact Q). lia.
Qed.

Lemma i_cases z : finite z -> bpow radix2 (-28) <= B z -> B z <= 0.7072 ->
  let i := fsub (fadd (fmul z asin_64) asin_shifter) asin_shifter in
  (finite i /\ B i = 0 /\ asin_cmp i asin_zero = Some Eq) \/
  (exists k, (1 <= k <= 45)%Z /\ finite i /\ B i = IZR k /\ asin_cmp i asin_zero = Some Gt /\ asin_index i = k /\
    finite (fsub z (fmul i asin_inv64)) /\ B (fsub z (fmul i asin_inv64)) = B z - IZR k / 64 /\
    on_grid (-59) (B z - IZR k / 64) /\ Rabs (B z - IZR k / 64) <= / 128).
Proof.
  intros Fz L U. cbv zeta.
  destruct (Rle_or_lt (B z) (/ 128)) as [S | G].
  - left. assert (U7 : B z <= bpow radix2 (-7)) by (bpow_num; lra).
    pose proof (index_zero z Fz L U7) as C. destruct (cmp_zero_eq _ C) as [F0 B0].
    split; [exact F0 | split; [exact B0 | exact C]].
  - right. destruct (index_value z Fz ltac:(lra) ltac:(lra)) as [Fi Bi].
    assert (Hr : (1 <= Znearest ne (B z * 64) <= 45)%Z) by (apply znearest_range; lra).
    set (k := Znearest ne (B z * 64)) in *.
    destruct (segment_reduction z k Hr Fz ltac:(lra) U eq_refl) as [Cgt [Ix [Fa [Ea [Fs [Es [Gr Hd]]]]]]].
    exists k. repeat split; try assumption; lia.
Qed.

(** * The series on lanes *)

Local Opaque fadd fsub fmul fdiv fsqrt two_sum64 add64 add_f64_64 two_prod64 fast_two_sum64 mul_f64_64 sub64.

Lemma as_row_eq a j k kk : asin_index (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) = k -> (1 <= k)%Z ->
  as_row (vshare (as_i a)) kk j = aw (nth kk (nth (Z.to_nat (k - 1)) asin_segments []) 0%Z).
Proof.
  intros Ix Hk. unfold as_row, vshare, as_i, vsub, vadd, vmul, vsplat. cbv beta. rewrite Ix.
  replace (Z.max k 1 - 1)%Z with (k - 1)%Z by lia. reflexivity.
Qed.

Lemma as_series_small fma a b j : finite (a j) -> finite (b j) ->
  asin_cmp (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) asin_zero = Some Eq ->
  B (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) = 0 ->
  finite (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) ->
  (fst (as_series fma (a, b)) j, snd (as_series fma (a, b)) j) = asin_series (a j) (b j).
Proof.
  intros Fh Fl Ce B0 Fi.
  destruct half_val as [Bh Fhf].
  assert (Hb : vlt (vshare (as_i a)) (vsplat asin_half) j = true).
  { unfold vlt, flt, fcmp64, vsplat. change (vshare (as_i a) j) with (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter).
    rewrite (Bcompare_correct 53 1024 _ _ Fi Fhf), B0, Bh. rewrite (Rcompare_Lt 0 (/ 2) ltac:(lra)). reflexivity. }
  unfold as_series. cbv zeta. cbn [fst snd]. rewrite !vsel_t by exact Hb.
  unfold asin_series. cbv zeta. rewrite Ce. cbv iota. reflexivity.
Qed.

Definition as_table_s (th tl c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 ph pl : f64) : f64 * f64 :=
  let g := fadd c4 (fmul th (fadd c5 (fmul th (fadd c6 (fmul th (fadd c7 (fmul th (fadd c8 (fmul th (fadd c9 (fmul th (fadd c10 (fmul th (fadd c11 (fmul th c12))))))))))))))) in
  let tail := fadd (fadd pl (fadd (fmul th c3) (fmul tl c2))) (fmul (fmul th th) g) in
  let '(yh, yl) := two_sum64 c0 c1 in
  let '(vh, vl) := fast_two_sum64 ph tail in
  add64 yh yl vh vl.

Lemma as_table_lane fma th tl c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 j :
  (fst (as_table fma th tl c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) j,
   snd (as_table fma th tl c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) j) =
  as_table_s (th j) (tl j) (c0 j) (c1 j) (c2 j) (c3 j) (c4 j) (c5 j) (c6 j) (c7 j) (c8 j) (c9 j) (c10 j) (c11 j) (c12 j)
    (fmul (th j) (c2 j)) (snd (vtwo_prod fma th c2) j).
Proof. reflexivity. Qed.

Lemma as_series_table fma a b j k : (1 <= k <= 45)%Z -> finite (a j) -> finite (b j) ->
  Rabs (B (b j)) <= bpow radix2 (-53) -> on_grid (-211) (B (b j)) ->
  finite (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) ->
  B (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) = IZR k ->
  asin_cmp (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) asin_zero = Some Gt ->
  asin_index (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) = k ->
  finite (fsub (a j) (fmul (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) asin_inv64)) ->
  B (fsub (a j) (fmul (fsub (fadd (fmul (a j) asin_64) asin_shifter) asin_shifter) asin_inv64)) = B (a j) - IZR k / 64 ->
  on_grid (-59) (B (a j) - IZR k / 64) -> Rabs (B (a j) - IZR k / 64) <= / 128 ->
  (fst (as_series fma (a, b)) j, snd (as_series fma (a, b)) j) = asin_series (a j) (b j).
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
  pose proof (t_split x' (b j) Fs Fl Hx' Hxn Hl Hg) as TS.
  assert (TL : (fst (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b) j,
                snd (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b) j) = two_sum64 x' (b j))
    by exact (vtwo_sum_lane _ _ j).
  destruct (two_sum64 x' (b j)) as [th tl] eqn:Ets.
  destruct TS as [Fth [Ftl [Eth [Esum [Th [Tl2 [Tn Tl1]]]]]]].
  pose proof (f_equal fst TL) as TH. cbn [fst] in TH.
  destruct (row_slope k Hk) as [Fc Cb].
  rewrite <- (as_row_eq a j k 2%nat Ix ltac:(lia)) in Fc, Cb.
  assert (Bth : Rabs (B (fst (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b) j)) <= bpow radix2 (-6)).
  { rewrite TH. apply Rle_trans with 0.0078126; [exact Th | bpow_num; lra]. }
  assert (Bc : Rabs (B (as_row (vshare (as_i a)) 2%nat j)) <= bpow radix2 1).
  { rewrite Rabs_pos_eq by lra. change (bpow radix2 1) with 2. lra. }
  assert (Dom : in_two_prod_domain (B (fst (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b) j))
                                   (B (as_row (vshare (as_i a)) 2%nat j))).
  { rewrite TH. destruct Tn as [T0 | T9]; [left; rewrite T0; ring | right].
    rewrite Rabs_mult, (Rabs_pos_eq (B (as_row (vshare (as_i a)) 2%nat j))) by lra.
    apply Rle_trans with (bpow radix2 (-900)); [apply bpow_le; lia | ].
    destruct Cb as [Cb1 Cb2]. pose proof (Rabs_pos (B th)) as Pa. nra. }
  pose proof (vtwo_prod_snd fma (-6) 1 (fst (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b))
    (as_row (vshare (as_i a)) 2%nat) j ltac:(rewrite TH; exact Fth) Fc Bth Bc ltac:(lia) ltac:(lia) ltac:(lia) Dom) as SP.
  rewrite TH in SP.
  unfold as_series. cbv zeta. cbn [fst snd]. rewrite !vsel_f by exact Hb.
  rewrite as_table_lane. rewrite SP.
  pose proof (two_prod64_fst (fst (vtwo_sum (vsub a (vmul (vshare (as_i a)) (vsplat asin_inv64))) b) j) (as_row (vshare (as_i a)) 2%nat j)) as PF.
  rewrite TH in PF |- *.
  pose proof (f_equal snd TL) as TL2. cbn [snd] in TL2.
  rewrite TL2.
  rewrite !(as_row_eq a j k _ Ix ltac:(lia)).
  unfold asin_series. cbv zeta. rewrite Cg. cbv iota. rewrite Ix. unfold as_table_s.
  unfold x' in Ets. rewrite Ets. cbv iota zeta. simpl Z.to_nat. cbv [Pos.to_nat Pos.iter_op Nat.add].
  destruct (two_prod64 th (aw (nth 2 (nth (Z.to_nat (k - 1)) asin_segments []) 0%Z))) as [ph pl] eqn:EP.
  rewrite (as_row_eq a j k 2%nat Ix ltac:(lia)) in PF. cbn [fst snd] in PF |- *. rewrite <- PF. rewrite EP. cbn [fst snd].
  reflexivity.
Qed.

Lemma as_series_lane fma a b j : finite (a j) -> finite (b j) -> bpow radix2 (-28) <= B (a j) -> B (a j) <= 0.7072 ->
  Rabs (B (b j)) <= bpow radix2 (-53) -> on_grid (-211) (B (b j)) ->
  (fst (as_series fma (a, b)) j, snd (as_series fma (a, b)) j) = asin_series (a j) (b j).
Proof.
  intros Fh Fl L U Hl Hg.
  destruct (i_cases (a j) Fh L U) as [[Fi [B0 Ce]] | [k [Hk [Fi [Bi [Cg [Ix [Fs [Es [Gr Hd]]]]]]]]]].
  - exact (as_series_small fma a b j Fh Fl Ce B0 Fi).
  - exact (as_series_table fma a b j k Hk Fh Fl Hl Hg Fi Bi Cg Ix Fs Es Gr Hd).
Qed.

(** * The reduction on lanes *)

Lemma as_reduce_direct fma a comp j : comp j = false ->
  (fst (as_reduce fma a comp) j, snd (as_reduce fma a comp) j) = (a j, asin_zero).
Proof.
  intros Hc. unfold as_reduce. cbv zeta. cbn [fst snd]. rewrite !vsel_f by exact Hc. reflexivity.
Qed.

Lemma as_reduce_comp fma a comp j : finite (a j) -> SPLIT_UP_R <= B (a j) -> B (a j) <= 1 - / 9007199254740992 ->
  comp j = true ->
  (fst (as_reduce fma a comp) j, snd (as_reduce fma a comp) j) = snd (asin_reduced (a j)).
Proof.
  intros Fx L U Hc.
  assert (Lh : / 2 <= B (a j)) by (unfold SPLIT_UP_R in L; rewrite p53 in L; lra).
  destruct (u_exact (a j) Fx Lh U) as [Fu Eu].
  destruct (w_facts (a j) L U) as [[W1 W2] [Ww W0]]. set (w := sqrt ((1 - B (a j)) / 2)) in *.
  destruct (sqrt_ieee (fmul (fsub asin_one (a j)) asin_half)) as [Es Fs'].
  assert (Fs : finite (fsqrt (fmul (fsub asin_one (a j)) asin_half)))
    by (apply (proj2 Fs'); split; [exact Fu | rewrite Eu; lra]).
  assert (Esw : B (fsqrt (fmul (fsub asin_one (a j)) asin_half)) = rndF w).
  { rewrite Es, Eu. replace ((1 - B (a j)) / 2) with (w * w) by (symmetry; exact Ww).
    rewrite sqrt_square by lra. reflexivity. }
  set (s := fsqrt (fmul (fsub asin_one (a j)) asin_half)) in *.
  set (S := B s) in *.
  assert (SL : bpow radix2 (-27) <= S).
  { rewrite Esw. apply round_ge_generic; [exact _ | exact _ | apply fmt_bpow; lia | ].
    rewrite bp27. lra. }
  assert (SU : S <= bpow radix2 (-1)).
  { rewrite Esw. apply round_le_generic; [exact _ | exact _ | apply fmt_bpow; lia | ].
    rewrite bp1. lra. }
  rewrite bp27 in SL. rewrite bp1 in SU.
  assert (SA : Rabs S <= bpow radix2 (-1)) by (rewrite Rabs_pos_eq by lra; rewrite bp1; exact SU).
  assert (Hss : bpow radix2 (-54) <= S * S).
  { rewrite bp54. assert (Hc' : / 134217728 * / 134217728 <= S * S) by (apply Rmult_le_compat; lra).
    assert (Hn : / 134217728 * / 134217728 = / 18014398509481984) by (field). lra. }
  assert (Dom : in_two_prod_domain (B s) (B s)).
  { right. apply Rle_trans with (bpow radix2 (-54)); [apply bpow_le; lia | ].
    rewrite Rabs_pos_eq; [exact Hss | change (B s) with S; nra]. }
  assert (Sj : (fun j0 => if comp j0 then fsqrt (as_u a j0) else asin_one) j = s) by (cbv beta; rewrite Hc; reflexivity).
  pose proof (vtwo_prod_snd fma (-1) (-1) (fun j0 => if comp j0 then fsqrt (as_u a j0) else asin_one)
    (fun j0 => if comp j0 then fsqrt (as_u a j0) else asin_one) j
    ltac:(cbv beta; rewrite Hc; change (fsqrt (as_u a j)) with s; exact Fs) ltac:(cbv beta; rewrite Hc; change (fsqrt (as_u a j)) with s; exact Fs) ltac:(cbv beta; rewrite Hc; change (fsqrt (as_u a j)) with s; exact SA) ltac:(cbv beta; rewrite Hc; change (fsqrt (as_u a j)) with s; exact SA)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(cbv beta; rewrite Hc; change (fsqrt (as_u a j)) with s; exact Dom)) as SP.
  cbv beta in SP. rewrite Hc in SP. change (fsqrt (as_u a j)) with s in SP.
  pose proof (two_prod64_fst s s) as PF.
  unfold as_reduce. cbv zeta. cbn [fst snd]. rewrite !vsel_t by exact Hc.
  rewrite vtwo_sum_lane.
  unfold asin_reduced. rewrite (complement_branch (a j) Fx L). cbn [snd]. fold s.
  destruct (two_prod64 s s) as [sq se] eqn:Ep. cbn [fst snd] in PF, SP |- *.
  unfold vdiv, vsub, vmul, vsplat. cbv beta. rewrite vtwo_prod_fst. rewrite SP.
  unfold as_u, vmul, vsub, vsplat. cbv beta. rewrite Hc. cbv iota.
  rewrite PF. reflexivity.
Qed.

(** * The fast value on lanes *)

Definition as_comp_s (s1 ph pl : f64) : f64 * f64 :=
  let cl2 := fmul s1 asin_two in
  let '(th, tl1) := fast_two_sum64 ph cl2 in
  let tl2 := fadd tl1 pl in
  let '(dh, dl) := fast_two_sum64 th tl2 in
  let '(hh, hl) := two_sum64 (aw (fst asin_half_pi)) (aw (snd asin_half_pi)) in
  sub64 hh hl dh dl.

Lemma as_comp_lane fma s0 s1 j :
  (fst (as_comp fma s0 s1) j, snd (as_comp fma s0 s1) j) =
  as_comp_s (s1 j) (fmul (s0 j) asin_two) (snd (vtwo_prod fma s0 (vsplat asin_two)) j).
Proof. reflexivity. Qed.

Lemma as_series_lane' fma z j : finite (fst z j) -> finite (snd z j) -> bpow radix2 (-28) <= B (fst z j) ->
  B (fst z j) <= 0.7072 -> Rabs (B (snd z j)) <= bpow radix2 (-53) -> on_grid (-211) (B (snd z j)) ->
  (fst (as_series fma z) j, snd (as_series fma z) j) = asin_series (fst z j) (snd z j).
Proof. destruct z as [A B]. exact (as_series_lane fma A B j). Qed.

Local Transparent mul_f64_64.

Lemma as_fast_comp fma a comp j : finite (a j) -> SPLIT_UP_R <= B (a j) -> B (a j) <= 1 - / 9007199254740992 ->
  comp j = true ->
  (fst (as_fast fma (as_reduce fma a comp) comp) j, snd (as_fast fma (as_reduce fma a comp) comp) j) =
  fst (asin_fast (asin_reduced (a j))).
Proof.
  intros Fx L U Hc.
  destruct (reduced_complement (a j) Fx L U) as [zh [zl [Hred [Fzh [Fzl [Hzr [Hzg Hzb]]]]]]].
  pose proof (as_reduce_comp fma a comp j Fx L U Hc) as RL. rewrite Hred in RL. cbn [snd] in RL.
  assert (RH : fst (as_reduce fma a comp) j = zh) by exact (f_equal fst RL).
  assert (RZ : snd (as_reduce fma a comp) j = zl) by exact (f_equal snd RL).
  destruct (w_facts (a j) L U) as [[W1 W2] [Ww W0]]. set (w := sqrt ((1 - B (a j)) / 2)) in *.
  apply Rabs_le_inv in Hzb. destruct Hzb as [Zb1 Zb2].
  assert (E103 : / 2 ^ 103 <= / 1000000000000000000000000000000) by (interval with (i_prec 120)).
  assert (Esum_lo : bpow radix2 (-28) <= B zh + B zl).
  { assert (bpow radix2 (-28) <= / 134217728 * 0.99) by (bpow_num; lra).
    assert (/ 2 ^ 103 * w <= / 1000000000000000000000000000000 * w) by (apply Rmult_le_compat_r; lra). nra. }
  assert (Esum_hi : B zh + B zl <= 0.3828).
  { assert (/ 2 ^ 103 * w <= / 1000000000000000000000000000000 * w) by (apply Rmult_le_compat_r; lra). nra. }
  assert (Hzh_lo : bpow radix2 (-28) <= B zh) by (rewrite Hzr; apply rndF_ge_bpow; [lia | exact Esum_lo]).
  assert (Hzh_hi : B zh <= bpow radix2 (-1)).
  { rewrite Hzr. apply round_le_generic; [exact _ | exact _ | apply fmt_bpow; lia | ]. rewrite bp1. lra. }
  rewrite bp1 in Hzh_hi.
  assert (Hlo : Rabs (B zl) <= bpow radix2 (-52) * Rabs (B zh)).
  { apply lo_bound; [ | exact Hzr]. rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-28)); lra).
    apply Rle_trans with (bpow radix2 (-28)); [apply bpow_le; lia | exact Hzh_lo]. }
  rewrite (Rabs_pos_eq (B zh)) in Hlo by (pose proof (bpow_gt_0 radix2 (-28)); lra).
  assert (Hzl : Rabs (B zl) <= bpow radix2 (-53)).
  { apply Rle_trans with (1 := Hlo). replace (-52)%Z with (-53 + 1)%Z by reflexivity. rewrite bpow_plus.
    change (bpow radix2 1) with 2. pose proof (bpow_gt_0 radix2 (-53)). nra. }
  assert (L28 : bpow radix2 (-28) <= B zh) by exact Hzh_lo.
  assert (U72 : B zh <= 0.7072) by lra.
  assert (SL := as_series_lane' fma (as_reduce fma a comp) j
    (eq_ind_r (fun v => finite v) Fzh RH) (eq_ind_r (fun v => finite v) Fzl RZ)
    (eq_ind_r (fun v => bpow radix2 (-28) <= B v) L28 RH) (eq_ind_r (fun v => B v <= 0.7072) U72 RH)
    (eq_ind_r (fun v => Rabs (B v) <= bpow radix2 (-53)) Hzl RZ) (eq_ind_r (fun v => on_grid (-211) (B v)) Hzg RZ)).
  assert (SL2 := eq_trans SL (f_equal2 asin_series RH RZ)). clear SL.
  destruct (fast_dw zh zl Fzh Fzl L28 U72 Hzr Hzl Hzg) as [h [l [Hs [Fh [Fl [Nrm Err]]]]]].
  rewrite Hs in SL2.
  assert (S0 : fst (as_series fma (as_reduce fma a comp)) j = h) by exact (f_equal fst SL2).
  assert (S1 : snd (as_series fma (as_reduce fma a comp)) j = l) by exact (f_equal snd SL2).
  (* the range of the series' leading word *)
  assert (Hxb : 0 <= B zh + B zl <= 1) by (split; [pose proof (bpow_gt_0 radix2 (-28)); lra | lra]).
  pose proof (asin_nonneg _ Hxb) as Z0. pose proof (asin_ge _ Hxb) as Zge. pose proof (asin_bound (B zh + B zl)) as [_ Zhalf].
  pose proof half_pi_le as Ph.
  apply Rabs_le_inv in Err. destruct Err as [Er1 Er2].
  assert (Hb63 : bpow radix2 (-63) <= / 1000000000000000000) by (bpow_num; interval with (i_prec 100)).
  set (Z := asin (B zh + B zl)) in *.
  assert (Hbz : bpow radix2 (-63) * Z <= / 1000000000000000000 * Z) by (apply Rmult_le_compat_r; lra).
  assert (Hhl_lo : bpow radix2 (-29) <= B h + B l).
  { pose proof (bpow_gt_0 radix2 (-28)) as P28.
    assert (bpow radix2 (-29) <= 0.99 * bpow radix2 (-28)) by (replace (-29)%Z with (-28 + -1)%Z by reflexivity; rewrite bpow_plus; change (bpow radix2 (-1)) with (/ 2); lra).
    pose proof (bpow_gt_0 radix2 (-28)). nra. }
  assert (Hhl_hi : B h + B l <= 2) by nra.
  assert (Hh_lo : bpow radix2 (-29) <= B h) by (rewrite Nrm; apply rndF_ge_bpow; [lia | exact Hhl_lo]).
  assert (Hh_hi : B h <= 2) by (rewrite Nrm; apply rndF_le_two; exact Hhl_hi).
  destruct two_val as [Bt Ft].
  assert (Bh1 : Rabs (B (fst (as_series fma (as_reduce fma a comp)) j)) <= bpow radix2 1).
  { rewrite S0. pose proof (bpow_gt_0 radix2 (-29)). rewrite Rabs_pos_eq by lra. change (bpow radix2 1) with 2. lra. }
  assert (Bt1 : Rabs (B (vsplat asin_two j)) <= bpow radix2 1) by (unfold vsplat; rewrite Bt, Rabs_pos_eq by lra; change (bpow radix2 1) with 2; lra).
  assert (DomH : in_two_prod_domain (B (fst (as_series fma (as_reduce fma a comp)) j)) (B (vsplat asin_two j))).
  { right. rewrite S0. unfold vsplat. rewrite Bt, Rabs_mult, (Rabs_pos_eq (B h)), (Rabs_pos_eq 2) by (pose proof (bpow_gt_0 radix2 (-29)); lra).
    pose proof (bpow_gt_0 radix2 (-29)). apply Rle_trans with (bpow radix2 (-29)); [apply bpow_le; lia | lra]. }
  pose proof (vtwo_prod_snd fma 1 1 (fst (as_series fma (as_reduce fma a comp))) (vsplat asin_two) j
    ltac:(rewrite S0; exact Fh) Ft Bh1 Bt1 ltac:(lia) ltac:(lia) ltac:(lia) DomH) as SP.
  rewrite S0 in SP.
  assert (Pair : (fst (as_fast fma (as_reduce fma a comp) comp) j, snd (as_fast fma (as_reduce fma a comp) comp) j) =
    (vselect comp (fst (as_comp fma (fst (as_series fma (as_reduce fma a comp))) (snd (as_series fma (as_reduce fma a comp)))))
       (fst (as_series fma (as_reduce fma a comp))) j,
     vselect comp (snd (as_comp fma (fst (as_series fma (as_reduce fma a comp))) (snd (as_series fma (as_reduce fma a comp)))))
       (snd (as_series fma (as_reduce fma a comp))) j)) by reflexivity.
  rewrite Pair. rewrite !vsel_t by exact Hc. cbn [fst].
  rewrite as_comp_lane. rewrite SP, S0, S1. unfold vsplat. cbv beta.
  pose proof (two_prod64_fst h asin_two) as PF.
  rewrite Hred. unfold asin_fast. cbv iota. rewrite Hs. unfold mul_f64_64, as_comp_s.
  destruct (two_prod64 h asin_two) as [ph pl] eqn:EP. cbn [fst snd] in PF |- *. rewrite <- PF.
  reflexivity.
Qed.

Lemma as_fast_direct fma a comp j : finite (a j) -> bpow radix2 (-28) <= B (a j) ->
  asin_le (a j) asin_split = true -> comp j = false ->
  (fst (as_fast fma (as_reduce fma a comp) comp) j, snd (as_fast fma (as_reduce fma a comp) comp) j) =
  fst (asin_fast (asin_reduced (a j))).
Proof.
  intros Fx L Hle Hc.
  pose proof (le_split (a j) Fx Hle) as U. destruct zero_val as [Z0 Fz].
  pose proof (as_reduce_direct fma a comp j Hc) as RD.
  assert (RH : fst (as_reduce fma a comp) j = a j) by exact (f_equal fst RD).
  assert (RZ : snd (as_reduce fma a comp) j = asin_zero) by exact (f_equal snd RD).
  assert (Hz1 : Rabs (B (snd (as_reduce fma a comp) j)) <= bpow radix2 (-53)) by (rewrite RZ, Z0, Rabs_R0; apply bpow_ge_0).
  assert (Hz2 : on_grid (-211) (B (snd (as_reduce fma a comp) j))) by (rewrite RZ, Z0; apply grid_0).
  assert (SL := as_series_lane' fma (as_reduce fma a comp) j
    (eq_ind_r (fun v => finite v) Fx RH) (eq_ind_r (fun v => finite v) Fz RZ)
    (eq_ind_r (fun v => bpow radix2 (-28) <= B v) L RH) (eq_ind_r (fun v => B v <= 0.7072) U RH)
    Hz1 Hz2).
  assert (SL2 := eq_trans SL (f_equal2 asin_series RH RZ)). clear SL.
  assert (Pair : (fst (as_fast fma (as_reduce fma a comp) comp) j, snd (as_fast fma (as_reduce fma a comp) comp) j) =
    (vselect comp (fst (as_comp fma (fst (as_series fma (as_reduce fma a comp))) (snd (as_series fma (as_reduce fma a comp)))))
       (fst (as_series fma (as_reduce fma a comp))) j,
     vselect comp (snd (as_comp fma (fst (as_series fma (as_reduce fma a comp))) (snd (as_series fma (as_reduce fma a comp)))))
       (snd (as_series fma (as_reduce fma a comp))) j)) by reflexivity.
  rewrite Pair. rewrite !vsel_f by exact Hc. rewrite SL2.
  unfold asin_reduced. rewrite Hle. unfold asin_fast. cbv iota. reflexivity.
Qed.

Lemma asin_le_flt x : finite x -> asin_le x asin_split = negb (flt asin_split x).
Proof.
  intros Fx. destruct split_val as [Bs Fs]. unfold asin_le, asin_cmp, flt, fcmp64.
  rewrite (Bcompare_correct 53 1024 x asin_split Fx Fs), (Bcompare_correct 53 1024 asin_split x Fs Fx).
  destruct (Rcompare_spec (B x) (B asin_split)) as [L | E | G].
  - rewrite (Rcompare_Gt _ _ L). reflexivity.
  - rewrite E, (Rcompare_Eq (B asin_split) (B asin_split) eq_refl). reflexivity.
  - rewrite (Rcompare_Lt _ _ G). reflexivity.
Qed.

Lemma land_pos v : finite v -> 0 < B v -> Z.land (bits_of_b64 v) (asin_sign_bit - 1) = bits_of_b64 v.
Proof.
  intros Fv Pv. destruct (abs_split v Fv) as [n0 [Rv [Hav [Fn [Nn [[Hb Bv] | [Hb Bv]]]]]]].
  - rewrite Hb. apply land_mask. exact Rv.
  - exfalso. lra.
Qed.

Lemma b64_abs_scalar x : finite x -> B x <> 0 ->
  b64_abs x = aw (Z.land (bits_of_b64 x) (asin_sign_bit - 1)).
Proof.
  intros Fx Nz. destruct (abs_split x Fx) as [n0 [R0 [Ha [Fa [Na Hs]]]]]. rewrite Ha.
  apply f64_ext.
  - rewrite B_abs. destruct Hs as [[_ E] | [_ E]]; rewrite E.
    + rewrite Rabs_pos_eq by exact Na. reflexivity.
    + rewrite Rabs_Ropp, Rabs_pos_eq by exact Na. reflexivity.
  - rewrite B_abs. now apply Rabs_no_R0.
Qed.

(** * The scalar fast value's range *)

Lemma fast_facts x : finite x -> / 67108864 <= B x -> B x <= 1 - / 9007199254740992 ->
  exists yh yl st, asin_fast (asin_reduced x) = ((yh, yl), st) /\ finite yh /\ finite yl /\
    bpow radix2 (-28) <= B yh <= 2 /\ B yh = rndF (B yh + B yl) /\
    Rabs (asin (B x) - (B yh + B yl)) <= bpow radix2 (-62) * Rabs (asin (B x)).
Proof.
  intros Fx L U.
  pose proof quarter_pi_le as Pq. pose proof half_pi_le as Ph. pose proof PI_RGT_0 as Ppos.
  assert (Hxb : 0 <= B x <= 1) by (split; [ | lra]; assert (0 < / 67108864) by (apply Rinv_0_lt_compat; lra); lra).
  pose proof (asin_nonneg _ Hxb) as Z0. pose proof (asin_ge _ Hxb) as Zge. pose proof (asin_bound (B x)) as [_ Zhalf].
  set (Z := asin (B x)) in *.
  assert (HZr : / 67108864 <= Z <= 1.6) by lra.
  assert (Hb63 : bpow radix2 (-63) <= bpow radix2 (-62)) by (apply bpow_le; lia).
  destruct (asin_le x asin_split) eqn:Hle.
  - assert (L28 : bpow radix2 (-28) <= B x).
    { apply Rle_trans with (/ 67108864); [bpow_num; interval with (i_prec 100) | exact L]. }
    destruct (fast_direct x Fx L28 Hle) as [yh [yl [Hf [Fyh [Fyl [Nrm Err]]]]]].
    assert (Err62 : Rabs (B yh + B yl - Z) <= bpow radix2 (-62) * Z).
    { apply Rle_trans with (1 := Err). apply Rmult_le_compat_r; [lra | exact Hb63]. }
    destruct (dw_range yh yl Z Nrm HZr Err62) as [[R1 R2] [Hyh Hsum]].
    exists yh, yl, (yh, yl). repeat split; try assumption.
    rewrite Rabs_minus_sym, (Rabs_pos_eq Z) by lra. exact Err62.
  - assert (HSU : SPLIT_UP <= B x) by (apply gt_split_exact; [exact Fx | exact U | exact Hle]).
    destruct (fast_complement x Fx ltac:(unfold SPLIT_UP_R; unfold SPLIT_UP in HSU; rewrite p53; lra) U)
      as [yh [yl [dh [dl [Hf [Fyh [Fyl [Fdh [Fdl [Nrm [Hdh [Hdl [Err Errd]]]]]]]]]]]]].
    destruct (dw_range yh yl Z Nrm HZr Err) as [[R1 R2] [Hyh Hsum]].
    exists yh, yl, (dh, dl). repeat split; try assumption.
    rewrite Rabs_minus_sym, (Rabs_pos_eq Z) by lra. exact Err.
Qed.

Lemma live_word_asin w : (flt (b64_abs w) asin_one && negb (flt (b64_abs w) asin_is_x))%bool = true ->
  finite w /\ Rabs (B w) < 1 /\ B asin_is_x <= Rabs (B w).
Proof.
  intros H. apply andb_prop in H. destruct H as [H1 H2]. apply negb_true_iff in H2.
  destruct one_val as [V1 F1]. destruct is_x_val as [Fi Vi].
  destruct w as [s | s | s pl Hpl | s mx ex Hx].
  - exfalso. assert (Pi : 0 < B asin_is_x) by (rewrite Vi; apply Rmult_lt_0_compat; [apply IZR_lt; lia | apply bpow_gt_0]).
    unfold flt, fcmp64 in H2. assert (Fz : finite (b64_abs (B754_zero 53 1024 s))) by reflexivity.
    rewrite (Bcompare_correct 53 1024 _ _ Fz Fi) in H2. rewrite B_abs in H2. change (B (B754_zero 53 1024 s)) with 0 in H2.
    rewrite Rabs_R0, (Rcompare_Lt _ _ Pi) in H2. discriminate.
  - exfalso. unfold flt, fcmp64 in H1. vm_compute in H1. destruct s; discriminate.
  - exfalso. unfold flt, fcmp64 in H1. vm_compute in H1. discriminate.
  - assert (Fx : finite (B754_finite 53 1024 s mx ex Hx)) by reflexivity.
    assert (Fa : finite (b64_abs (B754_finite 53 1024 s mx ex Hx))) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
    split; [exact Fx | ].
    unfold flt, fcmp64 in H1, H2. rewrite (Bcompare_correct 53 1024 _ _ Fa F1) in H1.
    rewrite (Bcompare_correct 53 1024 _ _ Fa Fi) in H2. rewrite B_abs, V1 in H1. rewrite B_abs in H2.
    destruct (Rcompare_spec (Rabs (B (B754_finite 53 1024 s mx ex Hx))) 1) as [L1 | E1 | G1]; try discriminate H1.
    destruct (Rcompare_spec (Rabs (B (B754_finite 53 1024 s mx ex Hx))) (B asin_is_x)) as [L2 | E2 | G2]; try discriminate H2.
    + split; [exact L1 | lra].
    + split; [exact L1 | lra].
Qed.

Lemma as_y_lane fma a comp i : finite (a i) -> / 67108864 <= B (a i) -> B (a i) <= 1 - / 9007199254740992 ->
  (comp i = true <-> asin_le (a i) asin_split = false) ->
  (fst (as_fast fma (as_reduce fma a comp) comp) i, snd (as_fast fma (as_reduce fma a comp) comp) i) =
  fst (asin_fast (asin_reduced (a i))).
Proof.
  intros Fx L U Iff.
  destruct (comp i) eqn:Hc.
  - assert (Hle : asin_le (a i) asin_split = false) by (apply Iff; reflexivity).
    assert (HSU : SPLIT_UP <= B (a i)) by (apply gt_split_exact; [exact Fx | exact U | exact Hle]).
    apply as_fast_comp; [exact Fx | | exact U | exact Hc].
    unfold SPLIT_UP_R; unfold SPLIT_UP in HSU; rewrite p53; lra.
  - assert (Hle : asin_le (a i) asin_split = true).
    { destruct (asin_le (a i) asin_split) eqn:E; [reflexivity | exfalso; discriminate (proj2 Iff eq_refl)]. }
    apply as_fast_direct; [exact Fx | | exact Hle | exact Hc].
    apply Rle_trans with (/ 67108864); [bpow_num; interval with (i_prec 100) | exact L].
Qed.

(** * The theorem *)

Theorem asin_lanes_ok fma x i : asin_out fma x i = asin_entry (x i).
Proof.
  unfold asin_out. cbv zeta.
  destruct (as_live (vabs x) i) eqn:Lv; [ | rewrite andb_false_r; reflexivity].
  rewrite andb_true_r.
  destruct (live_word_asin (x i) Lv) as [Fx [Ab1 AbX]].
  pose proof is_x_lo as Ilo. destruct is_x_val as [Fi Vi].
  assert (Fa : finite (b64_abs (x i))) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
  assert (Ba : B (b64_abs (x i)) = Rabs (B (x i))) by apply B_abs.
  assert (Nz : B (x i) <> 0) by (intros Z; rewrite Z, Rabs_R0 in AbX; lra).
  assert (Vsel : vselect (as_live (vabs x)) (vabs x) (vsplat asin_half) i = b64_abs (x i)) by (apply vsel_t; exact Lv).
  assert (Lo : / 67108864 <= B (b64_abs (x i))) by (rewrite Ba; lra).
  assert (Up : B (b64_abs (x i)) <= 1 - / 9007199254740992) by (apply lt_one_le; [exact Fa | rewrite Ba; exact Ab1]).
  destruct split_val as [Bs Fs].
  assert (Iff : vlt (vsplat asin_split) (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half)) i = true <->
                asin_le (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half) i) asin_split = false).
  { assert (Cc : vlt (vsplat asin_split) (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half)) i =
                 flt asin_split (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half) i)) by reflexivity.
    rewrite Cc, Vsel, (asin_le_flt _ Fa).
    destruct (flt asin_split (b64_abs (x i))); simpl; split; intro H; first [reflexivity | discriminate]. }
  destruct (fast_facts (b64_abs (x i)) Fa Lo Up) as [yh [yl [st [Hf [Fyh [Fyl [Rg [Nrm Err]]]]]]]].
  pose proof (as_y_lane fma (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half))
    (vlt (vsplat asin_split) (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half))) i
    ltac:(rewrite Vsel; exact Fa) ltac:(rewrite Vsel; exact Lo) ltac:(rewrite Vsel; exact Up) Iff) as Y.
  rewrite Vsel in Y. rewrite Hf in Y. cbn [fst] in Y.
  assert (Yh : fst (as_fast fma (as_reduce fma (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half))
    (vlt (vsplat asin_split) (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half)))) (vlt (vsplat asin_split)
    (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half)))) i = yh) by exact (f_equal fst Y).
  assert (Yl : snd (as_fast fma (as_reduce fma (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half))
    (vlt (vsplat asin_split) (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half)))) (vlt (vsplat asin_split)
    (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half)))) i = yl) by exact (f_equal snd Y).
  rewrite ll_relative_lane, Yh, Yl.
  destruct Rg as [R1 R2].
  assert (Acc : lane_relative yh yl asin_eps = match decide_with yh yl asin_eps with Some _ => true | None => false end).
  { apply lane_relative_eq; [exact Fyh | | ].
    - rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-28)); lra).
      apply Rle_trans with (bpow radix2 (-28)); [apply bpow_le; lia | exact R1].
    - rewrite Rabs_pos_eq by (pose proof (bpow_gt_0 radix2 (-28)); lra).
      apply Rle_lt_trans with 2; [exact R2 | apply Rlt_le_trans with (bpow radix2 2); [change (bpow radix2 2) with 4; lra | apply bpow_le; lia]]. }
  destruct (lane_relative yh yl asin_eps) eqn:LR; [ | reflexivity].
  destruct (decide_with yh yl asin_eps) as [r | ] eqn:Dc; [ | discriminate Acc].
  pose proof (decide_with_hi _ _ _ _ Dc) as Rh. subst r.
  assert (Pyh : 0 < B yh) by (apply Rlt_le_trans with (bpow radix2 (-28)); [apply bpow_gt_0 | exact R1]).
  assert (Hn : asin_is_nan (x i) = false) by (destruct (x i); first [reflexivity | discriminate Fx]).
  unfold asin_entry. rewrite Hn. cbv zeta. rewrite <- (b64_abs_scalar (x i) Fx Nz).
  destruct one_val as [V1 F1].
  assert (C1 : asin_cmp (b64_abs (x i)) asin_one = Some Lt).
  { unfold asin_cmp. rewrite (Bcompare_correct 53 1024 _ _ Fa F1), V1, Ba. rewrite (Rcompare_Lt _ _ Ab1). reflexivity. }
  assert (C2 : asin_cmp (b64_abs (x i)) asin_is_x = Some (Rcompare (Rabs (B (x i))) (B asin_is_x))).
  { unfold asin_cmp. rewrite (Bcompare_correct 53 1024 _ _ Fa Fi), Ba. reflexivity. }
  rewrite C1. cbv iota. rewrite C2.
  destruct (Rcompare_spec (Rabs (B (x i))) (B asin_is_x)) as [L2 | E2 | G2]; [exfalso; lra | | ]; cbv iota;
  unfold asin_positive; cbv zeta; rewrite Hf; cbv iota; unfold asin_decide; cbn [fst snd]; rewrite Dc;
  unfold asin_with_sign; rewrite (land_pos yh Fyh Pyh);
  change (vto_float (vor_u (vto_bits (fst (as_fast fma (as_reduce fma (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half))
    (vlt (vsplat asin_split) (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half)))) (vlt (vsplat asin_split)
    (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half)))))) (vand_u (vto_bits x) (usplat asin_sign_bit))) i)
    with (b64_of_bits (Z.lor (bits_of_b64 (fst (as_fast fma (as_reduce fma (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half))
    (vlt (vsplat asin_split) (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half)))) (vlt (vsplat asin_split)
    (vselect (as_live (vabs x)) (vabs x) (vsplat asin_half)))) i)) (Z.land (bits_of_b64 (x i)) asin_sign_bit)));
  rewrite Yh; reflexivity.
Qed.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem asin_slice_ok fma pad plan xs :
  LaneDriver.drive (asin_entry) pad
    (fun _ x => asin_out fma x) plan xs
  = List.map (asin_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i _. apply asin_lanes_ok.
Qed.
