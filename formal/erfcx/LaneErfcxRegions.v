(** The table and middle regions of [erfcx]'s lane kernel return the scalar
    [erfcx_entry64]: a lane whose fast value passes the relative test returns
    its high word, and any other lane takes the scalar function's accurate path. *)

From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul Encodings IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingTest LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
From Q Require Q256.
Require Import StageGappa ErfcxReciprocal ErfcxSquare ErfcxEntryTables ErfcxMiddlePolynomial ErfcxProduct ErfcxMiddleValue
  ErfcxDecision ErfcxOneThreshold ErfcxReflectionSquare ErfcxAccurateReflectionEntry ErfcxAccurateTaylorEntry
  ErfcxAccurateProduct ErfcxTableFast ErfcxMiddleFast ErfcxTailFast ErfcxScaledFast ErfcxScaledAnalytic
  ErfcxReflectionFast ErfcxPublicModel ErfcxTableEntry LaneLn1p LaneLnTop LaneErfcxTable LaneErfcxMiddle.
Open Scope R_scope.

Definition acc_T (x : f64) : f64 := Q256.to_f64 (q_taylor x).
Definition acc_A (x : f64) : f64 := Q256.to_f64 (q_asym x).
Definition acc_N (x : f64) : f64 := Q256.to_f64 (q_negative x).

(** Small facts of [ErfcxPublicEntry], restated so this file does not depend on the analytic chain. *)
Lemma erfcx_limit_finite' : finite reflection_limit.
Proof. exact (bits_finite 13851560577301767119 true 7495322764862415 (-48) eq_refl). Qed.
Lemma erfcx_one_range' : -/2<B erfcx_one_neg /\ B erfcx_one_pos<16.
Proof.
  destruct erfcx_one_pos_ok as [_ P];destruct erfcx_one_neg_ok as [_ N].
  rewrite P,N;bpow_num;split;lra.
Qed.
Lemma erfcx_finite_screen' x : finite x -> is_nan 53 1024 x = false /\ erfcx_eq x erfcx_infinity = false.
Proof. intros F; destruct x; try discriminate; split; reflexivity. Qed.
Lemma erfcx_regular_special' x : finite x -> B reflection_limit < B x ->
  erfcx_special64 x = if erfcx_le erfcx_one_neg x && erfcx_le x erfcx_one_pos then Some one else None.
Proof.
  intros Fx X. destruct (erfcx_finite_screen' x Fx) as [Nan Inf].
  assert (Overflow : erfcx_le x reflection_limit = false)
    by (apply erfcx_le_false; [exact Fx | apply erfcx_limit_finite' | exact X]).
  unfold erfcx_special64. rewrite Nan, Overflow, Inf. reflexivity.
Qed.

(** * The scalar dispatch, by region *)

Lemma regular_table x : finite x -> -/2 <= B x < 16 ->
  erfcx_regular64 x = erfcx_fallback (table_fast64 x) (fun _ => q_taylor x).
Proof.
  intros Fx X. destruct erfcx_negative_half_ok as [Fn N]. destruct reflection_sixteen_ok as [F16 V16].
  assert (Neg : erfcx_lt x erfcx_negative_half = false) by (apply erfcx_lt_false; [exact Fx | exact Fn | rewrite N; lra]).
  assert (Lt : erfcx_lt x reflection_sixteen = true) by (apply erfcx_lt_true; [exact Fx | exact F16 | rewrite V16; lra]).
  unfold erfcx_regular64. rewrite Neg, Lt. reflexivity.
Qed.

Lemma regular_middle x : finite x -> 16 <= B x < 512 ->
  erfcx_regular64 x = erfcx_fallback (middle_fast64 x) (fun _ => q_asym x).
Proof.
  intros Fx X. destruct erfcx_negative_half_ok as [Fn N]. destruct reflection_sixteen_ok as [F16 V16].
  destruct erfcx_five_twelve_ok as [F512 V512].
  assert (Neg : erfcx_lt x erfcx_negative_half = false) by (apply erfcx_lt_false; [exact Fx | exact Fn | rewrite N; lra]).
  assert (Lt : erfcx_lt x reflection_sixteen = false) by (apply erfcx_lt_false; [exact Fx | exact F16 | rewrite V16; lra]).
  assert (Lt2 : erfcx_lt x erfcx_five_twelve = true) by (apply erfcx_lt_true; [exact Fx | exact F512 | rewrite V512; lra]).
  unfold erfcx_regular64. rewrite Neg, Lt, Lt2. reflexivity.
Qed.

Lemma regular_negative x : finite x -> B x < -/2 ->
  erfcx_regular64 x = erfcx_fallback (reflection_fast64 x) (fun _ => q_negative x).
Proof.
  intros Fx X. destruct erfcx_negative_half_ok as [Fn N].
  assert (Neg : erfcx_lt x erfcx_negative_half = true) by (apply erfcx_lt_true; [exact Fx | exact Fn | rewrite N; lra]).
  unfold erfcx_regular64. rewrite Neg. reflexivity.
Qed.

Lemma regular_tail_unscaled x : finite x -> 512 <= B x -> B x <= B erfcx_scaled_limit ->
  erfcx_regular64 x = erfcx_fallback (tail_unscaled_fast64 x) (fun _ => q_asym x).
Proof.
  intros Fx X L. destruct erfcx_negative_half_ok as [Fn N]. destruct reflection_sixteen_ok as [F16 V16].
  destruct erfcx_five_twelve_ok as [F512 V512]. destruct erfcx_scaled_limit_ok as [Fl _].
  assert (Neg : erfcx_lt x erfcx_negative_half = false) by (apply erfcx_lt_false; [exact Fx | exact Fn | rewrite N; lra]).
  assert (Lt : erfcx_lt x reflection_sixteen = false) by (apply erfcx_lt_false; [exact Fx | exact F16 | rewrite V16; lra]).
  assert (Lt2 : erfcx_lt x erfcx_five_twelve = false) by (apply erfcx_lt_false; [exact Fx | exact F512 | rewrite V512; lra]).
  assert (Lt3 : erfcx_lt erfcx_scaled_limit x = false) by (apply erfcx_lt_false; [exact Fl | exact Fx | exact L]).
  unfold erfcx_regular64. rewrite Neg, Lt, Lt2, Lt3. reflexivity.
Qed.

Lemma regular_tail_scaled x : finite x -> B erfcx_scaled_limit < B x ->
  erfcx_regular64 x = erfcx_fallback (tail_scaled_fast64 x) (fun _ => q_asym x).
Proof.
  intros Fx L. destruct erfcx_negative_half_ok as [Fn N]. destruct reflection_sixteen_ok as [F16 V16].
  destruct erfcx_five_twelve_ok as [F512 V512]. destruct erfcx_scaled_limit_ok as [Fl [Vl Lower]].
  pose proof (bpow_gt_0 radix2 895).
  assert (B9 : 512 <= bpow radix2 895)
    by (apply Rle_trans with (bpow radix2 9); [change (bpow radix2 9) with 512; lra | apply bpow_le; lia]).
  assert (Neg : erfcx_lt x erfcx_negative_half = false) by (apply erfcx_lt_false; [exact Fx | exact Fn | rewrite N; lra]).
  assert (Lt : erfcx_lt x reflection_sixteen = false) by (apply erfcx_lt_false; [exact Fx | exact F16 | rewrite V16; lra]).
  assert (Lt2 : erfcx_lt x erfcx_five_twelve = false)
    by (apply erfcx_lt_false; [exact Fx | exact F512 | rewrite V512; lra]).
  assert (Lt3 : erfcx_lt erfcx_scaled_limit x = true) by (apply erfcx_lt_true; [exact Fl | exact Fx | exact L]).
  unfold erfcx_regular64. rewrite Neg, Lt, Lt2, Lt3. reflexivity.
Qed.

Lemma entry_regular x : finite x -> B reflection_limit < B x ->
  ~ (B erfcx_one_neg <= B x <= B erfcx_one_pos) -> erfcx_entry64 x = erfcx_regular64 x.
Proof.
  intros Fx X Ones. unfold erfcx_entry64. rewrite erfcx_regular_special' by assumption.
  destruct erfcx_one_pos_ok as [Fp _]. destruct erfcx_one_neg_ok as [Fn _].
  destruct (erfcx_le erfcx_one_neg x && erfcx_le x erfcx_one_pos) eqn:E; [ | reflexivity].
  exfalso. apply andb_true_iff in E as [A B0]. apply Ones. split.
  - exact (proj1 (erfcx_le_true _ _ Fn Fx) A).
  - exact (proj1 (erfcx_le_true _ _ Fx Fp) B0).
Qed.

(** * Ranges of the high words *)

Lemma middle_range x : finite x -> 16 <= B x <= 512 ->
  let '(h, l) := middle64 x in finite h /\ finite l /\ /2^21 <= B h <= 8.
Proof.
  intros Fx X.
  pose proof (reciprocal_ieee x Fx X) as R.
  pose proof (reciprocal_square_ieee x Fx X) as Sq.
  unfold reciprocal_square64 in Sq. unfold middle64.
  destruct (reciprocal64 x) as [yh yl].
  destruct R as [Fyh [Fyl [Yh [Yl [Yq Ye]]]]].
  destruct (square64 yh yl) as [th tl].
  destruct Sq as [Fth [Ftl [Th [Te Tq]]]].
  pose proof (correction_ieee th tl Fth Ftl Th Tq) as W.
  destruct (correction64 th tl) as [w wl].
  destruct W as [Fw [Fwl [We [Wh Wq]]]].
  destruct cs_ok as [Fcs [_ _]]. destruct csl_ok as [Fcsl [_ _]].
  destruct cs_range as [Ch [Chlo Cq]].
  assert (Yq' : - /2^51 <= B yl/B yh <= /2^51) by nra.
  pose proof (product_ieee cs csl yh yl Fcs Fcsl Fyh Fyl ltac:(lra) ltac:(lra) Cq Yq') as Z.
  destruct (product64 cs csl yh yl) as [zh zl].
  destruct Z as [Fzh [Fzl [Ze [Zh [Zq Zscale]]]]].
  assert (CZ : 9/8192 <= B cs*B yh <= 5/128) by nra.
  assert (Zid : B zh = (B zh/(B cs*B yh))*(B cs*B yh)) by (field; split; lra).
  assert (Zh' : /1024 <= B zh <= 2).
  { set (p := B cs*B yh) in *. set (r := B zh/p) in *. clear - CZ Zscale Zid. nra. }
  pose proof (product_normalized_ieee zh zl w wl Fzh Fzl Fw Fwl Zh' ltac:(lra) Zq Wq) as Out.
  destruct (product64 zh zl w wl) as [h l].
  destruct Out as (Fh & Fl & Oe & Oh & Ol & Oscale & Norm).
  split; [exact Fh | split; [exact Fl | exact Oh]].
Qed.

(** * The relative test and the fallback *)

Lemma fmul_one_gen x : finite x -> B x <> 0 -> fmul x one = x.
Proof.
  intros Fx Nz. destruct one_ok as [Fo Bo].
  destruct (fmul_exact x one Fx Fo ltac:(rewrite Bo, Rmult_1_r; apply B_fmt)
    ltac:(rewrite Bo, Rmult_1_r; exact (abs_B2R_lt_emax 53 1024 x))) as [Fv V].
  symmetry. apply f64_ext; [ | exact Nz]. rewrite V, Bo. ring.
Qed.


Lemma finish_unit h l q : finite h -> bpow radix2 (-900) <= Rabs (B h) -> Rabs (B h) < bpow radix2 1024 -> B h <> 0 ->
  (if lane_relative h l erfcx_eps then fmul h one else Q256.to_f64 q) =
  erfcx_fallback (erfcx_decide64 h l) (fun _ => q).
Proof.
  intros Fh Lo Hi Nz. rewrite (lane_relative_eq h l erfcx_eps Fh Lo Hi).
  unfold erfcx_decide64, erfcx_fallback.
  destruct (decide_with h l erfcx_eps) as [v |] eqn:D; [ | reflexivity].
  rewrite (decide_with_hi _ _ _ _ D). exact (fmul_one_gen h Fh Nz).
Qed.

Definition tval (x : vec) (i : nat) : f64 :=
  let y := table_lane x in
  if lane_relative (fst y i) (snd y i) erfcx_eps then fmul (fst y i) one else acc_T (x i).

Definition yaval fma (x : vec) (i : nat) : f64 :=
  let y := er_middle fma x in
  if lane_relative (fst y i) (snd y i) erfcx_eps then fmul (fst y i) one else acc_A (x i).

Theorem tval_ok x i : finite (x i) -> -/2 <= B (x i) < 16 -> ~ (B erfcx_one_neg <= B (x i) <= B erfcx_one_pos) ->
  tval x i = erfcx_entry64 (x i).
Proof.
  intros Fx X Ones. pose proof reflection_limit_value as Lim.
  rewrite (entry_regular (x i) Fx ltac:(lra) Ones), (regular_table (x i) Fx X).
  unfold table_fast64.
  pose proof (table_lane_ok x i Fx X) as TL.
  pose proof (table_eval_normalized_ieee (x i) Fx X) as TN.
  destruct (table_eval64 (x i)) as [h l] eqn:TE.
  destruct TN as (Fh & Fl & _ & _ & Hr).
  destruct (dw_inj (table_lane x) i h l TL) as [T1 T2].
  unfold tval. rewrite T1, T2. unfold acc_T.
  assert (P : 0 < B h) by (pose proof (bpow_gt_0 radix2 (-9)); lra).
  apply finish_unit; try exact Fh; [ | | lra].
  - rewrite Rabs_pos_eq by lra. apply Rle_trans with (bpow radix2 (-9)); [apply bpow_le; lia | lra].
  - rewrite Rabs_pos_eq by lra. apply Rle_lt_trans with 8; [lra | change 8 with (bpow radix2 3); apply bpow_lt; lia].
Qed.

Theorem yaval_ok fma x i : finite (x i) -> 16 <= B (x i) < 512 -> yaval fma x i = erfcx_entry64 (x i).
Proof.
  intros Fx X. pose proof reflection_limit_value as Lim.
  destruct erfcx_one_range' as [N P].
  assert (Ones : ~ (B erfcx_one_neg <= B (x i) <= B erfcx_one_pos)) by lra.
  rewrite (entry_regular (x i) Fx ltac:(lra) Ones), (regular_middle (x i) Fx X).
  unfold middle_fast64.
  pose proof (er_middle_lane fma x i Fx ltac:(lra)) as ML.
  pose proof (middle_range (x i) Fx ltac:(lra)) as MR.
  destruct (middle64 (x i)) as [h l] eqn:ME.
  destruct MR as (Fh & Fl & Hr).
  destruct (dw_inj (er_middle fma x) i h l ML) as [T1 T2].
  unfold yaval. rewrite T1, T2. unfold acc_A.
  assert (P0 : 0 < B h) by (assert (0 < /2^21) by (apply Rinv_0_lt_compat; apply pow_lt; lra); lra).
  apply finish_unit; try exact Fh; [ | | lra].
  - rewrite Rabs_pos_eq by lra. apply Rle_trans with (/2^21); [ | lra].
    change (/2^21) with (/2^21). replace (/2^21) with (bpow radix2 (-21)) by (bpow_num; simpl; field).
    apply bpow_le; lia.
  - rewrite Rabs_pos_eq by lra. apply Rle_lt_trans with 8; [lra | change 8 with (bpow radix2 3); apply bpow_lt; lia].
Qed.
