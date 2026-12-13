(** The bounded exponentials on SIMD lanes (docs/lanes.md,
    crates/morphiq-numerics/src/exp/bounded.rs): [in_domain_lanes] gives each
    lane [fast_exp_entry64] of its argument and [in_domain_coarse_lanes]
    [fast_exp_quadratic64], whatever the word is, and a chunk of the slice
    engine holds the public entry's word in every lane. *)

From Coq Require Import ZArith Lia Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 Encodings RoundingTest LaneModel LaneInt.
Require Import StageGappa ExpStageTables ExpStageReduction ErfcxReciprocal FastExpTables FastExpReduction FastExpScale
  FastExpPolynomial FastExpReconstruction FastExpQuadratic FastExp.
Require ExpStageB.
Open Scope Z_scope.

(** [HIGH] of exp/bounded_tables.rs: the table's high word with the index
    removed from the bits the reduction index is shifted into. *)
Definition lfe_high_word (j : Z) : Z := fast_high_bits (Z.to_nat j) - j * 2 ^ 42.

(** [gather_wrapped] on a table of [n] words, [n] a power of two. *)
Definition vgather_wrapped (tab : Z -> Z) (n : Z) (index : words) : vec :=
  fun i => b64_of_bits (tab (Z.land (index i) (n - 1))).

Definition lfe_t (x : vec) : vec := vadd (vmul x (vsplat fx_inv)) (vsplat shifter).
Definition lfe_n (x : vec) : vec := vsub (lfe_t x) (vsplat shifter).
Definition lfe_bits (x : vec) : words := vto_bits (lfe_t x).
Definition lfe_scaled (x : vec) : vec :=
  vto_float (vadd_u (vto_bits (vgather_wrapped lfe_high_word 1024 (lfe_bits x)))
                    (vshl_u (lfe_bits x) 42)).

Definition lfe_cubic (x : vec) : vec :=
  let r := vsub (vsub x (vmul (lfe_n x) (vsplat fx_l1))) (vmul (lfe_n x) (vsplat fx_l2d)) in
  let r2 := vmul r r in
  let u := vadd r (vmul r2 (vadd (vsplat fx_c2) (vmul r (vsplat st_d3)))) in
  vmul (lfe_scaled x) (vadd (vsplat one) u).

Definition lfe_coarse (x : vec) : vec :=
  let r := vsub x (vmul (lfe_n x) (vsplat fx_step)) in
  let linear := vadd (vsplat one) (vmul (vsplat fx_c1) r) in
  let quadratic := vmul (vmul (vsplat fast_quad_half) r) r in
  vmul (lfe_scaled x) (vadd linear quadratic).

(** * The table scaling *)

Lemma lfe_bits_roundtrip b : 0 <= b < 2 ^ 64 -> bits_of_b64 (b64_of_bits b) = b.
Proof. intros H. apply bits_of_binary_float_of_bits. exact H. Qed.

Lemma lfe_high_range j : 0 <= j < 1024 -> 0 <= lfe_high_word j < 2 ^ 64.
Proof.
  intros J. unfold lfe_high_word.
  pose proof (fast_high_encoding (Z.to_nat j) ltac:(lia)) as H. lia.
Qed.

Lemma lfe_scaled_lane x i :
  let ni := bits_of_b64 (lfe_t x i) - bits_of_b64 shifter in
  lfe_scaled x i = fast_scaled_high64 (Z.to_nat (Z.land ni 1023)) (Z.shiftr ni 10).
Proof.
  intros ni.
  assert (Bt : lfe_bits x i = 4843621399236968448 + ni).
  { unfold ni, lfe_bits, vto_bits. rewrite shifter_bits. ring. }
  set (j := ni mod 1024). set (k := ni / 1024).
  assert (Jr : 0 <= j < 1024) by (apply Z.mod_pos_bound; lia).
  assert (Ni : ni = 1024 * k + j) by (apply Z.div_mod; lia).
  assert (Land : Z.land ni 1023 = j).
  { change 1023 with (Z.ones 10). rewrite Z.land_ones by lia. reflexivity. }
  assert (Shr : Z.shiftr ni 10 = k) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Idx : Z.land (lfe_bits x i) (1024 - 1) = j).
  { change (1024 - 1) with (Z.ones 10). rewrite Z.land_ones by lia. rewrite Bt.
    change 4843621399236968448 with (4730099022692352 * 2 ^ 10).
    rewrite Z.add_comm, Z.mod_add by lia. reflexivity. }
  rewrite Land, Shr. unfold fast_scaled_high64, lfe_scaled, vto_float, vadd_u, vshl_u, vto_bits, vgather_wrapped.
  rewrite Idx, (lfe_bits_roundtrip _ (lfe_high_range j Jr)).
  f_equal. rewrite Z.shiftl_mul_pow2 by lia. unfold two64.
  rewrite Zplus_mod_idemp_r, Bt. unfold lfe_high_word.
  replace (fast_high_bits (Z.to_nat j) - j * 2 ^ 42 + (4843621399236968448 + ni) * 2 ^ 42)
    with (fast_high_bits (Z.to_nat j) + k * 2 ^ 52 + (2151 * 2 ^ 29) * 2 ^ 64).
  - apply Z.mod_add. lia.
  - change 4843621399236968448 with (2151 * 2 ^ 51). rewrite Ni.
    change (2 ^ 51) with 2251799813685248. change (2 ^ 29) with 536870912.
    change (2 ^ 42) with 4398046511104. change (2 ^ 52) with 4503599627370496.
    change (2 ^ 64) with 18446744073709551616. ring.
Qed.

(** * The kernels *)

Theorem lfe_cubic_lane x i : lfe_cubic x i = fast_exp_entry64 (x i).
Proof.
  unfold fast_exp_entry64, fast_stage_of. cbv zeta.
  unfold lfe_cubic. unfold vmul at 1. unfold vadd at 1. rewrite (lfe_scaled_lane x i). cbv zeta.
  reflexivity.
Qed.

Theorem lfe_coarse_lane x i : lfe_coarse x i = fast_exp_quadratic64 (x i).
Proof.
  unfold fast_exp_quadratic64, fast_stage_of. cbv zeta.
  unfold lfe_coarse. unfold vmul at 1. rewrite (lfe_scaled_lane x i). cbv zeta.
  reflexivity.
Qed.

(** * A chunk of the slice engine

    [evaluate] enters the lanes only when every lane passes [|x| < 704];
    otherwise each element takes the scalar entry. *)

Definition lfe_704 : f64 := b64_of_bits 4649403665306615808.

Definition lfe_all_active (w : nat) (x : vec) : bool :=
  mask_bits w (vlt (vabs x) (vsplat lfe_704)) =? Z.ones (Z.of_nat w).

Lemma lfe_screen xi : flt (b64_abs xi) lfe_704 = ExpStageB.screen xi.
Proof.
  apply Bool.eq_true_iff_eq. unfold lfe_704.
  rewrite (flt_abs_bits xi 4649403665306615808 ltac:(split; lia)).
  unfold ExpStageB.screen. rewrite Z.ltb_lt. reflexivity.
Qed.

Lemma lfe_active_lane w x i : (i < w)%nat -> lfe_all_active w x = true -> ExpStageB.screen (x i) = true.
Proof.
  intros Hi H. apply Z.eqb_eq in H.
  assert (T : Z.testbit (mask_bits w (vlt (vabs x) (vsplat lfe_704))) (Z.of_nat i) = true).
  { rewrite H. apply Z.ones_spec_low. lia. }
  rewrite mask_bits_test in T. apply andb_true_iff in T. destruct T as [_ T].
  rewrite <- lfe_screen. exact T.
Qed.

Section Chunk.
Variable strong : f64 -> f64.

Definition lfe_exp_out (w : nat) (x : vec) (i : nat) : f64 :=
  if lfe_all_active w x then lfe_cubic x i else fast_exp_public64 (x i) (strong (x i)).

Definition lfe_coarse_out (w : nat) (x : vec) (i : nat) : f64 :=
  if lfe_all_active w x then lfe_coarse x i else fast_exp_coarse_public64 (x i) (strong (x i)).

Theorem lfe_exp_out_ok w x i : (i < w)%nat ->
  lfe_exp_out w x i = fast_exp_public64 (x i) (strong (x i)).
Proof.
  intros Hi. unfold lfe_exp_out. destruct (lfe_all_active w x) eqn:A; [ | reflexivity].
  unfold fast_exp_public64. rewrite (lfe_active_lane w x i Hi A). apply lfe_cubic_lane.
Qed.

Theorem lfe_coarse_out_ok w x i : (i < w)%nat ->
  lfe_coarse_out w x i = fast_exp_coarse_public64 (x i) (strong (x i)).
Proof.
  intros Hi. unfold lfe_coarse_out. destruct (lfe_all_active w x) eqn:A; [ | reflexivity].
  unfold fast_exp_coarse_public64. rewrite (lfe_active_lane w x i Hi A). apply lfe_coarse_lane.
Qed.

End Chunk.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem fast_exp_slice_ok strong pad plan xs :
  LaneDriver.drive (fun v => fast_exp_public64 v (strong v)) pad
    (fun w x => lfe_exp_out strong w x) plan xs
  = List.map (fun v => fast_exp_public64 v (strong v)) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply lfe_exp_out_ok, H.
Qed.

Theorem fast_exp_coarse_slice_ok strong pad plan xs :
  LaneDriver.drive (fun v => fast_exp_coarse_public64 v (strong v)) pad
    (fun w x => lfe_coarse_out strong w x) plan xs
  = List.map (fun v => fast_exp_coarse_public64 v (strong v)) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i H. apply lfe_coarse_out_ok, H.
Qed.
