(** The trigonometric lane kernels ([crates/morphiq-numerics/src/trig/lanes.rs]),
    first stage: [fast_pair] on lanes is the scalar [trig_fast] (TrigFast.v)
    on each lane's remainder, word for word.

    The lane's input is the pair [(hi, lo)] that [Reduced::of] leaves, which is
    [trig_q_split q] of the scalar remainder [q] ([trig_reduce64]); everything
    after that is the scalar operation sequence, so every stage is the scalar
    stage by reflexivity except the products: [vtwo_prod]'s error term is the
    scalar's where Dekker's product is exact ([vtwo_prod_snd]), and the proof
    of the scalar fast path already establishes that domain for each product. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Q Require Import Q256 Q256Real.
From Binary64 Require Import Binary64Add Binary64Mul Binary64Div IEEE64Div CheckedDivision CheckedQuotientRange IEEE64 IEEE64Add IEEE64Mul Encodings Grid RoundingTest LaneModel LaneInt LaneDw LaneTwoProd LaneRelative.
From Interval Require Import Tactic.
Require Import TrigTanFast TrigTanFastValue TrigTanEntry TrigTanDomain TrigTanScreenConstants LaneLnTop LaneLn1p TrigFastSelection TrigFastDecision TrigFastDomain TrigQuadrant TrigWindow TrigEntry TrigScreenConstants TrigAccurate StageGappa AsinKernel AsinSegment TrigTables TrigTable TrigTail TrigCosSquare TrigInput TrigQSplit TrigInputContract
  TrigOperandBounds TrigProducts TrigSinResidual TrigCosResidual TrigReconstruction TrigFast.
Import ListNotations.
Open Scope R_scope.

Definition vneg (a : vec) : vec := fun i => b64_opp (a i).

Section Lanes.
Variable fma : bool.

(** [fast_pair]'s first stage: the sign, the table index and the residual. *)
Definition tr_mask (hi : vec) : vmask := vlt hi (vsplat (b64_of_bits 0)).
Definition tr_flip_v (m : vmask) (v : vec) : vec := vselect m (vneg v) v.
Definition tr_i (h : vec) : vec :=
  vsub (vadd (vmul h (vsplat trig_64)) (vsplat trig_shifter)) (vsplat trig_shifter).
Definition tr_t (h l i : vec) : dwv :=
  vtwo_sum (vsub h (vmul i (vsplat trig_inv64))) l.

(** The residual polynomials and reconstruction factors. *)
Definition tr_horner (u : vec) (a b c : f64) : vec :=
  vadd (vsplat a) (vmul u (vadd (vsplat b) (vmul u (vsplat c)))).

Definition tr_sin_t (t : dwv) (u : vec * vec) : dwv :=
  let ps := tr_horner (fst u) trig_s0 trig_s1 trig_s2 in
  vadd_f64 t (vmul (vmul (fst t) (fst u)) ps).

Definition tr_cos_m1 (t : dwv) (u : vec * vec) : dwv :=
  let pc := tr_horner (fst u) trig_c0 trig_c1 trig_c2 in
  vadd_f64
    (vtwo_sum (vmul (vsplat trig_neg_half) (fst u)) (vmul (vsplat trig_neg_half) (snd u)))
    (vsub (vmul (vmul (fst u) (fst u)) pc) (vmul (fst t) (snd t))).

Definition vmul_dw (a b : dwv) : dwv :=
  let pe := vtwo_prod fma (fst a) (fst b) in
  vfast_two_sum (fst pe)
    (vadd (snd pe) (vadd (vmul (fst a) (snd b)) (vmul (snd a) (fst b)))).

Definition vneg_dw (a : dwv) : dwv := (vneg (fst a), vneg (snd a)).
Definition vchoose (m : vmask) (a b : dwv) : dwv :=
  (vselect m (fst a) (fst b), vselect m (snd a) (snd b)).

(** The table row a lane reads. *)
Definition tr_entry (i : vec) (j : nat) :=
  trig_table_entry (Z.to_nat (asin_index (i j))).
Definition tr_sh (i : vec) : vec := fun j => fst (fst (tr_entry i j)).
Definition tr_sl (i : vec) : vec := fun j => snd (fst (tr_entry i j)).
Definition tr_ch (i : vec) : vec := fun j => fst (snd (tr_entry i j)).
Definition tr_cl (i : vec) : vec := fun j => snd (snd (tr_entry i j)).

(** The reconstruction from the residual [t] and table row [i]. *)
Definition tr_core (t : dwv) (i : vec) : dwv * dwv :=
  let u := vtwo_prod fma (fst t) (fst t) in
  let sin_t := tr_sin_t t u in
  let cos_m1 := tr_cos_m1 t u in
  let s := vtwo_sum (tr_sh i) (tr_sl i) in
  let c := vtwo_sum (tr_ch i) (tr_cl i) in
  (vadd_dw s (vadd_dw (vmul_dw s cos_m1) (vmul_dw c sin_t)),
   vadd_dw c (vadd_dw (vmul_dw c cos_m1) (vneg_dw (vmul_dw s sin_t)))).

(** [fast_pair]: the sine and cosine double-words of each lane's [(hi, lo)]. *)
Definition tr_fast (hi lo : vec) : dwv * dwv :=
  let m := tr_mask hi in
  let h := tr_flip_v m hi in
  let l := tr_flip_v m lo in
  let i := tr_i h in
  let t := tr_t h l i in
  let '(sn, cs) := tr_core t i in
  (vchoose m (vneg_dw sn) sn, cs).

(** * One lane *)

Definition at_dw (a : dwv) (j : nat) : f64 * f64 := (fst a j, snd a j).

Lemma dw_inj {A B : Type} (a c : A) (b d : B) : (a, b) = (c, d) -> a = c /\ b = d.
Proof. intro H. split; [exact (f_equal fst H) | exact (f_equal snd H)]. Qed.

(** The product domain of a table entry times a residual. *)
Lemma vmul_dw_lane a b j :
  trig_operand_ready (bpow radix2 (-8)) (at_dw a j) ->
  trig_operand_ready (bpow radix2 (-645)) (at_dw b j) ->
  at_dw (vmul_dw a b) j = trig_mul_dw (at_dw a j) (at_dw b j).
Proof.
  intros [Xh [Xl [X [Bxh [Bxl Dx]]]]] [Yh [Yl [Y [Byh [Byl Dy]]]]].
  cbn [fst snd] in *.
  assert (Domain : in_two_prod_domain (B (fst a j)) (B (fst b j))).
  { destruct Dx as [X0 | Xfloor]; [left; rewrite X0; ring|].
    destruct Dy as [Y0 | Yfloor]; [left; rewrite Y0; ring|].
    right; rewrite Rabs_mult.
    eapply Rle_trans with (bpow radix2 (-8) * bpow radix2 (-645)).
    - rewrite <- bpow_plus; apply bpow_le; lia.
    - apply Rmult_le_compat; try apply bpow_ge_0; assumption. }
  assert (Four : 4 = bpow radix2 2) by (simpl; lra).
  assert (Snd : snd (vtwo_prod fma (fst a) (fst b)) j = snd (two_prod64 (fst a j) (fst b j))).
  { apply (vtwo_prod_snd fma 2 2); try assumption; try lia; rewrite <- Four; assumption. }
  assert (Fst : fst (vtwo_prod fma (fst a) (fst b)) j = fst (two_prod64 (fst a j) (fst b j))).
  { rewrite two_prod64_fst. reflexivity. }
  unfold at_dw, vmul_dw, trig_mul_dw, mul64. cbn [fst snd].
  unfold vfast_two_sum, vadd, vmul, vsub, vshare. cbn [fst snd].
  rewrite Fst, Snd.
  destruct (two_prod64 (fst a j) (fst b j)) as [p e]. cbn [fst snd].
  reflexivity.
Qed.


(** The residual polynomials, given the lane's residual [(th, tl)] and square. *)
Lemma tr_sin_t_lane (t u : dwv) (j : nat) (th tl : f64) :
  fst t j = th -> snd t j = tl -> fst u j = fmul th th ->
  at_dw (tr_sin_t t u) j = trig_sin_residual th tl.
Proof.
  intros Ht Hl Hu. unfold at_dw, tr_sin_t. rewrite (vadd_f64_lane t _ j).
  rewrite Ht, Hl.
  unfold trig_sin_residual, trig_tail_eval, tr_horner, trig_horner.
  unfold vmul, vadd, vsplat. rewrite Ht, Hu. reflexivity.
Qed.

Lemma vtwo_sum_fst a b j : fst (vtwo_sum a b) j = fst (two_sum64 (a j) (b j)).
Proof. exact (f_equal fst (vtwo_sum_lane a b j)). Qed.
Lemma vtwo_sum_snd a b j : snd (vtwo_sum a b) j = snd (two_sum64 (a j) (b j)).
Proof. exact (f_equal snd (vtwo_sum_lane a b j)). Qed.

Lemma tr_cos_m1_lane (t u : dwv) (j : nat) (th tl : f64) :
  fst t j = th -> snd t j = tl -> fst u j = fst (two_prod64 th th) ->
  snd u j = snd (two_prod64 th th) ->
  at_dw (tr_cos_m1 t u) j = trig_cos_residual th tl.
Proof.
  intros Ht Hl Hu Hv. unfold at_dw, tr_cos_m1. rewrite (vadd_f64_lane _ _ j).
  rewrite vtwo_sum_fst, vtwo_sum_snd.
  unfold trig_cos_residual, trig_cos_square, trig_tail_eval, tr_horner, trig_horner.
  pose proof (two_prod64_fst th th) as Fe.
  revert Hu Hv Fe. destruct (two_prod64 th th) as [uh ul]. intros Hu Hv Fe.
  cbn [fst snd] in Hu, Hv, Fe.
  unfold vmul, vadd, vsub, vsplat. cbn [fst snd].
  rewrite Ht, Hl, Hu, Hv, Fe. reflexivity.
Qed.


Lemma vneg_dw_at a j : at_dw (vneg_dw a) j = (fneg (fst a j), fneg (snd a j)).
Proof. reflexivity. Qed.

Lemma vchoose_at m a b j : at_dw (vchoose m a b) j = if m j then at_dw a j else at_dw b j.
Proof. unfold at_dw, vchoose, vselect. cbn [fst snd]. destruct (m j); reflexivity. Qed.

Lemma vadd_dw_at x y j : at_dw (vadd_dw x y) j = add64 (fst x j) (snd x j) (fst y j) (snd y j).
Proof. exact (vadd_dw_lane x y j). Qed.

Lemma vtwo_sum_at a b j : at_dw (vtwo_sum a b) j = two_sum64 (a j) (b j).
Proof. exact (vtwo_sum_lane a b j). Qed.

Lemma let_pair {A B C : Type} (p : A * B) (F : A -> B -> C) :
  (let '(a, b) := p in F a b) = F (fst p) (snd p).
Proof. destruct p; reflexivity. Qed.

Lemma add_at a b x y j : at_dw a j = x -> at_dw b j = y ->
  at_dw (vadd_dw a b) j = add64 (fst x) (snd x) (fst y) (snd y).
Proof. intros <- <-. exact (vadd_dw_lane a b j). Qed.

(** The core, on a lane whose residual and table row are the scalar's. *)
Lemma tr_core_lane t i j th tl k :
  fst t j = th -> snd t j = tl -> k = Z.to_nat (asin_index (i j)) -> (k < 51)%nat ->
  finite th -> finite tl -> (B th = 0 \/ /2^320 <= Rabs (B th)) -> Rabs (B th) <= 0.0078126 ->
  Rabs (B tl) <= /2^53 * Rabs (B th) -> B th = rndF (B th + B tl) ->
  on_grid (-320) (B tl) -> Rabs (B th + B tl) <= 0.0078126 ->
  (at_dw (fst (tr_core t i)) j, at_dw (snd (tr_core t i)) j) = trig_reconstruct k th tl.
Proof.
  intros Ht Hl Hk K Th Tl Dom Up Low Nor Gr Rng.
  subst th tl.
  assert (Fu : fst (vtwo_prod fma (fst t) (fst t)) j = fst (two_prod64 (fst t j) (fst t j))).
  { rewrite two_prod64_fst. reflexivity. }
  assert (Su : snd (vtwo_prod fma (fst t) (fst t)) j = snd (two_prod64 (fst t j) (fst t j))).
  { apply (vtwo_prod_snd fma 0 0); try assumption; try lia.
    - change (bpow radix2 0) with 1. lra.
    - change (bpow radix2 0) with 1. lra.
    - destruct Dom as [Z | Fl].
      + left. rewrite Z. ring.
      + right. rewrite Rabs_mult. bpow_num.
        assert (Positive : 0 < /2^320) by interval. nra. }
  pose proof (trig_table_operands_ready k K) as [Rs Rc].
  pose proof (trig_residual_operands_ready (fst t j) (snd t j) Th Tl Dom Up Low Nor Gr Rng) as [Rsn Rcm].
  assert (Es : at_dw (vtwo_sum (tr_sh i) (tr_sl i)) j = fst (trig_table_dw k)).
  { rewrite vtwo_sum_at. unfold trig_table_dw, tr_sh, tr_sl, tr_entry. rewrite <- Hk.
    destruct (trig_table_entry k) as [[sh sl] [ch cl]]. reflexivity. }
  assert (Ec : at_dw (vtwo_sum (tr_ch i) (tr_cl i)) j = snd (trig_table_dw k)).
  { rewrite vtwo_sum_at. unfold trig_table_dw, tr_ch, tr_cl, tr_entry. rewrite <- Hk.
    destruct (trig_table_entry k) as [[sh sl] [ch cl]]. reflexivity. }
  assert (Esn : at_dw (tr_sin_t t (vtwo_prod fma (fst t) (fst t))) j = trig_sin_residual (fst t j) (snd t j)).
  { apply tr_sin_t_lane; reflexivity. }
  assert (Ecm : at_dw (tr_cos_m1 t (vtwo_prod fma (fst t) (fst t))) j = trig_cos_residual (fst t j) (snd t j)).
  { apply tr_cos_m1_lane; try reflexivity; assumption. }
  unfold tr_core. cbv zeta.
  set (S := vtwo_sum (tr_sh i) (tr_sl i)) in *.
  set (C := vtwo_sum (tr_ch i) (tr_cl i)) in *.
  set (SN := tr_sin_t t _) in *.
  set (CM := tr_cos_m1 t _) in *.
  unfold trig_reconstruct.
  destruct (trig_table_dw k) as [s c] eqn:Tab. cbn [fst snd] in Es, Ec, Rs, Rc.
  pose proof (vmul_dw_lane S CM j ltac:(rewrite Es; exact Rs) ltac:(rewrite Ecm; exact Rcm)) as P1.
  pose proof (vmul_dw_lane C SN j ltac:(rewrite Ec; exact Rc) ltac:(rewrite Esn; exact Rsn)) as P2.
  pose proof (vmul_dw_lane C CM j ltac:(rewrite Ec; exact Rc) ltac:(rewrite Ecm; exact Rcm)) as P3.
  pose proof (vmul_dw_lane S SN j ltac:(rewrite Es; exact Rs) ltac:(rewrite Esn; exact Rsn)) as P4.
  rewrite Es, Ecm in P1. rewrite Ec, Esn in P2. rewrite Ec, Ecm in P3. rewrite Es, Esn in P4.
  unfold trig_reconstruction_products. rewrite Tab. cbv zeta.
  cbn [fst snd].
  destruct s as [sh sl]. destruct c as [ch cl]. cbn [fst snd] in *.
  rewrite (add_at _ _ _ _ j Es (add_at _ _ _ _ j P1 P2)).
  rewrite (add_at _ _ _ _ j Ec (add_at _ _ _ _ j P3
    (eq_trans (vneg_dw_at _ j) (f_equal2 pair (f_equal fneg (f_equal fst P4)) (f_equal fneg (f_equal snd P4)))))).
  unfold trig_mul_dw. cbn [fst snd].
  unfold sub64.
  rewrite !let_pair. reflexivity.
Qed.

Lemma trig_input_eq r : trig_input r =
  (let '(h, l) := trig_q_split r in
   (trig_negative h, trig_table_residual (trig_flip (trig_negative h) h) (trig_flip (trig_negative h) l))).
Proof.
  unfold trig_input. destruct (trig_q_split r) as [h l].
  destruct (trig_table_residual (trig_flip (trig_negative h) h) (trig_flip (trig_negative h) l)) as [i [a b]].
  reflexivity.
Qed.

(** The lane's [fast_pair] on a lane is the scalar [trig_fast]. *)
Theorem tr_fast_lane hi lo j q : valid q ->
  bpow radix2 (-64) <= Rabs (qval q) <= 0.785399 ->
  (hi j, lo j) = trig_q_split q ->
  (at_dw (fst (tr_fast hi lo)) j, at_dw (snd (tr_fast hi lo)) j) = trig_fast q.
Proof.
  intros V Range Sp.
  pose proof (trig_input_correct q V Range) as Input.
  unfold trig_fast. rewrite trig_input_eq in Input |- *.
  destruct (trig_q_split q) as [h l].
  destruct (dw_inj _ _ _ _ Sp) as [Hh Hl].
  destruct (trig_table_residual (trig_flip (trig_negative h) h) (trig_flip (trig_negative h) l))
    as [i [th tl]] eqn:TR.
  cbn zeta iota in Input |- *.
  destruct Input as [Fi [[k [K Index]] [Th [Tl [Normal [Upper [Full [Domain [Low [Grid Split]]]]]]]]]].
  assert (Ak : asin_index i = k) by (apply (asin_index_ok i k Fi Index); lia).
  assert (KN : (Z.to_nat k < 51)%nat) by lia.
  set (n := trig_negative h) in *.
  unfold trig_table_residual in TR.
  pose proof (f_equal fst TR) as TI. pose proof (f_equal snd TR) as TT. cbn [fst snd] in TI, TT.
  pose proof (f_equal fst TT) as TH. pose proof (f_equal snd TT) as TL. cbn [fst snd] in TH, TL.
  assert (Em : tr_mask hi j = n) by (unfold tr_mask, vlt, vsplat; rewrite Hh; reflexivity).
  assert (Eh : tr_flip_v (tr_mask hi) hi j = trig_flip n h).
  { unfold tr_flip_v, vselect, vneg. rewrite Em, Hh. destruct n; reflexivity. }
  assert (El : tr_flip_v (tr_mask hi) lo j = trig_flip n l).
  { unfold tr_flip_v, vselect, vneg. rewrite Em, Hl. destruct n; reflexivity. }
  assert (Ei : tr_i (tr_flip_v (tr_mask hi) hi) j = i).
  { rewrite <- TI. unfold tr_i, vsub, vadd, vmul, vsplat. rewrite Eh. reflexivity. }
  assert (Et : at_dw (tr_t (tr_flip_v (tr_mask hi) hi) (tr_flip_v (tr_mask hi) lo)
                         (tr_i (tr_flip_v (tr_mask hi) hi))) j = (th, tl)).
  { rewrite <- TT. unfold tr_t. rewrite vtwo_sum_at.
    unfold vsub, vmul. rewrite Eh, El, Ei, <- TI. reflexivity. }
  assert (Dom : B th = 0 \/ /2^320 <= Rabs (B th)).
  { replace (/2^320) with (bpow radix2 (-320)) by (bpow_num; field). exact Domain. }
  assert (Lw : Rabs (B tl) <= /2^53 * Rabs (B th)).
  { replace (/2^53) with (bpow radix2 (-53)) by (bpow_num; field). exact Low. }
  unfold tr_fast. cbv zeta.
  destruct (tr_core (tr_t (tr_flip_v (tr_mask hi) hi) (tr_flip_v (tr_mask hi) lo) (tr_i (tr_flip_v (tr_mask hi) hi)))
                    (tr_i (tr_flip_v (tr_mask hi) hi))) as [sn cs] eqn:Core.
  pose proof (tr_core_lane (tr_t (tr_flip_v (tr_mask hi) hi) (tr_flip_v (tr_mask hi) lo) (tr_i (tr_flip_v (tr_mask hi) hi)))
    (tr_i (tr_flip_v (tr_mask hi) hi)) j th tl (Z.to_nat k)
    (f_equal fst Et) (f_equal snd Et)
    ltac:(rewrite Ei, Ak; reflexivity) KN Th Tl Dom Upper Lw Normal Grid Full) as Lane.
  rewrite Core in Lane. cbn [fst snd] in Lane.
  rewrite Ak.
  destruct (trig_reconstruct (Z.to_nat k) th tl) as [[sh sl] [ch cl]].
  destruct (dw_inj _ _ _ _ Lane) as [LS LC]. cbn [fst snd] in LS, LC.
  cbn [fst snd]. rewrite vchoose_at, Em. rewrite LS, LC.
  destruct (dw_inj _ _ _ _ LS) as [L1 L2].
  destruct n; cbn [trig_flip]; [rewrite vneg_dw_at, L1, L2|]; reflexivity.
Qed.

(** * Selection, the rounding test and the scalar fallback *)

Definition tr_one := b64_of_bits 4607182418800017408.
Definition tr_zero := b64_of_bits 0.
Definition tr_infty := b64_of_bits 9218868437227405312.
Definition tr_lo900 := b64_of_bits (123 * 2 ^ 52)%Z.
Definition tr_eps := b64_of_bits 4327959241903046660.

Lemma tr_eps_eq : tr_eps = trig_eps.
Proof. reflexivity. Qed.

Lemma sel_cos_odd k negative :
  fst (trig_selection k negative true) = negb (fst (trig_selection k negative false)).
Proof.
  unfold trig_selection. cbn [fst].
  rewrite <- !Z.bit0_odd. rewrite !Z.land_spec.
  change (Z.testbit 3 0) with true. rewrite !andb_true_r.
  rewrite Z.bit0_odd, Z.bit0_odd. rewrite Z.add_0_r, Z.odd_add. cbn. destruct (Z.odd k); reflexivity.
Qed.

(** The reduction of a lane's argument, computed once per argument by the
    extracted model (the Rust kernel reduces each lane once); the definition
    is the identity, so the proofs see [trig_reduce64] itself. *)
Definition memo_red (f : Z -> Z * q256) (b : Z) : Z * q256 := f b.

Section Top.
Variable act : f64 -> bool.
Variable x : vec.
Hypothesis Hact : forall y, act y = true -> finite y /\ bpow radix2 (-63) <= Rabs (B y).

Definition tr_arg (j : nat) : f64 := if act (x j) then x j else half_bits.
Definition tr_red (j : nat) := memo_red trig_reduce64 (bits_of_b64 (b64_abs (tr_arg j))).
Definition tr_negj (j : nat) : bool := trig_negative (tr_arg j).
Definition tr_hi : vec := fun j => fst (trig_q_split (snd (tr_red j))).
Definition tr_lo : vec := fun j => snd (trig_q_split (snd (tr_red j))).
Definition tr_odd : vmask := fun j => fst (trig_selection (fst (tr_red j)) (tr_negj j) false).
Definition tr_sneg : vmask := fun j => snd (trig_selection (fst (tr_red j)) (tr_negj j) false).
Definition tr_cneg : vmask := fun j => snd (trig_selection (fst (tr_red j)) (tr_negj j) true).

Definition tr_selected (cosine : bool) : dwv :=
  let sc := tr_fast tr_hi tr_lo in
  let v := vchoose (fun j => if cosine then negb (tr_odd j) else tr_odd j) (snd sc) (fst sc) in
  vchoose (if cosine then tr_cneg else tr_sneg) (vneg_dw v) v.

Definition tr_dom (v : dwv) : vmask := fun j =>
  (negb (flt (b64_abs (fst v j)) tr_lo900) && flt (b64_abs (fst v j)) tr_infty)%bool.
Definition tr_dec (eps : f64) (v : dwv) : vmask := fun j =>
  (tr_dom v j && lane_relative (if tr_dom v j then fst v j else tr_one)
                                (if tr_dom v j then snd v j else tr_zero) eps)%bool.

Definition tr_out (cosine : bool) (scalar : f64 -> f64) (j : nat) : f64 :=
  if (tr_dec tr_eps (tr_selected cosine) j && act (x j))%bool
  then fst (tr_selected cosine) j else scalar (x j).

(** An active lane's selected fast value is the scalar's [trig_fast64]. *)
Lemma tr_selected_lane cosine j : act (x j) = true ->
  at_dw (tr_selected cosine) j =
  trig_fast64 (bits_of_b64 (b64_abs (x j))) (trig_negative (x j)) cosine.
Proof.
  intro Act. destruct (Hact _ Act) as [F X].
  destruct (trig_reduce_fast_domain (b64_abs (x j)) (trig_abs_finite _ F)
    ltac:(rewrite B_abs; exact (proj1 (conj X X) ))) as [n [q [Eq [V [Q [_ [_ _]]]]]]].
  assert (Arg : tr_arg j = x j) by (unfold tr_arg; rewrite Act; reflexivity).
  assert (Red : tr_red j = ((n mod 4)%Z, q)).
  { unfold tr_red. rewrite Arg. exact Eq. }
  pose proof (tr_fast_lane tr_hi tr_lo j q V Q
    ltac:(unfold tr_hi, tr_lo; rewrite Red; cbn [snd]; destruct (trig_q_split q); reflexivity)) as Fast.
  unfold trig_fast64. rewrite Eq.
  destruct (trig_fast q) as [s c].
  unfold tr_selected.
  destruct (dw_inj _ _ _ _ Fast) as [Fs Fc].
  unfold trig_fast_selected.
  destruct (trig_selection (n mod 4) (trig_negative (x j)) cosine) as [uc ng] eqn:Se.
  assert (MO : (if cosine then negb (tr_odd j) else tr_odd j) = uc).
  { unfold tr_odd, tr_negj. cbv beta. rewrite Red, Arg. cbn [fst]. destruct cosine.
    - rewrite <- sel_cos_odd, Se. reflexivity.
    - rewrite Se. reflexivity. }
  assert (MN : (if cosine then tr_cneg else tr_sneg) j = ng).
  { unfold tr_cneg, tr_sneg, tr_negj. destruct cosine; cbv beta; rewrite Red, Arg; cbn [fst snd]; rewrite Se; reflexivity. }
  rewrite vchoose_at, MN.
  assert (IV : at_dw (vchoose (fun j0 => if cosine then negb (tr_odd j0) else tr_odd j0)
                        (snd (tr_fast tr_hi tr_lo)) (fst (tr_fast tr_hi tr_lo))) j = if uc then c else s).
  { rewrite vchoose_at. cbv beta. rewrite MO. destruct uc; assumption. }
  destruct s as [sh sl]. destruct c as [ch cl].
  destruct uc; destruct ng; cbn [trig_flip];
    destruct (dw_inj _ _ _ _ IV) as [I1 I2]; cbn [fst snd] in *.
  - rewrite vneg_dw_at, I1, I2. reflexivity.
  - unfold at_dw. rewrite I1, I2. reflexivity.
  - rewrite vneg_dw_at, I1, I2. reflexivity.
  - unfold at_dw. rewrite I1, I2. reflexivity.
Qed.

Lemma tr_lo900_value : finite tr_lo900 /\ B tr_lo900 = bpow radix2 (-900).
Proof. exact (pow2_bits_value (-900) ltac:(lia)). Qed.

Lemma tr_acc_ok cosine j : act (x j) = true -> tr_dec tr_eps (tr_selected cosine) j = true ->
  fst (tr_selected cosine) j
  = trig_finish (bits_of_b64 (b64_abs (x j))) (trig_negative (x j)) cosine.
Proof.
  intros Act D.
  destruct (Hact _ Act) as [F X].
  pose proof (tr_selected_lane cosine j Act) as Lane.
  pose proof (trig_fast64_correct (b64_abs (x j)) (trig_negative (x j)) cosine
    (trig_abs_finite _ F) ltac:(rewrite B_abs; exact X)) as Fast.
  destruct (trig_fast64 (bits_of_b64 (b64_abs (x j))) (trig_negative (x j)) cosine) as [h l] eqn:Hf.
  cbv zeta in Fast. destruct Fast as [Fh [Fl _]].
  destruct (dw_inj _ _ _ _ Lane) as [L1 L2].
  unfold tr_dec in D. apply andb_true_iff in D. destruct D as [Dom Rel].
  rewrite Dom, L1, L2 in Rel.
  unfold tr_dom in Dom. apply andb_true_iff in Dom. destruct Dom as [Lo Hi].
  destruct tr_lo900_value as [F9 V9].
  rewrite L1 in Lo.
  assert (Low : bpow radix2 (-900) <= Rabs (B h)).
  { apply negb_true_iff in Lo.
    destruct (Rlt_le_dec (Rabs (B h)) (bpow radix2 (-900))) as [Lt | Ge]; [|exact Ge].
    exfalso. assert (T : flt (b64_abs h) tr_lo900 = true).
    { apply (proj2 (flt_iff _ _ (trig_abs_finite _ Fh) F9)). rewrite B_abs, V9. exact Lt. }
    congruence. }
  assert (High : Rabs (B h) < bpow radix2 1024) by exact (abs_B2R_lt_emax 53 1024 h).
  pose proof (lane_relative_eq h l trig_eps Fh Low High) as Eq.
  rewrite tr_eps_eq in Rel. rewrite Rel in Eq.
  destruct (decide_with h l trig_eps) as [v|] eqn:Dw; [|cbn in Eq; discriminate Eq].
  unfold trig_finish, trig_fast_decision. rewrite Hf, Dw.
  rewrite L1. symmetry. exact (decide_with_hi _ _ _ _ Dw).
Qed.

Theorem tr_out_ok cosine (scalar : f64 -> f64) j :
  (forall y, act y = true ->
     scalar y = trig_finish (bits_of_b64 (b64_abs y)) (trig_negative y) cosine) ->
  tr_out cosine scalar j = scalar (x j).
Proof.
  intro Hs. unfold tr_out.
  destruct ((tr_dec tr_eps (tr_selected cosine) j && act (x j))%bool) eqn:A; [|reflexivity].
  apply andb_true_iff in A. destruct A as [D Act].
  rewrite (Hs _ Act). exact (tr_acc_ok cosine j Act D).
Qed.

(** The paired kernel: both outputs, or the scalar pair. *)
Definition tr_pair_out (j : nat) : f64 * f64 :=
  if (tr_dec tr_eps (tr_selected false) j && tr_dec tr_eps (tr_selected true) j && act (x j))%bool
  then (fst (tr_selected false) j, fst (tr_selected true) j)
  else trig_sincos_entry (x j).

Theorem tr_pair_ok j :
  (forall y, act y = true -> trig_sincos_entry y
     = (trig_finish (bits_of_b64 (b64_abs y)) (trig_negative y) false,
        trig_finish (bits_of_b64 (b64_abs y)) (trig_negative y) true)) ->
  tr_pair_out j = trig_sincos_entry (x j).
Proof.
  intro Hs. unfold tr_pair_out.
  destruct ((tr_dec tr_eps (tr_selected false) j && tr_dec tr_eps (tr_selected true) j && act (x j))%bool) eqn:A;
    [|reflexivity].
  apply andb_true_iff in A. destruct A as [A Act]. apply andb_true_iff in A. destruct A as [Ds Dc].
  rewrite (Hs _ Act). rewrite (tr_acc_ok false j Act Ds), (tr_acc_ok true j Act Dc). reflexivity.
Qed.

End Top.

(** * The three kernels *)

Definition act_sin (y : f64) : bool := (is_finite 53 1024 y && flt trig_sin_is_x (b64_abs y))%bool.
Definition act_cos (y : f64) : bool := (is_finite 53 1024 y && fle trig_cos_small_limit (b64_abs y))%bool.
Definition act_pair (y : f64) : bool := (act_sin y && act_cos y)%bool.

Lemma act_sin_facts y : act_sin y = true -> finite y /\ B trig_sin_is_x < Rabs (B y).
Proof.
  unfold act_sin. rewrite andb_true_iff. intros [F T]. split; [exact F|].
  rewrite <- B_abs. exact (proj1 (flt_iff _ _ trig_sin_is_x_finite (trig_abs_finite _ F)) T).
Qed.

Lemma act_cos_facts y : act_cos y = true -> finite y /\ bpow radix2 (-25) <= Rabs (B y).
Proof.
  unfold act_cos. rewrite andb_true_iff. intros [F T]. split; [exact F|].
  rewrite <- B_abs, <- trig_cos_small_limit_value.
  exact (proj1 (fle_iff _ _ trig_cos_small_limit_finite (trig_abs_finite _ F)) T).
Qed.

Lemma act_sin_hact : forall y, act_sin y = true -> finite y /\ bpow radix2 (-63) <= Rabs (B y).
Proof.
  intros y A. destruct (act_sin_facts y A) as [F T]. split; [exact F|].
  pose proof trig_sin_is_x_bounds as C.
  assert (bpow radix2 (-63) <= bpow radix2 (-26)) by (apply bpow_le; lia). lra.
Qed.

Lemma act_cos_hact : forall y, act_cos y = true -> finite y /\ bpow radix2 (-63) <= Rabs (B y).
Proof.
  intros y A. destruct (act_cos_facts y A) as [F T]. split; [exact F|].
  assert (bpow radix2 (-63) <= bpow radix2 (-25)) by (apply bpow_le; lia). lra.
Qed.

Lemma act_pair_hact : forall y, act_pair y = true -> finite y /\ bpow radix2 (-63) <= Rabs (B y).
Proof. unfold act_pair. intros y A. apply andb_true_iff in A. exact (act_sin_hact y (proj1 A)). Qed.

Lemma sin_scalar y : act_sin y = true ->
  trig_sin_entry y = trig_finish (bits_of_b64 (b64_abs y)) (trig_negative y) false.
Proof.
  intro A. destruct (act_sin_facts y A) as [F T].
  unfold trig_sin_entry. rewrite F.
  destruct (trig_sin_identity y) eqn:Id.
  - exfalso. apply (proj1 (trig_sin_identity_correct y F)) in Id. lra.
  - reflexivity.
Qed.

Lemma cos_scalar y : act_cos y = true ->
  trig_cos_entry y = trig_finish (bits_of_b64 (b64_abs y)) (trig_negative y) true.
Proof.
  intro A. destruct (act_cos_facts y A) as [F T].
  unfold trig_cos_entry. rewrite F.
  destruct (trig_cos_screen y) eqn:Sc.
  - exfalso. apply (proj1 (trig_cos_screen_correct y F)) in Sc. lra.
  - reflexivity.
Qed.

Lemma pair_scalar y : act_pair y = true ->
  trig_sincos_entry y = (trig_finish (bits_of_b64 (b64_abs y)) (trig_negative y) false,
                         trig_finish (bits_of_b64 (b64_abs y)) (trig_negative y) true).
Proof.
  unfold act_pair. intro A. apply andb_true_iff in A. destruct A as [As Ac].
  destruct (act_sin_facts y As) as [F T]. destruct (act_cos_facts y Ac) as [_ U].
  unfold trig_sincos_entry. rewrite F.
  destruct (trig_sin_identity y) eqn:Id.
  - exfalso. apply (proj1 (trig_sin_identity_correct y F)) in Id. lra.
  - destruct (trig_cos_screen y) eqn:Sc.
    + exfalso. apply (proj1 (trig_cos_screen_correct y F)) in Sc. lra.
    + reflexivity.
Qed.

Theorem sin_lanes_ok x j : tr_out act_sin x false trig_sin_entry j = trig_sin_entry (x j).
Proof. apply (tr_out_ok act_sin x act_sin_hact false trig_sin_entry j sin_scalar). Qed.

Theorem cos_lanes_ok x j : tr_out act_cos x true trig_cos_entry j = trig_cos_entry (x j).
Proof. apply (tr_out_ok act_cos x act_cos_hact true trig_cos_entry j cos_scalar). Qed.

Theorem sincos_lanes_ok x j : tr_pair_out act_pair x j = trig_sincos_entry (x j).
Proof. apply (tr_pair_ok act_pair x act_pair_hact j pair_scalar). Qed.

(** * Tangent *)

Definition tn_one : dwv := (vsplat tr_one, vsplat tr_zero).

(** The checked division's admission of a lane's four words, in the scalar's order. *)
Definition tn_ok (n d : dwv) : vmask := fun j =>
  (checked_valid (fst n j) (snd n j) && checked_valid (fst d j) (snd d j)
   && negb (checked_float_eq (fst d j) checked_zero)
   && checked_quotient_range [fst n j; snd n j; fst d j; snd d j])%bool.

(** [tangent]'s division on the lanes the mask keeps; the others divide 1 by 1. *)
Definition tn_div (m : vmask) (n d : dwv) : dwv :=
  let n' := vchoose m n tn_one in
  let d' := vchoose m d tn_one in
  let t := vdiv (fst n') (fst d') in
  let pe := vtwo_prod fma (fst d') t in
  let rh := vfast_two_sum (fst pe) (vmul (snd d') t) in
  let prod := vfast_two_sum (fst rh) (vadd (snd rh) (snd pe)) in
  let delta := vadd (vsub (fst n') (fst prod)) (vsub (snd n') (snd prod)) in
  vfast_two_sum t (vdiv delta (fst d')).

Lemma vchoose_fst m a b j : fst (vchoose m a b) j = if m j then fst a j else fst b j.
Proof. reflexivity. Qed.
Lemma vchoose_snd m a b j : snd (vchoose m a b) j = if m j then snd a j else snd b j.
Proof. reflexivity. Qed.

(** The product of the divisor and the leading quotient is far from underflow. *)
Lemma tn_domain L H xh yh : (0 <= L)%Z -> (0 <= H)%Z -> (2 * L + 2 * H <= 917)%Z ->
  finite xh -> finite yh -> in_range L H (B xh) -> in_range L H (B yh) -> B yh <> 0 ->
  finite (fdiv xh yh) /\ bnd 1 (H + L) (B (fdiv xh yh)) /\
  in_two_prod_domain (B yh) (B (fdiv xh yh)).
Proof.
  intros HL HH HLH Fx Fy Rx Ry Y0.
  assert (Ly : bpow radix2 (- L) <= Rabs (B yh)).
  { destruct (range_lower L H _ Ry) as [Z | Ly]; [exfalso; exact (Y0 Z) | exact Ly]. }
  pose proof (pow_ge 7 (1024 - (H + L)) ltac:(lia)) as P1.
  change (2 ^ 7)%Z with 128%Z in P1.
  step (fdiv_bnd 1 (H + L) xh yh Fx Y0) (bnd_div 1 H L _ _ ltac:(lia) (range_bnd L H _ Rx) Ly).
  destruct S as [Fth [Eth Bth]].
  split; [exact Fth|]. split; [exact Bth|].
  destruct Rx as [X0 | [Xl Xu]].
  - left. rewrite Eth, X0. unfold Rdiv. rewrite Rmult_0_l. rewrite round_0 by exact _. ring.
  - right. rewrite Rabs_mult.
    destruct Ry as [Y | [Yl Yu]]; [exfalso; exact (Y0 Y)|].
    set (q := B xh / B yh).
    assert (Q : bpow radix2 (- (L + H)) <= Rabs q).
    { unfold q, Rdiv. rewrite Rabs_mult, Rabs_Rinv by exact Y0.
      assert (Pos : 0 < Rabs (B yh)) by (pose proof (bpow_gt_0 radix2 (- L)); lra).
      assert (PH : 0 < bpow radix2 H) by apply bpow_gt_0.
      assert (E : bpow radix2 (- (L + H)) = bpow radix2 (- L) * / bpow radix2 H).
      { rewrite <- bpow_opp. rewrite <- bpow_plus. f_equal. lia. }
      rewrite E. apply Rmult_le_compat; [apply bpow_ge_0| left; apply Rinv_0_lt_compat; exact PH | exact Xl|].
      apply Rinv_le_contravar; [exact Pos | lra]. }
    assert (R : bpow radix2 (- (L + H)) <= Rabs (rndF q)).
    { apply abs_round_ge_generic; [exact _|exact _| |exact Q].
      apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
    rewrite Eth.
    apply Rle_trans with (bpow radix2 (- L) * bpow radix2 (- (L + H))).
    + rewrite <- bpow_plus. apply bpow_le. lia.
    + apply Rmult_le_compat; [apply bpow_ge_0| apply bpow_ge_0| exact Ly| exact R].
Qed.

Arguments vtwo_prod : simpl never.

Lemma tn_div_lane m n d j : m j = true -> tn_ok n d j = true ->
  at_dw (tn_div m n d) j = div64 (fst n j) (snd n j) (fst d j) (snd d j).
Proof.
  intros Mj Ok. unfold tn_ok in Ok.
  repeat rewrite andb_true_iff in Ok. destruct Ok as [[[Vx Vy] Nz] Rg].
  destruct (checked_valid_finite _ _ Vx) as [Fxh Fxl].
  destruct (checked_valid_finite _ _ Vy) as [Fyh Fyl].
  assert (Y0 : B (fst d j) <> 0).
  { apply negb_true_iff in Nz. intro Z.
    pose proof (proj2 (checked_float_eq_spec (fst d j) checked_zero Fyh (ltac:(reflexivity) : finite checked_zero))) as Eq.
    rewrite Eq in Nz; [discriminate|]. rewrite Z. reflexivity. }
  pose proof (checked_quotient_range_sound [fst n j; snd n j; fst d j; snd d j]
    ltac:(repeat constructor; assumption) Rg) as Sound.
  destruct (quotient_extents [fst n j; snd n j; fst d j; snd d j]) as [L H] eqn:Ext.
  cbv iota zeta in Sound.
  destruct Sound as [HL [HH [HLH Inr]]].
  inversion Inr as [|? ? Rxh Inr1]; subst. inversion Inr1 as [|? ? Rxl Inr2]; subst.
  inversion Inr2 as [|? ? Ryh Inr3]; subst. inversion Inr3 as [|? ? Ryl _]; subst.
  destruct (tn_domain L H _ _ HL HH HLH Fxh Fyh Rxh Ryh Y0) as [Fth [Bth Dom]].
  assert (HA : fst (vchoose m d tn_one) j = fst d j) by (rewrite vchoose_fst, Mj; reflexivity).
  assert (HN : fst (vchoose m n tn_one) j = fst n j) by (rewrite vchoose_fst, Mj; reflexivity).
  assert (HB : vdiv (fst (vchoose m n tn_one)) (fst (vchoose m d tn_one)) j = fdiv (fst n j) (fst d j))
    by (unfold vdiv; rewrite HA, HN; reflexivity).
  assert (Snd : snd (vtwo_prod fma (fst (vchoose m d tn_one)) (vdiv (fst (vchoose m n tn_one)) (fst (vchoose m d tn_one)))) j
              = snd (two_prod64 (fst d j) (fdiv (fst n j) (fst d j)))).
  { pose proof (vtwo_prod_snd fma H (H + L) (fst (vchoose m d tn_one))
      (vdiv (fst (vchoose m n tn_one)) (fst (vchoose m d tn_one))) j) as S0.
    rewrite HA, HB in S0. apply S0; try assumption; try lia.
    - destruct Ryh as [Z | [_ U]]; [rewrite Z, Rabs_R0; apply bpow_ge_0|].
      left. exact U.
    - unfold bnd in Bth. rewrite Rmult_1_l in Bth. exact Bth. }
  unfold at_dw, tn_div. cbn [fst snd].
  set (Dv := fst (vchoose m d tn_one)) in *.
  set (Nv := fst (vchoose m n tn_one)) in *.
  set (Tv := vdiv Nv Dv) in *.
  unfold vfast_two_sum, vadd, vsub, vshare, vmul, vdiv. cbv beta. cbn [fst snd].
  rewrite Snd, vtwo_prod_fst.
  rewrite !vchoose_snd, Mj. cbn [fst snd].
  rewrite HA, HN, HB.
  unfold div64, mul_f64_64.
  rewrite <- (two_prod64_fst (fst d j) (fdiv (fst n j) (fst d j))).
  destruct (two_prod64 (fst d j) (fdiv (fst n j) (fst d j))) as [p e]. cbn [fst snd].
  reflexivity.
Qed.

(** The rounding test, from the lane's mask to the scalar decision. *)
Lemma tr_dec_ok (v : dwv) (j : nat) (h l eps : f64) : finite h -> fst v j = h -> snd v j = l ->
  tr_dec eps v j = true -> decide_with h l eps = Some h.
Proof.
  intros Fh L1 L2 D.
  unfold tr_dec in D. apply andb_true_iff in D. destruct D as [Dom Rel].
  rewrite Dom, L1, L2 in Rel.
  unfold tr_dom in Dom. apply andb_true_iff in Dom. destruct Dom as [Lo Hi].
  destruct tr_lo900_value as [F9 V9].
  rewrite L1 in Lo.
  assert (Low : bpow radix2 (-900) <= Rabs (B h)).
  { apply negb_true_iff in Lo.
    destruct (Rlt_le_dec (Rabs (B h)) (bpow radix2 (-900))) as [Lt | Ge]; [|exact Ge].
    exfalso. assert (T : flt (b64_abs h) tr_lo900 = true).
    { apply (proj2 (flt_iff _ _ (trig_abs_finite _ Fh) F9)). rewrite B_abs, V9. exact Lt. }
    congruence. }
  assert (High : Rabs (B h) < bpow radix2 1024) by exact (abs_B2R_lt_emax 53 1024 h).
  pose proof (lane_relative_eq h l eps Fh Low High) as Eq.
  rewrite Rel in Eq.
  destruct (decide_with h l eps) as [w|] eqn:Dw; [|cbn in Eq; discriminate Eq].
  rewrite (decide_with_hi _ _ _ _ Dw). reflexivity.
Qed.

Definition tr_eps_tan := b64_of_bits 4336966441157787652.
Lemma tr_eps_tan_eq : tr_eps_tan = trig_tan_eps.
Proof. reflexivity. Qed.

Lemma sel_odd k negative : fst (trig_selection k negative false) = Z.odd k.
Proof.
  unfold trig_selection. cbn [fst]. rewrite Z.add_0_r.
  rewrite <- !Z.bit0_odd. rewrite Z.land_spec. change (Z.testbit 3 0) with true. rewrite andb_true_r.
  reflexivity.
Qed.

Lemma tn_divide_of_ok (n d : dwv) (j : nat) (nh nl dh dl : f64) :
  fst n j = nh -> snd n j = nl -> fst d j = dh -> snd d j = dl -> tn_ok n d j = true ->
  checked_divide nh nl dh dl = checked_admit nh (fst (div64 nh nl dh dl)) (snd (div64 nh nl dh dl)).
Proof.
  intros <- <- <- <- Ok. unfold tn_ok in Ok.
  repeat rewrite andb_true_iff in Ok. destruct Ok as [[[Vx Vy] Nz] Rg].
  apply negb_true_iff in Nz.
  unfold checked_divide. rewrite Vx, Vy, Nz, Rg. cbn [andb].
  destruct (div64 (fst n j) (snd n j) (fst d j) (snd d j)). reflexivity.
Qed.

Section Tan.
Variable act : f64 -> bool.
Variable x : vec.
Hypothesis Hact : forall y, act y = true -> finite y /\ bpow radix2 (-63) <= Rabs (B y).

Definition tn_n : dwv :=
  let sc := tr_fast (tr_hi act x) (tr_lo act x) in vchoose (tr_odd act x) (snd sc) (fst sc).
Definition tn_d : dwv :=
  let sc := tr_fast (tr_hi act x) (tr_lo act x) in vchoose (tr_odd act x) (fst sc) (snd sc).
Definition tn_in : vmask := fun j => (tn_ok tn_n tn_d j && act (x j))%bool.
Definition tn_q : dwv := tn_div tn_in tn_n tn_d.
Definition tn_act : vmask := fun j =>
  (tn_in j && negb (checked_float_eq (fst tn_n j) checked_zero
                    && (negb (checked_float_eq (fst tn_q j) checked_zero)
                        || negb (checked_float_eq (snd tn_q j) checked_zero))))%bool.
Definition tn_neg : vmask := fun j => xorb (tr_odd act x j) (tr_negj act x j).
Definition tn_value : dwv := vchoose tn_neg (vneg_dw tn_q) tn_q.

Definition tn_out (scalar : f64 -> f64) (j : nat) : f64 :=
  if (tr_dec tr_eps_tan tn_value j && tn_act j)%bool then fst tn_value j else scalar (x j).

(** The same function with the shared vectors named once, which the extracted
    model evaluates once per lane instead of at each use. *)
Definition tn_out_x (scalar : f64 -> f64) (j : nat) : f64 :=
  let sc := tr_fast (tr_hi act x) (tr_lo act x) in
  let n := vchoose (tr_odd act x) (snd sc) (fst sc) in
  let d := vchoose (tr_odd act x) (fst sc) (snd sc) in
  let inm : vmask := fun j => (tn_ok n d j && act (x j))%bool in
  let q := tn_div inm n d in
  let actm : vmask := fun j =>
    (inm j && negb (checked_float_eq (fst n j) checked_zero
                    && (negb (checked_float_eq (fst q j) checked_zero)
                        || negb (checked_float_eq (snd q j) checked_zero))))%bool in
  let v := vchoose (fun j => xorb (tr_odd act x j) (tr_negj act x j)) (vneg_dw q) q in
  if (tr_dec tr_eps_tan v j && actm j)%bool then fst v j else scalar (x j).

Opaque tr_fast tn_div tn_ok tr_dec vchoose vneg_dw.
Lemma tn_out_x_eq : tn_out_x = tn_out.
Proof. reflexivity. Qed.
Transparent tr_fast tn_div tn_ok tr_dec vchoose vneg_dw.

Lemma tn_acc j : act (x j) = true -> tr_dec tr_eps_tan tn_value j = true -> tn_act j = true ->
  fst tn_value j = trig_tan_finish (bits_of_b64 (b64_abs (x j))) (trig_negative (x j)).
Proof.
  intros Act D A.
  destruct (Hact _ Act) as [F X].
  destruct (trig_reduce_fast_domain (b64_abs (x j)) (trig_abs_finite _ F)
    ltac:(rewrite B_abs; exact X)) as [n [q [Eq [V [Q [_ [_ _]]]]]]].
  assert (Arg : tr_arg act x j = x j) by (unfold tr_arg; rewrite Act; reflexivity).
  assert (Red : tr_red act x j = ((n mod 4)%Z, q)) by (unfold tr_red, memo_red; rewrite Arg; exact Eq).
  pose proof (tr_fast_lane (tr_hi act x) (tr_lo act x) j q V Q
    ltac:(unfold tr_hi, tr_lo; rewrite Red; cbn [snd]; destruct (trig_q_split q); reflexivity)) as Fast.
  destruct (trig_fast q) as [s c] eqn:TF.
  destruct (dw_inj _ _ _ _ Fast) as [Fs Fc].
  assert (Odd : tr_odd act x j = Z.odd (n mod 4)).
  { unfold tr_odd. cbv beta. rewrite Red. cbn [fst]. apply sel_odd. }
  assert (Nn : at_dw tn_n j = trig_tan_num (n mod 4) s c).
  { unfold tn_n. cbv zeta. rewrite vchoose_at, Odd. unfold trig_tan_num. destruct (Z.odd (n mod 4)); assumption. }
  assert (Dd : at_dw tn_d j = trig_tan_den (n mod 4) s c).
  { unfold tn_d. cbv zeta. rewrite vchoose_at, Odd. unfold trig_tan_den. destruct (Z.odd (n mod 4)); assumption. }
  unfold tn_act in A. apply andb_true_iff in A. destruct A as [In Zr].
  assert (In' : tn_in j = true) by exact In.
  unfold tn_in in In. apply andb_true_iff in In. destruct In as [Ok _].
  pose proof (tn_div_lane tn_in tn_n tn_d j In' Ok) as Qd.
  destruct (trig_tan_num (n mod 4) s c) as [nh nl] eqn:NN.
  destruct (trig_tan_den (n mod 4) s c) as [dh dl] eqn:DD.
  destruct (dw_inj _ _ _ _ Nn) as [N1 N2]. destruct (dw_inj _ _ _ _ Dd) as [D1 D2].
  pose proof (tn_divide_of_ok tn_n tn_d j nh nl dh dl N1 N2 D1 D2 Ok) as CD.
  rewrite N1, N2, D1, D2 in Qd.
  destruct (div64 nh nl dh dl) as [zh zl] eqn:DV.
  cbn [fst snd] in CD.
  destruct (dw_inj _ _ _ _ Qd) as [Q1 Q2].
  change (tn_div tn_in tn_n tn_d) with tn_q in Q1, Q2.
  assert (Adm : checked_admit nh zh zl = Some (zh, zl)).
  { unfold checked_admit. unfold tn_act in Zr.
    rewrite N1, Q1, Q2 in Zr.
    rewrite <- Bool.negb_andb in Zr.
    destruct (checked_float_eq nh checked_zero && negb (checked_float_eq zh checked_zero && checked_float_eq zl checked_zero)) eqn:Z2; [|reflexivity].
    discriminate Zr. }
  rewrite Adm in CD.
  set (g := xorb (Z.odd (n mod 4)) (trig_negative (x j))).
  assert (NegJ : tn_neg j = g).
  { unfold tn_neg, g, tr_negj. rewrite Odd. cbv beta. rewrite Arg. reflexivity. }
  assert (Val : at_dw tn_value j = (trig_flip g zh, trig_flip g zl)).
  { unfold tn_value. rewrite vchoose_at, NegJ. destruct g; cbn [trig_flip].
    - rewrite vneg_dw_at. rewrite Q1, Q2. reflexivity.
    - exact Qd. }
  destruct (dw_inj _ _ _ _ Val) as [V1 V2].
  assert (Fast64 : trig_tan_fast64 (bits_of_b64 (b64_abs (x j))) (trig_negative (x j))
                   = Some (trig_flip g zh, trig_flip g zl)).
  { unfold trig_tan_fast64. rewrite Eq. unfold trig_tan_fast. rewrite TF.
    unfold trig_tan_fast_selected. rewrite NN, DD.
    unfold trig_signed_division. rewrite CD. reflexivity. }
  destruct (trig_tan_fast64_correct (b64_abs (x j)) (trig_negative (x j)) _ _
    (trig_abs_finite _ F) ltac:(rewrite B_abs; exact X) Fast64) as [Fh _].
  pose proof (tr_dec_ok tn_value j (trig_flip g zh) (trig_flip g zl) trig_tan_eps Fh V1 V2
    ltac:(rewrite <- tr_eps_tan_eq; exact D)) as Dw.
  unfold trig_tan_finish, trig_tan_decision. rewrite Fast64, Dw.
  exact V1.
Qed.

Theorem tn_out_ok (scalar : f64 -> f64) j :
  (forall y, act y = true ->
     scalar y = trig_tan_finish (bits_of_b64 (b64_abs y)) (trig_negative y)) ->
  tn_out scalar j = scalar (x j).
Proof.
  intro Hs. unfold tn_out.
  destruct ((tr_dec tr_eps_tan tn_value j && tn_act j)%bool) eqn:A; [|reflexivity].
  apply andb_true_iff in A. destruct A as [D Ac].
  assert (Act : act (x j) = true).
  { pose proof Ac as Ac'. unfold tn_act in Ac'. apply andb_true_iff in Ac'. destruct Ac' as [In _].
    unfold tn_in in In. apply andb_true_iff in In. exact (proj2 In). }
  rewrite (Hs _ Act). exact (tn_acc j Act D Ac).
Qed.

End Tan.

Definition act_tan (y : f64) : bool := (is_finite 53 1024 y && flt trig_tan_is_x (b64_abs y))%bool.

Lemma act_tan_facts y : act_tan y = true -> finite y /\ B trig_tan_is_x < Rabs (B y).
Proof.
  unfold act_tan. rewrite andb_true_iff. intros [F T]. split; [exact F|].
  rewrite <- B_abs. exact (proj1 (flt_iff _ _ trig_tan_is_x_finite (trig_abs_finite _ F)) T).
Qed.

Lemma act_tan_hact : forall y, act_tan y = true -> finite y /\ bpow radix2 (-63) <= Rabs (B y).
Proof.
  intros y A. destruct (act_tan_facts y A) as [F T]. split; [exact F|].
  pose proof trig_tan_is_x_bounds as C.
  assert (bpow radix2 (-63) <= bpow radix2 (-27)) by (apply bpow_le; lia). lra.
Qed.

Lemma tan_scalar y : act_tan y = true ->
  trig_tan_entry y = trig_tan_finish (bits_of_b64 (b64_abs y)) (trig_negative y).
Proof.
  intro A. destruct (act_tan_facts y A) as [F T].
  unfold trig_tan_entry. rewrite F.
  destruct (trig_tan_identity y) eqn:Id.
  - exfalso. apply (proj1 (trig_tan_identity_correct y F)) in Id. lra.
  - reflexivity.
Qed.

Theorem tan_lanes_ok x j : tn_out act_tan x trig_tan_entry j = trig_tan_entry (x j).
Proof. apply (tn_out_ok act_tan x act_tan_hact trig_tan_entry j tan_scalar). Qed.

End Lanes.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every input. *)

From Binary64 Require LaneDriver.

Theorem sin_slice_ok fma pad plan xs :
  LaneDriver.drive (trig_sin_entry) pad
    (fun _ x => tr_out fma act_sin x false trig_sin_entry) plan xs
  = List.map (trig_sin_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i _. apply sin_lanes_ok.
Qed.

Theorem cos_slice_ok fma pad plan xs :
  LaneDriver.drive (trig_cos_entry) pad
    (fun _ x => tr_out fma act_cos x true trig_cos_entry) plan xs
  = List.map (trig_cos_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i _. apply cos_lanes_ok.
Qed.

Theorem sincos_slice_ok fma pad plan xs :
  LaneDriver.drive (trig_sincos_entry) pad
    (fun _ x => tr_pair_out fma act_pair x) plan xs
  = List.map (trig_sincos_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i _. apply sincos_lanes_ok.
Qed.

Theorem tan_slice_ok fma pad plan xs :
  LaneDriver.drive (trig_tan_entry) pad
    (fun _ x => tn_out fma act_tan x trig_tan_entry) plan xs
  = List.map (trig_tan_entry) xs.
Proof.
  apply LaneDriver.drive_ok. intros w x i _. apply tan_lanes_ok.
Qed.
