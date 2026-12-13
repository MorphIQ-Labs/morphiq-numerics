(** The bivariate normal's lane kernel (bivariate_normal/lanes.rs): every
    lane of a chunk holds the word of the scalar evaluator
    (BvnKernel.v's [cdf]) at that lane's table, with one table for the chunk
    or one per correlation. The lane [exp] and [norm_cdf] it calls are the
    library's lane kernels, whose theorems are used as they stand. *)

From Coq Require Import ZArith Reals Lia Lra Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Mul Binary64Mul LaneModel LaneInt LaneDw LaneTwoProd.
Require Import BvnTables BvnKernel.
Require ErfcxDecision ExpEntry LaneExp NormalFastDispatch NormalPublicModel NormalAccurateCentralCdf NormalCdfRn LaneNormalCdfKernel.
Import ListNotations.
Open Scope Z_scope.

Section Chunk.
Variable fma : bool.            (* the backend has a fused multiply-add *)
Variable W : nat.               (* the lane count *)
Variable T : nat -> table.      (* each lane's table *)
Variables x y : vec.

(** The lane [exp] and [norm_cdf] of the library. *)
Definition bv_exp (v : vec) : vec := LaneExp.exp_lanes W v.
Definition bv_ncdf (v : vec) : vec := LaneNormalCdfKernel.ck_out fma W (Nat.eqb W 2) v.

Definition bv_ordered : vmask := vle x y.
Definition bv_xo : vec := vselect bv_ordered x y.
Definition bv_yo : vec := vselect bv_ordered y x.
Definition bv_live : vmask := fun i =>
  (vlt (vsplat (fneg ksaturated)) bv_xo i && vlt bv_yo (vsplat ksaturated) i)%bool.
Definition bv_is_low (t : table) : bool := match t_regime t with Low => true | _ => false end.
Definition bv_low_mask : vmask := fun i =>
  (Z.testbit (mask_bits W bv_live) (Z.of_nat i) && bv_is_low (T i))%bool.
Definition bv_low_bits : Z := mask_bits W bv_low_mask.
(** [mask_from]. *)
Definition bv_from_bits (bits : Z) : vmask := fun i => Z.testbit bits (Z.of_nat i).

(** [low]: the node loop, then the product and the sums. *)
Definition bv_live_low : vmask := bv_from_bits bv_low_bits.
Definition bv_xl : vec := vshare (vselect bv_live_low bv_xo (vsplat k0)).
Definition bv_yl : vec := vshare (vselect bv_live_low bv_yo (vsplat k0)).
Definition bv_d : vec := let e := vshare (vsub bv_xl bv_yl) in vshare (vmul e e).
Definition bv_m : vec := let e := vshare (vadd bv_xl bv_yl) in vshare (vmul e e).
Definition bv_nodes (i : nat) : list (f64 * f64 * f64) := t_nodes (T i).
(** The largest rule among the low lanes. *)
Definition bv_widest : nat :=
  fold_right (fun i m => if bv_live_low i then Nat.max (length (bv_nodes i)) m else m) O (seq 0 W).
Definition bv_active (n : nat) : vmask := fun i =>
  (bv_live_low i && Nat.ltb n (length (bv_nodes i)))%bool.
(** A lane's entry of node [n]; the arrays hold zeros elsewhere. *)
Definition bv_node (n i : nat) : f64 * f64 * f64 :=
  if bv_active n i then nth n (bv_nodes i) (k0, k0, k0) else (k0, k0, k0).
Definition bv_kw (n : nat) : vec := fun i => fst (fst (bv_node n i)).
Definition bv_p (n : nat) : vec := fun i => snd (fst (bv_node n i)).
Definition bv_q (n : nat) : vec := fun i => snd (bv_node n i).
Definition vneg (a : vec) : vec := fun i => fneg (a i).
Definition bv_term (n : nat) : vec :=
  let arg := vneg (vadd (vmul bv_d (bv_p n)) (vmul bv_m (bv_q n))) in
  vshare (vmul (bv_kw n) (bv_exp (vshare (vselect (bv_active n) arg (vsplat k0))))).
Definition bv_step (st : dwv) (n : nat) : dwv :=
  let '(s, e) := vtwo_sum (fst st) (bv_term n) in
  (vshare (vselect (bv_active n) s (fst st)),
   vshare (vselect (bv_active n) (vadd (snd st) e) (snd st))).
Definition bv_loop (count : nat) : dwv := fold_left bv_step (seq 0 count) (vsplat k0, vsplat k0).

(** [clamp_lanes]. *)
Definition bv_clamp (v : vec) : vec :=
  vselect (vle v (vsplat k0)) (vsplat k0) (vselect (vlt (vsplat k1) v) (vsplat k1) v).

Definition bv_finish (st : dwv) : vec :=
  let px := vshare (bv_ncdf bv_xl) in
  let py := vshare (bv_ncdf bv_yl) in
  let pr := vtwo_prod fma px py in
  let hi := vshare (fst pr) in
  let lo := vshare (vselect (vle (vsplat kproduct_floor) hi) (snd pr) (vsplat k0)) in
  let '(sum, err) := vtwo_sum hi (fst st) in
  bv_clamp (vshare (vadd sum (vadd err (vadd (snd st) lo)))).

Definition bv_low : vec := bv_finish (bv_loop bv_widest).

(** [chunk]: the vector result, the lanes it serves, and the scalar function
    on every other lane. *)
Definition bv_result : vec :=
  vshare (if Z.eqb bv_low_bits 0 then vsplat k0 else vselect bv_live_low bv_low (vsplat k0)).
(** The result is formed once per chunk, so the extracted model runs the node
    loop once, as the kernel does. *)
Definition bv_out (L : lib) : vec :=
  let r := bv_result in
  let done := mask_bits W (vle r r) in
  fun i => if (Z.testbit done (Z.of_nat i) && bv_live_low i)%bool then r i
           else cdf L (T i) (x i) (y i).

(** * Proof *)

Local Opaque fadd fsub fmul fneg.

Variable L : lib.
Hypothesis Lexp : forall v, lib_exp L v = ExpEntry.exp_entry v.
Hypothesis Lncdf : forall v,
  lib_norm_cdf L v = NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf v.

Lemma low_bit i : (i < W)%nat -> bv_live_low i = (bv_live i && bv_is_low (T i))%bool.
Proof.
  intros Hi. unfold bv_live_low, bv_from_bits, bv_low_bits.
  rewrite mask_bits_test, (proj2 (Nat.ltb_lt i W) Hi). cbn [andb]. unfold bv_low_mask.
  rewrite mask_bits_test, (proj2 (Nat.ltb_lt i W) Hi). reflexivity.
Qed.

(** ** The node loop *)

Lemma low_sum_app d m a b h l :
  low_sum L d m (a ++ b) h l = let '(h', l') := low_sum L d m a h l in low_sum L d m b h' l'.
Proof.
  revert h l. induction a as [ | [[kw p] q] a IH]; intros h l; [reflexivity | ].
  cbn [app low_sum]. destruct (two_sum64 h (low_term L d m kw p q)) as [s e]. apply IH.
Qed.

Lemma firstn_S_nth {A : Type} (d : A) n (l : list A) : (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ [nth n l d].
Proof.
  revert l. induction n as [ | n IH]; intros [ | a l] H; cbn [length] in H; try lia.
  - reflexivity.
  - cbn [firstn nth app]. rewrite <- IH by lia. reflexivity.
Qed.

Lemma vtwo_sum_lane a b i : two_sum64 (a i) (b i) = (fst (vtwo_sum a b) i, snd (vtwo_sum a b) i).
Proof. reflexivity. Qed.

Lemma loop_S count : bv_loop (S count) = bv_step (bv_loop count) count.
Proof. unfold bv_loop. rewrite seq_S, fold_left_app. reflexivity. Qed.

Lemma loop_lane i : bv_live_low i = true -> forall count,
  low_sum L (bv_d i) (bv_m i) (firstn count (bv_nodes i)) k0 k0 =
  (fst (bv_loop count) i, snd (bv_loop count) i).
Proof.
  intros Live count. induction count as [ | n IH]; [reflexivity | ].
  rewrite loop_S. unfold bv_step.
  pose proof (vtwo_sum_lane (fst (bv_loop n)) (bv_term n) i) as Sum.
  destruct (vtwo_sum (fst (bv_loop n)) (bv_term n)) as [s e] eqn:E.
  cbn [fst snd] in Sum |- *. unfold vshare, vselect, vadd.
  assert (Act : bv_active n i = Nat.ltb n (length (bv_nodes i))).
  { unfold bv_active. rewrite Live. reflexivity. }
  rewrite Act. destruct (Nat.ltb_spec n (length (bv_nodes i))) as [Lt | Ge].
  - rewrite (firstn_S_nth (k0, k0, k0) n _ Lt), low_sum_app, IH.
    assert (Node : bv_node n i = nth n (bv_nodes i) (k0, k0, k0)).
    { unfold bv_node. rewrite Act. reflexivity. }
    destruct (nth n (bv_nodes i) (k0, k0, k0)) as [[kw p] q] eqn:N.
    cbn [low_sum].
    assert (Term : bv_term n i = low_term L (bv_d i) (bv_m i) kw p q).
    { unfold bv_term, vshare, vmul at 1, bv_exp. rewrite LaneExp.exp_lanes_ok.
      - unfold low_term, vselect, vneg, vadd, vmul, bv_kw, bv_p, bv_q.
        rewrite Act, Node, Lexp. reflexivity.
      - unfold bv_live_low, bv_from_bits, bv_low_bits in Live. rewrite mask_bits_test in Live.
        apply andb_true_iff in Live. apply Nat.ltb_lt. exact (proj1 Live). }
    rewrite <- Term, Sum. reflexivity.
  - rewrite firstn_all2 by lia. rewrite firstn_all2 in IH by lia. exact IH.
Qed.

Lemma widest_ge i : (i < W)%nat -> bv_live_low i = true -> (length (bv_nodes i) <= bv_widest)%nat.
Proof.
  intros Hi Live. unfold bv_widest.
  assert (In : List.In i (seq 0 W)) by (apply in_seq; lia).
  revert In. generalize (seq 0 W). intros l. induction l as [ | j l IH]; intros In; [destruct In | ].
  cbn [fold_right]. destruct In as [-> | In].
  - rewrite Live. apply Nat.le_max_l.
  - specialize (IH In). destruct (bv_live_low j); [ | exact IH].
    eapply Nat.le_trans; [exact IH | apply Nat.le_max_r].
Qed.

(** ** The screens *)

Lemma saturated_shape :
  (exists m e H, ksaturated = B754_finite 53 1024 false m e H) /\
  (exists m e H, fneg ksaturated = B754_finite 53 1024 true m e H).
Proof. split; eexists; eexists; eexists; vm_compute; reflexivity. Qed.

Lemma screen_finite a b : (LaneModel.fle a b = true \/ LaneModel.fle b a = false) ->
  LaneModel.flt (fneg ksaturated) a = true -> LaneModel.flt b ksaturated = true -> finite a /\ finite b.
Proof.
  destruct saturated_shape as [[m1 [e1 [H1 E1]]] [m2 [e2 [H2 E2]]]]. rewrite E2, E1.
  destruct a as [sa | sa | sa pa Pa | sa ma ea Ha], b as [sb | sb | sb pb Pb | sb mb eb Hb];
    intros Or La Lb; try (split; reflexivity);
    try destruct sa; try destruct sb; cbn in La, Lb, Or; try discriminate;
    destruct Or; discriminate.
Qed.

Lemma live_facts i : bv_live i = true ->
  finite (bv_xo i) /\ finite (bv_yo i) /\
  BvnKernel.fle (bv_xo i) (fneg ksaturated) = false /\ BvnKernel.fge (bv_yo i) ksaturated = false.
Proof.
  intros Live. unfold bv_live, vlt, vsplat in Live. apply andb_true_iff in Live as [Hx Hy].
  assert (Or : LaneModel.fle (bv_xo i) (bv_yo i) = true \/ LaneModel.fle (bv_yo i) (bv_xo i) = false).
  { unfold bv_xo, bv_yo, vselect, bv_ordered, vle. destruct (LaneModel.fle (x i) (y i)) eqn:E; [left | right]; exact E. }
  destruct (screen_finite _ _ Or Hx Hy) as [Fx Fy].
  split; [exact Fx | ]. split; [exact Fy | ]. split.
  - unfold BvnKernel.fle, BvnKernel.fcmp. unfold LaneModel.flt, fcmp64 in Hx.
    rewrite Bcompare_swap. destruct (Bcompare 53 1024 (fneg ksaturated) (bv_xo i)) as [[]|]; try discriminate; reflexivity.
  - unfold BvnKernel.fge, BvnKernel.fle, BvnKernel.fcmp. unfold LaneModel.flt, fcmp64 in Hy.
    rewrite Bcompare_swap. destruct (Bcompare 53 1024 (bv_yo i) ksaturated) as [[]|]; try discriminate; reflexivity.
Qed.

(** The scalar function on a low lane is [kernel_low] at the ordered pair. *)
Lemma scalar_low i : bv_live i = true -> bv_is_low (T i) = true ->
  cdf L (T i) (x i) (y i) = kernel_low L (T i) (bv_xo i) (bv_yo i).
Proof.
  intros Live Low. destruct (live_facts i Live) as [Fx [Fy [Lo Hi]]].
  assert (Pair : (if BvnKernel.fle (x i) (y i) then (x i, y i) else (y i, x i)) = (bv_xo i, bv_yo i)).
  { unfold bv_xo, bv_yo, vselect, bv_ordered, vle.
    change (BvnKernel.fle (x i) (y i)) with (LaneModel.fle (x i) (y i)). destruct (LaneModel.fle (x i) (y i)); reflexivity. }
  unfold cdf. rewrite Pair.
  assert (NaN : forall v : f64, finite v -> fisnan v = false) by (intros v F; destruct v; try reflexivity; discriminate).
  unfold degenerate_limit. rewrite (NaN _ Fx), (NaN _ Fy). cbn [orb]. rewrite Lo, Hi.
  unfold bv_is_low in Low. destruct (t_regime (T i)); try discriminate. reflexivity.
Qed.

(** ** The product *)

Lemma ncdf_small v : finite v ->
  let p := NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf v in
  finite p /\ (Rabs (B p) <= bpow radix2 1)%R.
Proof.
  intros F. cbv zeta. destruct (NormalCdfRn.norm_cdf_rn v F) as [Fp [Z [Near Val]]].
  split; [exact Fp | ]. rewrite Val.
  apply abs_round_le_generic; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | apply generic_format_bpow; unfold FLT_exp, Binary64Add.emin, Binary64Add.prec; lia | ].
  pose proof (NormalCdfRn.cdf_unit (B v)) as U.
  assert (E : (bpow radix2 (-112) <= 1)%R) by (change 1%R with (bpow radix2 0); apply bpow_le; lia).
  pose proof (bpow_ge_0 radix2 (-112)) as E0. pose proof (Rabs_pos (NormalAccurateCentralCdf.normal_cdf (B v))) as P0.
  pose proof (Rabs_triang (Z - NormalAccurateCentralCdf.normal_cdf (B v)) (NormalAccurateCentralCdf.normal_cdf (B v))) as Tri.
  replace (Z - NormalAccurateCentralCdf.normal_cdf (B v) + NormalAccurateCentralCdf.normal_cdf (B v))%R with Z in Tri by ring.
  change (bpow radix2 1) with 2%R. nra.
Qed.

(** At or above the floor the product is on [two_prod]'s exact domain. *)
Lemma floor_domain a b : finite a -> finite b ->
  (Rabs (B a) <= bpow radix2 1)%R -> (Rabs (B b) <= bpow radix2 1)%R ->
  LaneModel.fle kproduct_floor (fmul a b) = true -> in_two_prod_domain (B a) (B b).
Proof.
  intros Fa Fb Ba Bb Floor. right.
  destruct (Rle_or_lt (bpow radix2 (-969)) (Rabs (B a * B b))) as [H | H]; [exact H | exfalso].
  assert (Bnd : bnd 1 2 (B a * B b)).
  { unfold bnd. rewrite Rabs_mult.
    replace (IZR 1 * bpow radix2 2)%R with (bpow radix2 1 * bpow radix2 1)%R
      by (change (bpow radix2 1) with 2%R; change (bpow radix2 2) with 4%R; ring).
    apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  destruct (fmul_bnd 1 2 a b Fa Fb ltac:(lia) ltac:(lia) ltac:(reflexivity) ltac:(lia) Bnd) as [Fp [Vp _]].
  assert (Small : (Rabs (B (fmul a b)) <= bpow radix2 (-969))%R).
  { rewrite Vp. apply abs_round_le_generic; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | apply generic_format_bpow; unfold FLT_exp, Binary64Add.emin, Binary64Add.prec; lia | lra]. }
  assert (Fk : finite kproduct_floor) by reflexivity.
  assert (Vk : (bpow radix2 (-969) < B kproduct_floor)%R).
  { destruct (ErfcxDecision.erfcx_pow2_ok (-969) ltac:(lia)) as [F9 V9]. rewrite <- V9.
    apply Rcompare_Lt_inv.
    assert (C : Bcompare 53 1024 (ErfcxDecision.erfcx_pow2 (-969)) kproduct_floor = Some Lt) by (vm_compute; reflexivity).
    rewrite Bcompare_correct in C by assumption. injection C as C. exact C. }
  unfold LaneModel.fle, fcmp64 in Floor. rewrite Bcompare_correct in Floor by assumption.
  destruct (Rcompare_spec (B kproduct_floor) (B (fmul a b))) as [C | C | C]; try discriminate;
    pose proof (Rle_abs (B (fmul a b))); lra.
Qed.

(** ** The finish *)

Lemma clamp_lane v i : bv_clamp v i = clamp_to_probability (v i).
Proof.
  unfold bv_clamp, vselect, vle, vlt, vsplat, clamp_to_probability.
  change (fgt (v i) k1) with (LaneModel.flt k1 (v i)).
  change (BvnKernel.fle (v i) k0) with (LaneModel.fle (v i) k0).
  destruct (fisnan (v i)) eqn:N; [ | reflexivity].
  destruct (v i); try discriminate. reflexivity.
Qed.

Lemma finish_lane st i : (i < W)%nat -> bv_live_low i = true -> bv_live i = true ->
  bv_finish st i =
  low_finish (lib_norm_cdf L (bv_xo i)) (lib_norm_cdf L (bv_yo i)) (fst st i) (snd st i).
Proof.
  intros Hi Low Live. destruct (live_facts i Live) as [Fx [Fy _]].
  set (px := NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf (bv_xo i)).
  set (py := NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf (bv_yo i)).
  assert (Px : bv_ncdf bv_xl i = px).
  { unfold bv_ncdf. rewrite LaneNormalCdfKernel.ck_out_ok by exact Hi.
    unfold px, bv_xl, vshare, vselect. rewrite Low. reflexivity. }
  assert (Py : bv_ncdf bv_yl i = py).
  { unfold bv_ncdf. rewrite LaneNormalCdfKernel.ck_out_ok by exact Hi.
    unfold py, bv_yl, vshare, vselect. rewrite Low. reflexivity. }
  rewrite !Lncdf. fold px py.
  destruct (ncdf_small _ Fx) as [Fpx Bpx]. fold px in Fpx, Bpx.
  destruct (ncdf_small _ Fy) as [Fpy Bpy]. fold py in Fpy, Bpy.
  unfold bv_finish, low_finish. cbv zeta. unfold vshare.
  set (pr := vtwo_prod fma (bv_ncdf bv_xl) (bv_ncdf bv_yl)).
  assert (Hi1 : fst pr i = fmul px py).
  { unfold pr. rewrite vtwo_prod_fst, Px, Py. reflexivity. }
  destruct (two_prod64 px py) as [h lw] eqn:TP.
  assert (Hh : h = fmul px py) by (rewrite <- (two_prod64_fst px py), TP; reflexivity).
  assert (Lo : vselect (vle (vsplat kproduct_floor) (fst pr)) (snd pr) (vsplat k0) i =
               if fge h kproduct_floor then lw else k0).
  { unfold vselect, vle, vsplat. rewrite Hi1, Hh.
    change (fge (fmul px py) kproduct_floor) with (LaneModel.fle kproduct_floor (fmul px py)).
    destruct (LaneModel.fle kproduct_floor (fmul px py)) eqn:Floor; [ | reflexivity].
    unfold pr. rewrite (vtwo_prod_snd fma 1 1); rewrite ?Px, ?Py; try assumption; try lia.
    - rewrite TP. reflexivity.
    - apply floor_domain; assumption. }
  set (lo := vselect (vle (vsplat kproduct_floor) (fst pr)) (snd pr) (vsplat k0)) in *.
  pose proof (vtwo_sum_lane (fst pr) (fst st) i) as Sum.
  destruct (vtwo_sum (fst pr) (fst st)) as [sum err].
  cbn [fst snd] in Sum. rewrite Hi1, <- Hh in Sum.
  rewrite Sum, clamp_lane. unfold vadd. rewrite Lo. reflexivity.
Qed.

(** ** The chunk *)

Lemma low_lane i : (i < W)%nat -> bv_live_low i = true -> bv_low i = cdf L (T i) (x i) (y i).
Proof.
  intros Hi Low. pose proof Low as Both. rewrite (low_bit i Hi) in Both.
  apply andb_true_iff in Both as [Live IsLow].
  rewrite (scalar_low i Live IsLow). unfold bv_low.
  rewrite (finish_lane _ i Hi Low Live). unfold kernel_low.
  assert (D : bv_d i = sq_diff (bv_xo i) (bv_yo i)).
  { unfold bv_d, sq_diff, vmul, vsub. unfold bv_xl, bv_yl. unfold vshare, vselect. rewrite Low. reflexivity. }
  assert (M : bv_m i = sq_sum (bv_xo i) (bv_yo i)).
  { unfold bv_m, sq_sum, vmul, vadd. unfold bv_xl, bv_yl. unfold vshare, vselect. rewrite Low. reflexivity. }
  pose proof (loop_lane i Low bv_widest) as Loop.
  rewrite firstn_all2 in Loop by (apply widest_ge; assumption).
  rewrite <- D, <- M. unfold bv_nodes in Loop. rewrite Loop. reflexivity.
Qed.

(** Every lane of a chunk holds the scalar evaluator's word at its table. *)
Theorem bv_out_ok i : (i < W)%nat -> bv_out L i = cdf L (T i) (x i) (y i).
Proof.
  intros Hi. unfold bv_out. cbv zeta.
  destruct (Z.testbit (mask_bits W (vle bv_result bv_result)) (Z.of_nat i) && bv_live_low i)%bool eqn:Done;
    [ | reflexivity].
  apply andb_true_iff in Done as [_ Low].
  unfold bv_result, vshare.
  destruct (Z.eqb bv_low_bits 0) eqn:None0.
  - apply Z.eqb_eq in None0. unfold bv_live_low, bv_from_bits in Low.
    rewrite None0, Z.bits_0 in Low. discriminate.
  - unfold vselect. rewrite Low. exact (low_lane i Hi Low).
Qed.

End Chunk.

(** * A correlation per lane *)

Section Each.
Variable L : lib.
Variable rho : vec.

(** A lane's table and whether its correlation is invalid: the previous lane's
    where the correlation's bits repeat. *)
Definition bv_fresh (independent : table) (r : f64) : table * bool :=
  match build_table L r with Some t => (t, false) | None => (independent, true) end.
Fixpoint bv_owner (independent : table) (i : nat) : table * bool :=
  match i with
  | O => bv_fresh independent (rho O)
  | S j => if Z.eqb (bits_of_b64 (rho (S j))) (bits_of_b64 (rho j))
           then bv_owner independent j else bv_fresh independent (rho (S j))
  end.

Lemma bv_owner_fresh independent i : bv_owner independent i = bv_fresh independent (rho i).
Proof.
  induction i as [ | j IH]; [reflexivity | ]. cbn [bv_owner].
  destruct (Z.eqb (bits_of_b64 (rho (S j))) (bits_of_b64 (rho j))) eqn:E; [ | reflexivity].
  apply Z.eqb_eq in E.
  assert (Same : rho (S j) = rho j).
  { pose proof (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl) as Rt.
    change (binary_float_of_bits 52 11 eq_refl eq_refl eq_refl) with b64_of_bits in Rt.
    change (bits_of_binary_float 52 11) with bits_of_b64 in Rt.
    rewrite <- (Rt (rho (S j))), <- (Rt (rho j)), E. reflexivity. }
  rewrite IH, Same. reflexivity.
Qed.

(** [independent] is [BivariateNormal::new(0.0)], the table an invalid lane
    carries. *)
Definition bv_each (fma : bool) (W : nat) (independent : table) (x y : vec) : vec :=
  let own := vshare (bv_owner independent) in
  let v := bv_out fma W (fun j => fst (own j)) x y L in
  fun i => if snd (own i) then knan else v i.

Hypothesis Lexp : forall v, lib_exp L v = ExpEntry.exp_entry v.
Hypothesis Lncdf : forall v,
  lib_norm_cdf L v = NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf v.

Theorem bv_each_ok fma W independent x y i : (i < W)%nat ->
  bv_each fma W independent x y i = bivariate_norm_cdf L (x i) (y i) (rho i).
Proof.
  intros Hi. unfold bv_each, vshare. rewrite (bv_out_ok _ _ _ _ _ L Lexp Lncdf i Hi).
  rewrite !bv_owner_fresh. unfold bv_fresh, bivariate_norm_cdf.
  destruct (build_table L (rho i)); reflexivity.
Qed.

End Each.

(** * Slices

    Under every segmentation into chunks and scalar elements ([LaneDriver]), a
    slice holds the scalar function of every pair or triple. *)

From Binary64 Require LaneDriver.

Section Slices.
Variable L : lib.
Hypothesis Lexp : forall v, lib_exp L v = ExpEntry.exp_entry v.
Hypothesis Lncdf : forall v,
  lib_norm_cdf L v = NormalPublicModel.normal_entry64 NormalFastDispatch.NormalCdf v.

(** [BivariateNormal::cdf_slice]: one table for every pair. *)
Theorem bv_cdf_slice_ok fma table pad plan xs :
  LaneDriver.drive (fun p => cdf L table (fst p) (snd p)) pad
    (fun w q => bv_out fma w (fun _ => table) (fun i => fst (q i)) (fun i => snd (q i)) L) plan xs
  = List.map (fun p => cdf L table (fst p) (snd p)) xs.
Proof.
  apply LaneDriver.drive_ok. intros w q i H.
  exact (bv_out_ok fma w (fun _ => table) (fun j => fst (q j)) (fun j => snd (q j)) L Lexp Lncdf i H).
Qed.

(** [bivariate_norm_cdf_slice]: a correlation per element. *)
Theorem bv_norm_cdf_slice_ok fma independent pad plan xs :
  LaneDriver.drive (fun t => bivariate_norm_cdf L (fst (fst t)) (snd (fst t)) (snd t)) pad
    (fun w q => bv_each L (fun i => snd (q i)) fma w independent
                  (fun i => fst (fst (q i))) (fun i => snd (fst (q i)))) plan xs
  = List.map (fun t => bivariate_norm_cdf L (fst (fst t)) (snd (fst t)) (snd t)) xs.
Proof.
  apply LaneDriver.drive_ok. intros w q i H.
  exact (bv_each_ok L (fun j => snd (q j)) Lexp Lncdf fma w independent
           (fun j => fst (fst (q j))) (fun j => snd (fst (q j))) i H).
Qed.
End Slices.
