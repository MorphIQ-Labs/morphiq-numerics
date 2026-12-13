(** The SIMD-feature paths of [log_space]
    (crates/morphiq-numerics/src/log_space/mod.rs and normalize.rs) return the
    scalar models' words (LogSumExp.v, LogNormalize.v; docs/log_space.md,
    decisions 7 and 8).

    Transcribed here: [terms] (chunks of exponentials; [log_sum_exp] above two
    elements and [normalize_log_weights]), [lane_pairs]
    ([log_sum_exp_pairs]) and the batched body of
    [log_sum_exp_and_normalize]. [exp_slice] and [ln_1p_slice] enter as the
    slice drivers of LaneDriver.v over the lane kernels, under every
    segmentation and, for [ln_1p], both fallback choices; so the statements do
    not depend on the chunk width, the backend or the CPU. *)

From Coq Require Import ZArith Reals Bool List Arith Lia.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Eft Encodings LaneModel.
From Binary64 Require Reduce LaneDriver.
Require Import Exp2 ExpAccurate ExpFast ExpEntry LnEntry LogDiffExp LogSumExp LogNormalize.
Require LaneExp LaneLn1p.
Import ListNotations.

(** [CHUNK]. *)
Definition ls_chunk : nat := 32.

Section Slices.
  (** Any segmentation of a slice of this input, for each of the two slice
      functions, any padding, and either [ln_1p] fallback. *)
  Variables (exp_plan ln_plan : list f64 -> list LaneDriver.segment).
  Variables (exp_pad ln_pad : f64) (fma vp : bool).

  Definition v_exp_slice (xs : list f64) : list f64 :=
    LaneDriver.drive exp_entry exp_pad (fun w x => LaneExp.exp_lanes w x) (exp_plan xs) xs.
  Definition v_ln1p_slice (xs : list f64) : list f64 :=
    LaneDriver.drive ln1p_entry ln_pad (fun _ x => LaneLn1p.ln1p_out fma vp x) (ln_plan xs) xs.

  Lemma v_exp_slice_ok xs : v_exp_slice xs = map exp_entry xs.
  Proof. apply LaneExp.exp_slice_ok. Qed.
  Lemma v_ln1p_slice_ok xs : v_ln1p_slice xs = map ln1p_entry xs.
  Proof. apply LaneLn1p.ln1p_slice_ok. Qed.

  (** * [terms] *)

  (** The buffered pairs' exponentials together, then every summand in index
      order. [pend] is the filled prefix of [dh] and [dl]. *)
  Definition v_flush (pend : list (f64 * f64)) (st : f64 * f64) : f64 * f64 :=
    fold_left (fun s p => lse_add s (fst p) (snd p))
      (combine (v_exp_slice (map fst pend)) (map snd pend)) st.

  Fixpoint v_chunks (x : list f64) (i j : nat) (m : f64) (pend : list (f64 * f64))
      (st : f64 * f64) : f64 * f64 :=
    match x with
    | [] => v_flush pend st
    | v :: r =>
        if Nat.eqb i j || lf_eq v lf_neg_inf then v_chunks r (S i) j m pend st
        else
          let pend' := pend ++ [two_sum64 v (fneg m)] in
          if Nat.eqb (length pend') ls_chunk then v_chunks r (S i) j m [] (v_flush pend' st)
          else v_chunks r (S i) j m pend' st
    end.

  Definition v_terms (x : list f64) (m : f64) (j : nat) : f64 :=
    if (length x <=? 2)%nat then lse_total (lse_terms x 0 j m lse_start)
    else lse_total (v_chunks x 0 j m [] lse_start).

  Lemma v_flush_eq pend st :
    v_flush pend st = fold_left (fun s p => lse_add s (exp_entry (fst p)) (snd p)) pend st.
  Proof.
    unfold v_flush. rewrite v_exp_slice_ok. revert st.
    induction pend as [ | p r IH]; intros st; [reflexivity | ].
    cbn [map combine fold_left fst snd]. apply IH.
  Qed.

  Lemma v_chunks_ok x : forall i j m pend st,
    v_chunks x i j m pend st = lse_terms x i j m (v_flush pend st).
  Proof.
    assert (Snoc : forall pend p st,
      v_flush (pend ++ [p]) st = lse_add (v_flush pend st) (exp_entry (fst p)) (snd p)).
    { intros. rewrite !v_flush_eq, fold_left_app. reflexivity. }
    induction x as [ | v r IH]; intros i j m pend st; [reflexivity | ].
    cbn [v_chunks lse_terms].
    destruct (Nat.eqb i j || lf_eq v lf_neg_inf); [apply IH | ]. cbv zeta.
    destruct (two_sum64 v (fneg m)) as [dh dl] eqn:T.
    destruct (Nat.eqb (length (pend ++ [(dh, dl)])) ls_chunk); rewrite IH; f_equal.
    - change (v_flush [] (v_flush (pend ++ [(dh, dl)]) st)) with
        (fold_left (fun s p => lse_add s (fst p) (snd p))
           (combine (v_exp_slice []) []) (v_flush (pend ++ [(dh, dl)]) st)).
      rewrite v_exp_slice_ok. cbn [map combine fold_left]. rewrite Snoc. reflexivity.
    - rewrite Snoc. reflexivity.
  Qed.

  Theorem lanes_terms_ok x m j : v_terms x m j = lse_total (lse_terms x 0 j m lse_start).
  Proof.
    unfold v_terms. destruct (length x <=? 2)%nat; [reflexivity | ].
    rewrite v_chunks_ok, v_flush_eq. reflexivity.
  Qed.

  (** * [log_sum_exp] *)

  Definition v_log_sum_exp (x : list f64) : f64 :=
    match x with
    | [a; b] => pair_sum a b
    | _ => match shift x with inl y => y | inr (m, j) => lse_finish m (v_terms x m j) end
    end.

  Theorem lanes_log_sum_exp_ok x : v_log_sum_exp x = log_sum_exp x.
  Proof.
    assert (G : match shift x with inl y => y | inr (m, j) => lse_finish m (v_terms x m j) end
                = lse_general x).
    { unfold lse_general. destruct (shift x) as [y | [m j]]; [reflexivity | ].
      now rewrite lanes_terms_ok. }
    unfold v_log_sum_exp, log_sum_exp. destruct x as [ | a [ | b [ | c r]]]; try exact G. reflexivity.
  Qed.

  (** * [normalize_log_weights] *)

  Definition v_nz_general (x : list f64) (outputs : nat) : nz_result :=
    if negb (Nat.eqb (length x) outputs) then inl LengthMismatch else
    match scan x 0 lf_neg_inf 0 0 with
    | inl e => inl e
    | inr (m, j, count) =>
        let tail := v_terms x m j in
        let corr := ln1p_entry tail in
        match validate x 0 m corr Reduce.zero with
        | inl e => inl e
        | inr largest =>
            inr (map (normalized m corr) x, lse_finish m tail, nz_radius count largest)
        end
    end.

  Definition v_normalize (x : list f64) (outputs : nat) : nz_result :=
    match x, outputs with
    | [v], 1%nat =>
        if is_finite 53 1024 v then inr ([Reduce.zero], v, Reduce.zero) else v_nz_general x outputs
    | [a; b], 2%nat =>
        if is_finite 53 1024 a && is_finite 53 1024 b then nz_pair a b else v_nz_general x outputs
    | _, _ => v_nz_general x outputs
    end.

  Theorem lanes_normalize_ok x outputs : v_normalize x outputs = normalize x outputs.
  Proof.
    assert (G : v_nz_general x outputs = nz_general x outputs).
    { unfold v_nz_general, nz_general. destruct (negb (Nat.eqb (length x) outputs)); [reflexivity | ].
      destruct (scan x 0 lf_neg_inf 0 0) as [e | [[m j] count]]; [reflexivity | ].
      cbv zeta. rewrite lanes_terms_ok. reflexivity. }
    unfold v_normalize, normalize.
    destruct x as [ | a [ | b [ | c r]]]; try exact G;
      destruct outputs as [ | [ | [ | n]]]; try exact G.
    - destruct (is_finite 53 1024 a); [reflexivity | exact G].
    - destruct (is_finite 53 1024 a && is_finite 53 1024 b); [reflexivity | exact G].
  Qed.

  (** * [lane_pairs] *)

  Record pair_state := {
    ps_out : f64; ps_m : f64; ps_pending : bool; ps_dh : f64; ps_dl : f64 }.

  Definition v_prepare (p : f64 * f64) : pair_state :=
    let x := [fst p; snd p] in
    match shift x with
    | inl y => Build_pair_state y Reduce.zero false lf_neg_inf Reduce.zero
    | inr (top, j) =>
        let v := nth (1 - j) x Reduce.zero in
        if lf_eq v lf_neg_inf then Build_pair_state Reduce.zero top true lf_neg_inf Reduce.zero
        else let '(dh, dl) := two_sum64 v (fneg top) in
             Build_pair_state Reduce.zero top true dh dl
    end.

  Definition v_total (s : pair_state) (eh : f64) : f64 := lse_total (lse_add lse_start eh (ps_dl s)).

  Definition v_output (s : pair_state) (t l : f64) : f64 :=
    if ps_pending s then (if lf_eq t c_zero then ps_m s else fadd (ps_m s) l) else ps_out s.

  Definition v_lane_pairs (x : list (f64 * f64)) : list f64 :=
    let s := map v_prepare x in
    let eh := v_exp_slice (map ps_dh s) in
    let t := map (fun q => v_total (fst q) (snd q)) (combine s eh) in
    let l := v_ln1p_slice t in
    map (fun q => v_output (fst q) (fst (snd q)) (snd (snd q))) (combine s (combine t l)).

  Lemma exp_neg_inf : exp_entry lf_neg_inf = c_zero.
  Proof. vm_compute. reflexivity. Qed.

  Lemma dropped_total dl : lse_total (lse_add lse_start (exp_entry lf_neg_inf) dl) = Reduce.zero.
  Proof. rewrite exp_neg_inf. vm_compute. reflexivity. Qed.

  Lemma prepared_pair a b :
    let s := v_prepare (a, b) in
    let t := v_total s (exp_entry (ps_dh s)) in
    v_output s t (ln1p_entry t) = log_sum_exp [a; b].
  Proof.
    cbv zeta. rewrite log_sum_exp_general. unfold lse_general, v_prepare. cbn [fst snd].
    destruct (shift [a; b]) as [y | [m j]] eqn:S; [reflexivity | ].
    assert (J : j = 0%nat \/ j = 1%nat).
    { unfold shift in S. cbn [shift_from] in S.
      repeat match type of S with
      | context [if ?c then _ else _] => destruct c
      end; try discriminate S; injection S as _ <-; auto. }
    assert (Drop : forall dl,
      (let t := lse_total (lse_add lse_start (exp_entry lf_neg_inf) dl) in
       if lf_eq t c_zero then m else fadd m (ln1p_entry t)) = lse_finish m (lse_total lse_start)).
    { intros dl. cbv zeta. rewrite dropped_total, total_start. reflexivity. }
    destruct J as [-> | ->]; cbn [nth Nat.sub lse_terms Nat.eqb orb].
    - destruct (lf_eq b lf_neg_inf).
      + unfold v_output, v_total. cbn [ps_pending ps_m ps_dh ps_dl]. apply Drop.
      + destruct (two_sum64 b (fneg m)) as [dh dl]. reflexivity.
    - destruct (lf_eq a lf_neg_inf).
      + unfold v_output, v_total. cbn [ps_pending ps_m ps_dh ps_dl]. apply Drop.
      + destruct (two_sum64 a (fneg m)) as [dh dl]. reflexivity.
  Qed.

  Theorem lanes_pairs_ok x :
    v_lane_pairs x = map (fun p => log_sum_exp [fst p; snd p]) x.
  Proof.
    unfold v_lane_pairs. cbv zeta. rewrite v_exp_slice_ok, v_ln1p_slice_ok.
    induction x as [ | [a b] r IH]; [reflexivity | ].
    cbn [map combine fst snd]. f_equal; [ | exact IH]. apply prepared_pair.
  Qed.

  (** * [log_sum_exp_and_normalize] *)

  (** [hi], and [(d, dl) = two_sum(x[lo], -x[hi])]. *)
  Definition v_reduce (p : f64 * f64) : bool * (f64 * f64) :=
    let hi := flt (fst p) (snd p) in
    (hi, two_sum64 (if hi then fst p else snd p) (fneg (if hi then snd p else fst p))).

  (** [args] flattened, and the flattened logarithms taken in pairs. *)
  Definition v_flat (l : list (f64 * f64)) : list f64 := flat_map (fun a => [fst a; snd a]) l.
  Fixpoint v_twos (l : list f64) : list (f64 * f64) :=
    match l with a :: b :: r => (a, b) :: v_twos r | _ => [] end.

  Definition v_record (p : f64 * f64) (red : bool * (f64 * f64)) (args logs : f64 * f64)
    : f64 * (norm_error + f64 * f64) :=
    let '(a, b) := p in
    let hi := fst red in
    let d := fst (snd red) in
    let top := if hi then b else a in
    let low := if hi then a else b in
    let p_hi := fneg (snd logs) in
    (match shift [a; b] with
     | inl y => y
     | inr (m, _) => if lf_eq (fst args) c_zero then m else fadd m (fst logs)
     end,
     if is_nan 53 1024 a || lf_eq a ld_inf then inl (InvalidWeight 0)
     else if is_nan 53 1024 b || lf_eq b ld_inf then inl (InvalidWeight 1)
     else if lf_eq top lf_neg_inf then inl ZeroMass
     else if is_finite 53 1024 low && lf_eq d lf_neg_inf then inl (Unrepresentable (if hi then 0 else 1))
     else inr (if hi then (fadd d p_hi, p_hi) else (p_hi, fadd d p_hi))).

  Fixpoint v_records (x : list (f64 * f64)) (red : list (bool * (f64 * f64)))
      (args logs : list (f64 * f64)) : list (f64 * (norm_error + f64 * f64)) :=
    match x, red, args, logs with
    | p :: x', q :: red', a :: args', l :: logs' => v_record p q a l :: v_records x' red' args' logs'
    | _, _, _, _ => []
    end.

  Definition v_and_normalize (x : list (f64 * f64)) : list (f64 * (norm_error + f64 * f64)) :=
    let red := map v_reduce x in
    let e := v_exp_slice (map (fun q => fst (snd q)) red) in
    let args := map (fun q => (lse_total (lse_add lse_start (snd q) (snd (snd (fst q)))), snd q))
                    (combine red e) in
    let logs := v_twos (v_ln1p_slice (v_flat args)) in
    v_records x red args logs.

  Lemma v_twos_flat (g : f64 -> f64) l :
    v_twos (map g (v_flat l)) = map (fun a => (g (fst a), g (snd a))) l.
  Proof.
    induction l as [ | [a b] r IH]; [reflexivity | ].
    cbn [v_flat flat_map app map v_twos fst snd]. f_equal. exact IH.
  Qed.

  Lemma record_ok a b :
    let red := v_reduce (a, b) in
    let e := exp_entry (fst (snd red)) in
    let args := (lse_total (lse_add lse_start e (snd (snd red))), e) in
    v_record (a, b) red args (ln1p_entry (fst args), ln1p_entry (snd args)) = and_normalize a b.
  Proof.
    cbv zeta. unfold v_reduce, v_record, and_normalize. cbn [fst snd]. cbv zeta.
    destruct (two_sum64 (if flt a b then a else b) (fneg (if flt a b then b else a))) as [d dl].
    cbn [fst snd]. reflexivity.
  Qed.

  Theorem lanes_and_normalize_ok x :
    v_and_normalize x = map (fun p => and_normalize (fst p) (snd p)) x.
  Proof.
    unfold v_and_normalize. cbv zeta. rewrite v_exp_slice_ok, v_ln1p_slice_ok, v_twos_flat.
    induction x as [ | [a b] r IH]; [reflexivity | ].
    cbn [map combine v_records fst snd]. f_equal; try exact IH; try apply record_ok.
  Qed.
End Slices.
