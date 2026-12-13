(** The tridiagonal solver's lane kernel
    ([crates/morphiq-numerics/src/linalg/tridiagonal/lanes.rs]): [w] independent
    right-hand-side columns run the scalar recurrence in lockstep, one column per
    lane. The chunk succeeds exactly when every column's scalar solve succeeds,
    and then each lane's output column is the scalar solve's: [lane_solve_some].
    When a lane's value is not finite the chunk fails; that is a column whose
    scalar solve fails: [lane_solve_none]. Every refusal of the forward and
    backward substitution is [TdRange]. The cascade of widths and the scalar
    finish for the remaining columns run the same recurrence per column, so the
    batch succeeds exactly when every column does. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 Encodings RoundingTest LaneModel.
Require Import Exp2 LnEntry Ln1pLemmas IntervalOps TridiagonalOps.
Import ListNotations.
Open Scope R_scope.

(** * The largest finite number *)

Definition tfmax : f64 := b64_of_bits 9218868437227405311.

Lemma tfmax_val : finite tfmax /\ B tfmax = IZR (2 ^ 53 - 1) * bpow radix2 971.
Proof.
  pose proof (join_val (2 ^ 52 - 1) 2046 ltac:(split; [ | lia]; lia) ltac:(lia)) as [F V].
  assert (E : (join_bits 52 11 false (2 ^ 52 - 1) 2046 = 9218868437227405311)%Z)
    by (rewrite join_eq; reflexivity).
  rewrite E in F, V. unfold tfmax. split; [exact F | ].
  rewrite V. replace (2 ^ 52 - 1 + 2 ^ 52)%Z with (2 ^ 53 - 1)%Z by lia.
  replace (2046 - 1075)%Z with 971%Z by reflexivity. reflexivity.
Qed.

Lemma tfmax_succ : B tfmax + bpow radix2 971 = bpow radix2 1024.
Proof.
  destruct tfmax_val as [_ V]. rewrite V.
  replace (bpow radix2 1024) with (bpow radix2 53 * bpow radix2 971) by (rewrite <- bpow_plus; reflexivity).
  assert (P53 : bpow radix2 53 = IZR (2 ^ 53)) by (bpow_num; reflexivity).
  rewrite P53. rewrite minus_IZR. ring.
Qed.

Lemma finite_le_max v : finite v -> Rabs (B v) <= B tfmax.
Proof.
  intros Fv. destruct (Rle_or_lt (Rabs (B v)) (B tfmax)) as [H | H]; [exact H | exfalso].
  destruct tfmax_val as [Ft Vt].
  assert (M0 : 0 <= B tfmax) by (rewrite Vt; apply Rmult_le_pos; [apply IZR_le; lia | apply bpow_ge_0]).
  assert (Fa : generic_format radix2 (FLT_exp (-1074) 53) (Rabs (B v))) by (apply generic_format_abs; apply B_fmt).
  assert (Fm : generic_format radix2 (FLT_exp (-1074) 53) (B tfmax)) by apply B_fmt.
  pose proof (succ_le_lt radix2 (FLT_exp (-1074) 53) (B tfmax) (Rabs (B v)) Fm Fa H) as S.
  rewrite (succ_eq_pos radix2 (FLT_exp (-1074) 53) (B tfmax) M0) in S.
  assert (Mg : mag radix2 (B tfmax) = 1024%Z :> Z).
  { apply mag_unique_pos. replace (1024 - 1)%Z with 1023%Z by reflexivity. split.
    - pose proof tfmax_succ as TS.
      assert (P : bpow radix2 1024 = 2 * bpow radix2 1023)
        by (replace 1024%Z with (1023 + 1)%Z by reflexivity; rewrite bpow_plus; change (bpow radix2 1) with 2; ring).
      pose proof (bpow_le radix2 971 1023 ltac:(lia)) as Le. lra.
    - rewrite <- tfmax_succ. pose proof (bpow_gt_0 radix2 971). lra. }
  assert (Pm : 0 < B tfmax) by (rewrite Vt; apply Rmult_lt_0_compat; [apply IZR_lt; lia | apply bpow_gt_0]).
  rewrite ulp_neq_0 in S by (apply Rgt_not_eq; lra). unfold cexp in S. rewrite Mg in S. unfold FLT_exp in S.
  replace (Z.max (1024 - 53) (-1074)) with 971%Z in S by reflexivity.
  rewrite tfmax_succ in S.
  pose proof (abs_B2R_lt_emax 53 1024 v) as L. lra.
Qed.

(** * The lane test *)

(** [store]'s test: [|value| <= f64::MAX] on every lane. *)
Definition vfin (w : nat) (v : vec) : bool :=
  forallb (fun j => fle (b64_abs (v j)) tfmax) (seq 0 w).

Lemma fle_max_fin x : finite x -> fle (b64_abs x) tfmax = true.
Proof.
  intros Fx. destruct tfmax_val as [Ft Vt].
  assert (FA : finite (b64_abs x)) by (unfold b64_abs; rewrite is_finite_Babs; exact Fx).
  unfold fle, fcmp64. rewrite (Bcompare_correct 53 1024 _ _ FA Ft). rewrite B_abs.
  pose proof (finite_le_max x Fx) as L.
  destruct (Rcompare_spec (Rabs (B x)) (B tfmax)) as [L1 | E | G]; try reflexivity. lra.
Qed.

Lemma fle_max_nonfin x : finb x = false -> fle (b64_abs x) tfmax = false.
Proof.
  intros H. destruct tfmax_val as [Ft _]. unfold fle, fcmp64.
  destruct x as [s | s | s pl Hpl | s mx ex Hx]; try discriminate H.
  - assert (E : b64_abs (B754_infinity 53 1024 s) = B754_infinity 53 1024 false) by reflexivity.
    rewrite E. destruct tfmax; try discriminate Ft; reflexivity.
  - destruct tfmax; reflexivity.
Qed.

Lemma fle_max_finb x : fle (b64_abs x) tfmax = finb x.
Proof.
  destruct (finb x) eqn:E; [apply fle_max_fin; exact E | apply fle_max_nonfin; exact E].
Qed.

Lemma vfin_iff w v : vfin w v = true <-> forall j, (j < w)%nat -> finb (v j) = true.
Proof.
  unfold vfin. rewrite forallb_forall. split.
  - intros H j Hj. rewrite <- fle_max_finb. apply H. apply in_seq. lia.
  - intros H j Hj. apply in_seq in Hj. rewrite fle_max_finb. apply H. lia.
Qed.

Lemma forallb_witness {A} (f : A -> bool) l : forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  induction l as [ | a l IH]; cbn; [discriminate | ].
  destruct (f a) eqn:E; cbn.
  - intros H. destruct (IH H) as [x [Hx Fx]]. exists x. split; [right; exact Hx | exact Fx].
  - intros _. exists a. split; [left; reflexivity | exact E].
Qed.

Lemma vfin_false w v : vfin w v = false -> exists j, (j < w)%nat /\ finb (v j) = false.
Proof.
  intros H. unfold vfin in H. destruct (forallb_witness _ _ H) as [j [Hj Fj]].
  apply in_seq in Hj. exists j. split; [lia | ]. rewrite <- fle_max_finb. exact Fj.
Qed.

(** * The lane recurrences *)

Definition col (R : list vec) (j : nat) : list f64 := map (fun r => r j) R.

Fixpoint lf_rows (w : nat) (rs : list vec) (ps ls : list f64) (prev : vec) : option (list vec) :=
  match rs, ps, ls with
  | r :: rs', p :: ps', l :: ls' =>
      let y : vec := fun j => fdiv (fsub (r j) (fmul l (prev j))) p in
      if vfin w y then
        match lf_rows w rs' ps' ls' y with Some ys => Some (y :: ys) | None => None end
      else None
  | _, _, _ => Some []
  end.

Definition lf_forward (w : nat) (lower : list f64) (rs : list vec) (ps : list f64) : option (list vec) :=
  match rs, ps with
  | r :: rs', p :: ps' =>
      let y : vec := fun j => fdiv (r j) p in
      if vfin w y then
        match lf_rows w rs' ps' lower y with Some ys => Some (y :: ys) | None => None end
      else None
  | _, _ => Some []
  end.

Fixpoint lf_backward (w : nat) (ys : list vec) (cs : list f64) : option (list vec) :=
  match ys, cs with
  | y :: ((_ :: _) as ys'), c :: cs' =>
      match lf_backward w ys' cs' with
      | None => None
      | Some xs =>
          let x : vec := fun j => fsub (y j) (fmul c (hd (fun _ => zero) xs j)) in
          if vfin w x then Some (x :: xs) else None
      end
  | _, _ => Some ys
  end.

Definition lane_solve (w : nat) (lower pivots upper : list f64) (R : list vec) : option (list vec) :=
  match lf_forward w lower R pivots with None => None | Some ys => lf_backward w ys upper end.

Definition scal_solve (lower pivots upper rhs : list f64) : res (list f64) :=
  let? ys := forward lower rhs pivots in backward ys upper.

(** * The recurrences are the scalar ones, lane by lane *)

Lemma lf_rows_some w rs ps ls prev Y : lf_rows w rs ps ls prev = Some Y ->
  forall j, (j < w)%nat -> forward_rows (col rs j) ps ls (prev j) = inr (col Y j).
Proof.
  revert ps ls prev Y. induction rs as [ | r rs IH]; intros ps ls prev Y H j Hj.
  - cbn in H. destruct ps, ls; inversion H; reflexivity.
  - destruct ps as [ | p ps]; [cbn in H; inversion H; reflexivity | ].
    destruct ls as [ | l ls]; [cbn in H; inversion H; reflexivity | ].
    cbn [lf_rows] in H. destruct (vfin w _) eqn:Fv; [ | discriminate].
    destruct (lf_rows w rs ps ls _) as [ys | ] eqn:Rec; [ | discriminate]. inversion H; subst Y.
    pose proof (proj1 (vfin_iff _ _) Fv j Hj) as Fj. cbn in Fj.
    cbn [col map forward_rows]. unfold forward_step. cbv beta in Fj |- *.
    rewrite Fj. cbn [negb andb]. cbv iota beta.
    pose proof (IH _ _ _ _ Rec j Hj) as IHj. cbv beta in IHj. unfold col in IHj. rewrite IHj. reflexivity.
Qed.

Lemma lf_rows_none w rs ps ls prev : lf_rows w rs ps ls prev = None ->
  exists j, (j < w)%nat /\ forward_rows (col rs j) ps ls (prev j) = inl TdRange.
Proof.
  revert ps ls prev. induction rs as [ | r rs IH]; intros ps ls prev H.
  - cbn in H. destruct ps, ls; discriminate.
  - destruct ps as [ | p ps]; [cbn in H; discriminate | ].
    destruct ls as [ | l ls]; [cbn in H; discriminate | ].
    cbn [lf_rows] in H. destruct (vfin w _) eqn:Fv.
    + destruct (lf_rows w rs ps ls _) as [ys | ] eqn:Rec; [discriminate | ].
      destruct (IH _ _ _ Rec) as [j [Hj E]]. exists j. split; [exact Hj | ].
      pose proof (proj1 (vfin_iff _ _) Fv j Hj) as Fj. cbn in Fj.
      cbn [col map forward_rows]. unfold forward_step. cbv beta in Fj |- *.
      rewrite Fj. cbn [negb]. cbv iota beta. cbv beta in E. unfold col in E. rewrite E. reflexivity.
    + destruct (vfin_false _ _ Fv) as [j [Hj Fj]]. exists j. split; [exact Hj | ].
      cbn [col map forward_rows]. unfold forward_step. cbv beta in Fj |- *.
      rewrite Fj. reflexivity.
Qed.

Lemma lf_forward_some w lower rs ps Y : lf_forward w lower rs ps = Some Y ->
  forall j, (j < w)%nat -> forward lower (col rs j) ps = inr (col Y j).
Proof.
  intros H j Hj. destruct rs as [ | r rs]; [cbn in H; destruct ps; inversion H; reflexivity | ].
  destruct ps as [ | p ps]; [cbn in H; inversion H; reflexivity | ].
  cbn [lf_forward] in H. destruct (vfin w _) eqn:Fv; [ | discriminate].
  destruct (lf_rows w rs ps lower _) as [ys | ] eqn:Rec; [ | discriminate]. inversion H; subst Y.
  pose proof (proj1 (vfin_iff _ _) Fv j Hj) as Fj. cbv beta in Fj.
  pose proof (lf_rows_some _ _ _ _ _ _ Rec j Hj) as R. cbv beta in R. unfold col in R |- *.
  cbn [map forward]. rewrite Fj. cbn [negb]. cbv iota. rewrite R. reflexivity.
Qed.

Lemma lf_forward_none w lower rs ps : lf_forward w lower rs ps = None ->
  exists j, (j < w)%nat /\ forward lower (col rs j) ps = inl TdRange.
Proof.
  intros H. destruct rs as [ | r rs]; [cbn in H; destruct ps; discriminate | ].
  destruct ps as [ | p ps]; [cbn in H; discriminate | ].
  cbn [lf_forward] in H. destruct (vfin w _) eqn:Fv.
  - destruct (lf_rows w rs ps lower _) as [ys | ] eqn:Rec; [discriminate | ].
    destruct (lf_rows_none _ _ _ _ _ Rec) as [j [Hj E]]. exists j. split; [exact Hj | ].
    pose proof (proj1 (vfin_iff _ _) Fv j Hj) as Fj. cbv beta in Fj, E. unfold col in E |- *.
    cbn [map forward]. rewrite Fj. cbn [negb]. cbv iota. rewrite E. reflexivity.
  - destruct (vfin_false _ _ Fv) as [j [Hj Fj]]. exists j. split; [exact Hj | ].
    cbv beta in Fj. unfold col. cbn [map forward]. rewrite Fj. reflexivity.
Qed.

Lemma lf_backward_step w y y' ys c cs : lf_backward w (y :: y' :: ys) (c :: cs) =
  match lf_backward w (y' :: ys) cs with
  | None => None
  | Some xs => if vfin w (fun j => fsub (y j) (fmul c (hd (fun _ => zero) xs j))) then
      Some ((fun j => fsub (y j) (fmul c (hd (fun _ => zero) xs j))) :: xs) else None
  end.
Proof. reflexivity. Qed.

Lemma backward_step a a' ys c cs : backward (a :: a' :: ys) (c :: cs) =
  let? xs := backward (a' :: ys) cs in
  let x := fsub a (fmul c (hd zero xs)) in
  if negb (finb x) then inl TdRange else inr (x :: xs).
Proof. reflexivity. Qed.

Lemma hd_col xs j : hd zero (col xs j) = hd (fun _ => zero) xs j.
Proof. destruct xs; reflexivity. Qed.

Lemma lf_backward_some w ys cs X : lf_backward w ys cs = Some X ->
  forall j, (j < w)%nat -> backward (col ys j) cs = inr (col X j).
Proof.
  revert cs X. induction ys as [ | y ys IH]; intros cs X H j Hj.
  - cbn in H. inversion H; subst. destruct cs; reflexivity.
  - destruct ys as [ | y' ys'].
    + cbn in H. destruct cs; inversion H; reflexivity.
    + destruct cs as [ | c cs]; [cbn in H; inversion H; reflexivity | ].
      rewrite lf_backward_step in H. destruct (lf_backward w (y' :: ys') cs) as [xs | ] eqn:Rec; [ | discriminate].
      cbv zeta in H. destruct (vfin w _) eqn:Fv; [ | discriminate]. inversion H; subst X.
      pose proof (proj1 (vfin_iff _ _) Fv j Hj) as Fj. cbv beta in Fj.
      pose proof (IH _ _ Rec j Hj) as R.
      unfold col. unfold col in R. cbn [map] in R |- *. rewrite backward_step. rewrite R.
      cbv [bind]. cbv beta iota zeta.
      change (map (fun r : nat -> f64 => r j) xs) with (col xs j). rewrite hd_col. rewrite Fj.
      cbn [negb]. cbv iota. reflexivity.
Qed.

Lemma lf_backward_none w ys cs : lf_backward w ys cs = None ->
  exists j, (j < w)%nat /\ backward (col ys j) cs = inl TdRange.
Proof.
  revert cs. induction ys as [ | y ys IH]; intros cs H.
  - cbn in H. discriminate.
  - destruct ys as [ | y' ys'].
    + cbn in H. destruct cs; discriminate.
    + destruct cs as [ | c cs]; [cbn in H; discriminate | ].
      rewrite lf_backward_step in H. destruct (lf_backward w (y' :: ys') cs) as [xs | ] eqn:Rec.
      * cbv zeta in H. destruct (vfin w _) eqn:Fv; [discriminate | ].
        destruct (vfin_false _ _ Fv) as [j [Hj Fj]]. exists j. split; [exact Hj | ].
        pose proof (lf_backward_some _ _ _ _ Rec j Hj) as R. cbv beta in Fj.
        unfold col. unfold col in R. cbn [map] in R |- *. rewrite backward_step. rewrite R.
        cbv [bind]. cbv beta iota zeta.
        change (map (fun r : nat -> f64 => r j) xs) with (col xs j). rewrite hd_col. rewrite Fj.
        cbn [negb]. cbv iota. reflexivity.
      * destruct (IH _ Rec) as [j [Hj E]]. exists j. split; [exact Hj | ].
        unfold col in E |- *. cbn [map] in E |- *. rewrite backward_step. rewrite E. reflexivity.
Qed.

(** * The theorem *)

Theorem lane_solve_some w lower pivots upper R X :
  lane_solve w lower pivots upper R = Some X ->
  forall j, (j < w)%nat -> scal_solve lower pivots upper (col R j) = inr (col X j).
Proof.
  intros H j Hj. unfold lane_solve in H. destruct (lf_forward w lower R pivots) as [ys | ] eqn:F; [ | discriminate].
  unfold scal_solve. rewrite (lf_forward_some _ _ _ _ _ F j Hj). cbv iota.
  exact (lf_backward_some _ _ _ _ H j Hj).
Qed.

Theorem lane_solve_none w lower pivots upper R :
  lane_solve w lower pivots upper R = None ->
  exists j, (j < w)%nat /\ scal_solve lower pivots upper (col R j) = inl TdRange.
Proof.
  intros H. unfold lane_solve in H. destruct (lf_forward w lower R pivots) as [ys | ] eqn:F.
  - destruct (lf_backward_none _ _ _ H) as [j [Hj E]]. exists j. split; [exact Hj | ].
    unfold scal_solve. rewrite (lf_forward_some _ _ _ _ _ F j Hj). cbv iota. exact E.
  - destruct (lf_forward_none _ _ _ _ F) as [j [Hj E]]. exists j. split; [exact Hj | ].
    unfold scal_solve. rewrite E. reflexivity.
Qed.

(** * The batch

    [solve_many_into] takes whole chunks of columns, widest first, and finishes
    with the scalar recurrence.  Under every such choice of widths it refuses
    exactly when some column's scalar solve refuses, and otherwise returns every
    column's scalar solution.  A column is taken as a function of its row. *)

From Binary64 Require LaneDriver.

Definition column (n : nat) (c : nat -> f64) : list f64 := map c (seq 0 n).

Definition solve_column (n : nat) (lower pivots upper : list f64) (c : nat -> f64)
  : option (list f64) :=
  match scal_solve lower pivots upper (column n c) with inr x => Some x | inl _ => None end.

Definition solve_chunk (n : nat) (lower pivots upper : list f64) (w : nat) (x : nat -> nat -> f64)
  : option (nat -> list f64) :=
  match lane_solve w lower pivots upper (map (fun i j => x j i) (seq 0 n)) with
  | Some X => Some (fun j => col X j)
  | None => None
  end.

Lemma col_chunk n (x : nat -> nat -> f64) j : col (map (fun i k => x k i) (seq 0 n)) j = column n (x j).
Proof. unfold col, column. rewrite map_map. reflexivity. Qed.

Theorem tridiagonal_batch_ok n lower pivots upper pad plan columns :
  LaneDriver.drive_opt (solve_column n lower pivots upper) (solve_chunk n lower pivots upper) pad
    plan columns
  = LaneDriver.all (solve_column n lower pivots upper) columns.
Proof.
  apply LaneDriver.drive_opt_ok.
  - intros w x out H j Hj. unfold solve_chunk in H.
    destruct (lane_solve w lower pivots upper _) as [X | ] eqn:E; [ | discriminate].
    injection H as <-. unfold solve_column.
    rewrite <- col_chunk, (lane_solve_some _ _ _ _ _ _ E j Hj). reflexivity.
  - intros w x H. unfold solve_chunk in H.
    destruct (lane_solve w lower pivots upper _) as [X | ] eqn:E; [discriminate | ].
    destruct (lane_solve_none _ _ _ _ _ E) as [j [Hj F]]. exists j. split; [exact Hj | ].
    unfold solve_column. rewrite <- col_chunk, F. reflexivity.
Qed.
