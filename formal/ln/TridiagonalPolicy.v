(** Policy iteration after a refused obstacle sweep
    ([solve_obstacle_policy_into], docs/tridiagonal.md, "Policy iteration").

    Proved here, on the transcription in [TridiagonalOps.v]: a returned vector
    is finite, at or above the obstacle on every row, and meets the
    complementarity conditions on the original matrix within twice the
    published bound ([policy_sound]). That is the sweep's guarantee
    ([TridiagonalObstacle.obstacle_sound] with [sweep_above]), and it rests on
    the check alone: [checked_sound] holds for any finite vector that passes.

    Not proved: that an iterate is ever accepted. Convergence is tested. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits Relative.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings UlpOps RoundingCore.
Require Import Exp2 LnEntry IntervalOps TridiagonalOps TridiagonalProofs TridiagonalObstacle.
Import ListNotations.
Open Scope R_scope.

(** * The check is sound for any finite vector *)

Theorem checked_sound a ps cs rhs obstacle x i : shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps, cs) -> all_finite rhs = true -> all_finite obstacle = true ->
  (forall j, (j < order a)%nat -> finite (at_ x j)) -> (i < order a)%nat ->
  check_row a ps cs rhs obstacle x i = inr tt ->
  - (2 * published a ps cs rhs x i) <= row_residual a rhs x i /\
  (B (at_ x i) <> B (at_ obstacle i) -> row_residual a rhs x i <= 2 * published a ps cs rhs x i).
Proof.
  intros Sh Fm Fa Fr Fg Fx Hi Row.
  destruct (row_check a ps cs rhs obstacle x i Sh Fm Fa Fr Hi Fx) as [E | R]; [congruence |].
  destruct R as [res [ro [bd [al [Fres [Fro [Fbd [E [[P0 P1] [Sl [Su _]]]]]]]]]]].
  rewrite Row in E. symmetry in E.
  assert (Fo : forall y, finite y -> finite (b64_opp y) /\ B (b64_opp y) = - B y).
  { intros y Fy. unfold b64_opp. rewrite is_finite_Bopp, B2R_Bopp. split; [exact Fy | reflexivity]. }
  destruct (Fo ro Fro) as [Fro' Vro]. destruct (Fo bd Fbd) as [Fbd' Vbd].
  assert (Contact : B (at_ x i) <> B (at_ obstacle i) -> lf_eq (at_ x i) (at_ obstacle i) = false).
  { intros N. destruct (lf_eq (at_ x i) (at_ obstacle i)) eqn:C; [| reflexivity].
    apply lf_eq_ok in C; [contradiction | apply Fx; exact Hi | apply at_finite; exact Fg]. }
  assert (Ff : forall y z, finite y -> finite z -> flt y z = false -> B z <= B y).
  { intros y z Fy Fz N. destruct (Rle_or_lt (B z) (B y)) as [L | L]; [exact L |].
    apply (flt_value y z Fy Fz) in L. congruence. }
  destruct (flt res (b64_opp ro) || negb (lf_eq (at_ x i) (at_ obstacle i)) && flt ro res) eqn:First.
  - destruct (flt res (b64_opp bd) || negb (lf_eq (at_ x i) (at_ obstacle i)) && flt bd res) eqn:Second;
      [discriminate |].
    apply orb_false_iff in Second. destruct Second as [S1 S2].
    pose proof (Ff _ _ Fres Fbd' S1) as L. rewrite Vbd in L.
    split; [exact (Sl L) |]. intros N. rewrite (Contact N) in S2. cbn [negb andb] in S2.
    exact (Su (Ff _ _ Fbd Fres S2)).
  - apply orb_false_iff in First. destruct First as [S1 S2].
    pose proof (Ff _ _ Fres Fro' S1) as L. rewrite Vro in L.
    split; [apply Sl; lra |]. intros N. rewrite (Contact N) in S2. cbn [negb andb] in S2.
    pose proof (Ff _ _ Fro Fres S2) as L2. apply Su. lra.
Qed.

(** * A solve returns finite values *)

Lemma forward_rows_finite : forall rs ps ls previous ys,
  forward_rows rs ps ls previous = inr ys -> Forall (fun y => finite y) ys.
Proof.
  induction rs as [| r rs IH]; intros ps ls previous ys H; cbn [forward_rows] in H.
  - injection H as <-. constructor.
  - destruct ps as [| p ps]; [injection H as <-; constructor |].
    destruct ls as [| l ls]; [injection H as <-; constructor |].
    destruct (finb (forward_step r l previous p)) eqn:F; cbn [negb] in H; [| discriminate].
    destruct (forward_rows rs ps ls (forward_step r l previous p)) as [e | ys'] eqn:R;
      cbn [bind] in H; [discriminate |].
    injection H as <-. constructor; [exact F | exact (IH _ _ _ _ R)].
Qed.

Lemma forward_finite lower rhs ps ys : forward lower rhs ps = inr ys -> Forall (fun y => finite y) ys.
Proof.
  unfold forward. destruct rhs as [| r rs]; [intros H; injection H as <-; constructor |].
  destruct ps as [| p ps]; [intros H; injection H as <-; constructor |].
  destruct (finb (fdiv r p)) eqn:F; cbn [negb]; [| discriminate].
  destruct (forward_rows rs ps lower (fdiv r p)) as [e | ys'] eqn:R; cbn [bind]; [discriminate |].
  intros H. injection H as <-. constructor; [exact F | exact (forward_rows_finite _ _ _ _ _ R)].
Qed.

Lemma backward_cons y y' ys c cs : backward (y :: y' :: ys) (c :: cs) =
  (let? xs := backward (y' :: ys) cs in
   if negb (finb (fsub y (fmul c (hd zero xs)))) then inl TdRange
   else inr (fsub y (fmul c (hd zero xs)) :: xs)).
Proof. reflexivity. Qed.

Lemma backward_finite : forall ys cs xs, Forall (fun y => finite y) ys ->
  backward ys cs = inr xs -> Forall (fun y => finite y) xs.
Proof.
  induction ys as [| y ys IH]; intros cs xs Fy H.
  - cbn [backward] in H. injection H as <-. constructor.
  - destruct ys as [| y' ys']; [destruct cs; cbn [backward] in H; injection H as <-; exact Fy |].
    destruct cs as [| c cs]; [cbn [backward] in H; injection H as <-; exact Fy |].
    rewrite backward_cons in H.
    match type of H with bind ?t _ = _ => destruct t as [e | xs'] eqn:R end;
      try rewrite R in H; cbn [bind] in H; [discriminate |].
    destruct (finb (fsub y (fmul c (hd zero xs')))) eqn:F; cbn [negb] in H; [| discriminate].
    injection H as <-. constructor; [exact F |].
    apply (IH cs xs'); [inversion Fy; assumption | exact R].
Qed.

Lemma solve_finite a ps cs rhs x : solve a ps cs rhs = inr x -> forall j, finite (at_ x j).
Proof.
  unfold solve. destruct (negb (Nat.eqb (length rhs) (order a))); [discriminate |].
  destruct (negb (all_finite rhs)); [discriminate |].
  destruct (forward (m_lower a) rhs ps) as [e | ys] eqn:Fw; cbn [bind]; [discriminate |].
  intros Bw j. pose proof (backward_finite _ _ _ (forward_finite _ _ _ _ Fw) Bw) as Fx.
  unfold at_. destruct (nth_in_or_default j x zero) as [I | ->]; [| exact (proj1 B_zero)].
  exact (proj1 (Forall_forall _ _) Fx _ I).
Qed.

Lemma policy_solve_finite a flags rhs obstacle x :
  policy_solve a flags rhs obstacle = inr x -> forall j, finite (at_ x j).
Proof.
  unfold policy_solve. destruct (pinned a flags rhs obstacle) as [a' rhs'].
  destruct (factor a') as [e | [ps cs]]; [discriminate |].
  destruct (solve a' ps cs rhs') as [e | x'] eqn:So; [discriminate |].
  intros H. injection H as <-. exact (solve_finite _ _ _ _ _ So).
Qed.

(** * Policy iteration *)

Definition sound (a : matrix) (ps cs rhs obstacle x : list f64) : Prop :=
  forall i, (i < order a)%nat ->
  finite (at_ x i) /\ B (at_ obstacle i) <= B (at_ x i) /\
  - (2 * published a ps cs rhs x i) <= row_residual a rhs x i /\
  (B (at_ x i) <> B (at_ obstacle i) -> row_residual a rhs x i <= 2 * published a ps cs rhs x i).

Lemma policy_loop_sound a ps cs rhs obstacle : shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps, cs) -> all_finite rhs = true -> all_finite obstacle = true ->
  forall fuel count refused flags released x k,
  policy_loop fuel count refused a ps cs rhs obstacle flags released = inr (x, k) ->
  sound a ps cs rhs obstacle x.
Proof.
  intros Sh Fm Fa Fr Fg. induction fuel as [| fuel IH]; intros count refused flags released x k H; [discriminate |].
  cbn [policy_loop] in H.
  destruct (policy_solve a flags rhs obstacle) as [e | y] eqn:Ps; cbn [bind] in H; [discriminate |].
  assert (Next : forall row,
    (let? takes := collect (next_flag a ps cs rhs obstacle y) (seq 0 (order a)) in
     let next := next_policy takes flags released (order a) in
     if same_flags next flags then inl (TdNotComplementary row)
     else policy_loop fuel (S count) row a ps cs rhs obstacle next
            (next_releases flags next released (order a))) = inr (x, k) ->
    sound a ps cs rhs obstacle x).
  { intros row N. destruct (collect (next_flag a ps cs rhs obstacle y) (seq 0 (order a))) as [e | takes];
      cbn [bind] in N; [discriminate |]. cbv zeta in N.
    destruct (same_flags _ flags); [discriminate |].
    exact (IH _ _ _ _ _ _ N). }
  destruct (check_rows (check_row a ps cs rhs obstacle y) (seq 0 (order a))) as [e | []] eqn:Ch.
  - destruct e; try discriminate. exact (Next _ H).
  - destruct (first_below y obstacle (order a)) as [row |] eqn:Below; [exact (Next _ H) |].
    injection H as <- <-. intros i Hi.
    pose proof (policy_solve_finite _ _ _ _ _ Ps) as Fy.
    assert (In_ : In i (seq 0 (order a))) by (apply in_seq; lia).
    split; [apply Fy |]. split.
    + pose proof (find_none _ _ Below _ In_) as N. cbn beta in N.
      destruct (Rle_or_lt (B (at_ obstacle i)) (B (at_ y i))) as [L | L]; [exact L |].
      apply (flt_value _ _ (Fy i) (at_finite _ i Fg)) in L. congruence.
    + apply (checked_sound a ps cs rhs obstacle y i Sh Fm Fa Fr Fg (fun j _ => Fy j) Hi).
      exact (check_rows_pass _ _ Ch _ In_).
Qed.

(** A returned vector is finite, at or above the obstacle, and within twice the
    published bound of complementarity on the original matrix: the exact
    solution of the problem with each right-hand side moved by at most [2 tau]. *)
Theorem policy_sound a ps cs rhs obstacle x k : shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps, cs) -> solve_obstacle_policy a ps cs rhs obstacle = inr (x, k) ->
  sound a ps cs rhs obstacle x.
Proof.
  intros Sh Fm Fa H. unfold solve_obstacle_policy in H.
  destruct (solve_obstacle a ps cs rhs obstacle) as [e | [y verdict]] eqn:So; [discriminate |].
  destruct (solve_obstacle_parts _ _ _ _ _ _ _ So) as [_ [_ [Fr [Fg _]]]].
  destruct verdict as [e | []].
  - destruct e; try discriminate.
    exact (policy_loop_sound a ps cs rhs obstacle Sh Fm Fa Fr Fg _ _ _ _ _ _ _ H).
  - injection H as <- <-. intros i Hi.
    destruct (proj2 (sweep_above _ _ _ _ _ _ _ Sh Fa So) i Hi) as [F A].
    split; [exact F |]. split; [exact A |].
    exact (obstacle_sound a ps cs rhs obstacle y Sh Fm Fa So i Hi).
Qed.

(** The sweep's result, bit for bit, where the sweep is admitted. *)
Theorem policy_keeps_sweep a ps cs rhs obstacle x :
  solve_obstacle a ps cs rhs obstacle = inr (x, inr tt) ->
  solve_obstacle_policy a ps cs rhs obstacle = inr (x, O).
Proof. intros So. unfold solve_obstacle_policy. rewrite So. reflexivity. Qed.
