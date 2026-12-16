(** Where policy iteration succeeds ([solve_obstacle_policy_into],
    docs/tridiagonal.md, "Policy iteration"), on the transcription in
    [TridiagonalOps.v].

    [policy_succeeds]: let [a] be a strictly dominant Z-matrix (an M-matrix)
    and [xs] the exact solution of the obstacle problem. Take any [X] and [E]
    with, on every row [j] ([res_bound], [rs], [margin]):

    - [|g_j| <= X] and [|b_j| + res_bound (rs_j) X <= margin_j X], so that
      every policy solve's values are at most [X] ([iterate_bounded]);
    - [res_bound (rs_j) X <= margin_j E], so that a policy solve is at most [E]
      above [xs] ([error_above]).

    If every row of [xs] is clear of degeneracy, either in contact with a
    residual above [(|l_j| + |u_j|) E + res_bound (rs_j) X], or above its
    obstacle by more than [E] and by more than [thresh_j / margin_j], then
    [solve_obstacle_policy_into] returns a vector, unless an intermediate value
    overflows ([Range]). With [TridiagonalPolicy.policy_sound] that vector is
    within [2 tau] of complementarity.

    The argument: the iterate passes the check on every free row
    ([TridiagonalPolicySuccess.policy_free_row]); a pinned row of the solution's
    contact set keeps a positive residual ([contact_held]) and a free one falls
    below its obstacle ([contact_taken]), so from the first solve on the policy
    holds the contact set and never releases a row of it; while it holds more,
    the row where the iterate is lowest relative to [xs] is released
    ([release_exists]); at the contact set the iterate is accepted
    ([accepted_free]); and each change of policy lowers a measure that the
    loop's limit exceeds ([step_lowers], [loop_succeeds]). *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits Relative.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings UlpOps RoundingCore.
From Binary64 Require Tridiagonal.
Require Import Exp2 LnEntry IntervalOps TridiagonalOps TridiagonalProofs TridiagonalObstacle.
Require Import TridiagonalPolicySuccess.
Require TridiagonalPolicy.
Import ListNotations.
Open Scope R_scope.

Local Instance prec_53_policy_domain : Prec_gt_0 53 := eq_refl.

(** * A free row's residual, by the size of the iterate

    The pinned row of [pinned_free_row], with every value of the iterate it
    reads at most [X] in magnitude: the residual of the original row is at most
    [res_bound (|l| + d + |u|) X]. *)
Definition res_bound (rs X : R) : R := 6 * u * rs * X + 40 * h * (1 + rs) * (1 + X).

Section FreeResidual.
Variables lo di up b p' c1' c2' t' s w y1 y2 x1 x2 x3 X : R.
Hypothesis Ht' : t' = rndF (lo * c1').
Hypothesis Hp' : p' = rndF (di - t').
Hypothesis Hc' : Rabs (c2' - up / p') <= u * Rabs c2' + h.
Hypothesis Hs : s = rndF (lo * y1).
Hypothesis Hw : w = rndF (b - s).
Hypothesis Hy : y2 = rndF (w / p').
Hypothesis Slo : lo <= 0.
Hypothesis Sup : up <= 0.
Hypothesis Pp' : 0 < p'.
Hypothesis Sc1' : c1' <= 0.
Hypothesis Sc2' : c2' <= 0.
Hypothesis Dd : 0 <= di.
Hypothesis U1 : unraised y1 c1' x1 x2.
Hypothesis U2 : unraised y2 c2' x2 x3.
Hypothesis A1 : Rabs x1 <= X.
Hypothesis A2 : Rabs x2 <= X.
Hypothesis A3 : Rabs x3 <= X.

Theorem free_residual :
  Rabs (residual lo di up b x1 x2 x3) <= res_bound (Rabs lo + di + Rabs up) X.
Proof.
  assert (Np' : p' <> 0) by lra.
  pose proof (residual_unraised lo di up b p' c1' c2' t' s w y1 y2 x1 x2 x3 Ht' Hp' Hc' Hs Hw Hy Np' U1 U2) as R.
  destruct (pinned_entries lo di up p' c1' c2' t' 1 Ht' Hp' Hc' Slo Sup Pp' Rlt_0_1 Sc1' Sc2') as [E1 E2].
  destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  assert (X0 : 0 <= X) by (pose proof (Rabs_pos x1); lra).
  pose proof (Rabs_pos lo) as Al. pose proof (Rabs_pos up) as Au. pose proof (Rabs_pos c1') as C1.
  pose proof (Rabs_pos c2') as C2.
  set (rs := Rabs lo + di + Rabs up).
  (* the pinned pivot is at most the diagonal, up to rounding *)
  assert (P1 : (1 - u) * p' <= di + 2 * h).
  { pose proof (Rmult_le_pos _ _ Al C1). assert (0 <= u * (Rabs lo * Rabs c1')) by nra. nra. }
  assert (P2 : p' <= 2 * di + 1).
  { assert (u * p' <= / 1000000 * p') by (apply Rmult_le_compat_r; lra). lra. }
  (* the pinned [|L||U||x|] *)
  unfold M, M1, M2 in R. rewrite (Rabs_pos_eq p') in R by lra.
  assert (M0 : Rabs lo * (Rabs x1 + Rabs c1' * Rabs x2) + p' * (Rabs x2 + Rabs c2' * Rabs x3)
              <= (Rabs lo + (Rabs lo * Rabs c1' + p') + p' * Rabs c2') * X).
  { pose proof (Rmult_le_compat_l _ _ _ C1 A2). pose proof (Rmult_le_compat_l _ _ _ C2 A3).
    pose proof (Rmult_le_compat_l _ _ _ Al A1). pose proof (Rmult_le_pos _ _ Al C1).
    pose proof (Rmult_le_pos _ _ (Rlt_le _ _ Pp') C2). nra. }
  set (Mp := Rabs lo * (Rabs x1 + Rabs c1' * Rabs x2) + p' * (Rabs x2 + Rabs c2' * Rabs x3)) in *.
  assert (NM : 0 <= Mp).
  { unfold Mp. pose proof (Rabs_pos x1). pose proof (Rabs_pos x2). pose proof (Rabs_pos x3).
    pose proof (Rmult_le_pos _ _ C1 (Rabs_pos x2)). pose proof (Rmult_le_pos _ _ C2 (Rabs_pos x3)).
    pose proof (Rmult_le_pos _ _ Al (Rabs_pos x1)). nra. }
  (* (1 - u) Mp <= (rs + h (2 + p')) X *)
  assert (M1' : (1 - u) * Mp <= (rs + h * (2 + p')) * X).
  { apply Rle_trans with ((1 - u) * ((Rabs lo + (Rabs lo * Rabs c1' + p') + p' * Rabs c2') * X));
      [apply Rmult_le_compat_l; lra |].
    assert (L : (1 - u) * Rabs lo <= Rabs lo) by nra.
    assert (K : (1 - u) * (Rabs lo + (Rabs lo * Rabs c1' + p') + p' * Rabs c2')
                <= rs + h * (2 + p')).
    { replace ((1 - u) * (Rabs lo + (Rabs lo * Rabs c1' + p') + p' * Rabs c2'))
        with ((1 - u) * Rabs lo + (1 - u) * (Rabs lo * Rabs c1' + p') + (1 - u) * (p' * Rabs c2')) by ring.
      unfold rs. lra. }
    replace ((1 - u) * ((Rabs lo + (Rabs lo * Rabs c1' + p') + p' * Rabs c2') * X))
      with (((1 - u) * (Rabs lo + (Rabs lo * Rabs c1' + p') + p' * Rabs c2')) * X) by ring.
    apply Rmult_le_compat_r; lra. }
  (* the pinned underflow scale *)
  assert (S1 : S_ lo p' x1 x2 x3 <= 6 * (1 + rs) * (1 + X)).
  { unfold S_. rewrite (Rabs_pos_eq p') by lra.
    assert (Q : 0 <= 1 + Rabs lo + p') by lra.
    assert (Q2 : 1 + Rabs x1 + Rabs x2 + Rabs x3 <= 3 * (1 + X)) by lra.
    apply Rle_trans with ((1 + Rabs lo + p') * (3 * (1 + X))); [apply Rmult_le_compat_l; lra |].
    assert (G : 1 + Rabs lo + p' <= 2 * (1 + rs)) by (unfold rs; lra).
    replace (6 * (1 + rs) * (1 + X)) with ((2 * (1 + rs)) * (3 * (1 + X))) by ring.
    apply Rmult_le_compat_r; lra. }
  (* collect *)
  assert (Ua : u * Mp <= 1000003 / 1000000 * (u * (rs * X)) + / 100000 * (h * (1 + rs) * (1 + X))).
  { assert (G : (1 - u) * (u * Mp) <= u * ((rs + h * (2 + p')) * X)).
    { replace ((1 - u) * (u * Mp)) with (u * ((1 - u) * Mp)) by ring. apply Rmult_le_compat_l; lra. }
    assert (Q : u * (u * Mp) <= / 1000000 * (u * Mp)) by (apply Rmult_le_compat_r; [apply Rmult_le_pos |]; lra).
    assert (Hx : h * (2 + p') * X <= h * (3 * (1 + rs)) * (1 + X)).
    { assert (2 + p' <= 3 * (1 + rs)) by (unfold rs; lra).
      apply Rmult_le_compat; [apply Rmult_le_pos; lra | lra | apply Rmult_le_compat_l; lra | lra]. }
    assert (Q3 : u * (h * (2 + p') * X) <= / 1000000 * (h * (2 + p') * X))
      by (apply Rmult_le_compat_r; [apply Rmult_le_pos; [apply Rmult_le_pos |] |]; lra).
    assert (0 <= rs) by (unfold rs; lra).
    assert (0 <= u * (rs * X)) by (apply Rmult_le_pos; [| apply Rmult_le_pos]; lra).
    replace (u * ((rs + h * (2 + p')) * X)) with (u * (rs * X) + u * (h * (2 + p') * X)) in G by ring.
    nra. }
  assert (Hs1 : h * S_ lo p' x1 x2 x3 <= 6 * (h * (1 + rs) * (1 + X))).
  { replace (6 * (h * (1 + rs) * (1 + X))) with (h * (6 * (1 + rs) * (1 + X))) by ring.
    apply Rmult_le_compat_l; lra. }
  unfold res_bound. fold rs.
  assert (0 <= rs) by (unfold rs; lra).
  assert (0 <= h * (1 + rs) * (1 + X)) by (apply Rmult_le_pos; [apply Rmult_le_pos |]; lra).
  assert (E6 : 6 * u * rs * X = 6 * (u * (rs * X))) by ring. rewrite E6.
  assert (E40 : 40 * h * (1 + rs) * (1 + X) = 40 * (h * (1 + rs) * (1 + X))) by ring. rewrite E40.
  assert (0 <= u * (rs * X)) by (apply Rmult_le_pos; [| apply Rmult_le_pos]; lra).
  lra.
Qed.

End FreeResidual.

(** * Discrete maximum and minimum principles *)

(** Row [i]'s dominance margin, [d - |l| - |u|] on a Z-matrix. *)
Definition margin (a : matrix) (i : nat) : R := dR a i + lR a i + uR a i.

(** Some row attains the largest value of [e] over the rows. *)
Lemma finite_max (e : nat -> R) n :
  (0 < n)%nat -> exists k, (k < n)%nat /\ forall i, (i < n)%nat -> e i <= e k.
Proof.
  induction n as [| n IH]; intros N; [lia |].
  destruct n as [| n].
  - exists 0%nat. split; [lia |]. intros i I. assert (i = 0)%nat by lia. subst. lra.
  - destruct (IH ltac:(lia)) as [k [K H]].
    destruct (Rle_dec (e (S n)) (e k)) as [LE | GT].
    + exists k. split; [lia |]. intros i I.
      destruct (Nat.eq_dec i (S n)); [subst; exact LE | apply H; lia].
    + exists (S n). split; [lia |]. intros i I.
      destruct (Nat.eq_dec i (S n)); [subst; lra |].
      specialize (H i ltac:(lia)). lra.
Qed.

Lemma upper_last a : shaped a = true -> (0 < order a)%nat -> uR a (order a - 1) = 0.
Proof.
  intros Sh N. unfold uR, at_. unfold shaped in Sh. apply andb_prop in Sh. destruct Sh as [_ Lu].
  apply Nat.eqb_eq in Lu. rewrite nth_overflow by lia. exact (proj2 B_zero).
Qed.

Lemma lower_first a : lR a 0 = 0.
Proof. unfold lR, left_of. exact (proj2 B_zero). Qed.

(** At a row where [e] is largest, [(A e)_k >= margin_k e_k]; at a row where it
    is smallest, [(A e)_k <= margin_k e_k]. *)
Lemma at_max a (e : nat -> R) k : shaped a = true -> (forall j, (j < order a)%nat -> z_row a j) ->
  (k < order a)%nat -> (forall i, (i < order a)%nat -> e i <= e k) -> margin a k * e k <= apply a e k.
Proof.
  intros Sh Z K Mx. destruct (Z k K) as [Zl [Zu _]]. unfold apply, margin.
  assert (L : lR a k * e k <= lR a k * e (k - 1)%nat).
  { destruct k as [| k']; [rewrite lower_first; lra |].
    apply Rmult_le_compat_neg_l; [exact Zl | apply Mx; lia]. }
  assert (U : uR a k * e k <= uR a k * e (S k)).
  { destruct (Nat.lt_ge_cases (S k) (order a)) as [Lt | Ge].
    - apply Rmult_le_compat_neg_l; [exact Zu | apply Mx; exact Lt].
    - replace k with (order a - 1)%nat by lia. rewrite upper_last by (exact Sh || lia). lra. }
  lra.
Qed.

Lemma at_min a (e : nat -> R) k : shaped a = true -> (forall j, (j < order a)%nat -> z_row a j) ->
  (k < order a)%nat -> (forall i, (i < order a)%nat -> e k <= e i) -> apply a e k <= margin a k * e k.
Proof.
  intros Sh Z K Mn.
  pose proof (at_max a (fun i => - e i) k Sh Z K ltac:(intros i I; specialize (Mn i I); lra)) as H.
  unfold apply in *. lra.
Qed.

(** * One policy solve on the transcription *)

Definition rs (a : matrix) (i : nat) : R := Rabs (lR a i) + dR a i + Rabs (uR a i).

Lemma up_of_uR a i : shaped a = true -> (i < order a)%nat -> B (up_of a i) = uR a i.
Proof.
  intros Sh Hi. unfold up_of, uR. destruct (Nat.ltb (i + 1) (order a)) eqn:L; [reflexivity |].
  apply Nat.ltb_ge in L. unfold at_. unfold shaped in Sh. apply andb_prop in Sh. destruct Sh as [_ Lu].
  apply Nat.eqb_eq in Lu. rewrite nth_overflow by lia. reflexivity.
Qed.

Lemma candidate_at a x i : (i < order a)%nat -> candidate a x i = B (at_ x i).
Proof. intros Hi. unfold candidate. replace (Nat.ltb i (order a)) with true by (symmetry; apply Nat.ltb_lt; exact Hi). reflexivity. Qed.

Lemma apply_minus a (z w : nat -> R) i : apply a (fun j => z j - w j) i = apply a z i - apply a w i.
Proof. unfold apply. ring. Qed.

Local Opaque kfive keps keight keta kone fadd fsub fmul fdiv.

(** A row the policy pins takes its obstacle's value. *)
Lemma pinned_value a flags rhs obstacle x i : shaped a = true -> finite_matrix a = true ->
  all_finite rhs = true -> all_finite obstacle = true ->
  policy_solve a flags rhs obstacle = inr x -> (i < order a)%nat -> nth i flags false = true ->
  B (at_ x i) = B (at_ obstacle i).
Proof.
  intros Sh Fm Fr Fg Ps Hi Pin.
  pose proof (TridiagonalPolicy.policy_solve_finite _ _ _ _ _ Ps) as Fx.
  unfold policy_solve in Ps. destruct (pinned a flags rhs obstacle) as [a' rhs'] eqn:Pn.
  destruct (factor a') as [e | [ps' cs']] eqn:Fa'; [discriminate |].
  destruct (solve a' ps' cs' rhs') as [e | x'] eqn:So; [discriminate |]. injection Ps as ->.
  destruct (pinned_parts a flags rhs obstacle a' rhs' Sh Fm Fr Fg Pn) as [Sh' [Fm' [On [Lr' [Fr' Ent]]]]].
  unfold solve in So. rewrite Lr', On, Nat.eqb_refl, Fr' in So. cbn [negb] in So.
  destruct (forward (m_lower a') rhs' ps') as [e | ys] eqn:Fw; cbn [bind] in So; [discriminate |].
  destruct (factor_ok a' ps' cs' Sh' Fa') as [Lp' [Lc' K]]. rewrite On in Lp', Lc'.
  destruct B_zero as [Fz Vz]. destruct kone_ok as [_ V1].
  assert (R0 : rndF 0 = 0) by (apply round_0; apply valid_rnd_N).
  assert (Same : forall y, rndF (B y) = B y) by (intros y; apply round_generic; [apply valid_rnd_N | apply B_fmt]).
  assert (Hi' : (i < order a')%nat) by (rewrite On; exact Hi).
  destruct (Ent i Hi) as [Ed [El [Eu Er]]]. rewrite Pin in Ed, El, Eu, Er.
  destruct (row_factored a' ps' cs' i Sh' Fm' Fa' Hi') as [Fp' [Np' [_ [_ [Hp' _]]]]].
  assert (P1 : B (at_ ps' i) = 1).
  { rewrite Hp', Ed, V1. change (lo_of a' i) with (left_of a' i). rewrite El, Vz, Rmult_0_l, R0, Rminus_0_r.
    rewrite <- V1. apply Same. }
  assert (Lr0 : length rhs' = order a') by (rewrite On; exact Lr').
  assert (Lp0 : length ps' = order a') by (rewrite On; exact Lp').
  destruct (row_forward a' ps' rhs' ys i Sh' Lr0 Lp0 Fw Hi' Fp' Np') as [Ly Hy].
  rewrite On in Ly.
  assert (Y : B (at_ ys i) = B (at_ obstacle i)).
  { rewrite Hy, P1, Er. change (lo_of a' i) with (left_of a' i). rewrite El, Vz, Rmult_0_l, R0, Rminus_0_r.
    rewrite Same. unfold Rdiv. rewrite Rinv_1, Rmult_1_r. apply Same. }
  destruct (backward_rows ys cs' x ltac:(intros E'; rewrite E' in Ly; cbn in Ly; lia) ltac:(lia) So) as [Lx Rows].
  rewrite Ly in Rows.
  pose proof (row_back a' ys cs' x i ltac:(rewrite On; exact Ly) ltac:(rewrite On; exact Lc') Hi' (Rows i Hi) (Fx i)) as Bk.
  assert (C0 : B (c_of a' cs' i) = 0).
  { unfold c_of. destruct (Nat.ltb (i + 1) (order a')) eqn:L; [| exact Vz].
    apply Nat.ltb_lt in L. destruct (K i Hi') as [_ [_ [_ C]]]. destruct (C L) as [Ec Fc].
    rewrite Ec in Fc |- *. unfold normalized_step in *. destruct (V_div _ _ Fc Fp' Np') as [_ V].
    rewrite V, P1, Eu, Vz. unfold Rdiv. rewrite Rmult_0_l. exact R0. }
  rewrite Bk, C0, Rmult_0_l, R0, Rminus_0_r, Same. exact Y.
Qed.

(** A free row's residual on the original matrix, by the size of the iterate. *)
Lemma free_row_residual a flags rhs obstacle x i X : shaped a = true -> finite_matrix a = true ->
  all_finite rhs = true -> all_finite obstacle = true ->
  (forall j, (j < order a)%nat -> z_row a j) ->
  policy_solve a flags rhs obstacle = inr x -> (i < order a)%nat -> nth i flags false = false ->
  (forall j, (j < order a)%nat -> Rabs (B (at_ x j)) <= X) ->
  Rabs (row_residual a rhs x i) <= res_bound (rs a i) X.
Proof.
  intros Sh Fm Fr Fg Z Ps Hi Free Bx.
  destruct (pinned_free_row a flags rhs obstacle x i Sh Fm Fr Fg Z Ps Hi Free)
    as [p' [c1' [c2' [y1 [y2 [Hp' [Hc' [Hy [Pp' [Sc1' [Sc2' [U1 U2]]]]]]]]]]]].
  destruct B_zero as [_ Vz].
  assert (X0 : 0 <= X) by (pose proof (Bx i Hi); pose proof (Rabs_pos (B (at_ x i))); lra).
  destruct (Z i Hi) as [Zl [Zu Zd]].
  rewrite (row_residual_ok a rhs x i Sh Hi).
  unfold rs. rewrite <- (up_of_uR a i Sh Hi). change (lR a i) with (B (lo_of a i)). unfold dR.
  apply (free_residual _ _ _ _ p' c1' c2' _ _ _ y1 y2 _ _ _ X eq_refl Hp' Hc' eq_refl eq_refl Hy);
    try assumption.
  - rewrite up_of_uR by assumption. exact Zu.
  - unfold dR in Zd. pose proof (Rabs_pos (lR a i)). pose proof (Rabs_pos (uR a i)). lra.
  - unfold prev_of. destruct i as [| k]; [rewrite Vz, Rabs_R0; exact X0 | apply Bx; lia].
  - apply Bx; exact Hi.
  - unfold next_of. destruct (Nat.ltb (i + 1) (order a)) eqn:L; [apply Bx; apply Nat.ltb_lt in L; lia |].
    rewrite Vz, Rabs_R0. exact X0.
Qed.

(** * The domain

    [a] is a strictly dominant Z-matrix; [X] bounds every policy solve's values
    through the discrete maximum principle; [E] bounds a policy solve's error
    from above; [xs] is the exact solution of the obstacle problem, and every
    row of it is clear of degeneracy: in contact with a residual clear of the
    error, or above its obstacle by more than the error and with a margin the
    check cannot miss ([thresh]). *)

(** Twice the check's published bound, at most, when the iterate is at most [X]. *)
Definition thresh (a : matrix) (rhs : list f64) (X : R) (i : nat) : R :=
  40 * u * rs a i * X + 20 * u * Rabs (B (at_ rhs i)) + 100 * h * (1 + rs a i) * (1 + X).

Section Domain.
Variables (a : matrix) (ps cs rhs obstacle : list f64) (xs : nat -> R) (X E : R).
Hypothesis Sh : shaped a = true.
Hypothesis Npos : (0 < order a)%nat.
Hypothesis Fm : finite_matrix a = true.
Hypothesis Fa : factor a = inr (ps, cs).
Hypothesis Fr : all_finite rhs = true.
Hypothesis Fg : all_finite obstacle = true.
Hypothesis Z : forall j, (j < order a)%nat -> z_row a j.
Hypothesis Mg : forall j, (j < order a)%nat -> 0 < margin a j.
Hypothesis HX : forall j, (j < order a)%nat ->
  Rabs (B (at_ obstacle j)) <= X /\ Rabs (B (at_ rhs j)) + res_bound (rs a j) X <= margin a j * X.
Hypothesis HE : forall j, (j < order a)%nat -> res_bound (rs a j) X <= margin a j * E.

Notation n := (order a).
Notation g j := (B (at_ obstacle j)).
Notation b j := (B (at_ rhs j)).
Definition rstar (j : nat) : R := apply a xs j - b j.
Definition contact (j : nat) : Prop := xs j = g j.

Hypothesis Sol : forall j, (j < n)%nat ->
  (contact j /\ (Rabs (lR a j) + Rabs (uR a j)) * E + res_bound (rs a j) X < rstar j) \/
  (rstar j = 0 /\ E < xs j - g j /\ thresh a rhs X j < margin a j * (xs j - g j)).

Lemma margin_abs j : (j < n)%nat -> margin a j = dR a j - Rabs (lR a j) - Rabs (uR a j).
Proof.
  intros J. destruct (Z j J) as [Zl [Zu _]]. unfold margin.
  rewrite (Rabs_left1 _ Zl), (Rabs_left1 _ Zu). ring.
Qed.

Lemma rs_nonneg j : (j < n)%nat -> 0 <= rs a j.
Proof.
  intros J. unfold rs. destruct (Z j J) as [_ [_ D]].
  pose proof (Rabs_pos (lR a j)). pose proof (Rabs_pos (uR a j)). lra.
Qed.

Lemma X_pos : (0 < n)%nat -> 0 < X.
Proof.
  (* The scale condition is independent of a proposed exact solution. *)
  clear Sol HE E xs.
  intros N. destruct (HX 0%nat N) as [G H]. pose proof (Rabs_pos (g 0%nat)) as P.
  destruct (Rle_lt_or_eq_dec 0 X ltac:(lra)) as [L | L]; [exact L | exfalso].
  subst X. unfold res_bound in H. rewrite Rmult_0_r in H. pose proof (rs_nonneg 0%nat N).
  pose proof (Rabs_pos (b 0%nat)). destruct h_small as [Hp0 _]. nra.
Qed.

Lemma E_pos : (0 < n)%nat -> 0 < E.
Proof.
  intros N. pose proof (HE 0%nat N) as H. pose proof (Mg 0%nat N) as M. pose proof (X_pos N) as XP.
  pose proof (rs_nonneg 0%nat N). unfold res_bound in H. destruct h_small as [Hp0 _]. destruct u_small as [Up _].
  assert (P1 : 0 <= 6 * u * rs a 0 * X) by (repeat apply Rmult_le_pos; lra).
  assert (P2 : 0 < 40 * h * (1 + rs a 0) * (1 + X)) by (repeat apply Rmult_lt_0_compat; lra).
  destruct (Rle_lt_dec E 0) as [L | L]; [| exact L].
  assert (margin a 0 * E <= 0) by (rewrite <- (Rmult_0_r (margin a 0)); apply Rmult_le_compat_l; lra).
  lra.
Qed.

Lemma rstar_nonneg j : (j < n)%nat -> 0 <= rstar j.
Proof.
  intros J. destruct (Sol j J) as [[_ R] | [R _]]; [| lra].
  assert (0 <= (Rabs (lR a j) + Rabs (uR a j)) * E).
  { apply Rmult_le_pos; [pose proof (Rabs_pos (lR a j)); pose proof (Rabs_pos (uR a j)); lra | ].
    apply Rlt_le, E_pos; lia. }
  assert (0 <= res_bound (rs a j) X).
  { unfold res_bound. pose proof (rs_nonneg j J). pose proof (X_pos ltac:(lia)).
    destruct u_small, h_small. assert (0 <= 6 * u * rs a j * X) by (repeat apply Rmult_le_pos; lra).
    assert (0 <= 40 * h * (1 + rs a j) * (1 + X)) by (repeat apply Rmult_le_pos; lra). lra. }
  lra.
Qed.

Lemma above_obstacle j : (j < n)%nat -> g j <= xs j.
Proof.
  intros J. destruct (Sol j J) as [[C _] | [_ [L _]]]; [unfold contact in C; lra |].
  pose proof (E_pos ltac:(lia)). lra.
Qed.

(** ** One policy solve *)

Section Solve.
Variables (flags : list bool) (x : list f64).
Hypothesis Ps : policy_solve a flags rhs obstacle = inr x.

Let pinned_ j := nth j flags false = true.
Let e (j : nat) : R := candidate a x j - xs j.

Lemma residual_split j : row_residual a rhs x j = rstar j + apply a e j.
Proof. unfold row_residual, rstar, e. rewrite apply_minus. ring. Qed.

Lemma apply_abs_lower (z : nat -> R) k : (k < n)%nat -> (forall j, Rabs (z j) <= Rabs (z k)) ->
  margin a k * Rabs (z k) <= Rabs (apply a z k).
Proof.
  intros K Mx. rewrite margin_abs by exact K. destruct (Z k K) as [_ [_ D]].
  pose proof (Mx (k - 1)%nat) as M1. pose proof (Mx (S k)) as M2.
  pose proof (Rabs_pos (lR a k)) as Al. pose proof (Rabs_pos (uR a k)) as Au.
  assert (T : Rabs (dR a k * z k) <= Rabs (apply a z k) + Rabs (lR a k * z (k - 1)%nat) + Rabs (uR a k * z (S k))).
  { unfold apply. replace (dR a k * z k) with
      ((dR a k * z k + lR a k * z (k - 1)%nat + uR a k * z (S k)) - lR a k * z (k - 1)%nat - uR a k * z (S k)) at 1 by ring.
    unfold Rminus. eapply Rle_trans; [apply Rabs_triang |]. rewrite Rabs_Ropp.
    eapply Rle_trans; [apply Rplus_le_compat_r, Rabs_triang |]. rewrite Rabs_Ropp. lra. }
  rewrite !Rabs_mult in T. rewrite (Rabs_pos_eq (dR a k)) in T by (pose proof (Rabs_pos (lR a k)); lra).
  assert (Rabs (lR a k) * Rabs (z (k - 1)%nat) <= Rabs (lR a k) * Rabs (z k)) by (apply Rmult_le_compat_l; lra).
  assert (Rabs (uR a k) * Rabs (z (S k)) <= Rabs (uR a k) * Rabs (z k)) by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

(** Every value of a policy solve is at most [X] in magnitude. *)
Lemma iterate_bounded : forall j, (j < n)%nat -> Rabs (B (at_ x j)) <= X.
Proof.
  intros j J.
  destruct (finite_max (fun i => Rabs (B (at_ x i))) n ltac:(lia)) as [k [K Mx]].
  apply Rle_trans with (Rabs (B (at_ x k))); [apply Mx; exact J |].
  destruct (Rle_lt_dec (Rabs (B (at_ x k))) X) as [L | L]; [exact L | exfalso].
  destruct (HX k K) as [Gk Bk].
  destruct (nth k flags false) eqn:Pk.
  - rewrite (pinned_value a flags rhs obstacle x k Sh Fm Fr Fg Ps K Pk) in L. lra.
  - set (M := Rabs (B (at_ x k))) in *.
    pose proof (free_row_residual a flags rhs obstacle x k M Sh Fm Fr Fg Z Ps K Pk Mx) as R.
    assert (Cm : forall i, Rabs (candidate a x i) <= Rabs (candidate a x k)).
    { intros i. rewrite (candidate_at a x k K). unfold candidate.
      destruct (Nat.ltb i n) eqn:I; [apply Mx; apply Nat.ltb_lt; exact I |].
      rewrite Rabs_R0. apply Rabs_pos. }
    pose proof (apply_abs_lower (candidate a x) k K Cm) as A. rewrite (candidate_at a x k K) in A. fold M in A.
    unfold row_residual in R.
    assert (Hap : Rabs (apply a (candidate a x) k) <= Rabs (b k) + res_bound (rs a k) M).
    { replace (apply a (candidate a x) k) with ((apply a (candidate a x) k - b k) + b k) by ring.
      eapply Rle_trans; [apply Rabs_triang | lra]. }
    pose proof (rs_nonneg k K). pose proof (Mg k K). pose proof (Rabs_pos (b k)).
    destruct u_small, h_small. pose proof (X_pos Npos) as XP.
    assert (F1 : forall Y, res_bound (rs a k) Y
      = 40 * h * (1 + rs a k) + (6 * u * rs a k + 40 * h * (1 + rs a k)) * Y)
      by (intros Y; unfold res_bound; ring).
    rewrite F1 in Bk, Hap.
    assert (G : 0 < 40 * h * (1 + rs a k)) by (repeat apply Rmult_lt_0_compat; lra).
    set (m := margin a k) in *. set (al := 40 * h * (1 + rs a k)) in *.
    set (be := 6 * u * rs a k + al) in *.
    assert (S1 : m * M <= Rabs (b k) + al + be * M) by lra.
    assert (S2 : Rabs (b k) + al <= (m - be) * X) by lra.
    assert (S3 : 0 < m - be).
    { destruct (Rle_lt_dec (m - be) 0) as [L0 | L0]; [| exact L0].
      assert ((m - be) * X <= 0) by (rewrite <- (Rmult_0_l X); apply Rmult_le_compat_r; lra). lra. }
    assert (S4 : (m - be) * (M - X) <= 0) by lra.
    assert (0 < (m - be) * (M - X)) by (apply Rmult_lt_0_compat; lra). lra.
Qed.

(** A policy solve is at most [E] above the solution. *)
Lemma error_above : forall j, (j < n)%nat -> e j <= E.
Proof.
  intros j J. destruct (finite_max e n ltac:(lia)) as [k [K Mx]].
  apply Rle_trans with (e k); [apply Mx; exact J |].
  pose proof (at_max a e k Sh Z K Mx) as A. pose proof (Mg k K) as M.
  pose proof (E_pos ltac:(lia)) as EP.
  destruct (nth k flags false) eqn:Pk.
  - unfold e. rewrite candidate_at by exact K.
    rewrite (pinned_value a flags rhs obstacle x k Sh Fm Fr Fg Ps K Pk). pose proof (above_obstacle k K). lra.
  - pose proof (free_row_residual a flags rhs obstacle x k X Sh Fm Fr Fg Z Ps K Pk iterate_bounded) as R.
    pose proof (residual_split k) as S. pose proof (rstar_nonneg k K). pose proof (HE k K).
    apply Rabs_le_inv in R.
    assert (margin a k * e k <= margin a k * E) by lra.
    apply Rmult_le_reg_l with (margin a k); lra.
Qed.

(** The neighbours' share of [A e] at a row, from below. *)
Lemma neighbours_below k : (k < n)%nat ->
  - ((Rabs (lR a k) + Rabs (uR a k)) * E) <= lR a k * e (k - 1)%nat + uR a k * e (S k).
Proof.
  intros K. destruct (Z k K) as [Zl [Zu _]]. rewrite (Rabs_left1 _ Zl), (Rabs_left1 _ Zu).
  assert (L : lR a k * E <= lR a k * e (k - 1)%nat).
  { destruct k as [| k']; [rewrite lower_first; lra |].
    apply Rmult_le_compat_neg_l; [exact Zl | apply error_above; lia]. }
  assert (U : uR a k * E <= uR a k * e (S k)).
  { destruct (Nat.lt_ge_cases (S k) n) as [Lt | Ge].
    - apply Rmult_le_compat_neg_l; [exact Zu | apply error_above; exact Lt].
    - replace k with (n - 1)%nat by lia. rewrite upper_last by (exact Sh || lia). lra. }
  lra.
Qed.

(** A pinned row in contact keeps a positive residual. *)
Lemma contact_held j : (j < n)%nat -> pinned_ j -> contact j -> 0 < row_residual a rhs x j.
Proof.
  intros J P C. rewrite residual_split. unfold apply.
  assert (Ej : e j = 0).
  { unfold e. rewrite candidate_at by exact J. rewrite (pinned_value a flags rhs obstacle x j Sh Fm Fr Fg Ps J P).
    unfold contact in C. lra. }
  rewrite Ej, Rmult_0_r, Rplus_0_l. pose proof (neighbours_below j J).
  destruct (Sol j J) as [[_ R] | [R [L _]]]; [| unfold contact in C; pose proof (E_pos Npos); lra].
  assert (0 <= res_bound (rs a j) X).
  { unfold res_bound. pose proof (rs_nonneg j J). pose proof (X_pos ltac:(lia)). destruct u_small, h_small.
    assert (0 <= 6 * u * rs a j * X) by (repeat apply Rmult_le_pos; lra).
    assert (0 <= 40 * h * (1 + rs a j) * (1 + X)) by (repeat apply Rmult_le_pos; lra). lra. }
  lra.
Qed.

(** A free row in contact falls below its obstacle. *)
Lemma contact_taken j : (j < n)%nat -> ~ pinned_ j -> contact j -> B (at_ x j) < g j.
Proof.
  intros J P C. assert (Pj : nth j flags false = false) by (destruct (nth j flags false) eqn:F; [exfalso; apply P; exact F | reflexivity]).
  pose proof (free_row_residual a flags rhs obstacle x j X Sh Fm Fr Fg Z Ps J Pj iterate_bounded) as R.
  pose proof (residual_split j) as S. apply Rabs_le_inv in R.
  destruct (Sol j J) as [[_ Rs] | [_ [L _]]]; [| unfold contact in C; pose proof (E_pos Npos); lra].
  pose proof (neighbours_below j J) as N. unfold apply in S.
  pose proof (Mg j J) as M. rewrite margin_abs in M by exact J.
  assert (D : 0 < dR a j) by (pose proof (Rabs_pos (lR a j)); pose proof (Rabs_pos (uR a j)); lra).
  assert (dR a j * e j < 0) by lra.
  assert (e j < 0).
  { destruct (Rle_lt_dec 0 (e j)) as [G | G]; [| exact G]. pose proof (Rmult_le_pos _ _ (Rlt_le _ _ D) G). lra. }
  unfold e in *. rewrite candidate_at in * by exact J. unfold contact in C. lra.
Qed.

(** While the policy holds a row the solution does not touch, and every row it
    does touch, the row where the iterate is lowest relative to the solution is
    such a row, and its residual is negative beyond the check's bound. *)
Lemma release_exists : (forall j, (j < n)%nat -> contact j -> pinned_ j) ->
  (exists j, (j < n)%nat /\ pinned_ j /\ ~ contact j) ->
  exists k, (k < n)%nat /\ pinned_ k /\ ~ contact k /\ row_residual a rhs x k < - thresh a rhs X k.
Proof.
  intros Hold [j0 [J0 [P0 C0]]].
  destruct (finite_max (fun i => - e i) n ltac:(lia)) as [k [K Mn]].
  assert (Mn' : forall i, (i < n)%nat -> e k <= e i) by (intros i I; specialize (Mn i I); lra).
  pose proof (at_min a e k Sh Z K Mn') as A. pose proof (Mg k K) as M. pose proof (E_pos ltac:(lia)) as EP.
  assert (Low : e k < - E).
  { apply Rle_lt_trans with (e j0); [apply Mn'; exact J0 |].
    unfold e. rewrite candidate_at by exact J0. rewrite (pinned_value a flags rhs obstacle x j0 Sh Fm Fr Fg Ps J0 P0).
    destruct (Sol j0 J0) as [[C _] | [_ [L _]]]; [contradiction | lra]. }
  destruct (nth k flags false) eqn:Pk.
  - assert (Ek : e k = g k - xs k).
    { unfold e. rewrite candidate_at by exact K. rewrite (pinned_value a flags rhs obstacle x k Sh Fm Fr Fg Ps K Pk). reflexivity. }
    destruct (Sol k K) as [[C _] | [R [L T]]].
    + unfold contact in C. lra.
    + exists k. split; [exact K |]. split; [exact Pk |]. split.
      * intros C. unfold contact in C. lra.
      * rewrite residual_split, R, Rplus_0_l. rewrite Ek in A. lra.
  - exfalso. destruct (Sol k K) as [[C _] | [R _]].
    + specialize (Hold k K C). unfold pinned_ in Hold. congruence.
    + pose proof (free_row_residual a flags rhs obstacle x k X Sh Fm Fr Fg Z Ps K Pk iterate_bounded) as Rr.
      rewrite residual_split, R, Rplus_0_l in Rr. apply Rabs_le_inv in Rr. pose proof (HE k K).
      assert (margin a k * (- E) <= margin a k * e k) by lra.
      assert (- E <= e k) by (apply Rmult_le_reg_l with (margin a k); lra). lra.
Qed.

(** When the policy is exactly the solution's contact set, every free row of the
    iterate is above its obstacle. *)
Lemma accepted_free : (forall j, (j < n)%nat -> (contact j <-> pinned_ j)) ->
  forall j, (j < n)%nat -> ~ pinned_ j -> g j < B (at_ x j).
Proof.
  intros Same j J P.
  destruct (finite_max (fun i => - e i) n ltac:(lia)) as [k [K Mn]].
  assert (Mn' : forall i, (i < n)%nat -> e k <= e i) by (intros i I; specialize (Mn i I); lra).
  pose proof (at_min a e k Sh Z K Mn') as A. pose proof (Mg k K) as M. pose proof (E_pos ltac:(lia)) as EP.
  assert (Ek : - E <= e k).
  { destruct (nth k flags false) eqn:Pk.
    - assert (C : contact k) by (apply Same; [exact K | exact Pk]).
      unfold e. rewrite candidate_at by exact K. rewrite (pinned_value a flags rhs obstacle x k Sh Fm Fr Fg Ps K Pk).
      unfold contact in C. lra.
    - destruct (Sol k K) as [[C _] | [R _]].
      + apply Same in C; [| exact K]. unfold pinned_ in C. congruence.
      + pose proof (free_row_residual a flags rhs obstacle x k X Sh Fm Fr Fg Z Ps K Pk iterate_bounded) as Rr.
        rewrite residual_split, R, Rplus_0_l in Rr. apply Rabs_le_inv in Rr. pose proof (HE k K).
        assert (margin a k * (- E) <= margin a k * e k) by lra.
        apply Rmult_le_reg_l with (margin a k); lra. }
  pose proof (Mn' j J) as Ej. unfold e in Ej, Ek. rewrite (candidate_at a x j J) in Ej.
  destruct (Sol j J) as [[C _] | [_ [L _]]]; [| lra].
  exfalso. apply P. apply Same; assumption.
Qed.

End Solve.

(** ** The check's decisions *)

(** On a Z-matrix the original pivots are at most the diagonal, and the
    normalized uppers at most one in magnitude. *)
Lemma original_bounds k : (k < n)%nat ->
  B (at_ ps k) <= dR a k /\ Rabs (B (prevc_of cs k)) <= 1 /\ Rabs (B (c_of a cs k)) <= 1.
Proof.
  intros K. destruct B_zero as [_ Vz].
  destruct (original_row a ps cs k Sh Fm Fa Z K) as [Hp [_ [Pp [Bc1 [Slo _]]]]].
  assert (Wa := weak_pivots a ps cs Sh Fm Fa (fun j Hj => proj2 (proj2 (Z j Hj)))).
  split; [| split; [exact Bc1 |]].
  - assert (S1 : B (prevc_of cs k) <= 0).
    { unfold prevc_of. destruct k as [| k']; [rewrite Vz; lra |].
      apply (z_normalized a ps cs k' Sh Fa); [lia | apply (Wa k' ltac:(lia)) |].
      exact (proj1 (proj2 (Z k' ltac:(lia)))). }
    assert (T : 0 <= rndF (B (lo_of a k) * B (prevc_of cs k))) by (apply rn_nonneg; nra).
    rewrite Hp. unfold dR. rewrite <- (round_generic radix2 (FLT_exp (-1074) 53) (Znearest (fun z => negb (Z.even z))) (B (at_ (m_diag a) k))) at 2
      by apply B_fmt.
    apply round_le; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | lra].
  - unfold c_of. destruct (Nat.ltb (k + 1) n) eqn:L; [| rewrite Vz, Rabs_R0; lra].
    apply Nat.ltb_lt in L. destruct (Wa k K) as [_ [_ C]]. exact (C L).
Qed.

(** Twice the check's published bound is at most [thresh] for an iterate at most
    [X] in magnitude. *)
Lemma published_thresh x k : (k < n)%nat -> (forall j, (j < n)%nat -> Rabs (B (at_ x j)) <= X) ->
  2 * published a ps cs rhs x k <= thresh a rhs X k.
Proof.
  intros K Bx. destruct B_zero as [_ Vz]. destruct (original_bounds k K) as [Pd [C1 C2]].
  destruct (original_row a ps cs k Sh Fm Fa Z K) as [_ [_ [Pp _]]].
  pose proof (X_pos ltac:(lia)) as XP.
  assert (A1 : Rabs (B (prev_of x k)) <= X).
  { unfold prev_of. destruct k as [| k']; [rewrite Vz, Rabs_R0; lra | apply Bx; lia]. }
  assert (A2 : Rabs (B (at_ x k)) <= X) by (apply Bx; exact K).
  assert (A3 : Rabs (B (next_of a x k)) <= X).
  { unfold next_of. destruct (Nat.ltb (k + 1) n) eqn:L; [apply Bx; apply Nat.ltb_lt in L; lia | rewrite Vz, Rabs_R0; lra]. }
  assert (E52 : 5 * bpow radix2 (-52) = 10 * u).
  { unfold uR_. replace (-52)%Z with (1 + -53)%Z by lia. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. }
  assert (E1074 : 8 * bpow radix2 (-1074) = 16 * h).
  { unfold hR. replace (-1074)%Z with (1 + -1075)%Z by lia. rewrite bpow_plus. change (bpow radix2 1) with 2. ring. }
  unfold published. cbv zeta. rewrite E52, E1074.
  change (B (lo_of a k)) with (lR a k). rewrite (Rabs_pos_eq (B (at_ ps k))) by lra.
  set (l := Rabs (lR a k)) in *. set (d := dR a k) in *. set (p := B (at_ ps k)) in *.
  set (x1 := Rabs (B (prev_of x k))) in *. set (x2 := Rabs (B (at_ x k))) in *.
  set (x3 := Rabs (B (next_of a x k))) in *.
  set (c1 := Rabs (B (prevc_of cs k))) in *. set (c2 := Rabs (B (c_of a cs k))) in *.
  set (bb := Rabs (b k)) in *.
  assert (Ln : 0 <= l) by apply Rabs_pos. assert (0 <= c1) by apply Rabs_pos. assert (0 <= c2) by apply Rabs_pos.
  assert (0 <= x1) by apply Rabs_pos. assert (0 <= x2) by apply Rabs_pos. assert (0 <= x3) by apply Rabs_pos.
  assert (0 <= bb) by apply Rabs_pos.
  pose proof (rs_nonneg k K) as RS. unfold rs in RS.
  assert (Q1 : l * (x1 + c1 * x2) <= l * (2 * X)).
  { apply Rmult_le_compat_l; [exact Ln |]. assert (c1 * x2 <= 1 * X) by (apply Rmult_le_compat; lra). lra. }
  assert (Q2 : p * (x2 + c2 * x3) <= d * (2 * X)).
  { apply Rmult_le_compat; [lra | nra | exact Pd |]. assert (c2 * x3 <= 1 * X) by (apply Rmult_le_compat; lra). lra. }
  assert (Q3 : (1 + l + p) * (1 + x1 + x2 + x3) <= (1 + rs a k) * (3 * (1 + X))).
  { unfold rs. fold l d. apply Rmult_le_compat; [lra | lra | pose proof (Rabs_pos (uR a k)); lra | lra]. }
  destruct u_small as [Up _], h_small as [Hp0 _].
  assert (G1 : 10 * u * (l * (x1 + c1 * x2) + p * (x2 + c2 * x3) + bb) <= 10 * u * (2 * rs a k * X + bb)).
  { apply Rmult_le_compat_l; [lra |]. unfold rs. fold l d. pose proof (Rabs_pos (uR a k)).
    assert (Rabs (uR a k) * X >= 0) by (apply Rle_ge, Rmult_le_pos; lra). nra. }
  assert (G2 : 16 * h * ((1 + l + p) * (1 + x1 + x2 + x3)) <= 16 * h * ((1 + rs a k) * (3 * (1 + X))))
    by (apply Rmult_le_compat_l; lra).
  pose proof (rs_nonneg k K) as RS'.
  assert (0 <= h * (1 + rs a k) * (1 + X)) by (repeat apply Rmult_le_pos; lra).
  assert (0 <= u * rs a k * X) by (repeat apply Rmult_le_pos; lra).
  unfold thresh. fold bb. lra.
Qed.

Lemma finite_iterate flags x : policy_solve a flags rhs obstacle = inr x -> forall j, (j < n)%nat -> finite (at_ x j).
Proof. intros Ps j _. exact (TridiagonalPolicy.policy_solve_finite _ _ _ _ _ Ps j). Qed.

(** A row at its obstacle with a nonnegative residual passes the check, against
    any obstacle that agrees there. *)
Lemma contact_passes ob flags x j : policy_solve a flags rhs obstacle = inr x -> (j < n)%nat ->
  lf_eq (at_ x j) (at_ ob j) = true -> 0 <= row_residual a rhs x j ->
  check_row a ps cs rhs ob x j = inr tt \/ check_row a ps cs rhs ob x j = inl TdRange.
Proof.
  intros Ps J C R0.
  destruct (row_check a ps cs rhs ob x j Sh Fm Fa Fr J (finite_iterate flags x Ps)) as [Rg | K]; [right; exact Rg |].
  destruct K as [res [ro [bd [al [Fres [Fro [Fbd [Ec [[P0 P1] [_ [_ [Lo [_ [Ad _]]]]]]]]]]]]]].
  left. rewrite Ec, C. cbn [negb andb]. rewrite !orb_false_r.
  pose proof (Lo (Ad R0)) as L.
  assert (Fo : finite (b64_opp bd) /\ B (b64_opp bd) = - B bd).
  { unfold b64_opp. rewrite is_finite_Bopp, B2R_Bopp. split; [exact Fbd | reflexivity]. }
  assert (N : flt res (b64_opp bd) = false).
  { destruct (flt res (b64_opp bd)) eqn:F; [| reflexivity].
    apply (flt_value _ _ Fres (proj1 Fo)) in F. rewrite (proj2 Fo) in F. lra. }
  rewrite N. destruct (flt res (b64_opp ro)); reflexivity.
Qed.

(** A row at its obstacle whose residual is below twice the published bound is
    refused. *)
Lemma contact_refused ob flags x j : policy_solve a flags rhs obstacle = inr x -> (j < n)%nat ->
  lf_eq (at_ x j) (at_ ob j) = true -> row_residual a rhs x j < - (2 * published a ps cs rhs x j) ->
  check_row a ps cs rhs ob x j = inl (TdNotComplementary j) \/ check_row a ps cs rhs ob x j = inl TdRange.
Proof.
  intros Ps J C R0.
  destruct (row_check a ps cs rhs ob x j Sh Fm Fa Fr J (finite_iterate flags x Ps)) as [Rg | K]; [right; exact Rg |].
  destruct K as [res [ro [bd [al [Fres [Fro [Fbd [Ec [[P0 P1] [Sl _]]]]]]]]]].
  left. rewrite Ec, C. cbn [negb andb]. rewrite !orb_false_r.
  assert (L : B res < - B bd).
  { destruct (Rlt_le_dec (B res) (- B bd)) as [L | L]; [exact L |]. pose proof (Sl L). lra. }
  assert (Fo : forall y, finite y -> finite (b64_opp y) /\ B (b64_opp y) = - B y).
  { intros y Fy. unfold b64_opp. rewrite is_finite_Bopp, B2R_Bopp. split; [exact Fy | reflexivity]. }
  assert (T1 : flt res (b64_opp ro) = true).
  { apply (flt_value _ _ Fres (proj1 (Fo ro Fro))). rewrite (proj2 (Fo ro Fro)). lra. }
  assert (T2 : flt res (b64_opp bd) = true).
  { apply (flt_value _ _ Fres (proj1 (Fo bd Fbd))). rewrite (proj2 (Fo bd Fbd)). lra. }
  rewrite T1, T2. reflexivity.
Qed.

(** ** The loop *)

Lemma policy_solve_errors flags e : policy_solve a flags rhs obstacle = inl e -> e = TdRange.
Proof.
  unfold policy_solve. destruct (pinned a flags rhs obstacle) as [a' rhs'].
  destruct (factor a') as [? | [p c]]; [intros H; injection H as <-; reflexivity |].
  destruct (solve a' p c rhs'); intros H; [injection H as <-; reflexivity | discriminate].
Qed.

Lemma check_row_errors ob x i e : check_row a ps cs rhs ob x i = inl e -> e = TdRange \/ e = TdNotComplementary i.
Proof.
  rewrite check_row_named. cbv zeta.
  destruct (negb _); [intros H; injection H as <-; auto |].
  destruct (_ || _); [| discriminate].
  destruct (_ || _); intros H; [injection H as <-; auto | discriminate].
Qed.

Lemma check_rows_errors ob x rows e :
  check_rows (check_row a ps cs rhs ob x) rows = inl e -> e = TdRange \/ exists r, e = TdNotComplementary r.
Proof.
  intros H. destruct (check_rows_fail _ _ _ H) as [i [_ E']].
  destruct (check_row_errors _ _ _ _ E') as [-> | ->]; [left; reflexivity | right; eexists; reflexivity].
Qed.

Lemma next_flag_errors x i e : next_flag a ps cs rhs obstacle x i = inl e -> e = TdRange.
Proof.
  unfold next_flag. destruct (lf_eq (at_ x i) (at_ obstacle i)); [| discriminate].
  destruct (check_row a ps cs rhs x x i) as [[] | []]; intros H; try discriminate; injection H as <-; reflexivity.
Qed.

Lemma collect_errors {A} (f : nat -> res A) rows e :
  (forall i e', f i = inl e' -> e' = TdRange) -> collect f rows = inl e -> e = TdRange.
Proof.
  intros F. induction rows as [| r rows IH]; cbn [collect]; [discriminate |].
  destruct (f r) as [e' | v] eqn:Fr'; cbn [bind]; [intros H; injection H as <-; exact (F r e' Fr') |].
  destruct (collect f rows) as [e' | vs]; cbn [bind]; [exact IH | discriminate].
Qed.

Lemma collect_at {A} (f : nat -> res A) d : forall n0 s vs, collect f (seq s n0) = inr vs ->
  length vs = n0 /\ forall i, (i < n0)%nat -> f (s + i)%nat = inr (nth i vs d).
Proof.
  induction n0 as [| n0 IH]; intros s vs H.
  - cbn in H. injection H as <-. split; [reflexivity | intros; lia].
  - cbn [seq collect] in H. destruct (f s) as [e' | v] eqn:Fs; cbn [bind] in H; [discriminate |].
    destruct (collect f (seq (S s) n0)) as [e' | vs'] eqn:C; cbn [bind] in H; [discriminate |].
    injection H as <-. destruct (IH (S s) vs' C) as [L K]. split; [cbn [length]; lia |].
    intros [| i] I; [rewrite Nat.add_0_r; exact Fs |]. cbn [nth].
    replace (s + S i)%nat with (S s + i)%nat by lia. apply K; lia.
Qed.

Lemma same_flags_differ p q : same_flags p q = false -> length p = length q ->
  exists i, (i < length p)%nat /\ nth i p false <> nth i q false.
Proof.
  revert q. induction p as [| x p IH]; intros [| y q] Sf L; cbn in *; try discriminate; try lia.
  destruct (Bool.eqb x y) eqn:Exy; cbn [andb] in Sf.
  - destruct (IH q Sf ltac:(lia)) as [i [I N]]. exists (S i). split; [lia | exact N].
  - exists 0%nat. split; [lia |]. cbn. intros E'. subst. rewrite Bool.eqb_reflx in Exy. discriminate.
Qed.

(** The loop's measure: each row can change state [2 * policy_releases] times in
    all; a held row has used one change of its current release. *)
Definition row_left (held : bool) (r : nat) : nat := 2 * (policy_releases - r) - (if held then 1 else 0).
Definition left_total (flags : list bool) (releases : list nat) : nat :=
  list_sum (map (fun i => row_left (nth i flags false) (nth i releases O)) (seq 0 n)).
Definition valid (flags : list bool) (releases : list nat) : Prop :=
  length flags = n /\ forall i, (i < n)%nat ->
    (nth i releases O <= policy_releases)%nat /\ (nth i flags false = true -> nth i releases O < policy_releases)%nat.

Lemma list_sum_cons (f : nat -> nat) s m :
  list_sum (map f (seq s (S m))) = (f s + list_sum (map f (seq (S s) m)))%nat.
Proof. reflexivity. Qed.

Lemma list_sum_le (f g : nat -> nat) s m : (forall i, (s <= i < s + m)%nat -> (f i <= g i)%nat) ->
  (list_sum (map f (seq s m)) <= list_sum (map g (seq s m)))%nat.
Proof.
  revert s. induction m as [| m IH]; intros s H; [cbn; lia |].
  rewrite !list_sum_cons.
  pose proof (H s ltac:(lia)). pose proof (IH (S s) ltac:(intros i I; apply H; lia)). lia.
Qed.

Lemma list_sum_lt (f g : nat -> nat) s m k : (forall i, (s <= i < s + m)%nat -> (f i <= g i)%nat) ->
  (s <= k < s + m)%nat -> (f k < g k)%nat ->
  (list_sum (map f (seq s m)) < list_sum (map g (seq s m)))%nat.
Proof.
  revert s. induction m as [| m IH]; intros s H K L; [lia |].
  rewrite !list_sum_cons.
  destruct (Nat.eq_dec k s) as [-> | Ne].
  - pose proof (list_sum_le f g (S s) m ltac:(intros i I; apply H; lia)). lia.
  - pose proof (H s ltac:(lia)). pose proof (IH (S s) ltac:(intros i I; apply H; lia) ltac:(lia) L). lia.
Qed.

Lemma nth_next_policy takes flags releases i : (i < n)%nat ->
  nth i (next_policy takes flags releases n) false =
  nth i takes false && (nth i flags false || Nat.ltb (nth i releases O) policy_releases).
Proof. intros I. unfold next_policy. rewrite nth_map_seq by exact I. reflexivity. Qed.

Lemma nth_next_releases flags next releases i : (i < n)%nat ->
  nth i (next_releases flags next releases n) O =
  if nth i flags false && negb (nth i next false) then S (nth i releases O) else nth i releases O.
Proof. intros I. unfold next_releases. rewrite nth_map_seq by exact I. reflexivity. Qed.

(** A step that changes the policy lowers the measure and keeps it valid. *)
Lemma step_lowers takes flags releases : valid flags releases ->
  let next := next_policy takes flags releases n in
  let releases' := next_releases flags next releases n in
  valid next releases' /\
  (same_flags next flags = false -> (left_total next releases' < left_total flags releases)%nat).
Proof.
  intros [Lf V] next releases'.
  assert (Row : forall i, (i < n)%nat ->
    (nth i releases' O <= policy_releases)%nat /\
    (nth i next false = true -> nth i releases' O < policy_releases)%nat /\
    (row_left (nth i next false) (nth i releases' O) <= row_left (nth i flags false) (nth i releases O))%nat /\
    (nth i next false <> nth i flags false ->
       (row_left (nth i next false) (nth i releases' O) < row_left (nth i flags false) (nth i releases O))%nat)).
  { intros i I. unfold releases', next. rewrite nth_next_releases by exact I. rewrite !nth_next_policy by exact I.
    destruct (V i I) as [Vr Vh]. unfold row_left.
    destruct (Nat.ltb_spec (nth i releases O) policy_releases) as [Lt | Ge];
    destruct (nth i takes false), (nth i flags false);
      cbn [andb orb negb]; repeat split; intros;
      try discriminate; try congruence; try lia;
      try (specialize (Vh eq_refl); lia). }
  split.
  - split; [unfold next, next_policy; rewrite map_length, seq_length; reflexivity |].
    intros i I. destruct (Row i I) as [A [B' _]]. split; assumption.
  - intros Sf. assert (Ln : length next = length flags) by (unfold next, next_policy; rewrite map_length, seq_length; lia).
    destruct (same_flags_differ next flags Sf Ln) as [k [K N]].
    unfold next, next_policy in K. rewrite map_length, seq_length in K.
    unfold left_total. apply (list_sum_lt _ _ 0 n k); [intros i I; apply (Row i ltac:(lia)) | lia |].
    apply (Row k K). exact N.
Qed.

Lemma list_sum_const c s m : list_sum (map (fun _ : nat => c) (seq s m)) = (c * m)%nat.
Proof. revert s. induction m as [| m IH]; intros s; [cbn; lia |]. rewrite list_sum_cons, IH. lia. Qed.

Lemma left_total_bound flags releases : (left_total flags releases <= 2 * policy_releases * n)%nat.
Proof.
  unfold left_total. rewrite <- list_sum_const with (s := 0%nat).
  apply list_sum_le. intros i _. unfold row_left. lia.
Qed.

Lemma lf_eq_refl_ y : finite y -> lf_eq y y = true.
Proof. intros F. apply lf_eq_ok; [exact F | exact F | reflexivity]. Qed.

Lemma same_flags_nth p q : same_flags p q = true -> forall i, nth i p false = nth i q false.
Proof.
  revert q. induction p as [| x p IH]; intros [| y q] Sf i; cbn in Sf; try discriminate.
  - reflexivity.
  - apply andb_prop in Sf. destruct Sf as [Exy Sf]. apply Bool.eqb_prop in Exy. subst.
    destruct i; [reflexivity | cbn; apply IH; exact Sf].
Qed.

Lemma check_rows_only (f : nat -> res unit) rows :
  (forall i, In i rows -> f i = inr tt \/ f i = inl TdRange) ->
  check_rows f rows = inr tt \/ check_rows f rows = inl TdRange.
Proof.
  induction rows as [| r rows IH]; intros H; cbn [check_rows]; [left; reflexivity |].
  destruct (H r (or_introl eq_refl)) as [-> | ->]; cbn [bind]; [| right; reflexivity].
  apply IH. intros i I. apply H. right. exact I.
Qed.

Lemma lf_eq_value y z : finite y -> finite z -> B y <> B z -> lf_eq y z = false.
Proof.
  intros Fy Fz N. destruct (lf_eq y z) eqn:E'; [| reflexivity]. apply lf_eq_ok in E'; [contradiction | assumption | assumption].
Qed.

(** From a policy that has never released a row of the solution's contact set,
    the loop returns an iterate or reports [Range] before its fuel runs out. *)
Lemma loop_succeeds : forall fuel count refused flags releases,
  valid flags releases -> (forall j, (j < n)%nat -> contact j -> nth j releases O = O) ->
  (left_total flags releases < fuel)%nat ->
  (exists y k, policy_loop fuel count refused a ps cs rhs obstacle flags releases = inr (y, k)) \/
  policy_loop fuel count refused a ps cs rhs obstacle flags releases = inl TdRange.
Proof.
  induction fuel as [| fuel IH]; intros count refused flags releases Vd Cr Lt; [lia |].
  cbn [policy_loop].
  destruct (policy_solve a flags rhs obstacle) as [er | x] eqn:Ps; cbn [bind].
  { right. rewrite (policy_solve_errors flags er Ps). reflexivity. }
  cbv zeta.
  pose proof (finite_iterate flags x Ps) as Fx.
  assert (Fg' : forall j, finite (at_ obstacle j)) by (intros j; apply at_finite; exact Fg).
  pose proof (iterate_bounded flags x Ps) as Bx.
  destruct (Classical_Prop.classic (forall j, (j < n)%nat -> (contact j <-> nth j flags false = true))) as [Same | NotSame].
  - (* the policy is the solution's contact set: the iterate is accepted *)
    assert (Chk : forall j, In j (seq 0 n) ->
      check_row a ps cs rhs obstacle x j = inr tt \/ check_row a ps cs rhs obstacle x j = inl TdRange).
    { intros j I. apply in_seq in I. destruct (nth j flags false) eqn:Pj.
      - apply (contact_passes obstacle flags x j Ps ltac:(lia)).
        + apply lf_eq_ok; [apply Fx; lia | apply Fg' | exact (pinned_value a flags rhs obstacle x j Sh Fm Fr Fg Ps ltac:(lia) Pj)].
        + apply Rlt_le. apply (contact_held flags x Ps j ltac:(lia) Pj). apply Same; [lia | exact Pj].
      - exact (policy_free_row a ps cs rhs obstacle flags x j Sh Fm Fa Fr Fg Z Ps ltac:(lia) Pj). }
    assert (FB : first_below x obstacle n = None).
    { unfold first_below. destruct (find _ _) as [i |] eqn:F; [| reflexivity]. exfalso.
      apply find_some in F. destruct F as [I F]. apply in_seq in I.
      apply (flt_value _ _ (Fx i ltac:(lia)) (Fg' i)) in F.
      destruct (nth i flags false) eqn:Pi.
      - rewrite (pinned_value a flags rhs obstacle x i Sh Fm Fr Fg Ps ltac:(lia) Pi) in F. lra.
      - assert (G : g i < B (at_ x i)).
        { apply (accepted_free flags x Ps Same i ltac:(lia)). intros P'. rewrite Pi in P'. discriminate. }
        lra. }
    rewrite FB. destruct (check_rows_only _ _ Chk) as [-> | ->]; [left; eexists; eexists; reflexivity | right; reflexivity].
  - (* otherwise any refusal leads to a changed policy *)
    assert (Step : forall row,
      (let? takes := collect (next_flag a ps cs rhs obstacle x) (seq 0 n) in
       if same_flags (next_policy takes flags releases n) flags then inl (TdNotComplementary row)
       else policy_loop fuel (S count) row a ps cs rhs obstacle (next_policy takes flags releases n)
              (next_releases flags (next_policy takes flags releases n) releases n)) = inl TdRange \/
      exists y k, (let? takes := collect (next_flag a ps cs rhs obstacle x) (seq 0 n) in
       if same_flags (next_policy takes flags releases n) flags then inl (TdNotComplementary row)
       else policy_loop fuel (S count) row a ps cs rhs obstacle (next_policy takes flags releases n)
              (next_releases flags (next_policy takes flags releases n) releases n)) = inr (y, k)).
    { intros row. destruct (collect (next_flag a ps cs rhs obstacle x) (seq 0 n)) as [er | takes] eqn:Co; cbn [bind].
      { left. rewrite (collect_errors _ _ er (next_flag_errors x) Co). reflexivity. }
      destruct (collect_at _ false n 0 takes Co) as [Lt' Tk]. cbn [Nat.add] in Tk.
      set (next := next_policy takes flags releases n).
      (* a contact row the policy holds is taken again *)
      assert (Held : forall j, (j < n)%nat -> contact j -> nth j flags false = true -> nth j takes false = true).
      { intros j J C Pj. specialize (Tk j J). unfold next_flag in Tk.
        assert (Ex : B (at_ x j) = g j) by exact (pinned_value a flags rhs obstacle x j Sh Fm Fr Fg Ps J Pj).
        rewrite (proj2 (lf_eq_ok _ _ (Fx j J) (Fg' j)) Ex) in Tk.
        destruct (contact_passes x flags x j Ps J (lf_eq_refl_ _ (Fx j J))
          (Rlt_le _ _ (contact_held flags x Ps j J Pj C))) as [P' | P']; rewrite P' in Tk; [| discriminate].
        injection Tk as <-. reflexivity. }
      assert (Differ : exists k, (k < n)%nat /\ nth k next false <> nth k flags false).
      { destruct (Classical_Prop.classic (exists j, (j < n)%nat /\ contact j /\ nth j flags false = false))
          as [[j [J [C Pj]]] | NoA].
        - exists j. split; [exact J |]. unfold next. rewrite nth_next_policy by exact J. rewrite Pj.
          rewrite (Cr j J C). cbn [orb].
          specialize (Tk j J). unfold next_flag in Tk.
          pose proof (contact_taken flags x Ps j J ltac:(intros P'; rewrite Pj in P'; discriminate) C) as Lw.
          rewrite (lf_eq_value _ _ (Fx j J) (Fg' j) ltac:(lra)) in Tk. injection Tk as Tk.
          rewrite <- Tk. rewrite (proj2 (flt_value _ _ (Fx j J) (Fg' j)) Lw). cbv. discriminate.
        - assert (HoldAll : forall j, (j < n)%nat -> contact j -> nth j flags false = true).
          { intros j J C. destruct (nth j flags false) eqn:Pj; [reflexivity |]. exfalso. apply NoA. eauto. }
          assert (Extra : exists j, (j < n)%nat /\ nth j flags false = true /\ ~ contact j).
          { apply Classical_Prop.NNPP. intros NoB. apply NotSame. intros j J. split; [apply HoldAll; exact J |].
            intros Pj. apply Classical_Prop.NNPP. intros NC. apply NoB. eauto. }
          destruct (release_exists flags x Ps HoldAll Extra) as [k [K [Pk [NCk Rk]]]].
          exists k. split; [exact K |]. unfold next. rewrite nth_next_policy by exact K. rewrite Pk.
          specialize (Tk k K). unfold next_flag in Tk.
          assert (Ex : B (at_ x k) = g k) by exact (pinned_value a flags rhs obstacle x k Sh Fm Fr Fg Ps K Pk).
          rewrite (proj2 (lf_eq_ok _ _ (Fx k K) (Fg' k)) Ex) in Tk.
          pose proof (published_thresh x k K Bx) as Pt.
          destruct (contact_refused x flags x k Ps K (lf_eq_refl_ _ (Fx k K)) ltac:(lra)) as [P' | P'];
            rewrite P' in Tk; [| discriminate].
          injection Tk as <-. cbv. discriminate. }
      assert (Sf : same_flags next flags = false).
      { destruct (same_flags next flags) eqn:Sf; [| reflexivity]. exfalso.
        destruct Differ as [k [_ N]]. apply N. exact (same_flags_nth _ _ Sf k). }
      rewrite Sf. destruct (step_lowers takes flags releases Vd) as [Vd' Lw].
      fold next in Vd', Lw. specialize (Lw Sf).
      destruct (IH (S count) row next (next_releases flags next releases n) Vd') as [Ok | Rg].
      - intros j J C. rewrite nth_next_releases by exact J. rewrite (Cr j J C).
        destruct (nth j flags false) eqn:Pj; [| reflexivity].
        unfold next. rewrite nth_next_policy by exact J. rewrite (Held j J C Pj), Pj. reflexivity.
      - lia.
      - right. exact Ok.
      - left. exact Rg. }
    destruct (check_rows (check_row a ps cs rhs obstacle x) (seq 0 n)) as [er | []] eqn:CR.
    + destruct (check_rows_errors obstacle x _ er CR) as [-> | [row ->]]; [right; reflexivity |].
      destruct (Step row) as [Rg | Ok]; [right; exact Rg | left; exact Ok].
    + destruct (first_below x obstacle n) as [row |]; [| left; eexists; eexists; reflexivity].
      destruct (Step row) as [Rg | Ok]; [right; exact Rg | left; exact Ok].
Qed.

Lemma forward_rows_errors : forall rs' ps' ls prev e, forward_rows rs' ps' ls prev = inl e -> e = TdRange.
Proof.
  induction rs' as [| r rs' IH]; intros [| p ps'] [| l ls] prev e H; cbn [forward_rows] in H; try discriminate.
  destruct (negb (finb _)); [injection H as <-; reflexivity |].
  destruct (forward_rows rs' ps' ls _) eqn:F; cbn [bind] in H; [injection H as <-; exact (IH _ _ _ _ F) | discriminate].
Qed.

Lemma forward_errors lower r p e : forward lower r p = inl e -> e = TdRange.
Proof.
  unfold forward. destruct r as [| r0 r], p as [| p0 p]; try discriminate.
  destruct (negb (finb _)); [intros H; injection H as <-; reflexivity |].
  destruct (forward_rows r p lower _) eqn:F; cbn [bind]; [intros H; injection H as <-; exact (forward_rows_errors _ _ _ _ _ F) | discriminate].
Qed.

Lemma backward_obstacle_errors : forall ys cs' gs e, backward_obstacle ys cs' gs = inl e -> e = TdRange.
Proof.
  induction ys as [| y ys IH]; intros cs' gs e H; [destruct cs', gs; discriminate |].
  destruct ys as [| y' ys'].
  - destruct gs as [| g0 gs]; [destruct cs'; discriminate |]. destruct cs'; discriminate.
  - destruct cs' as [| c cs']; [discriminate |]. destruct gs as [| g0 gs]; [discriminate |].
    rewrite obstacle_cons in H. destruct (backward_obstacle (y' :: ys') cs' gs) eqn:Bo; cbn [bind] in H.
    + injection H as <-. exact (IH _ _ _ Bo).
    + cbv zeta in H. destruct (negb (finb _)); [injection H as <-; reflexivity | discriminate].
Qed.

Lemma solve_obstacle_errors e : length rhs = n -> length obstacle = n ->
  solve_obstacle a ps cs rhs obstacle = inl e -> e = TdRange.
Proof.
  intros Lr Lg. unfold solve_obstacle. rewrite Lr, Lg, Nat.eqb_refl, Fr, Fg. cbn [andb negb].
  destruct (forward (m_lower a) rhs ps) eqn:Fw; cbn [bind]; [intros H; injection H as <-; exact (forward_errors _ _ _ _ Fw) |].
  destruct (backward_obstacle _ cs obstacle) eqn:Bo; cbn [bind]; [intros H; injection H as <-; exact (backward_obstacle_errors _ _ _ _ Bo) |].
  discriminate.
Qed.

(** On this domain [solve_obstacle_policy_into] returns a vector, unless an
    intermediate value overflows ([Range]); with [TridiagonalPolicy.policy_sound]
    the vector meets the complementarity conditions within [2 tau]. *)
Theorem policy_succeeds : length rhs = n -> length obstacle = n ->
  (exists y k, solve_obstacle_policy a ps cs rhs obstacle = inr (y, k)) \/
  solve_obstacle_policy a ps cs rhs obstacle = inl TdRange.
Proof.
  intros Lr Lg. unfold solve_obstacle_policy.
  destruct (solve_obstacle a ps cs rhs obstacle) as [er | [y verdict]] eqn:So.
  { right. rewrite (solve_obstacle_errors er Lr Lg So). reflexivity. }
  destruct verdict as [ev | []]; [| left; eexists; eexists; reflexivity].
  destruct (solve_obstacle_parts _ _ _ _ _ _ _ So) as [_ [_ [_ [_ [_ Vd]]]]].
  destruct (check_rows_errors obstacle y _ ev (eq_sym Vd)) as [-> | [row ->]]; [right; reflexivity |].
  apply loop_succeeds.
  - split; [unfold contacts; rewrite map_length, seq_length; reflexivity |].
    intros i I. rewrite nth_repeat. unfold policy_releases. lia.
  - intros j J _. apply nth_repeat.
  - pose proof (left_total_bound (contacts y obstacle n) (repeat O n)). unfold policy_limit.
    pose proof (Nat.le_max_r policy_solves (2 * policy_releases * n + 1)). lia.
Qed.

End Domain.
