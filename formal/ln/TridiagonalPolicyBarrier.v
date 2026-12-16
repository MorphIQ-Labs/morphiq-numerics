(** Sign protection at zero obstacles (#437). No separation from zero is
    needed on a prefix with nonnegative rounded forward values, provided
    backward substitution starts from a nonnegative boundary.
    [barrier_policy_succeeds] lifts this fact and row-local comparison bounds
    through the bounded policy loop. *)
From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64.
Require Import TridiagonalOps TridiagonalProofs TridiagonalObstacle TridiagonalPolicySuccess.
Require TridiagonalPolicy.
Require Import TridiagonalPolicyDomain LnEntry.
Import ListNotations.
Open Scope R_scope.

Lemma rounded_nonpositive v : v <= 0 -> rndF v <= 0.
Proof.
  intro V. pose proof (rn_nonneg (-v) ltac:(lra)) as H.
  rewrite round_NE_opp_ne in H. lra.
Qed.

Lemma rounded_le x y : x <= y -> rndF x <= rndF y.
Proof. apply round_le; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N]. Qed.

Lemma div_nonpos_pivot_le b p q : b <= 0 -> 0 < p -> p <= q -> b/p <= b/q.
Proof. intros Hb Hp Hpq. unfold Rdiv. apply Rmult_le_compat_neg_l; [exact Hb | apply Rinv_le; assumption]. Qed.

(** A finite binary64 division is used only on the extra (negative RHS)
    branch. Thus ordinary nonnegative inputs do not need a representable
    quotient. Both encodings of zero have real value zero. *)
Definition prefix_rhs (b p : f64) : Prop :=
  0 <= B b \/ (finite (fdiv b p) /\ B (fdiv b p) = 0).

Lemma prefix_rhs_rounded b p : finite p -> 0 < B p -> prefix_rhs b p ->
  0 <= rndF (B b / B p).
Proof.
  intros Fp P [Pos | [Fq Eq]].
  - apply rn_nonneg. unfold Rdiv. apply Rmult_le_pos; [exact Pos | apply Rlt_le, Rinv_0_lt_compat; exact P].
  - rewrite <- (proj2 (V_div _ _ Fq Fp ltac:(lra))), Eq. lra.
Qed.

Lemma normalized_value a ps cs i : shaped a = true -> factor a = inr (ps,cs) ->
  (i+1 < order a)%nat -> B (at_ cs i) = rndF (uR a i / B (at_ ps i)).
Proof.
  intros Sh Fa I. destruct (factor_ok _ _ _ Sh Fa) as [_ [_ K]].
  destruct (K i ltac:(lia)) as [Fp [Np [_ C]]]. destruct (C I) as [E Fc].
  rewrite E in Fc |- *. exact (proj2 (V_div _ _ Fc Fp Np)).
Qed.

(** On a free row the pinned solve keeps the diagonal and both couplings.
    Resetting any earlier row to identity can only increase the normalized
    upper (toward zero), hence can only increase this row's rounded pivot.
    No comparison with an identity row's pivot of one is needed. *)
Lemma free_pivot_lower a ps cs pa pp cp flags :
  shaped a = true -> finite_matrix a = true -> factor a = inr (ps,cs) ->
  shaped pa = true -> finite_matrix pa = true -> factor pa = inr (pp,cp) ->
  order pa = order a ->
  (forall i, (i < order a)%nat -> z_row a i) ->
  (forall i, (i < order a)%nat ->
    at_ (m_diag pa) i = (if nth i flags false then kone else at_ (m_diag a) i) /\
    left_of pa i = (if nth i flags false then zero else left_of a i) /\
    at_ (m_upper pa) i = (if nth i flags false then zero else at_ (m_upper a) i)) ->
  forall i, (i < order a)%nat -> nth i flags false = false -> B (at_ ps i) <= B (at_ pp i).
Proof.
  intros Sh Fm Fa Sp Mp Fp N Z Rows.
  pose proof (weak_pivots a ps cs Sh Fm Fa (fun j J => proj2 (proj2 (Z j J)))) as W.
  assert (Step : forall i, (i < order a)%nat ->
    B (prevc_of cs i) <= B (prevc_of cp i) ->
    (nth i flags false = false -> B (at_ ps i) <= B (at_ pp i)) /\
    ((i+1 < order a)%nat -> B (at_ cs i) <= B (at_ cp i))).
  { intros i I Prev. destruct (Rows i I) as [D [L U]].
    assert (Pi : nth i flags false = false -> B (at_ ps i) <= B (at_ pp i)).
    { intros Free. rewrite Free in D,L.
      destruct (row_factored a ps cs i Sh Fm Fa I) as [_ [_ [_ [_ [P _]]]]].
      destruct (row_factored pa pp cp i Sp Mp Fp ltac:(lia)) as [_ [_ [_ [_ [Q _]]]]].
      change (lo_of pa i = lo_of a i) in L.
      rewrite P,Q,D,L. apply rounded_le. apply Rplus_le_compat_l, Ropp_le_contravar, rounded_le.
      apply Rmult_le_compat_neg_l; [exact (proj1 (Z i I)) | exact Prev]. }
    split; [exact Pi |]. intro Next. rewrite (normalized_value _ _ _ _ Sh Fa Next),
      (normalized_value pa pp cp i Sp Fp ltac:(lia)). apply rounded_le.
    unfold uR at 2. rewrite U. destruct (nth i flags false) eqn:Held.
    - rewrite (proj2 B_zero). unfold Rdiv. rewrite Rmult_0_l.
      pose proof (proj1 (proj2 (Z i I))). pose proof (Rinv_0_lt_compat _ (proj1 (W i I))). nra.
    - apply div_nonpos_pivot_le; [exact (proj1 (proj2 (Z i I))) | exact (proj1 (W i I)) | apply Pi; reflexivity]. }
  assert (Prev : forall i, (i < order a)%nat -> B (prevc_of cs i) <= B (prevc_of cp i)).
  { induction i as [|i IH]; intro I; [cbn [prevc_of]; lra |].
    exact (proj2 (Step i ltac:(lia) (IH ltac:(lia))) ltac:(lia)). }
  intros i I. exact (proj1 (Step i I (Prev i I))).
Qed.

(** The ordinary Thomas recurrence, on a (possibly already pinned) matrix. *)
Lemma solve_prefix_sign a ps cs rhs x k :
  shaped a = true -> finite_matrix a = true -> factor a = inr (ps, cs) ->
  (forall j, (j < order a)%nat -> z_row a j) ->
  solve a ps cs rhs = inr x -> (k <= order a)%nat ->
  (forall j, (j < k)%nat -> 0 <= rndF (B (at_ rhs j) / B (at_ ps j))) ->
  ((k < order a)%nat -> 0 <= B (at_ x k)) ->
  forall i, (i < k)%nat -> 0 <= B (at_ x i).
Proof.
  intros Sh Fm Fa Z So K Rhs Boundary.
  pose proof (TridiagonalPolicy.solve_finite _ _ _ _ _ So) as Fx.
  unfold solve in So. destruct (Nat.eqb (length rhs) (order a)) eqn:Lr; [| discriminate].
  apply Nat.eqb_eq in Lr. destruct (all_finite rhs); [| discriminate]. cbn [negb] in So.
  destruct (forward (m_lower a) rhs ps) as [err|ys] eqn:Fw; cbn [bind] in So; [discriminate |].
  destruct (factor_ok a ps cs Sh Fa) as [Lp [Lc Facts]].
  pose proof (weak_pivots a ps cs Sh Fm Fa (fun j J => proj2 (proj2 (Z j J)))) as W.
  assert (Same : forall q, rndF (B q) = B q)
    by (intro q; apply round_generic; [apply valid_rnd_N | apply B_fmt]).
  assert (Y : forall j, (j < k)%nat -> 0 <= B (at_ ys j)).
  { induction j as [|j IH]; intros J;
      match goal with |- 0 <= B (at_ ys ?i) =>
        assert (I : (i < order a)%nat) by lia;
        destruct (Facts i I) as [Fp [Np _]];
        destruct (row_forward a ps rhs ys i Sh Lr Lp Fw I Fp Np) as [_ ->];
        destruct (W i I) as [P _];
        eapply Rle_trans; [exact (Rhs i J) | apply rounded_le];
        unfold Rdiv; apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat; exact P |];
        rewrite <- (Same (at_ rhs i)) at 1;
        apply rounded_le
      end.
    - cbn [lo_of prev_of]. rewrite (proj2 B_zero), Rmult_0_l.
      pose proof (rounded_nonpositive 0 ltac:(lra)). lra.
    - pose proof (IH ltac:(lia)) as Prev.
      assert (Lo : B (lo_of a (S j)) <= 0) by exact (proj1 (Z _ I)).
      assert (R : rndF (B (lo_of a (S j)) * B (prev_of ys (S j))) <= 0)
        by (apply rounded_nonpositive; cbn [prev_of]; nra).
      lra. }
  intros i I. destruct (Facts i ltac:(lia)) as [Fp [Np _]].
  destruct (row_forward a ps rhs ys i Sh Lr Lp Fw ltac:(lia) Fp Np) as [Ly _].
  destruct (backward_rows ys cs x ltac:(intros ->; cbn in Ly; lia) ltac:(lia) So) as [_ Rows].
  assert (Step : forall j, (j < k)%nat ->
    ((S j < order a)%nat -> 0 <= B (at_ x (S j))) -> 0 <= B (at_ x j)).
  { intros j J Nx. rewrite (row_back a ys cs x j Ly Lc ltac:(lia) (Rows j ltac:(lia)) (Fx j)).
    apply rn_nonneg. pose proof (Y j J).
    unfold c_of, next_of. destruct (Nat.ltb (j+1) (order a)) eqn:Nt.
    - apply Nat.ltb_lt in Nt. pose proof (z_normalized a ps cs j Sh Fa Nt (proj1 (W j ltac:(lia)))
        (proj1 (proj2 (Z j ltac:(lia))))) as C.
      replace (j+1)%nat with (S j) by lia. specialize (Nx ltac:(lia)).
      pose proof (rounded_nonpositive (B (at_ cs j) * B (at_ x (S j))) ltac:(nra)) as Bad.
      lra.
    - rewrite (proj2 B_zero), Rmult_0_l. pose proof (rounded_nonpositive 0 ltac:(lra)). lra. }
  assert (Back : forall d j, (j + d = k)%nat -> (j < order a)%nat -> 0 <= B (at_ x j)).
  { induction d as [|d IH]; intros j D J.
    - replace j with k in * by lia. apply Boundary; exact J.
    - apply Step; [lia | intros N; apply (IH (S j)); lia]. }
  apply (Back (k-i)%nat i); lia.
Qed.

Theorem policy_prefix_sign a ps cs flags rhs obstacle x k :
  shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps,cs) ->
  all_finite rhs = true -> all_finite obstacle = true ->
  (forall j, (j < order a)%nat -> z_row a j) ->
  policy_solve a flags rhs obstacle = inr x -> (k <= order a)%nat ->
  (forall j, (j < k)%nat -> prefix_rhs (at_ rhs j) (at_ ps j) /\ 0 <= B (at_ obstacle j)) ->
  ((k < order a)%nat -> 0 <= B (at_ x k)) ->
  forall i, (i < k)%nat -> 0 <= B (at_ x i).
Proof.
  intros Sh Fm Fa Fr Fg Z Ps K Prefix Boundary.
  unfold policy_solve in Ps. destruct (pinned a flags rhs obstacle) as [pa b] eqn:P.
  destruct (factor pa) as [e|[pp cp]] eqn:F; [discriminate |].
  destruct (solve pa pp cp b) as [e|z] eqn:Solve; [discriminate |]. injection Ps as ->.
  destruct (pinned_parts _ _ _ _ _ _ Sh Fm Fr Fg P) as [Sp [Mp [N [_ [_ Rows]]]]].
  assert (Zp : forall j, (j < order pa)%nat -> z_row pa j).
  { intros j J. rewrite N in J. destruct (Rows j J) as [D [L [U _]]].
    unfold z_row, lR, uR, dR. rewrite D, L, U. destruct (nth j flags false).
    + rewrite (proj2 B_zero), (proj2 kone_ok), Rabs_R0. lra.
    + exact (Z j J). }
  apply (solve_prefix_sign pa pp cp b x k Sp Mp F Zp Solve ltac:(lia)).
  - intros j J. assert (I : (j < order a)%nat) by lia.
    destruct (Rows j I) as [_ [_ [_ ->]]]. destruct (Prefix j J) as [Safe G].
    pose proof (proj1 (weak_pivots pa pp cp Sp Mp F (fun i H => proj2 (proj2 (Zp i H))) j ltac:(lia))) as Pp.
    destruct (nth j flags false) eqn:Held.
    + apply rn_nonneg. unfold Rdiv. apply Rmult_le_pos; [exact G | apply Rlt_le, Rinv_0_lt_compat; exact Pp].
    + destruct (Rle_lt_dec 0 (B (at_ rhs j))) as [Pos | Neg].
      * apply rn_nonneg. unfold Rdiv. apply Rmult_le_pos; [exact Pos | apply Rlt_le, Rinv_0_lt_compat; exact Pp].
      * destruct (factor_ok a ps cs Sh Fa) as [_ [_ Facts]].
        pose proof (proj1 (weak_pivots a ps cs Sh Fm Fa (fun i H => proj2 (proj2 (Z i H))) j I)) as P0.
        eapply Rle_trans; [exact (prefix_rhs_rounded _ _ (proj1 (Facts j I)) P0 Safe) |].
        apply rounded_le, div_nonpos_pivot_le; [lra | exact P0 |].
        apply (free_pivot_lower a ps cs pa pp cp flags Sh Fm Fa Sp Mp F N Z); [| exact I | exact Held].
        intros i H. destruct (Rows i H) as [D [L [U _]]]. auto.
  - rewrite N. exact Boundary.
Qed.

(** [y] need only be feasible, not an exact solution. [U] controls every
    iterate from above. [D] is needed only if the policy stops changing.
    These are real inequalities on the input and witnesses; no hypothesis
    refers to a policy visited, a successful iterate, or a check verdict. *)
Section Barriers.
Variables (a : matrix) (ps cs rhs obstacle : list f64) (X : R).
Variables (y U D : nat -> R) (C : nat -> bool) (k : nat).
Local Notation n := (order a).
Local Notation floor i := (B (at_ obstacle i)).
Local Notation rho i := (res_bound (rs a i) X).
Local Notation T i := (thresh a rhs X i).
Let r i := apply a y i - B (at_ rhs i).
Let neighbours i := Rabs (lR a i) * U (i-1)%nat + Rabs (uR a i) * U (S i).

Hypotheses (Sh : shaped a = true) (N : (0 < n)%nat) (Fm : finite_matrix a = true)
  (Fa : factor a = inr (ps, cs)) (Fr : all_finite rhs = true) (Fg : all_finite obstacle = true)
  (Z : forall i, (i < n)%nat -> z_row a i) (Mg : forall i, (i < n)%nat -> 0 < margin a i).
Hypothesis Scale : forall i, (i < n)%nat -> Rabs (floor i) <= X /\
  Rabs (B (at_ rhs i)) + rho i <= margin a i * X.
Hypothesis Upper : forall i, (i < n)%nat ->
  floor i <= y i /\ 0 <= U i /\ rho i - r i <= apply a U i.
Hypothesis Lower : forall i, (i < n)%nat -> 0 <= D i /\
  (C i = false -> T i + r i <= apply a D i).
Hypothesis Contact : forall i, (i < n)%nat -> C i = true ->
  y i = floor i /\ neighbours i + rho i < r i.
Hypothesis Gap : forall i, (i < n)%nat -> C i = false ->
  floor i <= y i - D i \/ ((i < k)%nat /\ floor i = 0).
Hypotheses (K : (k <= n)%nat) (Prefix : forall i, (i < k)%nat -> prefix_rhs (at_ rhs i) (at_ ps i) /\ 0 <= floor i)
  (Boundary : (0 < k < n)%nat -> 0 <= y k - D k).

Lemma barrier_compare (w : nat -> R) :
  (forall i, (i < n)%nat -> w i <= 0 \/ apply a w i <= 0) ->
  forall i, (i < n)%nat -> w i <= 0.
Proof.
  intros H i I. destruct (finite_max w n N) as [j [J Max]].
  apply Rle_trans with (w j); [apply Max; exact I |].
  destruct (H j J) as [Ok | Row]; [exact Ok |].
  pose proof (at_max a w j Sh Z J Max). pose proof (Mg j J). nra.
Qed.

(** A certificate that the *witness conditions* are impossible, not that the
    numerical solver fails. [s] supplies a lower bound on every possible X.
    The contact margin and the prefix sign condition both exclude row [j].
    Every remaining witness would need [y-D >= floor] there, whereas the
    comparison principle forces [y-D <= v] with [v j < floor j]. *)
Theorem barrier_witness_obstruction j s (v : nat -> R) :
  (j < n)%nat -> (s < n)%nat ->
  ~ prefix_rhs (at_ rhs j) (at_ ps j) ->
  apply a (fun i => floor i) j - B (at_ rhs j) <= res_bound (rs a j) (Rabs (floor s)) ->
  v j < floor j -> (forall i, (i < n)%nat -> i <> j -> floor i <= v i) ->
  (forall i, (i < n)%nat -> B (at_ rhs i) - thresh a rhs (Rabs (floor s)) i <= apply a v i) ->
  False.
Proof.
  intros J Srow Neg Small Dip Other Av.
  set (x0 := Rabs (floor s)) in *.
  assert (Xle : x0 <= X) by apply (Scale s Srow).
  assert (Mono : forall i, (i < n)%nat ->
    res_bound (rs a i) x0 <= rho i /\ thresh a rhs x0 i <= T i).
  { intros i I. pose proof (rs_nonneg a Z i I). destruct u_small, h_small.
    assert (M : forall c, 0 <= c -> c * x0 <= c * X) by (intros; apply Rmult_le_compat_l; assumption).
    unfold res_bound, thresh.
    pose proof (M (6*u*rs a i) ltac:(repeat apply Rmult_le_pos; lra)).
    pose proof (M (40*u*rs a i) ltac:(repeat apply Rmult_le_pos; lra)).
    pose proof (M (40*h*(1+rs a i)) ltac:(repeat apply Rmult_le_pos; lra)).
    pose proof (M (100*h*(1+rs a i)) ltac:(repeat apply Rmult_le_pos; lra)). split; lra. }
  (* At a designated contact the diagonal is fixed and the off-diagonals
     are nonpositive; replacing all neighbours by their floors maximizes r. *)
  assert (NotC : C j = false).
  { destruct (C j) eqn:Cj; [|reflexivity]. exfalso.
    destruct (Contact j J Cj) as [Y Margin]. destruct (Z j J) as [L [H _]].
    destruct (Upper (j-1)%nat ltac:(lia)) as [Yl [Ul _]].
    assert (Pl : lR a j * y (j-1)%nat <= lR a j * floor (j-1)%nat)
      by (apply Rmult_le_compat_neg_l; assumption).
    assert (Pu : uR a j * y (S j) <= uR a j * floor (S j) /\ 0 <= Rabs (uR a j) * U (S j)).
    { destruct (Nat.lt_ge_cases (S j) n) as [I | I].
      - destruct (Upper (S j) I) as [Yu [Uu _]]. split.
        + apply Rmult_le_compat_neg_l; assumption.
        + apply Rmult_le_pos; [apply Rabs_pos | assumption].
      - replace (uR a j) with 0 by (replace j with (n-1)%nat by lia; symmetry; apply upper_last; assumption).
        rewrite Rabs_R0. split; lra. }
    pose proof (Rmult_le_pos _ _ (Rabs_pos (lR a j)) Ul).
    destruct (Mono j J). unfold r, neighbours, apply in *. rewrite Y in Margin. lra. }
  assert (Below : y j - D j <= v j).
  { enough (y j - D j - v j <= 0) by lra.
    apply (barrier_compare (fun i => y i - D i - v i)); [| exact J].
    intros i I. destruct (Lower i I) as [Dn Ad]. destruct (C i) eqn:Ci.
    - left. rewrite (proj1 (Contact i I Ci)). specialize (Other i I ltac:(congruence)). lra.
    - right. rewrite !apply_minus. specialize (Ad eq_refl). specialize (Av i I).
      destruct (Mono i I). unfold r in Ad. lra. }
  destruct (Gap j J NotC) as [G | [InPrefix _]]; [lra |].
  exact (Neg (proj1 (Prefix j InPrefix))).
Qed.

Section Iterate.
Variables (flags : list bool) (x : list f64).
Hypothesis Ps : policy_solve a flags rhs obstacle = inr x.
Let z := candidate a x.
Let bounded := iterate_bounded a rhs obstacle X Sh N Fm Fr Fg Z Mg Scale flags x Ps.

Lemma free_error i : (i < n)%nat -> nth i flags false = false ->
  Rabs (row_residual a rhs x i) <= rho i.
Proof. intros I P. exact (free_row_residual a flags rhs obstacle x i X Sh Fm Fr Fg Z Ps I P bounded). Qed.

Lemma barrier_above i : (i < n)%nat -> z i <= y i + U i.
Proof.
  intro I. enough (z i - y i - U i <= 0) by lra.
  apply (barrier_compare (fun j => z j - y j - U j)); [| exact I].
  intros j J. destruct (Upper j J) as [Y [Un AU]]. destruct (nth j flags false) eqn:P.
  - left. unfold z. rewrite candidate_at by exact J. rewrite (pinned_value _ _ _ _ _ _ Sh Fm Fr Fg Ps J P). lra.
  - right. rewrite !apply_minus. pose proof (free_error j J P) as E. apply Rabs_le_inv in E.
    unfold row_residual in E. unfold r in AU. unfold z. lra.
Qed.

(** If a designated contact were at or above the floor, the upper bound
    on its neighbours would force a residual too large for a free row. *)
Lemma contact_surplus i : (i < n)%nat -> C i = true -> floor i <= B (at_ x i) ->
  rho i < row_residual a rhs x i.
Proof.
  intros I Ci Ge. destruct (Contact i I Ci) as [Y Sur]. destruct (Z i I) as [L [V Dom]].
  pose proof (barrier_above (i-1)%nat ltac:(lia)) as BL.
  assert (PL : lR a i * (y (i-1)%nat + U (i-1)%nat) <= lR a i * z (i-1)%nat)
    by (apply Rmult_le_compat_neg_l; assumption).
  assert (PV : uR a i * (y (S i) + U (S i)) <= uR a i * z (S i)).
  { destruct (Nat.lt_ge_cases (S i) n) as [J | J].
    - apply Rmult_le_compat_neg_l; [assumption | apply barrier_above; exact J].
    - replace i with (n-1)%nat by lia. rewrite upper_last by assumption. lra. }
  assert (Di : 0 <= dR a i) by (pose proof (Rabs_pos (lR a i)); pose proof (Rabs_pos (uR a i)); lra).
  assert (Dz : dR a i * y i <= dR a i * z i).
  { apply Rmult_le_compat_l; [assumption | unfold z; rewrite candidate_at, Y by exact I; assumption]. }
  unfold neighbours in Sur. rewrite (Rabs_left1 _ L), (Rabs_left1 _ V) in Sur.
  unfold row_residual, r, apply in *. fold z. lra.
Qed.

Lemma designated_takes i take : (i < n)%nat -> C i = true ->
  next_flag a ps cs rhs obstacle x i = inr take -> take = true.
Proof.
  intros I Ci. pose proof (TridiagonalPolicy.policy_solve_finite _ _ _ _ _ Ps i) as Fx.
  pose proof (at_finite _ i Fg) as Fo. unfold next_flag.
  destruct (nth i flags false) eqn:P.
  - pose proof (pinned_value _ _ _ _ _ _ Sh Fm Fr Fg Ps I P) as At.
    rewrite (proj2 (lf_eq_ok _ _ Fx Fo) At).
    assert (0 <= rho i).
    { unfold res_bound. pose proof (rs_nonneg a Z i I). pose proof (X_pos a rhs obstacle X Z Scale N).
      destruct u_small, h_small. apply Rplus_le_le_0_compat; repeat apply Rmult_le_pos; lra. }
    destruct (contact_passes a ps cs rhs obstacle Sh Fm Fa Fr x flags x i Ps I (lf_eq_refl_ _ Fx)
      ltac:(pose proof (contact_surplus i I Ci ltac:(lra)); lra)) as [-> | ->]; congruence.
  - assert (Lt : B (at_ x i) < floor i).
    { destruct (Rlt_le_dec (B (at_ x i)) (floor i)) as [Lt | Ge]; [exact Lt |].
      pose proof (contact_surplus i I Ci Ge). pose proof (free_error i I P) as E.
      apply Rabs_le_inv in E. lra. }
    rewrite (lf_eq_value _ _ Fx Fo ltac:(lra)), (proj2 (flt_value _ _ Fx Fo) Lt). congruence.
Qed.

(** At a fixed policy every designated contact is pinned, and every pinned
    row passes. All finite rows then have residual at least [-T]. *)
Lemma barrier_feasible :
  (forall i, (i < n)%nat -> C i = true -> nth i flags false = true) ->
  (forall i, (i < n)%nat -> - T i <= row_residual a rhs x i) ->
  forall i, (i < n)%nat -> floor i <= B (at_ x i).
Proof.
  intros Held Resid.
  assert (Below : forall i, (i < n)%nat -> y i - D i <= B (at_ x i)).
  { intros i I. pose proof (barrier_compare (fun j => y j - z j - D j)) as Comp.
    assert (W : y i - z i - D i <= 0).
    { apply Comp; [| exact I]. intros j J. destruct (Lower j J) as [Dn AD].
      destruct (C j) eqn:Cj.
      - left. unfold z. rewrite candidate_at by exact J.
        rewrite (pinned_value _ _ _ _ _ _ Sh Fm Fr Fg Ps J (Held j J Cj)), (proj1 (Contact j J Cj)). lra.
      - right. rewrite !apply_minus. specialize (AD eq_refl). specialize (Resid j J).
        unfold z, r, row_residual in *. lra. }
    unfold z in W. rewrite candidate_at in W by exact I. lra. }
  intros i I. destruct (C i) eqn:Ci.
  - rewrite (pinned_value _ _ _ _ _ _ Sh Fm Fr Fg Ps I (Held i I Ci)). lra.
  - destruct (Gap i I Ci) as [G | [Ik G]]; [specialize (Below i I); lra |].
    rewrite G. apply (policy_prefix_sign a ps cs flags rhs obstacle x k Sh Fm Fa Fr Fg Z Ps K Prefix); [| exact Ik].
    intros J. specialize (Below k J). specialize (Boundary ltac:(lia)). lra.
Qed.
End Iterate.

(** Only the contact comparison in [check_row] depends on the obstacle. *)
Lemma held_verdict x i : lf_eq (at_ x i) (at_ obstacle i) = true -> finite (at_ x i) ->
  check_row a ps cs rhs obstacle x i = check_row a ps cs rhs x x i.
Proof.
  intros At Fx. rewrite !check_row_named. cbv zeta. rewrite At, (lf_eq_refl_ _ Fx). reflexivity.
Qed.

Lemma fixed_policy flags releases x takes :
  policy_solve a flags rhs obstacle = inr x ->
  (forall i, (i < n)%nat -> C i = true -> nth i releases O = O) ->
  (forall i, (i < n)%nat -> next_flag a ps cs rhs obstacle x i = inr (nth i takes false)) ->
  same_flags (next_policy takes flags releases n) flags = true ->
  let check := check_rows (check_row a ps cs rhs obstacle x) (seq 0 n) in
  check = inl TdRange \/ (check = inr tt /\ first_below x obstacle n = None).
Proof.
  intros Ps Fresh Tk Same chk. pose proof (TridiagonalPolicy.policy_solve_finite _ _ _ _ _ Ps) as Fx.
  assert (Unchanged : forall i, (i < n)%nat ->
    nth i takes false && (nth i flags false || Nat.ltb (nth i releases O) policy_releases) = nth i flags false).
  { intros i I. rewrite <- (nth_next_policy a takes flags releases i I). exact (same_flags_nth _ _ Same i). }
  assert (Held : forall i, (i < n)%nat -> C i = true -> nth i flags false = true).
  { intros i I Ci. pose proof (Unchanged i I) as H.
    rewrite (designated_takes flags x Ps i _ I Ci (Tk i I)), (Fresh i I Ci) in H.
    destruct (nth i flags false); [reflexivity | discriminate]. }
  assert (Each : forall i, In i (seq 0 n) -> check_row a ps cs rhs obstacle x i = inr tt \/
    check_row a ps cs rhs obstacle x i = inl TdRange).
  { intros i In_. apply in_seq in In_. assert (I : (i<n)%nat) by lia.
    destruct (nth i flags false) eqn:P.
    - left. pose proof (Unchanged i I) as H. rewrite P in H. cbn [orb] in H. rewrite andb_true_r in H.
      specialize (Tk i I). rewrite H in Tk. unfold next_flag in Tk.
      assert (At : lf_eq (at_ x i) (at_ obstacle i) = true).
      { apply lf_eq_ok; [apply Fx | apply at_finite; exact Fg | exact (pinned_value _ _ _ _ _ _ Sh Fm Fr Fg Ps I P)]. }
      rewrite At in Tk. rewrite (held_verdict _ _ At (Fx i)).
      destruct (check_row a ps cs rhs x x i) as [[]|[]]; congruence.
    - exact (policy_free_row a ps cs rhs obstacle flags x i Sh Fm Fa Fr Fg Z Ps I P). }
  destruct (check_rows_only _ _ Each) as [Pass | Rg]; [right | left; exact Rg].
  split; [exact Pass |].
  assert (Resid : forall i, (i < n)%nat -> - T i <= row_residual a rhs x i).
  { intros i I. destruct (TridiagonalPolicy.checked_sound a ps cs rhs obstacle x i Sh Fm Fa Fr Fg
      (fun j _ => Fx j) I (check_rows_pass _ _ Pass i ltac:(apply in_seq; lia))) as [L _].
    pose proof (published_thresh a ps cs rhs obstacle X Sh N Fm Fa Z Scale x i I
      (iterate_bounded a rhs obstacle X Sh N Fm Fr Fg Z Mg Scale flags x Ps)). lra. }
  unfold first_below. destruct (find _ _) as [i|] eqn:F; [| reflexivity].
  apply find_some in F. destruct F as [I Lt]. apply in_seq in I.
  apply (flt_value _ _ (Fx i) (at_finite _ i Fg)) in Lt.
  pose proof (barrier_feasible flags x Ps Held Resid i ltac:(lia)). lra.
Qed.

Local Notation succeeds op := ((exists v : list f64 * nat, op = inr v) \/ op = inl TdRange).

Lemma barrier_loop : forall fuel count refused flags releases,
  valid a flags releases -> (forall j, (j < n)%nat -> C j = true -> nth j releases O = O) ->
  (left_total a flags releases < fuel)%nat ->
  succeeds (policy_loop fuel count refused a ps cs rhs obstacle flags releases).
Proof.
  induction fuel as [|fuel IH]; intros count refused flags rel V Fresh Budget; [lia |].
  cbn [policy_loop]. destruct (policy_solve a flags rhs obstacle) as [err|x] eqn:Ps; cbn [bind].
  { right. rewrite (policy_solve_errors _ _ _ _ _ Ps). reflexivity. }
  cbv zeta.
  set (chk := check_rows (check_row a ps cs rhs obstacle x) (seq 0 n)).
  set (below := first_below x obstacle n).
  assert (Continue : forall row, ~(chk = inr tt /\ below = None) -> chk <> inl TdRange ->
    succeeds (let? takes := collect (next_flag a ps cs rhs obstacle x) (seq 0 n) in
      let next := next_policy takes flags rel n in
      if same_flags next flags then inl (TdNotComplementary row)
      else policy_loop fuel (S count) row a ps cs rhs obstacle next (next_releases flags next rel n))).
  { intros row Failed NoRange. destruct (collect _ _) as [err|takes] eqn:Collect; cbn [bind].
    - right. rewrite (collect_errors _ _ err (next_flag_errors a ps cs rhs obstacle x) Collect). reflexivity.
    - destruct (collect_at a N _ false _ _ _ Collect) as [_ Tk]. cbn [Nat.add] in Tk.
      set (next := next_policy takes flags rel n).
      destruct (same_flags next flags) eqn:Sf.
      + exfalso. destruct (fixed_policy flags rel x takes Ps Fresh Tk Sf); contradiction.
      + destruct (step_lowers a N takes flags rel V) as [V' Decrease]. fold next in V', Decrease.
        apply IH; [exact V' | | specialize (Decrease Sf); lia].
        intros i I Ci. rewrite (nth_next_releases a _ _ _ i I), (Fresh i I Ci).
        destruct (nth i flags false) eqn:Pi; [| reflexivity].
        unfold next. rewrite nth_next_policy by exact I.
        rewrite Pi, (designated_takes flags x Ps i _ I Ci (Tk i I)). reflexivity. }
  destruct chk as [err|[]] eqn:Check.
  - unfold chk in Check. destruct (check_rows_errors _ _ _ _ _ _ _ _ Check) as [-> | [row ->]].
    + right; reflexivity.
    + apply Continue; congruence || intros [? _]; congruence.
  - destruct below as [row|] eqn:Bw.
    + apply Continue; congruence || intros [_ ?]; congruence.
    + left. eexists. reflexivity.
Qed.

Theorem barrier_policy_succeeds : length rhs = n -> length obstacle = n ->
  succeeds (solve_obstacle_policy a ps cs rhs obstacle).
Proof.
  intros Lr Lg. unfold solve_obstacle_policy.
  destruct (solve_obstacle a ps cs rhs obstacle) as [err|[x verdict]] eqn:So.
  - right. rewrite (solve_obstacle_errors _ _ _ _ _ Fr Fg _ Lr Lg So). reflexivity.
  - destruct verdict as [err|[]]; [| left; eexists; reflexivity].
    destruct (solve_obstacle_parts _ _ _ _ _ _ _ So) as [_ [_ [_ [_ [_ Vd]]]]].
    destruct (check_rows_errors _ _ _ _ _ _ _ _ (eq_sym Vd)) as [->|[row ->]]; [right; reflexivity |].
    apply barrier_loop.
    + split; [unfold contacts; rewrite map_length, seq_length; reflexivity |].
      intros i I. rewrite nth_repeat. unfold policy_releases. lia.
    + intros i I Ci. apply nth_repeat.
    + pose proof (left_total_bound a N (contacts x obstacle n) (repeat O n)).
      unfold policy_limit. pose proof (Nat.le_max_r policy_solves (2 * policy_releases * n + 1)). lia.
Qed.
End Barriers.
