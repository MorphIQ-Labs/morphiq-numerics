(** Sign protection at zero obstacles (#437). No separation from zero is
    needed on a nonnegative prefix, provided backward substitution starts
    from a nonnegative boundary. This alone does not prove loop success. *)
From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64.
Require Import TridiagonalOps TridiagonalProofs TridiagonalObstacle TridiagonalPolicySuccess.
Require TridiagonalPolicy.
Import ListNotations.
Open Scope R_scope.

Lemma rounded_nonpositive v : v <= 0 -> rndF v <= 0.
Proof.
  intro V. pose proof (rn_nonneg (-v) ltac:(lra)) as H.
  rewrite round_NE_opp_ne in H. lra.
Qed.

(** The ordinary Thomas recurrence, on a (possibly already pinned) matrix. *)
Lemma solve_prefix_sign a ps cs rhs x k :
  shaped a = true -> finite_matrix a = true -> factor a = inr (ps, cs) ->
  (forall j, (j < order a)%nat -> z_row a j) ->
  solve a ps cs rhs = inr x -> (k <= order a)%nat ->
  (forall j, (j < k)%nat -> 0 <= B (at_ rhs j)) ->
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
  assert (Y : forall j, (j < k)%nat -> 0 <= B (at_ ys j)).
  { induction j as [|j IH]; intros J;
      match goal with |- 0 <= B (at_ ys ?i) =>
        assert (I : (i < order a)%nat) by lia;
        destruct (Facts i I) as [Fp [Np _]];
        destruct (row_forward a ps rhs ys i Sh Lr Lp Fw I Fp Np) as [_ ->];
        destruct (W i I) as [P _];
        apply rn_nonneg; unfold Rdiv; apply Rmult_le_pos;
        [apply rn_nonneg | apply Rlt_le, Rinv_0_lt_compat; exact P]
      end.
    - cbn [lo_of prev_of]. rewrite (proj2 B_zero), Rmult_0_l.
      pose proof (rounded_nonpositive 0 ltac:(lra)). specialize (Rhs O J). lra.
    - pose proof (IH ltac:(lia)) as Prev.
      assert (Lo : B (lo_of a (S j)) <= 0) by exact (proj1 (Z _ I)).
      assert (R : rndF (B (lo_of a (S j)) * B (prev_of ys (S j))) <= 0)
        by (apply rounded_nonpositive; cbn [prev_of]; nra).
      specialize (Rhs _ J). lra. }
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

Theorem policy_prefix_sign a flags rhs obstacle x k :
  shaped a = true -> finite_matrix a = true ->
  all_finite rhs = true -> all_finite obstacle = true ->
  (forall j, (j < order a)%nat -> z_row a j) ->
  policy_solve a flags rhs obstacle = inr x -> (k <= order a)%nat ->
  (forall j, (j < k)%nat -> 0 <= B (at_ rhs j) /\ 0 <= B (at_ obstacle j)) ->
  ((k < order a)%nat -> 0 <= B (at_ x k)) ->
  forall i, (i < k)%nat -> 0 <= B (at_ x i).
Proof.
  intros Sh Fm Fr Fg Z Ps K Prefix Boundary.
  unfold policy_solve in Ps. destruct (pinned a flags rhs obstacle) as [pa b] eqn:P.
  destruct (factor pa) as [e|[ps cs]] eqn:F; [discriminate |].
  destruct (solve pa ps cs b) as [e|z] eqn:Solve; [discriminate |]. injection Ps as ->.
  destruct (pinned_parts _ _ _ _ _ _ Sh Fm Fr Fg P) as [Sp [Mp [N [_ [_ Rows]]]]].
  apply (solve_prefix_sign pa ps cs b x k Sp Mp F).
  - intros j J. rewrite N in J. destruct (Rows j J) as [D [L [U _]]].
    unfold z_row, lR, uR, dR. rewrite D, L, U. destruct (nth j flags false).
    + rewrite (proj2 B_zero), (proj2 kone_ok), Rabs_R0. lra.
    + exact (Z j J).
  - exact Solve.
  - lia.
  - intros j J. destruct (Rows j ltac:(lia)) as [_ [_ [_ ->]]]. destruct (Prefix j J).
    destruct (nth j flags false); assumption.
  - rewrite N. exact Boundary.
Qed.
