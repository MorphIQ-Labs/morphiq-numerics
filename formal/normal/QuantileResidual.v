(** Quantile polynomial certificate, independent of a choice of polynomial.
    H = phi(P) P' / (-g'), L = ln H, D = L' = residual/P'.
    The two integration constants are separate premises: bounding a
    derivative alone cannot locate the desired inverse. *)
From Coq Require Import Reals Lra Psatz.
From Flocq Require Import Core.
Open Scope R_scope.

Lemma quantile_exp_tangent x : 1 + x <= exp x.
Proof.
  destruct (Req_dec x 0) as [->|N].
  - rewrite exp_0; lra.
  - left; now apply exp_ineq1.
Qed.

Lemma quantile_log_bound x :
  0 < x -> Rabs (x - 1) <= /2^100 -> Rabs (ln x) <= /2^99.
Proof.
  intros X E. apply Rabs_le_inv in E.
  pose proof (quantile_exp_tangent (ln x)) as A. rewrite exp_ln in A by exact X.
  pose proof (quantile_exp_tangent (- ln x)) as B.
  rewrite exp_Ropp, exp_ln in B by exact X.
  assert (C : (1 - ln x)*x <= 1).
  { apply Rle_trans with (/x * x).
    - apply Rmult_le_compat_r; lra.
    - rewrite Rinv_l by lra; lra. }
  apply Rabs_le. split; [nra | lra].
Qed.

Theorem quantile_residual_transfer (H D : R -> R) r :
  0 < r <= 3/2 ->
  Rabs (H 0 - 1) <= /2^100 ->
  (forall t, -r <= t <= r -> 0 < H t) ->
  (forall t, -r <= t <= r -> derivable_pt_lim (fun x => ln (H x)) t (D t)) ->
  (forall t, -r <= t <= r -> Rabs (D t) <= /2^66) ->
  forall t, -r <= t <= r -> Rabs (H t - 1) <= /2^64.
Proof.
  intros R A Pos Der Bound t T.
  pose proof (quantile_log_bound (H 0) (Pos 0 ltac:(lra)) A) as Z.
  assert (L : Rabs (ln (H t) - ln (H 0)) <= r / 2^66).
  { destruct (Rtotal_order t 0) as [lt | [eq | gt]].
    - destruct (MVT_cor2 (fun x => ln (H x)) D t 0 lt
        (fun c C => Der c ltac:(lra))) as [c [E C]].
      rewrite Rabs_minus_sym, E, Rabs_mult, (Rabs_pos_eq (0-t)) by lra.
      pose proof (Bound c ltac:(lra)). nra.
    - subst t. rewrite Rminus_diag_eq by reflexivity. rewrite Rabs_R0. lra.
    - destruct (MVT_cor2 (fun x => ln (H x)) D 0 t gt
        (fun c C => Der c ltac:(lra))) as [c [E C]].
      rewrite E, Rabs_mult, (Rabs_pos_eq (t-0)) by lra.
      pose proof (Bound c ltac:(lra)). nra. }
  apply Rabs_le_inv in Z, L.
  pose proof (quantile_exp_tangent (ln (H t))) as Lower.
  pose proof (quantile_exp_tangent (-ln (H t))) as Upper.
  specialize (Pos t T). rewrite exp_ln in Lower by exact Pos.
  rewrite exp_Ropp, exp_ln in Upper by exact Pos.
  assert (U : (1 - ln (H t))*H t <= 1).
  { replace (1 - ln (H t)) with (1 + - ln (H t)) by ring.
    apply Rle_trans with (/H t * H t).
    - apply Rmult_le_compat_r; lra.
    - rewrite Rinv_l by lra; lra. }
  apply Rabs_le. split; [lra | nra].
Qed.

Lemma quantile_comparison (F G H D : R -> R) a b k :
  a <= b ->
  (forall t, a <= t <= b -> derivable_pt_lim F t (H t * D t)) ->
  (forall t, a <= t <= b -> derivable_pt_lim G t (D t)) ->
  (forall t, a <= t <= b -> (H t - k)*D t <= 0) ->
  F b - k * G b <= F a - k * G a.
Proof.
  intros L DF DG Bound. destruct L as [L| ->]; [|lra].
  destruct (MVT_cor2 (fun t => F t - k * G t) (fun t => H t * D t - k * D t)
            a b L) as [c [E C]].
  - intros c C. exact (derivable_pt_lim_minus F (mult_real_fct k G) c _ _
      (DF c C) (derivable_pt_lim_scal G k c _ (DG c C))).
  - specialize (Bound c ltac:(lra)).
    assert ((H c * D c - k * D c)*(b-a) <= 0).
    { replace (H c * D c - k * D c) with ((H c - k)*D c) by ring.
      nra. }
    lra.
Qed.

(** Integrate from the small-probability end. No exp(cell width)
    amplification, even on the widest tail cells. *)
Theorem quantile_tail_transfer (F G H D : R -> R) t r eps :
  t <= r -> 0 <= eps ->
  (forall x, t <= x <= r -> derivable_pt_lim F x (H x * D x)) ->
  (forall x, t <= x <= r -> derivable_pt_lim G x (D x)) ->
  (forall x, t <= x <= r -> D x <= 0) ->
  (forall x, t <= x <= r -> Rabs (H x - 1) <= eps) ->
  Rabs (F r - G r) <= eps * G r ->
  Rabs (F t - G t) <= eps * G t.
Proof.
  intros T E DF DG Neg B A. apply Rabs_le_inv in A.
  pose proof (quantile_comparison F G H D t r (1-eps) T DF DG) as L.
  assert (BL : forall x, t <= x <= r -> (H x - (1-eps))*D x <= 0).
  { intros x X. specialize (Neg x X). specialize (B x X). apply Rabs_le_inv in B.
    nra. }
  specialize (L BL).
  pose proof (quantile_comparison (fun x => -F x) G (fun x => -H x) D t r
    (-(1+eps)) T) as U.
  assert (DU : forall x, t <= x <= r -> derivable_pt_lim (fun x => - F x) x (-H x * D x)).
  { intros x X. rewrite Ropp_mult_distr_l_reverse.
    exact (derivable_pt_lim_opp F x _ (DF x X)). }
  assert (BU : forall x, t <= x <= r -> (-H x - -(1+eps))*D x <= 0).
  { intros x X. specialize (Neg x X). specialize (B x X). apply Rabs_le_inv in B.
    nra. }
  specialize (U DU DG BU). apply Rabs_le; split; nra.
Qed.

Theorem quantile_center_transfer (F G H : R -> R) t h eps anchor :
  0 < h -> 0 <= eps ->
  (forall x, Rabs x <= Rabs t -> derivable_pt_lim F x (H x * -h)) ->
  (forall x, Rabs x <= Rabs t -> derivable_pt_lim G x (-h)) ->
  (forall x, Rabs x <= Rabs t -> Rabs (H x - 1) <= eps) ->
  Rabs (F 0 - G 0) <= anchor ->
  Rabs (F t - G t) <= anchor + h * Rabs t * eps.
Proof.
  intros P E DF DG B A.
  assert (Der : forall x, Rabs x <= Rabs t ->
      derivable_pt_lim (fun y => F y - G y) x (H x * -h - -h)).
  { intros x X. exact (derivable_pt_lim_minus F G x _ _ (DF _ X) (DG _ X)). }
  assert (Diff : Rabs ((F t - G t) - (F 0 - G 0)) <= h * Rabs t * eps).
  { destruct (Rtotal_order t 0) as [N | [Z | T]].
    - assert (Inside : forall x, t <= x <= 0 -> Rabs x <= Rabs t).
      { intros x X. rewrite !Rabs_left1 by lra; lra. }
      destruct (MVT_cor2 _ (fun x => H x * -h - -h) t 0 N
        (fun x X => Der x (Inside x X))) as [c [V C]].
      rewrite Rabs_minus_sym, V. replace (H c * -h - -h) with ((H c-1)* -h) by ring.
      rewrite !Rabs_mult, Rabs_Ropp, (Rabs_pos_eq h), (Rabs_pos_eq (0-t)),
        (Rabs_left t) by lra.
      pose proof (Rmult_le_compat_r (h * -t) _ _ ltac:(nra) (B c (Inside c ltac:(lra)))).
      nra.
    - subst t. rewrite Rminus_diag_eq by reflexivity. rewrite !Rabs_R0. lra.
    - assert (Inside : forall x, 0 <= x <= t -> Rabs x <= Rabs t).
      { intros x X. rewrite !Rabs_pos_eq by lra; lra. }
      destruct (MVT_cor2 _ (fun x => H x * -h - -h) 0 t T
        (fun x X => Der x (Inside x X))) as [c [V C]].
      rewrite V. replace (H c * -h - -h) with ((H c-1)* -h) by ring.
      rewrite !Rabs_mult, Rabs_Ropp, (Rabs_pos_eq h), (Rabs_pos_eq (t-0)),
        (Rabs_pos_eq t) by lra.
      pose proof (Rmult_le_compat_r (h * t) _ _ ltac:(nra) (B c (Inside c ltac:(lra)))).
      nra. }
  apply Rabs_le_inv in Diff, A. apply Rabs_le; split; lra.
Qed.

(** Transfer from probability to a root by a lower bound on the slope
    between the two arguments. In the tail apply this to ln Q (slope
    magnitude > 1), not to Q, which can itself be subnormal. *)
Theorem quantile_root_transfer (f d : R -> R) a b slope :
  0 < slope ->
  (forall x, Rmin a b <= x <= Rmax a b ->
    derivable_pt_lim f x (d x) /\ slope <= Rabs (d x)) ->
  slope * Rabs (b-a) <= Rabs (f b-f a).
Proof.
  intros S H.
  destruct (Rtotal_order a b) as [A | [E|B]].
  - rewrite Rmin_left, Rmax_right in H by lra.
    destruct (MVT_cor2 f d a b A (fun x X => proj1 (H x X))) as [x [M X]].
    rewrite M, Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos |].
    exact (proj2 (H x ltac:(lra))).
  - subst b. rewrite !Rminus_diag_eq by reflexivity. rewrite Rabs_R0. lra.
  - rewrite Rmin_right, Rmax_left in H by lra.
    destruct (MVT_cor2 f d b a B (fun x X => proj1 (H x X))) as [x [M X]].
    rewrite (Rabs_minus_sym (f b) (f a)), M, Rabs_mult, (Rabs_minus_sym b a).
    apply Rmult_le_compat_r; [apply Rabs_pos |].
    exact (proj2 (H x ltac:(lra))).
Qed.

Theorem quantile_log_probability y q :
  0 < q -> Rabs (y-q) <= /2^64 * q -> Rabs (ln y - ln q) <= /2^63.
Proof.
  intros Q E. apply Rabs_le_inv in E.
  assert (Y : 0 < y) by lra.
  assert (L : 0 < y / q) by (apply Rdiv_lt_0_compat; lra).
  replace (ln y - ln q) with (ln (y/q)).
  2: { unfold Rdiv. rewrite ln_mult, ln_Rinv by (try apply Rinv_0_lt_compat; lra).
       ring. }
  pose proof (quantile_exp_tangent (ln (y/q))) as A.
  pose proof (quantile_exp_tangent (- ln (y/q))) as B.
  rewrite exp_ln in A by exact L.
  rewrite exp_Ropp, exp_ln in B by exact L.
  assert (U : y/q <= 1 + /2^64).
  { apply Rmult_le_reg_r with q; [lra|].
    replace (y/q*q) with y by (field; lra). lra. }
  assert (V : /(y/q) <= 1 + /2^63).
  { replace (/(y/q)) with (q/y) by (field; lra).
    apply Rmult_le_reg_r with y; [lra|].
    replace (q/y*y) with q by (field; lra). lra. }
  apply Rabs_le; split; lra.
Qed.
