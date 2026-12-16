(** When policy iteration's iterate passes the check
    ([solve_obstacle_policy_into], docs/tridiagonal.md, "Policy iteration").

    Proved here, on the transcription in [TridiagonalOps.v], for a matrix whose
    off-diagonals are nonpositive and whose every row is weakly dominant with a
    nonnegative diagonal ([z_row]; with strict dominance, an M-matrix):

    - [policy_free_row]: on every row a policy leaves free, the complementarity
      check accepts the policy solve's iterate or reports [Range];
    - [policy_refusal_pinned]: so where the check refuses an iterate, the refused
      row is one the policy pins.

    The iterate is solved with the pinned system's factorization and checked
    with the original's; on a Z-matrix the two agree on a free row's [|L||U|]
    up to rounding ([pinned_M], [pinned_S]), and the free row's residual
    ([TridiagonalObstacle.residual_unraised]) fits the original's bound
    ([free_row_admitted]).

    Not proved here: that policy iteration reaches a policy the check accepts.
    This is the first step of that argument (#437). *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits Relative.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings UlpOps RoundingCore.
Require Import Exp2 LnEntry IntervalOps TridiagonalOps TridiagonalProofs TridiagonalObstacle.
Require TridiagonalPolicy.
Import ListNotations.
Open Scope R_scope.

Local Instance prec_53_policy_success : Prec_gt_0 53 := eq_refl.

(** * One free row, over the reals

    The check evaluates the iterate's residual and its bound with the original
    factorization ([p], [c1], [c2]); the iterate comes from the pinned one
    ([p'], [c1'], [c2'], forward values [y1], [y2]). On a free row the two
    systems share the row's coefficients and right-hand side. *)
Section Transfer.
Variables lo di up b : R.
Variables p' c1' c2' t' s w y1 y2 x1 x2 x3 : R.
Variables p c1 c2 t : R.
Hypothesis Ht' : t' = rndF (lo * c1').
Hypothesis Hp' : p' = rndF (di - t').
Hypothesis Hc' : Rabs (c2' - up / p') <= u * Rabs c2' + h.
Hypothesis Hs : s = rndF (lo * y1).
Hypothesis Hw : w = rndF (b - s).
Hypothesis Hy : y2 = rndF (w / p').
Hypothesis Ht : t = rndF (lo * c1).
Hypothesis Hp : p = rndF (di - t).
Hypothesis Hc : Rabs (c2 - up / p) <= u * Rabs c2 + h.
(** The signs of a Z-matrix and of its pinned factorization. *)
Hypothesis Slo : lo <= 0.
Hypothesis Sup : up <= 0.
Hypothesis Pp' : 0 < p'.
Hypothesis Pp : 0 < p.
Hypothesis Sc1' : c1' <= 0.
Hypothesis Sc2' : c2' <= 0.
Hypothesis Bc1 : Rabs c1 <= 1.

Let Np' : p' <> 0. Proof. lra. Qed.
Let Np : p <> 0. Proof. lra. Qed.

Let Mo := M lo p c1 c2 x1 x2 x3.
Let Mp := M lo p' c1' c2' x1 x2 x3.
Let So := S_ lo p x1 x2 x3.
Let Sp := S_ lo p' x1 x2 x3.

Let small : forall z, 0 <= z -> u * z <= / 1000000 * z.
Proof. intros z Z0. destruct u_small. apply Rmult_le_compat_r; assumption. Qed.

(** The pinned row's [|l||c1'| + p'] and [p'|c2'|]: its [|A|] entries, up to rounding. *)
Lemma pinned_entries :
  (1 - u) * (Rabs lo * Rabs c1' + p') <= di + 2 * h /\ (1 - u) * (p' * Rabs c2') <= Rabs up + h * p'.
Proof.
  pose proof (di_error lo di p' c1' t' Ht' Hp') as D.
  pose proof (up_error up p' c2' Hc' Np') as U.
  rewrite (Rabs_left1 lo Slo), (Rabs_left1 c1' Sc1') in *.
  rewrite (Rabs_pos_eq p') in * by lra. rewrite (Rabs_left1 c2' Sc2') in *. rewrite (Rabs_left1 up Sup).
  apply Rabs_le_inv in D. apply Rabs_le_inv in U. split; nra.
Qed.

(** On a Z-row the pinned [|L||U||x|] is the row's [|A||x|], up to rounding,
    and so the original's. *)
Lemma pinned_M : (1 - u) * Mp <= (1 + u) * Mo + 4 * (h * So) + h * Sp.
Proof.
  destruct pinned_entries as [E1 E2]. destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  pose proof (coefficient_terms lo di up p c1 c2 t x1 x2 x3 Ht Hp Hc Np) as C.
  fold Mo in C. fold So in C.
  pose proof (scale_terms lo p x1 x2 x3) as T. fold So in T.
  pose proof (scale_terms lo p' x1 x2 x3) as T'. fold Sp in T'.
  pose proof (Rabs_pos x1) as A1. pose proof (Rabs_pos x2) as A2. pose proof (Rabs_pos x3) as A3.
  pose proof (Rabs_pos lo) as Al. pose proof (Rabs_pos c1') as C1. pose proof (Rabs_pos c2') as C2.
  rewrite !Rabs_mult in C. rewrite (Rabs_pos_eq p') in T' by lra.
  assert (D2 : (1 - u) * (Rabs lo * Rabs c1' + p') * Rabs x2 <= (di + 2 * h) * Rabs x2)
    by (apply Rmult_le_compat_r; assumption).
  assert (D3 : (1 - u) * (p' * Rabs c2') * Rabs x3 <= (Rabs up + h * p') * Rabs x3)
    by (apply Rmult_le_compat_r; assumption).
  assert (Dd : di * Rabs x2 <= Rabs di * Rabs x2) by (apply Rmult_le_compat_r; [assumption | apply Rle_abs]).
  assert (L1 : (1 - u) * (Rabs lo * Rabs x1) <= Rabs lo * Rabs x1).
  { pose proof (Rmult_le_pos _ _ Al A1). nra. }
  pose proof (Rmult_le_pos _ _ Al A1). pose proof (Rmult_le_pos _ _ (Rlt_le _ _ Pp) A3).
  pose proof (Rmult_le_pos _ _ (Rlt_le _ _ Pp) A2). pose proof (Rmult_le_pos _ _ (Rlt_le _ _ Pp') A2).
  pose proof (Rabs_pos p).
  assert (X2 : Rabs x2 <= So) by (rewrite (Rabs_pos_eq p) in T by lra; lra).
  assert (X3 : p' * Rabs x3 <= Sp) by lra.
  assert (G2 : 2 * h * Rabs x2 <= 2 * (h * So)).
  { replace (2 * h * Rabs x2) with (2 * (h * Rabs x2)) by ring.
    apply Rmult_le_compat_l; [lra | apply Rmult_le_compat_l; lra]. }
  assert (G3 : h * p' * Rabs x3 <= h * Sp).
  { rewrite Rmult_assoc. apply Rmult_le_compat_l; lra. }
  unfold Mp, M, M1, M2. rewrite (Rabs_pos_eq p') by lra. nra.
Qed.

(** The pinned pivot exceeds the original by at most the lower coefficient. *)
Lemma pinned_S : Sp <= (2 + 4 * u) * So + 5 * (h * So).
Proof.
  destruct pinned_entries as [E1 _]. destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  pose proof (di_error lo di p c1 t Ht Hp) as D. apply Rabs_le_inv in D.
  pose proof (Rabs_pos lo) as Al. pose proof (Rabs_pos c1) as C1. pose proof (Rabs_pos c1') as C1'.
  rewrite (Rabs_pos_eq p) in D by lra.
  assert (Lc0 : Rabs lo * Rabs c1 <= Rabs lo).
  { rewrite <- (Rmult_1_r (Rabs lo)) at 2. apply Rmult_le_compat_l; assumption. }
  assert (Lc : lo * c1 <= Rabs lo) by (pose proof (Rle_abs (lo * c1)); rewrite Rabs_mult in *; lra).
  assert (Lu : u * (Rabs lo * Rabs c1) <= u * Rabs lo) by (apply Rmult_le_compat_l; lra).
  assert (Di : di <= (1 + u) * (p + Rabs lo) + 2 * h) by lra.
  assert (Lp0 : 0 <= Rabs lo * Rabs c1') by (apply Rmult_le_pos; assumption).
  assert (Lp' : u * (Rabs lo * Rabs c1') <= / 1000000 * (Rabs lo * Rabs c1')) by (apply small; exact Lp0).
  assert (P1 : (1 - u) * p' <= (1 + u) * (p + Rabs lo) + 4 * h) by lra.
  assert (Q : 0 <= (1 + u) * (p + Rabs lo) + 4 * h) by (pose proof (Rmult_le_pos u (p + Rabs lo)); lra).
  (* [p' <= Z / (1 - u) <= (1 + 2u) Z] *)
  assert (P2 : p' <= (1 + 2 * u) * ((1 + u) * (p + Rabs lo) + 4 * h)).
  { set (Z := (1 + u) * (p + Rabs lo) + 4 * h) in *.
    assert (W : (1 - u) * p' <= (1 - u) * ((1 + 2 * u) * Z)).
    { apply Rle_trans with (1 := P1).
      replace ((1 - u) * ((1 + 2 * u) * Z)) with (Z + u * ((1 - 2 * u) * Z)) by ring.
      assert (0 <= u * ((1 - 2 * u) * Z)) by (apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]). lra. }
    apply Rmult_le_reg_l with (1 - u); lra. }
  assert (P3 : p' <= (1 + 4 * u) * (p + Rabs lo) + 5 * h).
  { assert (E : (1 + 2 * u) * ((1 + u) * (p + Rabs lo) + 4 * h)
              = (1 + 3 * u) * (p + Rabs lo) + 2 * u * (u * (p + Rabs lo)) + 4 * h + 8 * (u * h)) by ring.
    assert (0 <= p + Rabs lo) by lra.
    assert (u * (u * (p + Rabs lo)) <= / 1000000 * (u * (p + Rabs lo))) by (apply small; apply Rmult_le_pos; lra).
    assert (u * h <= / 1000000 * h) by (apply small; lra).
    assert (0 <= u * (p + Rabs lo)) by (apply Rmult_le_pos; lra).
    lra. }
  set (X := 1 + Rabs x1 + Rabs x2 + Rabs x3).
  assert (X1 : 1 <= X) by (unfold X; pose proof (Rabs_pos x1); pose proof (Rabs_pos x2); pose proof (Rabs_pos x3); lra).
  assert (K : 1 + Rabs lo + p' <= (2 + 4 * u) * (1 + Rabs lo + p) + 5 * h).
  { assert (0 <= u * (1 + Rabs lo + p)) by (apply Rmult_le_pos; lra). lra. }
  assert (EX : So = (1 + Rabs lo + p) * X) by (unfold So, S_, X; rewrite (Rabs_pos_eq p) by lra; reflexivity).
  assert (EX' : Sp = (1 + Rabs lo + p') * X) by (unfold Sp, S_, X; rewrite (Rabs_pos_eq p') by lra; reflexivity).
  rewrite EX, EX'. assert (G : 1 <= 1 + Rabs lo + p) by lra.
  apply Rle_trans with (((2 + 4 * u) * (1 + Rabs lo + p) + 5 * h) * X); [apply Rmult_le_compat_r; lra |].
  assert (h * X <= h * ((1 + Rabs lo + p) * X)).
  { apply Rmult_le_compat_l; [lra |]. rewrite <- (Rmult_1_l X) at 1. apply Rmult_le_compat_r; lra. }
  lra.
Qed.

(** The check's evaluation, with the original factorization. *)
Variables a1 a2 a3 s1 s2 rr : R.
Hypothesis Ha1 : a1 = rndF (lo * x1).
Hypothesis Ha2 : a2 = rndF (di * x2).
Hypothesis Ha3 : a3 = rndF (up * x3).
Hypothesis Hs1 : s1 = rndF (a1 + a2).
Hypothesis Hs2 : s2 = rndF (s1 + a3).
Hypothesis Hrr : rr = rndF (s2 - b).
Variables k1 k2 k3 k4 k5 k6 fac k7 ro m0 ms n1 n2 ss e1 al : R.
Hypothesis Hk1 : k1 = rndF (Rabs c1 * Rabs x2).
Hypothesis Hk2 : k2 = rndF (Rabs x1 + k1).
Hypothesis Hk3 : k3 = rndF (Rabs lo * k2).
Hypothesis Hk4 : k4 = rndF (Rabs c2 * Rabs x3).
Hypothesis Hk5 : k5 = rndF (Rabs x2 + k4).
Hypothesis Hk6 : k6 = rndF (Rabs p * k5).
Hypothesis Hfac : fac = rndF (k3 + k6).
Hypothesis Hk7 : k7 = rndF (fac + Rabs b).
Hypothesis Hro : ro = rndF (10 * u * k7).
Hypothesis Hm0 : m0 = rndF (1 + Rabs lo).
Hypothesis Hms : ms = rndF (m0 + Rabs p).
Hypothesis Hn1 : n1 = rndF (1 + Rabs x1).
Hypothesis Hn2 : n2 = rndF (n1 + Rabs x2).
Hypothesis Hss : ss = rndF (n2 + Rabs x3).
Hypothesis He1 : e1 = rndF (16 * h * ms).
Hypothesis Hal : al = rndF (e1 * ss).

(** A free row whose pinned back substitution raised nothing passes the check's
    relative test with the allowance: [|rr| <= ro + al]. *)
Theorem free_row_admitted : unraised y1 c1' x1 x2 -> unraised y2 c2' x2 x3 -> Rabs rr <= ro + al.
Proof.
  intros U1 U2.
  pose proof (residual_unraised lo di up b p' c1' c2' t' s w y1 y2 x1 x2 x3 Ht' Hp' Hc' Hs Hw Hy Np' U1 U2) as R.
  fold Mp Sp in R.
  pose proof (residual_evaluation lo di up b p c1 c2 t x1 x2 x3 Ht Hp Hc Np a1 a2 a3 s1 s2 rr
    Ha1 Ha2 Ha3 Hs1 Hs2 Hrr) as E. fold Mo So in E.
  destruct (relative_bounds lo b p c1 c2 x1 x2 x3 k1 k2 k3 k4 k5 k6 fac k7 ro
    Hk1 Hk2 Hk3 Hk4 Hk5 Hk6 Hfac Hk7 Hro) as [Ro _]. fold Mo So in Ro.
  destruct (allowance_bounds lo p x1 x2 x3 m0 ms n1 n2 ss e1 al Hm0 Hms Hn1 Hn2 Hss He1 Hal) as [Al _].
  fold So in Al.
  pose proof pinned_M as PM. pose proof pinned_S as PS.
  destruct u_small as [Up Us], h_small as [Hp0 Hs0].
  pose proof (M_nonneg lo p' c1' c2' x1 x2 x3) as NMp. fold Mp in NMp.
  pose proof (M_nonneg lo p c1 c2 x1 x2 x3) as NMo. fold Mo in NMo.
  pose proof (hS_nonneg lo p x1 x2 x3) as NSo. fold So in NSo.
  pose proof (hS_nonneg lo p' x1 x2 x3) as NSp. fold Sp in NSp.
  pose proof (Rabs_pos b) as Ab.
  (* the products with [u] and [h], as atoms *)
  assert (Q1 : u * (u * Mp) <= / 1000000 * (u * Mp)) by (apply small; apply Rmult_le_pos; lra).
  assert (Q2 : u * (u * Mo) <= / 1000000 * (u * Mo)) by (apply small; apply Rmult_le_pos; lra).
  assert (Q3 : u * (h * So) <= / 1000000 * (h * So)) by (apply small; lra).
  assert (Q4 : u * (h * Sp) <= / 1000000 * (h * Sp)) by (apply small; lra).
  assert (Q5 : h * (h * So) <= / 1000000 * (h * So)) by (apply Rmult_le_compat_r; lra).
  assert (A : (1 - u) * (u * Mp) <= (1 + u) * (u * Mo) + 4 * (u * (h * So)) + u * (h * Sp)).
  { replace ((1 - u) * (u * Mp)) with (u * ((1 - u) * Mp)) by ring.
    replace ((1 + u) * (u * Mo) + 4 * (u * (h * So)) + u * (h * Sp))
      with (u * ((1 + u) * Mo + 4 * (h * So) + h * Sp)) by ring.
    apply Rmult_le_compat_l; lra. }
  assert (B' : h * Sp <= (2 + 4 * u) * (h * So) + 5 * (h * (h * So))).
  { replace ((2 + 4 * u) * (h * So) + 5 * (h * (h * So))) with (h * ((2 + 4 * u) * So + 5 * (h * So))) by ring.
    apply Rmult_le_compat_l; lra. }
  pose proof (abs_from _ _ _ E) as T.
  rewrite Rmult_plus_distr_l in Ro, T.
  nra.
Qed.

End Transfer.

(** * The pinned system *)

Lemma nth_map_seq {A} (f : nat -> A) n i d : (i < n)%nat -> nth i (map f (seq 0 n)) d = f i.
Proof.
  intros H. rewrite nth_indep with (d' := f 0%nat) by (rewrite map_length, seq_length; exact H).
  rewrite map_nth, seq_nth by exact H. reflexivity.
Qed.

Lemma map_seq_finite (f : nat -> f64) n :
  (forall i, (i < n)%nat -> finite (f i)) -> all_finite (map f (seq 0 n)) = true.
Proof.
  intros H. unfold all_finite. apply forallb_forall. intros y I. apply in_map_iff in I.
  destruct I as [i [<- I]]. apply in_seq in I. apply H. lia.
Qed.

(** The pinned system: the original rows where the policy is false, [(0, 1, 0)]
    with the obstacle as right-hand side where it is true. *)
Lemma pinned_parts a flags rhs obstacle a' rhs' : shaped a = true -> finite_matrix a = true ->
  all_finite rhs = true -> all_finite obstacle = true -> pinned a flags rhs obstacle = (a', rhs') ->
  shaped a' = true /\ finite_matrix a' = true /\ order a' = order a /\ length rhs' = order a /\
  all_finite rhs' = true /\
  forall i, (i < order a)%nat ->
    at_ (m_diag a') i = (if nth i flags false then kone else at_ (m_diag a) i) /\
    left_of a' i = (if nth i flags false then zero else left_of a i) /\
    at_ (m_upper a') i = (if nth i flags false then zero else at_ (m_upper a) i) /\
    at_ rhs' i = (if nth i flags false then at_ obstacle i else at_ rhs i).
Proof.
  intros Sh Fm Fr Fg P. unfold pinned in P. injection P as <- <-.
  pose proof Sh as Sh'. unfold shaped in Sh'. apply andb_prop in Sh'. destruct Sh' as [Ll Lu].
  apply Nat.eqb_eq in Ll, Lu.
  pose proof Fm as Fm'. unfold finite_matrix in Fm'. apply andb_prop in Fm'. destruct Fm' as [Fm' Fu].
  apply andb_prop in Fm'. destruct Fm' as [Fl Fd].
  destruct kone_ok as [Fo _]. destruct B_zero as [Fz _].
  assert (On : order (Mat (map (fun k => if nth (S k) flags false then zero else at_ (m_lower a) k) (seq 0 (order a - 1)))
                          (map (fun i => if nth i flags false then kone else at_ (m_diag a) i) (seq 0 (order a)))
                          (map (fun i => if nth i flags false then zero else at_ (m_upper a) i) (seq 0 (order a - 1))))
               = order a) by (unfold order at 1; cbn [m_diag]; rewrite map_length, seq_length; reflexivity).
  split; [| split; [| split; [exact On | split; [rewrite map_length, seq_length; reflexivity | split]]]].
  - unfold shaped. rewrite On. cbn [m_lower m_upper]. rewrite !map_length, !seq_length, !Nat.eqb_refl. reflexivity.
  - unfold finite_matrix. cbn [m_lower m_diag m_upper].
    rewrite !map_seq_finite; [reflexivity | ..]; intros j J; destruct (nth _ flags false);
      first [exact Fz | exact Fo | apply at_finite; assumption].
  - apply map_seq_finite. intros j J. destruct (nth j flags false); apply at_finite; assumption.
  - intros i Hi. split; [| split; [| split]].
    + unfold at_. cbn [m_diag]. rewrite nth_map_seq by exact Hi. reflexivity.
    + destruct i as [| k]; [destruct (nth 0 flags false); reflexivity |].
      cbn [left_of m_lower]. unfold at_. rewrite nth_map_seq by lia. reflexivity.
    + cbn [m_upper]. destruct (Nat.lt_ge_cases i (order a - 1)) as [L | L].
      * unfold at_. rewrite nth_map_seq by exact L. reflexivity.
      * unfold at_. rewrite nth_overflow by (rewrite map_length, seq_length; exact L).
        rewrite (nth_overflow (m_upper a)) by lia. destruct (nth i flags false); reflexivity.
    + unfold at_. rewrite nth_map_seq by exact Hi. reflexivity.
Qed.

(** * Weakly dominant rows *)

(** Row [i] of a Z-matrix: nonpositive off-diagonals, and a diagonal at least the
    sum of their magnitudes. *)
Definition z_row (a : matrix) (i : nat) : Prop :=
  lR a i <= 0 /\ uR a i <= 0 /\ Rabs (lR a i) + Rabs (uR a i) <= dR a i.

Lemma positive_of (r : R) : 0 <= r -> r <> 0 -> 0 < r.
Proof. intros L N. destruct (Rle_lt_or_eq_dec 0 r L) as [P | E]; [exact P | congruence]. Qed.

(** Weak dominance: every computed pivot is positive and at least its row's upper
    coefficient, and every normalized upper is at most one in magnitude. *)
Lemma weak_pivots a ps cs : shaped a = true -> finite_matrix a = true -> factor a = inr (ps, cs) ->
  (forall i, (i < order a)%nat -> Rabs (lR a i) + Rabs (uR a i) <= dR a i) ->
  forall i, (i < order a)%nat -> 0 < B (at_ ps i) /\ Rabs (uR a i) <= B (at_ ps i) /\
    ((i + 1 < order a)%nat -> Rabs (B (at_ cs i)) <= 1).
Proof.
  intros Sh Fm Fa Dom. destruct (factor_ok a ps cs Sh Fa) as [_ [_ K]].
  assert (Cn : forall i, (i < order a)%nat -> 0 < B (at_ ps i) -> Rabs (uR a i) <= B (at_ ps i) ->
    (i + 1 < order a)%nat -> Rabs (B (at_ cs i)) <= 1).
  { intros i Hi Pi Ui Hn. destruct (K i Hi) as [Fp [Np [_ C]]]. destruct (C Hn) as [Ec Fc].
    rewrite Ec in Fc |- *. unfold normalized_step in *. destruct (V_div _ _ Fc Fp Np) as [_ Vc]. rewrite Vc.
    apply abs_round_le_generic; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | |].
    - change 1 with (bpow radix2 0). apply generic_format_bpow. cbv. discriminate.
    - unfold Rdiv. rewrite Rabs_mult, Rabs_Rinv by exact Np. rewrite (Rabs_pos_eq (B (at_ ps i))) by lra.
      apply Rmult_le_reg_r with (B (at_ ps i)); [exact Pi |]. rewrite Rmult_assoc, Rinv_l by exact Np.
      unfold uR in Ui. lra. }
  induction i as [| k IH]; intros Hi.
  - destruct (K 0%nat Hi) as [Fp [Np [E _]]]. pose proof (Dom 0%nat Hi) as D.
    unfold dR in D. rewrite <- E in D. pose proof (Rabs_pos (lR a 0)). pose proof (Rabs_pos (uR a 0)).
    assert (P : 0 < B (at_ ps 0)) by (apply positive_of; [lra | exact Np]).
    assert (U : Rabs (uR a 0) <= B (at_ ps 0)) by lra.
    split; [exact P | split; [exact U | exact (Cn 0%nat Hi P U)]].
  - destruct (IH ltac:(lia)) as [Pk [Uk Ck]].
    destruct (K (S k) Hi) as [Fp [Np [E _]]]. destruct (K k ltac:(lia)) as [Fk [Nk [_ C]]].
    pose proof (Ck ltac:(lia)) as C1. pose proof (Dom (S k) Hi) as D.
    unfold dR, lR, uR, left_of in D.
    rewrite E in Fp. unfold pivot_step in Fp. destruct (V_sub _ _ Fp) as [Fd [Fm' Vp]].
    destruct (V_mul _ _ Fm') as [Fl [_ Vm]].
    assert (T : Rabs (B (fmul (at_ (m_lower a) k) (at_ cs k))) <= Rabs (B (at_ (m_lower a) k))).
    { rewrite Vm. apply abs_round_le_generic; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | |].
      - apply generic_format_abs, B_fmt.
      - rewrite Rabs_mult. rewrite <- (Rmult_1_r (Rabs (B (at_ (m_lower a) k)))) at 2.
        apply Rmult_le_compat_l; [apply Rabs_pos | exact C1]. }
    assert (U : Rabs (uR a (S k)) <= B (at_ ps (S k))).
    { unfold uR. rewrite E. unfold pivot_step. rewrite Vp.
      apply round_ge_generic; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | apply generic_format_abs, B_fmt |].
      pose proof (Rle_abs (B (fmul (at_ (m_lower a) k) (at_ cs k)))). lra. }
    assert (P : 0 < B (at_ ps (S k))).
    { apply positive_of; [| exact Np]. pose proof (Rabs_pos (uR a (S k))). lra. }
    split; [exact P | split; [exact U | exact (Cn (S k) Hi P U)]].
Qed.

(** With a nonpositive upper coefficient and a positive pivot, the normalized
    upper is nonpositive. *)
Lemma z_normalized a ps cs i : shaped a = true -> factor a = inr (ps, cs) -> (i + 1 < order a)%nat ->
  0 < B (at_ ps i) -> uR a i <= 0 -> B (at_ cs i) <= 0.
Proof.
  intros Sh Fa Hn Pi Ui. destruct (factor_ok a ps cs Sh Fa) as [_ [_ K]].
  destruct (K i ltac:(lia)) as [Fp [Np [_ C]]]. destruct (C Hn) as [Ec Fc].
  rewrite Ec in Fc |- *. unfold normalized_step in *. destruct (V_div _ _ Fc Fp Np) as [_ Vc]. rewrite Vc.
  apply Rle_trans with (rndF 0); [| rewrite round_0; [lra | apply valid_rnd_N]].
  apply round_le; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N |].
  unfold uR in Ui. unfold Rdiv. pose proof (Rinv_0_lt_compat _ Pi). nra.
Qed.

(** * One row of a factorization, a forward pass and a back substitution *)

Lemma row_factored a ps cs i : shaped a = true -> finite_matrix a = true -> factor a = inr (ps, cs) ->
  (i < order a)%nat ->
  finite (at_ ps i) /\ B (at_ ps i) <> 0 /\ finite (prevc_of cs i) /\ finite (c_of a cs i) /\
  B (at_ ps i) = rndF (B (at_ (m_diag a) i) - rndF (B (lo_of a i) * B (prevc_of cs i))) /\
  Rabs (B (c_of a cs i) - B (up_of a i) / B (at_ ps i)) <= u * Rabs (B (c_of a cs i)) + h.
Proof.
  intros Sh Fm Fa Hi. destruct (factor_ok a ps cs Sh Fa) as [Lp [Lc K]].
  destruct (K i Hi) as [Fp [Np [Ep Ec]]]. destruct B_zero as [Fz Vz].
  assert (R0 : rndF 0 = 0) by (apply round_0; apply valid_rnd_N).
  assert (Same : forall y, rndF (B y) = B y) by (intros y; apply round_generic; [apply valid_rnd_N | apply B_fmt]).
  split; [exact Fp |]. split; [exact Np |]. split.
  { unfold prevc_of. destruct i as [| k]; [exact Fz |].
    destruct (K k ltac:(lia)) as [_ [_ [_ Ck]]]. exact (proj2 (Ck ltac:(lia))). }
  split.
  { unfold c_of. destruct (Nat.ltb (i + 1) (order a)) eqn:E; [| exact Fz].
    apply Nat.ltb_lt in E. exact (proj2 (Ec E)). }
  split.
  - unfold lo_of, prevc_of. destruct i as [| k].
    + rewrite Vz, Rmult_0_l, R0, Rminus_0_r. rewrite Ep. symmetry. apply Same.
    + rewrite Ep in Fp |- *. unfold pivot_step in *.
      destruct (V_sub _ _ Fp) as [_ [Gm V]]. rewrite V. destruct (V_mul _ _ Gm) as [_ [_ V']]. rewrite V'.
      reflexivity.
  - unfold c_of, up_of. destruct (Nat.ltb (i + 1) (order a)) eqn:L.
    + apply Nat.ltb_lt in L. destruct (Ec L) as [Ev Fv]. rewrite Ev in Fv |- *. unfold normalized_step in *.
      destruct (V_div _ _ Fv Fp Np) as [_ V]. rewrite V. apply err_out.
    + rewrite Vz. unfold Rdiv. rewrite Rmult_0_l, Rminus_0_r, Rabs_R0. destruct h_small. lra.
Qed.

Lemma row_forward a ps rhs ys i : shaped a = true -> length rhs = order a -> length ps = order a ->
  forward (m_lower a) rhs ps = inr ys -> (i < order a)%nat -> finite (at_ ps i) -> B (at_ ps i) <> 0 ->
  length ys = order a /\
  B (at_ ys i) = rndF (rndF (B (at_ rhs i) - rndF (B (lo_of a i) * B (prev_of ys i))) / B (at_ ps i)).
Proof.
  intros Sh Lr Lp Fw Hi Fp Np.
  pose proof Sh as Sh'. unfold shaped in Sh'. apply andb_prop in Sh'. destruct Sh' as [Ll _].
  apply Nat.eqb_eq in Ll. destruct (forward_ok a ps rhs ys Lr Lp Ll Fw) as [Ly Ky].
  split; [exact Ly |]. destruct (Ky i Hi) as [Fy Ey]. destruct B_zero as [_ Vz].
  assert (R0 : rndF 0 = 0) by (apply round_0; apply valid_rnd_N).
  assert (Same : forall y, rndF (B y) = B y) by (intros y; apply round_generic; [apply valid_rnd_N | apply B_fmt]).
  unfold lo_of, prev_of. destruct i as [| k].
  - rewrite Vz, Rmult_0_l, R0, Rminus_0_r, Same. rewrite Ey in Fy |- *. exact (proj2 (V_div _ _ Fy Fp Np)).
  - rewrite Ey in Fy |- *. unfold forward_step in *.
    destruct (V_div _ _ Fy Fp Np) as [Gn V]. rewrite V.
    destruct (V_sub _ _ Gn) as [_ [Gm V']]. rewrite V'. destruct (V_mul _ _ Gm) as [_ [_ V'']].
    rewrite V''. reflexivity.
Qed.

(** Back substitution, row by row: each value is the step from the next. *)
Lemma backward_rows ys : forall cs x, ys <> [] -> S (length cs) = length ys -> backward ys cs = inr x ->
  length x = length ys /\ forall i, (i < length ys)%nat -> at_ x i = unclamped ys cs x i.
Proof.
  induction ys as [| y ys IH]; intros cs x Ne Lc H; [congruence |].
  destruct ys as [| y' ys'].
  - assert (E1 : backward [y] cs = inr [y]) by (destruct cs; reflexivity).
    rewrite E1 in H. injection H as <-. split; [reflexivity |]. intros [| i] Hi; [reflexivity | cbn in Hi; lia].
  - destruct cs as [| c cs]; [cbn in Lc; lia |].
    rewrite TridiagonalProofs.backward_cons in H.
    apply bind_inr in H. destruct H as [xs [R H]]. cbv zeta in H.
    set (v := fsub y (fmul c (hd zero xs))) in *. destruct (finb v) eqn:Fv; [| discriminate].
    cbn [negb] in H. injection H as <-.
    destruct (IH cs xs ltac:(discriminate) ltac:(cbn [length] in *; lia) R) as [A K].
    split; [cbn [length] in *; lia |]. intros [| i] Hi.
    + unfold unclamped. cbn [length Nat.ltb Nat.leb Nat.add]. unfold v. destruct xs; reflexivity.
    + assert (E : unclamped (y :: y' :: ys') (c :: cs) (v :: xs) (S i) = unclamped (y' :: ys') cs xs i)
        by reflexivity.
      rewrite E, !at_cons. apply K. cbn [length] in *. lia.
Qed.

Lemma row_back a ys cs x i : length ys = order a -> length cs = (order a - 1)%nat -> (i < order a)%nat ->
  at_ x i = unclamped ys cs x i -> finite (at_ x i) ->
  B (at_ x i) = rndF (B (at_ ys i) - rndF (B (c_of a cs i) * B (next_of a x i))).
Proof.
  intros Ly Lc Hi Ex Fx. destruct B_zero as [_ Vz].
  assert (R0 : rndF 0 = 0) by (apply round_0; apply valid_rnd_N).
  assert (Same : forall y, rndF (B y) = B y) by (intros y; apply round_generic; [apply valid_rnd_N | apply B_fmt]).
  rewrite Ex in Fx |- *. unfold unclamped, c_of, next_of in *. rewrite Ly in *.
  destruct (Nat.ltb (i + 1) (order a)).
  - destruct (V_sub _ _ Fx) as [_ [Gm V]]. rewrite V. destruct (V_mul _ _ Gm) as [_ [_ V']]. rewrite V'.
    reflexivity.
  - rewrite Vz, Rmult_0_l, R0, Rminus_0_r. symmetry. apply Same.
Qed.

(** * The check, as real quantities *)

Local Opaque kfive keps keight keta kone fadd fsub fmul fdiv.

(** Row [i] of the check, unless it reports [Range]: the rounded residual, the
    relative bound and the allowance it computes, and that a residual within the
    bound and the allowance passes. *)
Lemma check_values a ps cs rhs obstacle x i : shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps, cs) -> (i < order a)%nat ->
  check_row a ps cs rhs obstacle x i = inl TdRange \/
  exists rr ro ms ss al : R,
    rr = rndF (rndF (rndF (rndF (B (lo_of a i) * B (prev_of x i)) + rndF (B (at_ (m_diag a) i) * B (at_ x i)))
           + rndF (B (up_of a i) * B (next_of a x i))) - B (at_ rhs i)) /\
    ro = rndF (10 * u * rndF (rndF (rndF (Rabs (B (lo_of a i)) * rndF (Rabs (B (prev_of x i))
           + rndF (Rabs (B (prevc_of cs i)) * Rabs (B (at_ x i)))))
           + rndF (Rabs (B (at_ ps i)) * rndF (Rabs (B (at_ x i))
           + rndF (Rabs (B (c_of a cs i)) * Rabs (B (next_of a x i)))))) + Rabs (B (at_ rhs i)))) /\
    ms = rndF (rndF (1 + Rabs (B (lo_of a i))) + Rabs (B (at_ ps i))) /\
    ss = rndF (rndF (rndF (1 + Rabs (B (prev_of x i))) + Rabs (B (at_ x i))) + Rabs (B (next_of a x i))) /\
    al = rndF (rndF (16 * h * ms) * ss) /\
    (Rabs rr <= ro + al -> check_row a ps cs rhs obstacle x i = inr tt).
Proof.
  intros Sh Fm Fa Hi. rewrite check_row_named. cbv zeta.
  destruct (finb (residual_f a rhs x i)) eqn:F1; [| left; reflexivity].
  destruct (finb (roundoff_f a ps cs rhs x i)) eqn:F2; [| left; reflexivity].
  destruct (finb (matrix_f a ps i)) eqn:F3; [| left; reflexivity].
  destruct (finb (solution_f a x i)) eqn:F4; [| left; reflexivity].
  cbn [andb negb]. right.
  set (residual := residual_f a rhs x i) in *. set (roundoff := roundoff_f a ps cs rhs x i) in *.
  set (ms := matrix_f a ps i) in *. set (ss := solution_f a x i) in *.
  destruct (row_factored a ps cs i Sh Fm Fa Hi) as [Fp [_ [Fc1 [Fc2 _]]]].
  destruct five_eps as [Fk Vk]. destruct eight_eta as [Fe Ve]. destruct kone_ok as [_ V1].
  (* finiteness of every intermediate of the check *)
  unfold residual, residual_f in F1. destruct (V_sub _ _ F1) as [Gs2 [Grhs Vrr]].
  destruct (V_add _ _ Gs2) as [Gs1 [Ga3 Vs2]]. destruct (V_add _ _ Gs1) as [Ga1 [Ga2 Vs1]].
  destruct (V_mul _ _ Ga1) as [Glo [Gx1 Va1]]. destruct (V_mul _ _ Ga2) as [_ [Gx2 Va2]].
  destruct (V_mul _ _ Ga3) as [_ [Gx3 Va3]].
  unfold roundoff, roundoff_f in F2. destruct (V_mul _ _ F2) as [_ [Gk7 Vro]].
  destruct (V_add _ _ Gk7) as [Gfac [_ Vk7]]. unfold factored_f in Gfac, Vk7.
  destruct (V_add _ _ Gfac) as [Gk3 [Gk6 Vfac]].
  destruct (V_mul _ _ Gk3) as [_ [Gk2 Vk3]]. destruct (V_add _ _ Gk2) as [_ [Gk1 Vk2]].
  destruct (V_mul _ _ Gk1) as [_ [_ Vk1]].
  destruct (V_mul _ _ Gk6) as [_ [Gk5 Vk6]]. destruct (V_add _ _ Gk5) as [_ [Gk4 Vk5]].
  destruct (V_mul _ _ Gk4) as [_ [_ Vk4]].
  unfold ms, matrix_f in F3. destruct (V_add _ _ F3) as [Gm0 [_ Vms]]. destruct (V_add _ _ Gm0) as [_ [_ Vm0]].
  unfold ss, solution_f in F4. destruct (V_add _ _ F4) as [Gn2 [_ Vss]].
  destruct (V_add _ _ Gn2) as [Gn1 [_ Vn2]]. destruct (V_add _ _ Gn1) as [_ [_ Vn1]].
  assert (Fro : finite roundoff) by exact F2. assert (Frr : finite residual) by exact F1.
  assert (Fms : finite ms) by exact F3. assert (Fss : finite ss) by exact F4.
  assert (Ab : forall y, finite y -> B (b64_abs y) = Rabs (B y)) by (intros y Fy; exact (proj2 (abs_ok y Fy))).
  rewrite (Ab _ Glo), (Ab _ Gx1), (Ab _ Fc1), (Ab _ Gx2), (Ab _ Fp), (Ab _ Gx3), (Ab _ Grhs), (Ab _ Fc2) in *.
  assert (Va : B residual = rndF (rndF (rndF (rndF (B (lo_of a i) * B (prev_of x i))
                 + rndF (B (at_ (m_diag a) i) * B (at_ x i))) + rndF (B (up_of a i) * B (next_of a x i)))
                 - B (at_ rhs i))).
  { unfold residual, residual_f. rewrite Vrr, Vs2, Vs1, Va1, Va2, Va3. reflexivity. }
  assert (Vr : B roundoff = rndF (10 * u * rndF (rndF (rndF (Rabs (B (lo_of a i)) * rndF (Rabs (B (prev_of x i))
                 + rndF (Rabs (B (prevc_of cs i)) * Rabs (B (at_ x i)))))
                 + rndF (Rabs (B (at_ ps i)) * rndF (Rabs (B (at_ x i))
                 + rndF (Rabs (B (c_of a cs i)) * Rabs (B (next_of a x i)))))) + Rabs (B (at_ rhs i))))).
  { unfold roundoff, roundoff_f. rewrite Vro, Vk. unfold factored_f. rewrite Vk7, Vfac, Vk3, Vk6, Vk2, Vk5, Vk1, Vk4.
    reflexivity. }
  assert (Vm : B ms = rndF (rndF (1 + Rabs (B (lo_of a i))) + Rabs (B (at_ ps i)))).
  { unfold ms, matrix_f. rewrite Vms, Vm0, V1. reflexivity. }
  assert (Vs : B ss = rndF (rndF (rndF (1 + Rabs (B (prev_of x i))) + Rabs (B (at_ x i))) + Rabs (B (next_of a x i)))).
  { unfold ss, solution_f. rewrite Vss, Vn2, Vn1, V1. reflexivity. }
  (* the allowance and the complete bound *)
  assert (Br : Rabs (B roundoff) <= bpow radix2 975).
  { change (B roundoff) with (B (fmul (fmul kfive keps) (fadd (factored_f a ps cs x i) (b64_abs (at_ rhs i))))).
    rewrite Vro, Vk. apply abs_round_le_generic;
      [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | apply generic_format_bpow; cbv; discriminate |].
    rewrite Rabs_mult. replace 975%Z with (-49 + 1024)%Z by lia. rewrite bpow_plus.
    apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | | apply top_bound].
    destruct u_small as [Up _]. rewrite Rabs_pos_eq by lra. unfold uR_.
    apply Rle_trans with (bpow radix2 4 * bpow radix2 (-53)).
    - apply Rmult_le_compat_r; [apply bpow_ge_0 |]. change (bpow radix2 4) with 16. lra.
    - rewrite <- bpow_plus. apply Req_le. reflexivity. }
  destruct (bound_finite ms ss roundoff Fms Fss Fro Br) as [Fe1 [Fal Fbnd]].
  set (alf := fmul (fmul (fmul keight keta) ms) ss) in *.
  set (bnd_ := fadd roundoff alf) in *.
  destruct (V_mul _ _ Fal) as [_ [_ Valf]]. destruct (V_mul _ _ Fe1) as [_ [_ Ve1]].
  destruct (V_add _ _ Fbnd) as [_ [_ Vb]]. fold bnd_ in Vb.
  change (underflow_allowance ms ss) with alf. fold bnd_.
  exists (B residual), (B roundoff), (B ms), (B ss), (B alf).
  split; [exact Va |]. split; [exact Vr |]. split; [exact Vm |]. split; [exact Vs |].
  split; [unfold alf; rewrite Valf, Ve1, Ve; reflexivity |].
  intros L. apply Rabs_le_inv in L.
  assert (Mono : forall z z', z <= z' -> rndF z <= rndF z').
  { intros z z' L'. apply round_le; [apply FLT_exp_valid; reflexivity | apply valid_rnd_N | exact L']. }
  assert (Same : forall y, rndF (B y) = B y) by (intros y; apply round_generic; [apply valid_rnd_N | apply B_fmt]).
  assert (Hi_ : B residual <= B bnd_).
  { rewrite Vb. rewrite <- (Same residual). apply Mono. lra. }
  assert (Lo_ : - B bnd_ <= B residual).
  { rewrite Vb. rewrite <- (Same residual). rewrite <- round_NE_opp. apply Mono. lra. }
  assert (Fo : finite (b64_opp bnd_) /\ B (b64_opp bnd_) = - B bnd_).
  { unfold b64_opp. rewrite is_finite_Bopp, B2R_Bopp. split; [exact Fbnd | reflexivity]. }
  assert (N1 : flt residual (b64_opp bnd_) = false).
  { destruct (flt residual (b64_opp bnd_)) eqn:E; [| reflexivity].
    apply (flt_value _ _ Frr (proj1 Fo)) in E. rewrite (proj2 Fo) in E. lra. }
  assert (N2 : flt bnd_ residual = false).
  { destruct (flt bnd_ residual) eqn:E; [| reflexivity]. apply (flt_value _ _ Fbnd Frr) in E. lra. }
  rewrite N1, N2. rewrite andb_false_r. cbn [orb].
  destruct (_ || _); reflexivity.
Qed.

(** * A free row passes *)

(** Row [i] of a policy solve that the policy leaves free, over the reals: the
    pinned factorization's pivot [p'] and normalized uppers [c1'], [c2'], its
    forward values [y1], [y2], their signs, and a back substitution that raised
    nothing. The row's coefficients and right-hand side are the original's. *)
Lemma pinned_free_row a flags rhs obstacle x i : shaped a = true -> finite_matrix a = true ->
  all_finite rhs = true -> all_finite obstacle = true ->
  (forall j, (j < order a)%nat -> z_row a j) ->
  policy_solve a flags rhs obstacle = inr x -> (i < order a)%nat -> nth i flags false = false ->
  exists p' c1' c2' y1 y2 : R,
    p' = rndF (B (at_ (m_diag a) i) - rndF (B (lo_of a i) * c1')) /\
    Rabs (c2' - B (up_of a i) / p') <= u * Rabs c2' + h /\
    y2 = rndF (rndF (B (at_ rhs i) - rndF (B (lo_of a i) * y1)) / p') /\
    0 < p' /\ c1' <= 0 /\ c2' <= 0 /\
    unraised y1 c1' (B (prev_of x i)) (B (at_ x i)) /\
    unraised y2 c2' (B (at_ x i)) (B (next_of a x i)).
Proof.
  intros Sh Fm Fr Fg Z Ps Hi Free.
  pose proof (TridiagonalPolicy.policy_solve_finite _ _ _ _ _ Ps) as Fx.
  unfold policy_solve in Ps. destruct (pinned a flags rhs obstacle) as [a' rhs'] eqn:Pn.
  destruct (factor a') as [e | [ps' cs']] eqn:Fa'; [discriminate |].
  destruct (solve a' ps' cs' rhs') as [e | x'] eqn:So; [discriminate |]. injection Ps as ->.
  destruct (pinned_parts a flags rhs obstacle a' rhs' Sh Fm Fr Fg Pn) as [Sh' [Fm' [On [Lr' [Fr' Ent]]]]].
  unfold solve in So. rewrite Lr', On, Nat.eqb_refl, Fr' in So. cbn [negb] in So.
  destruct (forward (m_lower a') rhs' ps') as [e | ys] eqn:Fw; cbn [bind] in So; [discriminate |].
  destruct (factor_ok a' ps' cs' Sh' Fa') as [Lp' [Lc' _]]. rewrite On in Lp', Lc'.
  destruct B_zero as [Fz Vz]. destruct kone_ok as [_ V1].
  assert (R0 : rndF 0 = 0) by (apply round_0; apply valid_rnd_N).
  assert (Za' : forall j, (j < order a')%nat -> z_row a' j).
  { intros j Hj. rewrite On in Hj. destruct (Ent j Hj) as [Ed [El [Eu _]]]. destruct (Z j Hj) as [Zl [Zu Zd]].
    unfold z_row, lR, uR, dR in *. rewrite Ed, El, Eu. destruct (nth j flags false).
    - rewrite Vz, V1, Rabs_R0. lra.
    - repeat split; assumption. }
  assert (Wa' := weak_pivots a' ps' cs' Sh' Fm' Fa' (fun j Hj => proj2 (proj2 (Za' j Hj)))).
  rewrite On in Wa'.
  assert (Hi' : (i < order a')%nat) by (rewrite On; exact Hi).
  destruct (row_factored a' ps' cs' i Sh' Fm' Fa' Hi') as [Fp' [Np' [_ [_ [Hp' Hc']]]]].
  assert (Lr0 : length rhs' = order a') by (rewrite On; exact Lr').
  assert (Lp0 : length ps' = order a') by (rewrite On; exact Lp').
  destruct (row_forward a' ps' rhs' ys i Sh' Lr0 Lp0 Fw Hi' Fp' Np') as [Ly Hy].
  rewrite On in Ly.
  destruct (backward_rows ys cs' x ltac:(intros E; rewrite E in Ly; cbn in Ly; lia) ltac:(lia) So) as [Lx Rows].
  rewrite Ly in Rows.
  destruct (Ent i Hi) as [Ed [El [Eu Er]]]. rewrite Free in Ed, El, Eu, Er.
  assert (Elo : lo_of a' i = lo_of a i) by (exact El).
  assert (Eup : up_of a' i = up_of a i) by (unfold up_of; rewrite On, Eu; reflexivity).
  assert (Enx : next_of a' x i = next_of a x i) by (unfold next_of; rewrite On; reflexivity).
  rewrite Elo, Ed in Hp'. rewrite Eup in Hc'. rewrite Elo, Er in Hy.
  destruct (Wa' i Hi) as [Pp' [_ _]].
  exists (B (at_ ps' i)), (B (prevc_of cs' i)), (B (c_of a' cs' i)), (B (prev_of ys i)), (B (at_ ys i)).
  split; [exact Hp' |]. split; [exact Hc' |]. split; [exact Hy |]. split; [exact Pp' |].
  split.
  { unfold prevc_of. destruct i as [| k]; [rewrite Vz; lra |].
    apply (z_normalized a' ps' cs' k Sh' Fa'); [rewrite On; lia | apply (Wa' k ltac:(lia)) |].
    exact (proj1 (proj2 (Za' k ltac:(rewrite On; lia)))). }
  split.
  { unfold c_of. destruct (Nat.ltb (i + 1) (order a')) eqn:L; [| rewrite Vz; lra].
    apply Nat.ltb_lt in L. apply (z_normalized a' ps' cs' i Sh' Fa' L Pp').
    exact (proj1 (proj2 (Za' i Hi'))). }
  split.
  { unfold unraised, prev_of, prevc_of. destruct i as [| k].
    - rewrite Vz, Rmult_0_l, R0, Rminus_0_r. symmetry. exact R0.
    - pose proof (row_back a' ys cs' x k ltac:(rewrite On; exact Ly) ltac:(rewrite On; exact Lc')
        ltac:(rewrite On; lia) (Rows k ltac:(lia)) (Fx k)) as E.
      unfold c_of, next_of in E. rewrite On in E.
      replace (Nat.ltb (k + 1) (order a)) with true in E by (symmetry; apply Nat.ltb_lt; lia).
      replace (k + 1)%nat with (S k) in E by lia. exact E. }
  unfold unraised. rewrite <- Enx.
  exact (row_back a' ys cs' x i ltac:(rewrite On; exact Ly) ltac:(rewrite On; exact Lc') Hi' (Rows i Hi) (Fx i)).
Qed.

(** The original factorization's row [i] on a Z-matrix: its pivot is positive
    and its previous normalized upper at most one in magnitude. *)
Lemma original_row a ps cs i : shaped a = true -> finite_matrix a = true -> factor a = inr (ps, cs) ->
  (forall j, (j < order a)%nat -> z_row a j) -> (i < order a)%nat ->
  B (at_ ps i) = rndF (B (at_ (m_diag a) i) - rndF (B (lo_of a i) * B (prevc_of cs i))) /\
  Rabs (B (c_of a cs i) - B (up_of a i) / B (at_ ps i)) <= u * Rabs (B (c_of a cs i)) + h /\
  0 < B (at_ ps i) /\ Rabs (B (prevc_of cs i)) <= 1 /\ B (lo_of a i) <= 0 /\ B (up_of a i) <= 0.
Proof.
  intros Sh Fm Fa Z Hi. destruct B_zero as [_ Vz].
  assert (Wa := weak_pivots a ps cs Sh Fm Fa (fun j Hj => proj2 (proj2 (Z j Hj)))).
  destruct (row_factored a ps cs i Sh Fm Fa Hi) as [_ [_ [_ [_ [Hp Hc]]]]].
  destruct (Wa i Hi) as [Pp _]. destruct (Z i Hi) as [Zl [Zu _]].
  split; [exact Hp |]. split; [exact Hc |]. split; [exact Pp |]. split.
  { unfold prevc_of. destruct i as [| k]; [rewrite Vz, Rabs_R0; lra |].
    destruct (Wa k ltac:(lia)) as [_ [_ C]]. apply C. lia. }
  split; [exact Zl |].
  unfold up_of. destruct (Nat.ltb (i + 1) (order a)); [exact Zu | rewrite Vz; lra].
Qed.

Theorem policy_free_row a ps cs rhs obstacle flags x i : shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps, cs) -> all_finite rhs = true -> all_finite obstacle = true ->
  (forall j, (j < order a)%nat -> z_row a j) ->
  policy_solve a flags rhs obstacle = inr x -> (i < order a)%nat -> nth i flags false = false ->
  check_row a ps cs rhs obstacle x i = inr tt \/ check_row a ps cs rhs obstacle x i = inl TdRange.
Proof.
  intros Sh Fm Fa Fr Fg Z Ps Hi Free.
  destruct (pinned_free_row a flags rhs obstacle x i Sh Fm Fr Fg Z Ps Hi Free)
    as [p' [c1' [c2' [y1 [y2 [Hp' [Hc' [Hy [Pp' [Sc1' [Sc2' [U1 U2]]]]]]]]]]]].
  destruct (original_row a ps cs i Sh Fm Fa Z Hi) as [Hp [Hc [Pp [Bc1 [Slo Sup]]]]].
  destruct (check_values a ps cs rhs obstacle x i Sh Fm Fa Hi) as [Rg | K]; [right; exact Rg |]. left.
  destruct K as [rr [ro [ms [ss [al [Err [Ero [Ems [Ess [Eal Pass]]]]]]]]]]. apply Pass.
  subst rr ro al ms ss.
  eapply (free_row_admitted (B (lo_of a i)) (B (at_ (m_diag a) i)) (B (up_of a i)) (B (at_ rhs i))
    p' c1' c2' _ _ _ y1 y2 (B (prev_of x i)) (B (at_ x i)) (B (next_of a x i))
    (B (at_ ps i)) (B (prevc_of cs i)) (B (c_of a cs i)) _);
    first [reflexivity | eassumption | idtac].
Qed.

(** So where the loop's check refuses an iterate of a Z-matrix, the refused row
    is one the policy pins. *)
Corollary policy_refusal_pinned a ps cs rhs obstacle flags x row : shaped a = true -> finite_matrix a = true ->
  factor a = inr (ps, cs) -> all_finite rhs = true -> all_finite obstacle = true ->
  (forall j, (j < order a)%nat -> z_row a j) ->
  policy_solve a flags rhs obstacle = inr x ->
  check_rows (check_row a ps cs rhs obstacle x) (seq 0 (order a)) = inl (TdNotComplementary row) ->
  exists i, (i < order a)%nat /\ nth i flags false = true /\
    check_row a ps cs rhs obstacle x i = inl (TdNotComplementary row).
Proof.
  intros Sh Fm Fa Fr Fg Z Ps Ch.
  destruct (check_rows_fail _ _ _ Ch) as [i [In_ E]]. apply in_seq in In_.
  exists i. split; [lia |]. split; [| exact E].
  destruct (nth i flags false) eqn:F; [reflexivity |].
  destruct (policy_free_row a ps cs rhs obstacle flags x i Sh Fm Fa Fr Fg Z Ps ltac:(lia) F) as [P | P];
    rewrite P in E; discriminate.
Qed.
