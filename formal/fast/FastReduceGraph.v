(** Nonnegative product/add/FMA graph budgets including product underflow.
    FMA nodes model the opt-in component graph and admitted references.
    The original fast reduction rounds products and additions separately. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core.
From Binary64 Require Import Binary64Add Reduce Energy.
Open Scope R_scope.

Inductive graph :=
| Gzero
| Gproduct (p : R)
| Gadd (a b : graph)
| Gfma (a : graph) (p : R).

Fixpoint value (g : graph) : R :=
  match g with
  | Gzero => 0
  | Gproduct p => rndF p
  | Gadd a b => rndF (value a + value b)
  | Gfma a p => rndF (value a + p)
  end.

Fixpoint target (g : graph) : R :=
  match g with
  | Gzero => 0
  | Gproduct p => p
  | Gadd a b => target a + target b
  | Gfma a p => target a + p
  end.

Fixpoint products (g : graph) : nat :=
  match g with
  | Gzero => 0
  | Gproduct _ => 1
  | Gadd a b => products a + products b
  | Gfma a _ => S (products a)
  end.

Fixpoint depth (g : graph) : nat :=
  match g with
  | Gzero => 0
  | Gproduct _ => 1
  | Gadd a b => S (Nat.max (depth a) (depth b))
  | Gfma a _ => S (depth a)
  end.

Fixpoint positive (g : graph) : Prop :=
  match g with
  | Gzero => True
  | Gproduct p => 0 <= p
  | Gadd a b => positive a /\ positive b
  | Gfma a p => positive a /\ 0 <= p
  end.

Definition allowance h m := INR m * lambda * (1 + gamma (Nat.pred h)).

Lemma value_format g : fmtF (value g).
Proof.
  destruct g; simpl; try (apply generic_format_round; auto with typeclass_instances).
  apply generic_format_0.
Qed.

Lemma target_positive g : positive g -> 0 <= target g.
Proof. induction g; simpl; intuition; lra. Qed.

Lemma zero_depth g : depth g = 0%nat -> g = Gzero.
Proof. destruct g; simpl; intros; try discriminate; reflexivity. Qed.

Lemma allowance_nonnegative h m : INR h * u < 1 -> 0 <= allowance h m.
Proof.
  intros H. unfold allowance.
  assert (Hpred : INR (Nat.pred h) * u < 1).
  { apply Rle_lt_trans with (2 := H). apply ku_mono. lia. }
  pose proof (gamma_pos _ Hpred). pose proof lambda_pos.
  apply Rmult_le_pos.
  - apply Rmult_le_pos; [apply pos_INR | lra].
  - lra.
Qed.

Lemma allowance_monotone j k m : (j <= k)%nat -> INR k * u < 1 ->
  allowance j m <= allowance k m.
Proof.
  intros L H. unfold allowance.
  assert (Hpred : INR (Nat.pred k) * u < 1).
  { apply Rle_lt_trans with (2 := H). apply ku_mono. lia. }
  pose proof (gamma_mono (Nat.pred j) (Nat.pred k) ltac:(lia) Hpred).
  pose proof lambda_pos. pose proof (pos_INR m).
  apply Rmult_le_compat_l; nra.
Qed.

Lemma allowance_step k m : (0 < k)%nat -> INR k * u < 1 ->
  (1 + u) * allowance k m <= allowance (S k) m.
Proof.
  intros K H. unfold allowance. simpl Nat.pred.
  pose proof (gamma_step (Nat.pred k)) as G.
  replace (S (Nat.pred k)) with k in G by lia. specialize (G H).
  pose proof lambda_pos. pose proof (pos_INR m).
  replace ((1 + u) * (INR m * lambda * (1 + gamma (Nat.pred k))))
    with (INR m * lambda * ((1 + u) * (1 + gamma (Nat.pred k)))) by ring.
  apply Rmult_le_compat_l; nra.
Qed.

Lemma error_magnitude v t e : 0 <= t ->
  Rabs (v - t) <= e -> Rabs v <= t + e.
Proof.
  intros T E. replace v with ((v-t)+t) by ring.
  eapply Rle_trans; [apply Rabs_triang |].
  rewrite (Rabs_pos_eq t) by exact T. lra.
Qed.

Theorem positive_graph_bound g : positive g -> INR (depth g) * u < 1 ->
  Rabs (value g - target g) <=
  gamma (depth g) * target g + allowance (depth g) (products g).
Proof.
  induction g as [|p|a IHa b IHb|a IH p]; intros P H.
  - cbn [value target depth products]. rewrite gamma_0.
    unfold allowance. cbn [INR]. rewrite Rminus_diag_eq, Rabs_R0 by reflexivity.
    ring_simplify. lra.
  - cbn [value target depth products] in *.
    change (0 <= p) in P.
    pose proof (rounding_error p) as E.
    rewrite (Rabs_pos_eq p) in E by exact P.
    assert (U : u <= gamma 1) by (unfold gamma, u; cbn [INR]; lra).
    unfold allowance. cbn [Nat.pred INR]. rewrite gamma_0. nra.
  - destruct P as [Pa Pb].
    set (k := Nat.max (depth a) (depth b)).
    change (INR (S k) * u < 1) in H.
    assert (Hk : INR k * u < 1).
    { eapply Rle_lt_trans; [apply ku_mono with (k := S k); lia | exact H]. }
    assert (Ha : INR (depth a) * u < 1).
    { eapply Rle_lt_trans; [apply ku_mono; unfold k; apply Nat.le_max_l | exact Hk]. }
    assert (Hb : INR (depth b) * u < 1).
    { eapply Rle_lt_trans; [apply ku_mono; unfold k; apply Nat.le_max_r | exact Hk]. }
    specialize (IHa Pa Ha). specialize (IHb Pb Hb).
    pose proof (target_positive a Pa) as Ta.
    pose proof (target_positive b Pb) as Tb.
    pose proof (gamma_mono (depth a) k (Nat.le_max_l _ _) Hk) as Ga.
    pose proof (gamma_mono (depth b) k (Nat.le_max_r _ _) Hk) as Gb.
    pose proof (allowance_monotone (depth a) k (products a) (Nat.le_max_l _ _) Hk) as Aa.
    pose proof (allowance_monotone (depth b) k (products b) (Nat.le_max_r _ _) Hk) as Ab.
    assert (Ea : Rabs (value a-target a) <= gamma k*target a+allowance k (products a)) by nra.
    assert (Eb : Rabs (value b-target b) <= gamma k*target b+allowance k (products b)) by nra.
    assert (Es : Rabs ((value a+value b)-(target a+target b)) <=
      gamma k*(target a+target b)+allowance k (products a+products b)).
    { replace ((value a+value b)-(target a+target b))
        with ((value a-target a)+(value b-target b)) by ring.
      pose proof (Rabs_triang (value a-target a) (value b-target b)).
      unfold allowance in *. rewrite plus_INR. nra. }
    destruct (Nat.eq_dec k 0) as [K|K].
    { assert (Da : depth a = 0%nat) by (unfold k in K; lia).
      assert (Db : depth b = 0%nat) by (unfold k in K; lia).
      apply zero_depth in Da. apply zero_depth in Db. subst a b.
      cbn [value target depth products Nat.add Nat.max].
      rewrite Rplus_0_l, round_0 by auto with typeclass_instances.
      unfold allowance. cbn [INR].
      rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. ring_simplify. lra. }
    pose proof (error_magnitude (value a+value b) (target a+target b)
      _ ltac:(lra) Es) as Mag.
    pose proof (plus_error_u (value a) (value b) (value_format a) (value_format b)) as Round.
    pose proof (allowance_step k (products a+products b) ltac:(lia) Hk) as As.
    pose proof (gamma_step k H) as Gs. pose proof u_pos as U.
    cbn [value target products depth]. fold k.
    replace (rndF (value a+value b)-(target a+target b))
      with ((rndF (value a+value b)-(value a+value b))+
            ((value a+value b)-(target a+target b))) by ring.
    eapply Rle_trans; [apply Rabs_triang |]. nra.
  - destruct P as [Pa Pp]. cbn [value target products depth] in *.
    assert (Ha : INR (depth a) * u < 1).
    { eapply Rle_lt_trans; [apply ku_mono with (k:=S (depth a)); lia | exact H]. }
    specialize (IH Pa Ha).
    pose proof (target_positive a Pa) as Ta.
    pose proof (error_magnitude (value a) (target a) _ Ta IH) as Mag.
    pose proof (rounding_error (value a+p)) as Round.
    assert (M : Rabs (value a+p) <=
      (1+gamma (depth a))*target a+allowance (depth a) (products a)+p).
    { eapply Rle_trans; [apply Rabs_triang |].
      rewrite (Rabs_pos_eq p) by exact Pp. lra. }
    destruct (Nat.eq_dec (depth a) 0) as [K|K].
    { apply zero_depth in K. subst a. cbn [value target products depth] in *.
      rewrite Rplus_0_l. unfold allowance. cbn [Nat.pred INR]. rewrite gamma_0.
      pose proof (rounding_error p) as E. rewrite (Rabs_pos_eq p) in E by exact Pp.
      assert (U : u <= gamma 1) by (unfold gamma, u; cbn [INR]; lra). nra. }
    pose proof (allowance_step (depth a) (products a) ltac:(lia) Ha) as As.
    pose proof (gamma_step (depth a) H) as Gs.
    pose proof (gamma_pos (depth a) Ha) as Gp.
    pose proof u_pos as U. pose proof lambda_pos as L.
    assert (Ug : u <= gamma (S (depth a))).
    { pose proof (gamma_mono 1 (S (depth a)) ltac:(lia) H).
      assert (u <= gamma 1) by (unfold gamma, u; cbn [INR]; lra). lra. }
    assert (An : (1+u)*allowance (depth a) (products a)+lambda <=
      allowance (S (depth a)) (S (products a))).
    { unfold allowance in As |- *. cbn [Nat.pred] in As |- *.
      rewrite S_INR. nra. }
    replace (rndF (value a+p)-(target a+p))
      with ((rndF (value a+p)-(value a+p))+(value a-target a)) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    nra.
Qed.

Definition difference_square (x y : R) :=
  let d := rndF (x-y) in d*d.

Lemma difference_square_bound x y : fmtF x -> fmtF y ->
  Rabs (difference_square x y - (x-y)*(x-y)) <= gamma 2 * ((x-y)*(x-y)).
Proof.
  intros Fx Fy. unfold difference_square.
  set (d := x-y). set (a := rndF d).
  assert (E : Rabs (a-d) <= u*Rabs d).
  { unfold a, d, Rminus. apply plus_error_u; [exact Fx |].
    apply generic_format_opp, Fy. }
  pose proof u_pos as U.
  assert (A : Rabs a <= (1+u)*Rabs d).
  { pose proof (Rabs_pos d).
    replace a with ((a-d)+d) by ring.
    eapply Rle_trans; [apply Rabs_triang |]. lra. }
  assert (S : Rabs (a+d) <= (2+u)*Rabs d).
  { eapply Rle_trans; [apply Rabs_triang |]. lra. }
  assert (M : Rabs (a*a-d*d) <= u*(2+u)*(d*d)).
  { replace (a*a-d*d) with ((a-d)*(a+d)) by ring.
    rewrite Rabs_mult.
    apply Rle_trans with ((u*Rabs d)*((2+u)*Rabs d)).
    - apply Rmult_le_compat; try apply Rabs_pos; assumption.
    - rewrite <- (square_abs d). right. ring. }
  assert (G : u*(2+u) <= gamma 2).
  { unfold gamma, u; cbn [INR]; lra. }
  assert (0 <= d*d) by nra. nra.
Qed.

(** Subtraction factors precede product underflow: they increase the relative
    depth, not the additive-error amplification. *)
Theorem subtraction_composition h m computed rounded_target exact_target :
  0 <= exact_target -> INR (h+2)*u < 1 ->
  Rabs (rounded_target-exact_target) <= gamma 2*exact_target ->
  Rabs (computed-rounded_target) <= gamma h*rounded_target+allowance h m ->
  Rabs (computed-exact_target) <= gamma (h+2)*exact_target+allowance h m.
Proof.
  intros T H E C.
  assert (Hh : INR h*u < 1).
  { eapply Rle_lt_trans; [apply ku_mono with (k:=(h+2)%nat); lia | exact H]. }
  pose proof (gamma_pos h Hh) as Gh.
  pose proof (error_magnitude _ _ _ T E) as M.
  pose proof (Rle_abs rounded_target) as A.
  pose proof (gamma_join h 2 H) as J.
  assert (K : (gamma h+(1+gamma h)*gamma 2)*exact_target
      <= gamma (h+2)*exact_target).
  { apply Rmult_le_compat_r; assumption. }
  replace (computed-exact_target)
    with ((computed-rounded_target)+(rounded_target-exact_target)) by ring.
  eapply Rle_trans; [apply Rabs_triang |]. nra.
Qed.
