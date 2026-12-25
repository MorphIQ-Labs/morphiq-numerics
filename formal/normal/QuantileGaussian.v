(** Gaussian survival enclosures for the integration constants. Evaluate
    the integrated Taylor series in Horner order, and the inverse-power
    series only where its rigorous next-term bound suffices. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Coquelicot Require Import Coquelicot.
From Flocq Require Import Core.
From Interval Require Import Tactic.
Require Import ErfcxConstants ErfcxFactorial ErfcxGaussianSeries ErfcxAsymptotic
  ErfcxTailIntegral ErfcxScaledAnalytic NormalErfcxIdentity NormalCentered NormalTailAnalytic.
Open Scope R_scope.

Fixpoint qgauss n (k : Z) x :=
  match n with
  | O => /IZR (2*k+1)
  | S m => /IZR (2*k+1)+x/IZR (k+1)*qgauss m (k+1) x
  end.
Definition qprevious (f : nat -> R) k := match k with
  | O => 0 | S j => f j end.

Lemma qgauss_sum n k x :
  gaussian_sum (k+n) x = qprevious (fun j => gaussian_sum j x) k +
    (-x*x)^k/INR (fact k)*qgauss n (Z.of_nat k) (-x*x).
Proof.
  assert (A : forall j, gaussian_sum j x =
    qprevious (fun m => gaussian_sum m x) j +
    (-x*x)^j / (INR (fact j)*INR (S (2*j)))).
  { intros [|j]; unfold qprevious, gaussian_sum; cbn [sum_f_R0]; ring. }
  revert k. induction n as [|n IH]; intro k.
  - rewrite Nat.add_0_r, A. cbn [qgauss].
    replace (2*Z.of_nat k+1)%Z with (Z.of_nat (S (2*k))) by lia.
    rewrite <- INR_IZR_INZ. unfold Rdiv. rewrite Rinv_mult_distr; try ring; apply not_0_INR; pose proof (lt_O_fact k); lia.
  - replace (k+S n)%nat with (S k+n)%nat by lia.
    rewrite IH. cbn [qprevious qgauss]. rewrite A.
    replace (2*Z.of_nat k+1)%Z with (Z.of_nat (S (2*k))) by lia.
    replace (Z.of_nat k+1)%Z with (Z.of_nat (S k)) by lia.
    rewrite <- !INR_IZR_INZ. cbn [fact pow]. rewrite mult_INR.
    unfold Rdiv. rewrite !Rinv_mult_distr; try ring; apply not_0_INR; pose proof (lt_O_fact k); lia.
Qed.

Lemma qgauss_error n x :
  Rabs (normal_tail x - (/2 - /sqrt(2*PI)*x*qgauss n 0 (-x*x/2))) <=
  Rabs (/sqrt(2*PI)*x) * ((x*x/2)^S n/IZR (factorial_integer (S n))).
Proof.
  pose proof (gaussian_integral_remainder n (x/sqrt 2)) as D.
  rewrite normal_sqrt_two_square, factorial_real_integer in D.
  pose proof (qgauss_sum n 0 (x/sqrt 2)) as E.
  cbn [Nat.add qprevious pow fact INR Z.of_nat] in E.
  rewrite Ropp_mult_distr_l_reverse, normal_sqrt_two_square in E.
  replace (-(x*x/2)) with (-x*x/2) in E by field.
  rewrite E in D.
  replace (0+1/1*qgauss n 0 (-x*x/2)) with (qgauss n 0 (-x*x/2)) in D by field.
  rewrite normal_tail_complement. unfold normal_center,normal_shape,normal_density_constant.
  match goal with |- Rabs (?a - ?b) <= _ =>
    replace (a-b) with ((/sqrt(2*PI)*x)*(qgauss n 0 (-x*x/2)-
      RInt (gaussian_scaled (x/sqrt 2)) 0 1)) by ring end.
  rewrite Rabs_mult,Rabs_minus_sym. apply Rmult_le_compat_l; [apply Rabs_pos|exact D].
Qed.

Fixpoint qmills n (k : Z) u :=
  match n with
  | O => 1
  | S m => 1-IZR (2*k+1)*u*qmills m (k+1) u
  end.
Definition qterm k u := asym_coefficient k (2*u)*INR (fact (2*k)).
Lemma qterm_step k u :
  qterm (S k) u = -IZR (2*Z.of_nat k+1)*u*qterm k u.
Proof.
  unfold qterm,asym_coefficient.
  replace (2*S k)%nat with (S (S (2*k))) by lia.
  replace (2*Z.of_nat k+1)%Z with (Z.of_nat (S (2*k))) by lia.
  rewrite <- INR_IZR_INZ. cbn [fact pow]. rewrite !mult_INR, !S_INR.
  pose proof (pos_INR k). pose proof (lt_0_INR _ (lt_O_fact k)).
  rewrite !mult_INR. change (INR 2) with (1+1). field; split; lra.
Qed.
Lemma qmills_sum n k u :
  asym_polynomial (k+n) (2*u) = qprevious (fun j => asym_polynomial j (2*u)) k +
    qterm k u*qmills n (Z.of_nat k) u.
Proof.
  assert (A : forall j, asym_polynomial j (2*u) =
    qprevious (fun m => asym_polynomial m (2*u)) j + qterm j u).
  { intros [|j]; unfold qprevious,asym_polynomial,qterm; cbn [sum_f_R0]; ring. }
  revert k. induction n as [|n IH]; intro k.
  - rewrite Nat.add_0_r, A. cbn [qmills]. ring.
  - replace (k+S n)%nat with (S k+n)%nat by lia.
    rewrite IH, qterm_step. cbn [qprevious qmills]. rewrite A.
    replace (Z.of_nat k+1)%Z with (Z.of_nat (S k)) by lia. ring.
Qed.

Lemma qmills_tail u : 0 <= u <= 1/100 ->
  Rabs (tail_integral (2*u) - qmills 39 0 u) <= /2^70.
Proof.
  intro U. pose proof (tail_integral_asymptotic 39 (2*u) ltac:(lra)) as T.
  pose proof (qmills_sum 39 0 u) as E.
  change (asym_polynomial 39 (2*u)=0+(1/1*1)*qmills 39 0 u) in E.
  replace (0+1/1*1*qmills 39 0 u) with (qmills 39 0 u) in E by field.
  rewrite E in T. replace ((-1)^S 39) with 1 in T by (simpl pow; ring).
  assert (Bound : asym_next_coefficient 39 (2*u)*INR (fact (2*S 39)) <= /2^70).
  { unfold asym_next_coefficient. binary_factorials. interval with (i_prec 130). }
  apply Rabs_le. lra.
Qed.

Lemma qmills_error x : 10 <= x ->
  let d := exp (-x*x/2) * (inv_sqrt_pi / (x/sqrt 2)) / 2 in
  Rabs (normal_tail x - d*qmills 39 0 (1/x*(1/x))) <= Rabs d * /2^70.
Proof.
  intros X d. assert (A : 0 < x/sqrt 2) by (apply Rdiv_lt_0_compat; [lra|interval]).
  assert (E : /(x/sqrt 2) * /(x/sqrt 2) = 2*(1/x*(1/x))).
  { replace (/(x/sqrt 2) * /(x/sqrt 2)) with (sqrt 2*sqrt 2*(1/x*(1/x)))
      by (field; repeat split; first [lra | interval]).
    rewrite sqrt_sqrt by lra. reflexivity. }
  unfold normal_tail. rewrite <- positive_erfcx_gaussian by exact A.
  unfold positive_erfcx. rewrite E.
  replace (exp (-x*x/2) * (inv_sqrt_pi / (x/sqrt 2)*tail_integral (2*(1/x*(1/x)))) / 2)
    with (d * tail_integral (2*(1/x*(1/x)))) by (unfold d,Rdiv; ring).
  rewrite <- Rmult_minus_distr_l, Rabs_mult.
  apply Rmult_le_compat_l; [apply Rabs_pos|]. apply qmills_tail.
  assert (B : 0 <= 1/x <= 1/10).
  { split; [left; apply Rdiv_lt_0_compat; lra|]. unfold Rdiv.
    rewrite !Rmult_1_l. apply Rinv_le_contravar; lra. }
  nra.
Qed.
