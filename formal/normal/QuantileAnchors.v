(** Individual integration constants use the defining Gaussian, with
    the small-probability end as the anchor in each log cell. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core.
From Interval Require Import Tactic.
Require Import QuantileGaussian QuantilePolynomial QuantileReplay QuantileShape
  QuantileBounds QuantileAnalytic ErfcxConstants ErfcxFactorial NormalCentered NormalTailAnalytic.
Open Scope Z_scope.

Definition qh128 i := if qtail i then 2^(3+Z.of_nat ((i-23)/16)) else
  if qmedian i then 4 else 1.
Definition qm128 i := if qtail i then (qfactor i-2)*qh128 i else
  if qmedian i then 64 else 17+2*Z.of_nat i.

Open Scope R_scope.
Definition qh i := IZR (qh128 i)/128.
Definition qm i := IZR (qm128 i)/128.
Definition qanchor i :=
  let a := qwitness i in let h := qh i in let m := qm i in
  let y := if qtail i then exp (-m) else 1 in
  Rabs (quantile_density (qP a 0)*qP (zpder a) 0/(h*y)-1) <= /2^100 /\
  if qtail i then
    let r := qradius true in let g := quantile_log_cell m h r in
    Rabs (normal_tail (qP a r)-g) <= /2^66*g
  else
    Rabs (normal_tail (qP a 0)-m) <= (if qmedian i then 0 else /2^100).

Lemma qgauss_close n x y e :
  Rabs (/sqrt(2*PI)*x)*((x*x/2)^S n/IZR (factorial_integer (S n))) +
  Rabs ((/2 - /sqrt(2*PI)*x*qgauss n 0 (-x*x/2))-y) <= e ->
  Rabs (normal_tail x-y) <= e.
Proof.
  intro H. pose proof (qgauss_error n x) as T.
  pose proof (Rabs_triang (normal_tail x-(/2 - /sqrt(2*PI)*x*qgauss n 0 (-x*x/2)))
    ((/2 - /sqrt(2*PI)*x*qgauss n 0 (-x*x/2))-y)) as U.
  replace (normal_tail x-(/2 - /sqrt(2*PI)*x*qgauss n 0 (-x*x/2))+
    ((/2 - /sqrt(2*PI)*x*qgauss n 0 (-x*x/2))-y)) with (normal_tail x-y) in U by ring.
  lra.
Qed.

Lemma qmills_close x y e : 10 <= x ->
  let d := exp (-x*x/2)*(inv_sqrt_pi/(x/sqrt 2))/2 in
  Rabs d*/2^70 + Rabs (d*qmills 39 0 (1/x*(1/x))-y) <= e ->
  Rabs (normal_tail x-y) <= e.
Proof.
  intros X d H. pose proof (qmills_error x X) as T. cbn zeta in T. fold d in T.
  set (z := d*qmills 39 0 (1/x*(1/x))) in *.
  pose proof (Rabs_triang (normal_tail x-z) (z-y)) as U.
  replace (normal_tail x-z+(z-y)) with (normal_tail x-y) in U by ring. lra.
Qed.

Lemma qP_zero a : qP a 0 = IZR (hd 0%Z a)/IZR qden.
Proof. destruct a; unfold qP; cbn [hd zpeval]; unfold Rdiv; ring. Qed.

Ltac qanchor_data i :=
  let h := eval vm_compute in (qh128 i) in
  let m := eval vm_compute in (qm128 i) in
  let a := eval vm_compute in (qwitness i) in
  let b := eval vm_compute in (hd 0%Z (zpder a)) in
  let z := eval vm_compute in (qden) in
  unfold qanchor, qh, qm; cbn zeta;
  change (qh128 i) with h; change (qm128 i) with m;
  change (qwitness i) with a;
  rewrite !qP_zero; change (hd 0%Z (zpder a)) with b;
  unfold qtail, qmedian; cbn [Nat.leb Nat.eqb hd qradius];
  unfold quantile_density, inv_sqrt_pi, quantile_log_cell, qP;
  cbn [zpeval]; change qden with z.

Ltac qanchor_series n prec :=
  apply (qgauss_close n);
  let f := eval vm_compute in (factorial_integer (S n)) in
  change (factorial_integer (S n)) with f;
  cbv [qgauss Z.add Z.mul Pos.add Pos.add_carry Pos.mul];
  interval with (i_prec prec).
Ltac qanchor_mills :=
  apply qmills_close; [interval with (i_prec 150)|];
  cbn zeta; unfold inv_sqrt_pi;
  cbv [qmills Z.add Z.mul Pos.add Pos.add_carry Pos.mul];
  interval with (i_prec 150).

Ltac qanchor_start i :=
  qanchor_data i; split; [interval with (i_prec 160)|];
  match goal with |- Rabs (normal_tail ?x - _) <= _ =>
    interval_intro x with (i_prec 320); generalize dependent x end;
  intros x E.

Lemma qanchor_median : qanchor 22.
Proof.
  qanchor_data 22%nat. split; [interval with (i_prec 160)|].
  rewrite normal_tail_complement. unfold normal_center.
  unfold Rdiv. rewrite !Rmult_0_l, !Rmult_0_r.
  apply Rabs_le; lra.
Qed.
