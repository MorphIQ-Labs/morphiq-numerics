(** Integer replay of the polynomial ODE. Coefficients have denominator
    D = 2^256. The residual has denominator D^3, so all convolutions
    and comparisons are exact integer operations. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Coquelicot Require Import Coquelicot.
From Flocq Require Import Core.
From Interval Require Import Tactic.
Require Import QuantileBounds QuantileCells QuantileAnalytic.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint zpadd (a b : list Z) :=
  match a,b with
  | [],_ => b
  | _,[] => a
  | h::t,k::u => (h+k)::zpadd t u
  end.
Definition zpscale k := map (Z.mul k).
Fixpoint zpmul (a b : list Z) :=
  match a with
  | [] => []
  | h::t => zpadd (zpscale h b) (0 :: zpmul t b)
  end.
Fixpoint zpder (a : list Z) :=
  match a with
  | [] => []
  | _::t => match t with [] => [] | _ => zpadd t (0 :: zpder t) end
  end.
Fixpoint zpnorm (a : list Z) :=
  match a with [] => 0 | h::t => Z.abs h + zpnorm t end.
Definition zplower a := hd 0 a - 2*zpnorm (tl a).
Definition zpres a b :=
  let d := zpder a in
  zpadd (zpscale (qden*qden) (zpder d))
    (zpadd (zpscale (qden*b) d) (zpscale (-1) (zpmul a (zpmul d d)))).
Definition zprcheck a b :=
  let r := zpres a b in let d := zpder a in
  Nat.leb (length d) 64 && Nat.leb (length r) 64 &&
  (0 <? zplower d) && (2^67*zpnorm r <=? qden*qden*zplower d).

Open Scope R_scope.
Fixpoint zpeval (a : list Z) (x : R) :=
  match a with [] => 0 | h::t => IZR h+x*zpeval t x end.
Definition qP a x := zpeval a x / IZR qden.

Lemma zpadd_eval a b x : zpeval (zpadd a b) x = zpeval a x + zpeval b x.
Proof.
  revert b. induction a as [|h t IH]; intros [|k u]; cbn [zpadd zpeval]; try ring.
  rewrite plus_IZR, IH. ring.
Qed.
Lemma zpscale_eval k a x : zpeval (zpscale k a) x = IZR k*zpeval a x.
Proof.
  unfold zpscale. induction a as [|h t IH]; cbn [map zpeval]; [ring|].
  rewrite mult_IZR, IH. ring.
Qed.
Lemma zpmul_eval a b x : zpeval (zpmul a b) x = zpeval a x*zpeval b x.
Proof.
  induction a as [|h t IH]; cbn [zpmul zpeval]; [ring|].
  rewrite zpadd_eval, zpscale_eval. cbn [zpeval]. rewrite IH. ring.
Qed.
Lemma zpder_eval a x : derivable_pt_lim (zpeval a) x (zpeval (zpder a) x).
Proof.
  apply is_derive_Reals. induction a as [|h t IH].
  - change (is_derive (fun _ : R => 0) x 0). auto_derive; trivial.
  - change (is_derive (fun y : R => IZR h + y*zpeval t y) x (zpeval (zpder (h::t)) x)).
    assert (E : zpeval (zpder (h::t)) x = (zpeval t x + x*zpeval (zpder t) x)%R).
    { destruct t as [|k u]; cbn [zpder zpeval]; [ring|].
      rewrite zpadd_eval. cbn [zpeval]. ring. }
    rewrite E. auto_derive; [eexists; exact IH|rewrite (is_derive_unique (fun y : R => zpeval t y) _ _ IH); ring].
Qed.
Lemma qP_der a x : derivable_pt_lim (qP a) x (qP (zpder a) x).
Proof.
  unfold qP, Rdiv. apply is_derive_Reals.
  pose proof (proj2 (is_derive_Reals _ _ _) (zpder_eval a x)) as D.
  auto_derive; [eexists; exact D|rewrite (is_derive_unique (fun y : R => zpeval a y) _ _ D); ring].
Qed.

Definition zr := 1+1/65536.
Lemma zpabs a x : Rabs x <= zr ->
  Rabs (zpeval a x) <= IZR (zpnorm a)*zr^length a.
Proof.
  intro X. assert (P : 1 <= zr) by (unfold zr; lra).
  induction a as [|h t IH]; cbn [zpeval zpnorm length pow].
  - rewrite Rabs_R0. lra.
  - rewrite plus_IZR, abs_IZR.
    eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult.
    assert (H : 1 <= zr^length t) by (clear -P; induction (length t); cbn [pow]; nra).
    pose proof (Rabs_pos (IZR h)).
    assert (Y : Rabs x*Rabs (zpeval t x) <= zr*(IZR (zpnorm t)*zr^length t))
      by (apply Rmult_le_compat; auto using Rabs_pos).
    assert (Z : 1 <= zr*zr^length t) by nra. nra.
Qed.

Lemma zpbound a x : (length a <= 64)%nat -> Rabs x <= zr ->
  Rabs (zpeval a x) <= 2*IZR (zpnorm a).
Proof.
  intros L X. pose proof (zpabs a x X) as H.
  assert (P : 0 <= IZR (zpnorm a)).
  { apply IZR_le. clear. induction a; cbn [zpnorm]; lia. }
  assert (U : zr^length a <= zr^64).
  { clear -L. induction L; [lra|]. cbn [pow]. assert (0<=zr^m) by (apply pow_le; unfold zr; lra). unfold zr in *. lra. }
  assert (V : zr^64 <= 2) by (unfold zr; interval).
  nra.
Qed.

Lemma zplower_ok a x : (length a <= 64)%nat -> Rabs x <= zr ->
  IZR (zplower a) <= zpeval a x.
Proof.
  intros L X. destruct a as [|h t]; [cbn; lra|].
  pose proof (zpbound (0%Z::t) x L X) as H.
  cbn [zpeval zpnorm] in H. rewrite Z.abs_0, Z.add_0_l in H.
  apply Rabs_le_inv in H.
  unfold zplower. cbn [hd tl zpeval]. rewrite minus_IZR,mult_IZR. lra.
Qed.

Lemma zpres_eval a b x :
  qP (zpder (zpder a)) x + qreal b*qP (zpder a) x - qP a x*(qP (zpder a) x)^2 =
  zpeval (zpres a b) x / (IZR qden)^3.
Proof.
  unfold zpres, qP, qreal. rewrite !zpadd_eval, !zpscale_eval, !zpmul_eval, !mult_IZR.
  field. pose proof qden_pos. lra.
Qed.

Theorem quantile_residual_ok a b W r :
  zprcheck a b = true -> r <= zr ->
  (forall x, -r <= x <= r -> derivable_pt_lim W x (-qreal b * W x) /\ 0 < W x) ->
  quantile_residual_bound (qP a) (qP (zpder a)) (qP (zpder (zpder a))) W (qreal b) r.
Proof.
  unfold zprcheck. rewrite !andb_true_iff, !Nat.leb_le, Z.ltb_lt, Z.leb_le.
  intros [[[D R] P] E] U H x X. specialize (H x X).
  assert (Y : Rabs x <= zr) by (apply Rabs_le; lra).
  pose proof (zplower_ok _ _ D Y) as L.
  pose proof (zpbound _ _ R Y) as B.
  apply IZR_lt in P. apply IZR_le in E. rewrite !mult_IZR in E.
  change (IZR (2^67)) with 147573952589676412928 in E.
  split; [apply qP_der|]. split; [apply qP_der|].
  split; [exact (proj1 H)|]. split.
  - unfold qP. apply Rdiv_lt_0_compat; [lra|apply qden_pos].
  - split; [exact (proj2 H)|]. rewrite zpres_eval.
    unfold qP. pose proof qden_pos as Q.
    rewrite Rabs_div by (apply pow_nonzero; lra).
    rewrite (Rabs_pos_eq (IZR qden ^ 3)) by (apply pow_le; lra).
    apply Rmult_le_reg_r with (IZR qden ^ 3); [apply pow_lt; lra|].
    replace (Rabs (zpeval (zpres a b) x) / IZR qden ^ 3 * IZR qden ^ 3)
      with (Rabs (zpeval (zpres a b) x)) by (field; lra).
    replace (/2^66*(zpeval (zpder a) x / IZR qden)*IZR qden ^ 3)
      with (IZR qden*IZR qden*zpeval (zpder a) x/73786976294838206464) by (field; lra).
    assert (M : IZR qden*IZR qden*IZR (zplower (zpder a)) <=
      IZR qden*IZR qden*zpeval (zpder a) x) by (apply Rmult_le_compat_l; nra).
    lra.
Qed.
