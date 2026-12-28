(** Logarithm of a positive double-word probability: the reciprocal ln high-word
    kernel, one rounded low/high division, and a first-order correction. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Eft RoundingConstant.
Require Import StageGappa Ln1pApprox Ln1pLemmas LnNormalized LnStageEvaluation NormalLogSensitivity NormalCenterFastTail.
Open Scope R_scope.

(** The normalizer already accounts for the full exponent. The
    reciprocal stage is used before its standalone rounding decision. *)
Definition normal_log_high64 x :=
  let '(e, _, y, _) := LnReduction.reduce x in
  let '(s, t, _) := ln_parts e y in two_sum64 s t.

Lemma normal_log_high_ieee x : finite x -> /1024 <= B x <= 7/8 ->
  let '(h,l) := normal_log_high64 x in
  finite h /\ finite l /\ B h = rndF (B h+B l) /\
  Rabs (B h) <= 1024 /\ Rabs (B l) <= 2048 /\
  Rabs (B h+B l-ln (B x)) <= bpow radix2 (-65).
Proof.
  intros Fx X.
  pose proof (LnReduction.reduce_ok x Fx ltac:(lra)) as Red.
  pose proof (reduced_stage_exponent_zero x) as Z0.
  unfold normal_log_high64.
  destruct (LnReduction.reduce x) as [[[e i] y] r].
  destruct Red as [I [_ [Fy [Y [_ [Value E]]]]]].
  destruct Z0 as [Zero _].
  destruct (LnReduction.ln_range i I) as [Min [Max _]].
  assert (Domain : bpow radix2 (-53) <= B y <= bpow radix2 1020).
  { split; [bpow_num; lra | apply Rle_trans with 2; [lra | change 2 with (bpow radix2 1); apply bpow_le; lia]]. }
  assert (Ne : e = 0%Z -> B y <> 1).
  { intros Eq One; rewrite Value, Eq, One in X; change (/1024 <= 1*1 <= 7/8) in X; lra. }
  assert (Log : ln (B x) = IZR e * ln 2 + ln (B y)).
  { rewrite Value, ln_mult, ln_bpow; [reflexivity | apply bpow_gt_0 | lra]. }
  pose proof (ln_eval_bounded e y Fy Domain ltac:(lia)) as Ev.
  rewrite Zero in Ev. change (bpow radix2 (-0)) with 1 in Ev. rewrite Rmult_1_r in Ev.
  specialize (Ev Ne). cbv zeta in Ev. rewrite <- Log in Ev.
  destruct (ln_parts e y) as [[s t] eps].
  destruct Ev as [Fs [Ft [Fe [[E0 Eu] [S [T Main]]]]]].
  specialize (Main (ln (B x)) ltac:(rewrite Rminus_diag_eq, Rabs_R0 by reflexivity;
    apply Rmult_le_pos; [left; apply Rinv_0_lt_compat, pow_lt; lra | apply Rabs_pos])).
  assert (Error : Rabs (B s+B t-ln (B x)) <= bpow radix2 (-65)).
  { rewrite Rabs_minus_sym. pose proof (Rabs_pos (B t)); pose proof (bpow_gt_0 radix2 (-53)); nra. }
  pose proof (two_sum_ieee s t Fs Ft
    ltac:(eapply Rle_trans; [exact S | apply bpow_le; lia])
    ltac:(apply Rle_trans with 1; [lra | change 1 with (bpow radix2 0); apply bpow_le; lia])) as Sum.
  destruct (two_sum64 s t) as [h l]. destruct Sum as [Fh [Fl [High Total]]].
  assert (Range : Rabs (B s+B t) <= 16).
  { assert (-8 <= ln (B x) <= 0) by (split; interval with (i_prec 80)).
    apply Rabs_le_inv in Error; apply Rabs_le; bpow_num_all; lra. }
  assert (H : Rabs (B h) <= 16).
  { rewrite High. change 16 with (bpow radix2 4). apply normal_center_round_bound; [exact Range | lia]. }
  apply Rabs_le_inv in Range.
  rewrite Total. repeat split; try assumption; try lra.
  apply Rabs_le_inv in H; apply Rabs_le; lra.
Qed.

Definition normal_log_dw64 h l :=
  let '(a,b):=normal_log_high64 h in add_f64_64 a b (fdiv l h).

Theorem normal_log_dw_ieee h l : finite h -> finite l ->
  /1024<=B h<=7/8 -> Rabs(B l)<=bpow radix2 (-53) ->
  let '(a,b):=normal_log_dw64 h l in
  finite a /\ finite b /\ B a=rndF(B a+B b) /\
  Rabs((B a+B b)-ln(B h+B l))<=bpow radix2 (-65)+bpow radix2 (-83).
Proof.
  intros Fh Fl H L.
  set(q:=B l/B h).
  assert(Q : Rabs q<=bpow radix2 (-43)).
  { unfold q,Rdiv;rewrite Rabs_mult,Rabs_Rinv,(Rabs_pos_eq(B h)) by lra.
    assert(Inv : 0<=/B h<=1024)by(split;interval with(i_prec 80)).
    pose proof(Rabs_pos(B l));bpow_num_all;nra. }
  assert(Domain : bnd 1 (-43) q)by(unfold bnd;rewrite Rmult_1_l;exact Q).
  destruct(fdiv_bnd 1 (-43) l h Fl ltac:(lra)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Domain)as[Fq [Qvalue Qbound]].
  fold q in Qvalue;unfold bnd in Qbound;rewrite Rmult_1_l in Qbound.
  pose proof(rnd_err_below q (-43)ltac:(lia)Q)as Division.
  rewrite <-Qvalue in Division;change(-43-54)%Z with(-97)%Z in Division.
  assert(Taylor : Rabs(ln(1+q)-q)<=bpow radix2 (-85)).
  { pose proof(ln1p_linear q ltac:(bpow_num_all;lra))as Remainder.
    eapply Rle_trans;[exact Remainder|].
    assert(Qsquare : q*q<=bpow radix2 (-43)^2).
    { apply Rabs_le_inv in Q;bpow_num_all;nra. }
    apply(Rmult_le_reg_r(1-Rabs q));[bpow_num_all;lra|].
    unfold Rdiv;rewrite Rmult_assoc,Rinv_l,Rmult_1_r by(bpow_num_all;lra).
    bpow_num_all;nra. }
  assert(Identity : ln(B h+B l)=ln(B h)+ln(1+q)).
  { replace(B h+B l)with(B h*(1+q))by(unfold q;field;lra).
    rewrite ln_mult;[reflexivity|lra|apply Rabs_le_inv in Q;bpow_num_all;lra]. }
  pose proof(normal_log_high_ieee h Fh H)as Log.
  unfold normal_log_dw64;destruct(normal_log_high64 h)as[u v].
  destruct Log as[Fu [Fv [Norm [U [V LogError]]]]].
  assert(LogRange : -8<=ln(B h)<= -/8)by(split;interval with(i_prec 80)).
  assert(SumRange : Rabs(B u+B v+B(fdiv l h))<=16).
  { pose proof(Rabs_triang_inv(B u+B v)(ln(B h)))as Words.
    pose proof(Rabs_triang(B u+B v)(B(fdiv l h)))as Sum.
    rewrite(Rabs_left1(ln(B h)))in * by lra;bpow_num_all;nra. }
  assert(Bound : forall w,Rabs(B w)<=2048 -> bnd 1 11 (B w)).
  { intros w W;unfold bnd;rewrite Rmult_1_l;change(bpow radix2 11)with 2048;exact W. }
  destruct(add_f64_64_ok 1 11 u v (fdiv l h) Fu Fv Fq
    (Bound u ltac:(lra))(Bound v V)(Bound (fdiv l h) ltac:(bpow_num_all;lra))
    ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia))as[Fa [Fb Value]].
  pose proof(add_f64_dw(B u)(B v)(B(fdiv l h))(B_fmt u)(B_fmt v)(B_fmt _)Norm)as Normalized.
  pose proof(add_f64_ieee u v (fdiv l h)Fu Fv Fq Norm
    ltac:(eapply Rle_trans;[exact U|interval with(i_prec 80)])
    ltac:(eapply Rle_trans;[exact V|interval with(i_prec 80)])
    ltac:(eapply Rle_trans;[exact Qbound|interval with(i_prec 80)]))as Relative.
  rewrite <-Value in Normalized;destruct(add_f64_64 u v (fdiv l h))as[a b];cbn[fst snd]in *.
  destruct Relative as[_ [_ Relative]].
  assert(Nonzero : B u+B v+B(fdiv l h)<>0).
  { apply Rabs_le_inv in LogError,Qbound;bpow_num_all;lra. }
  assert(Evaluation : Rabs((B a+B b)-(B u+B v+B(fdiv l h)))<=bpow radix2 (-101)).
  { replace((B a+B b)-(B u+B v+B(fdiv l h)))with
      ((((B a+B b)-(B u+B v+B(fdiv l h)))/(B u+B v+B(fdiv l h)))*(B u+B v+B(fdiv l h)))by(field;exact Nonzero).
    rewrite Rabs_mult;pose proof(Rabs_pos(B u+B v+B(fdiv l h))).
    pose proof(Rabs_pos(((B a+B b)-(B u+B v+B(fdiv l h)))/(B u+B v+B(fdiv l h)))).
    unfold prec in Relative;change(- (53))%Z with(-53)%Z in Relative;bpow_num_all;nra. }
  repeat split;try assumption.
  rewrite Identity;replace((B a+B b)-(ln(B h)+ln(1+q)))with
    (((B a+B b)-(B u+B v+B(fdiv l h)))+((B u+B v)-ln(B h))+
     ((B(fdiv l h)-q)-(ln(1+q)-q)))by ring.
  eapply Rle_trans;[apply Rabs_triang|].
  eapply Rle_trans;[apply Rplus_le_compat;[apply Rabs_triang|apply Rabs_triang]|].
  rewrite Rabs_Ropp;bpow_num_all;lra.
Qed.
