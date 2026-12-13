(** The bounded log-CDF's accelerated result is a normal binary64 number
    ([docs/fast_log_cdf.md]). On the positive branch the error bound alone
    does not exclude a subnormal or zero result, since its absolute term
    [2^-48] exceeds [abs(L)] near [x = 8]; normality follows from the last
    operation's exact operand, a product of magnitude at least [2^-1022]. The
    first part of the proof repeats [fast_logcdf_positive_ok]'s binary64
    sequence to reach that operand. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core Mult_error Sterbenz IEEE754.Binary IEEE754.Bits.
From Coquelicot Require Import Coquelicot.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add RoundingConstant RoundingCore RoundingTest Encodings.
Require Import Reals ZArith Lia Lra Psatz Bool.
From Flocq Require Import Core Mult_error Sterbenz IEEE754.Binary IEEE754.Bits.
From Coquelicot Require Import Coquelicot.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add RoundingConstant RoundingCore RoundingTest Encodings.
Require Import ExpFast StageGappa ErfcxConstants ErfcxDecision ErfcxGaussianTarget ErfcxPublicModel NormalConstants
  NormalComparisons NormalErfcxSensitivity NormalErfcxFastScaled NormalTailAnalytic
  NormalTailRange NormalFastDispatch NormalAccurateCentralCdf NormalPublicEntry NormalPublicModel
  FastExp FastErfcx FastLn FastNormalArgument FastNormal FastLogCdf.
Open Scope R_scope.


Lemma fast_logcdf_round_normal v : bpow radix2(-1022) <= Rabs v ->
  bpow radix2(-1022) <= Rabs (rndF v).
Proof.
  intros H. apply abs_round_ge_generic; [exact _ | exact _ | | exact H].
  apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
Qed.

Theorem fast_logcdf_positive_normal a : finite a -> bpow radix2(-33)<=B a<=8 ->
  bpow radix2(-1022) <= Rabs (B (fast_logcdf_positive64 a)).
Proof.
  intros Fa A.
  assert (Apos : 0<B a)by(pose proof(bpow_gt_0 radix2(-33));lra).
  destruct(fast_logcdf_lower_relative a Fa A)as[Fq [Qrange Qrel]].
  set(qh:=fast_normal_lower64 a)in *.
  destruct(erfcx_pow2_ok 0 ltac:(lia))as[Fone One];change(bpow radix2 0)with 1 in One.
  pose proof(bpow_gt_0 radix2(-52))as P52.
  (* w = RN(1 - qh): within 2^-54 of 1 - qh, in [1/4, 1 - 2^-52]. *)
  assert (Wbound : bnd 1 0 (B(erfcx_pow2 0)-B qh)).
  { rewrite One;unfold bnd;rewrite Rmult_1_l;change(bpow radix2 0)with 1;apply Rabs_le;bpow_num_all;lra. }
  destruct(fsub_bnd 1 0 (erfcx_pow2 0)qh Fone Fq ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Wbound)as[Fw [W _]].
  rewrite One in W;set(w:=fsub(erfcx_pow2 0)qh)in *.
  assert (Werror : Rabs(B w-(1-B qh))<=bpow radix2(-54)).
  { rewrite W;apply(rnd_err_below _ 0);[lia|];rewrite Rabs_pos_eq by(bpow_num_all;lra);
    change(bpow radix2 0)with 1;bpow_num_all;lra. }
  assert (Wup : B w<=1-bpow radix2(-52)).
  { rewrite W;replace(1-bpow radix2(-52))with(IZR 4503599627370495*bpow radix2(-52))by(bpow_num_all;lra).
    apply round_le_generic;[exact _|exact _|apply bnd_fmt;lia|bpow_num_all;lra]. }
  assert (Wlow : /4<=B w).
  { rewrite W;change(/4)with(bpow radix2(-2));apply round_ge_generic;[exact _|exact _| |bpow_num_all;lra].
    apply generic_format_bpow;unfold FLT_exp,emin,prec;lia. }
  assert (Wrange : /4<=B w<=1-bpow radix2(-52))by lra.
  (* d = RN(1 - w): one relative rounding. *)
  assert (Dexact : bpow radix2(-52)-bpow radix2(-54)<=1-B w<=3/4).
  { pose proof(Rabs_le_inv _ _ Werror);bpow_num_all;lra. }
  assert (Dbound : bnd 1 0 (B(erfcx_pow2 0)-B w)).
  { rewrite One;unfold bnd;rewrite Rmult_1_l;change(bpow radix2 0)with 1;apply Rabs_le;bpow_num_all;lra. }
  destruct(fsub_bnd 1 0 (erfcx_pow2 0)w Fone Fw ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Dbound)as[Fd [D _]].
  rewrite One in D;set(d:=fsub(erfcx_pow2 0)w)in *.
  assert (Dnormal : bpow radix2(-1022)<=Rabs(1-B w)).
  { rewrite Rabs_pos_eq by(bpow_num_all;lra);eapply Rle_trans;[|exact(proj1 Dexact)];bpow_num_all;lra. }
  pose proof(rnd_rel _ Dnormal)as Derror.
  change(Rabs(rndF(1-B w)-(1-B w))<=bpow radix2(-53)*Rabs(1-B w))in Derror.
  rewrite <-D in Derror.
  rewrite(Rabs_pos_eq(1-B w))in Derror by(bpow_num_all;lra).
  destruct(fast_logcdf_ratio_range(B qh)(B w)(B d)Qrange Werror Derror)as[Dpos Ratio].
  (* g = ln_fast(w). *)
  assert (Wpos : 0<B w)by lra.
  destruct(fast_logcdf_ln_ok w Fw Wpos)as[Fg Gerror].
  set(g:=fast_ln_regular64 w)in *.
  (* r = RN(qh / d). *)
  assert (Rbound : bnd 1 1 (B qh/B d)).
  { unfold bnd;rewrite Rmult_1_l;change(bpow radix2 1)with 2;apply Rabs_le;lra. }
  destruct(fdiv_bnd 1 1 qh d Fq ltac:(lra)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Rbound)as[Fr [R _]].
  set(r:=fdiv qh d)in *.
  assert (Rnormal : bpow radix2(-1022)<=Rabs(B qh/B d))by(rewrite Rabs_pos_eq by lra;bpow_num_all;lra).
  pose proof(rnd_rel _ Rnormal)as Rerror.
  change(Rabs(rndF(B qh/B d)-B qh/B d)<=bpow radix2(-53)*Rabs(B qh/B d))in Rerror.
  rewrite <-R in Rerror.
  rewrite(Rabs_pos_eq(B qh/B d))in Rerror by lra.
  (* The product: its range from the real lemma, then one rounding. *)
  destruct(fast_logcdf_product_range(B qh)(B w)(B d)(B g)(B r)Qrange Werror Wrange Derror Gerror Rerror)
    as[Gneg [Rr [Pneg [Pbox Pnormal]]]].
  assert (Pbound : bnd 1 1 (B g*B r)).
  { unfold bnd;rewrite Rmult_1_l;change(bpow radix2 1)with 2;apply Rabs_le;exact Pbox. }
  destruct(fmul_bnd 1 1 g r Fg Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Pbound)as[Fp [P _]].
  unfold fast_logcdf_positive64;fold qh;fold w;fold d;fold g;fold r.
  rewrite P. apply fast_logcdf_round_normal, Pnormal.
Qed.

(** On the whole accelerated domain the result is finite, negative and normal. *)
Theorem fast_logcdf_entry_normal x : finite x -> fast_logcdf_screen64 x=true ->
  finite(fast_logcdf_entry64 x) /\ B(fast_logcdf_entry64 x)<0 /\
  bpow radix2(-1022) <= Rabs (B(fast_logcdf_entry64 x)).
Proof.
  intros Fx Screen.
  destruct(fast_logcdf_entry_ok x Fx Screen)as[F [Neg _]].
  split;[exact F|];split;[exact Neg|].
  assert(Fa : finite(b64_abs x))by(unfold b64_abs;destruct x;exact Fx).
  assert(Fzero : finite normal_zero)by reflexivity.
  assert(Zero : B normal_zero=0)by reflexivity.
  pose proof(proj1(fast_logcdf_screen_finite x Fx)Screen)as Domain.
  unfold fast_logcdf_entry64;rewrite Screen.
  destruct(normal_lt x normal_zero)eqn:Sign.
  - apply normal_lt_true in Sign;try assumption;rewrite Zero in Sign.
    destruct Domain as[[_ D]|[P _]];[|lra].
    rewrite Rabs_left in D by exact Sign.
    destruct(fast_logcdf_negative_ok(b64_abs x)Fa ltac:(rewrite B_abs,(Rabs_left(B x)Sign);exact D))as[_ [Half _]].
    rewrite Rabs_left by lra.
    apply Rle_trans with(/2);[|lra].
    change(/2)with(bpow radix2(-1));apply bpow_le;lia.
  - apply normal_lt_false in Sign;try assumption;rewrite Zero in Sign.
    destruct Domain as[[N _]|[_ D]];[lra|].
    rewrite Rabs_pos_eq in D by exact Sign.
    apply fast_logcdf_positive_normal;[exact Fa|rewrite B_abs,(Rabs_pos_eq(B x)Sign);exact D].
Qed.
