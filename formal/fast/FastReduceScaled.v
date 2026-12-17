(** Exact evaluation of the fixed reduction graph in units of 2^52.
    This is an arithmetic identity, not a weaker error budget. Overflow of
    the scaled binary64 computation is rejected by the implementation. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core.
From Binary64 Require Import Binary64Add Grid.
Require Import ExpReduction FastReduceBinary.
Open Scope R_scope.

Definition energy_scale := bpow radix2 52.
Definition energy_normal := bpow radix2 (-1022).
Definition energy_grid := bpow radix2 (-1074).

Lemma rounded_on_binary64_grid x : on_grid (-1074) (rndF x).
Proof.
  apply grid_le with (cexp radix2 (FLT_exp emin prec) (rndF x)).
  - unfold cexp, FLT_exp, emin. lia.
  - apply grid_fmt, fmtF_rnd.
Qed.

Lemma energy_scale_format x : fmtF x -> fmtF (x*energy_scale).
Proof.
  intros F. apply (scaled_fmt_grid x (-1074) 52); [exact F| |lia].
  apply grid_le with (cexp radix2 (FLT_exp emin prec) x).
  - unfold cexp, FLT_exp, emin. lia.
  - now apply grid_fmt.
Qed.

Lemma small_grid_exponent x : x<>0 -> Rabs x<bpow radix2 (-1021) ->
  cexp radix2 (FLT_exp emin prec) x=(-1074)%Z.
Proof.
  intros N H. pose proof (mag_le_bpow radix2 x (-1021) N H).
  unfold cexp, FLT_exp, emin, prec. lia.
Qed.

(** Translation by the first normal value moves the subnormal grid to a
    normal binade. Its offset is 2^52 grid units, an even integer, so the
    nearest-even tie decision is unchanged, including rounding to zero. *)
Theorem energy_bias_round x : 0<=x<energy_normal ->
  rndF (x+energy_normal)=rndF x+energy_normal.
Proof.
  intros X.
  assert (Npos : 0<energy_normal) by apply bpow_gt_0.
  assert (Next : bpow radix2 (-1021)=2*energy_normal).
  { unfold energy_normal. replace (-1021)%Z with (1 + -1022)%Z by lia.
    rewrite bpow_plus. reflexivity. }
  destruct (Req_dec x 0) as [->|Nz].
  - rewrite Rplus_0_l, (round_0 radix2 (FLT_exp emin prec) (Znearest ne)), Rplus_0_l.
    apply round_generic; [typeclasses eauto|].
    apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
  - assert (Cx : cexp radix2 (FLT_exp emin prec) x=(-1074)%Z).
    { apply small_grid_exponent; [exact Nz|]. rewrite Rabs_pos_eq by lra.
      rewrite Next. lra. }
    assert (Cb : cexp radix2 (FLT_exp emin prec) (x+energy_normal)=(-1074)%Z).
    { apply small_grid_exponent; [lra|]. rewrite Rabs_pos_eq by lra.
      rewrite Next. lra. }
    assert (Shift : energy_normal*bpow radix2 1074=IZR (2^52)).
    { unfold energy_normal. rewrite <-bpow_plus. reflexivity. }
    assert (Back : IZR (2^52)*bpow radix2 (-1074)=energy_normal).
    { change (IZR (2^52)) with (bpow radix2 52).
      rewrite <-bpow_plus. reflexivity. }
    unfold round, scaled_mantissa. rewrite Cx,Cb.
    change (- -1074)%Z with 1074%Z.
    rewrite Rmult_plus_distr_r, Shift, znearest_shift by reflexivity.
    unfold F2R; cbn [Fnum Fexp]. rewrite plus_IZR, Rmult_plus_distr_r, Back.
    reflexivity.
Qed.

(** The second FMA removes the bias and scales in one rounding. Its exact
    result is already representable: even the smallest nonzero product
    becomes normal at 2^-1022. *)
Theorem energy_biased_square x : 0<=x<energy_normal ->
  rndF (rndF (x+energy_normal)*energy_scale-energy_normal*energy_scale)=
  rndF x*energy_scale.
Proof.
  intros X. rewrite energy_bias_round by exact X.
  replace ((rndF x+energy_normal)*energy_scale-energy_normal*energy_scale)
    with (rndF x*energy_scale) by ring.
  apply round_generic; [typeclasses eauto|].
  apply energy_scale_format, fmtF_rnd.
Qed.

Definition energy_scaled_square x :=
  if Rlt_dec (Rabs x) (bpow radix2 (-511)) then
    rndF (rndF (x*x+energy_normal)*energy_scale-energy_normal*energy_scale)
  else rndF (rndF (x*x)*energy_scale).

Theorem energy_scaled_square_exact x :
  energy_scaled_square x=rndF (x*x)*energy_scale.
Proof.
  unfold energy_scaled_square. destruct Rlt_dec as [Tiny|Large].
  - apply energy_biased_square. split; [nra|].
    assert (P : 0<bpow radix2 (-511)) by apply bpow_gt_0.
    assert (S : bpow radix2 (-511)*bpow radix2 (-511)=energy_normal).
    { rewrite <-bpow_plus. reflexivity. }
    pose proof (Rabs_pos x). pose proof (Rsqr_abs x).
    unfold Rsqr in *. nra.
  - apply round_generic; [typeclasses eauto|].
    apply energy_scale_format, fmtF_rnd.
Qed.

(** Addition of binary64 numbers has no additional subnormal rounding:
    sum_round connects it to the unbounded-exponent model, where powers of
    two commute with rounding. This includes subnormal sums and zero. *)
Theorem energy_scaled_add a b : fmtF a -> fmtF b ->
  rndF (a*energy_scale+b*energy_scale)=rndF (a+b)*energy_scale.
Proof.
  intros Fa Fb.
  rewrite sum_round by (apply energy_scale_format; assumption).
  replace (a*energy_scale+b*energy_scale) with ((a+b)*energy_scale) by ring.
  unfold energy_scale. rewrite round_bpow_flx, <-sum_round by assumption.
  reflexivity.
Qed.

Theorem energy_unscale_exact a : fmtF a ->
  rndF ((a*energy_scale)*bpow radix2 (-52))=a.
Proof.
  intros F. unfold energy_scale. rewrite Rmult_assoc, <-bpow_plus.
  change (bpow radix2 (52 + -52)) with 1.
  rewrite Rmult_1_r. apply round_generic; auto with typeclass_instances.
Qed.

Theorem energy_scaled_complex re im :
  rndF (energy_scaled_square re+energy_scaled_square im)=
  rndF (rndF (re*re)+rndF (im*im))*energy_scale.
Proof.
  rewrite !energy_scaled_square_exact.
  apply energy_scaled_add; apply fmtF_rnd.
Qed.

Fixpoint energy_evaluate {A} (term : A -> R) (t : tree A) : R :=
  match t with
  | Tzero => 0
  | Tleaf a => term a
  | Tadd l r => rndF (energy_evaluate term l+energy_evaluate term r)
  end.

Lemma energy_evaluate_format {A} term (t : tree A) :
  (forall a, fmtF (term a)) -> fmtF (energy_evaluate term t).
Proof.
  intros F. destruct t; cbn [energy_evaluate].
  - apply generic_format_0.
  - apply F.
  - apply fmtF_rnd.
Qed.

(** Applies to every seeded residue and every merge subtree, not just one
    row length. The same lemma permits changing units at any completed
    residue update: unscaling preserves each partial exactly. *)
Theorem energy_scaled_tree {A} term (t : tree A) :
  (forall a, fmtF (term a)) ->
  energy_evaluate (fun a => term a*energy_scale) t=
  energy_evaluate term t*energy_scale.
Proof.
  intros F. induction t; cbn [energy_evaluate].
  - ring.
  - reflexivity.
  - rewrite IHt1,IHt2. apply energy_scaled_add;
      now apply energy_evaluate_format.
Qed.

Theorem energy_scaled_tree_unscale {A} term (t : tree A) :
  (forall a, fmtF (term a)) ->
  rndF (energy_evaluate (fun a => term a*energy_scale) t*bpow radix2 (-52))=
  energy_evaluate term t.
Proof.
  intros F. rewrite energy_scaled_tree by exact F.
  apply energy_unscale_exact. now apply energy_evaluate_format.
Qed.

Print Assumptions energy_bias_round.
Print Assumptions energy_scaled_square_exact.
Print Assumptions energy_scaled_add.
Print Assumptions energy_unscale_exact.
Print Assumptions energy_scaled_complex.
Print Assumptions energy_scaled_tree_unscale.
