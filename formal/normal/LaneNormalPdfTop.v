(** The standard normal density's lane kernel (normal_distribution/lanes.rs,
    [Normal<0>::lanes]): the saturation shortcuts, the finite tail beyond
    [|x| = 37], and the regular path, each lane the scalar entry's word. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings RoundingTest LaneModel LaneInt.
Require Import StageGappa ErfcxDecision NormalConstants NormalComparisons NormalFastDispatch NormalPublicModel
  NormalPublicSpecial NormalFiniteRound NormalFiniteDensity LaneNormalEntry LaneNormalPdf LaneNormalFinite.
Open Scope R_scope.

Lemma is_nan_lt x y : is_nan 53 1024 x = true -> normal_lt (b64_abs x) y = false.
Proof. destruct x; simpl; intros H; try discriminate; reflexivity. Qed.

Lemma is_nan_le x y : is_nan 53 1024 x = true -> normal_le (b64_abs x) y = false.
Proof. destruct x; simpl; intros H; try discriminate; reflexivity. Qed.

(** Every lane below [2^-33] holds the density at zero. *)
Lemma entry_pdf_small x : normal_lt (b64_abs x) (erfcx_pow2 (-33)) = true -> normal_entry64 NormalPdf x = normal_density_hi.
Proof.
  intros H. unfold normal_entry64, normal_special64.
  destruct (is_nan 53 1024 x) eqn:N; [rewrite (is_nan_lt x _ N) in H; discriminate|].
  destruct (normal_eq x normal_zero); cbv iota beta zeta; [reflexivity|].
  rewrite H. reflexivity.
Qed.

(** Every lane at or beyond the zero threshold holds zero. *)
Lemma entry_pdf_zero x : normal_le normal_pdf_zero (b64_abs x) = true -> normal_entry64 NormalPdf x = normal_zero.
Proof.
  intros H. destruct normal_pdf_zero_ok as [Fz Zv].
  destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Sv].
  destruct x as [s|s|s p Hp|s m e Hm].
  - destruct s; vm_compute in H; discriminate.
  - destruct s; [exact (normal_entry_negative_infinity NormalPdf) | exact (normal_entry_positive_infinity NormalPdf)].
  - vm_compute in H; discriminate.
  - set (x := B754_finite 53 1024 s m e Hm) in *.
    assert (Fx : finite x) by reflexivity.
    assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact Fx).
    apply (normal_le_true _ _ Fz Fa) in H.
    rewrite Zv, B_abs in H.
    assert (Big : 38 <= Rabs (B x)).
    { apply Rle_trans with (5429674482247356 / 2 ^ 47); [interval with (i_prec 64) | exact H]. }
    unfold normal_entry64, normal_special64.
    assert (Nn : is_nan 53 1024 x = false) by reflexivity. rewrite Nn.
    assert (Ne : normal_eq x normal_zero = false).
    { destruct (normal_eq x normal_zero) eqn:E; [|reflexivity].
      apply (normal_eq_true _ _ Fx (eq_refl : finite normal_zero)) in E.
      change (B normal_zero) with 0 in E. rewrite E in Big. rewrite Rabs_R0 in Big. lra. }
    rewrite Ne.
    assert (Sm : normal_lt (b64_abs x) (erfcx_pow2 (-33)) = false).
    { apply (normal_lt_false _ _ Fa Fs). rewrite B_abs, Sv.
      apply Rle_trans with 1; [|lra]. change 1 with (bpow radix2 0). apply bpow_le. lia. }
    rewrite Sm.
    assert (Z : normal_le normal_pdf_zero (b64_abs x) = true) by (apply (normal_le_true _ _ Fz Fa); rewrite Zv, B_abs; lra).
    rewrite Z. reflexivity.
Qed.
