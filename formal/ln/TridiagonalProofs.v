(** The published properties of [linalg::tridiagonal] (docs/tridiagonal.md) on
    the transcription ([TridiagonalOps.v]):

    - [dominant_sound]: the returned margin is positive and below every row's
      exact dominance margin;
    - [certify_sound]: the certificate bounds the exact residual and the distance
      to every exact solution, and [exact_solution] shows there is one;
    - [factor_solve_is_separately]: the combined pass returns what the separate
      sequence returns;
    - [sign_pivots]: in the sign domain every computed pivot is at least its
      diagonal, so no zero pivot occurs. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add Encodings UlpOps.
From Binary64 Require Tridiagonal FiniteInterval.
Require Import Exp2 LnEntry IntervalOps TridiagonalOps.
Import ListNotations.
Open Scope R_scope.

Local Instance prec_53 : Prec_gt_0 53 := eq_refl.
Notation fexp := (FLT_exp (-1074) 53).

(** * The predecessor *)

Lemma bits_word x : word (bits_of_b64 x).
Proof. unfold word. exact (bits_of_binary_float_range 52 11 eq_refl eq_refl x). Qed.

Lemma of_bits x : b64_of_bits (bits_of_b64 x) = x.
Proof. exact (binary_float_of_bits_of_binary_float 52 11 eq_refl eq_refl eq_refl x). Qed.

(** The value of a nonnegative finite encoding, increasing with the encoding. *)
Lemma positive_value n : (0 <= n < 2047 * 2 ^ 52)%Z ->
  finite (b64_of_bits n) /\ B (b64_of_bits n) = size (n / 2 ^ 52) (n mod 2 ^ 52).
Proof.
  intros H.
  assert (E : (0 <= n / 2 ^ 52 < 2047)%Z).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  pose proof (Z.mod_pos_bound n (2 ^ 52) ltac:(lia)) as T.
  assert (J : n = join_bits 52 11 false (n mod 2 ^ 52) (n / 2 ^ 52)).
  { rewrite join_eq. rewrite Z.mul_comm. apply Z.div_mod. lia. }
  destruct (decode false _ _ T E) as [F V]. rewrite <- J in F, V. split; [exact F | exact V].
Qed.

Lemma value_step n : (0 <= n)%Z -> (n + 1 < 2047 * 2 ^ 52)%Z -> B (b64_of_bits n) < B (b64_of_bits (n + 1)).
Proof.
  intros H0 H1.
  rewrite (proj2 (positive_value n ltac:(lia))), (proj2 (positive_value (n + 1) ltac:(lia))).
  pose proof (Z.mod_pos_bound n (2 ^ 52) ltac:(lia)) as T.
  pose proof (Z.div_mod n (2 ^ 52) ltac:(lia)) as D.
  assert (E0 : (0 <= n / 2 ^ 52)%Z) by (apply Z.div_pos; lia).
  destruct (Z.eq_dec (n mod 2 ^ 52) (2 ^ 52 - 1)) as [Top | Mid].
  - (* into the next binade *)
    assert (Q : ((n + 1) / 2 ^ 52 = n / 2 ^ 52 + 1)%Z /\ ((n + 1) mod 2 ^ 52 = 0)%Z).
    { assert (Eq : (n + 1 = (n / 2 ^ 52 + 1) * 2 ^ 52 + 0)%Z) by lia. split.
      - symmetry. apply Z.div_unique with 0%Z; lia.
      - symmetry. apply Z.mod_unique with (n / 2 ^ 52 + 1)%Z; lia. }
    destruct Q as [-> ->].
    pose proof (size_bounds (n / 2 ^ 52) (n mod 2 ^ 52) T E0) as [_ [_ [U _]]].
    destruct (size_bounds (n / 2 ^ 52 + 1) 0 ltac:(lia) ltac:(lia)) as [N _].
    destruct (N ltac:(lia)) as [L _].
    apply Rlt_le_trans with (1 := U). apply Rle_trans with (2 := L). apply bpow_le. lia.
  - assert (Q : ((n + 1) / 2 ^ 52 = n / 2 ^ 52)%Z /\ ((n + 1) mod 2 ^ 52 = n mod 2 ^ 52 + 1)%Z).
    { split.
      - symmetry. apply Z.div_unique with (n mod 2 ^ 52 + 1)%Z; lia.
      - symmetry. apply Z.mod_unique with (n / 2 ^ 52)%Z; lia. }
    destruct Q as [-> ->]. unfold size. apply Rmult_lt_compat_r; [apply bpow_gt_0 |].
    apply IZR_lt. lia.
Qed.

Lemma value_mono n m : (0 <= n <= m)%Z -> (m < 2047 * 2 ^ 52)%Z -> B (b64_of_bits n) <= B (b64_of_bits m).
Proof.
  intros [H0 H] Hm. revert Hm. pattern m. apply (Zlt_lower_bound_ind _ n); [| exact H].
  intros k IH Hk Hb. destruct (Z.eq_dec k n) as [-> | N]; [lra |].
  apply Rle_trans with (B (b64_of_bits (k - 1))).
  - apply IH; lia.
  - pose proof (value_step (k - 1) ltac:(lia) ltac:(lia)) as S. replace (k - 1 + 1)%Z with k in S by ring. lra.
Qed.

(** A positive finite number's encoding. *)
Lemma positive_bits x : finite x -> 0 < B x -> (0 < bits_of_b64 x < 2047 * 2 ^ 52)%Z.
Proof.
  intros F P. pose proof (bits_word x) as W. pose proof W as [W0 W1].
  assert (Ex : (u_exponent (bits_of_b64 x) < 2047)%Z).
  { apply (word_finite _ W). rewrite of_bits. exact F. }
  destruct (word_value _ W Ex) as [_ V]. rewrite of_bits in V.
  assert (S : Z.testbit (bits_of_b64 x) 63 = false).
  { destruct (Z.testbit (bits_of_b64 x) 63); [| reflexivity]. exfalso. unfold signed in V.
    pose proof (exponent_range (bits_of_b64 x)) as R.
    pose proof (size_bounds (u_exponent (bits_of_b64 x)) (trail (bits_of_b64 x)) (trail_range _) ltac:(lia)) as [A [C _]].
    assert (0 <= size (u_exponent (bits_of_b64 x)) (trail (bits_of_b64 x))).
    { destruct (Z.eq_dec (u_exponent (bits_of_b64 x)) 0) as [Z0 | Z0].
      - apply (C Z0).
      - pose proof (bpow_ge_0 radix2 (u_exponent (bits_of_b64 x) - 1023)). pose proof (proj1 (A Z0)). lra. }
    lra. }
  pose proof (sign_fields _ W) as Sf. rewrite S in Sf. rewrite magnitude_fields in Sf.
  pose proof (trail_range (bits_of_b64 x)) as T. pose proof (exponent_range (bits_of_b64 x)) as R.
  assert (N : bits_of_b64 x <> 0%Z).
  { intros Z0. assert (x = b64_of_bits 0) by (rewrite <- Z0; symmetry; apply of_bits). subst x. cbn in P. lra. }
  lia.
Qed.

(** [step_down] gives a positive result only from a positive argument, and then a
    smaller one. *)
Lemma step_down_positive x : finite x \/ x = B754_infinity 53 1024 true ->
  positive (step_down x) = true ->
  finite x /\ finite (step_down x) /\ 0 < B (step_down x) < B x.
Proof.
  intros Kind Pos.
  pose proof (bits_word x) as [W0 W1].
  set (n := bits_of_b64 x) in *.
  (* a nonpositive or non-finite result is not positive *)
  assert (NotNeg : forall m, (2 ^ 63 + 1 <= m < 2 ^ 64)%Z -> positive (b64_of_bits m) = false).
  { intros m Hm. unfold positive.
    assert (Wm : word m) by (unfold word; lia).
    destruct (Z_lt_le_dec (u_exponent m) 2047) as [Em | Em].
    - destruct (word_value m Wm Em) as [Fm Vm].
      destruct it_zero_ok as [Fz [Vz _]].
      apply (proj2 (flt_false zero (b64_of_bits m) Fz Fm)). rewrite Vm. unfold zero. rewrite Vz.
      assert (S : Z.testbit m 63 = true).
      { apply Z.testbit_true; [lia |]. replace (m / 2 ^ 63)%Z with 1%Z; [reflexivity |].
        apply Z.div_unique with (m - 2 ^ 63)%Z; lia. }
      rewrite S. unfold signed.
      pose proof (exponent_range m) as R.
      pose proof (size_bounds (u_exponent m) (trail m) (trail_range _) ltac:(lia)) as [A [C _]].
      destruct (Z.eq_dec (u_exponent m) 0) as [Z0 | Z0].
      + pose proof (proj1 (C Z0)). lra.
      + pose proof (bpow_ge_0 radix2 (u_exponent m - 1023)). pose proof (proj1 (A Z0)). lra.
    - assert (E : u_exponent m = 2047%Z) by (pose proof (exponent_range m); lia).
      destruct (Z.eq_dec (trail m) 0) as [T0 | T0].
      + assert (J : m = join_bits 52 11 true 0 2047).
        { rewrite (join_fields m Wm), E, T0. f_equal.
          apply Z.testbit_true; [lia |]. replace (m / 2 ^ 63)%Z with 1%Z; [reflexivity |].
          apply Z.div_unique with (m - 2 ^ 63)%Z; lia. }
        rewrite J. vm_compute. reflexivity.
      + assert (Nan : is_nan 53 1024 (b64_of_bits m) = true).
        { rewrite (word_nan m Wm), isnan_eq, E. cbn [Z.eqb Pos.eqb andb].
          apply negb_true_iff, Z.eqb_neq. exact T0. }
        destruct (b64_of_bits m); try discriminate. reflexivity. }
  unfold step_down in *. fold n in Pos |- *.
  destruct (n mod 2 ^ 63 =? 0)%Z eqn:Mz.
  { exfalso. rewrite NotNeg in Pos by lia. discriminate. }
  apply Z.eqb_neq in Mz.
  destruct (n =? n mod 2 ^ 63)%Z eqn:Sg.
  2: { exfalso. apply Z.eqb_neq in Sg.
       assert (H63 : (2 ^ 63 <= n)%Z).
       { destruct (Z_lt_le_dec n (2 ^ 63)) as [L | G]; [| exact G]. exfalso. apply Sg. symmetry. apply Z.mod_small. lia. }
       assert (Hn : (n <> 2 ^ 63)%Z) by (intros E; apply Mz; rewrite E; reflexivity).
       destruct (Z.eq_dec n (2 ^ 64 - 1)) as [Last | NL].
       - rewrite Last in Pos. vm_compute in Pos. discriminate.
       - rewrite NotNeg in Pos by lia. discriminate. }
  apply Z.eqb_eq in Sg.
  assert (Hn : (0 < n < 2 ^ 63)%Z).
  { pose proof (Z.mod_pos_bound n (2 ^ 63) ltac:(lia)). lia. }
  (* the argument is a positive finite number *)
  assert (Fin : (n < 2047 * 2 ^ 52)%Z).
  { destruct Kind as [F | Ninf].
    - assert (Ex : (u_exponent n < 2047)%Z).
      { apply (word_finite n); [unfold word; lia |]. unfold n. rewrite of_bits. exact F. }
      assert (Q : (0 <= n / 2 ^ 52 < 2 ^ 11)%Z)
        by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      rewrite exponent_eq, (Z.mod_small _ _ Q) in Ex.
      destruct (Z_lt_le_dec n (2047 * 2 ^ 52)) as [L | G]; [exact L |]. exfalso.
      assert (2047 <= n / 2 ^ 52)%Z by (apply Z.div_le_lower_bound; lia). lia.
    - exfalso. assert (En : n = bits_of_b64 (B754_infinity 53 1024 true)) by (unfold n; rewrite Ninf; reflexivity).
      assert (V : bits_of_b64 (B754_infinity 53 1024 true) = 18442240474082181120%Z) by (vm_compute; reflexivity). lia. }
  destruct (positive_value n ltac:(lia)) as [Fn _].
  destruct (positive_value (n - 1) ltac:(lia)) as [Fm _].
  assert (En : b64_of_bits n = x) by (unfold n; apply of_bits).
  pose proof (value_step (n - 1) ltac:(lia) ltac:(lia)) as V. replace (n - 1 + 1)%Z with n in V by ring.
  rewrite En in Fn, V. split; [exact Fn |]. split; [exact Fm |]. split; [| exact V].
  unfold positive in Pos. destruct it_zero_ok as [Fz [Vz _]].
  apply (proj1 (flt_true zero _ Fz Fm)) in Pos. unfold zero in Pos. rewrite Vz in Pos. exact Pos.
Qed.

Lemma finite_word m : (0 <= m < 2 ^ 64)%Z -> ((m / 2 ^ 52) mod 2 ^ 11 < 2047)%Z -> finite (b64_of_bits m).
Proof. intros W H. apply (word_finite m W). rewrite exponent_eq. exact H. Qed.

(** The predecessor of a finite number is finite or [-infinity]. *)
Lemma step_down_finite y : finite y -> finite (step_down y) \/ step_down y = B754_infinity 53 1024 true.
Proof.
  intros F. pose proof (bits_word y) as [W0 W1]. set (n := bits_of_b64 y) in *.
  assert (Ex : (u_exponent n < 2047)%Z).
  { apply (word_finite n); [unfold word; lia |]. unfold n. rewrite of_bits. exact F. }
  rewrite exponent_eq in Ex.
  unfold step_down. fold n.
  destruct (n mod 2 ^ 63 =? 0)%Z eqn:Mz.
  { left. apply finite_word; [lia |]. vm_compute. reflexivity. }
  apply Z.eqb_neq in Mz.
  (* the magnitude's fields *)
  assert (Bound : forall m, (0 <= m < 2047 * 2 ^ 52)%Z -> forall s : Z, (s = 0 \/ s = 2 ^ 63)%Z ->
            finite (b64_of_bits (s + m))).
  { intros m Hm s Hs. apply finite_word; [lia |].
    assert (Q : (0 <= m / 2 ^ 52 < 2047)%Z) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    destruct Hs as [-> | ->].
    - rewrite Z.add_0_l, Z.mod_small by lia. lia.
    - replace (2 ^ 63 + m)%Z with (m + 2048 * 2 ^ 52)%Z by lia. rewrite Z.div_add by lia.
      replace 2048%Z with (1 * 2 ^ 11)%Z by reflexivity. rewrite Z.mod_add, Z.mod_small by lia. lia. }
  assert (Mag : exists s, (s = 0 \/ s = 2 ^ 63)%Z /\ n = (s + n mod 2 ^ 63)%Z /\ (n mod 2 ^ 63 < 2047 * 2 ^ 52)%Z).
  { pose proof (Z.mod_pos_bound n (2 ^ 63) ltac:(lia)) as R.
    exists (n - n mod 2 ^ 63)%Z.
    assert (S : (n - n mod 2 ^ 63 = 0 \/ n - n mod 2 ^ 63 = 2 ^ 63)%Z).
    { pose proof (Z.div_mod n (2 ^ 63) ltac:(lia)).
      assert (0 <= n / 2 ^ 63 < 2)%Z by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]). lia. }
    split; [exact S |]. split; [lia |].
    destruct (Z_lt_le_dec (n mod 2 ^ 63) (2047 * 2 ^ 52)) as [L | G]; [exact L |]. exfalso.
    assert (E : ((n / 2 ^ 52) mod 2 ^ 11 = 2047)%Z).
    { assert (Q : (n mod 2 ^ 63 / 2 ^ 52 = 2047)%Z) by (symmetry; apply Z.div_unique with (n mod 2 ^ 63 - 2047 * 2 ^ 52)%Z; lia).
      pose proof (Z.div_mod (n mod 2 ^ 63) (2 ^ 52) ltac:(lia)) as D. rewrite Q in D.
      pose proof (Z.mod_pos_bound (n mod 2 ^ 63) (2 ^ 52) ltac:(lia)) as T.
      assert (Nq : (n / 2 ^ 52 = 2047 + (n - n mod 2 ^ 63) / 2 ^ 52)%Z).
      { symmetry. apply Z.div_unique with ((n mod 2 ^ 63) mod 2 ^ 52)%Z; [lia |].
        destruct S as [S | S]; rewrite S; change (0 / 2 ^ 52)%Z with 0%Z; change (2 ^ 63 / 2 ^ 52)%Z with 2048%Z; lia. }
      rewrite Nq. destruct S as [S | S]; rewrite S; reflexivity. }
    lia. }
  destruct Mag as [s [Hs [En Hm]]]. pose proof (Z.mod_pos_bound n (2 ^ 63) ltac:(lia)) as R.
  destruct (n =? n mod 2 ^ 63)%Z eqn:Sg.
  - left. apply Z.eqb_eq in Sg. replace (n - 1)%Z with (0 + (n - 1))%Z by ring. apply Bound; [lia | left; reflexivity].
  - destruct (Z.eq_dec (n mod 2 ^ 63) (2047 * 2 ^ 52 - 1)) as [Top | NT].
    + right. apply Z.eqb_neq in Sg. assert (s = 2 ^ 63)%Z by lia.
      replace (n + 1)%Z with (18442240474082181120)%Z by lia. vm_compute. reflexivity.
    + left. replace (n + 1)%Z with (s + (n mod 2 ^ 63 + 1))%Z by lia. apply Bound; [lia | exact Hs].
Qed.

(** * Dominance admission *)

Lemma abs_ok a : finite a -> finite (b64_abs a) /\ B (b64_abs a) = Rabs (B a).
Proof. intros F. split; [unfold b64_abs; rewrite is_finite_Babs; exact F | unfold b64_abs; apply B2R_Babs]. Qed.

Lemma isz_ok a : finite a -> isz a = true -> B a = 0.
Proof.
  intros F H. destruct it_zero_ok as [Fz [Vz _]]. unfold isz in H.
  apply (proj1 (lf_eq_ok a it_zero F Fz)) in H. rewrite H. exact Vz.
Qed.

(** One subtraction and its predecessor: [r - |a|], rounded, then stepped down. *)
Lemma bound_step r a : finite a -> finite r \/ r = B754_infinity 53 1024 true ->
  let s := step_down (fsub r (b64_abs a)) in
  (finite (fsub r (b64_abs a)) \/ fsub r (b64_abs a) = B754_infinity 53 1024 true) /\
  (positive s = true -> finite r /\ finite s /\ 0 < B s <= B r - Rabs (B a)).
Proof.
  intros Fa Kind s. destruct (abs_ok a Fa) as [Fb Vb].
  assert (K : finite (fsub r (b64_abs a)) \/ fsub r (b64_abs a) = B754_infinity 53 1024 true).
  { destruct Kind as [Fr | ->].
    - destruct (fsub_rounds r _ Fr Fb) as [[F _] | [[_ H] | [E _]]]; [left; exact F | exfalso | right; exact E].
      assert (rndF (B r - B (b64_abs a)) <= B r).
      { apply round_le_generic; auto with typeclass_instances; [apply B_fmt |].
        rewrite Vb. pose proof (Rabs_pos (B a)). lra. }
      pose proof (abs_B2R_lt_emax 53 1024 r) as M. apply Rabs_lt_inv in M. lra.
    - right. destruct (b64_abs a) as [t | t | t q G | t m e G]; try discriminate; reflexivity. }
  split; [exact K |]. intros Pos.
  destruct (step_down_positive _ K Pos) as [Fd [Fs [P L]]].
  assert (Fr : finite r).
  { destruct Kind as [Fr | ->]; [exact Fr |]. exfalso.
    assert (E : fsub (B754_infinity 53 1024 true) (b64_abs a) = B754_infinity 53 1024 true)
      by (destruct (b64_abs a) as [t | t | t q G | t m e G]; try discriminate; reflexivity).
    rewrite E in Fd. discriminate. }
  split; [exact Fr |]. split; [exact Fs |]. split; [exact P |].
  destruct (fsub_rounds r _ Fr Fb) as [[_ [V _]] | [[E _] | [E _]]];
    [| rewrite E in Fd; discriminate | rewrite E in Fd; discriminate].
  assert (Q : B s <= pred radix2 fexp (rndF (B r - B (b64_abs a)))).
  { apply pred_ge_gt; auto with typeclass_instances.
    - apply B_fmt.
    - apply generic_format_round; auto with typeclass_instances.
    - rewrite <- V. exact L. }
  rewrite <- Vb. apply Rle_trans with (1 := Q). apply pred_round_le_id; auto with typeclass_instances.
Qed.

(** A positive row bound is below the row's exact margin. *)
Lemma row_sound d a b : finite d -> finite a -> finite b -> positive (row_bound d a b) = true ->
  finite (row_bound d a b) /\ 0 < B (row_bound d a b) <= Rabs (B d) - Rabs (B a) - Rabs (B b).
Proof.
  intros Fd Fa Fb. unfold row_bound. destruct (abs_ok d Fd) as [Fr0 Vr0].
  set (r0 := b64_abs d) in *.
  set (r1 := if isz a then r0 else step_down (fsub r0 (b64_abs a))).
  assert (K1 : (finite r1 \/ r1 = B754_infinity 53 1024 true) /\
               (positive r1 = true -> finite r1 /\ B r1 <= Rabs (B d) - Rabs (B a))).
  { unfold r1. destruct (isz a) eqn:Z.
    - apply isz_ok in Z; [| exact Fa]. split; [left; exact Fr0 |]. intros _. split; [exact Fr0 |].
      rewrite Vr0, Z, Rabs_R0. lra.
    - destruct (bound_step r0 a Fa (or_introl Fr0)) as [_ S]. split.
      + apply step_down_finite.
        destruct (abs_ok a Fa) as [Fb' Vb'].
        destruct (fsub_rounds r0 _ Fr0 Fb') as [[F _] | H]; [exact F | exfalso].
        assert (Hr : Rabs (rndF (B r0 - B (b64_abs a))) < bpow radix2 1024).
        { assert (Q : Rabs (rndF (B r0 - B (b64_abs a))) <= Rmax (B r0) (B (b64_abs a))).
          { apply abs_round_le_generic; auto with typeclass_instances.
            - unfold Rmax. destruct (Rle_dec _ _); apply B_fmt.
            - rewrite Vr0, Vb'. pose proof (Rabs_pos (B d)). pose proof (Rabs_pos (B a)).
              unfold Rmax. destruct (Rle_dec _ _); apply Rabs_le; lra. }
          eapply Rle_lt_trans; [exact Q |]. unfold Rmax. destruct (Rle_dec _ _).
          - eapply Rle_lt_trans; [apply Rle_abs | apply abs_B2R_lt_emax].
          - eapply Rle_lt_trans; [apply Rle_abs | apply abs_B2R_lt_emax]. }
        apply Rabs_lt_inv in Hr. destruct H as [[_ H] | [_ H]]; lra.
      + intros P. destruct (S P) as [_ [Fs [_ L]]]. split; [exact Fs |]. rewrite Vr0 in L. exact L. }
  destruct K1 as [K1 S1].
  destruct (isz b) eqn:Z.
  - apply isz_ok in Z; [| exact Fb]. intros P. destruct (S1 P) as [F L]. split; [exact F |].
    rewrite Z, Rabs_R0, Rminus_0_r. split; [| exact L].
    destruct it_zero_ok as [Fz [Vz _]]. unfold positive in P. apply (proj1 (flt_true zero _ Fz F)) in P.
    unfold zero in P. rewrite Vz in P. exact P.
  - intros P. destruct (bound_step r1 b Fb K1) as [_ S]. destruct (S P) as [F1 [Fs [Ps L]]].
    assert (P1 : positive r1 = true).
    { destruct it_zero_ok as [Fz [Vz _]]. unfold positive. apply (proj2 (flt_true zero _ Fz F1)).
      unfold zero. rewrite Vz. pose proof (Rabs_pos (B b)). lra. }
    destruct (S1 P1) as [_ L1]. split; [exact Fs |]. split; [exact Ps | lra].
Qed.

(** ** The margin *)

Lemma first_refused_none l : forall i, first_refused i l = None -> forall r, In r l -> positive r = true.
Proof.
  induction l as [| x l IH]; intros i H r [].
  - subst x. cbn in H. destruct (positive r); [reflexivity | discriminate].
  - cbn in H. destruct (positive x); [exact (IH _ H r H0) | discriminate].
Qed.

Lemma fold_min l : forall m, let f := fold_left (fun m r => Z.min m (bits_of_b64 r)) l m in
  (f <= m)%Z /\ (forall r, In r l -> (f <= bits_of_b64 r)%Z) /\
  (f = m \/ exists r, In r l /\ f = bits_of_b64 r).
Proof.
  induction l as [| x l IH]; intros m f.
  - cbn in f. subst f. split; [lia |]. split; [intros r [] | left; reflexivity].
  - cbn in f. destruct (IH (Z.min m (bits_of_b64 x))) as [A [B0 C]]. fold f in A, B0, C.
    split; [lia |]. split.
    + intros r [<- | H]; [lia | exact (B0 r H)].
    + destruct C as [C | [r [H C]]].
      * destruct (Z.min_dec m (bits_of_b64 x)) as [E | E]; [left; lia | right; exists x; split; [left; reflexivity | lia]].
      * right. exists r. split; [right; exact H | exact C].
Qed.

Lemma margin_sound l : l <> [] -> (forall r, In r l -> finite r /\ 0 < B r) ->
  In (margin_of l) l /\ forall r, In r l -> B (margin_of l) <= B r.
Proof.
  intros Ne H. unfold margin_of. destruct (fold_min l max_bits) as [A [Le Which]].
  set (f := fold_left (fun m r => Z.min m (bits_of_b64 r)) l max_bits) in *.
  assert (Range : forall r, In r l -> (0 < bits_of_b64 r <= max_bits)%Z).
  { intros r Hr. destruct (H r Hr) as [F P]. pose proof (positive_bits r F P). unfold max_bits. lia. }
  assert (W : exists r, In r l /\ f = bits_of_b64 r).
  { destruct Which as [E | W]; [| exact W].
    destruct l as [| x l']; [contradiction |]. exists x. split; [left; reflexivity |].
    pose proof (Le x (or_introl eq_refl)). pose proof (Range x (or_introl eq_refl)). lia. }
  destruct W as [m [Hm Em]]. rewrite Em, of_bits. split; [exact Hm |].
  intros r Hr. destruct (H r Hr) as [Fr Pr].
  pose proof (positive_bits r Fr Pr) as Br. pose proof (Range m Hm) as Bm. pose proof (Le r Hr) as L. rewrite Em in L.
  pose proof (value_mono (bits_of_b64 m) (bits_of_b64 r) ltac:(lia) ltac:(lia)) as V.
  rewrite !of_bits in V. exact V.
Qed.

(** ** The theorem *)

Lemma at_finite l i : all_finite l = true -> finite (at_ l i).
Proof.
  intros H. unfold at_. destruct (nth_in_or_default i l zero) as [I | ->]; [| reflexivity].
  exact (proj1 (forallb_forall _ _) H _ I).
Qed.

(** The exact entries of row [i]: diagonal, lower and upper neighbours. *)
Definition dR (a : matrix) i := B (at_ (m_diag a) i).
Definition lR (a : matrix) i := B (left_of a i).
Definition uR (a : matrix) i := B (at_ (m_upper a) i).

Lemma finite_parts a : finite_matrix a = true ->
  forall i, finite (at_ (m_diag a) i) /\ finite (left_of a i) /\ finite (at_ (m_upper a) i).
Proof.
  unfold finite_matrix. rewrite !andb_true_iff. intros [[L D] U] i.
  split; [apply at_finite; exact D |]. split; [| apply at_finite; exact U].
  destruct i; [reflexivity | apply at_finite; exact L].
Qed.

Theorem dominant_sound a m : dominant_new a = inr m -> (0 < order a)%nat ->
  finite m /\ 0 < B m /\
  forall i, (i < order a)%nat -> B m <= Rabs (dR a i) - Rabs (lR a i) - Rabs (uR a i).
Proof.
  unfold dominant_new. destruct (shaped a); [| discriminate]. cbn [negb].
  destruct (finite_matrix a) eqn:F; [| discriminate]. cbn [negb].
  destruct (first_refused 0 (bounds a)) eqn:R; [discriminate |].
  intros E N. injection E as <-.
  replace (Nat.eqb (order a) 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  assert (Row : forall i, (i < order a)%nat ->
    let r := row_bound (at_ (m_diag a) i) (left_of a i) (at_ (m_upper a) i) in
    In r (bounds a) /\ finite r /\ 0 < B r <= Rabs (dR a i) - Rabs (lR a i) - Rabs (uR a i)).
  { intros i Hi r.
    assert (I : In r (bounds a)).
    { unfold bounds. apply in_map_iff. exists i. split; [reflexivity | apply in_seq; lia]. }
    split; [exact I |]. destruct (finite_parts a F i) as [Fd [Fl Fu]].
    exact (row_sound _ _ _ Fd Fl Fu (first_refused_none _ _ R r I)). }
  assert (All : forall r, In r (bounds a) -> finite r /\ 0 < B r).
  { intros r I. unfold bounds in I. apply in_map_iff in I. destruct I as [i [<- I]]. apply in_seq in I.
    destruct (Row i ltac:(lia)) as [_ [Fr [P _]]]. split; assumption. }
  assert (Ne : bounds a <> []).
  { intros Z. destruct (Row O N) as [I _]. rewrite Z in I. exact I. }
  destruct (margin_sound _ Ne All) as [In_ Min].
  destruct (All _ In_) as [Fm Pm]. split; [exact Fm |]. split; [exact Pm |].
  intros i Hi. destruct (Row i Hi) as [I [_ [_ U]]]. exact (Rle_trans _ _ _ (Min _ I) U).
Qed.

(** * The exact system *)

(** [(A z)_i], with [z] zero from [n] on. *)
Definition apply (a : matrix) (z : nat -> R) (i : nat) : R :=
  dR a i * z i + lR a i * z (i - 1)%nat + uR a i * z (S i).

Section Exact.
Variables (a : matrix) (m : R) (b : nat -> R).
Hypothesis Hm : 0 < m.
Hypothesis Dom : forall i, (i < order a)%nat -> m <= Rabs (dR a i) - Rabs (lR a i) - Rabs (uR a i).

(** The exact pivots and forward values. *)
Fixpoint pivot (i : nat) : R :=
  match i with
  | O => dR a O
  | S k => dR a (S k) - lR a (S k) * (uR a k / pivot k)
  end.

(** In exact arithmetic every pivot exceeds its row's upper coefficient by the margin. *)
Theorem pivot_bound i : (i < order a)%nat -> Rabs (uR a i) + m <= Rabs (pivot i).
Proof.
  induction i as [| k IH]; intros Hi.
  - pose proof (Dom O Hi) as D. cbn [pivot]. pose proof (Rabs_pos (lR a O)). lra.
  - pose proof (IH ltac:(lia)) as P. pose proof (Dom (S k) Hi) as D. cbn [pivot].
    pose proof (Rabs_pos (uR a k)) as Uk.
    assert (Pk : 0 < Rabs (pivot k)) by lra.
    assert (Nz : pivot k <> 0) by (intros Z; rewrite Z, Rabs_R0 in Pk; lra).
    assert (C : Rabs (uR a k / pivot k) <= 1).
    { unfold Rdiv. rewrite Rabs_mult, Rabs_Rinv by exact Nz.
      apply Rmult_le_reg_r with (Rabs (pivot k)); [exact Pk |]. rewrite Rmult_assoc, Rinv_l by lra. lra. }
    pose proof (Rabs_triang (dR a (S k) - lR a (S k) * (uR a k / pivot k)) (lR a (S k) * (uR a k / pivot k))) as T.
    replace (dR a (S k) - lR a (S k) * (uR a k / pivot k) + lR a (S k) * (uR a k / pivot k))
      with (dR a (S k)) in T by ring.
    rewrite (Rabs_mult (lR a (S k))) in T.
    assert (L : Rabs (lR a (S k)) * Rabs (uR a k / pivot k) <= Rabs (lR a (S k)) * 1)
      by (apply Rmult_le_compat_l; [apply Rabs_pos | exact C]).
    lra.
Qed.

Lemma pivot_nonzero i : (i < order a)%nat -> pivot i <> 0.
Proof.
  intros Hi Z. pose proof (pivot_bound i Hi) as H. rewrite Z, Rabs_R0 in H.
  pose proof (Rabs_pos (uR a i)). lra.
Qed.

Fixpoint value (i : nat) : R :=
  match i with
  | O => b O / pivot O
  | S k => (b (S k) - lR a (S k) * value k) / pivot (S k)
  end.

(** Back substitution, [k] rows above the last. *)
Fixpoint back (k : nat) : R :=
  match k with
  | O => value (order a - 1)
  | S j => value (order a - 1 - S j) - uR a (order a - 1 - S j) / pivot (order a - 1 - S j) * back j
  end.
Definition solution (i : nat) : R := if Nat.ltb i (order a) then back (order a - 1 - i) else 0.

Theorem exact_solution i : (i < order a)%nat -> apply a solution i = b i.
Proof.
  intros Hi. unfold apply.
  assert (In : forall j, (j < order a)%nat -> solution j = back (order a - 1 - j)).
  { intros j Hj. unfold solution. destruct (Nat.ltb_spec j (order a)); [reflexivity | lia]. }
  (* x_j = y_j - c_j x_{j+1}, the last term vanishing at the last row *)
  assert (Step : forall j, (j < order a)%nat ->
     value j = solution j + uR a j / pivot j * solution (S j)).
  { intros j Hj. rewrite (In j Hj). destruct (Nat.eq_dec (S j) (order a)) as [Last | Inner].
    - unfold solution at 1. destruct (Nat.ltb_spec (S j) (order a)); [lia |].
      replace (order a - 1 - j)%nat with O by lia. cbn [back]. replace (order a - 1)%nat with j by lia. ring.
    - rewrite (In (S j)) by lia. replace (order a - 1 - j)%nat with (S (order a - 1 - S j)) by lia.
      cbn [back]. replace (order a - 1 - S (order a - 1 - S j))%nat with j by lia. ring. }
  pose proof (pivot_nonzero i Hi) as Nz. pose proof (Step i Hi) as Si.
  destruct i as [| k].
  - assert (L0 : lR a O = 0) by reflexivity. rewrite L0.
    cbn [value] in Si. assert (E : b O = pivot O * (solution O + uR a O / pivot O * solution 1%nat))
      by (rewrite <- Si; field; exact Nz).
    rewrite E. cbn [pivot] in *. field. exact Nz.
  - pose proof (pivot_nonzero k ltac:(lia)) as Nk. pose proof (Step k ltac:(lia)) as Sk.
    replace (S k - 1)%nat with k by lia.
    assert (E : b (S k) = pivot (S k) * value (S k) + lR a (S k) * value k) by (cbn [value]; field; exact Nz).
    rewrite E, Si, Sk.
    assert (Ep : pivot (S k) = dR a (S k) - lR a (S k) * (uR a k / pivot k)) by reflexivity.
    assert (Edr : dR a (S k) = pivot (S k) + lR a (S k) * (uR a k / pivot k)) by (rewrite Ep; ring).
    rewrite Edr. generalize dependent (pivot (S k)). intros q Nq. intros. generalize dependent (pivot k).
    intros r Nr. intros. field. split; assumption.
Qed.
End Exact.

(** * Certificates *)

Lemma of_outcome_inr r i : of_outcome r = inr i -> r = inr i.
Proof. destruct r; cbn; intros H; [discriminate | injection H as ->; reflexivity]. Qed.

Lemma point_product_ok x y i : finite x -> finite y -> point_product x y = inr i ->
  valid i /\ inside i (B x * B y).
Proof.
  intros Fx Fy H. unfold point_product in H. apply of_outcome_inr in H.
  set (p := fmul x y) in *.
  assert (O : outward p p = inr i).
  { unfold it_new in H.
    destruct (Binary.is_finite 53 1024 (it_down p) && Binary.is_finite 53 1024 (it_up p) && fle (it_down p) (it_up p)) eqn:C;
      [| discriminate].
    rewrite !andb_true_iff in C. destruct C as [[A D] _]. unfold outward. rewrite A, D. exact H. }
  pose proof (corner_ok p (B x * B y) (fmul_rounds x y Fx Fy)) as K. rewrite O in K.
  destruct K as [V [I _]]. split; assumption.
Qed.

Lemma enclose_add i j r x y : valid i -> valid j -> inside i x -> inside j y -> of_outcome (it_add i j) = inr r ->
  valid r /\ inside r (x + y).
Proof.
  intros Vi Vj Hx Hy H. apply of_outcome_inr in H. pose proof (it_add_ok i j Vi Vj) as K. rewrite H in K.
  destruct K as [V E]. split; [exact V |]. apply E. exists x, y. repeat split; try apply Hx; apply Hy.
Qed.

Lemma enclose_sub i j r x y : valid i -> valid j -> inside i x -> inside j y -> of_outcome (it_sub i j) = inr r ->
  valid r /\ inside r (x - y).
Proof.
  intros Vi Vj Hx Hy H. apply of_outcome_inr in H. pose proof (it_sub_ok i j Vi Vj) as K. rewrite H in K.
  destruct K as [V E]. split; [exact V |]. apply E. exists x, y. repeat split; try apply Hx; apply Hy.
Qed.

Definition xR (x : list f64) (i : nat) : R := B (at_ x i).

(** The residual of the candidate [x], zero outside the matrix. *)
Definition candidate (a : matrix) (x : list f64) (i : nat) : R := if Nat.ltb i (order a) then xR x i else 0.

Lemma residual_row_ok a rhs x i r : shaped a = true -> finite_matrix a = true -> all_finite rhs = true ->
  all_finite x = true -> (i < order a)%nat -> residual_row a rhs x i = inr r ->
  finite r /\ Rabs (apply a (candidate a x) i - B (at_ rhs i)) <= B r.
Proof.
  intros Sh Fa Fr Fx Hi H. destruct (finite_parts a Fa i) as [Fd [Fl Fu]].
  pose proof (at_finite x i Fx) as Xi. pose proof (at_finite rhs i Fr) as Ri.
  unfold residual_row in H.
  destruct (point_product (at_ (m_diag a) i) (at_ x i)) as [e | r0] eqn:P0; [discriminate |]. cbn [bind] in H.
  destruct (point_product_ok _ _ _ Fd Xi P0) as [V0 I0].
  (* the lower term *)
  match type of H with bind ?e0 _ = _ => destruct e0 as [e | r1] eqn:P1; [discriminate |] end. cbn [bind] in H.
  assert (K1 : valid r1 /\ inside r1 (dR a i * candidate a x i + lR a i * candidate a x (i - 1))).
  { unfold candidate. destruct (Nat.ltb_spec i (order a)) as [_ |]; [| lia].
    destruct i as [| k].
    - injection P1 as <-. split; [exact V0 |]. unfold lR, left_of, zero.
      destruct it_zero_ok as [_ [Vz _]]. rewrite Vz, Rmult_0_l, Rplus_0_r. exact I0.
    - destruct (point_product (at_ (m_lower a) k) (at_ x k)) as [e | t] eqn:T; [discriminate |]. cbn [bind] in P1.
      destruct (point_product_ok _ _ _ Fl (at_finite x k Fx) T) as [Vt It].
      replace (S k - 1)%nat with k by lia. destruct (Nat.ltb_spec k (order a)); [| lia].
      exact (enclose_add _ _ _ _ _ V0 Vt I0 It P1). }
  destruct K1 as [V1 I1].
  match type of H with bind ?e0 _ = _ => destruct e0 as [e | r2] eqn:P2; [discriminate |] end. cbn [bind] in H.
  assert (K2 : valid r2 /\ inside r2 (apply a (candidate a x) i)).
  { unfold apply. destruct (Nat.ltb_spec (i + 1) (order a)) as [L | G].
    - destruct (point_product (at_ (m_upper a) i) (at_ x (i + 1))) as [e | t] eqn:T; [discriminate |]. cbn [bind] in P2.
      destruct (point_product_ok _ _ _ Fu (at_finite x (i + 1) Fx) T) as [Vt It].
      assert (C : candidate a x (S i) = B (at_ x (i + 1))).
      { unfold candidate, xR. destruct (Nat.ltb_spec (S i) (order a)); [| lia]. rewrite Nat.add_1_r. reflexivity. }
      rewrite C. exact (enclose_add _ _ _ _ _ V1 Vt I1 It P2).
    - injection P2 as <-.
      assert (C : candidate a x (S i) = 0).
      { unfold candidate. destruct (Nat.ltb_spec (S i) (order a)); [lia | reflexivity]. }
      rewrite C, Rmult_0_r, Rplus_0_r. split; [exact V1 | exact I1]. }
  destruct K2 as [V2 I2].
  pose proof (it_point_ok (at_ rhs i)) as Pt. destruct (it_point (at_ rhs i)) as [e | pt] eqn:Ep; [discriminate |].
  destruct Pt as [Vp Ip].
  destruct (of_outcome (it_sub r2 pt)) as [e | d] eqn:Es; [discriminate |]. cbn [bind] in H. injection H as <-.
  destruct (enclose_sub _ _ _ _ (B (at_ rhs i)) V2 Vp I2 (proj2 (Ip _) eq_refl) Es) as [Vd Id].
  destruct (it_abs_ok d Vd) as [[_ [Fh _]] [E _]]. split; [exact Fh |]. apply (E _ Id).
Qed.

Lemma residual_rows_ok f rows : forall acc r, finite acc ->
  (forall i v, In i rows -> f i = inr v -> finite v) -> residual_rows f rows acc = inr r ->
  finite r /\ B acc <= B r /\ forall i, In i rows -> exists v, f i = inr v /\ B v <= B r.
Proof.
  induction rows as [| i rows IH]; intros acc r Fa Fv H; cbn in H.
  - injection H as <-. split; [exact Fa |]. split; [lra |]. intros j [].
  - destruct (f i) as [e | v] eqn:Ei; [discriminate |]. cbn [bind] in H.
    pose proof (Fv i v (or_introl eq_refl) Ei) as Fvi.
    destruct (it_max_ok acc v Fa Fvi) as [Fm [Vm _]].
    destruct (IH _ _ Fm (fun j w Hj => Fv j w (or_intror Hj)) H) as [Fr [Le All]].
    rewrite Vm in Le. pose proof (Rmax_l (B acc) (B v)). pose proof (Rmax_r (B acc) (B v)).
    split; [exact Fr |]. split; [lra |]. intros j [<- | Hj].
    + exists v. split; [exact Ei | lra].
    + exact (All j Hj).
Qed.

(** [certify_residual] bounds every row's exact residual. *)
Theorem certify_residual_sound a rhs x rho : shaped a = true -> finite_matrix a = true ->
  certify_residual a rhs x = inr rho ->
  finite rho /\ 0 <= B rho /\
  forall i, (i < order a)%nat -> Rabs (apply a (candidate a x) i - B (at_ rhs i)) <= B rho.
Proof.
  intros Sh Fa H. unfold certify_residual in H.
  destruct (Nat.eqb (length rhs) (order a) && Nat.eqb (length x) (order a)); [| discriminate]. cbn [negb] in H.
  destruct (all_finite rhs && all_finite x) eqn:F; [| discriminate]. cbn [negb] in H.
  apply andb_prop in F. destruct F as [Fr Fx].
  assert (Fz : finite zero) by reflexivity.
  destruct (residual_rows_ok (residual_row a rhs x) (seq 0 (order a)) zero rho Fz) as [Frho [Le All]].
  - intros i v Hi Hv. apply in_seq in Hi. exact (proj1 (residual_row_ok a rhs x i v Sh Fa Fr Fx ltac:(lia) Hv)).
  - exact H.
  - split; [exact Frho |]. split; [exact Le |].
    intros i Hi. destruct (All i) as [v [Ev Lv]]; [apply in_seq; lia |].
    exact (Rle_trans _ _ _ (proj2 (residual_row_ok a rhs x i v Sh Fa Fr Fx Hi Ev)) Lv).
Qed.

(** The published certificate: with the admitted margin, the candidate's exact
    residual is at most [rho] and its distance to every exact solution at most [e]. *)
Theorem certify_sound a m rhs x rho e : dominant_new a = inr m -> certify a m rhs x = inr (rho, e) ->
  (forall i, (i < order a)%nat -> Rabs (apply a (candidate a x) i - B (at_ rhs i)) <= B rho) /\
  forall z : nat -> R, (forall i, (order a <= i)%nat -> z i = 0) ->
    (forall i, (i < order a)%nat -> apply a z i = B (at_ rhs i)) ->
    forall i, (i < order a)%nat -> Rabs (candidate a x i - z i) <= B e.
Proof.
  intros D H. unfold certify in H.
  destruct (certify_residual a rhs x) as [er | r] eqn:R; [discriminate |]. cbn [bind] in H.
  assert (Adm : shaped a = true /\ finite_matrix a = true).
  { unfold dominant_new in D. destruct (shaped a); [| discriminate]. cbn [negb] in D.
    destruct (finite_matrix a); [split; reflexivity | discriminate]. }
  destruct Adm as [Sh Fa].
  destruct (certify_residual_sound a rhs x r Sh Fa R) as [Fr [R0 Res]].
  destruct (Nat.eqb (order a) 0) eqn:N.
  - apply Nat.eqb_eq in N. injection H as <- <-. split; [intros i Hi; lia | intros z _ _ i Hi; lia].
  - apply Nat.eqb_neq in N.
    destruct (dominant_sound a m D ltac:(lia)) as [Fm [Pm Dom]].
    destruct (finb (it_up (fdiv r m))) eqn:Fe; [| discriminate]. cbn [negb] in H. injection H as <- <-.
    split; [exact Res |]. intros z Zz Sol i Hi.
    assert (Ne : B m <> 0) by lra.
    pose proof (proj2 (up_ok _ _ (fdiv_rounds r m Fr Ne)) Fe) as Up.
    apply Rle_trans with (2 := Up).
    apply (Tridiagonal.tridiagonal_error_bound (order a) (dR a) (lR a) (uR a)
             (fun j => candidate a x j - z j) (B r) (B m) Pm).
    + intros j Hj. unfold candidate. destruct (Nat.ltb_spec j (order a)); [lia |]. rewrite Zz by exact Hj. ring.
    + exact Dom.
    + intros j Hj.
      replace (dR a j * (candidate a x j - z j) + lR a j * (candidate a x (j - 1) - z (j - 1)%nat)
               + uR a j * (candidate a x (S j) - z (S j)))
        with (apply a (candidate a x) j - apply a z j) by (unfold apply; ring).
      rewrite (Sol j Hj). exact (Res j Hj).
    + exact Hi.
Qed.

(** * The combined pass *)

Ltac specials := intros; repeat match goal with x : f64 |- _ => destruct x end;
  cbn in *; try discriminate; try (split; reflexivity); try reflexivity.

Lemma finite_fsub a b : finite (fsub a b) -> finite a /\ finite b.
Proof.
  destruct a as [s | s | s p H | s m e H]; destruct b as [t | t | t q G | t n f G];
    try (intros _; split; reflexivity); cbn; try discriminate;
    destruct s, t; cbn; discriminate.
Qed.

Lemma finite_fadd a b : finite (fadd a b) -> finite a /\ finite b.
Proof.
  destruct a as [s | s | s p H | s m e H]; destruct b as [t | t | t q G | t n f G];
    try (intros _; split; reflexivity); cbn; try discriminate;
    destruct s, t; cbn; discriminate.
Qed.

Lemma finite_fmul a b : finite (fmul a b) -> finite a /\ finite b.
Proof.
  destruct a as [s | s | s p H | s m e H]; destruct b as [t | t | t q G | t n f G];
    try (intros _; split; reflexivity); cbn; discriminate.
Qed.

Lemma finite_fdiv a b : finite (fdiv a b) -> finite a /\ (finite b -> isz b = false).
Proof.
  destruct a as [s | s | s p H | s m e H]; destruct b as [t | t | t q G | t n f G]; cbn; try discriminate;
    intros _; split; try reflexivity; try discriminate; intros _;
    unfold isz, lf_eq, zero, it_zero; cbn; destruct t; reflexivity.
Qed.

(** A zero check means every pivot was finite. *)
Lemma pass_check ds : forall ls us rs pp prev check ps cs ys k,
  pass_rows ds ls us rs pp prev check = (ps, cs, ys, k) -> finite k ->
  finite check /\ List.Forall (fun p => finite p) ps.
Proof.
  induction ds as [| d ds IH]; intros [| l ls] [| u us] [| r rs] pp prev check ps cs ys k H Fk; cbn [pass_rows] in H;
    try (injection H as <- <- <- <-; split; [exact Fk | constructor]).
  set (c := normalized_step u pp) in *. set (p := pivot_step d l c) in *.
  destruct (pass_rows ds ls us rs p (forward_step r l prev p) (fadd check (fmul p zero))) as [[[ps' cs'] ys'] k'] eqn:E.
  injection H as <- <- <- <-.
  destruct (IH _ _ _ _ _ _ _ _ _ _ E Fk) as [Fc Fp].
  destruct (finite_fadd _ _ Fc) as [F1 F2]. split; [exact F1 |]. constructor; [| exact Fp].
  exact (proj1 (finite_fmul _ _ F2)).
Qed.

Lemma backward_cons y y' ys c cs :
  backward (y :: y' :: ys) (c :: cs) =
  bind (backward (y' :: ys) cs) (fun xs =>
    let x := fsub y (fmul c (hd zero xs)) in if negb (finb x) then inl TdRange else inr (x :: xs)).
Proof. reflexivity. Qed.

Lemma backward_finite ys : forall cs xs, backward ys cs = inr xs -> S (length cs) = length ys ->
  finite (hd zero ys) -> List.Forall (fun c => finite c) cs -> (2 <= length ys)%nat ->
  finite (hd zero xs) /\ List.Forall (fun y => finite y) ys.
Proof.
  induction ys as [| y ys IH]; intros cs xs H Len Fy Fc Two; [cbn in Two; lia |].
  destruct ys as [| y' ys']; [cbn in Two; lia |].
  destruct cs as [| c cs]; [cbn in Len; lia |].
  rewrite backward_cons in H.
  destruct (backward (y' :: ys') cs) as [e | xs'] eqn:E; [discriminate |]. cbn [bind] in H.
  match type of H with context [finb ?t] => set (x := t) in *; destruct (finb x) eqn:Fx; [| discriminate] end.
  cbn [negb] in H. injection H as <-.
  destruct (finite_fsub _ _ Fx) as [_ Fm]. destruct (finite_fmul _ _ Fm) as [_ Fh].
  split; [exact Fx |]. constructor; [exact Fy |].
  inversion Fc as [| ? ? _ Fc']; subst.
  destruct ys' as [| y'' ys''].
  - assert (E1 : backward [y'] cs = inr [y']) by (destruct cs; reflexivity).
    rewrite E1 in E. injection E as <-. constructor; [exact Fh | constructor].
  - assert (Fy' : finite y').
    { (* the next row's value is finite, so its forward value is *)
      destruct cs as [| c' cs']; [cbn in Len; lia |].
      rewrite backward_cons in E.
      destruct (backward (y'' :: ys'') cs') as [e | zs]; [discriminate |]. cbn [bind] in E.
      match type of E with context [finb ?t] => destruct (finb t) eqn:Fz; [| discriminate] end.
      exact (proj1 (finite_fsub _ _ Fz)). }
    exact (proj2 (IH cs xs' E ltac:(cbn in Len |- *; lia) Fy' Fc' ltac:(cbn; lia))).
Qed.

(** The pass's rows are the separate routes' once every value is finite. *)
Lemma pass_separate ds : forall i ls us rs pp prev check ps cs ys k,
  pass_rows ds ls us rs pp prev check = (ps, cs, ys, k) ->
  length ls = length ds -> length us = length ds -> length rs = length ds ->
  List.Forall (fun p => finite p) ps -> List.Forall (fun y => finite y) ys ->
  factor_rows i ds ls us pp = inr (ps, cs) /\ forward_rows rs ps ls prev = inr ys /\
  length ps = length ds /\ length cs = length ds /\ length ys = length ds /\
  List.Forall (fun c => finite c) cs /\ all_finite ds = true /\ all_finite ls = true /\
  all_finite us = true /\ all_finite rs = true.
Proof.
  induction ds as [| d ds IH]; intros i [| l ls] [| u us] [| r rs] pp prev check ps cs ys k H L1 L2 L3 Fp Fy;
    try discriminate.
  - cbn [pass_rows] in H. injection H as <- <- <- <-. repeat split; constructor.
  - cbn [pass_rows] in H. set (c := normalized_step u pp) in *. set (p := pivot_step d l c) in *.
    set (y := forward_step r l prev p) in *.
    destruct (pass_rows ds ls us rs p y (fadd check (fmul p zero))) as [[[ps' cs'] ys'] k'] eqn:E.
    injection H as <- <- <- <-.
    inversion Fp as [| ? ? Pf Fp']; subst. inversion Fy as [| ? ? Yf Fy']; subst.
    destruct (finite_fsub _ _ Pf) as [Fd Fm]. destruct (finite_fmul _ _ Fm) as [Fl Fc].
    destruct (finite_fdiv _ _ Yf) as [Fn Nz]. destruct (finite_fsub _ _ Fn) as [Fr _].
    destruct (finite_fdiv _ _ Fc) as [Fu _].
    destruct (IH (S i) _ _ _ _ _ _ _ _ _ _ E ltac:(cbn in L1; lia) ltac:(cbn in L2; lia) ltac:(cbn in L3; lia) Fp' Fy')
      as [A [B0 [C [D [G [Hc [I [J [K M]]]]]]]]].
    cbn [factor_rows forward_rows]. fold c p y.
    change (finb c) with (Binary.is_finite 53 1024 c). rewrite Fc. cbn [negb].
    change (finb p) with (Binary.is_finite 53 1024 p). rewrite Pf. cbn [negb].
    rewrite (Nz Pf). rewrite A. cbn [bind].
    change (finb y) with (Binary.is_finite 53 1024 y). rewrite Yf. cbn [negb]. rewrite B0. cbn [bind].
    unfold all_finite in *. cbn [forallb length]. unfold finb in *.
    rewrite Fd, Fl, Fu, Fr, I, J, K, M.
    repeat split; try lia. constructor; assumption.
Qed.

(** [factor_solve_into] returns what [new], [factor_into] and [solve_into] return. *)
Theorem factor_solve_is_separately a rhs : factor_solve a rhs = separately a rhs.
Proof.
  unfold factor_solve.
  destruct (shaped a && Nat.eqb (length rhs) (order a)) eqn:Sh; [| reflexivity].
  destruct (single_pass a rhs) as [[[[mg ps] cs] x] |] eqn:P; [| reflexivity].
  apply andb_prop in Sh. destruct Sh as [Sh Lr]. apply Nat.eqb_eq in Lr.
  pose proof Sh as Sh'. unfold shaped in Sh'. apply andb_prop in Sh'. destruct Sh' as [Ll Lu].
  apply Nat.eqb_eq in Ll, Lu.
  unfold single_pass in P. unfold order in Lr, Ll, Lu.
  destruct (m_diag a) as [| d ds] eqn:Ed.
  - injection P as <- <- <- <-. cbn in Lr, Ll, Lu.
    apply length_zero_iff_nil in Lr, Ll, Lu.
    unfold separately, dominant_new, factor, solve, bounds, finite_matrix, order.
    rewrite Sh, Ed, Ll, Lu, Lr. reflexivity.
  - destruct (negb (finb d) || isz d) eqn:G1; [discriminate |].
    apply orb_false_iff in G1. destruct G1 as [Fd Nzd]. apply negb_false_iff in Fd.
    destruct rhs as [| r rs]; [discriminate |]. cbn [hd tl] in P.
    set (y := fdiv r d) in *.
    destruct (negb (finb y)) eqn:G2; [discriminate |]. apply negb_false_iff in G2.
    destruct (pass_rows ds (m_lower a) (m_upper a) rs d y zero) as [[[ps' cs'] ys'] k] eqn:E.
    destruct (negb (forallb positive (bounds a)) || negb (isz k)) eqn:G3; [discriminate |].
    apply orb_false_iff in G3. destruct G3 as [Pos Zk]. apply negb_false_iff in Pos, Zk.
    destruct (backward (y :: ys') cs') as [e | xs] eqn:Eb; [discriminate |]. injection P as <- <- <- <-.
    cbn [length] in Lr, Ll, Lu.
    assert (L1 : length (m_lower a) = length ds) by lia.
    assert (L2 : length (m_upper a) = length ds) by lia.
    assert (L3 : length rs = length ds) by lia.
    assert (Fk : finite k).
    { unfold isz, lf_eq in Zk. destruct k as [s | s | s q Hq | s n f Hf]; try reflexivity;
        unfold zero, it_zero in Zk; cbn in Zk; try destruct s; discriminate. }
    destruct (pass_check _ _ _ _ _ _ _ _ _ _ _ E Fk) as [_ Fps].
    (* every forward value is finite *)
    assert (Lens : length ps' = length ds /\ length cs' = length ds /\ length ys' = length ds /\
                   List.Forall (fun c => finite c) cs').
    { clear - E L1 L2 L3 Fps. revert E L1 L2 L3 Fps. generalize (m_lower a) (m_upper a) rs d y zero ps' cs' ys' k.
      induction ds as [| d0 ds IH]; intros [| l ls] [| u us] [| r0 rs0] pp prev check ps cs ys k0 E L1 L2 L3 Fp;
        try discriminate.
      - cbn [pass_rows] in E. injection E as <- <- <- <-. repeat split; constructor.
      - cbn [pass_rows] in E. destruct (pass_rows ds ls us rs0 _ _ _) as [[[ps2 cs2] ys2] k2] eqn:E2.
        injection E as <- <- <- <-. inversion Fp as [| ? ? Pf Fp']; subst.
        destruct (IH _ _ _ _ _ _ _ _ _ _ E2 ltac:(cbn in L1; lia) ltac:(cbn in L2; lia) ltac:(cbn in L3; lia) Fp') as [A [B0 [C D]]].
        cbn [length]. repeat split; try lia. constructor; [| exact D].
        exact (proj2 (finite_fmul _ _ (proj2 (finite_fsub _ _ Pf)))). }
    destruct Lens as [Lp [Lc [Ly Fcs]]].
    assert (Fys : List.Forall (fun v => finite v) (y :: ys')).
    { destruct ds as [| d0 ds0].
      - destruct ys'; [| discriminate]. constructor; [exact G2 | constructor].
      - exact (proj2 (backward_finite _ _ _ Eb ltac:(cbn [length] in *; lia) G2 Fcs ltac:(cbn [length] in *; lia))). }
    inversion Fys as [| ? ? _ Fys']; subst.
    destruct (pass_separate ds 1 _ _ _ _ _ _ _ _ _ _ E L1 L2 L3 Fps Fys')
      as [Fac [Fwd [_ [_ [_ [_ [Ad [Al [Au Ar]]]]]]]]].
    destruct (finite_fdiv _ _ G2) as [Fr _].
    assert (Ro : all_finite (r :: rs) = true) by (unfold all_finite, finb in *; cbn [forallb]; rewrite Fr; exact Ar).
    assert (Fm : finite_matrix a = true).
    { unfold finite_matrix. rewrite Al, Au, Ed. unfold all_finite, finb in *. cbn [forallb]. rewrite Fd, Ad. reflexivity. }
    assert (Ref : first_refused 0 (bounds a) = None).
    { clear - Pos. generalize 0%nat. induction (bounds a) as [| b0 l IH]; intros i; [reflexivity |].
      cbn in Pos |- *. apply andb_prop in Pos. destruct Pos as [A B0]. rewrite A. apply IH. exact B0. }
    unfold separately, dominant_new. rewrite Sh, Fm, Ref. cbn [negb bind].
    unfold order. rewrite Ed. cbn [length Nat.eqb].
    unfold factor. rewrite Ed. change (finb d) with (Binary.is_finite 53 1024 d). unfold finb in Fd. rewrite Fd. cbn [negb].
    rewrite Nzd, Fac. cbn [bind]. unfold solve, order. rewrite Ed. cbn [length].
    replace (Nat.eqb (S (length rs)) (S (length ds))) with true by (symmetry; apply Nat.eqb_eq; lia). cbn [negb].
    rewrite Ro. cbn [negb]. unfold forward. fold y. change (finb y) with (Binary.is_finite 53 1024 y).
    unfold finb in G2. rewrite G2. cbn [negb]. rewrite Fwd. cbn [bind]. rewrite Eb. reflexivity.
Qed.

(** * The sign domain *)

Lemma rn_is x : FiniteInterval.rn x = rndF x.
Proof. reflexivity. Qed.

Lemma not_same_sign l v : finite l -> finite v -> same_sign l v = false -> B l * B v <= 0.
Proof.
  intros Fl Fv H. unfold same_sign in H. rewrite !andb_false_iff, !negb_false_iff in H.
  destruct H as [[H | H] | H].
  - rewrite (isz_ok l Fl H). lra.
  - rewrite (isz_ok v Fv H). lra.
  - pose proof (sign_value l) as A. pose proof (sign_value v) as C.
    apply Bool.eqb_false_iff in H. destruct (Bsign 53 1024 l), (Bsign 53 1024 v); try congruence; nra.
Qed.

Lemma sign_rows ds : forall i ls us prev, (1 <= i)%nat -> length ls = length ds -> length us = length ds ->
  all_finite ds = true -> all_finite ls = true -> all_finite us = true ->
  List.Forall (fun d => 0 < B d) ds -> first_same_sign (i - 1) ls us = None -> finite prev -> 0 < B prev ->
  match factor_rows i ds ls us prev with
  | inr (ps, _) => Forall2 (fun p d => B d <= B p) ps ds
  | inl e => e = TdRange
  end.
Proof.
  induction ds as [| d ds IH]; intros i [| l ls] [| v us] prev Hi L1 L2 Fd Fl Fu Pos Sg Fp Pp; try discriminate.
  - cbn. constructor.
  - cbn [factor_rows]. set (c := normalized_step v prev).
    destruct (finb c) eqn:Fc; [| reflexivity]. cbn [negb].
    set (p := pivot_step d l c). destruct (finb p) eqn:Fpv; [| reflexivity]. cbn [negb].
    unfold all_finite in Fd, Fl, Fu. cbn [forallb] in Fd, Fl, Fu.
    apply andb_prop in Fd, Fl, Fu. destruct Fd as [Fd0 Fd], Fl as [Fl0 Fl], Fu as [Fu0 Fu].
    inversion Pos as [| ? ? Pd Pos']; subst.
    cbn [first_same_sign] in Sg. destruct (same_sign l v) eqn:Ss; [discriminate |].
    pose proof (not_same_sign l v Fl0 Fu0 Ss) as Lv.
    assert (Ne : B prev <> 0) by lra.
    assert (Vc : B c = rndF (B v / B prev)).
    { destruct (fdiv_rounds v prev Fu0 Ne) as [[_ [V _]] | [[E _] | [E _]]]; [exact V | |];
        unfold c, normalized_step in Fc; rewrite E in Fc; discriminate. }
    destruct (finite_fsub _ _ Fpv) as [_ Fm].
    assert (Vm : B (fmul l c) = rndF (B l * B c)).
    { destruct (fmul_rounds l c Fl0 Fc) as [[_ [V _]] | [[E _] | [E _]]]; [exact V | |]; rewrite E in Fm; discriminate. }
    assert (Vp : B p = rndF (B d - B (fmul l c))).
    { destruct (fsub_rounds d _ Fd0 Fm) as [[_ [V _]] | [[E _] | [E _]]]; [exact V | |];
        unfold p, pivot_step in Fpv; rewrite E in Fpv; discriminate. }
    assert (Low : B d <= B p).
    { rewrite Vp, Vm, Vc. rewrite <- !rn_is.
      apply Tridiagonal.sign_rounded_pivot_step; try assumption.
      rewrite rn_is. apply round_generic; [apply valid_rnd_N | apply B_fmt]. }
    assert (Nz : isz p = false).
    { destruct (isz p) eqn:Z; [| reflexivity]. pose proof (isz_ok p Fpv Z). lra. }
    rewrite Nz.
    assert (Sg' : first_same_sign (S i - 1) ls us = None).
    { replace (S i - 1)%nat with (S (i - 1)) by lia. exact Sg. }
    pose proof (IH (S i) ls us p ltac:(lia) ltac:(cbn in L1; lia) ltac:(cbn in L2; lia) Fd Fl Fu Pos' Sg' Fpv ltac:(lra)) as K.
    destruct (factor_rows (S i) ds ls us p) as [e | [ps cs]]; [exact K |]. cbn [bind].
    constructor; [exact Low | exact K].
Qed.

(** In the sign domain every computed pivot is at least its diagonal entry, so
    factorization refuses only with [Range]. *)
Theorem sign_pivots a : sign_new a = inr tt ->
  match factor a with
  | inr (ps, _) => Forall2 (fun p d => B d <= B p) ps (m_diag a)
  | inl e => e = TdRange
  end.
Proof.
  unfold sign_new. destruct (shaped a) eqn:Sh; [| discriminate]. cbn [negb].
  destruct (finite_matrix a) eqn:F; [| discriminate]. cbn [negb].
  destruct (first_nonpositive 0 (m_diag a)) eqn:N; [discriminate |].
  destruct (first_same_sign 0 (m_lower a) (m_upper a)) eqn:S0; [discriminate |]. intros _.
  unfold finite_matrix in F. rewrite !andb_true_iff in F. destruct F as [[Fl Fd] Fu].
  assert (Pos : List.Forall (fun d => 0 < B d) (m_diag a)).
  { assert (G : forall l i, all_finite l = true -> first_nonpositive i l = None -> List.Forall (fun d => 0 < B d) l).
    { induction l as [| d l IH]; intros i Fa H; [constructor |].
      unfold all_finite in Fa. cbn [forallb] in Fa. apply andb_prop in Fa. destruct Fa as [F1 F2].
      cbn [first_nonpositive] in H. destruct (fle d zero) eqn:C; [discriminate |].
      constructor; [| exact (IH _ F2 H)].
      destruct it_zero_ok as [Fz [Vz _]].
      destruct (Rlt_or_le 0 (B d)) as [P | Q]; [exact P |]. exfalso.
      assert (fle d zero = true) by (apply (proj2 (fle_true d zero F1 Fz)); unfold zero; rewrite Vz; exact Q).
      congruence. }
    exact (G _ _ Fd N). }
  unfold factor. unfold shaped, order in Sh. apply andb_prop in Sh. destruct Sh as [L1 L2].
  apply Nat.eqb_eq in L1, L2.
  destruct (m_diag a) as [| d ds] eqn:Ed; [constructor |].
  unfold all_finite in Fd. cbn [forallb] in Fd. apply andb_prop in Fd. destruct Fd as [Fd0 Fd].
  inversion Pos as [| ? ? Pd Pos']; subst.
  change (finb d) with (Binary.is_finite 53 1024 d). unfold finb in Fd0. rewrite Fd0. cbn [negb].
  assert (Nz : isz d = false).
  { destruct (isz d) eqn:Z; [| reflexivity]. pose proof (isz_ok d Fd0 Z). lra. }
  rewrite Nz. cbn [length] in L1, L2.
  pose proof (sign_rows ds 1 (m_lower a) (m_upper a) d ltac:(lia) ltac:(lia) ltac:(lia) Fd Fl Fu Pos' S0 Fd0 Pd) as K.
  destruct (factor_rows 1 ds (m_lower a) (m_upper a) d) as [e | [ps cs]]; [exact K |]. cbn [bind].
  constructor; [lra | exact K].
Qed.
