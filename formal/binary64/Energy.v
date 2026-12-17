(** Ordered squared energies: product underflow is included in the error
    budget. Targets use original operands, before subtraction rounding. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core Relative Plus_error IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 Reduce.
Import ListNotations.
Open Scope R_scope.

Definition lambda : R := bpow radix2 (-1075).

Lemma lambda_pos : 0 < lambda.
Proof. apply bpow_gt_0. Qed.

(** Round-to-nearest error, including half a least subnormal. *)
Lemma rounding_error x : Rabs (rndF x - x) <= u * Rabs x + lambda.
Proof.
  destruct (error_N_FLT radix2 emin prec ltac:(unfold prec; lia) ne x)
    as [eps [eta [He [Hn [_ E]]]]].
  change (round radix2 (FLT_exp emin prec) (Znearest ne) x) with (rndF x) in E.
  rewrite E.
  assert (Hu : u = / 2 * bpow radix2 (- prec + 1)).
  { change (u = / 2 * / 4503599627370496). unfold u. field. }
  assert (Hm : lambda = / 2 * bpow radix2 emin).
  { unfold lambda.
    replace (-1075)%Z with (-1 + emin)%Z by (unfold emin; reflexivity).
    rewrite bpow_plus. reflexivity. }
  rewrite Hu, Hm.
  replace (x * (1 + eps) + eta - x) with (x * eps + eta) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  rewrite Rabs_mult. pose proof (Rabs_pos x). nra.
Qed.

Lemma gamma_join j k : INR (j + k) * u < 1 ->
  gamma j + (1 + gamma j) * gamma k <= gamma (j + k).
Proof.
  intros H. rewrite plus_INR in H.
  pose proof (ku_pos j) as Pj. pose proof (ku_pos k) as Pk.
  assert (Dj : 0 < 1 - INR j * u) by nra.
  assert (Dk : 0 < 1 - INR k * u) by nra.
  assert (D : 0 < 1 - (INR j + INR k) * u) by lra.
  unfold gamma. rewrite plus_INR.
  apply Rmult_le_reg_r with (1 - INR j * u); [exact Dj | ].
  apply Rmult_le_reg_r with (1 - INR k * u); [exact Dk | ].
  apply Rmult_le_reg_r with (1 - (INR j + INR k) * u); [exact D | ].
  field_simplify; nra.
Qed.

Definition distance_exact (p : R * R) : R := (fst p - snd p) * (fst p - snd p).
Definition distance_term (p : R * R) : R :=
  let d := rndF (fst p - snd p) in rndF (d * d).
Definition complex_exact (p : R * R) : R := fst p * fst p + snd p * snd p.
Definition complex_term (p : R * R) : R :=
  rndF (rndF (fst p * fst p) + rndF (snd p * snd p)).

Lemma square_abs x : Rabs x * Rabs x = x * x.
Proof. rewrite <- Rabs_mult, Rabs_pos_eq; nra. Qed.

Lemma distance_term_bound x y : fmtF x -> fmtF y ->
  Rabs (distance_term (x, y) - distance_exact (x, y))
  <= gamma 3 * distance_exact (x, y) + lambda.
Proof.
  intros Fx Fy. unfold distance_term, distance_exact. cbn [fst snd].
  set (d := x - y). set (a := rndF d).
  assert (E : Rabs (a - d) <= u * Rabs d).
  { unfold a, d, Rminus. apply plus_error_u; [exact Fx | ].
    apply generic_format_opp, Fy. }
  pose proof u_pos as U. pose proof (Rabs_pos d) as D.
  pose proof (Rabs_pos a) as A.
  assert (Ab : Rabs a <= (1 + u) * Rabs d).
  { replace a with ((a - d) + d) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  assert (Ap : Rabs (a + d) <= (2 + u) * Rabs d).
  { apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  assert (Sq : Rabs (a * a - d * d) <= u * (2 + u) * (d * d)).
  { replace (a * a - d * d) with ((a - d) * (a + d)) by ring.
    rewrite Rabs_mult.
    apply Rle_trans with ((u * Rabs d) * ((2 + u) * Rabs d)).
    - apply Rmult_le_compat; try apply Rabs_pos; assumption.
    - rewrite <- (square_abs d). right. ring. }
  assert (AA : a * a <= (1 + u) * (1 + u) * (d * d)).
  { rewrite <- (square_abs a), <- (square_abs d).
    pose proof (Rmult_le_compat _ _ _ _ A A Ab Ab). nra. }
  pose proof (rounding_error (a * a)) as R.
  rewrite (Rabs_pos_eq (a * a)) in R by nra.
  assert (G : 3 * u + 3 * u * u + u * u * u <= gamma 3).
  { unfold gamma, u. cbn [INR]. lra. }
  replace (rndF (a * a) - d * d)
    with ((rndF (a * a) - a * a) + (a * a - d * d)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  assert (M : (3 * u + 3 * u * u + u * u * u) * (d * d) <= gamma 3 * (d * d)).
  { apply Rmult_le_compat_r; [nra | exact G]. }
  nra.
Qed.

Lemma complex_term_bound x y :
  Rabs (complex_term (x, y) - complex_exact (x, y))
  <= gamma 2 * complex_exact (x, y) + 2 * (1 + u) * lambda.
Proof.
  unfold complex_term, complex_exact. cbn [fst snd].
  set (a := rndF (x * x)). set (b := rndF (y * y)).
  pose proof (rounding_error (x * x)) as Ex.
  pose proof (rounding_error (y * y)) as Ey.
  rewrite (Rabs_pos_eq (x * x)) in Ex by nra.
  rewrite (Rabs_pos_eq (y * y)) in Ey by nra.
  fold a in Ex. fold b in Ey. pose proof u_pos as U.
  assert (S : Rabs (a + b - (x * x + y * y)) <= u * (x * x + y * y) + 2 * lambda).
  { replace (a + b - (x * x + y * y)) with ((a - x * x) + (b - y * y)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  assert (A : Rabs (a + b) <= (1 + u) * (x * x + y * y) + 2 * lambda).
  { replace (a + b) with ((a + b - (x * x + y * y)) + (x * x + y * y)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _).
    rewrite (Rabs_pos_eq (x * x + y * y)) by nra. lra. }
  assert (Fa : fmtF a) by (apply generic_format_round; auto with typeclass_instances).
  assert (Fb : fmtF b) by (apply generic_format_round; auto with typeclass_instances).
  pose proof (plus_error_u a b Fa Fb) as R.
  assert (G : 2 * u + u * u <= gamma 2).
  { unfold gamma, u. cbn [INR]. lra. }
  assert (M : (2 * u + u * u) * (x * x + y * y) <= gamma 2 * (x * x + y * y)).
  { apply Rmult_le_compat_r; [nra | exact G]. }
  replace (rndF (a + b) - (x * x + y * y))
    with ((rndF (a + b) - (a + b)) + (a + b - (x * x + y * y))) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _). nra.
Qed.

(** Errors and magnitudes of any nonnegative-target term sequence. *)
Lemma terms_bounds {A : Type} (term exact : A -> R) l k e :
  0 <= k -> 0 <= e ->
  Forall (fun a => 0 <= exact a /\ Rabs (term a - exact a) <= k * exact a + e) l ->
  Rabs (total (map term l) - total (map exact l)) <= k * total (map exact l) + INR (length l) * e /\
  atotal (map term l) <= (1 + k) * total (map exact l) + INR (length l) * e.
Proof.
  intros K E H. induction H as [ | a l [Ha Ea] Hl [IH1 IH2]];
    cbn [map total atotal length].
  - cbn [INR]. rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. split; lra.
  - rewrite S_INR.
    assert (Ta : Rabs (term a) <= (1 + k) * exact a + e).
    { replace (term a) with ((term a - exact a) + exact a) by ring.
      apply Rle_trans with (1 := Rabs_triang _ _).
      rewrite (Rabs_pos_eq (exact a)) by exact Ha. lra. }
    split; [ | lra].
    replace (term a + total (map term l) - (exact a + total (map exact l)))
      with ((term a - exact a) + (total (map term l) - total (map exact l))) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). lra.
Qed.

Lemma total_nonnegative {A : Type} (exact : A -> R) l :
  Forall (fun a => 0 <= exact a) l -> 0 <= total (map exact l).
Proof. induction 1; simpl; lra. Qed.

(** Compose term formation with the existing ordered-sum theorem. *)
Theorem energy_sum_bound {A : Type} (term exact : A -> R) a l k e :
  0 <= e -> INR (length l + k) * u < 1 ->
  Forall (fun v => fmtF (term v)) (a :: l) ->
  Forall (fun v => 0 <= exact v /\
    Rabs (term v - exact v) <= gamma k * exact v + e) (a :: l) ->
  Rabs (rsum (term a) (map term l) - total (map exact (a :: l)))
  <= gamma (length l + k) * total (map exact (a :: l)) +
     (1 + gamma (length l)) * INR (S (length l)) * e.
Proof.
  intros E H F T.
  assert (Hk : INR k * u < 1).
  { apply Rle_lt_trans with (2 := H). apply ku_mono. lia. }
  assert (Hm : INR (length l) * u < 1).
  { apply Rle_lt_trans with (2 := H). apply ku_mono. lia. }
  pose proof (gamma_pos _ Hk) as Gk. pose proof (gamma_pos _ Hm) as Gm.
  destruct (terms_bounds term exact (a :: l) (gamma k) e Gk E T) as [B1 B2].
  inversion F as [ | v rest Fa Fl]; subst v rest.
  assert (Fmt : Forall fmtF (map term l)).
  { apply Forall_forall. intros v Hv. apply in_map_iff in Hv as [w [<- Hw]].
    rewrite Forall_forall in Fl. exact (Fl w Hw). }
  pose proof (sum_real (term a) (map term l) Fa Fmt ltac:(rewrite map_length; exact Hm)) as R.
  rewrite map_length in R.
  assert (P : 0 <= total (map exact (a :: l))).
  { apply total_nonnegative. eapply Forall_impl; [ | exact T]. intros v [Hv _]. exact Hv. }
  pose proof (gamma_join (length l) k H) as J.
  assert (M : (gamma (length l) + (1 + gamma (length l)) * gamma k) *
    total (map exact (a :: l)) <= gamma (length l + k) * total (map exact (a :: l))).
  { apply Rmult_le_compat_r; assumption. }
  change (total (term a :: map term l)) with (total (map term (a :: l))) in R.
  change (atotal (term a :: map term l)) with (atotal (map term (a :: l))) in R.
  replace (rsum (term a) (map term l) - total (map exact (a :: l)))
    with ((rsum (term a) (map term l) - total (map term (a :: l))) +
          (total (map term (a :: l)) - total (map exact (a :: l)))) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  cbn [length] in B1, B2. nra.
Qed.

(** Binary64 transcription. An admitted input is a sequence of pairs; shape
    validation in Rust precedes construction of that sequence. *)
Definition distance_term64 (p : f64 * f64) : f64 :=
  let d := fsub (fst p) (snd p) in fmul d d.
Definition complex_term64 (p : f64 * f64) : f64 :=
  fadd (fmul (fst p) (fst p)) (fmul (snd p) (snd p)).
Definition terms64 (term : f64 * f64 -> f64) (l : list (f64 * f64)) : f64 :=
  match l with [] => zero | a :: rest => fold_left fadd (map term rest) (term a) end.
Definition energy64 (term : f64 * f64 -> f64) (l : list (f64 * f64)) : f64 :=
  defined (terms64 term l) (map fst l) (map snd l).
Definition distance64 := energy64 distance_term64.
Definition complex64 := energy64 complex_term64.
Definition distance_energy64 (l : list (f64 * f64)) : f64 * f64 :=
  (distance64 l, sum_squares64 (map snd l)).

Lemma distance_term64_real p : finite (distance_term64 p) ->
  B (distance_term64 p) = distance_term (B (fst p), B (snd p)).
Proof.
  intros F. unfold distance_term64 in *.
  destruct (fmul_inv _ _ F) as [Fd [_ Em]].
  destruct (fsub_inv _ _ Fd) as [_ [_ Ed]].
  rewrite Em, Ed. reflexivity.
Qed.

Lemma complex_term64_real p : finite (complex_term64 p) ->
  B (complex_term64 p) = complex_term (B (fst p), B (snd p)).
Proof.
  intros F. unfold complex_term64 in *.
  destruct (fadd_inv _ _ F) as [Fx [Fy Ea]].
  destruct (fmul_inv _ _ Fx) as [_ [_ Ex]].
  destruct (fmul_inv _ _ Fy) as [_ [_ Ey]].
  rewrite Ea, Ex, Ey. reflexivity.
Qed.

Lemma fold_fadd_finite rest : forall p, finite (fold_left fadd rest p) ->
  finite p /\ Forall (fun v => finite v) rest.
Proof.
  induction rest as [ | a rest IH]; intros p F; simpl in *.
  - split; [exact F | constructor].
  - destruct (IH _ F) as [Fa Fr].
    destruct (fadd_inv _ _ Fa) as [Fp [Fv _]]. split; [exact Fp | now constructor].
Qed.

Lemma energy64_real term real_term a l :
  (forall p, finite (term p) -> B (term p) = real_term (B (fst p), B (snd p))) ->
  finite (energy64 term (a :: l)) ->
  B (energy64 term (a :: l)) =
  rsum (real_term (B (fst a), B (snd a))) (map real_term (pairs l)).
Proof.
  intros Term F. unfold energy64 in *.
  destruct (defined_finite _ _ _ F) as [E Fr]. rewrite E.
  cbn [terms64] in Fr |- *.
  destruct (fold_fadd_finite _ _ Fr) as [Fa Fl].
  destruct (fold_fadd_inv _ _ Fr) as [_ V]. rewrite V, (Term _ Fa).
  assert (M : values (map term l) = map real_term (pairs l)).
  { unfold values, pairs. rewrite !map_map. apply map_ext_in.
    intros p Hp. apply Term.
    rewrite Forall_forall in Fl. apply Fl, in_map, Hp. }
  exact (f_equal (rsum (real_term (B (fst a), B (snd a)))) M).
Qed.

Theorem distance_bound l : finite (distance64 l) -> INR (length l + 2) * u < 1 ->
  Rabs (B (distance64 l) - total (map distance_exact (pairs l))) <=
  gamma (length l + 2) * total (map distance_exact (pairs l)) +
  (1 + gamma (Nat.pred (length l))) * INR (length l) * lambda.
Proof.
  destruct l as [ | a l]; intros F H.
  - change (distance64 []) with zero. rewrite zero_val.
    cbn [pairs map total length Nat.pred]. rewrite Rminus_diag_eq, Rabs_R0 by reflexivity.
    cbn [INR]. ring_simplify. lra.
  - unfold distance64 at 1. rewrite (energy64_real _ _ _ _ distance_term64_real F).
    change (pairs (a :: l)) with ((B (fst a), B (snd a)) :: pairs l).
    assert (L : length (pairs l) = length l) by apply map_length.
    assert (H' : INR (length (pairs l) + 3) * u < 1).
    { rewrite L. replace (length l + 3)%nat with (length (a :: l) + 2)%nat by (simpl; lia). exact H. }
    pose proof (energy_sum_bound distance_term distance_exact
      (B (fst a), B (snd a)) (pairs l) 3 lambda (Rlt_le _ _ lambda_pos) H') as R.
    assert (Fmt : Forall (fun p => fmtF (distance_term p)) (pairs (a :: l))).
    { apply Forall_forall. intros p _. apply generic_format_round; auto with typeclass_instances. }
    assert (Terms : Forall (fun p => 0 <= distance_exact p /\
      Rabs (distance_term p - distance_exact p) <= gamma 3 * distance_exact p + lambda) (pairs (a :: l))).
    { apply Forall_forall. intros p Hp. unfold pairs in Hp.
      apply in_map_iff in Hp as [[x y] [<- _]]. cbn [fst snd].
      split; [unfold distance_exact; cbn [fst snd]; apply Rle_0_sqr | ].
      apply distance_term_bound; apply B_fmt. }
    specialize (R Fmt Terms). rewrite L in R.
    replace (length l + 3)%nat with (length (a :: l) + 2)%nat in R by (simpl; lia).
    exact R.
Qed.

Theorem complex_bound l : finite (complex64 l) -> INR (length l + 1) * u < 1 ->
  Rabs (B (complex64 l) - total (map complex_exact (pairs l))) <=
  gamma (length l + 1) * total (map complex_exact (pairs l)) +
  (1 + gamma (length l)) * INR (length l) * (2 * lambda).
Proof.
  destruct l as [ | a l]; intros F H.
  - change (complex64 []) with zero. rewrite zero_val.
    cbn [pairs map total length]. rewrite Rminus_diag_eq, Rabs_R0 by reflexivity.
    cbn [INR]. ring_simplify. lra.
  - unfold complex64 at 1. rewrite (energy64_real _ _ _ _ complex_term64_real F).
    change (pairs (a :: l)) with ((B (fst a), B (snd a)) :: pairs l).
    assert (L : length (pairs l) = length l) by apply map_length.
    assert (H' : INR (length (pairs l) + 2) * u < 1).
    { rewrite L. replace (length l + 2)%nat with (length (a :: l) + 1)%nat by (simpl; lia). exact H. }
    assert (E : 0 <= 2 * (1 + u) * lambda) by (pose proof u_pos; pose proof lambda_pos; nra).
    pose proof (energy_sum_bound complex_term complex_exact
      (B (fst a), B (snd a)) (pairs l) 2 (2 * (1 + u) * lambda) E H') as R.
    assert (Fmt : Forall (fun p => fmtF (complex_term p)) (pairs (a :: l))).
    { apply Forall_forall. intros p _. apply generic_format_round; auto with typeclass_instances. }
    assert (Terms : Forall (fun p => 0 <= complex_exact p /\
      Rabs (complex_term p - complex_exact p) <= gamma 2 * complex_exact p + 2 * (1 + u) * lambda) (pairs (a :: l))).
    { apply Forall_forall. intros [x y] _. split; [unfold complex_exact; cbn [fst snd]; nra | ].
      apply complex_term_bound. }
    specialize (R Fmt Terms). rewrite L in R.
    assert (Hn : INR (S (length l)) * u < 1).
    { apply Rle_lt_trans with (2 := H). apply ku_mono. simpl. lia. }
    pose proof (gamma_step _ Hn) as Step.
    assert (W : 0 <= INR (S (length l)) * (2 * lambda)).
    { pose proof (pos_INR (S (length l))). pose proof lambda_pos. nra. }
    assert (M : (1 + gamma (length l)) * (1 + u) * (INR (S (length l)) * (2 * lambda)) <=
      (1 + gamma (S (length l))) * (INR (S (length l)) * (2 * lambda))).
    { apply Rmult_le_compat_r; [exact W | nra]. }
    replace (length l + 2)%nat with (length (a :: l) + 1)%nat in R by (simpl; lia).
    cbn [length]. cbn [length] in R. nra.
Qed.

Lemma product_term_bound p : 0 <= product p ->
  Rabs (rounded p - product p) <= gamma 1 * product p + lambda.
Proof.
  intros P. pose proof (rounding_error (product p)) as R.
  rewrite (Rabs_pos_eq (product p)) in R by exact P.
  assert (G : u <= gamma 1) by (unfold gamma, u; cbn [INR]; lra).
  unfold rounded. nra.
Qed.

(** A nonnegative dot product also has an additive underflow budget. *)
Theorem nonnegative_dot_bound x y :
  finite (dot64 x y) -> INR (length (combine x y)) * u < 1 ->
  Forall (fun p => 0 <= product p) (pairs (combine x y)) ->
  Rabs (B (dot64 x y) - dot_exact (pairs (combine x y))) <=
  gamma (length (combine x y)) * dot_exact (pairs (combine x y)) +
  (1 + gamma (Nat.pred (length (combine x y)))) * INR (length (combine x y)) * lambda.
Proof.
  unfold dot64. destruct (combine x y) as [ | [a b] l]; intros F H P.
  - rewrite zero_val. unfold dot_exact. cbn [pairs map total length Nat.pred].
    rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. cbn [INR]. ring_simplify. lra.
  - destruct (defined_finite _ _ _ F) as [E Fr]. rewrite E.
    destruct (fold_dot_inv _ _ Fr) as [Fm V].
    destruct (fmul_inv _ _ Fm) as [_ [_ Em]]. rewrite V, Em.
    change (rndF (B a * B b)) with (rounded (B a, B b)).
    assert (L : length (pairs l) = length l) by apply map_length.
    assert (H' : INR (length (pairs l) + 1) * u < 1).
    { rewrite L. replace (length l + 1)%nat with (S (length l)) by lia. exact H. }
    pose proof (energy_sum_bound rounded product (B a, B b) (pairs l) 1 lambda
      (Rlt_le _ _ lambda_pos) H') as R.
    assert (Fmt : Forall (fun p => fmtF (rounded p)) ((B a, B b) :: pairs l)).
    { apply Forall_forall. intros p _. apply generic_format_round; auto with typeclass_instances. }
    assert (Terms : Forall (fun p => 0 <= product p /\
      Rabs (rounded p - product p) <= gamma 1 * product p + lambda) ((B a, B b) :: pairs l)).
    { eapply Forall_impl; [ | exact P]. intros p Hp. split; [exact Hp | now apply product_term_bound]. }
    specialize (R Fmt Terms). rewrite L in R.
    replace (length l + 1)%nat with (S (length l)) in R by lia. exact R.
Qed.

Theorem reference_energy_bound y :
  finite (sum_squares64 y) -> INR (length y) * u < 1 ->
  Rabs (B (sum_squares64 y) - dot_exact (pairs (combine y y))) <=
  gamma (length y) * dot_exact (pairs (combine y y)) +
  (1 + gamma (Nat.pred (length y))) * INR (length y) * lambda.
Proof.
  intros F H. unfold sum_squares64 in *.
  assert (L : length (combine y y) = length y) by (rewrite combine_length, Nat.min_id; reflexivity).
  apply nonnegative_dot_bound in F; [now rewrite L in F | now rewrite L | ].
  clear. induction y as [ | a y IH]; simpl; constructor; [unfold product; cbn [fst snd]; nra | exact IH].
Qed.

Lemma fsub_nan_l x y : isnan x = true -> isnan (fsub x y) = true.
Proof. destruct x; unfold isnan; simpl; try discriminate; destruct y; reflexivity. Qed.
Lemma fsub_nan_r x y : isnan y = true -> isnan (fsub x y) = true.
Proof. destruct y; unfold isnan; simpl; try discriminate; destruct x; reflexivity. Qed.

Lemma distance_term_nan p : either_nan p = true -> isnan (distance_term64 p) = true.
Proof.
  intros H. unfold distance_term64. apply fmul_nan_l.
  apply orb_true_iff in H as [H | H]; [apply fsub_nan_l, H | apply fsub_nan_r, H].
Qed.

Lemma complex_term_nan p : either_nan p = true -> isnan (complex_term64 p) = true.
Proof.
  intros H. unfold complex_term64.
  apply orb_true_iff in H as [H | H].
  - apply fadd_nan_l, fmul_nan_l, H.
  - apply fadd_nan_r, fmul_nan_l, H.
Qed.

Lemma terms_nan term l :
  (forall p, either_nan p = true -> isnan (term p) = true) ->
  existsb either_nan l = true -> isnan (terms64 term l) = true.
Proof.
  intros Term H.
  assert (M : existsb isnan (map term l) = true).
  { apply existsb_exists in H as [p [Hp Hn]].
    apply existsb_exists. exists (term p). split; [now apply in_map | now apply Term]. }
  destruct l as [ | a l]; [discriminate | ].
  cbn [terms64]. apply fold_fadd_nan.
  apply orb_true_iff in M. exact M.
Qed.

Theorem distance_nan l v : existsb either_nan l = true ->
  first_nan (map fst l) (map snd l) = Some v -> distance64 l = v.
Proof.
  intros H E. unfold distance64, energy64. apply defined_nan; [ | exact E].
  exact (terms_nan distance_term64 l distance_term_nan H).
Qed.

Theorem complex_nan l v : existsb either_nan l = true ->
  first_nan (map fst l) (map snd l) = Some v -> complex64 l = v.
Proof.
  intros H E. unfold complex64, energy64. apply defined_nan; [ | exact E].
  exact (terms_nan complex_term64 l complex_term_nan H).
Qed.

Theorem energy_created term l : isnan (terms64 term l) = true ->
  existsb isnan (map fst l) = false -> existsb isnan (map snd l) = false ->
  energy64 term l = canonical_nan.
Proof. intros N X Y. now apply defined_created. Qed.

Theorem reference_energy_identity l :
  snd (distance_energy64 l) = sum_squares64 (map snd l).
Proof. reflexivity. Qed.

Theorem empty_energies :
  distance_energy64 [] = (zero, zero) /\ complex64 [] = zero.
Proof. split; reflexivity. Qed.
