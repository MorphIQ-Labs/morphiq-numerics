(** The stored Gauss-Legendre tables against the exact rules.  For each stored node a root
    of the Legendre polynomial is bracketed to [2^-150] by exact integer arithmetic, and
    the stored abscissa (or, for the panels, unit square) and weight are shown to be the
    binary64 roundings of the root's: so the hypotheses the branch proofs place on the
    tables ([nodes_match] and [ok]; [table_near]) hold for nodes that are roots of [P_n]
    with the weights [2 (1 - x^2) / (n P_{n-1}(x))^2], which at a root is
    [2 / ((1 - x^2) P_n'(x)^2)].  Every number is computed here from the stored bits. *)
From Coq Require Import Reals Ranalysis ZArith Lia Lra Psatz List Bool.
Import ListNotations.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add.
Require Import BvnKernel BvnLift.
Require BvnHighAssembly.
Open Scope R_scope.

(** * The Legendre polynomials *)

(** [(P_n x, P_{n-1} x)], by Bonnet's recurrence. *)
Fixpoint leg (n : nat) (x : R) : R * R :=
  match n with
  | O => (1, 0)
  | S k => let '(p, q) := leg k x in
           (((2 * INR k + 1) * x * p - INR k * q) / (INR k + 1), p)
  end.

Lemma continuity_eq f g : (forall x, f x = g x) -> continuity f -> continuity g.
Proof.
  intros H C x eps He. destruct (C x eps He) as [d [Hd P]]. exists d. split; [exact Hd |].
  intros y Hy. rewrite <- !H. exact (P y Hy).
Qed.

Lemma leg_continuity n : continuity (fun x => fst (leg n x)) /\ continuity (fun x => snd (leg n x)).
Proof.
  induction n as [| n [IP IQ]].
  - split; apply continuity_const; intros x y; reflexivity.
  - split.
    + apply continuity_eq with
        (f := mult_fct (minus_fct (mult_fct (mult_fct (fct_cte (2 * INR n + 1)) id) (fun x => fst (leg n x)))
                                  (mult_fct (fct_cte (INR n)) (fun x => snd (leg n x))))
                       (fct_cte (/ (INR n + 1)))).
      * intros x. unfold mult_fct, minus_fct, fct_cte, id. simpl. destruct (leg n x). reflexivity.
      * assert (K : forall c, continuity (fct_cte c)) by (intros c; apply continuity_const; intros a b; reflexivity).
        apply continuity_mult; [| apply K]. apply continuity_minus.
        -- apply continuity_mult; [| exact IP]. apply continuity_mult; [apply K |].
           apply derivable_continuous, derivable_id.
        -- apply continuity_mult; [apply K | exact IQ].
    + apply continuity_eq with (f := fun x => fst (leg n x)); [| exact IP].
      intros y. simpl. destruct (leg n y). reflexivity.
Qed.

(** * The recurrence over integers *)

Definition Ex : Z := 150.
Definition E : Z := 2 ^ Ex.
Definition Er : R := IZR E.

(** [Q_n X = n! E^n P_n (X / E)] satisfies an integral recurrence. *)
Fixpoint qr (n : nat) (X : R) : R * R :=
  match n with
  | O => (1, 0)
  | S k => let '(p, q) := qr k X in
           ((2 * INR k + 1) * X * p - INR k * INR k * (Er * Er) * q, p)
  end.

Fixpoint qscale (n : nat) : Z :=
  match n with O => 1%Z | S k => (qscale k * (Z.of_nat (S k) * E))%Z end.

Lemma E_pos : (0 < E)%Z.
Proof. unfold E, Ex. apply Z.pow_pos_nonneg; lia. Qed.

Lemma Er_pos : 0 < Er.
Proof. unfold Er. apply IZR_lt, E_pos. Qed.

Lemma qscale_pos n : (0 < qscale n)%Z.
Proof.
  induction n as [| n IH]; cbn [qscale]; [lia |].
  apply Z.mul_pos_pos; [exact IH |]. apply Z.mul_pos_pos; [lia | exact E_pos].
Qed.

Lemma qr_leg n x :
  fst (qr n (x * Er)) = IZR (qscale n) * fst (leg n x) /\
  snd (qr n (x * Er)) = match n with O => 0 | S k => IZR (qscale k) * snd (leg n x) end.
Proof.
  induction n as [| n [IP IQ]].
  - simpl. split; [ring | reflexivity].
  - cbn [qr leg]. destruct (qr n (x * Er)) as [p q] eqn:Eq. destruct (leg n x) as [P Q] eqn:El.
    cbn [fst snd] in *. split; [| exact IP].
    change (qscale (S n)) with (qscale n * (Z.of_nat (S n) * E))%Z.
    rewrite !mult_IZR, <- INR_IZR_INZ, S_INR. fold Er.
    assert (Hn : INR n + 1 <> 0) by (pose proof (pos_INR n); lra).
    destruct n as [| k].
    + simpl in Eq, El. injection Eq as <- <-. injection El as <- <-. simpl. field.
    + rewrite IP, IQ. cbn [snd] in IQ.
      change (qscale (S k)) with (qscale k * (Z.of_nat (S k) * E))%Z.
      rewrite !mult_IZR, <- INR_IZR_INZ. fold Er. field. exact Hn.
Qed.

(** Interval evaluation of the same recurrence. *)
Definition iv := (Z * Z)%type.
Definition inside (r : R) (i : iv) : Prop := IZR (fst i) <= r <= IZR (snd i).

Definition imul (a b : iv) : iv :=
  let p := (fst a * fst b)%Z in let q := (fst a * snd b)%Z in
  let r := (snd a * fst b)%Z in let s := (snd a * snd b)%Z in
  (Z.min (Z.min p q) (Z.min r s), Z.max (Z.max p q) (Z.max r s)).

Lemma between_mul a l h c : l <= a <= h -> Rmin (l * c) (h * c) <= a * c <= Rmax (l * c) (h * c).
Proof.
  intros [H1 H2]. destruct (Rle_or_lt 0 c) as [Hc | Hc].
  - assert (l * c <= a * c) by (apply Rmult_le_compat_r; assumption).
    assert (a * c <= h * c) by (apply Rmult_le_compat_r; assumption).
    split; [eapply Rle_trans; [apply Rmin_l | assumption] | eapply Rle_trans; [eassumption | apply Rmax_r]].
  - assert (h * c <= a * c) by nra. assert (a * c <= l * c) by nra.
    split; [eapply Rle_trans; [apply Rmin_r | assumption] | eapply Rle_trans; [eassumption | apply Rmax_l]].
Qed.

Lemma IZR_min a b : IZR (Z.min a b) = Rmin (IZR a) (IZR b).
Proof.
  destruct (Z.le_ge_cases a b) as [H | H].
  - rewrite Z.min_l by exact H. rewrite Rmin_left; [reflexivity | apply IZR_le; exact H].
  - rewrite Z.min_r by lia. rewrite Rmin_right; [reflexivity | apply IZR_le; lia].
Qed.

Lemma IZR_max a b : IZR (Z.max a b) = Rmax (IZR a) (IZR b).
Proof.
  destruct (Z.le_ge_cases a b) as [H | H].
  - rewrite Z.max_r by exact H. rewrite Rmax_right; [reflexivity | apply IZR_le; exact H].
  - rewrite Z.max_l by lia. rewrite Rmax_left; [reflexivity | apply IZR_le; lia].
Qed.

Lemma imul_ok x y a b : inside x a -> inside y b -> inside (x * y) (imul a b).
Proof.
  intros Hx Hy. unfold inside, imul in *. cbn [fst snd].
  repeat rewrite ?IZR_min, ?IZR_max. rewrite !mult_IZR.
  destruct a as [al ah], b as [bl bh]. cbn [fst snd] in *.
  pose proof (between_mul x _ _ y Hx) as H0.
  pose proof (between_mul y _ _ (IZR al) Hy) as H1.
  pose proof (between_mul y _ _ (IZR ah) Hy) as H2.
  rewrite !(Rmult_comm _ (IZR al)) in H1. rewrite !(Rmult_comm _ (IZR ah)) in H2.
  split.
  - eapply Rle_trans; [| apply H0].
    apply Rmin_glb.
    + eapply Rle_trans; [apply Rmin_l | apply H1].
    + eapply Rle_trans; [apply Rmin_r | apply H2].
  - eapply Rle_trans; [apply H0 |].
    apply Rmax_lub.
    + eapply Rle_trans; [apply H1 | apply Rmax_l].
    + eapply Rle_trans; [apply H2 | apply Rmax_r].
Qed.

Fixpoint qi (n : nat) (X : iv) : iv * iv :=
  match n with
  | O => ((1, 1)%Z, (0, 0)%Z)
  | S k => let '(p, q) := qi k X in
           let a := imul (imul (2 * Z.of_nat k + 1, 2 * Z.of_nat k + 1)%Z X) p in
           let c := (Z.of_nat k * Z.of_nat k * (E * E))%Z in
           ((fst a - c * snd q, snd a - c * fst q)%Z, p)
  end.

Lemma point z : inside (IZR z) (z, z).
Proof. unfold inside. cbn. lra. Qed.

Lemma qi_ok n x X : inside x X -> inside (fst (qr n x)) (fst (qi n X)) /\ inside (snd (qr n x)) (snd (qi n X)).
Proof.
  intros Hx. induction n as [| n [IP IQ]].
  - split; apply point.
  - cbn [qr qi]. destruct (qr n x) as [p q]. destruct (qi n X) as [P Q]. cbn [fst snd] in *.
    split; [| exact IP].
    pose proof (imul_ok _ _ _ _ (imul_ok _ _ _ _ (point (2 * Z.of_nat n + 1)) Hx) IP) as Ha.
    rewrite plus_IZR, mult_IZR, <- INR_IZR_INZ in Ha.
    set (A := imul (imul (2 * Z.of_nat n + 1, 2 * Z.of_nat n + 1)%Z X) P) in *.
    unfold inside in *. cbn [fst snd].
    rewrite !minus_IZR, !mult_IZR, <- !INR_IZR_INZ. fold Er.
    assert (Hc : 0 <= INR n * INR n * (Er * Er)).
    { pose proof (pos_INR n). pose proof Er_pos. apply Rmult_le_pos; apply Rmult_le_pos; lra. }
    assert (L : INR n * INR n * (Er * Er) * IZR (fst Q) <= INR n * INR n * (Er * Er) * q)
      by (apply Rmult_le_compat_l; lra).
    assert (U : INR n * INR n * (Er * Er) * q <= INR n * INR n * (Er * Er) * IZR (snd Q))
      by (apply Rmult_le_compat_l; lra).
    lra.
Qed.

(** * Rounding a dyadic, computably *)

Definition dy (m e : Z) : R := IZR m * bpow radix2 (- e).

Definition round_dy (m e : Z) : f64 := binary_normalize 53 1024 eq_refl eq_refl mode_NE m (- e) false.

(** [m / 2^e] rounds to the binary64 [f]: both finite and not zero, and equal. *)
Definition rounds_to (m e : Z) (f : f64) : bool :=
  is_finite 53 1024 (round_dy m e) && is_finite 53 1024 f && feq (round_dy m e) f
  && (Z.abs m <? 2 ^ (e + 1))%Z && (0 <=? e)%Z.

Lemma rounds_to_ok m e f : rounds_to m e f = true -> rndF (dy m e) = B f.
Proof.
  unfold rounds_to. rewrite !andb_true_iff. intros [[[[F1 F2] Q] Hm] He].
  apply Z.ltb_lt in Hm. apply Z.leb_le in He.
  apply (feq_iff _ _ F1 F2) in Q. rewrite <- Q. unfold round_dy.
  pose proof (binary_normalize_correct 53 1024 eq_refl eq_refl mode_NE m (- e) false) as C.
  assert (Hv : F2R (Float radix2 m (- e)) = dy m e) by reflexivity.
  rewrite Hv in C.
  destruct (Rlt_bool_spec (Rabs (round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (dy m e))) (bpow radix2 1024)) as [_ | Big].
  - destruct C as [C _]. symmetry. exact C.
  - exfalso. apply (Rle_not_lt _ _ Big).
    assert (Hb : Rabs (dy m e) <= bpow radix2 1).
    { unfold dy. rewrite Rabs_mult, (Rabs_pos_eq (bpow radix2 (- e))) by apply bpow_ge_0.
      rewrite <- abs_IZR.
      apply Rle_trans with (bpow radix2 (e + 1) * bpow radix2 (- e)).
      - apply Rmult_le_compat_r; [apply bpow_ge_0 |].
        rewrite <- (IZR_Zpower radix2) by lia. apply IZR_le. change (radix2 : Z) with 2%Z. lia.
      - rewrite <- bpow_plus. apply bpow_le. lia. }
    apply Rle_lt_trans with (bpow radix2 1); [| apply bpow_lt; lia].
    apply abs_round_le_generic; [apply FLT_exp_valid; exact (eq_refl : Prec_gt_0 53) | apply valid_rnd_round_mode | | exact Hb].
    apply generic_format_FLT_bpow; [exact (eq_refl : Prec_gt_0 53) | lia].
Qed.

(** A root bracketed to one unit of [2^-150] rounds as the bracket's ends do. *)
Lemma rounds_between lo hi e f x :
  rounds_to lo e f = true -> rounds_to hi e f = true -> dy lo e <= x <= dy hi e -> rndF x = B f.
Proof.
  intros L H [H1 H2]. apply rounds_to_ok in L, H. apply Rle_antisym.
  - rewrite <- H. apply (BvnHighAssembly.rnd_le _ _ H2).
  - rewrite <- L. apply (BvnHighAssembly.rnd_le _ _ H1).
Qed.

(** * Bracketing a root *)

Definition qsign (n : nat) (m : Z) : Z := Z.sgn (fst (fst (qi n (m, m)))).

(** A Newton step for [P_n] at [m / E], with [P_n' = n (x P_n - P_{n-1}) / (x^2 - 1)].
    It only proposes a bracket: [changes] is what establishes the root. *)
Definition newton (n : nat) (m : Z) : Z :=
  let v := qi n (m, m) in
  let p := fst (fst v) in
  let q := (fst (snd v) * (Z.of_nat n * E))%Z in
  let d := (Z.of_nat n * (m * p - E * q))%Z in
  if (d =? 0)%Z then m else (m - (p * (m * m - E * E)) / d)%Z.

(** The width of a bracket, in units of [2^-150]. *)
Definition wd : Z := 8.

(** The bracket [[b, b + wd]] of the root near [m0]. *)
Definition bracket (n : nat) (m0 : Z) : Z :=
  (newton n (newton n (newton n m0)) - wd / 2)%Z.

Definition changes (n : nat) (m : Z) : bool := (qsign n m * qsign n (m + wd) <? 0)%Z.

Definition unit (m : Z) : R := IZR m / Er.

Lemma unit_dy m : unit m = dy m Ex.
Proof.
  unfold unit, dy, Er, E. rewrite (IZR_Zpower radix2) by (unfold Ex; lia).
  rewrite bpow_opp. reflexivity.
Qed.

Lemma qsign_leg n m : IZR (qscale n) * fst (leg n (unit m)) = IZR (fst (fst (qi n (m, m)))).
Proof.
  destruct (qr_leg n (unit m)) as [H _].
  replace (unit m * Er) with (IZR m) in H by (unfold unit; field; pose proof Er_pos; lra).
  rewrite <- H. destruct (qi_ok n (IZR m) (m, m) (point m)) as [I _].
  assert (D : fst (fst (qi n (m, m))) = snd (fst (qi n (m, m)))).
  { clear. assert (G : forall k, fst (fst (qi k (m, m))) = snd (fst (qi k (m, m))) /\
                                 fst (snd (qi k (m, m))) = snd (snd (qi k (m, m)))).
    { induction k as [| k [A B]]; [split; reflexivity |]. cbn [qi]. destruct (qi k (m, m)) as [[pl ph] [ql qh]].
      cbn [fst snd] in *. subst ph qh. unfold imul. cbn [fst snd].
      rewrite !Z.min_id, !Z.max_id. split; reflexivity. }
    exact (proj1 (G n)). }
  destruct I as [I1 I2]. rewrite <- D in I2. lra.
Qed.

Lemma sgn_sign n m : (qsign n m < 0)%Z -> fst (leg n (unit m)) < 0.
Proof.
  intros H. pose proof (qsign_leg n m) as Q.
  assert (N : IZR (fst (fst (qi n (m, m)))) < 0).
  { apply IZR_lt. unfold qsign in H. destruct (fst (fst (qi n (m, m)))); cbn in H; lia. }
  pose proof (IZR_lt _ _ (qscale_pos n)) as S. nra.
Qed.

Lemma sgn_sign_pos n m : (0 < qsign n m)%Z -> 0 < fst (leg n (unit m)).
Proof.
  intros H. pose proof (qsign_leg n m) as Q.
  assert (N : 0 < IZR (fst (fst (qi n (m, m))))).
  { apply IZR_lt. unfold qsign in H. destruct (fst (fst (qi n (m, m)))); cbn in H; lia. }
  pose proof (IZR_lt _ _ (qscale_pos n)) as S. nra.
Qed.

Lemma unit_lt m : unit m < unit (m + wd).
Proof.
  unfold unit, wd. apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat, Er_pos | apply IZR_lt; lia].
Qed.

Lemma root_exists n m : changes n m = true ->
  exists x, unit m <= x <= unit (m + wd) /\ fst (leg n x) = 0.
Proof.
  unfold changes. intros H. apply Z.ltb_lt in H.
  assert (C : forall s : R, continuity (fun x => s * fst (leg n x))).
  { intros s. apply continuity_eq with (f := mult_fct (fct_cte s) (fun x => fst (leg n x))); [reflexivity |].
    apply continuity_mult; [apply continuity_const; intros a b; reflexivity | apply (proj1 (leg_continuity n))]. }
  destruct (Z_lt_le_dec (qsign n m) 0) as [Hn | Hp].
  - assert (H1 : (0 < qsign n (m + wd))%Z) by (apply Z.lt_mul_0 in H; lia).
    apply sgn_sign in Hn. apply sgn_sign_pos in H1.
    destruct (IVT (fun x => 1 * fst (leg n x)) _ _ (C 1) (unit_lt m) ltac:(lra) ltac:(lra)) as [z [Hz V]].
    exists z. split; [exact Hz | lra].
  - assert (H0 : (0 < qsign n m)%Z) by (apply Z.lt_mul_0 in H; lia).
    assert (H1 : (qsign n (m + wd) < 0)%Z) by (apply Z.lt_mul_0 in H; lia).
    apply sgn_sign_pos in H0. apply sgn_sign in H1.
    destruct (IVT (fun x => -1 * fst (leg n x)) _ _ (C (-1)) (unit_lt m) ltac:(lra) ltac:(lra)) as [z [Hz V]].
    exists z. split; [exact Hz | lra].
Qed.

(** * The weight *)

(** [2 (1 - x^2) / (n P_{n-1}(x))^2]. *)
Definition gw (n : nat) (x : R) : R :=
  2 * (1 - x * x) / (INR n * snd (leg n x) * (INR n * snd (leg n x))).

Definition wq (d h n2 l : Z) : Z := (2 * (E * E - h * h) * (d * d) / (E * n2 * l))%Z.

(** Bounds of [gw n x] in units of [2^-150], for [x] in [[lo, hi] / 2^150]. *)
Definition wbounds (n : nat) (lo hi : Z) : option (Z * Z) :=
  let q := snd (qi n (lo, hi)) in
  let d := qscale (Nat.pred n) in
  if ((0 <? fst q) || (snd q <? 0))%Z && (0 <=? lo)%Z && (hi <? E)%Z && (0 <? Z.of_nat n)%Z then
    let a := (fst q * fst q)%Z in let b := (snd q * snd q)%Z in
    let low := Z.min a b in let high := Z.max a b in
    let n2 := (Z.of_nat n * Z.of_nat n)%Z in
    Some (wq d hi n2 high, (wq d lo n2 low + 1)%Z)
  else None.

Lemma div_floor a b : (0 < b)%Z -> IZR (a / b) <= IZR a / IZR b /\ IZR a / IZR b <= IZR (a / b + 1).
Proof.
  intros Hb. pose proof (Z.div_mod a b ltac:(lia)) as D. pose proof (Z.mod_pos_bound a b Hb) as M.
  pose proof (IZR_lt _ _ Hb) as Hbr.
  assert (Ea : IZR a = IZR b * IZR (a / b) + IZR (a mod b)) by (rewrite <- mult_IZR, <- plus_IZR, <- D; reflexivity).
  assert (M1 : 0 <= IZR (a mod b)) by (apply IZR_le; lia).
  assert (M2 : IZR (a mod b) <= IZR b) by (apply IZR_le; lia).
  split; apply Rmult_le_reg_r with (IZR b); try exact Hbr; unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra.
  - lra.
  - rewrite plus_IZR. lra.
Qed.

Lemma wq_is d h n2 l : wq d h n2 l = (2 * (E * E - h * h) * (d * d) / (E * n2 * l))%Z.
Proof. reflexivity. Qed.

Opaque wq E.

Lemma wbounds_ok n lo hi wl wh x : wbounds n lo hi = Some (wl, wh) -> unit lo <= x <= unit hi ->
  unit wl <= gw n x <= unit wh.
Proof.
  unfold wbounds. set (q := snd (qi n (lo, hi))). set (d := qscale (Nat.pred n)).
  destruct (((0 <? fst q) || (snd q <? 0))%Z && (0 <=? lo)%Z && (hi <? E)%Z && (0 <? Z.of_nat n)%Z) eqn:G; [| discriminate].
  rewrite !andb_true_iff, orb_true_iff in G. destruct G as [[[Hs Hlo] Hhi] Hn].
  apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi, Hn. intros Eq Hx. injection Eq as <- <-.
  destruct n as [| k]; [lia |]. cbn [Nat.pred] in d.
  pose proof Er_pos as HE. pose proof (IZR_lt _ _ (qscale_pos k)) as HD. fold d in HD.
  set (Q := IZR d * snd (leg (S k) x)).
  assert (HQ : inside Q q).
  { assert (Hx' : inside (x * Er) (lo, hi)).
    { unfold inside. cbn [fst snd]. destruct Hx as [H1 H2].
      apply Rmult_le_compat_r with (r := Er) in H1; [| lra]. apply Rmult_le_compat_r with (r := Er) in H2; [| lra].
      unfold unit, Rdiv in H1, H2. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in H1, H2 by lra. lra. }
    destruct (qi_ok (S k) _ _ Hx') as [_ H]. fold q in H.
    destruct (qr_leg (S k) x) as [_ L]. rewrite L in H. exact H. }
  assert (Hx0 : 0 <= x).
  { apply Rle_trans with (2 := proj1 Hx). unfold unit. apply Rmult_le_pos; [apply IZR_le; exact Hlo | left; apply Rinv_0_lt_compat; lra]. }
  set (a := (fst q * fst q)%Z). set (b := (snd q * snd q)%Z).
  (* Q^2 between the squares of its ends *)
  assert (HQ2 : IZR (Z.min a b) <= Q * Q <= IZR (Z.max a b) /\ (0 < Z.min a b)%Z).
  { destruct HQ as [Q1 Q2]. rewrite IZR_min, IZR_max. unfold a, b. rewrite !mult_IZR.
    destruct Hs as [Hs | Hs]; apply Z.ltb_lt in Hs.
    - assert (Hq : (fst q <= snd q)%Z) by (apply le_IZR; lra).
      pose proof (IZR_lt _ _ Hs) as Hf.
      assert (A : IZR (fst q) * IZR (fst q) <= Q * Q) by (apply Rmult_le_compat; lra).
      assert (C : Q * Q <= IZR (snd q) * IZR (snd q)) by (apply Rmult_le_compat; lra).
      split; [| nia]. rewrite Rmin_left, Rmax_right by lra. lra.
    - assert (Hq : (fst q <= snd q)%Z) by (apply le_IZR; lra).
      pose proof (IZR_lt _ _ Hs) as Hf.
      assert (A : (- IZR (snd q)) * (- IZR (snd q)) <= (- Q) * (- Q)) by (apply Rmult_le_compat; lra).
      assert (C : (- Q) * (- Q) <= (- IZR (fst q)) * (- IZR (fst q))) by (apply Rmult_le_compat; lra).
      split; [| nia]. rewrite Rmin_right, Rmax_left by lra. lra. }
  destruct HQ2 as [[Hmin Hmax] Hpos].
  set (low := Z.min a b) in *. set (high := Z.max a b) in *.
  set (n2 := (Z.of_nat (S k) * Z.of_nat (S k))%Z).
  assert (Hn2 : (0 < n2)%Z) by (unfold n2; nia).
  assert (Hhigh : (0 < high)%Z) by (unfold high, low in *; lia).
  set (Xl := unit lo). set (Xh := unit hi).
  assert (Hw : gw (S k) x = 2 * (1 - x * x) * (IZR d * IZR d) / (IZR n2 * (Q * Q))).
  { unfold gw, Q, n2. rewrite mult_IZR, <- INR_IZR_INZ.
    assert (INR (S k) <> 0) by (apply not_0_INR; lia).
    assert (snd (leg (S k) x) <> 0).
    { intros Z0. assert (Q = 0) by (unfold Q; rewrite Z0; ring). assert (0 < IZR low) by (apply IZR_lt; exact Hpos). nra. }
    field. repeat split; try assumption; lra. }
  assert (Hx1 : unit hi < 1).
  { unfold unit. apply Rmult_lt_reg_r with Er; [exact HE |]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra.
    unfold Er. apply IZR_lt. exact Hhi. }
  assert (Hsq : 1 - Xh * Xh <= 1 - x * x <= 1 - Xl * Xl /\ 0 <= 1 - Xh * Xh).
  { assert (0 <= Xl) by (unfold Xl, unit; apply Rmult_le_pos; [apply IZR_le; exact Hlo | left; apply Rinv_0_lt_compat; lra]).
    destruct Hx as [H1 H2]. fold Xl in H1. fold Xh in H2. fold Xh in Hx1.
    assert (Xl * Xl <= x * x) by (apply Rmult_le_compat; lra).
    assert (x * x <= Xh * Xh) by (apply Rmult_le_compat; lra).
    assert (Xh * Xh <= 1 * 1) by (apply Rmult_le_compat; lra). lra. }
  destruct Hsq as [[Sl Su] S0].
  assert (HlowR : 0 < IZR low) by (apply IZR_lt; exact Hpos).
  assert (HhighR : 0 < IZR high) by (apply IZR_lt; exact Hhigh).
  assert (Hn2R : 0 < IZR n2) by (apply IZR_lt; exact Hn2).
  assert (HQQ : 0 < Q * Q) by lra.
  assert (Conv : forall h l, (0 < l)%Z ->
     IZR (2 * (E * E - h * h) * (d * d)) / IZR (E * n2 * l) =
     (2 * (1 - unit h * unit h) * (IZR d * IZR d) / (IZR n2 * IZR l)) * Er).
  { intros h l Hl. pose proof (IZR_lt _ _ Hl) as Hlr. unfold unit.
    rewrite !mult_IZR, minus_IZR, !mult_IZR. fold Er. field. repeat split; lra. }
  split.
  - rewrite (wq_is d hi n2 high).
    destruct (div_floor (2 * (E * E - hi * hi) * (d * d)) (E * n2 * high)) as [F _].
    { apply Z.mul_pos_pos; [apply Z.mul_pos_pos; [exact E_pos | exact Hn2] | exact Hhigh]. }
    rewrite (Conv hi high Hhigh) in F. fold Xh in F.
    unfold unit at 1. apply Rmult_le_reg_r with Er; [exact HE |]. unfold Rdiv at 1. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
    eapply Rle_trans; [exact F |]. apply Rmult_le_compat_r; [lra |]. rewrite Hw. unfold Rdiv.
    apply Rmult_le_compat.
    + apply Rmult_le_pos; [lra | nra].
    + left. apply Rinv_0_lt_compat, Rmult_lt_0_compat; assumption.
    + apply Rmult_le_compat_r; [nra | lra].
    + apply Rinv_le_contravar; [apply Rmult_lt_0_compat; assumption | apply Rmult_le_compat_l; lra].
  - rewrite (wq_is d lo n2 low).
    destruct (div_floor (2 * (E * E - lo * lo) * (d * d)) (E * n2 * low)) as [_ F].
    { apply Z.mul_pos_pos; [apply Z.mul_pos_pos; [exact E_pos | exact Hn2] | exact Hpos]. }
    rewrite (Conv lo low Hpos) in F. fold Xl in F.
    unfold unit at 1. apply Rmult_le_reg_r with Er; [exact HE |]. unfold Rdiv at 1. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
    eapply Rle_trans; [| exact F]. apply Rmult_le_compat_r; [lra |]. rewrite Hw. unfold Rdiv.
    apply Rmult_le_compat.
    + apply Rmult_le_pos; [lra | nra].
    + left. apply Rinv_0_lt_compat, Rmult_lt_0_compat; assumption.
    + apply Rmult_le_compat_r; [nra | lra].
    + apply Rinv_le_contravar; [apply Rmult_lt_0_compat; assumption | apply Rmult_le_compat_l; lra].
Qed.

Transparent E wq.

(** * One stored node *)

(** The stored binary64 (a normal number below one) in units of [2^-150]. *)
Definition units (bits : Z) : Z :=
  ((2 ^ 52 + bits mod 2 ^ 52) * 2 ^ (bits / 2 ^ 52 - 1075 + Ex))%Z.

(** A low rule's node: the bracket of its abscissa and the bounds of its weight, if every
    check passes. *)
Definition low_data (n : nat) (xz wz : Z) : option (Z * Z * Z) :=
  let m := bracket n (units xz) in
  match wbounds n m (m + wd) with
  | Some (wl, wh) =>
      if changes n m && rounds_to m Ex (aw xz) && rounds_to (m + wd) Ex (aw xz)
         && rounds_to wl Ex (aw wz) && rounds_to wh Ex (aw wz) && (0 <? m)%Z && (m + wd <? E)%Z
      then Some (m, wl, wh) else None
  | None => None
  end.

(** [x] is a root of [P_n] and [w] its weight, rounding to the stored [xz] and [wz]. *)
Definition stored_root (n : nat) (xz wz : Z) (x w : R) : Prop :=
  fst (leg n x) = 0 /\ w = gw n x /\ rndF x = B (aw xz) /\ rndF w = B (aw wz).

Lemma low_data_ok n xz wz m wl wh : low_data n xz wz = Some (m, wl, wh) ->
  exists x, stored_root n xz wz x (gw n x) /\ 0 < x < 1 /\
    unit m <= x <= unit (m + wd) /\ unit wl <= gw n x <= unit wh.
Proof.
  unfold low_data. set (k := bracket n (units xz)).
  destruct (wbounds n k (k + wd)) as [[l h] |] eqn:W; [| discriminate].
  destruct (changes n k && rounds_to k Ex (aw xz) && rounds_to (k + wd) Ex (aw xz)
            && rounds_to l Ex (aw wz) && rounds_to h Ex (aw wz) && (0 <? k)%Z && (k + wd <? E)%Z) eqn:C;
    [| discriminate].
  intros Eq. injection Eq as <- <- <-.
  rewrite !andb_true_iff in C. destruct C as [[[[[[C R1] R2] R3] R4] P1] P2].
  apply Z.ltb_lt in P1, P2.
  destruct (root_exists n k C) as [x [Hx Hr]].
  pose proof (wbounds_ok n _ _ _ _ x W Hx) as Hw.
  exists x. split; [| split; [| split; assumption]].
  - split; [exact Hr |]. split; [reflexivity |]. split.
    + apply (rounds_between k (k + wd) Ex); [assumption | assumption |]. rewrite <- !unit_dy. exact Hx.
    + apply (rounds_between l h Ex); [assumption | assumption |]. rewrite <- !unit_dy. exact Hw.
  - pose proof Er_pos as HE. split.
    + apply Rlt_le_trans with (2 := proj1 Hx). unfold unit.
      apply Rmult_lt_0_compat; [apply IZR_lt; exact P1 | apply Rinv_0_lt_compat; exact HE].
    + apply Rle_lt_trans with (1 := proj2 Hx). unfold unit.
      apply Rmult_lt_reg_r with Er; [exact HE |]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra.
      unfold Er. apply IZR_lt. exact P2.
Qed.

(** A panel node pair: the abscissa [t] whose unit squares [((3 +- t) / 4)^2] are stored. *)
Definition panel_data (n : nat) (xp xm wz : Z) : option (Z * Z * Z) :=
  let m := bracket n (4 * Z.sqrt (units xp * E) - 3 * E) in
  match wbounds n m (m + wd) with
  | Some (wl, wh) =>
      if changes n m
         && rounds_to ((3 * E + m) * (3 * E + m)) (2 * Ex + 4) (aw xp)
         && rounds_to ((3 * E + (m + wd)) * (3 * E + (m + wd))) (2 * Ex + 4) (aw xp)
         && rounds_to ((3 * E - (m + wd)) * (3 * E - (m + wd))) (2 * Ex + 4) (aw xm)
         && rounds_to ((3 * E - m) * (3 * E - m)) (2 * Ex + 4) (aw xm)
         && rounds_to wl Ex (aw wz) && rounds_to wh Ex (aw wz) && (0 <? m)%Z && (m + wd <? E)%Z
      then Some (m, wl, wh) else None
  | None => None
  end.

Definition square (t : R) : R := (3 + t) / 4 * ((3 + t) / 4).

Lemma square_dy m : square (unit m) = dy ((3 * E + m) * (3 * E + m)) (2 * Ex + 4).
Proof.
  unfold square, unit, dy. rewrite bpow_opp.
  replace (bpow radix2 (2 * Ex + 4)) with (16 * (Er * Er)).
  - rewrite mult_IZR, plus_IZR, mult_IZR. fold Er. field. pose proof Er_pos. lra.
  - replace (2 * Ex + 4)%Z with (4 + (Ex + Ex))%Z by lia. rewrite !bpow_plus.
    change (bpow radix2 4) with 16. unfold Er, E. rewrite (IZR_Zpower radix2) by (unfold Ex; lia). reflexivity.
Qed.

Lemma square_neg m : square (- unit m) = square (unit (- m)).
Proof. unfold unit. rewrite opp_IZR. unfold Rdiv. rewrite Ropp_mult_distr_l. reflexivity. Qed.

Lemma panel_data_ok n xp xm wz m wl wh : panel_data n xp xm wz = Some (m, wl, wh) ->
  exists t, fst (leg n t) = 0 /\ 0 < t < 1 /\
    rndF (square t) = B (aw xp) /\ rndF (square (- t)) = B (aw xm) /\ rndF (gw n t) = B (aw wz) /\
    unit wl <= gw n t <= unit wh.
Proof.
  unfold panel_data. set (k := bracket n _).
  destruct (wbounds n k (k + wd)) as [[l h] |] eqn:W; [| discriminate].
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:C end; [| discriminate].
  intros Eq. injection Eq as <- <- <-.
  rewrite !andb_true_iff in C. destruct C as [[[[[[[[C R1] R2] R3] R4] R5] R6] P1] P2].
  apply Z.ltb_lt in P1, P2.
  destruct (root_exists n k C) as [t [Ht Hr]].
  pose proof (wbounds_ok n _ _ _ _ t W Ht) as Hw.
  pose proof Er_pos as HE.
  assert (T0 : 0 < t).
  { apply Rlt_le_trans with (2 := proj1 Ht). unfold unit.
    apply Rmult_lt_0_compat; [apply IZR_lt; exact P1 | apply Rinv_0_lt_compat; exact HE]. }
  assert (U1 : unit (k + wd) < 1).
  { unfold unit. apply Rmult_lt_reg_r with Er; [exact HE |]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra.
    unfold Er. apply IZR_lt. exact P2. }
  assert (T1 : t < 1) by lra.
  assert (Mono : forall a b, -1 <= a -> a <= b -> square a <= square b).
  { intros a b Ha Hab. unfold square. apply Rmult_le_compat; lra. }
  assert (L0 : 0 <= unit k) by (unfold unit; apply Rmult_le_pos; [apply IZR_le; lia | left; apply Rinv_0_lt_compat; exact HE]).
  assert (Neg : forall j, square (- unit j) = dy ((3 * E - j) * (3 * E - j)) (2 * Ex + 4)).
  { intros j. rewrite square_neg, square_dy. replace (3 * E + - j)%Z with (3 * E - j)%Z by ring. reflexivity. }
  exists t. repeat split; try assumption; try (apply Hw).
  - apply (rounds_between _ _ _ _ _ R1 R2). rewrite <- !square_dy. destruct Ht as [H1 H2].
    split; apply Mono; lra.
  - apply (rounds_between _ _ _ _ _ R3 R4). rewrite <- !Neg. destruct Ht as [H1 H2].
    split; apply Mono; lra.
  - apply (rounds_between l h Ex); [assumption | assumption |]. rewrite <- !unit_dy. exact Hw.
Qed.

(** The centre node of an odd rule: the root zero. *)
Definition centre_data (n : nat) (wz : Z) : option (Z * Z) :=
  match wbounds n 0 0 with
  | Some (wl, wh) =>
      if (qsign n 0 =? 0)%Z && rounds_to wl Ex (aw wz) && rounds_to wh Ex (aw wz) then Some (wl, wh) else None
  | None => None
  end.

Lemma centre_data_ok n wz wl wh : centre_data n wz = Some (wl, wh) ->
  fst (leg n 0) = 0 /\ rndF (gw n 0) = B (aw wz) /\ unit wl <= gw n 0 <= unit wh.
Proof.
  unfold centre_data. destruct (wbounds n 0 0) as [[l h] |] eqn:W; [| discriminate].
  match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:C end; [| discriminate].
  intros Eq. injection Eq as <- <-.
  rewrite !andb_true_iff in C. destruct C as [[S R1] R2]. apply Z.eqb_eq in S.
  assert (U : unit 0 = 0) by (unfold unit; unfold Rdiv; ring).
  assert (H0 : unit 0 <= 0 <= unit 0) by lra.
  pose proof (wbounds_ok n _ _ _ _ 0 W H0) as Hw.
  split.
  - pose proof (qsign_leg n 0) as Q. rewrite U in Q.
    assert (Z0 : fst (fst (qi n (0, 0)%Z)) = 0%Z).
    { unfold qsign in S. destruct (fst (fst (qi n (0, 0)%Z))); [reflexivity | discriminate | discriminate]. }
    rewrite Z0 in Q. apply Rmult_integral in Q. destruct Q as [Q | Q]; [| exact Q].
    pose proof (IZR_lt _ _ (qscale_pos n)). lra.
  - split; [| exact Hw]. apply (rounds_between l h Ex); [assumption | assumption |]. rewrite <- !unit_dy. exact Hw.
Qed.
