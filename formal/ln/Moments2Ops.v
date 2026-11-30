(** [reduce::Moments2] (crates/morphiq-numerics/src/reduce/moments.rs),
    transcribed on binary64: the radius arithmetic, [push], [merge] and the
    three readouts, with their refusals. If an accumulator was built by
    successful operations from a list of samples, every successful readout's
    [value +- absolute_error] contains the exact statistic of that list, the
    value is a zero only as [+0], and a refusal names a condition that holds
    or is an arithmetic or range refusal.

    The double-word operations are CheckedOps.v's; the square-root enclosure
    is IntervalOps.v's; the exact identities and propagation rules are
    Moments.v's. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add Encodings
  CheckedDivision CheckedOps.
From Binary64 Require Moments IEEE64Sqrt.
Require Import Exp2 IntervalOps.
Import ListNotations.

Open Scope R_scope.

Module M := Binary64.Moments.

(** * The transcription *)

Inductive mo_error :=
  NonFiniteSample | CountOverflow | Empty | InsufficientSamples
| Arithmetic (e : co_error) | MomentRange.

Definition res (A : Type) : Type := (mo_error + A)%type.

Definition bind {A C} (x : res A) (f : A -> res C) : res C :=
  match x with inl e => inl e | inr a => f a end.

Notation "'let?' x := e 'in' f" := (bind e (fun x => f))
  (at level 200, x pattern, e at level 100, f at level 200).

Definition arith (x : CheckedOps.outcome) : res words :=
  match x with inl e => inl (Arithmetic e) | inr w => inr w end.

Record bounded := Bd { bv : words; be : f64 }.
Record estimate := Est { ev : f64; ee : f64 }.
Record moments := Mo { cnt : Z; anchor : f64; sm : bounded; sq : bounded }.

Definition mo_limit : Z := (2 ^ 53)%Z.

Definition mo_finite_up (v : f64) : res f64 :=
  let r := it_up v in
  if is_finite 53 1024 r then inr r else inl MomentRange.

Definition mo_upper_sum (a b : f64) : res f64 :=
  if co_is_zero a then inr b
  else if co_is_zero b then inr a
  else mo_finite_up (fadd a b).

Definition mo_upper_product (a b : f64) : res f64 :=
  if co_is_zero a || co_is_zero b then inr checked_zero
  else mo_finite_up (fmul a b).

(** [f64::EPSILON], and the factors 2, 2.5 and 1.5. *)
Definition mo_eps : f64 := co_pow2 (-52).
Definition mo_two : f64 := b64_of_bits (join_bits 52 11 false 0 1024).
Definition mo_two_half : f64 := b64_of_bits (join_bits 52 11 false (2 ^ 50) 1024).
Definition mo_one_half : f64 := b64_of_bits (join_bits 52 11 false (2 ^ 51) 1023).

Definition mo_local_error (z : words) (factor : f64) : res f64 :=
  let? s := mo_upper_sum (b64_abs (fst z)) (b64_abs (snd z)) in
  mo_upper_product (fmul (fmul factor mo_eps) mo_eps) s.

Definition mo_point (v : f64) : bounded := Bd (v, checked_zero) checked_zero.

Definition mo_exact_zero (b : bounded) : bool :=
  co_is_zero (fst (bv b)) && co_is_zero (be b).

Definition mo_difference (a b : f64) : res bounded :=
  if checked_float_eq a b then inr (mo_point checked_zero)
  else let? v := arith (co_sum a (fneg b)) in inr (Bd v checked_zero).

Definition mo_magnitude (b : bounded) : res f64 :=
  mo_upper_sum (b64_abs (fst (bv b))) (b64_abs (snd (bv b))).

Definition mo_add (a b : bounded) : res bounded :=
  if mo_exact_zero a then inr b
  else if mo_exact_zero b then inr a
  else
    let? v := arith (co_add (fst (bv a)) (snd (bv a)) (fst (bv b)) (snd (bv b))) in
    let? p := mo_upper_sum (be a) (be b) in
    let? l := mo_local_error v mo_two in
    let? e := mo_upper_sum p l in
    inr (Bd v e).

Definition mo_neg (b : bounded) : bounded :=
  Bd (fneg (fst (bv b)), fneg (snd (bv b))) (be b).

Definition mo_sub (a b : bounded) : res bounded := mo_add a (mo_neg b).

Definition mo_mul (a b : bounded) : res bounded :=
  if mo_exact_zero a || mo_exact_zero b then inr (mo_point checked_zero)
  else
    let? v := arith (co_mul (fst (bv a)) (snd (bv a)) (fst (bv b)) (snd (bv b))) in
    let? ma := mo_magnitude a in
    let? p1 := mo_upper_product ma (be b) in
    let? mb := mo_magnitude b in
    let? p2 := mo_upper_product mb (be a) in
    let? s := mo_upper_sum p1 p2 in
    let? p3 := mo_upper_product (be a) (be b) in
    let? p := mo_upper_sum s p3 in
    let? l := mo_local_error v mo_two_half in
    let? e := mo_upper_sum p l in
    inr (Bd v e).

Definition mo_div (a : bounded) (n : f64) : res bounded :=
  if mo_exact_zero a then inr a
  else
    let? v := arith (co_div_f64 (fst (bv a)) (snd (bv a)) n) in
    let? p := (if co_is_zero (be a) then inr checked_zero
               else mo_finite_up (fdiv (be a) n)) in
    let? l := mo_local_error v mo_one_half in
    let? e := mo_upper_sum p l in
    inr (Bd v e).

Definition mo_estimate (a : bounded) : res estimate :=
  let value := if co_is_zero (fst (bv a)) then checked_zero else fst (bv a) in
  let? e := mo_upper_sum (be a) (b64_abs (snd (bv a))) in
  inr (Est value e).

Definition mo_nonnegative (x : estimate) : estimate :=
  if flt (ev x) checked_zero then Est checked_zero (ee x) else x.

(** [count as f64]. *)
Definition mo_of_count (n : Z) : f64 :=
  binary_normalize 53 1024 eq_refl eq_refl mode_NE n 0 false.

Definition mo_new : moments :=
  Mo 0 checked_zero (mo_point checked_zero) (mo_point checked_zero).

Definition mo_next_count (a b : Z) : res Z :=
  if (a + b <=? mo_limit)%Z then inr (a + b)%Z else inl CountOverflow.

Definition mo_push (m : moments) (sample : f64) : res moments :=
  if negb (is_finite 53 1024 sample) then inl NonFiniteSample
  else
    let? count := mo_next_count (cnt m) 1 in
    if (cnt m =? 0)%Z then inr (Mo count sample (sm m) (sq m))
    else
      let? d := mo_difference sample (anchor m) in
      let? s := mo_add (sm m) d in
      let? dd := mo_mul d d in
      let? q := mo_add (sq m) dd in
      inr (Mo count (anchor m) s q).

Definition mo_merge (m o : moments) : res moments :=
  let? count := mo_next_count (cnt m) (cnt o) in
  if (cnt o =? 0)%Z then inr m
  else if (cnt m =? 0)%Z then inr o
  else
    let? shift := mo_difference (anchor o) (anchor m) in
    let n := mo_point (mo_of_count (cnt o)) in
    let? sn := mo_mul shift n in
    let? ts := mo_add (sm o) sn in
    let? c1 := mo_mul shift (sm o) in
    let? c2 := mo_mul c1 (mo_point mo_two) in
    let? q1 := mo_add (sq o) c2 in
    let? h1 := mo_mul shift shift in
    let? h2 := mo_mul h1 n in
    let? tq := mo_add q1 h2 in
    let? s := mo_add (sm m) ts in
    let? q := mo_add (sq m) tq in
    inr (Mo count (anchor m) s q).

Definition mo_mean (m : moments) : res estimate :=
  if (cnt m =? 0)%Z then inl Empty
  else
    let? a := mo_div (sm m) (mo_of_count (cnt m)) in
    let? b := mo_add a (mo_point (anchor m)) in
    mo_estimate b.

Definition mo_variance_words (m : moments) : res bounded :=
  if (cnt m <? 2)%Z then inl InsufficientSamples
  else
    let? a := mo_div (sm m) (mo_of_count (cnt m)) in
    let? b := mo_mul (sm m) a in
    let? c := mo_sub (sq m) b in
    mo_div c (mo_of_count (cnt m - 1)).

Definition mo_variance (m : moments) : res estimate :=
  let? w := mo_variance_words m in
  let? x := mo_estimate w in
  inr (mo_nonnegative x).

Definition mo_standard_error (m : moments) : res estimate :=
  let? w := mo_variance_words m in
  let? d := mo_div w (mo_of_count (cnt m)) in
  let? x := mo_estimate d in
  let s := mo_nonnegative x in
  if co_is_zero (ev s) && co_is_zero (ee s) then inr s
  else
    let? lower :=
      (if fle (ev s) (ee s) then inr checked_zero
       else inr (it_down (fsub (ev s) (ee s)))) in
    let? upper := mo_upper_sum (ev s) (ee s) in
    match it_new lower upper with
    | inl _ => inl MomentRange
    | inr i =>
        match it_sqrt i with
        | inl _ => inl MomentRange
        | inr r =>
            let value := IEEE64Sqrt.fsqrt (ev s) in
            let? e := mo_finite_up (it_max (fsub value (lo r)) (fsub (hi r) value)) in
            inr (Est value e)
        end
    end.

(** * Statements *)

Definition nonneg (x : f64) : Prop := finite x /\ 0 <= B x.

(** A stored value: a finite double word within a finite radius of [x]. *)
Definition encl (a : bounded) (x : R) : Prop :=
  finite (fst (bv a)) /\ finite (snd (bv a)) /\
  (B (fst (bv a)) = 0 -> B (snd (bv a)) = 0) /\ nonneg (be a) /\
  Rabs (B (fst (bv a)) + B (snd (bv a)) - x) <= B (be a).

(** A readout: a finite value, a zero only as [+0], within a finite
    nonnegative radius of [x]. *)
Definition estimates (r : estimate) (x : R) : Prop :=
  finite (ev r) /\ (B (ev r) = 0 -> Bsign 53 1024 (ev r) = false) /\
  nonneg (ee r) /\ Rabs (B (ev r) - x) <= B (ee r).

(** The refusals an arithmetic step can make. *)
Definition internal (e : mo_error) : Prop :=
  match e with Arithmetic _ | MomentRange => True | _ => False end.

Definition ok {A} (r : res A) (P : A -> Prop) : Prop :=
  match r with inr a => P a | inl e => internal e end.

Lemma ok_bind {A C} (r : res A) (f : A -> res C) (P : A -> Prop) (Q : C -> Prop) :
  ok r P -> (forall a, P a -> ok (f a) Q) -> ok (bind r f) Q.
Proof. destruct r; simpl; auto. Qed.

(** * Radius arithmetic *)

Lemma zero_ok : finite checked_zero /\ B checked_zero = 0.
Proof. split; reflexivity. Qed.

Lemma zero_nonneg : nonneg checked_zero.
Proof. split; [reflexivity |]. change (B checked_zero) with 0. lra. Qed.

Lemma finite_up_ok z e : rounds z e -> 0 <= e ->
  ok (mo_finite_up z) (fun r => nonneg r /\ e <= B r).
Proof.
  intros R P. unfold mo_finite_up, ok.
  destruct (is_finite 53 1024 (it_up z)) eqn:F; [| exact I].
  destruct (up_ok z e R) as [_ U]. specialize (U F).
  repeat split; auto. lra.
Qed.

Lemma upper_sum_ok a b : nonneg a -> nonneg b ->
  ok (mo_upper_sum a b) (fun r => nonneg r /\ B a + B b <= B r).
Proof.
  intros [Fa Pa] [Fb Pb]. unfold mo_upper_sum.
  destruct (co_is_zero a) eqn:Za.
  { apply is_zero_spec in Za; [| assumption]. simpl. repeat split; auto. lra. }
  destruct (co_is_zero b) eqn:Zb.
  { apply is_zero_spec in Zb; [| assumption]. simpl. repeat split; auto. lra. }
  apply finite_up_ok; [now apply fadd_rounds | lra].
Qed.

Lemma upper_product_ok a b : nonneg a -> nonneg b ->
  ok (mo_upper_product a b) (fun r => nonneg r /\ B a * B b <= B r).
Proof.
  intros [Fa Pa] [Fb Pb]. unfold mo_upper_product.
  destruct (co_is_zero a || co_is_zero b) eqn:Z.
  { simpl. split; [apply zero_nonneg |]. change (B checked_zero) with 0.
    apply orb_true_iff in Z as [Z|Z]; apply is_zero_spec in Z; try assumption;
      rewrite Z; lra. }
  apply finite_up_ok; [now apply fmul_rounds | now apply Rmult_le_pos].
Qed.

Lemma abs_nonneg x : finite x -> nonneg (b64_abs x) /\ B (b64_abs x) = Rabs (B x).
Proof.
  intro F. assert (V : B (b64_abs x) = Rabs (B x)) by (unfold b64_abs; apply B2R_Babs).
  repeat split; [unfold b64_abs; now rewrite is_finite_Babs | rewrite V; apply Rabs_pos | exact V].
Qed.

Lemma abs_sum_ok h l : finite h -> finite l ->
  ok (mo_upper_sum (b64_abs h) (b64_abs l))
     (fun r => nonneg r /\ Rabs (B h) + Rabs (B l) <= B r).
Proof.
  intros Fh Fl. destruct (abs_nonneg h Fh) as [Nh Vh], (abs_nonneg l Fl) as [Nl Vl].
  rewrite <- Vh, <- Vl. now apply upper_sum_ok.
Qed.

Lemma fmul_exact x y n e : finite x -> finite y -> B x * B y = IZR n * bpow radix2 e ->
  (0 <= n < 2 ^ 53)%Z -> (-1074 <= e <= 900)%Z ->
  finite (fmul x y) /\ B (fmul x y) = B x * B y.
Proof.
  intros Fx Fy P Hn He.
  assert (Fm : fmtF (B x * B y)) by (rewrite P; apply bnd_fmt; lia).
  assert (R : rndF (B x * B y) = B x * B y)
    by (apply round_generic; auto with typeclass_instances).
  destruct (fmul_rounds x y Fx Fy) as [(F & V & _) | [(_ & H) | (_ & H)]].
  - split; [exact F | now rewrite V].
  - exfalso. rewrite R, P in H.
    assert (IZR n * bpow radix2 e < bpow radix2 1024); [| lra].
    apply (bnd_lt n e); [lia | | lia].
    apply Z.lt_le_trans with (2 ^ 53)%Z; [lia | apply Z.pow_le_mono_r; lia].
  - exfalso. rewrite R in H.
    assert (0 <= B x * B y).
    { rewrite P. apply Rmult_le_pos; [apply IZR_le; lia | apply bpow_ge_0]. }
    pose proof (bpow_gt_0 radix2 1024). lra.
Qed.

(** [factor * EPSILON * EPSILON] is exact for the three factors. *)
Lemma factor_ok factor n : finite factor -> B factor = IZR n * /2 -> (0 <= n < 2 ^ 53)%Z ->
  finite (fmul (fmul factor mo_eps) mo_eps) /\
  B (fmul (fmul factor mo_eps) mo_eps) = IZR n * bpow radix2 (-105).
Proof.
  intros F V Hn. destruct (pow2_ok (-52) ltac:(lia)) as [Fe Ve].
  fold mo_eps in Fe, Ve.
  assert (P1 : B factor * B mo_eps = IZR n * bpow radix2 (-53)).
  { rewrite V, Ve. change (-53)%Z with (-1 + -52)%Z. rewrite bpow_plus.
    change (bpow radix2 (-1)) with (/2). ring. }
  destruct (fmul_exact factor mo_eps n (-53) F Fe P1 Hn ltac:(lia)) as [F1 V1].
  assert (P2 : B (fmul factor mo_eps) * B mo_eps = IZR n * bpow radix2 (-105)).
  { rewrite V1, P1, Ve, Rmult_assoc, <- bpow_plus. reflexivity. }
  destruct (fmul_exact _ mo_eps n (-105) F1 Fe P2 Hn ltac:(lia)) as [F2 V2].
  split; [exact F2 | now rewrite V2].
Qed.

Lemma two_value : finite mo_two /\ B mo_two = IZR 4 * /2.
Proof.
  destruct (join_val 0 1024 ltac:(lia) ltac:(lia)) as [F V]. split; [exact F |].
  unfold mo_two. rewrite V. change (bpow radix2 (1024 - 1075)) with (/ IZR (2 ^ 51)).
  change (0 + 2 ^ 52)%Z with 4503599627370496%Z.
  change (2 ^ 51)%Z with 2251799813685248%Z. lra.
Qed.

Lemma two_half_value : finite mo_two_half /\ B mo_two_half = IZR 5 * /2.
Proof.
  destruct (join_val (2 ^ 50) 1024 ltac:(lia) ltac:(lia)) as [F V]. split; [exact F |].
  unfold mo_two_half. rewrite V. change (bpow radix2 (1024 - 1075)) with (/ IZR (2 ^ 51)).
  change (2 ^ 50 + 2 ^ 52)%Z with 5629499534213120%Z.
  change (2 ^ 51)%Z with 2251799813685248%Z. lra.
Qed.

Lemma one_half_value : finite mo_one_half /\ B mo_one_half = IZR 3 * /2.
Proof.
  destruct (join_val (2 ^ 51) 1023 ltac:(lia) ltac:(lia)) as [F V]. split; [exact F |].
  unfold mo_one_half. rewrite V. change (bpow radix2 (1023 - 1075)) with (/ IZR (2 ^ 52)).
  change (2 ^ 51 + 2 ^ 52)%Z with 6755399441055744%Z.
  change (2 ^ 52)%Z with 4503599627370496%Z. lra.
Qed.

Lemma u_square : u ^ 2 = bpow radix2 (-106).
Proof.
  unfold u. change (-106)%Z with (-53 + -53)%Z. rewrite bpow_plus. ring.
Qed.

(** The local radius covers the operation's error, from its relative bound. *)
Lemma local_ok factor n kappa exact z :
  finite factor -> B factor = IZR n * /2 -> (0 <= n < 2 ^ 53)%Z ->
  0 <= kappa <= /2 -> kappa <= IZR n * u ^ 2 ->
  good kappa exact z ->
  ok (mo_local_error z factor)
     (fun r => nonneg r /\ Rabs (B (fst z) + B (snd z) - exact) <= B r).
Proof.
  intros F V Hn K Kn ((Fh & Fl & _) & Err). unfold mo_local_error.
  eapply ok_bind; [now apply abs_sum_ok |]. intros s [Ns Hs].
  destruct (factor_ok factor n F V Hn) as [Fc Vc].
  assert (Nc : nonneg (fmul (fmul factor mo_eps) mo_eps)).
  { split; [exact Fc |]. rewrite Vc. apply Rmult_le_pos; [apply IZR_le; lia | apply bpow_ge_0]. }
  pose proof (upper_product_ok _ s Nc Ns) as P.
  destruct (mo_upper_product _ s) as [e|r]; [exact P |]. destruct P as [Nr Hr].
  split; [exact Nr |].
  pose proof (M.relative_error_from_result exact (B (fst z) + B (snd z)) kappa K Err) as R.
  apply Rle_trans with (1 := R). apply Rle_trans with (2 := Hr). rewrite Vc.
  assert (Two : 2 * (IZR n * u ^ 2) = IZR n * bpow radix2 (-105)).
  { rewrite u_square. change (-105)%Z with (1 + -106)%Z. rewrite bpow_plus.
    change (bpow radix2 1) with 2. ring. }
  apply Rmult_le_compat.
  - lra.
  - apply Rabs_pos.
  - rewrite <- Two. lra.
  - apply Rle_trans with (2 := Hs). apply Rabs_triang.
Qed.

(** * Stored values *)

Lemma point_encl v : finite v -> encl (mo_point v) (B v).
Proof.
  intro F. unfold encl, mo_point. cbn [bv be fst snd].
  repeat split; auto; try (change (B checked_zero) with 0; lra).
  change (B checked_zero) with 0. replace (B v + 0 - B v) with 0 by ring.
  rewrite Rabs_R0. lra.
Qed.

Lemma point_zero : encl (mo_point checked_zero) 0.
Proof. exact (point_encl checked_zero eq_refl). Qed.

Lemma exact_zero_value a x : encl a x -> mo_exact_zero a = true -> x = 0.
Proof.
  intros (Fh & Fl & Z & [Fe Pe] & Err) E. apply andb_true_iff in E as [Eh Ee].
  apply is_zero_spec in Eh, Ee; try assumption.
  rewrite (Z Eh), Eh, Ee in Err. replace (0 + 0 - x) with (- x) in Err by ring.
  rewrite Rabs_Ropp in Err. pose proof (Rabs_pos x).
  destruct (Req_dec x 0) as [Q|Q]; [exact Q |]. pose proof (Rabs_pos_lt x Q). lra.
Qed.

Lemma difference_ok a b : finite a -> finite b ->
  ok (mo_difference a b) (fun d => encl d (B a - B b)).
Proof.
  intros Fa Fb. unfold mo_difference. destruct (checked_float_eq a b) eqn:E.
  { apply eq_spec in E; try assumption. simpl. rewrite E.
    replace (B b - B b) with 0 by ring. apply point_zero. }
  destruct (fneg_ok b Fb) as [Fn Vn].
  pose proof (co_sum_ok a (fneg b)) as S.
  destruct (co_sum a (fneg b)) as [e|v]; simpl; [exact I |].
  destruct S as (_ & _ & _ & _ & D & _ & Ex).
  pose proof (lead_zero _ _ D) as Z. destruct D as (Fh & Fl & _).
  unfold encl. cbn [bv be]. repeat split; auto; try (change (B checked_zero) with 0; lra).
  change (B checked_zero) with 0. rewrite Ex, Vn.
  replace (B a + - B b - (B a - B b)) with 0 by ring. rewrite Rabs_R0. lra.
Qed.

Lemma kappa_add : 0 <= 3 * u ^ 2 / (1 - 4 * u) <= /2 /\
  3 * u ^ 2 / (1 - 4 * u) <= IZR 4 * u ^ 2.
Proof.
  assert (U : 0 < u <= /16).
  { split; [apply bpow_gt_0 |]. change (/16) with (bpow radix2 (-4)). apply bpow_le. lia. }
  assert (D : 0 < 1 - 4 * u) by lra.
  assert (Q : 3 * u ^ 2 / (1 - 4 * u) <= 4 * u ^ 2).
  { apply Rmult_le_reg_r with (1 := D). unfold Rdiv.
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. nra. }
  split; [split |].
  - apply Rmult_le_pos; [nra | left; now apply Rinv_0_lt_compat].
  - apply Rle_trans with (1 := Q). nra.
  - exact Q.
Qed.

Lemma kappa_small n : 0 <= n <= 5 -> 0 <= n * u ^ 2 <= /2.
Proof.
  intro N. assert (U : 0 < u <= /16).
  { split; [apply bpow_gt_0 |]. change (/16) with (bpow radix2 (-4)). apply bpow_le. lia. }
  assert (u ^ 2 <= /256) by nra. assert (0 <= u ^ 2) by nra. split; nra.
Qed.

Lemma add_ok a b x y : encl a x -> encl b y ->
  ok (mo_add a b) (fun c => encl c (x + y)).
Proof.
  intros A C. unfold mo_add.
  destruct (mo_exact_zero a) eqn:Za.
  { rewrite (exact_zero_value a x A Za), Rplus_0_l. exact C. }
  destruct (mo_exact_zero b) eqn:Zb.
  { rewrite (exact_zero_value b y C Zb), Rplus_0_r. exact A. }
  destruct A as (Fah & Fal & _ & Na & Ea). destruct C as (Fbh & Fbl & _ & Nb & Eb).
  pose proof (co_add_ok (fst (bv a)) (snd (bv a)) (fst (bv b)) (snd (bv b))) as Op.
  destruct (co_add _ _ _ _) as [e|v]; cbn [arith bind]; [exact I |].
  destruct Op as (_ & _ & _ & _ & G).
  eapply ok_bind; [now apply upper_sum_ok |]. intros p [Np Hp].
  destruct two_value as [Ft Vt]. destruct kappa_add as [K Kn].
  eapply ok_bind; [exact (local_ok mo_two 4 _ _ v Ft Vt ltac:(lia) K Kn G) |].
  intros l [Nl Hl].
  eapply ok_bind; [now apply upper_sum_ok |]. intros e [Ne He].
  destruct G as [D _]. pose proof (lead_zero _ _ D) as Zv. destruct D as (Fvh & Fvl & _).
  unfold ok, encl. cbn [bv be].
  repeat split; try assumption; try apply Ne.
  apply Rle_trans with (2 := He). apply Rle_trans with (B p + B l); [| lra].
  apply M.local_error_composition
    with (B (fst (bv a)) + B (snd (bv a)) + (B (fst (bv b)) + B (snd (bv b)))).
  - apply Rle_trans with (2 := Hp). now apply M.add_radius.
  - exact Hl.
Qed.

Lemma neg_encl a x : encl a x -> encl (mo_neg a) (- x).
Proof.
  intros (Fh & Fl & Z & Ne & E). unfold encl, mo_neg. cbn [bv be fst snd].
  destruct (fneg_ok _ Fh) as [Gh Vh], (fneg_ok _ Fl) as [Gl Vl].
  repeat split; auto; try apply Ne.
  - rewrite Vh, Vl. intro H. rewrite Z by lra. ring.
  - rewrite Vh, Vl. match goal with |- Rabs ?t <= _ =>
      replace t with (- (B (fst (bv a)) + B (snd (bv a)) - x)) by ring end.
    now rewrite Rabs_Ropp.
Qed.

Lemma sub_ok a b x y : encl a x -> encl b y ->
  ok (mo_sub a b) (fun c => encl c (x - y)).
Proof. intros A C. apply add_ok; [exact A | now apply neg_encl]. Qed.

Lemma mul_ok a b x y : encl a x -> encl b y ->
  ok (mo_mul a b) (fun c => encl c (x * y)).
Proof.
  intros A C. unfold mo_mul.
  destruct (mo_exact_zero a || mo_exact_zero b) eqn:Z.
  { apply orb_true_iff in Z as [Z|Z].
    - rewrite (exact_zero_value a x A Z), Rmult_0_l. exact point_zero.
    - rewrite (exact_zero_value b y C Z), Rmult_0_r. exact point_zero. }
  destruct A as (Fah & Fal & _ & Na & Ea). destruct C as (Fbh & Fbl & _ & Nb & Eb).
  pose proof (co_mul_ok (fst (bv a)) (snd (bv a)) (fst (bv b)) (snd (bv b))) as Op.
  destruct (co_mul _ _ _ _) as [e|v]; cbn [arith bind]; [exact I |].
  destruct Op as (_ & _ & _ & _ & _ & _ & _ & G).
  eapply ok_bind; [exact (abs_sum_ok _ _ Fah Fal) |]. intros ma [Nma Hma].
  eapply ok_bind; [exact (upper_product_ok _ _ Nma Nb) |]. intros p1 [N1 H1].
  eapply ok_bind; [exact (abs_sum_ok _ _ Fbh Fbl) |]. intros mb [Nmb Hmb].
  eapply ok_bind; [exact (upper_product_ok _ _ Nmb Na) |]. intros p2 [N2 H2].
  eapply ok_bind; [exact (upper_sum_ok _ _ N1 N2) |]. intros s [Ns Hs].
  eapply ok_bind; [exact (upper_product_ok _ _ Na Nb) |]. intros p3 [N3 H3].
  eapply ok_bind; [exact (upper_sum_ok _ _ Ns N3) |]. intros p [Np Hp].
  destruct two_half_value as [Ft Vt].
  assert (K : 0 <= IZR 5 * u ^ 2 <= /2) by (apply kappa_small; lra).
  eapply ok_bind; [exact (local_ok mo_two_half 5 _ _ v Ft Vt ltac:(lia) K (Rle_refl _) G) |].
  intros l [Nl Hl].
  eapply ok_bind; [now apply upper_sum_ok |]. intros e [Ne He].
  destruct G as [D _]. pose proof (lead_zero _ _ D) as Zv. destruct D as (Fvh & Fvl & _).
  unfold ok, encl. cbn [bv be].
  repeat split; try assumption; try apply Ne.
  apply Rle_trans with (2 := He). apply Rle_trans with (B p + B l); [| lra].
  apply M.local_error_composition
    with ((B (fst (bv a)) + B (snd (bv a))) * (B (fst (bv b)) + B (snd (bv b)))); [| exact Hl].
  pose proof (M.mul_radius _ _ _ _ _ _ Ea Eb) as R. apply Rle_trans with (1 := R).
  set (ca := B (fst (bv a)) + B (snd (bv a))) in *.
  set (cb := B (fst (bv b)) + B (snd (bv b))) in *.
  assert (Ca : Rabs ca <= B ma) by (apply Rle_trans with (2 := Hma); apply Rabs_triang).
  assert (Cb : Rabs cb <= B mb) by (apply Rle_trans with (2 := Hmb); apply Rabs_triang).
  assert (Rabs ca * B (be b) <= B ma * B (be b)) by (apply Rmult_le_compat_r; [apply Nb | exact Ca]).
  assert (Rabs cb * B (be a) <= B mb * B (be a)) by (apply Rmult_le_compat_r; [apply Na | exact Cb]).
  lra.
Qed.

Lemma div_ok a x n : encl a x -> finite n -> 0 < B n ->
  ok (mo_div a n) (fun c => encl c (x / B n)).
Proof.
  intros A Fn Pn. unfold mo_div. destruct (mo_exact_zero a) eqn:Z.
  { pose proof (exact_zero_value a x A Z) as X. unfold ok.
    replace (x / B n) with x by (rewrite X; unfold Rdiv; ring). exact A. }
  destruct A as (Fah & Fal & _ & Na & Ea).
  pose proof (co_div_f64_ok (fst (bv a)) (snd (bv a)) n) as Op.
  destruct (co_div_f64 _ _ _) as [e|v]; cbn [arith bind]; [exact I |].
  destruct Op as (_ & _ & _ & _ & _ & G).
  apply ok_bind with (P := fun p => nonneg p /\ B (be a) / B n <= B p).
  { destruct (co_is_zero (be a)) eqn:Ze.
    - apply is_zero_spec in Ze; [| apply Na]. simpl. split; [apply zero_nonneg |].
      rewrite Ze. change (B checked_zero) with 0. unfold Rdiv. lra.
    - apply finite_up_ok; [apply fdiv_rounds; [apply Na | lra] |].
      apply Rmult_le_pos; [apply Na | left; now apply Rinv_0_lt_compat]. }
  intros p [Np Hp]. destruct one_half_value as [Ft Vt].
  assert (K : 0 <= IZR 3 * u ^ 2 <= /2) by (apply kappa_small; lra).
  eapply ok_bind; [exact (local_ok mo_one_half 3 _ _ v Ft Vt ltac:(lia) K (Rle_refl _) G) |].
  intros l [Nl Hl].
  eapply ok_bind; [now apply upper_sum_ok |]. intros e [Ne He].
  destruct G as [D _]. pose proof (lead_zero _ _ D) as Zv. destruct D as (Fvh & Fvl & _).
  unfold ok, encl. cbn [bv be].
  repeat split; try assumption; try apply Ne.
  apply Rle_trans with (2 := He). apply Rle_trans with (B p + B l); [| lra].
  apply M.local_error_composition
    with ((B (fst (bv a)) + B (snd (bv a))) / B n); [| exact Hl].
  apply Rle_trans with (2 := Hp). now apply M.div_radius.
Qed.

Lemma estimate_ok a x : encl a x -> ok (mo_estimate a) (fun r => estimates r x).
Proof.
  intros (Fh & Fl & Zv & Na & E). unfold mo_estimate.
  destruct (abs_nonneg _ Fl) as [Nl Vl].
  eapply ok_bind; [exact (upper_sum_ok _ _ Na Nl) |]. intros e [Ne He].
  unfold ok, estimates. cbn [ev ee]. rewrite Vl in He.
  assert (V : finite (if co_is_zero (fst (bv a)) then checked_zero else fst (bv a)) /\
              B (if co_is_zero (fst (bv a)) then checked_zero else fst (bv a)) = B (fst (bv a)) /\
              (B (fst (bv a)) = 0 ->
               Bsign 53 1024 (if co_is_zero (fst (bv a)) then checked_zero else fst (bv a)) = false)).
  { destruct (co_is_zero (fst (bv a))) eqn:Z.
    - apply is_zero_spec in Z; [| exact Fh]. repeat split; auto.
    - apply is_zero_false in Z; [| exact Fh]. repeat split; auto. intro; contradiction. }
  destruct V as (Fv & Vv & Sv). split; [exact Fv |]. split.
  { intro H. apply Sv. now rewrite <- Vv. }
  split; [exact Ne |].
  match goal with |- Rabs (?t - x) <= _ =>
    replace t with (B (fst (bv a))) by (symmetry; exact Vv) end.
  replace (B (fst (bv a)) - x) with
    ((B (fst (bv a)) + B (snd (bv a)) - x) + - B (snd (bv a))) by ring.
  eapply Rle_trans; [apply Rabs_triang |]. rewrite Rabs_Ropp. lra.
Qed.

(** * Counts *)

Lemma of_count_ok n : (0 <= n <= mo_limit)%Z ->
  finite (mo_of_count n) /\ B (mo_of_count n) = IZR n.
Proof.
  unfold mo_limit. intro N.
  assert (Fm : fmtF (IZR n)).
  { destruct (Z.eq_dec n (2 ^ 53)) as [-> | Ne].
    - change (IZR (2 ^ 53)) with (bpow radix2 53). apply generic_format_bpow.
      unfold FLT_exp, emin, prec. lia.
    - replace (IZR n) with (IZR n * bpow radix2 0) by (simpl; ring).
      apply bnd_fmt; lia. }
  pose proof (binary_normalize_correct 53 1024 eq_refl eq_refl mode_NE n 0 false) as C.
  assert (V : F2R (Float radix2 n 0) = IZR n) by (unfold F2R; simpl; ring).
  rewrite V in C.
  assert (R : round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (IZR n) = IZR n)
    by (apply round_generic; auto with typeclass_instances; exact Fm).
  rewrite R in C.
  assert (T : Rabs (IZR n) < bpow radix2 1024).
  { rewrite Rabs_pos_eq by (apply IZR_le; lia).
    apply Rle_lt_trans with (bpow radix2 53).
    - change (bpow radix2 53) with (IZR (2 ^ 53)). apply IZR_le. lia.
    - apply bpow_lt. lia. }
  rewrite Rlt_bool_true in C by exact T. unfold mo_of_count. tauto.
Qed.

(** * Accumulators *)

(** [m] was built from the samples [xs]. *)
Definition holds_samples (m : moments) (xs : list R) : Prop :=
  cnt m = Z.of_nat (length xs) /\ (cnt m <= mo_limit)%Z /\ finite (anchor m) /\
  encl (sm m) (M.centered_sum (B (anchor m)) xs) /\
  encl (sq m) (M.centered_squares (B (anchor m)) xs).

Theorem mo_new_ok : holds_samples mo_new [].
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _))));
    try reflexivity; try discriminate; apply point_zero.
Qed.

Lemma count_zero m xs : holds_samples m xs -> cnt m = 0%Z -> xs = [].
Proof. intros (C & _) Z. destruct xs; [reflexivity | simpl in C; lia]. Qed.

Theorem mo_push_ok m xs s : holds_samples m xs ->
  match mo_push m s with
  | inr m' => finite s /\ holds_samples m' (xs ++ [B s])
  | inl NonFiniteSample => ~ finite s
  | inl CountOverflow => (mo_limit < cnt m + 1)%Z
  | inl e => internal e
  end.
Proof.
  intro H. pose proof H as (C & L & Fa & Es & Eq). unfold mo_push.
  destruct (is_finite 53 1024 s) eqn:Fs; cbn [negb]; [| discriminate].
  unfold mo_next_count. destruct (Z.leb_spec (cnt m + 1) mo_limit) as [Le|Gt];
    cbn [bind]; [| exact Gt].
  assert (Len : (cnt m + 1)%Z = Z.of_nat (length (xs ++ [B s]))).
  { rewrite app_length, Nat2Z.inj_add, <- C. reflexivity. }
  destruct (Z.eqb_spec (cnt m) 0) as [Z0|NZ].
  - pose proof (count_zero m xs H Z0) as ->. split; [reflexivity |].
    cbn [app M.centered_sum M.centered_squares] in Es, Eq |- *.
    unfold holds_samples. cbn [cnt anchor sm sq app M.centered_sum M.centered_squares].
    refine (conj _ (conj _ (conj _ (conj _ _)))); auto.
    + replace (B s - B s + 0) with 0 by ring. exact Es.
    + replace ((B s - B s) * (B s - B s) + 0) with 0 by ring. exact Eq.
  - assert (T : ok (let? d := mo_difference s (anchor m) in
                    let? s0 := mo_add (sm m) d in
                    let? dd := mo_mul d d in
                    let? q := mo_add (sq m) dd in
                    inr (Mo (cnt m + 1) (anchor m) s0 q))
                   (fun m' => holds_samples m' (xs ++ [B s]))).
    { eapply ok_bind; [exact (difference_ok s (anchor m) Fs Fa) |]. intros d Hd.
      eapply ok_bind; [exact (add_ok _ _ _ _ Es Hd) |]. intros s0 Hs0.
      eapply ok_bind; [exact (mul_ok _ _ _ _ Hd Hd) |]. intros dd Hdd.
      eapply ok_bind; [exact (add_ok _ _ _ _ Eq Hdd) |]. intros q Hq.
      unfold ok, holds_samples. cbn [cnt anchor sm sq].
      refine (conj _ (conj _ (conj _ (conj _ _)))); auto.
      - rewrite M.centered_sum_append. cbn [M.centered_sum]. rewrite Rplus_0_r. exact Hs0.
      - rewrite M.centered_squares_append. cbn [M.centered_squares]. rewrite Rplus_0_r. exact Hq. }
    unfold ok in T. destruct (bind (mo_difference s (anchor m)) _) as [e|m'].
    + destruct e; try contradiction; exact I.
    + split; [reflexivity | exact T].
Qed.

Theorem mo_merge_ok m o xs ys : holds_samples m xs -> holds_samples o ys ->
  match mo_merge m o with
  | inr m' => holds_samples m' (xs ++ ys)
  | inl CountOverflow => (mo_limit < cnt m + cnt o)%Z
  | inl e => internal e
  end.
Proof.
  intros Hm Ho. pose proof Hm as (Cm & Lm & Fm & Sm & Qm).
  pose proof Ho as (Co & Lo & Fo & So & Qo). unfold mo_merge, mo_next_count.
  destruct (Z.leb_spec (cnt m + cnt o) mo_limit) as [Le|Gt]; cbn [bind]; [| exact Gt].
  destruct (Z.eqb_spec (cnt o) 0) as [Z0|NZo].
  { rewrite (count_zero o ys Ho Z0), app_nil_r. exact Hm. }
  destruct (Z.eqb_spec (cnt m) 0) as [Z0|NZm].
  { rewrite (count_zero m xs Hm Z0). exact Ho. }
  assert (T : forall r, r = (let? shift := mo_difference (anchor o) (anchor m) in
        let n := mo_point (mo_of_count (cnt o)) in
        let? sn := mo_mul shift n in
        let? ts := mo_add (sm o) sn in
        let? c1 := mo_mul shift (sm o) in
        let? c2 := mo_mul c1 (mo_point mo_two) in
        let? q1 := mo_add (sq o) c2 in
        let? h1 := mo_mul shift shift in
        let? h2 := mo_mul h1 n in
        let? tq := mo_add q1 h2 in
        let? s := mo_add (sm m) ts in
        let? q := mo_add (sq m) tq in
        inr (Mo (cnt m + cnt o) (anchor m) s q)) ->
      ok r (fun m' => holds_samples m' (xs ++ ys))).
  { intros r ->.
    destruct (of_count_ok (cnt o) ltac:(lia)) as [Fn Vn].
    assert (Hn : encl (mo_point (mo_of_count (cnt o))) (INR (length ys))).
    { rewrite INR_IZR_INZ, <- Co, <- Vn. apply point_encl, Fn. }
    destruct two_value as [Ft Vt]. pose proof (point_encl _ Ft) as H2.
    replace (B mo_two) with 2 in H2 by (rewrite Vt; lra).
    eapply ok_bind; [exact (difference_ok _ _ Fo Fm) |]. intros d Hd. cbv zeta.
    eapply ok_bind; [exact (mul_ok _ _ _ _ Hd Hn) |]. intros sn Hsn.
    eapply ok_bind; [exact (add_ok _ _ _ _ So Hsn) |]. intros ts Hts.
    eapply ok_bind; [exact (mul_ok _ _ _ _ Hd So) |]. intros c1 Hc1.
    eapply ok_bind; [exact (mul_ok _ _ _ _ Hc1 H2) |]. intros c2 Hc2.
    eapply ok_bind; [exact (add_ok _ _ _ _ Qo Hc2) |]. intros q1 Hq1.
    eapply ok_bind; [exact (mul_ok _ _ _ _ Hd Hd) |]. intros h1 Hh1.
    eapply ok_bind; [exact (mul_ok _ _ _ _ Hh1 Hn) |]. intros h2 Hh2.
    eapply ok_bind; [exact (add_ok _ _ _ _ Hq1 Hh2) |]. intros tq Htq.
    eapply ok_bind; [exact (add_ok _ _ _ _ Sm Hts) |]. intros s Hs.
    eapply ok_bind; [exact (add_ok _ _ _ _ Qm Htq) |]. intros q Hq.
    unfold ok, holds_samples. cbn [cnt anchor sm sq]. refine (conj _ (conj _ (conj _ (conj _ _)))); auto.
    - rewrite app_length, Nat2Z.inj_add, <- Cm, <- Co. reflexivity.
    - rewrite M.centered_sum_append, (M.centered_sum_shift ys (B (anchor m)) (B (anchor o))).
      replace (INR (length ys) * (B (anchor o) - B (anchor m)))
        with ((B (anchor o) - B (anchor m)) * INR (length ys)) by ring.
      exact Hs.
    - rewrite M.centered_squares_append,
        (M.centered_squares_shift ys (B (anchor m)) (B (anchor o))).
      cbv beta in Hq. match type of Hq with encl _ ?t =>
        match goal with |- encl _ ?g => replace g with t by ring end end.
      exact Hq. }
  specialize (T _ eq_refl). unfold ok in T.
  destruct (bind (mo_difference (anchor o) (anchor m)) _) as [e|m'].
  - destruct e; try contradiction; exact I.
  - exact T.
Qed.

(** * Statistics *)

Definition size (xs : list R) : R := INR (length xs).
Definition mean_of (xs : list R) : R := M.centered_sum 0 xs / size xs.
(** [sum((x - mean)^2) / (n - 1)]. *)
Definition variance_of (xs : list R) : R :=
  M.centered_squares (mean_of xs) xs / (size xs - 1).
Definition standard_error_of (xs : list R) : R := sqrt (variance_of xs / size xs).

Lemma size_count m xs : holds_samples m xs -> IZR (cnt m) = size xs.
Proof. intros (C & _). unfold size. now rewrite C, <- INR_IZR_INZ. Qed.

Lemma count_float m xs : holds_samples m xs -> (0 < cnt m)%Z ->
  finite (mo_of_count (cnt m)) /\ B (mo_of_count (cnt m)) = size xs /\ 0 < size xs.
Proof.
  intros H P. pose proof H as (_ & L & _).
  destruct (of_count_ok (cnt m) ltac:(lia)) as [F V].
  rewrite (size_count m xs H) in V. repeat split; auto.
  rewrite <- (size_count m xs H). now apply IZR_lt.
Qed.

Theorem mo_mean_ok m xs : holds_samples m xs ->
  match mo_mean m with
  | inr r => xs <> [] /\ estimates r (mean_of xs)
  | inl Empty => xs = []
  | inl e => internal e
  end.
Proof.
  intro H. pose proof H as (C & L & Fa & Es & _). unfold mo_mean.
  destruct (Z.eqb_spec (cnt m) 0) as [Z0|NZ]; [exact (count_zero m xs H Z0) |].
  destruct (count_float m xs H ltac:(lia)) as (Fn & Vn & Pn).
  assert (T : ok (let? a := mo_div (sm m) (mo_of_count (cnt m)) in
                  let? b := mo_add a (mo_point (anchor m)) in mo_estimate b)
                 (fun r => estimates r (mean_of xs))).
  { assert (Pb : 0 < B (mo_of_count (cnt m))) by (rewrite Vn; exact Pn).
    eapply ok_bind; [exact (div_ok _ _ _ Es Fn Pb) |]. intros a Ha.
    eapply ok_bind; [exact (add_ok _ _ _ _ Ha (point_encl _ Fa)) |]. intros b Hb.
    apply estimate_ok. rewrite Vn in Hb.
    unfold mean_of, size. rewrite <- (M.anchored_mean xs (B (anchor m))).
    - rewrite Rplus_comm. exact Hb.
    - fold (size xs). lra. }
  unfold ok in T. destruct (bind (mo_div _ _) _) as [e|r].
  - destruct e; try contradiction; exact I.
  - split; [| exact T]. intro X. rewrite X in C. simpl in C. contradiction.
Qed.

Lemma variance_words_ok m xs : holds_samples m xs -> (2 <= cnt m)%Z ->
  ok (mo_variance_words m) (fun w => encl w (variance_of xs)) /\ 0 <= variance_of xs.
Proof.
  intros H P. pose proof H as (C & L & Fa & Es & Eq).
  destruct (count_float m xs H ltac:(lia)) as (Fn & Vn & Pn).
  assert (Two : 2 <= size xs) by (rewrite <- (size_count m xs H); now apply IZR_le).
  assert (Id : M.centered_squares (mean_of xs) xs =
    M.centered_squares (B (anchor m)) xs -
    M.centered_sum (B (anchor m)) xs *
      (M.centered_sum (B (anchor m)) xs / size xs)).
  { unfold mean_of, size. rewrite <- (M.anchored_mean xs (B (anchor m)))
      by (fold (size xs); lra).
    rewrite M.centered_second_moment by (fold (size xs); lra). unfold Rdiv. ring. }
  split.
  - unfold mo_variance_words. destruct (Z.ltb_spec (cnt m) 2) as [Lt|_]; [lia |].
    assert (Pb : 0 < B (mo_of_count (cnt m))) by (rewrite Vn; exact Pn).
    destruct (of_count_ok (cnt m - 1) ltac:(lia)) as [Fn1 Vn1].
    rewrite minus_IZR, (size_count m xs H) in Vn1.
    assert (Pb1 : 0 < B (mo_of_count (cnt m - 1))) by (rewrite Vn1; lra).
    eapply ok_bind; [exact (div_ok _ _ _ Es Fn Pb) |]. intros a Ha.
    eapply ok_bind; [exact (mul_ok _ _ _ _ Es Ha) |]. intros b Hb.
    eapply ok_bind; [exact (sub_ok _ _ _ _ Eq Hb) |]. intros c Hc.
    pose proof (div_ok _ _ _ Hc Fn1 Pb1) as D. rewrite Vn1, Vn in D.
    unfold variance_of. rewrite Id. exact D.
  - unfold variance_of. apply Rmult_le_pos.
    + apply M.centered_squares_nonnegative.
    + left. apply Rinv_0_lt_compat. lra.
Qed.

Lemma nonnegative_ok r x : estimates r x -> 0 <= x ->
  estimates (mo_nonnegative r) x /\ 0 <= B (ev (mo_nonnegative r)).
Proof.
  intros (F & S & Ne & E) X. unfold mo_nonnegative.
  destruct (flt (ev r) checked_zero) eqn:Lt.
  - apply flt_true in Lt; [| exact F | reflexivity]. change (B checked_zero) with 0 in Lt.
    cbn [ev ee]. change (B checked_zero) with 0. split; [| lra].
    split; [reflexivity |]. split; [reflexivity |]. split; [exact Ne |].
    cbn [ev ee]. change (B checked_zero) with 0.
    pose proof (M.project_nonnegative _ _ _ X E) as Q.
    rewrite Rmax_left in Q by lra. exact Q.
  - apply flt_false in Lt; [| exact F | reflexivity]. change (B checked_zero) with 0 in Lt.
    split; [exact (conj F (conj S (conj Ne E))) | exact Lt].
Qed.

Theorem mo_variance_ok m xs : holds_samples m xs ->
  match mo_variance m with
  | inr r => (2 <= length xs)%nat /\ estimates r (variance_of xs) /\ 0 <= B (ev r)
  | inl InsufficientSamples => (length xs < 2)%nat
  | inl e => internal e
  end.
Proof.
  intro H. pose proof H as (C & _). unfold mo_variance.
  destruct (Z.ltb_spec (cnt m) 2) as [Lt|Ge].
  { unfold mo_variance_words. destruct (Z.ltb_spec (cnt m) 2) as [_|?]; [| lia].
    cbn [bind]. lia. }
  destruct (variance_words_ok m xs H Ge) as [W P].
  assert (T : ok (let? w := mo_variance_words m in
                  let? x := mo_estimate w in inr (mo_nonnegative x))
                 (fun r => estimates r (variance_of xs) /\ 0 <= B (ev r))).
  { eapply ok_bind; [exact W |]. intros w Hw.
    eapply ok_bind; [exact (estimate_ok _ _ Hw) |]. intros x Hx.
    exact (nonnegative_ok _ _ Hx P). }
  unfold ok in T. destruct (bind (mo_variance_words m) _) as [e|r].
  - destruct e; try contradiction; exact I.
  - split; [lia | exact T].
Qed.

(** A rounded difference of nonnegative finite numbers is finite. *)
Lemma difference_finite x y : nonneg x -> nonneg y -> rounds (fsub x y) (B x - B y) ->
  finite (fsub x y) /\ B (fsub x y) = rndF (B x - B y).
Proof.
  intros [Fx Px] [Fy Py] R.
  assert (Bd : Rabs (rndF (B x - B y)) <= Rmax (B x) (B y)).
  { apply abs_round_le_generic; auto with typeclass_instances.
    - unfold Rmax. destruct (Rle_dec (B x) (B y)); apply B_fmt.
    - unfold Rmax. destruct (Rle_dec (B x) (B y)); apply Rabs_le; lra. }
  assert (T : Rmax (B x) (B y) < bpow radix2 1024).
  { apply Rmax_lub_lt; (eapply Rle_lt_trans; [apply RRle_abs | apply abs_B2R_lt_emax]). }
  destruct R as [(F & V & _) | [(_ & H) | (_ & H)]]; [tauto | |].
  - pose proof (RRle_abs (rndF (B x - B y))). lra.
  - pose proof (RRle_abs (- rndF (B x - B y))) as A. rewrite Rabs_Ropp in A. lra.
Qed.

Theorem mo_standard_error_ok m xs : holds_samples m xs ->
  match mo_standard_error m with
  | inr r => (2 <= length xs)%nat /\ estimates r (standard_error_of xs) /\ 0 <= B (ev r)
  | inl InsufficientSamples => (length xs < 2)%nat
  | inl e => internal e
  end.
Proof.
  intro H. pose proof H as (C & _). unfold mo_standard_error.
  destruct (Z.ltb_spec (cnt m) 2) as [Lt|Ge].
  { unfold mo_variance_words. destruct (Z.ltb_spec (cnt m) 2) as [_|?]; [| lia].
    cbn [bind]. lia. }
  destruct (variance_words_ok m xs H Ge) as [W P].
  destruct (count_float m xs H ltac:(lia)) as (Fn & Vn & Pn).
  match goal with |- match ?t with _ => _ end =>
    assert (T : ok t (fun r => estimates r (standard_error_of xs) /\ 0 <= B (ev r))) end.
  2:{ unfold ok in T. destruct (bind (mo_variance_words m) _) as [e|r].
      - destruct e; try contradiction; exact I.
      - split; [lia | exact T]. }
  eapply ok_bind; [exact W |]. intros w Hw.
  assert (Pb : 0 < B (mo_of_count (cnt m))) by (rewrite Vn; exact Pn).
  eapply ok_bind; [exact (div_ok _ _ _ Hw Fn Pb) |]. intros d Hd. rewrite Vn in Hd.
  eapply ok_bind; [exact (estimate_ok _ _ Hd) |]. intros x Hx. cbv zeta.
  set (q := variance_of xs / size xs) in *.
  assert (Q : 0 <= q).
  { apply Rmult_le_pos; [exact P | left; now apply Rinv_0_lt_compat]. }
  destruct (nonnegative_ok _ _ Hx Q) as [Hs Ps]. set (s := mo_nonnegative x) in *.
  destruct Hs as (Fv & Sv & Ne & Err). change (standard_error_of xs) with (sqrt q).
  destruct (co_is_zero (ev s) && co_is_zero (ee s)) eqn:Z.
  { apply andb_true_iff in Z as [Zv Ze]. apply is_zero_spec in Zv, Ze; try assumption;
      try apply Ne.
    unfold ok. split; [| exact Ps].
    assert (q = 0).
    { rewrite Zv, Ze in Err. unfold Rminus in Err. rewrite Rplus_0_l, Rabs_Ropp in Err.
      destruct (Req_dec q 0) as [E|E]; [exact E |]. pose proof (Rabs_pos_lt q E). lra. }
    split; [exact Fv |]. split; [exact Sv |]. split; [exact Ne |].
    rewrite H0, sqrt_0 in *. exact Err. }
  apply Rabs_le_inv in Err.
  apply ok_bind with (P := fun l => finite l -> B l <= q).
  { destruct (fle (ev s) (ee s)) eqn:Le; simpl.
    - intros _. change (B checked_zero) with 0. exact Q.
    - intro F. destruct (down_ok _ _ (fsub_rounds _ _ Fv (proj1 Ne))) as [_ D].
      destruct (D F) as [Dv _]. lra. }
  intros lower Hl.
  eapply ok_bind; [exact (upper_sum_ok _ _ (conj Fv Ps) Ne) |]. intros upper [Nu Hu].
  pose proof (it_new_ok lower upper) as I.
  destruct (it_new lower upper) as [er|i]; [exact Logic.I |].
  destruct I as [-> Vi].
  assert (In : inside (Iv lower upper) q).
  { destruct Vi as (Fl & _ & _). cbn [lo hi] in *. split; [exact (Hl Fl) | simpl; lra]. }
  pose proof (it_sqrt_ok _ Vi) as S. destruct (it_sqrt (Iv lower upper)) as [er|r] eqn:Er;
    [exact Logic.I |].
  destruct S as (_ & Vr & Enc). specialize (Enc q In). cbv zeta.
  set (value := IEEE64Sqrt.fsqrt (ev s)).
  destruct (IEEE64Sqrt.sqrt_ieee (ev s)) as [Vv Fs]. fold value in Vv, Fs.
  assert (Fval : finite value) by (apply Fs; tauto).
  assert (Pval : 0 <= B value).
  { rewrite Vv. apply round_ge_generic; auto with typeclass_instances;
      [apply generic_format_0 | apply sqrt_pos]. }
  assert (Plo : 0 <= B (lo r)).
  { revert Er. unfold it_sqrt. destruct (flt _ _); [discriminate |].
    unfold it_clamp. destruct (outward _ _) as [?|o] eqn:Eo; [discriminate |].
    intro E. injection E as <-. cbn [lo].
    assert (Fo : finite (lo o)).
    { unfold outward in Eo.
      match type of Eo with context [is_finite 53 1024 (it_down ?x)] =>
        destruct (is_finite 53 1024 (it_down x)) eqn:G1 end; cbn [andb] in Eo;
        [| inversion Eo].
      match type of Eo with context [is_finite 53 1024 (it_up ?x)] =>
        destruct (is_finite 53 1024 (it_up x)) end; inversion Eo; subst o; exact G1. }
    destruct it_zero_ok as [Fz [Vz _]].
    destruct (it_max_ok (lo o) it_zero Fo Fz) as (_ & V & _). rewrite V, Vz. apply Rmax_r. }
  destruct Vr as (Frl & Frh & Or).
  assert (Prh : 0 <= B (hi r)) by lra.
  set (a := fsub value (lo r)). set (b := fsub (hi r) value).
  destruct (difference_finite value (lo r) (conj Fval Pval) (conj Frl Plo)
              (fsub_rounds _ _ Fval Frl)) as [Fa Va]. fold a in Fa, Va.
  destruct (difference_finite (hi r) value (conj Frh Prh) (conj Fval Pval)
              (fsub_rounds _ _ Frh Fval)) as [Fb Vb]. fold b in Fb, Vb.
  destruct (it_max_ok a b Fa Fb) as (Fmx & Vmx & _).
  set (ea := B value - B (lo r)) in *. set (eb := B (hi r) - B value) in *.
  assert (R : rounds (it_max a b) (Rmax ea eb)).
  { apply rounds_finite; [exact Fmx |]. rewrite Vmx, Va, Vb. unfold Rmax at 2.
    destruct (Rle_dec ea eb) as [Le|Gt].
    - apply Rmax_right. apply round_le; auto with typeclass_instances.
    - apply Rmax_left. apply round_le; auto with typeclass_instances. lra. }
  assert (Pm : 0 <= Rmax ea eb).
  { unfold ea, eb, Rmax. destruct (Rle_dec _ _); lra. }
  eapply ok_bind; [exact (finite_up_ok _ _ R Pm) |]. intros e [Nee Hee].
  unfold ok, estimates. cbn [ev ee]. split; [| exact Pval].
  split; [exact Fval |]. split.
  { intro Zv. unfold value.
    assert (B (ev s) = 0).
    { destruct (Req_dec (B (ev s)) 0) as [E|E]; [exact E | exfalso].
      assert (0 < B (ev s)) by lra.
      assert (0 < B value); [| lra]. rewrite Vv.
      apply Rlt_le_trans with (bpow radix2 (-537)); [apply bpow_gt_0 |].
      apply round_ge_generic; auto with typeclass_instances.
      - apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
      - rewrite <- (sqrt_Rsqr (bpow radix2 (-537))) by apply bpow_ge_0.
        apply sqrt_le_1_alt. unfold Rsqr. rewrite <- bpow_plus.
        apply Rle_trans with (bpow radix2 (-1074)); [apply bpow_le; lia |].
        change (bpow radix2 (-1074)) with (bpow radix2 emin).
        pose proof (B_fmt (ev s)) as Fm. revert H0 Fm. generalize (B (ev s)). intros v Hv Fm.
        replace (bpow radix2 emin) with (succ radix2 (FLT_exp emin prec) 0)
          by (rewrite succ_0; apply ulp_FLT_0; reflexivity).
        apply succ_le_lt; auto with typeclass_instances. apply generic_format_0. }
    specialize (Sv H0). destruct (ev s) as [sg|sg|sg pl Hp|sg mm ex Hm]; try discriminate Fv.
    + simpl in Sv. subst sg. reflexivity.
    + exfalso. simpl in H0. apply eq_0_F2R in H0. destruct sg; discriminate H0. }
  split; [exact Nee |].
  apply Rle_trans with (2 := Hee). destruct Enc as [E1 E2].
  apply Rabs_le. unfold ea, eb, Rmax. destruct (Rle_dec _ _); lra.
Qed.
