(** Every checked double-word operation
    (crates/morphiq-numerics/src/double_word/checked.rs), transcribed on
    binary64: operand validity, each hypothesis screen as the Rust decides it,
    the kernel call and the zero-result screen. An accepted call returns the
    unchecked kernel's words, which are a finite double-word number within the
    operation's bound; each refusal names a condition that does not hold. *)

From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core Digits IEEE754.Binary IEEE754.Bits.
From Flocq Require Import Plus_error.
From Binary64 Require Import Binary64Add Binary64Mul Binary64Div IEEE64 IEEE64Add
  IEEE64Mul IEEE64Div IEEE64Eft Encodings CheckedQuotientRange CheckedDivision.
Import ListNotations.
Open Scope R_scope.

(** * The transcription *)

Inductive co_hypothesis := Magnitude | ProductUnderflow | QuotientRange | ZeroResult.
Inductive co_error :=
  InvalidOperand | DivisionByZero | Outside (h : co_hypothesis).

Definition words : Type := (f64 * f64)%type.
Definition outcome : Type := (co_error + words)%type.

(** [2^k], by its encoding, as the Rust's [pow2] builds it. *)
Definition co_pow2 (k : Z) : f64 :=
  b64_of_bits (join_bits 52 11 false 0 (k + 1023)).

(** [(m, e)] with [|x| = m 2^e]. *)
Definition co_decompose (x : f64) : Z * Z :=
  match x with
  | B754_finite _ m e _ => (Zpos m, e)
  | _ => (0, -1074)%Z
  end.

Definition co_exponent (x : f64) : Z :=
  let '(m, e) := co_decompose x in (e + Z.log2 m)%Z.

Definition co_ceiling_exponent (x : f64) : Z :=
  let '(m, _) := co_decompose x in
  if (m =? 2 ^ Z.log2 m)%Z then co_exponent x else (co_exponent x + 1)%Z.

Definition co_is_zero (x : f64) : bool := checked_float_eq x checked_zero.

Definition co_product_at_least (a b : f64) (k : Z) : bool :=
  if co_is_zero a || co_is_zero b then false else
  let '(ma, ea) := co_decompose a in
  let '(mb, eb) := co_decompose b in
  let p := (ma * mb)%Z in
  let s := (k - ea - eb)%Z in
  if (s <=? 0)%Z then true else if (106 <=? s)%Z then false else (2 ^ s <=? p)%Z.

Definition co_in_two_prod_domain (a b : f64) : bool :=
  co_is_zero a || co_is_zero b || co_product_at_least a b (-969).

Definition co_normal_or_zero (a b : f64) : bool :=
  co_is_zero a || co_is_zero b || co_product_at_least a b (-1022).

Definition co_within (limit : f64) (l : list f64) : bool :=
  forallb (fun w => match Bcompare 53 1024 (b64_abs w) limit with
                    | Some Lt | Some Eq => true | _ => false end) l.

Definition co_least (x : f64) : Z :=
  if co_is_zero x then (-537)%Z else Z.max (co_ceiling_exponent x) (-537).

Definition co_product_hypotheses (a b : f64) : option co_error :=
  let ea := co_least a in
  let eb := co_least b in
  if (994 <? ea)%Z || (994 <? eb)%Z || (1020 <? ea + eb)%Z
  then Some (Outside Magnitude)
  else if negb (co_in_two_prod_domain a b) then Some (Outside ProductUnderflow)
  else None.

Definition co_valid_f64 (y : f64) : bool := is_finite 53 1024 y.

Definition co_admit (exact_zero : bool) (z : words) : outcome :=
  if exact_zero && negb (co_is_zero (fst z) && co_is_zero (snd z))
  then inl (Outside ZeroResult) else inr z.

Definition co_sum (a b : f64) : outcome :=
  if negb (co_valid_f64 a && co_valid_f64 b) then inl InvalidOperand
  else if negb (co_within (co_pow2 1020) [a; b]) then inl (Outside Magnitude)
  else inr (two_sum64 a b).

Definition co_product (a b : f64) : outcome :=
  if negb (co_valid_f64 a && co_valid_f64 b) then inl InvalidOperand
  else match co_product_hypotheses a b with
       | Some e => inl e
       | None => inr (two_prod64 a b)
       end.

Definition co_add_f64 (xh xl y : f64) : outcome :=
  if negb (checked_valid xh xl && co_valid_f64 y) then inl InvalidOperand
  else if negb (co_within (co_pow2 1018) [xh; xl; y]) then inl (Outside Magnitude)
  else co_admit (co_is_zero xl && checked_float_eq xh (fneg y))
         (add_f64_64 xh xl y).

Definition co_add (xh xl yh yl : f64) : outcome :=
  if negb (checked_valid xh xl && checked_valid yh yl) then inl InvalidOperand
  else if negb (co_within (co_pow2 1016) [xh; xl; yh; yl]) then inl (Outside Magnitude)
  else co_admit (checked_float_eq xh (fneg yh) && checked_float_eq xl (fneg yl))
         (add64 xh xl yh yl).

Definition co_sub (xh xl yh yl : f64) : outcome :=
  co_add xh xl (fneg yh) (fneg yl).

Definition co_mul_f64 (xh xl y : f64) : outcome :=
  if negb (checked_valid xh xl && co_valid_f64 y) then inl InvalidOperand
  else if negb (co_within (co_pow2 508) [xh; xl; y]) then inl (Outside Magnitude)
  else if negb (co_in_two_prod_domain xh y && co_normal_or_zero xl y)
  then inl (Outside ProductUnderflow)
  else co_admit (co_is_zero xh || co_is_zero y) (mul_f64_64 xh xl y).

Definition co_mul (xh xl yh yl : f64) : outcome :=
  if negb (checked_valid xh xl && checked_valid yh yl) then inl InvalidOperand
  else if negb (co_within (co_pow2 508) [xh; xl; yh; yl]) then inl (Outside Magnitude)
  else if negb (co_in_two_prod_domain xh yh && co_normal_or_zero xh yl &&
                co_normal_or_zero xl yh)
  then inl (Outside ProductUnderflow)
  else co_admit (co_is_zero xh || co_is_zero yh) (mul64 xh xl yh yl).

Definition co_div_f64 (xh xl y : f64) : outcome :=
  if negb (checked_valid xh xl && co_valid_f64 y) then inl InvalidOperand
  else if co_is_zero y then inl DivisionByZero
  else if negb (checked_quotient_range [xh; xl; y]) then inl (Outside QuotientRange)
  else co_admit (co_is_zero xh) (div_f64_64 xh xl y).

Definition co_div (xh xl yh yl : f64) : outcome :=
  if negb (checked_valid xh xl && checked_valid yh yl) then inl InvalidOperand
  else if co_is_zero yh then inl DivisionByZero
  else if negb (checked_quotient_range [xh; xl; yh; yl])
  then inl (Outside QuotientRange)
  else co_admit (co_is_zero xh) (div64 xh xl yh yl).

(** * Statements *)

Definition u : R := bpow radix2 (-53).

(** A finite double-word number. *)
Definition dw (h l : f64) : Prop :=
  finite h /\ finite l /\ B h = rndF (B h + B l).

(** A returned pair: a finite double-word number within relative [c] of
    [exact]. *)
Definition good (c exact : R) (z : words) : Prop :=
  dw (fst z) (snd z) /\
  Rabs (B (fst z) + B (snd z) - exact) <= c * Rabs exact.

Definition at_most (e : Z) (x : f64) : Prop := Rabs (B x) <= bpow radix2 e.

(** * Comparisons and constants *)

Lemma eq_spec x y : finite x -> finite y ->
  (checked_float_eq x y = true <-> B x = B y).
Proof. apply checked_float_eq_spec. Qed.

Lemma is_zero_spec x : finite x -> (co_is_zero x = true <-> B x = 0).
Proof. intro F. unfold co_is_zero. apply (eq_spec x checked_zero F eq_refl). Qed.

Lemma is_zero_false x : finite x -> (co_is_zero x = false <-> B x <> 0).
Proof.
  intro F. rewrite <- not_true_iff_false, (is_zero_spec x F). tauto.
Qed.

Lemma fneg_ok y : finite y -> finite (fneg y) /\ B (fneg y) = - B y.
Proof.
  intro F. unfold fneg, b64_opp. rewrite is_finite_Bopp, B2R_Bopp. tauto.
Qed.

Lemma pow2_ok k : (-1022 <= k <= 1023)%Z ->
  finite (co_pow2 k) /\ B (co_pow2 k) = bpow radix2 k.
Proof.
  intro K. destruct (join_val 0 (k + 1023) ltac:(lia) ltac:(lia)) as [F V].
  split; [exact F |]. unfold co_pow2. rewrite V.
  change (IZR (0 + 2 ^ 52)) with (bpow radix2 52). rewrite <- bpow_plus. f_equal. ring.
Qed.

(** * Validity and magnitudes *)

Lemma sum_finite_args x y : finite (fadd x y) -> finite x /\ finite y.
Proof.
  destruct x as [[|]|[|]|? ? ?|[|] ? ? ?], y as [[|]|[|]|? ? ?|[|] ? ? ?];
    simpl; intro H; try discriminate; split; reflexivity.
Qed.

Lemma diff_finite_args x y : finite (fsub x y) -> finite x /\ finite y.
Proof.
  destruct x as [[|]|[|]|? ? ?|[|] ? ? ?], y as [[|]|[|]|? ? ?|[|] ? ? ?];
    simpl; intro H; try discriminate; split; reflexivity.
Qed.

Lemma fadd_value x y : finite x -> finite y -> finite (fadd x y) ->
  B (fadd x y) = rndF (B x + B y).
Proof.
  intros Fx Fy Fs. unfold fadd, b64_plus in *.
  match goal with |- context [Bplus ?p ?e ?hp ?he ?nan ?m x y] =>
    pose proof (Bplus_correct p e hp he nan m x y Fx Fy) as C end.
  destruct (Rlt_bool _ _).
  - exact (proj1 C).
  - destruct C as [C _]. exfalso.
    match type of C with B2FF _ _ ?z = _ =>
      destruct z; simpl in C, Fs; discriminate end.
Qed.

Lemma fsub_value x y : finite x -> finite y -> finite (fsub x y) ->
  B (fsub x y) = rndF (B x - B y).
Proof.
  intros Fx Fy Fs. unfold fsub, b64_minus in *.
  match goal with |- context [Bminus ?p ?e ?hp ?he ?nan ?m x y] =>
    pose proof (Bminus_correct p e hp he nan m x y Fx Fy) as C end.
  destruct (Rlt_bool _ _).
  - exact (proj1 C).
  - destruct C as [C _]. exfalso.
    match type of C with B2FF _ _ ?z = _ =>
      destruct z; simpl in C, Fs; discriminate end.
Qed.

Lemma valid_spec h l : checked_valid h l = true <-> dw h l.
Proof.
  unfold checked_valid, dw. rewrite !andb_true_iff. split.
  - intros [[Fh Fl] E].
    assert (Fs : finite (fadd h l)).
    { destruct (fadd h l) as [s|s|s p P|s m e P]; try reflexivity; exfalso;
        unfold checked_float_eq in E;
        destruct h as [?|?|? ? ?|[|] ? ? ?]; try discriminate;
        simpl in E; try destruct s; discriminate. }
    apply (eq_spec _ _ Fs Fh) in E. rewrite fadd_value in E by assumption.
    repeat split; auto.
  - intros (Fh & Fl & E). repeat split; auto.
    assert (T : Rabs (rndF (B h + B l)) < bpow radix2 1024).
    { rewrite <- E. apply abs_B2R_lt_emax. }
    unfold fadd, b64_plus.
    match goal with |- context [Bplus ?p ?e ?hp ?he ?nan ?m h l] =>
      pose proof (Bplus_correct p e hp he nan m h l Fh Fl) as C end.
    rewrite Rlt_bool_true in C by exact T. destruct C as (V & Fs & _).
    apply (eq_spec _ _ Fs Fh). rewrite V. symmetry. exact E.
Qed.

Lemma valid_false h l : checked_valid h l = false -> ~ dw h l.
Proof. intros E D. apply valid_spec in D. congruence. Qed.

Lemma within_spec limit e l : finite limit -> B limit = bpow radix2 e ->
  Forall (fun w => finite w) l ->
  (co_within limit l = true <-> Forall (at_most e) l).
Proof.
  intros Fl Vl F. unfold co_within. rewrite forallb_forall, Forall_forall.
  rewrite Forall_forall in F.
  assert (S : forall w, In w l ->
    (match Bcompare 53 1024 (b64_abs w) limit with
     | Some Lt | Some Eq => true | _ => false end = true <-> at_most e w)).
  { intros w W. specialize (F w W).
    assert (Fa : finite (b64_abs w)) by (unfold b64_abs; now rewrite is_finite_Babs).
    rewrite Bcompare_correct by assumption. unfold b64_abs, at_most.
    rewrite B2R_Babs, Vl.
    destruct (Rcompare_spec (Rabs (B w)) (bpow radix2 e)); split; intros; try reflexivity;
      try discriminate; lra. }
  split; intros H w W; apply (S w W); auto.
Qed.

(** * Exact screens *)

Lemma decompose_ok x : finite x -> B x <> 0 ->
  let '(m, e) := co_decompose x in
  (0 < m < 2 ^ 53)%Z /\ (-1074 <= e)%Z /\ Rabs (B x) = IZR m * bpow radix2 e.
Proof.
  destruct x as [s|s|s p P|s m e E]; simpl; try discriminate.
  - intros _ H. exfalso. apply H. reflexivity.
  - intros _ _. unfold bounded in E. apply andb_prop in E as [C _].
    unfold canonical_mantissa in C. apply Zeq_bool_eq in C.
    rewrite Digits.Zpos_digits2_pos in C. unfold FLT_exp in C.
    split; [split; [lia |] | split; [lia |]].
    + assert (D : (Zdigits radix2 (Zpos m) <= 53)%Z) by lia.
      pose proof (Zpower_gt_Zdigits radix2 53 (Zpos m) D) as G.
      simpl Z.abs in G. exact G.
    + rewrite <- F2R_Zabs. unfold F2R. cbn [Fnum Fexp].
      f_equal. f_equal. destruct s; reflexivity.
Qed.

Lemma product_at_least_ok a b k : finite a -> finite b -> B a <> 0 -> B b <> 0 ->
  (co_product_at_least a b k = true <-> bpow radix2 k <= Rabs (B a * B b)).
Proof.
  intros Fa Fb Na Nb. unfold co_product_at_least.
  rewrite (proj2 (is_zero_false a Fa) Na), (proj2 (is_zero_false b Fb) Nb). cbn [orb].
  pose proof (decompose_ok a Fa Na) as Da. pose proof (decompose_ok b Fb Nb) as Db.
  destruct (co_decompose a) as [ma ea], (co_decompose b) as [mb eb].
  destruct Da as (Ma & _ & Va), Db as (Mb & _ & Vb).
  assert (P : Rabs (B a * B b) = IZR (ma * mb) * bpow radix2 (ea + eb)).
  { rewrite Rabs_mult, Va, Vb, mult_IZR, bpow_plus. ring. }
  rewrite P. set (s := (k - ea - eb)%Z).
  assert (K : bpow radix2 k = bpow radix2 s * bpow radix2 (ea + eb)).
  { rewrite <- bpow_plus. f_equal. unfold s. ring. }
  rewrite K. pose proof (bpow_gt_0 radix2 (ea + eb)) as Q.
  assert (R : bpow radix2 s * bpow radix2 (ea + eb) <= IZR (ma * mb) * bpow radix2 (ea + eb)
              <-> bpow radix2 s <= IZR (ma * mb)).
  { split; intro H; [apply Rmult_le_reg_r with (1 := Q); exact H |
                     apply Rmult_le_compat_r; lra]. }
  rewrite R. destruct (Z.leb_spec s 0) as [S0|S0].
  - split; [intros _ | reflexivity].
    apply Rle_trans with (bpow radix2 0); [apply bpow_le; lia |]. apply IZR_le. nia.
  - destruct (Z.leb_spec 106 s) as [S1|S1].
    + split; [discriminate | intro H; exfalso].
      assert (Lt : (ma * mb < 2 ^ 106)%Z).
      { change (2 ^ 106)%Z with (2 ^ 53 * 2 ^ 53)%Z. apply Z.mul_lt_mono_nonneg; lia. }
      apply IZR_lt in Lt. change (IZR (2 ^ 106)) with (bpow radix2 106) in Lt.
      assert (bpow radix2 106 <= bpow radix2 s) by (apply bpow_le; lia). lra.
    + change (2 ^ s)%Z with (Z.pow 2 s).
      assert (E : bpow radix2 s = IZR (2 ^ s)).
      { change 2%Z with (radix_val radix2). rewrite IZR_Zpower by lia. reflexivity. }
      rewrite E, Z.leb_le. split; [apply IZR_le | apply le_IZR].
Qed.

Lemma in_two_prod_ok a b : finite a -> finite b ->
  (co_in_two_prod_domain a b = true <-> in_two_prod_domain (B a) (B b)).
Proof.
  intros Fa Fb. unfold co_in_two_prod_domain, in_two_prod_domain.
  rewrite !orb_true_iff, (is_zero_spec a Fa), (is_zero_spec b Fb).
  destruct (Req_dec (B a) 0) as [A|A].
  { rewrite A, Rmult_0_l. tauto. }
  destruct (Req_dec (B b) 0) as [Z|Z].
  { rewrite Z, Rmult_0_r. tauto. }
  rewrite (product_at_least_ok a b _ Fa Fb A Z).
  assert (N : B a * B b <> 0) by now apply Rmult_integral_contrapositive_currified.
  tauto.
Qed.

Lemma normal_or_zero_ok a b : finite a -> finite b ->
  (co_normal_or_zero a b = true <-> normal_or_zero (B a * B b)).
Proof.
  intros Fa Fb. unfold co_normal_or_zero, normal_or_zero.
  rewrite !orb_true_iff, (is_zero_spec a Fa), (is_zero_spec b Fb).
  destruct (Req_dec (B a) 0) as [A|A].
  { rewrite A, Rmult_0_l. tauto. }
  destruct (Req_dec (B b) 0) as [Z|Z].
  { rewrite Z, Rmult_0_r. tauto. }
  rewrite (product_at_least_ok a b _ Fa Fb A Z).
  assert (N : B a * B b <> 0) by now apply Rmult_integral_contrapositive_currified.
  tauto.
Qed.

(** [co_ceiling_exponent] is the least [e] with [|x| <= 2^e]. *)
Lemma ceiling_ok x : finite x -> B x <> 0 ->
  forall e, Rabs (B x) <= bpow radix2 e <-> (co_ceiling_exponent x <= e)%Z.
Proof.
  intros F N e. pose proof (decompose_ok x F N) as D.
  unfold co_ceiling_exponent, co_exponent.
  destruct (co_decompose x) as [m k]. destruct D as (M & _ & V).
  set (t := Z.log2 m).
  assert (T : (0 <= t)%Z) by apply Z.log2_nonneg.
  assert (S : (2 ^ t <= m < 2 ^ (t + 1))%Z).
  { unfold t. rewrite Z.add_1_r. apply Z.log2_spec. lia. }
  assert (Pw : forall n, (0 <= n)%Z -> bpow radix2 n = IZR (2 ^ n)).
  { intros n Hn. change 2%Z with (radix_val radix2). now rewrite IZR_Zpower. }
  assert (Lo : bpow radix2 (k + t) <= Rabs (B x)).
  { rewrite V, bpow_plus, Rmult_comm. apply Rmult_le_compat_r; [apply bpow_ge_0 |].
    rewrite (Pw t T). apply IZR_le. lia. }
  assert (Hi : Rabs (B x) < bpow radix2 (k + t + 1)).
  { rewrite V. replace (k + t + 1)%Z with ((t + 1) + k)%Z by ring. rewrite bpow_plus.
    apply Rmult_lt_compat_r; [apply bpow_gt_0 |]. rewrite (Pw (t + 1)%Z ltac:(lia)).
    apply IZR_lt. lia. }
  destruct (Z.eqb_spec m (2 ^ t)) as [E|E].
  - assert (X : Rabs (B x) = bpow radix2 (k + t)).
    { rewrite V, E, <- (Pw t T), <- bpow_plus. f_equal. ring. }
    rewrite X. split; [apply le_bpow | apply bpow_le].
  - assert (X : bpow radix2 (k + t) < Rabs (B x)).
    { rewrite V, bpow_plus, Rmult_comm. apply Rmult_lt_compat_r; [apply bpow_gt_0 |].
      rewrite (Pw t T). apply IZR_lt. lia. }
    split; intro H.
    + assert (k + t < e)%Z by (apply (lt_bpow radix2); lra). lia.
    + apply Rlt_le, Rlt_le_trans with (1 := Hi). apply bpow_le. lia.
Qed.

Lemma least_ok x e : finite x -> (-537 <= e)%Z ->
  (Rabs (B x) <= bpow radix2 e <-> (co_least x <= e)%Z).
Proof.
  intros F E. unfold co_least. destruct (co_is_zero x) eqn:Z.
  - apply (is_zero_spec x F) in Z. rewrite Z, Rabs_R0.
    pose proof (bpow_ge_0 radix2 e). split; intros; [lia | assumption].
  - apply (is_zero_false x F) in Z. rewrite (ceiling_ok x F Z). lia.
Qed.

Lemma least_range x : (-537 <= co_least x)%Z.
Proof. unfold co_least. destruct (co_is_zero x); lia. Qed.

(** [two_prod_ieee]'s magnitude hypotheses: some pair of exponents. *)
Definition product_exponents (a b : R) : Prop :=
  exists ea eb, (-537 <= ea <= 994)%Z /\ (-537 <= eb <= 994)%Z /\ (ea + eb <= 1020)%Z /\
    Rabs a <= bpow radix2 ea /\ Rabs b <= bpow radix2 eb.

Lemma product_hypotheses_ok a b : finite a -> finite b ->
  match co_product_hypotheses a b with
  | None => product_exponents (B a) (B b) /\ in_two_prod_domain (B a) (B b)
  | Some (Outside Magnitude) => ~ product_exponents (B a) (B b)
  | Some (Outside ProductUnderflow) => ~ in_two_prod_domain (B a) (B b)
  | Some _ => False
  end.
Proof.
  intros Fa Fb. unfold co_product_hypotheses.
  pose proof (least_range a) as La. pose proof (least_range b) as Lb.
  destruct ((994 <? co_least a)%Z || (994 <? co_least b)%Z
            || (1020 <? co_least a + co_least b)%Z) eqn:M.
  - intros (ea & eb & Ha & Hb & Hs & Va & Vb).
    apply (least_ok a ea Fa) in Va; [| lia]. apply (least_ok b eb Fb) in Vb; [| lia].
    rewrite !orb_true_iff, !Z.ltb_lt in M. lia.
  - rewrite !orb_false_iff, !Z.ltb_ge in M.
    destruct (co_in_two_prod_domain a b) eqn:D; cbn [negb].
    + split; [| now apply in_two_prod_ok].
      exists (co_least a), (co_least b). repeat split; try lia.
      * apply least_ok; [assumption | lia | lia].
      * apply least_ok; [assumption | lia | lia].
    + intro H. apply in_two_prod_ok in H; try assumption. congruence.
Qed.

(** [div_ieee]'s range hypothesis: some [L] and [H]. *)
Definition quotient_span (l : list R) : Prop :=
  exists L H, (0 <= L)%Z /\ (0 <= H)%Z /\ (2 * L + 2 * H <= 917)%Z /\ Forall (in_range L H) l.

Lemma extents_least words L H : Forall (fun w => finite w) words ->
  (0 <= L)%Z -> (0 <= H)%Z -> Forall (in_range L H) (map (B2R 53 1024) words) ->
  (fst (quotient_extents words) <= L)%Z /\ (snd (quotient_extents words) <= H)%Z.
Proof.
  intros F HL HH. induction words as [|w t IH]; intro R; simpl; [lia |].
  inversion F as [|? ? Fw Ft]; subst. inversion R as [|? ? Rw Rt]; subst.
  specialize (IH Ft Rt). destruct (quotient_extents t) as [l h]; cbn [fst snd] in IH.
  destruct w as [s|s|s p P|s m e E]; try discriminate; cbn [fst snd]; [exact IH |].
  set (w := B754_finite 53 1024 s m e E) in *.
  assert (N : B w <> 0).
  { unfold w. destruct s; simpl.
    - pose proof (F2R_lt_0 radix2 (Float radix2 (Zneg m) e) ltac:(simpl; lia)); lra.
    - pose proof (F2R_gt_0 radix2 (Float radix2 (Zpos m) e) ltac:(simpl; lia)); lra. }
  destruct Rw as [Z | [Lo Hi]]; [contradiction |].
  destruct (checked_word_exponent_bounds w Fw N) as [A C].
  assert (- L < checked_word_exponent w + 1)%Z by (apply (lt_bpow radix2); lra).
  assert (checked_word_exponent w < H)%Z by (apply (lt_bpow radix2); lra).
  lia.
Qed.

Lemma quotient_range_ok words : Forall (fun w => finite w) words ->
  (checked_quotient_range words = true <-> quotient_span (map (B2R 53 1024) words)).
Proof.
  intro F. split.
  - intro G. pose proof (checked_quotient_range_sound words F G) as S.
    destruct (quotient_extents words) as [l h]. destruct S as (L & H & Sp & R).
    exists l, h. repeat split; try assumption. apply Forall_map. exact R.
  - intros (L & H & HL & HH & Sp & R).
    destruct (extents_least words L H F HL HH R) as [A C].
    unfold checked_quotient_range. destruct (quotient_extents words) as [l h].
    cbn [fst snd] in A, C. apply Z.leb_le. lia.
Qed.

(** * The zero screen *)

Lemma admit_ok c exact flag z r :
  (flag = true <-> exact = 0) ->
  (exact <> 0 -> dw (fst z) (snd z) /\
     Rabs ((B (fst z) + B (snd z) - exact) / exact) <= c) ->
  co_admit flag z = inr r -> r = z /\ good c exact z.
Proof.
  intros Flag Bound. unfold co_admit, good, words, binary64 in *.
  intro E.
  assert (G : flag && negb (co_is_zero (fst z) && co_is_zero (snd z)) = false /\ r = z).
  { revert E. case (flag && negb (co_is_zero (fst z) && co_is_zero (snd z))); intro E;
      inversion E. split; [reflexivity | try subst; congruence]. }
  destruct G as [G ->]. clear E. split; [reflexivity |].
  destruct (Req_dec exact 0) as [Z|N].
  - assert (flag = true) by now apply Flag. subst flag. simpl andb in G.
    apply negb_false_iff, andb_true_iff in G as [G1 G2].
    assert (Fin : forall x, co_is_zero x = true -> finite x /\ B x = 0).
    { intros x Hx. assert (Fx : finite x).
      { destruct x as [s|s|s p P|s m e P]; try reflexivity; unfold co_is_zero, checked_float_eq in Hx;
          simpl in Hx; try destruct s; discriminate. }
      split; [exact Fx | now apply is_zero_spec]. }
    destruct (Fin _ G1) as [F1 V1], (Fin _ G2) as [F2 V2].
    split.
    + repeat split; auto. rewrite V1, V2, Rplus_0_l.
      symmetry. apply round_0. auto with typeclass_instances.
    + rewrite V1, V2, Z. replace (0 + 0 - 0) with 0 by ring. rewrite Rabs_R0. lra.
  - destruct (Bound N) as (D & Q). split; [exact D |].
    apply Rmult_le_reg_r with (/ Rabs exact).
    + apply Rinv_0_lt_compat, Rabs_pos_lt, N.
    + rewrite Rmult_assoc, Rinv_r by (apply Rabs_no_R0, N). rewrite Rmult_1_r.
      rewrite <- Rabs_Rinv by exact N. rewrite <- Rabs_mult. exact Q.
Qed.

Lemma admit_refuses flag z e : co_admit flag z = inl e ->
  e = Outside ZeroResult /\ flag = true /\
  co_is_zero (fst z) && co_is_zero (snd z) = false.
Proof.
  unfold co_admit. destruct flag; cbn [andb]; [| discriminate].
  destruct (co_is_zero (fst z) && co_is_zero (snd z)); cbn [negb]; [discriminate |].
  intro E. injection E as <-. repeat split.
Qed.

(** * The operations *)

Lemma zero_word h l : dw h l -> B h + B l = 0 -> B h = 0 /\ B l = 0.
Proof.
  intros (_ & _ & E) Z. rewrite Z, round_0 in E by auto with typeclass_instances. lra.
Qed.

Lemma lead_zero h l : dw h l -> B h = 0 -> B l = 0.
Proof.
  intros (_ & _ & E) Z. rewrite Z, Rplus_0_l in E.
  assert (R : rndF (B l) = B l)
    by (apply round_generic; auto with typeclass_instances; apply B_fmt).
  rewrite R in E. lra.
Qed.

Lemma opposite_word h l y : dw h l -> finite y -> B h + B l + B y = 0 ->
  B l = 0 /\ B h = - B y.
Proof.
  intros (_ & _ & E) Fy Z. replace (B h + B l) with (- B y) in E by lra.
  assert (R : rndF (- B y) = - B y).
  { apply round_generic; auto with typeclass_instances. apply generic_format_opp, B_fmt. }
  rewrite R in E. lra.
Qed.

Lemma dw_neg h l : dw h l -> dw (fneg h) (fneg l).
Proof.
  intros (Fh & Fl & E). destruct (fneg_ok h Fh) as [Gh Vh], (fneg_ok l Fl) as [Gl Vl].
  repeat split; auto. rewrite Vh, Vl, <- Ropp_plus_distr.
  rewrite E at 1. symmetry. apply (round_NE_opp radix2 (FLT_exp emin prec)).
Qed.

Lemma within_k k l : (-1022 <= k <= 1023)%Z -> Forall (fun w => finite w) l ->
  (co_within (co_pow2 k) l = true <-> Forall (at_most k) l).
Proof.
  intros K F. destruct (pow2_ok k K) as [Fk Vk]. now apply within_spec.
Qed.

Theorem co_sum_ok a b :
  match co_sum a b with
  | inr z => finite a /\ finite b /\ Forall (at_most 1020) [a; b] /\ z = two_sum64 a b /\
      dw (fst z) (snd z) /\
      B (fst z) = rndF (B a + B b) /\ B (fst z) + B (snd z) = B a + B b
  | inl InvalidOperand => ~ (finite a /\ finite b)
  | inl (Outside Magnitude) => ~ Forall (at_most 1020) [a; b]
  | inl _ => False
  end.
Proof.
  unfold co_sum, co_valid_f64.
  destruct (is_finite 53 1024 a && is_finite 53 1024 b) eqn:V; cbn [negb].
  2:{ intros [Fa Fb]. rewrite Fa, Fb in V. discriminate. }
  apply andb_true_iff in V as [Fa Fb].
  assert (F : Forall (fun w => finite w) [a; b]) by (repeat constructor; assumption).
  destruct (co_within (co_pow2 1020) [a; b]) eqn:W; cbn [negb].
  2:{ intro H. apply within_k in H; [congruence | lia | assumption]. }
  apply within_k in W; [| lia | assumption].
  pose proof W as W'. inversion W' as [|? ? Ma R]; subst. inversion R as [|? ? Mb _]; subst.
  pose proof (two_sum_ieee a b Fa Fb Ma Mb) as T.
  destruct (two_sum64 a b) as [h l] eqn:E. destruct T as (Fh & Fl & Vh & Ex). cbn [fst snd].
  assert (D : dw h l) by (repeat split; auto; now rewrite Ex).
  exact (conj Fa (conj Fb (conj W (conj eq_refl (conj D (conj Vh Ex)))))).
Qed.

Theorem co_product_ok a b :
  match co_product a b with
  | inr z => finite a /\ finite b /\ product_exponents (B a) (B b) /\
      in_two_prod_domain (B a) (B b) /\ z = two_prod64 a b /\
      dw (fst z) (snd z) /\
      B (fst z) = rndF (B a * B b) /\ B (fst z) + B (snd z) = B a * B b
  | inl InvalidOperand => ~ (finite a /\ finite b)
  | inl (Outside Magnitude) => ~ product_exponents (B a) (B b)
  | inl (Outside ProductUnderflow) => ~ in_two_prod_domain (B a) (B b)
  | inl _ => False
  end.
Proof.
  unfold co_product, co_valid_f64.
  destruct (is_finite 53 1024 a && is_finite 53 1024 b) eqn:V; cbn [negb].
  2:{ intros [Fa Fb]. rewrite Fa, Fb in V. discriminate. }
  apply andb_true_iff in V as [Fa Fb].
  pose proof (product_hypotheses_ok a b Fa Fb) as H.
  destruct (co_product_hypotheses a b) as [[| |[| | |]]|]; try exact H; try contradiction.
  destruct H as [P D]. pose proof P as P'. destruct P' as (ea & eb & Ha & Hb & Hs & Ma & Mb).
  pose proof (two_prod_ieee ea eb a b Fa Fb Ma Mb Ha Hb Hs D) as T.
  destruct (two_prod64 a b) as [h l]. destruct T as (Fh & Fl & Vh & Ex). cbn [fst snd].
  assert (Dw : dw h l) by (repeat split; auto; now rewrite Ex).
  exact (conj Fa (conj Fb (conj P (conj D (conj eq_refl (conj Dw (conj Vh Ex))))))).
Qed.

(** What each double-word refusal means. *)
Definition refusal (e : co_error) (valid : Prop) (divisor_zero magnitude underflow span : Prop)
  (exact : R) : Prop :=
  match e with
  | InvalidOperand => ~ valid
  | DivisionByZero => divisor_zero
  | Outside Magnitude => magnitude
  | Outside ProductUnderflow => underflow
  | Outside QuotientRange => span
  | Outside ZeroResult => exact = 0
  end.

Ltac zero_refusal E Flag :=
  match type of E with co_admit _ _ = inl _ =>
    destruct (admit_refuses _ _ _ E) as (-> & Fl_ & _); cbn [refusal]; now apply Flag
  end.

Theorem co_add_f64_ok xh xl y :
  match co_add_f64 xh xl y with
  | inr z => dw xh xl /\ finite y /\ Forall (at_most 1018) [xh; xl; y] /\
      z = add_f64_64 xh xl y /\ good (2 * u ^ 2) (B xh + B xl + B y) z
  | inl e => refusal e (dw xh xl /\ finite y) False
      (~ Forall (at_most 1018) [xh; xl; y]) False False (B xh + B xl + B y)
  end.
Proof.
  unfold co_add_f64, co_valid_f64.
  destruct (checked_valid xh xl && is_finite 53 1024 y) eqn:V; cbn [negb].
  2:{ intros [D Fy]. apply valid_spec in D. rewrite D, Fy in V. discriminate. }
  apply andb_true_iff in V as [D Fy]. apply valid_spec in D.
  pose proof D as D'. destruct D' as (Fh & Fl & N).
  assert (F : Forall (fun w => finite w) [xh; xl; y]) by (repeat constructor; assumption).
  destruct (co_within (co_pow2 1018) [xh; xl; y]) eqn:W; cbn [negb].
  2:{ intro H. apply within_k in H; [congruence | lia | assumption]. }
  apply within_k in W; [| lia | assumption].
  pose proof W as W'. inversion W' as [|? ? Mh R]; subst. inversion R as [|? ? Ml R2]; subst.
  inversion R2 as [|? ? My _]; subst.
  destruct (fneg_ok y Fy) as [Fm Vm].
  assert (Flag : (co_is_zero xl && checked_float_eq xh (fneg y) = true
                  <-> B xh + B xl + B y = 0)).
  { rewrite andb_true_iff, (is_zero_spec xl Fl), (eq_spec _ _ Fh Fm), Vm. split.
    - lra.
    - intro Z. apply (opposite_word _ _ _ D Fy Z). }
  destruct (co_admit _ _) as [e|r] eqn:E; [zero_refusal E Flag |].
  apply (admit_ok (2 * u ^ 2) _ _ _ r Flag) in E.
  { destruct E as [-> G]. exact (conj D (conj Fy (conj W (conj eq_refl G)))). }
  intros _. pose proof (add_f64_ieee xh xl y Fh Fl Fy N Mh Ml My) as T.
  assert (U : forall v, at_most 1018 v -> bnd 1 1018 (B v))
    by (intros v Hv; unfold bnd, at_most in *; lra).
  destruct (add_f64_64_ok 1 1018 xh xl y Fh Fl Fy (U _ Mh) (U _ Ml) (U _ My)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & Eq).
  pose proof (add_f64_dw (B xh) (B xl) (B y) (B_fmt xh) (B_fmt xl) (B_fmt y) N) as Wd.
  rewrite <- Eq in Wd.
  destruct (add_f64_64 xh xl y) as [zh zl]. cbn [fst snd] in *.
  destruct T as (X & Y & Q). split; [exact (conj X (conj Y Wd)) | exact Q].
Qed.

Theorem co_add_ok xh xl yh yl :
  match co_add xh xl yh yl with
  | inr z => dw xh xl /\ dw yh yl /\ Forall (at_most 1016) [xh; xl; yh; yl] /\
      z = add64 xh xl yh yl /\
      good (3 * u ^ 2 / (1 - 4 * u)) (B xh + B xl + (B yh + B yl)) z
  | inl e => refusal e (dw xh xl /\ dw yh yl) False
      (~ Forall (at_most 1016) [xh; xl; yh; yl]) False False (B xh + B xl + (B yh + B yl))
  end.
Proof.
  unfold co_add.
  destruct (checked_valid xh xl && checked_valid yh yl) eqn:V; cbn [negb].
  2:{ intros [Dx Dy]. apply valid_spec in Dx, Dy. rewrite Dx, Dy in V. discriminate. }
  apply andb_true_iff in V as [Dx Dy]. apply valid_spec in Dx, Dy.
  pose proof Dx as Dx'. destruct Dx' as (Fxh & Fxl & Nx).
  pose proof Dy as Dy'. destruct Dy' as (Fyh & Fyl & Ny).
  assert (F : Forall (fun w => finite w) [xh; xl; yh; yl]) by (repeat constructor; assumption).
  destruct (co_within (co_pow2 1016) [xh; xl; yh; yl]) eqn:W; cbn [negb].
  2:{ intro H. apply within_k in H; [congruence | lia | assumption]. }
  apply within_k in W; [| lia | assumption].
  pose proof W as W'. inversion W' as [|? ? M1 R]; subst. inversion R as [|? ? M2 R2]; subst.
  inversion R2 as [|? ? M3 R3]; subst. inversion R3 as [|? ? M4 _]; subst.
  destruct (fneg_ok yh Fyh) as [Fm Vm], (fneg_ok yl Fyl) as [Fn Vn].
  assert (Flag : (checked_float_eq xh (fneg yh) && checked_float_eq xl (fneg yl) = true
                  <-> B xh + B xl + (B yh + B yl) = 0)).
  { rewrite andb_true_iff, (eq_spec _ _ Fxh Fm), (eq_spec _ _ Fxl Fn), Vm, Vn. split.
    - lra.
    - intro Z. destruct (dw_neg _ _ Dx) as (_ & _ & E).
      destruct (fneg_ok xh Fxh) as [_ Vh], (fneg_ok xl Fxl) as [_ Vl]. rewrite Vh, Vl in E.
      destruct Dy as (_ & _ & E2). replace (B yh + B yl) with (- B xh + - B xl) in E2 by lra.
      lra. }
  destruct (co_admit _ _) as [e|r] eqn:E; [zero_refusal E Flag |].
  apply (admit_ok (3 * u ^ 2 / (1 - 4 * u)) _ _ _ r Flag) in E.
  { destruct E as [-> G]. exact (conj Dx (conj Dy (conj W (conj eq_refl G)))). }
  intro NZ.
  pose proof (add_ieee xh xl yh yl Fxh Fxl Nx Fyh Fyl Ny M1 M2 M3 M4 NZ) as T.
  assert (U : forall v, at_most 1016 v -> bnd 1 1016 (B v))
    by (intros v Hv; unfold bnd, at_most in *; lra).
  destruct (add64_ok 1 1016 xh xl yh yl Fxh Fxl Fyh Fyl (U _ M1) (U _ M2) (U _ M3) (U _ M4)
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & Eq).
  pose proof (add_dw_all (B xh) (B xl) (B yh) (B yl) (B_fmt xh) (B_fmt xl) Nx
                (B_fmt yh) (B_fmt yl) Ny NZ) as Wd.
  rewrite <- Eq in Wd.
  destruct (add64 xh xl yh yl) as [zh zl]. cbn [fst snd] in *.
  destruct T as (X & Y & Q). split; [exact (conj X (conj Y Wd)) | exact Q].
Qed.

Theorem co_sub_ok xh xl yh yl :
  match co_sub xh xl yh yl with
  | inr z => dw xh xl /\ dw (fneg yh) (fneg yl) /\ z = sub64 xh xl yh yl /\
      good (3 * u ^ 2 / (1 - 4 * u)) (B xh + B xl + (B (fneg yh) + B (fneg yl))) z
  | inl e => refusal e (dw xh xl /\ dw (fneg yh) (fneg yl)) False
      (~ Forall (at_most 1016) [xh; xl; fneg yh; fneg yl]) False False
      (B xh + B xl + (B (fneg yh) + B (fneg yl)))
  end.
Proof.
  unfold co_sub. pose proof (co_add_ok xh xl (fneg yh) (fneg yl)) as H.
  destruct (co_add _ _ _ _) as [e|z]; [exact H |].
  destruct H as (A & C & _ & E & G). exact (conj A (conj C (conj E G))).
Qed.

Theorem co_mul_f64_ok xh xl y :
  match co_mul_f64 xh xl y with
  | inr z => dw xh xl /\ finite y /\ Forall (at_most 508) [xh; xl; y] /\
      in_two_prod_domain (B xh) (B y) /\ normal_or_zero (B xl * B y) /\
      z = mul_f64_64 xh xl y /\
      good (3 / 2 * u ^ 2 + 4 * u ^ 3) ((B xh + B xl) * B y) z
  | inl e => refusal e (dw xh xl /\ finite y) False
      (~ Forall (at_most 508) [xh; xl; y])
      (~ (in_two_prod_domain (B xh) (B y) /\ normal_or_zero (B xl * B y))) False
      ((B xh + B xl) * B y)
  end.
Proof.
  unfold co_mul_f64, co_valid_f64.
  destruct (checked_valid xh xl && is_finite 53 1024 y) eqn:V; cbn [negb].
  2:{ intros [D Fy]. apply valid_spec in D. rewrite D, Fy in V. discriminate. }
  apply andb_true_iff in V as [D Fy]. apply valid_spec in D.
  pose proof D as D'. destruct D' as (Fh & Fl & N).
  assert (F : Forall (fun w => finite w) [xh; xl; y]) by (repeat constructor; assumption).
  destruct (co_within (co_pow2 508) [xh; xl; y]) eqn:W; cbn [negb].
  2:{ intro H. apply within_k in H; [congruence | lia | assumption]. }
  apply within_k in W; [| lia | assumption].
  pose proof W as W'. inversion W' as [|? ? Mh R]; subst. inversion R as [|? ? Ml R2]; subst.
  inversion R2 as [|? ? My _]; subst.
  destruct (co_in_two_prod_domain xh y && co_normal_or_zero xl y) eqn:P; cbn [negb].
  2:{ intros [A C]. apply in_two_prod_ok in A; try assumption.
      apply normal_or_zero_ok in C; try assumption. rewrite A, C in P. discriminate. }
  apply andb_true_iff in P as [A C]. apply in_two_prod_ok in A; try assumption.
  apply normal_or_zero_ok in C; try assumption.
  assert (Flag : (co_is_zero xh || co_is_zero y = true <-> (B xh + B xl) * B y = 0)).
  { rewrite orb_true_iff, (is_zero_spec xh Fh), (is_zero_spec y Fy). split.
    - intros [Z|Z]; [rewrite Z, (lead_zero _ _ D Z) | rewrite Z]; ring.
    - intro Z. apply Rmult_integral in Z as [Z|Z]; [left | now right].
      apply (zero_word _ _ D Z). }
  destruct (co_admit _ _) as [e|r] eqn:E; [zero_refusal E Flag |].
  apply (admit_ok (3 / 2 * u ^ 2 + 4 * u ^ 3) _ _ _ r Flag) in E.
  { destruct E as [-> G].
    exact (conj D (conj Fy (conj W (conj A (conj C (conj eq_refl G)))))). }
  intros _. pose proof (mul_f64_ieee xh xl y Fh Fl Fy N Mh Ml My A C) as T.
  assert (U : forall v, at_most 508 v -> bnd 1 508 (B v))
    by (intros v Hv; unfold bnd, at_most in *; lra).
  destruct (mul_f64_64_ok 508 508 xh xl y Fh Fl Fy (U _ Mh) (U _ Ml) (U _ My)
              ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & Eq & _).
  pose proof (mul_f64_dw (B xh) (B xl) (B y) (B_fmt xh) (B_fmt xl) (B_fmt y) N A C) as Wd.
  rewrite <- Eq in Wd.
  destruct (mul_f64_64 xh xl y) as [zh zl]. cbn [fst snd] in *.
  destruct T as (X & Y & Q). split; [exact (conj X (conj Y Wd)) | exact Q].
Qed.

Theorem co_mul_ok xh xl yh yl :
  match co_mul xh xl yh yl with
  | inr z => dw xh xl /\ dw yh yl /\ Forall (at_most 508) [xh; xl; yh; yl] /\
      in_two_prod_domain (B xh) (B yh) /\ normal_or_zero (B xh * B yl) /\
      normal_or_zero (B xl * B yh) /\ z = mul64 xh xl yh yl /\
      good (5 * u ^ 2) ((B xh + B xl) * (B yh + B yl)) z
  | inl e => refusal e (dw xh xl /\ dw yh yl) False
      (~ Forall (at_most 508) [xh; xl; yh; yl])
      (~ (in_two_prod_domain (B xh) (B yh) /\ normal_or_zero (B xh * B yl) /\
          normal_or_zero (B xl * B yh))) False ((B xh + B xl) * (B yh + B yl))
  end.
Proof.
  unfold co_mul.
  destruct (checked_valid xh xl && checked_valid yh yl) eqn:V; cbn [negb].
  2:{ intros [Dx Dy]. apply valid_spec in Dx, Dy. rewrite Dx, Dy in V. discriminate. }
  apply andb_true_iff in V as [Dx Dy]. apply valid_spec in Dx, Dy.
  pose proof Dx as Dx'. destruct Dx' as (Fxh & Fxl & Nx).
  pose proof Dy as Dy'. destruct Dy' as (Fyh & Fyl & Ny).
  assert (F : Forall (fun w => finite w) [xh; xl; yh; yl]) by (repeat constructor; assumption).
  destruct (co_within (co_pow2 508) [xh; xl; yh; yl]) eqn:W; cbn [negb].
  2:{ intro H. apply within_k in H; [congruence | lia | assumption]. }
  apply within_k in W; [| lia | assumption].
  pose proof W as W'. inversion W' as [|? ? M1 R]; subst. inversion R as [|? ? M2 R2]; subst.
  inversion R2 as [|? ? M3 R3]; subst. inversion R3 as [|? ? M4 _]; subst.
  destruct (co_in_two_prod_domain xh yh && co_normal_or_zero xh yl
            && co_normal_or_zero xl yh) eqn:P; cbn [negb].
  2:{ intros (A & C & E). apply in_two_prod_ok in A; try assumption.
      apply normal_or_zero_ok in C; try assumption.
      apply normal_or_zero_ok in E; try assumption. rewrite A, C, E in P. discriminate. }
  apply andb_true_iff in P as [P E']. apply andb_true_iff in P as [A C].
  apply in_two_prod_ok in A; try assumption.
  apply normal_or_zero_ok in C; try assumption.
  apply normal_or_zero_ok in E'; try assumption.
  assert (Flag : (co_is_zero xh || co_is_zero yh = true
                  <-> (B xh + B xl) * (B yh + B yl) = 0)).
  { rewrite orb_true_iff, (is_zero_spec xh Fxh), (is_zero_spec yh Fyh). split.
    - intros [Z|Z]; [rewrite Z, (lead_zero _ _ Dx Z) | rewrite Z, (lead_zero _ _ Dy Z)]; ring.
    - intro Z. apply Rmult_integral in Z as [Z|Z]; [left | right].
      + apply (zero_word _ _ Dx Z).
      + apply (zero_word _ _ Dy Z). }
  destruct (co_admit _ _) as [e|r] eqn:E; [zero_refusal E Flag |].
  apply (admit_ok (5 * u ^ 2) _ _ _ r Flag) in E.
  { destruct E as [-> G].
    exact (conj Dx (conj Dy (conj W (conj A (conj C (conj E' (conj eq_refl G))))))). }
  intros _.
  pose proof (mul_ieee xh xl yh yl Fxh Fxl Nx Fyh Fyl Ny M1 M2 M3 M4 A C E') as T.
  assert (U : forall v, at_most 508 v -> bnd 1 508 (B v))
    by (intros v Hv; unfold bnd, at_most in *; lra).
  destruct (mul64_ok 508 xh xl yh yl Fxh Fxl Fyh Fyl (U _ M1) (U _ M2) (U _ M3) (U _ M4)
              ltac:(lia)) as (_ & _ & Eq).
  pose proof (mul_dw (B xh) (B xl) (B yh) (B yl) (B_fmt xh) (B_fmt xl) Nx
                (B_fmt yh) (B_fmt yl) Ny A C E') as Wd.
  rewrite <- Eq in Wd.
  destruct (mul64 xh xl yh yl) as [zh zl]. cbn [fst snd] in *.
  destruct T as (X & Y & Q). split; [exact (conj X (conj Y Wd)) |].
  assert (V : bpow radix2 (- prec) = u) by reflexivity. rewrite V in Q.
  simpl pow. rewrite !Rmult_1_r. now apply Rlt_le.
Qed.

Lemma finite_of_valid h l : checked_valid h l = true -> finite h /\ finite l.
Proof. apply checked_valid_finite. Qed.

Theorem co_div_f64_ok xh xl y :
  match co_div_f64 xh xl y with
  | inr z => dw xh xl /\ finite y /\ B y <> 0 /\ quotient_span [B xh; B xl; B y] /\
      z = div_f64_64 xh xl y /\ good (3 * u ^ 2) ((B xh + B xl) / B y) z
  | inl e => refusal e (dw xh xl /\ finite y) (B y = 0) False False
      (~ quotient_span [B xh; B xl; B y]) ((B xh + B xl) / B y)
  end.
Proof.
  unfold co_div_f64, co_valid_f64.
  destruct (checked_valid xh xl && is_finite 53 1024 y) eqn:V; cbn [negb].
  2:{ intros [D Fy]. apply valid_spec in D. rewrite D, Fy in V. discriminate. }
  apply andb_true_iff in V as [D Fy]. apply valid_spec in D.
  pose proof D as D'. destruct D' as (Fh & Fl & N).
  destruct (co_is_zero y) eqn:Zy; [now apply is_zero_spec in Zy |].
  apply is_zero_false in Zy; [| assumption].
  assert (F : Forall (fun w => finite w) [xh; xl; y]) by (repeat constructor; assumption).
  destruct (checked_quotient_range [xh; xl; y]) eqn:Q; cbn [negb].
  2:{ intro H. apply (quotient_range_ok _ F) in H. congruence. }
  apply (quotient_range_ok _ F) in Q.
  assert (Flag : (co_is_zero xh = true <-> (B xh + B xl) / B y = 0)).
  { rewrite (is_zero_spec xh Fh). split.
    - intro Z. rewrite Z, (lead_zero _ _ D Z). unfold Rdiv. ring.
    - intro Z. apply (zero_word _ _ D). apply Rmult_integral in Z as [Z|Z]; [exact Z |].
      exfalso. exact (Rinv_neq_0_compat _ Zy Z). }
  destruct (co_admit _ _) as [e|r] eqn:E; [zero_refusal E Flag |].
  apply (admit_ok (3 * u ^ 2) _ _ _ r Flag) in E.
  { destruct E as [-> G]. exact (conj D (conj Fy (conj Zy (conj Q (conj eq_refl G))))). }
  intros _. destruct Q as (L & H & HL & HH & Sp & R).
  inversion R as [|? ? R1 S]; subst. inversion S as [|? ? R2 S2]; subst.
  inversion S2 as [|? ? R3 _]; subst.
  pose proof (div_f64_ieee L H xh xl y HL HH Sp Fh Fl Fy N Zy R1 R2 R3) as T.
  assert (Ly : bpow radix2 (- L) <= Rabs (B y))
    by (destruct R3 as [Y0 | [Y0 _]]; [now elim Zy | exact Y0]).
  destruct (div_f64_64_ok L H xh xl y HL HH Sp Fh Fl Fy (range_bnd _ _ _ R1)
              (range_bnd _ _ _ R2) (range_bnd _ _ _ R3) Ly) as (_ & _ & Eq).
  pose proof (div_f64_dw L H (B xh) (B xl) (B y) HL HH Sp (B_fmt xh) (B_fmt xl) (B_fmt y)
                N Zy R1 R2 R3) as Wd.
  rewrite <- Eq in Wd.
  destruct (div_f64_64 xh xl y) as [zh zl]. cbn [fst snd] in *.
  destruct T as (X & Y & Q). split; [exact (conj X (conj Y Wd)) |].
  assert (V : bpow radix2 (- prec) = u) by reflexivity. rewrite V in Q.
  simpl pow. rewrite !Rmult_1_r. exact Q.
Qed.

Theorem co_div_ok xh xl yh yl :
  match co_div xh xl yh yl with
  | inr z => dw xh xl /\ dw yh yl /\ B yh <> 0 /\
      quotient_span [B xh; B xl; B yh; B yl] /\ z = div64 xh xl yh yl /\
      good (15 * u ^ 2 + 56 * u ^ 3) ((B xh + B xl) / (B yh + B yl)) z
  | inl e => refusal e (dw xh xl /\ dw yh yl) (B yh = 0) False False
      (~ quotient_span [B xh; B xl; B yh; B yl]) ((B xh + B xl) / (B yh + B yl))
  end.
Proof.
  unfold co_div.
  destruct (checked_valid xh xl && checked_valid yh yl) eqn:V; cbn [negb].
  2:{ intros [Dx Dy]. apply valid_spec in Dx, Dy. rewrite Dx, Dy in V. discriminate. }
  apply andb_true_iff in V as [Dx Dy]. apply valid_spec in Dx, Dy.
  pose proof Dx as Dx'. destruct Dx' as (Fxh & Fxl & Nx).
  pose proof Dy as Dy'. destruct Dy' as (Fyh & Fyl & Ny).
  destruct (co_is_zero yh) eqn:Zy; [now apply is_zero_spec in Zy |].
  apply is_zero_false in Zy; [| assumption].
  assert (Sy : B yh + B yl <> 0) by (intro Z; apply Zy; apply (zero_word _ _ Dy Z)).
  assert (F : Forall (fun w => finite w) [xh; xl; yh; yl]) by (repeat constructor; assumption).
  destruct (checked_quotient_range [xh; xl; yh; yl]) eqn:Q; cbn [negb].
  2:{ intro H. apply (quotient_range_ok _ F) in H. congruence. }
  apply (quotient_range_ok _ F) in Q.
  assert (Flag : (co_is_zero xh = true <-> (B xh + B xl) / (B yh + B yl) = 0)).
  { rewrite (is_zero_spec xh Fxh). split.
    - intro Z. rewrite Z, (lead_zero _ _ Dx Z). unfold Rdiv. ring.
    - intro Z. apply (zero_word _ _ Dx). apply Rmult_integral in Z as [Z|Z]; [exact Z |].
      exfalso. exact (Rinv_neq_0_compat _ Sy Z). }
  destruct (co_admit _ _) as [e|r] eqn:E; [zero_refusal E Flag |].
  apply (admit_ok (15 * u ^ 2 + 56 * u ^ 3) _ _ _ r Flag) in E.
  { destruct E as [-> G]. exact (conj Dx (conj Dy (conj Zy (conj Q (conj eq_refl G))))). }
  intros _. destruct Q as (L & H & HL & HH & Sp & R).
  inversion R as [|? ? R1 S]; subst. inversion S as [|? ? R2 S2]; subst.
  inversion S2 as [|? ? R3 S3]; subst. inversion S3 as [|? ? R4 _]; subst.
  pose proof (div_ieee L H xh xl yh yl HL HH Sp Fxh Fxl Nx Fyh Fyl Ny Zy R1 R2 R3 R4) as T.
  assert (Ly : bpow radix2 (- L) <= Rabs (B yh))
    by (destruct R3 as [Y0 | [Y0 _]]; [now elim Zy | exact Y0]).
  destruct (div64_ok L H xh xl yh yl HL HH Sp Fxh Fxl Fyh Fyl (range_bnd _ _ _ R1)
              (range_bnd _ _ _ R2) (range_bnd _ _ _ R3) (range_bnd _ _ _ R4) Ly)
    as (_ & _ & Eq).
  pose proof (div_dw L H (B xh) (B xl) (B yh) (B yl) HL HH Sp (B_fmt xh) (B_fmt xl) Nx
                (B_fmt yh) (B_fmt yl) Ny Zy R1 R2 R3 R4) as Wd.
  rewrite <- Eq in Wd.
  destruct (div64 xh xl yh yl) as [zh zl]. cbn [fst snd] in *.
  destruct T as (X & Y & Q). split; [exact (conj X (conj Y Wd)) | exact Q].
Qed.

(** The checked division proved here is [CheckedDivision.checked_divide]. *)
Theorem co_div_checked_divide xh xl yh yl :
  checked_divide xh xl yh yl =
  match co_div xh xl yh yl with inr z => Some z | inl _ => None end.
Proof.
  unfold checked_divide, co_div.
  destruct (checked_valid xh xl && checked_valid yh yl); cbn [negb]; [| reflexivity].
  unfold co_is_zero. destruct (checked_float_eq yh checked_zero); [reflexivity |].
  destruct (checked_quotient_range [xh; xl; yh; yl]); cbn [negb]; [| reflexivity].
  destruct (div64 xh xl yh yl) as [zh zl]. unfold checked_admit, co_admit, co_is_zero.
  cbn [fst snd]. destruct (checked_float_eq xh checked_zero && _); reflexivity.
Qed.
