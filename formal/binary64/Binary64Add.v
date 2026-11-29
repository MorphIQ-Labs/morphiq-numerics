(** Double-word addition in binary64, with gradual underflow, meets the bounds
    Muller and Rideau prove in the unbounded-exponent model.

    Every rounding in 2Sum, Fast2Sum, DWPlusFP and AccurateDWPlusDW rounds a sum
    or difference of two binary64 numbers. Such a value rounds identically in
    binary64 (Flocq's FLT model: radix 2, precision 53, minimum exponent -1074)
    and in the unbounded model (FLX): above 2^-1022 the two roundings coincide
    (Flocq's [round_FLT_FLX]), and below it the exact sum is itself a binary64
    number ([FLT_format_plus_small]) and so is returned unchanged by both. So the
    binary64 computation equals the unbounded one step by step, and the vendored
    theorems apply. Overflow is outside both models; the library states input
    magnitudes that exclude it (docs/double-word.md). *)

From Coq Require Import Reals ZArith Lia Lra.
From Flocq Require Import Core Plus_error.
From Double Require Import DWPlus F2Sum F2SumFLX.

Open Scope R_scope.

Definition prec : Z := 53.
Definition emin : Z := -1074.
Definition ne (n : Z) : bool := negb (Z.even n).

#[export] Instance prec_gt_0 : Prec_gt_0 prec.
Proof. unfold Prec_gt_0, prec; lia. Qed.

Notation fmtF := (generic_format radix2 (FLT_exp emin prec)).
Notation fmtX := (generic_format radix2 (FLX_exp prec)).
Notation rndF := (round radix2 (FLT_exp emin prec) (Znearest ne)).
Notation rndX := (round radix2 (FLX_exp prec) (Znearest ne)).

Lemma fmtF_rnd x : fmtF (rndF x).
Proof. apply generic_format_round; auto with typeclass_instances. Qed.

Lemma fmtF_fmtX x : fmtF x -> fmtX x.
Proof. apply generic_format_FLX_FLT. Qed.

(** A sum of two binary64 numbers rounds alike in both models. *)
Lemma sum_round a b : fmtF a -> fmtF b -> rndF (a + b) = rndX (a + b).
Proof.
  intros Fa Fb.
  destruct (Rle_or_lt (bpow radix2 (emin + prec - 1)) (Rabs (a + b))) as [H | H].
  - now apply round_FLT_FLX.
  - assert (Fs : fmtF (a + b)).
    { apply FLT_format_plus_small; auto with typeclass_instances.
      apply Rlt_le, Rlt_le_trans with (1 := H).
      apply bpow_le; unfold emin, prec; lia. }
    rewrite round_generic by auto with typeclass_instances.
    rewrite round_generic; auto with typeclass_instances.
    now apply fmtF_fmtX.
Qed.

Lemma diff_round a b : fmtF a -> fmtF b -> rndF (a - b) = rndX (a - b).
Proof.
  intros Fa Fb. unfold Rminus.
  apply sum_round; [exact Fa | now apply generic_format_opp].
Qed.

(** The binary64 algorithms, as the Rust functions compute them. *)
Definition two_sum (a b : R) : R * R :=
  let s := rndF (a + b) in
  let a' := rndF (s - b) in
  let b' := rndF (s - a') in
  let da := rndF (a - a') in
  let db := rndF (b - b') in
  (s, rndF (da + db)).

Definition fast_two_sum (a b : R) : R * R :=
  let s := rndF (a + b) in
  (s, rndF (b - rndF (s - a))).

Definition add_f64 (xh xl y : R) : R * R :=
  let '(sh, sl) := two_sum xh y in
  fast_two_sum sh (rndF (xl + sl)).

Definition add (xh xl yh yl : R) : R * R :=
  let '(sh, sl) := two_sum xh yh in
  let '(th, tl) := two_sum xl yl in
  let '(vh, vl) := fast_two_sum sh (rndF (sl + th)) in
  fast_two_sum vh (rndF (tl + vl)).

(** Each equals its unbounded-model counterpart on binary64 inputs. *)
Lemma two_sum_eq a b : fmtF a -> fmtF b ->
  two_sum a b = (TwoSum_sum prec ne a b, TwoSum_err prec ne a b).
Proof.
  intros Fa Fb. unfold two_sum, TwoSum_sum, TwoSum_err, TwoSum; simpl.
  rewrite (sum_round a b Fa Fb).
  assert (Fs : fmtF (rndX (a + b))) by (rewrite <- (sum_round a b Fa Fb); apply fmtF_rnd).
  rewrite (diff_round _ b Fs Fb).
  assert (Fa' : fmtF (rndX (rndX (a + b) - b))) by (rewrite <- (diff_round _ b Fs Fb); apply fmtF_rnd).
  rewrite (diff_round _ _ Fs Fa').
  rewrite (diff_round a _ Fa Fa').
  assert (Fb' : fmtF (rndX (rndX (a + b) - rndX (rndX (a + b) - b))))
    by (rewrite <- (diff_round _ _ Fs Fa'); apply fmtF_rnd).
  rewrite (diff_round b _ Fb Fb').
  rewrite sum_round; [reflexivity | | ].
  - rewrite <- (diff_round a _ Fa Fa'); apply fmtF_rnd.
  - rewrite <- (diff_round b _ Fb Fb'); apply fmtF_rnd.
Qed.

Lemma fast_two_sum_eq a b : fmtF a -> fmtF b ->
  fast_two_sum a b = F2Sum.Fast2Sum prec ne a b.
Proof.
  intros Fa Fb. unfold fast_two_sum, F2Sum.Fast2Sum, F2SumFLX.Fast2Sum; simpl.
  rewrite (sum_round a b Fa Fb).
  assert (Fs : fmtF (rndX (a + b))) by (rewrite <- (sum_round a b Fa Fb); apply fmtF_rnd).
  rewrite (diff_round _ a Fs Fa).
  rewrite diff_round; [reflexivity | exact Fb | ].
  rewrite <- (diff_round _ a Fs Fa); apply fmtF_rnd.
Qed.

Lemma two_sum_fmt a b : fmtF a -> fmtF b ->
  fmtF (TwoSum_sum prec ne a b) /\ fmtF (TwoSum_err prec ne a b).
Proof.
  intros Fa Fb. pose proof (two_sum_eq a b Fa Fb) as E.
  unfold two_sum in E. injection E; intros E2 E1.
  rewrite <- E1, <- E2. split; apply fmtF_rnd.
Qed.

Lemma fast_two_sum_fmt a b : fmtF a -> fmtF b ->
  fmtF (fst (F2Sum.Fast2Sum prec ne a b)) /\ fmtF (snd (F2Sum.Fast2Sum prec ne a b)).
Proof.
  intros Fa Fb. rewrite <- (fast_two_sum_eq a b Fa Fb).
  unfold fast_two_sum; simpl. split; apply fmtF_rnd.
Qed.

(** Fast2Sum is exact when [|b| <= |a|], so its result is a double-word number. *)
Lemma fast_two_sum_dw a b : fmtF a -> fmtF b -> Rabs b <= Rabs a ->
  let '(s, t) := fast_two_sum a b in s = rndF (s + t).
Proof.
  intros Fa Fb H.
  pose proof (@F2Sum.F2Sum_correct_abs prec (ltac:(unfold prec; lia)) ne
                (ltac:(intros x; apply round_NE_opp)) (ltac:(simpl; lia))
                a b (fmtF_fmtX a Fa) (fmtF_fmtX b Fb) H) as C.
  pose proof (@F2Sum.F2Sum_correct_DW prec (ltac:(unfold prec; lia)) ne a b C) as D. cbv zeta in D.
  destruct (fast_two_sum_fmt a b Fa Fb) as [Fs Ft].
  rewrite (fast_two_sum_eq a b Fa Fb).
  destruct (F2Sum.Fast2Sum prec ne a b) as [s t]. cbn [fst snd] in *.
  destruct D as [_ D]. rewrite (sum_round _ _ Fs Ft). exact D.
Qed.

(** A binary64 double-word number is a double-word number of the unbounded model. *)
Lemma dw_of_binary64 xh xl : fmtF xh -> fmtF xl -> xh = rndF (xh + xl) ->
  double_word prec ne xh xl.
Proof.
  intros Fh Fl E. split; [split; now apply fmtF_fmtX | ].
  rewrite <- (sum_round xh xl Fh Fl). exact E.
Qed.

Theorem add_f64_bound xh xl y : fmtF xh -> fmtF xl -> fmtF y -> xh = rndF (xh + xl) ->
  let '(zh, zl) := add_f64 xh xl y in
  Rabs ((zh + zl - (xh + xl + y)) / (xh + xl + y)) <= 2 * bpow radix2 (- prec) ^ 2.
Proof.
  intros Fh Fl Fy E.
  pose proof (@DWPlusFP_bound prec (ltac:(unfold prec; lia)) ne eq_refl
                (ltac:(unfold prec; lia)) xh xl y (fmtF_fmtX y Fy) (dw_of_binary64 xh xl Fh Fl E)) as B.
  unfold relative_errorDWFP in B. unfold add_f64.
  rewrite (two_sum_eq xh y Fh Fy).
  destruct (two_sum_fmt xh y Fh Fy) as [Fsh Fsl].
  rewrite (sum_round xl _ Fl Fsl).
  assert (Fv : fmtF (rndX (xl + TwoSum_err prec ne xh y)))
    by (rewrite <- (sum_round xl _ Fl Fsl); apply fmtF_rnd).
  rewrite (fast_two_sum_eq _ _ Fsh Fv).
  destruct (F2Sum.Fast2Sum prec ne _ _) eqn:Z; simpl in B. exact B.
Qed.

(** [add_f64]'s result is itself a double-word number, so it can feed the next
    double-word operation. *)
Theorem add_f64_dw xh xl y : fmtF xh -> fmtF xl -> fmtF y -> xh = rndF (xh + xl) ->
  let '(zh, zl) := add_f64 xh xl y in zh = rndF (zh + zl).
Proof.
  intros Fh Fl Fy E.
  destruct (@DWPlusFP_correct prec (ltac:(unfold prec; lia)) ne eq_refl
              (ltac:(unfold prec; lia)) xh xl y (fmtF_fmtX y Fy) (dw_of_binary64 xh xl Fh Fl E)) as [_ D].
  unfold add_f64.
  rewrite (two_sum_eq xh y Fh Fy).
  destruct (two_sum_fmt xh y Fh Fy) as [Fsh Fsl].
  rewrite (sum_round xl _ Fl Fsl).
  assert (Fv : fmtF (rndX (xl + TwoSum_err prec ne xh y)))
    by (rewrite <- (sum_round xl _ Fl Fsl); apply fmtF_rnd).
  destruct (fast_two_sum_fmt _ _ Fsh Fv) as [Fzh Fzl].
  rewrite (fast_two_sum_eq _ _ Fsh Fv).
  set (F := F2Sum.Fast2Sum prec ne (TwoSum_sum prec ne xh y) (rndX (xl + TwoSum_err prec ne xh y))) in *.
  assert (D' : double_word prec ne (fst F) (snd F)) by exact D.
  clearbody F. destruct F as [zh zl]. cbn [fst snd] in D', Fzh, Fzl.
  destruct D' as [_ Dz]. rewrite (sum_round _ _ Fzh Fzl). exact Dz.
Qed.

Theorem add_bound xh xl yh yl :
  fmtF xh -> fmtF xl -> xh = rndF (xh + xl) ->
  fmtF yh -> fmtF yl -> yh = rndF (yh + yl) ->
  xh + xl + (yh + yl) <> 0 ->
  let '(zh, zl) := add xh xl yh yl in
  Rabs ((zh + zl - (xh + xl + (yh + yl))) / (xh + xl + (yh + yl)))
    <= 3 * bpow radix2 (- prec) ^ 2 / (1 - 4 * bpow radix2 (- prec)).
Proof.
  intros Fxh Fxl Ex Fyh Fyl Ey Hn.
  pose proof (@DWPlusDW_relerr_bound prec (ltac:(unfold prec; lia)) ne eq_refl
                (ltac:(unfold prec; lia)) xh xl yh yl
                (dw_of_binary64 xh xl Fxh Fxl Ex) (dw_of_binary64 yh yl Fyh Fyl Ey) Hn) as B.
  unfold relative_errorDWDW in B. unfold add.
  rewrite (two_sum_eq xh yh Fxh Fyh), (two_sum_eq xl yl Fxl Fyl).
  destruct (two_sum_fmt xh yh Fxh Fyh) as [Fsh Fsl].
  destruct (two_sum_fmt xl yl Fxl Fyl) as [Fth Ftl].
  rewrite (sum_round _ _ Fsl Fth).
  assert (Fc : fmtF (rndX (TwoSum_err prec ne xh yh + TwoSum_sum prec ne xl yl)))
    by (rewrite <- (sum_round _ _ Fsl Fth); apply fmtF_rnd).
  rewrite (fast_two_sum_eq _ _ Fsh Fc).
  destruct (fast_two_sum_fmt _ _ Fsh Fc) as [Fvh Fvl].
  set (V := F2Sum.Fast2Sum prec ne (TwoSum_sum prec ne xh yh)
              (rndX (TwoSum_err prec ne xh yh + TwoSum_sum prec ne xl yl))) in *.
  destruct V as [vh vl]. cbn [fst snd] in Fvh, Fvl, B. cbv beta iota.
  rewrite (sum_round _ _ Ftl Fvl).
  assert (Fw : fmtF (rndX (TwoSum_err prec ne xl yl + vl)))
    by (rewrite <- (sum_round _ _ Ftl Fvl); apply fmtF_rnd).
  rewrite (fast_two_sum_eq _ _ Fvh Fw).
  set (Z := F2Sum.Fast2Sum prec ne vh (rndX (TwoSum_err prec ne xl yl + vl))) in *.
  destruct Z as [zh zl]. exact B.
Qed.

(** [add]'s result is a double-word number when [x]'s leading word is in
    [[1, 2 − 2u]] and [y]'s is no larger: Muller and Rideau's normalized case,
    which their proof reaches by scaling. *)
Theorem add_dw xh xl yh yl :
  fmtF xh -> fmtF xl -> xh = rndF (xh + xl) ->
  fmtF yh -> fmtF yl -> yh = rndF (yh + yl) ->
  xh + xl + (yh + yl) <> 0 -> Rabs yh <= Rabs xh -> xh + yh <> 0 ->
  1 <= xh <= 2 - 2 * bpow radix2 (- prec) ->
  let '(zh, zl) := add xh xl yh yl in zh = rndF (zh + zl).
Proof.
  intros Fxh Fxl Ex Fyh Fyl Ey Hn Hy Hs Hx.
  destruct (@DWPlusDW_relerr_bound_pre prec (ltac:(unfold prec; lia)) ne eq_refl
              (ltac:(unfold prec; lia)) xh xl yh yl
              (dw_of_binary64 xh xl Fxh Fxl Ex) (dw_of_binary64 yh yl Fyh Fyl Ey) Hn Hy Hs
              ltac:(lra) ltac:(lra) (proj1 Hx) ltac:(lra)) as [D _].
  unfold add.
  rewrite (two_sum_eq xh yh Fxh Fyh), (two_sum_eq xl yl Fxl Fyl).
  destruct (two_sum_fmt xh yh Fxh Fyh) as [Fsh Fsl].
  destruct (two_sum_fmt xl yl Fxl Fyl) as [Fth Ftl].
  rewrite (sum_round _ _ Fsl Fth).
  assert (Fc : fmtF (rndX (TwoSum_err prec ne xh yh + TwoSum_sum prec ne xl yl)))
    by (rewrite <- (sum_round _ _ Fsl Fth); apply fmtF_rnd).
  rewrite (fast_two_sum_eq _ _ Fsh Fc).
  destruct (fast_two_sum_fmt _ _ Fsh Fc) as [Fvh Fvl].
  set (V := F2Sum.Fast2Sum prec ne (TwoSum_sum prec ne xh yh)
              (rndX (TwoSum_err prec ne xh yh + TwoSum_sum prec ne xl yl))) in *.
  assert (D1 : double_word prec ne
     (fst (F2Sum.Fast2Sum prec ne (fst V) (rndX (TwoSum_err prec ne xl yl + snd V))))
     (snd (F2Sum.Fast2Sum prec ne (fst V) (rndX (TwoSum_err prec ne xl yl + snd V))))) by exact D.
  clearbody V. destruct V as [vh vl]. cbn [fst snd] in Fvh, Fvl, D1. cbv beta iota.
  rewrite (sum_round _ _ Ftl Fvl).
  assert (Fw : fmtF (rndX (TwoSum_err prec ne xl yl + vl)))
    by (rewrite <- (sum_round _ _ Ftl Fvl); apply fmtF_rnd).
  destruct (fast_two_sum_fmt _ _ Fvh Fw) as [Fzh Fzl].
  rewrite (fast_two_sum_eq _ _ Fvh Fw).
  set (Z := F2Sum.Fast2Sum prec ne vh (rndX (TwoSum_err prec ne xl yl + vl))) in *.
  clearbody Z. destruct Z as [zh zl]. cbn [fst snd] in D1, Fzh, Fzl.
  destruct D1 as [_ Dz]. rewrite (sum_round _ _ Fzh Fzl). exact Dz.
Qed.

Lemma round_NE_opp_ne x : rndF (- x) = - rndF x.
Proof.
  assert (Hne : ne = fun n => negb (Z.even n)) by reflexivity.
  rewrite Hne. apply round_NE_opp.
Qed.

(** [sub] is [add] of the exact negation. Negating both words keeps a binary64
    double-word number one, since round-to-nearest-even is symmetric. *)
Definition sub (xh xl yh yl : R) : R * R := add xh xl (- yh) (- yl).

Lemma dw_opp yh yl : yh = rndF (yh + yl) -> - yh = rndF (- yh + - yl).
Proof.
  intros E.
  replace (- yh + - yl) with (- (yh + yl)) by ring.
  rewrite round_NE_opp_ne. now rewrite <- E.
Qed.

Theorem sub_bound xh xl yh yl :
  fmtF xh -> fmtF xl -> xh = rndF (xh + xl) ->
  fmtF yh -> fmtF yl -> yh = rndF (yh + yl) ->
  xh + xl - (yh + yl) <> 0 ->
  let '(zh, zl) := sub xh xl yh yl in
  Rabs ((zh + zl - (xh + xl - (yh + yl))) / (xh + xl - (yh + yl)))
    <= 3 * bpow radix2 (- prec) ^ 2 / (1 - 4 * bpow radix2 (- prec)).
Proof.
  intros Fxh Fxl Ex Fyh Fyl Ey Hn.
  replace (xh + xl - (yh + yl)) with (xh + xl + (- yh + - yl)) in * by ring.
  apply add_bound; auto using generic_format_opp, dw_opp.
Qed.

(** * Every sum's result is a double-word number

    Muller and Rideau state this for the normalized case; their reductions of
    the bound to that case, by commutation, negation and scaling, carry the
    property too. *)

Lemma round_bpow_flx v e : rndX (v * bpow radix2 e) = rndX v * bpow radix2 e.
Proof.
  destruct (Req_dec v 0) as [-> | N].
  { now rewrite Rmult_0_l, (round_0 radix2 (FLX_exp prec) (Znearest ne)), Rmult_0_l. }
  unfold round, F2R. cbn [Fnum Fexp].
  assert (C : cexp radix2 (FLX_exp prec) (v * bpow radix2 e)
              = (cexp radix2 (FLX_exp prec) v + e)%Z).
  { unfold cexp, FLX_exp. rewrite mag_mult_bpow by exact N. lia. }
  rewrite C, bpow_plus.
  replace (scaled_mantissa radix2 (FLX_exp prec) (v * bpow radix2 e))
    with (scaled_mantissa radix2 (FLX_exp prec) v).
  - ring.
  - unfold scaled_mantissa. rewrite C, Rmult_assoc, <- bpow_plus.
    f_equal. f_equal. ring.
Qed.

(** [add] with every rounding in the unbounded model. *)
Definition add_unbounded (xh xl yh yl : R) : R * R :=
  let V := F2Sum.Fast2Sum prec ne (TwoSum_sum prec ne xh yh)
             (rndX (TwoSum_err prec ne xh yh + TwoSum_sum prec ne xl yl)) in
  F2Sum.Fast2Sum prec ne (fst V) (rndX (TwoSum_err prec ne xl yl + snd V)).

(** A map that distributes over sums and differences and commutes with
    rounding commutes with the addition: negation, and scaling by [2^e]. *)
Lemma add_unbounded_map (f : R -> R) :
  (forall a b, f a + f b = f (a + b)) -> (forall a b, f a - f b = f (a - b)) ->
  (forall v, rndX (f v) = f (rndX v)) ->
  forall xh xl yh yl,
    add_unbounded (f xh) (f xl) (f yh) (f yl) =
    (f (fst (add_unbounded xh xl yh yl)), f (snd (add_unbounded xh xl yh yl))).
Proof.
  intros P M Rn xh xl yh yl.
  unfold add_unbounded, TwoSum_sum, TwoSum_err, TwoSum, F2Sum.Fast2Sum, F2SumFLX.Fast2Sum.
  cbn [fst snd].
  repeat (rewrite ?P, ?M, ?Rn). reflexivity.
Qed.

Lemma add_unbounded_dw_pos xh xl yh yl :
  double_word prec ne xh xl -> double_word prec ne yh yl ->
  xh + xl + (yh + yl) <> 0 -> Rabs yh <= Rabs xh -> xh + yh <> 0 -> 0 < xh ->
  double_word prec ne (fst (add_unbounded xh xl yh yl)) (snd (add_unbounded xh xl yh yl)).
Proof.
  intros Dx Dy Hn Hy Hs Hx.
  pose proof Dx as [[Fxh Fxl] _]. pose proof Dy as [[Fyh Fyl] _].
  destruct (@scale_generic_12 prec xh Fxh Hx) as [e Hxs].
  set (f := fun v => v * bpow radix2 e).
  assert (P : forall a b, f a + f b = f (a + b)) by (intros; unfold f; ring).
  assert (M : forall a b, f a - f b = f (a - b)) by (intros; unfold f; ring).
  assert (Rn : forall v, rndX (f v) = f (rndX v)).
  { intro v. unfold f. apply round_bpow_flx. }
  assert (E : 0 < bpow radix2 e) by apply bpow_gt_0.
  assert (S : double_word prec ne (fst (add_unbounded (f xh) (f xl) (f yh) (f yl)))
                (snd (add_unbounded (f xh) (f xl) (f yh) (f yl)))).
  { assert (Dsx : double_word prec ne (f xh) (f xl)) by (apply (@DW_S prec (ltac:(unfold prec; lia)) ne); assumption).
    assert (Dsy : double_word prec ne (f yh) (f yl)) by (apply (@DW_S prec (ltac:(unfold prec; lia)) ne); assumption).
    assert (N1 : f xh + f xl + (f yh + f yl) <> 0).
    { rewrite !P. unfold f. apply Rmult_integral_contrapositive_currified; lra. }
    assert (N2 : Rabs (f yh) <= Rabs (f xh)).
    { unfold f. rewrite !Rabs_mult. apply Rmult_le_compat_r; [apply Rabs_pos | exact Hy]. }
    assert (N3 : f xh + f yh <> 0).
    { rewrite P. unfold f. apply Rmult_integral_contrapositive_currified; lra. }
    assert (N4 : 0 < f xh) by (unfold f; now apply Rmult_lt_0_compat).
    destruct (@DWPlusDW_relerr_bound_pre prec (ltac:(unfold prec; lia)) ne eq_refl
                (ltac:(unfold prec; lia)) (f xh) (f xl) (f yh) (f yl) Dsx Dsy N1 N2 N3
                ltac:(lra) N4 (proj1 Hxs) (proj2 Hxs)) as [D _].
    exact D. }
  rewrite (add_unbounded_map f P M Rn) in S. cbn [fst snd] in S.
  apply (@DW_S prec (ltac:(unfold prec; lia)) ne _ _ (- e)%Z) in S. unfold f in S.
  rewrite !Rmult_assoc, <- !bpow_plus, !Z.add_opp_diag_r, !Rmult_1_r in S. exact S.
Qed.

Lemma double_word_zero_lead h l : double_word prec ne h l -> h = 0 -> l = 0.
Proof.
  intros [[_ Fl] E] Z. rewrite Z, Rplus_0_l in E.
  rewrite round_generic in E; auto with typeclass_instances.
Qed.

Lemma add_unbounded_dw xh xl yh yl :
  double_word prec ne xh xl -> double_word prec ne yh yl ->
  xh + xl + (yh + yl) <> 0 ->
  double_word prec ne (fst (add_unbounded xh xl yh yl)) (snd (add_unbounded xh xl yh yl)).
Proof.
  intros Dx Dy Hn.
  assert (Ordered : forall xh xl yh yl,
    double_word prec ne xh xl -> double_word prec ne yh yl ->
    xh + xl + (yh + yl) <> 0 -> Rabs yh <= Rabs xh ->
    double_word prec ne (fst (add_unbounded xh xl yh yl)) (snd (add_unbounded xh xl yh yl))).
  { clear. intros xh xl yh yl Dx Dy Hn Hy.
    pose proof Dx as [[Fxh Fxl] _]. pose proof Dy as [[Fyh Fyl] _].
    destruct (Req_dec xh 0) as [X0 | X0].
    { exfalso. apply Hn.
      assert (Y0 : yh = 0).
      { rewrite X0, Rabs_R0 in Hy. destruct (Req_dec yh 0) as [Q | Q]; [exact Q |].
        pose proof (Rabs_pos_lt yh Q). lra. }
      rewrite X0, Y0, (double_word_zero_lead _ _ Dx X0), (double_word_zero_lead _ _ Dy Y0). ring. }
    destruct (Req_dec (xh + yh) 0) as [S0 | S0].
    { (* The leading words cancel: the result is 2Sum of the trailing words. *)
      pose proof (@DW_TwoSum prec (ltac:(unfold prec; lia)) ne eq_refl xl yl Fxl Fyl) as T.
      assert (R0 : rndX 0 = 0) by apply (round_0 radix2 (FLX_exp prec) (Znearest ne)).
      assert (Id : forall v, fmtX v -> rndX v = v)
        by (intros v Fv; apply round_generic; auto with typeclass_instances).
      pose proof T as [[Fs Ft] Es].
      assert (Sh : TwoSum_sum prec ne xh yh = 0).
      { unfold TwoSum_sum, TwoSum. cbn [fst]. now rewrite S0. }
      assert (Sl : TwoSum_err prec ne xh yh = 0).
      { unfold TwoSum_err, TwoSum. cbn [snd]. rewrite S0, R0.
        assert (A : rndX (0 - yh) = - yh).
        { rewrite Rminus_0_l. apply Id. now apply generic_format_opp. }
        rewrite A. assert (C : rndX (0 - - yh) = yh).
        { replace (0 - - yh) with yh by ring. now apply Id. }
        rewrite C. replace (xh - - yh) with 0 by lra. rewrite R0.
        replace (yh - yh) with 0 by ring. now rewrite R0, Rplus_0_l, R0. }
      set (s := TwoSum_sum prec ne xl yl) in *.
      set (t := TwoSum_err prec ne xl yl) in *.
      assert (V : F2Sum.Fast2Sum prec ne 0 (rndX (0 + s)) = (s, 0)).
      { rewrite Rplus_0_l, (Id s Fs).
        unfold F2Sum.Fast2Sum, F2SumFLX.Fast2Sum.
        rewrite Rplus_0_l, (Id s Fs), Rminus_0_r, (Id s Fs).
        replace (s - s) with 0 by ring. now rewrite R0. }
      assert (W : F2Sum.Fast2Sum prec ne s (rndX (t + 0)) = (s, t)).
      { rewrite Rplus_0_r, (Id t Ft).
        unfold F2Sum.Fast2Sum, F2SumFLX.Fast2Sum. rewrite <- Es.
        replace (s - s) with 0 by ring. rewrite R0, Rminus_0_r, (Id t Ft). reflexivity. }
      unfold add_unbounded. rewrite Sh, Sl. fold s t. rewrite V. cbn [fst snd]. rewrite W.
      exact T. }
    destruct (Rlt_or_le 0 xh) as [Pos | Neg].
    { now apply add_unbounded_dw_pos. }
    set (f := fun v => - v).
    assert (P : forall a b, f a + f b = f (a + b)) by (intros; unfold f; ring).
    assert (M : forall a b, f a - f b = f (a - b)) by (intros; unfold f; ring).
    assert (Rn : forall v, rndX (f v) = f (rndX v)).
    { intro v. unfold f. assert (Hne : ne = fun n => negb (Z.even n)) by reflexivity.
      rewrite Hne. apply round_NE_opp. }
    assert (S : double_word prec ne (fst (add_unbounded (f xh) (f xl) (f yh) (f yl)))
                  (snd (add_unbounded (f xh) (f xl) (f yh) (f yl)))).
    { apply add_unbounded_dw_pos; try (apply DW_asym; [reflexivity | assumption]);
        unfold f; try (rewrite !Rabs_Ropp; exact Hy); try lra. }
    rewrite (add_unbounded_map f P M Rn) in S. cbn [fst snd] in S.
    apply DW_asym in S; [| reflexivity]. unfold f in S. now rewrite !Ropp_involutive in S. }
  destruct (Rle_or_lt (Rabs yh) (Rabs xh)) as [H | H]; [now apply Ordered |].
  pose proof Dx as [[Fxh Fxl] _]. pose proof Dy as [[Fyh Fyl] _].
  assert (C : add_unbounded xh xl yh yl = add_unbounded yh yl xh xl).
  { unfold add_unbounded, TwoSum_sum, TwoSum_err.
    now rewrite (@TwoSumC prec (ltac:(unfold prec; lia)) ne eq_refl xh yh Fxh Fyh),
      (@TwoSumC prec (ltac:(unfold prec; lia)) ne eq_refl xl yl Fxl Fyl). }
  rewrite C. apply Ordered; try assumption; [| lra].
  replace (yh + yl + (xh + xl)) with (xh + xl + (yh + yl)) by ring. exact Hn.
Qed.

Lemma add_unbounded_eq xh xl yh yl :
  fmtF xh -> fmtF xl -> fmtF yh -> fmtF yl ->
  add xh xl yh yl = add_unbounded xh xl yh yl.
Proof.
  intros Fxh Fxl Fyh Fyl. unfold add, add_unbounded.
  rewrite (two_sum_eq xh yh Fxh Fyh), (two_sum_eq xl yl Fxl Fyl).
  destruct (two_sum_fmt xh yh Fxh Fyh) as [Fsh Fsl].
  destruct (two_sum_fmt xl yl Fxl Fyl) as [Fth Ftl].
  rewrite (sum_round _ _ Fsl Fth).
  assert (Fc : fmtF (rndX (TwoSum_err prec ne xh yh + TwoSum_sum prec ne xl yl)))
    by (rewrite <- (sum_round _ _ Fsl Fth); apply fmtF_rnd).
  rewrite (fast_two_sum_eq _ _ Fsh Fc).
  destruct (fast_two_sum_fmt _ _ Fsh Fc) as [Fvh Fvl].
  set (V := F2Sum.Fast2Sum prec ne (TwoSum_sum prec ne xh yh)
              (rndX (TwoSum_err prec ne xh yh + TwoSum_sum prec ne xl yl))) in *.
  clearbody V. destruct V as [vh vl]. cbn [fst snd] in Fvh, Fvl |- *.
  rewrite (sum_round _ _ Ftl Fvl).
  assert (Fw : fmtF (rndX (TwoSum_err prec ne xl yl + vl)))
    by (rewrite <- (sum_round _ _ Ftl Fvl); apply fmtF_rnd).
  now rewrite (fast_two_sum_eq _ _ Fvh Fw).
Qed.

Lemma add_fmt xh xl yh yl :
  fmtF (fst (add xh xl yh yl)) /\ fmtF (snd (add xh xl yh yl)).
Proof.
  unfold add. destruct (two_sum xh yh) as [sh sl]. destruct (two_sum xl yl) as [th tl].
  destruct (fast_two_sum sh (rndF (sl + th))) as [vh vl].
  unfold fast_two_sum. split; apply fmtF_rnd.
Qed.

Theorem add_dw_all xh xl yh yl :
  fmtF xh -> fmtF xl -> xh = rndF (xh + xl) ->
  fmtF yh -> fmtF yl -> yh = rndF (yh + yl) ->
  xh + xl + (yh + yl) <> 0 ->
  let '(zh, zl) := add xh xl yh yl in zh = rndF (zh + zl).
Proof.
  intros Fxh Fxl Ex Fyh Fyl Ey Hn.
  pose proof (add_unbounded_dw xh xl yh yl (dw_of_binary64 xh xl Fxh Fxl Ex)
                (dw_of_binary64 yh yl Fyh Fyl Ey) Hn) as D.
  rewrite <- add_unbounded_eq in D by assumption.
  destruct (add_fmt xh xl yh yl) as [Fh Fl].
  destruct (add xh xl yh yl) as [zh zl]. cbn [fst snd] in *.
  destruct D as [_ D]. rewrite (sum_round _ _ Fh Fl). exact D.
Qed.
