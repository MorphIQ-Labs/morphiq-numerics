(** The error-free product on lanes (docs/lanes.md §2).

    A lane's [two_prod] takes the error term as one fused multiply-add,
    [RN(a·b − p)], on a backend that has one, and as Dekker's operations
    otherwise. [two_prod64] (IEEE64Mul.v) is Dekker's. On the domain where
    Dekker's product is exact, the two are the same word, the sign of a zero
    error included. *)

From Coq Require Import Reals ZArith Lia Lra Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Flocq.Pff Require Import Pff2Flocq.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Mul IEEE64Eft Binary64Mul Grid RoundingGaps LaneModel LaneDecide.
Require TwoProdBinary64.

Open Scope R_scope.

(** * Signs *)

Lemma fin_sign (x : f64) : finite x -> B x <> 0 -> (Bsign 53 1024 x = true <-> B x < 0).
Proof.
  intros F N. destruct x as [s | s | s pl H | s m e H]; simpl in F; try discriminate.
  - exfalso. apply N. reflexivity.
  - unfold B2R, F2R. cbn [Fnum Fexp]. pose proof (bpow_gt_0 radix2 e) as P.
    destruct s; cbn [Bsign cond_Zopp Z.opp].
    + assert (IZR (Z.neg m) < 0) by exact (IZR_lt (Z.neg m) 0 (Pos2Z.neg_is_neg m)). split; [intros _; nra | reflexivity].
    + assert (0 < IZR (Z.pos m)) by exact (IZR_lt 0 (Z.pos m) (Pos2Z.is_pos m)). split; [discriminate | intros H1; nra].
Qed.

Lemma tiny_ne_zero (r : R) : bpow radix2 (-1074) <= Rabs r -> rndF r <> 0.
Proof.
  intros H.
  assert (Fb : fmtF (bpow radix2 (-1074))) by (apply generic_format_bpow; unfold FLT_exp, emin, prec; lia).
  destruct (Rle_or_lt 0 r) as [P | N].
  - rewrite Rabs_pos_eq in H by exact P.
    assert (bpow radix2 (-1074) <= rndF r).
    { apply round_ge_generic; [typeclasses eauto | typeclasses eauto | exact Fb | exact H]. }
    pose proof (bpow_gt_0 radix2 (-1074)). lra.
  - rewrite Rabs_left in H by exact N.
    assert (rndF r <= - bpow radix2 (-1074)).
    { apply round_le_generic; [typeclasses eauto | typeclasses eauto | apply generic_format_opp; exact Fb | lra]. }
    pose proof (bpow_gt_0 radix2 (-1074)). lra.
Qed.

Lemma on_grid_f64 (x : f64) : on_grid (-1074) (B x).
Proof.
  pose proof (grid_fmt (FLT_exp emin prec) (B x) (B_fmt x)) as G.
  apply grid_le with (q := cexp radix2 (FLT_exp emin prec) (B x)); [ | exact G].
  unfold cexp, FLT_exp, emin, prec. apply Z.le_max_r.
Qed.

Lemma sum_nonzero (x y : f64) : B x + B y <> 0 -> rndF (B x + B y) <> 0.
Proof.
  intros N. apply tiny_ne_zero. apply grid_nonzero with (q := (-1074)%Z); [ | exact N].
  apply grid_plus; apply on_grid_f64.
Qed.

(** A sum that is zero with a negative sign has two negative zeros as addends. *)
Lemma add_neg_zero (x y : f64) : finite x -> finite y -> finite (fadd x y) ->
  B (fadd x y) = 0 -> Bsign 53 1024 (fadd x y) = true ->
  B x = 0 /\ Bsign 53 1024 x = true /\ B y = 0 /\ Bsign 53 1024 y = true.
Proof.
  intros Fx Fy Fs Z S.
  pose proof (Bplus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y Fx Fy) as C.
  unfold fadd, b64_plus in *.
  destruct (Rlt_bool (Rabs (round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (B2R 53 1024 x + B2R 53 1024 y))) (bpow radix2 1024)) eqn:Q.
  - destruct C as [E1 [E2 E3]]. rewrite E3 in S.
    destruct (Rcompare (B x + B y) 0) eqn:Cmp.
    + apply Rcompare_Eq_inv in Cmp. cbn [andb] in S. apply andb_prop in S as [Sx Sy].
      destruct (Req_dec (B x) 0) as [X0 | Xn].
      * split; [exact X0 | split; [exact Sx | ]]. split; [lra | exact Sy].
      * exfalso. assert (Yn : B y <> 0) by lra.
        pose proof (proj1 (fin_sign x Fx Xn) Sx). pose proof (proj1 (fin_sign y Fy Yn) Sy). lra.
    + apply Rcompare_Lt_inv in Cmp. exfalso. apply (sum_nonzero x y); [lra | ].
      exact (eq_trans (eq_sym E1) Z).
    + discriminate.
  - destruct C as [E1 _]. exfalso. revert Fs E1.
    generalize (Bplus 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y). intros r Fr E1.
    destruct r; simpl in Fr, E1; try discriminate.
Qed.

Lemma sub_neg_zero (x y : f64) : finite x -> finite y -> finite (fsub x y) ->
  B (fsub x y) = 0 -> Bsign 53 1024 (fsub x y) = true ->
  B x = 0 /\ Bsign 53 1024 x = true /\ B y = 0 /\ Bsign 53 1024 y = false.
Proof.
  intros Fx Fy Fs Z S.
  pose proof (Bminus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y Fx Fy) as C.
  unfold fsub, b64_minus in *.
  destruct (Rlt_bool (Rabs (round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (B2R 53 1024 x - B2R 53 1024 y))) (bpow radix2 1024)) eqn:Q.
  - destruct C as [E1 [E2 E3]]. rewrite E3 in S.
    destruct (Rcompare (B x - B y) 0) eqn:Cmp.
    + apply Rcompare_Eq_inv in Cmp. cbn [andb] in S. apply andb_prop in S as [Sx Sy].
      apply negb_true_iff in Sy.
      destruct (Req_dec (B x) 0) as [X0 | Xn].
      * split; [exact X0 | split; [exact Sx | ]]. split; [lra | exact Sy].
      * exfalso. assert (Yn : B y <> 0) by lra.
        pose proof (proj1 (fin_sign x Fx Xn) Sx).
        assert (0 <= B y).
        { destruct (Rle_or_lt 0 (B y)) as [P | N]; [exact P | ].
          exfalso. pose proof (proj2 (fin_sign y Fy Yn) N). congruence. }
        lra.
    + apply Rcompare_Lt_inv in Cmp. exfalso.
      assert (Nz : rndF (B x + B (Bopp 53 1024 unop_nan_pl64 y)) <> 0).
      { apply (sum_nonzero x (Bopp 53 1024 unop_nan_pl64 y)).
        rewrite B2R_Bopp. lra. }
      apply Nz. rewrite B2R_Bopp. replace (B x + - B y) with (B x - B y) by ring.
      exact (eq_trans (eq_sym E1) Z).
    + discriminate.
  - destruct C as [E1 _]. exfalso. revert Fs E1.
    generalize (Bminus 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y). intros r Fr E1.
    destruct r; simpl in Fr, E1; try discriminate.
Qed.

Lemma fmul_sign (x y : f64) : finite (fmul x y) -> Bsign 53 1024 (fmul x y) = xorb (Bsign 53 1024 x) (Bsign 53 1024 y).
Proof.
  intros F. unfold fmul, b64_mult in *.
  pose proof (Bmult_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y) as C.
  destruct (Rlt_bool (Rabs (round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (B2R 53 1024 x * B2R 53 1024 y))) (bpow radix2 1024)) eqn:Q.
  - destruct C as [_ [_ E3]]. apply E3. revert F.
    generalize (Bmult 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y). intros r Fr. destruct r; simpl in *; congruence.
  - exfalso. revert F C. generalize (Bmult 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y). intros r Fr E1.
    destruct r; simpl in Fr, E1; try discriminate.
Qed.

(** The operands of a finite sum, difference or product are finite. *)
Lemma fadd_finite_ops (x y : f64) : finite (fadd x y) -> finite x /\ finite y.
Proof. unfold fadd, b64_plus. intros H. destruct x, y; try (repeat match goal with s : bool |- _ => destruct s end; simpl in H; discriminate); split; reflexivity. Qed.
Lemma fsub_finite_ops (x y : f64) : finite (fsub x y) -> finite x /\ finite y.
Proof. unfold fsub, b64_minus. intros H. destruct x, y; try (repeat match goal with s : bool |- _ => destruct s end; simpl in H; discriminate); split; reflexivity. Qed.
Lemma fmul_finite_ops (x y : f64) : finite (fmul x y) -> finite x /\ finite y.
Proof. unfold fmul, b64_mult. intros H. destruct x, y; try (repeat match goal with s : bool |- _ => destruct s end; simpl in H; discriminate); split; reflexivity. Qed.

(** * Dekker's error term is never [-0] *)

Lemma split_sum E x : finite x -> bnd 1 E (B x) -> (-1074 <= E <= 994)%Z ->
  B (fst (split64 x)) + B (snd (split64 x)) = B x.
Proof.
  intros Fx Bx HE. destruct (split64_ok E x Fx Bx HE) as [_ [_ [Bh [Bt _]]]].
  rewrite Bh, Bt.
  pose proof (Veltkamp_tail radix2 TwoProdBinary64.emin TwoProdBinary64.prec TwoProdBinary64.even_ties 27
    ltac:(unfold TwoProdBinary64.prec; lia) ltac:(unfold TwoProdBinary64.emin; lia) ltac:(lia)
    ltac:(unfold TwoProdBinary64.prec; lia) (B x) (B_fmt x)) as V.
  unfold TwoProdBinary64.split_tail, TwoProdBinary64.split_head. symmetry. exact (proj1 V).
Qed.

Lemma split_zero s : split64 (B754_zero 53 1024 s) = (B754_zero 53 1024 false, B754_zero 53 1024 s).
Proof. destruct s; vm_compute; reflexivity. Qed.

Lemma zero_of_B0 (x : f64) : finite x -> B x = 0 -> exists s, x = B754_zero 53 1024 s.
Proof.
  intros F Z. destruct x as [s | s | s pl H | s m e H]; simpl in F; try discriminate.
  - exists s. reflexivity.
  - exfalso. unfold B2R, F2R in Z. cbn [Fnum Fexp] in Z.
    pose proof (bpow_gt_0 radix2 e) as P.
    assert (IZR (cond_Zopp s (Z.pos m)) <> 0) by (destruct s; cbn [cond_Zopp Z.opp]; apply not_0_IZR; discriminate).
    pose proof (Rmult_integral _ _ Z) as [A | A]; [contradiction | lra].
Qed.

Local Notation sg := (Bsign 53 1024).

(** On Dekker's domain a zero error term is [+0]. *)
Theorem two_prod_zero_error Ea Eb a b : finite a -> finite b ->
  Rabs (B a) <= bpow radix2 Ea -> Rabs (B b) <= bpow radix2 Eb ->
  (-537 <= Ea <= 994)%Z -> (-537 <= Eb <= 994)%Z -> (Ea + Eb <= 1020)%Z ->
  in_two_prod_domain (B a) (B b) ->
  B (snd (two_prod64 a b)) = 0 -> snd (two_prod64 a b) = B754_zero 53 1024 false.
Proof.
  intros Fa Fb Ba Bb Ha Hb Hab D Z.
  pose proof (two_prod_ieee Ea Eb a b Fa Fb Ba Bb Ha Hb Hab D) as T.
  pose proof (split_sum Ea a Fa (bnd_of_pow _ _ Ba) ltac:(lia)) as SA.
  pose proof (split_sum Eb b Fb (bnd_of_pow _ _ Bb) ltac:(lia)) as SB.
  unfold two_prod64 in *.
  destruct (split64 a) as [ah al] eqn:Sa. destruct (split64 b) as [bh bl] eqn:Sb.
  cbn [fst snd] in *. cbv zeta iota in T |- *.
  destruct T as [Fp [Fe [Bp _]]].
  set (p := fmul a b) in *.
  set (M := fmul ah bh) in *. set (X := fmul ah bl) in *. set (V := fmul al bh) in *. set (T1 := fmul al bl) in *.
  set (W := fsub M p) in *.
  destruct (zero_of_B0 _ Fe Z) as [s Hs]. rewrite Hs. destruct s; [exfalso | reflexivity].
  assert (Hsign : sg (fadd (fadd (fadd W X) V) T1) = true) by (rewrite Hs; reflexivity).
  destruct (fadd_finite_ops _ _ Fe) as [FS FT].
  destruct (add_neg_zero _ _ FS FT Fe Z Hsign) as [ZS [SS [ZT ST]]].
  destruct (fadd_finite_ops _ _ FS) as [FU FV].
  destruct (add_neg_zero _ _ FU FV FS ZS SS) as [ZU [SU [ZV SV]]].
  destruct (fadd_finite_ops _ _ FU) as [FW FX].
  destruct (add_neg_zero _ _ FW FX FU ZU SU) as [ZW [SW [ZX SX]]].
  destruct (fsub_finite_ops _ _ FW) as [FM Fp'].
  destruct (sub_neg_zero _ _ FM Fp' FW ZW SW) as [ZM [SM [Zp Sp]]].
  destruct (fmul_finite_ops _ _ FM) as [Fah Fbh].
  destruct (fmul_finite_ops _ _ FX) as [_ Fbl].
  destruct (fmul_finite_ops _ _ FV) as [Fal _].
  assert (SM' : xorb (sg ah) (sg bh) = true) by (rewrite <- (fmul_sign _ _ FM); exact SM).
  assert (SX' : xorb (sg ah) (sg bl) = true) by (rewrite <- (fmul_sign _ _ FX); exact SX).
  assert (SV' : xorb (sg al) (sg bh) = true) by (rewrite <- (fmul_sign _ _ FV); exact SV).
  assert (ST' : xorb (sg al) (sg bl) = true) by (rewrite <- (fmul_sign _ _ FT); exact ST).
  assert (Spa : sg p = xorb (sg a) (sg b)) by (apply fmul_sign; exact Fp).
  (* p is zero, so a or b is *)
  assert (Pab : B a = 0 \/ B b = 0).
  { destruct (Req_dec (B a * B b) 0) as [P0 | Pn].
    - apply Rmult_integral in P0. exact P0.
    - exfalso. destruct D as [D0 | D1]; [contradiction | ].
      apply (tiny_ne_zero (B a * B b)); [ | rewrite <- Bp; exact Zp].
      apply Rle_trans with (bpow radix2 (-969)); [apply bpow_le; lia | exact D1]. }
  assert (NonPos : forall x : f64, finite x -> sg x = true -> B x <= 0).
  { intros x Fx Sx. destruct (Req_dec (B x) 0) as [X0 | Xn]; [lra | ].
    pose proof (proj1 (fin_sign x Fx Xn) Sx). lra. }
  assert (NegSign : forall x : f64, finite x -> B x < 0 -> sg x = true).
  { intros x Fx N. apply (proj2 (fin_sign x Fx ltac:(lra))). exact N. }
  destruct (Req_dec (B a) 0) as [Ha0 | Han].
  - destruct (zero_of_B0 a Fa Ha0) as [sa0 Hsa0]. subst a.
    rewrite split_zero in Sa. injection Sa as Eah Eal. subst ah al.
    destruct (Req_dec (B b) 0) as [Hb0 | Hbn].
    + destruct (zero_of_B0 b Fb Hb0) as [sb0 Hsb0]. subst b.
      rewrite split_zero in Sb. injection Sb as Ebh Ebl. subst bh bl.
      cbn [Bsign] in SM'. discriminate.
    + cbn [Bsign] in SM', SX', SV', Spa. rewrite Sp in Spa.
      assert (Sbh : sg bh = true) by (destruct (sg bh); [reflexivity | discriminate]).
      assert (Sbl : sg bl = true) by (destruct (sg bl); [reflexivity | discriminate]).
      assert (Sa0 : sa0 = false) by (rewrite Sbh in SV'; destruct sa0; [discriminate | reflexivity]).
      subst sa0.
      assert (Sbb : sg b = false) by (destruct (sg b); [discriminate | reflexivity]).
      pose proof (NonPos bh Fbh Sbh). pose proof (NonPos bl Fbl Sbl).
      cbn [fst snd] in SB.
      assert (Bneg : B b < 0) by lra.
      rewrite (NegSign b Fb Bneg) in Sbb. discriminate.
  - destruct Pab as [Ha0 | Hb0]; [contradiction | ].
    destruct (zero_of_B0 b Fb Hb0) as [sb0 Hsb0]. subst b.
    rewrite split_zero in Sb. injection Sb as Ebh Ebl. subst bh bl.
    cbn [Bsign] in SM', SX', SV', Spa. rewrite Sp in Spa.
    assert (Sah : sg ah = true) by (destruct (sg ah); [reflexivity | discriminate]).
    assert (Sal : sg al = true) by (destruct (sg al); [reflexivity | discriminate]).
    assert (Sb0 : sb0 = false) by (rewrite Sah in SX'; destruct sb0; [discriminate | reflexivity]).
    subst sb0.
    assert (Saa : sg a = false) by (destruct (sg a); [discriminate | reflexivity]).
    pose proof (NonPos ah Fah Sah). pose proof (NonPos al Fal Sal).
    cbn [fst snd] in SA.
    assert (Aneg : B a < 0) by lra.
    rewrite (NegSign a Fa Aneg) in Saa. discriminate.
Qed.

Lemma two_prod64_fst a b : fst (two_prod64 a b) = fmul a b.
Proof. unfold two_prod64. destruct (split64 a), (split64 b). reflexivity. Qed.

Definition fma64 (a b c : f64) : f64 := b64_fma mode_NE a b c.

(** On Dekker's domain the fused error [RN(a·b − p)] is Dekker's error, as a
    word: the same bits, the sign of a zero included. *)
Theorem two_prod_fma Ea Eb a b : finite a -> finite b ->
  Rabs (B a) <= bpow radix2 Ea -> Rabs (B b) <= bpow radix2 Eb ->
  (-537 <= Ea <= 994)%Z -> (-537 <= Eb <= 994)%Z -> (Ea + Eb <= 1020)%Z ->
  in_two_prod_domain (B a) (B b) ->
  fma64 a b (b64_opp (fst (two_prod64 a b))) = snd (two_prod64 a b).
Proof.
  intros Fa Fb Ba Bb Ha Hb Hab D.
  pose proof (two_prod_ieee Ea Eb a b Fa Fb Ba Bb Ha Hb Hab D) as T.
  pose proof (two_prod_zero_error Ea Eb a b Fa Fb Ba Bb Ha Hb Hab D) as ZE.
  pose proof (two_prod64_fst a b) as PF.
  destruct (two_prod64 a b) as [p e] eqn:E2. cbn [fst snd] in *. cbv iota in T.
  destruct T as [Fp [Fe [Bp Bpe]]].
  assert (Fo : finite (b64_opp p)) by (unfold b64_opp; rewrite is_finite_Bopp; exact Fp).
  assert (Bo : B (b64_opp p) = - B p) by (unfold b64_opp; apply B2R_Bopp).
  pose proof (Bfma_correct 53 1024 eq_refl eq_refl ternop_nan_pl64 mode_NE a b (b64_opp p) Fa Fb Fo) as C.
  assert (Res : (B a * B b + B (b64_opp p))%R = B e) by (rewrite Bo; lra).
  unfold fma64, b64_fma. cbv zeta in C. rewrite Res in C.
  assert (Rd : round radix2 (FLT_exp (3 - 1024 - 53) 53) (round_mode mode_NE) (B e) = B e).
  { apply round_generic; [typeclasses eauto | exact (B_fmt e)]. }
  rewrite Rd in C.
  assert (Lt : Rlt_bool (Rabs (B e)) (bpow radix2 1024) = true).
  { apply Rlt_bool_true. apply abs_B2R_lt_emax. }
  rewrite Lt in C. destruct C as [E1 [E2' E3]].
  destruct (Req_dec (B e) 0) as [Z | Nz].
  - rewrite (ZE Z). destruct (zero_of_B0 _ E2' ltac:(rewrite E1; exact Z)) as [s Hs].
    rewrite Hs. f_equal.
    assert (S1 : Bsign 53 1024 (Bfma 53 1024 eq_refl eq_refl ternop_nan_pl64 mode_NE a b (b64_opp p)) = s)
      by (rewrite Hs; reflexivity).
    rewrite E3, Z, Rcompare_Eq in S1 by reflexivity.
    unfold Bfma_szero in S1.
    assert (Sp : Bsign 53 1024 p = xorb (Bsign 53 1024 a) (Bsign 53 1024 b)) by (rewrite PF; apply fmul_sign; rewrite <- PF; exact Fp).
    assert (So : Bsign 53 1024 (b64_opp p) = negb (xorb (Bsign 53 1024 a) (Bsign 53 1024 b))).
    { unfold b64_opp. destruct p as [sp | sp | sp pl Hpl | sp mp ep Hp]; simpl in Fp; try discriminate; simpl in Sp |- *; rewrite Sp; reflexivity. }
    rewrite So in S1. destruct (Bsign 53 1024 a), (Bsign 53 1024 b); simpl in S1; symmetry; exact S1.
  - apply f64_ext; [rewrite E1; reflexivity | rewrite E1; exact Nz].
Qed.

(** The lane product: the product and its error term, by one fused operation
    where the backend has one ([fma]) and by Dekker's operations otherwise. *)
Definition vtwo_prod (fma : bool) (a b : vec) : vec * vec :=
  (vmul a b, fun i => if fma then fma64 (a i) (b i) (b64_opp (fmul (a i) (b i))) else snd (two_prod64 (a i) (b i))).

Lemma vtwo_prod_fst fma a b i : fst (vtwo_prod fma a b) i = fmul (a i) (b i).
Proof. reflexivity. Qed.

(** Where Dekker's product is exact, both are the scalar [two_prod]. *)
Theorem vtwo_prod_snd fma Ea Eb (a b : vec) i : finite (a i) -> finite (b i) ->
  Rabs (B (a i)) <= bpow radix2 Ea -> Rabs (B (b i)) <= bpow radix2 Eb ->
  (-537 <= Ea <= 994)%Z -> (-537 <= Eb <= 994)%Z -> (Ea + Eb <= 1020)%Z ->
  in_two_prod_domain (B (a i)) (B (b i)) ->
  snd (vtwo_prod fma a b) i = snd (two_prod64 (a i) (b i)).
Proof.
  intros Fa Fb Ba Bb Ha Hb Hab D. cbn [snd]. unfold vtwo_prod. cbn [snd]. destruct fma; [ | reflexivity].
  rewrite <- (two_prod64_fst (a i) (b i)).
  exact (two_prod_fma Ea Eb (a i) (b i) Fa Fb Ba Bb Ha Hb Hab D).
Qed.
