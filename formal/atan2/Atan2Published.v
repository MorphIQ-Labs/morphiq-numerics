(** The published forms of [atan2]'s contract about the public entry: the ulp
    bound measured at the exact angle, and the sign of the result, zero and
    underflowed results included. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 RoundingCore RoundingTest RelativeUlp.
From Interval Require Import Tactic.
From Q Require Import Q256 Q256Real QSpec.
Require Import Ln1pLemmas AsinSeries AsinTables AsinKernel AsinSqrtStep AsinRecip AsinWithin AsinFacts AsinPath
  AsinCorrect AsinSmall AsinEntry ErfcxAccurateInputs
  Atan2Tables Atan2Kernel Atan2Within Atan2Approx Atan2Decide Atan2Forms Atan2FastPath Atan2Newton Atan2NewtonReal
  Atan2Accurate Atan2Angle Atan2Consts Atan2Odd Atan2Decode Atan2TinyMid Atan2Tiny Atan2Spec Atan2Angle2 Atan2Entry.
Open Scope R_scope.

(** * The ulp bound at the exact angle *)

(** Every result magnitude is one rounding of a value within [2^-190]
    relatively of the angle. *)
Lemma angle_core_exact n d f : finite n -> finite d -> 0 < B n -> B n <= B d ->
  exists v, B (angle_body n d f) = rndF v /\
    Rabs (v - form_value f (atan (B n / B d))) <= bpow radix2 (-190) * Rabs (form_value f (atan (B n / B d))).
Proof.
  intros Fn Fd Pn Hnd.
  assert (Pd : 0 < B d) by lra.
  assert (Ht1 : B n / B d <= 1).
  { apply Rmult_le_reg_r with (B d); [exact Pd | ]. unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. lra. }
  assert (Pt : 0 < B n / B d) by (apply Rdiv_lt_0_compat; lra).
  set (t := B n / B d) in *. set (Z := form_value f (atan t)).
  destruct (angle_core n d f Fn Fd Pn Hnd) as [_ [_ [_ [Cert _]]]]. fold t in Cert. fold Z in Cert.
  assert (Exact : B (angle_body n d f) = rndF Z ->
    exists v, B (angle_body n d f) = rndF v /\ Rabs (v - Z) <= bpow radix2 (-190) * Rabs Z).
  { intros E. exists Z. split; [exact E | ]. rewrite Rminus_diag_eq, Rabs_R0 by reflexivity.
    apply Rmult_le_pos; [apply bpow_ge_0 | apply Rabs_pos]. }
  destruct (fdiv_ok 1 0 n d Fn ltac:(lra) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(unfold bnd; fold t; rewrite Rabs_pos_eq by lra; simpl; lra)) as [Fq Bq]. fold t in Bq.
  destruct tiny_val as [Ft Vt].
  destruct (atan2_cmp_is (fdiv n d) atan2_tiny Lt) eqn:Hc.
  { apply Exact, Cert. left. exact Hc. }
  destruct (atan2_decide (fst (atan2_fast n d f))) as [r | ] eqn:Hd.
  { apply Exact, Cert. right. rewrite Hd. discriminate. }
  assert (Hq : bpow radix2 (-901) <= t).
  { destruct (Rlt_le_dec t (bpow radix2 (-901))) as [L | G]; [exfalso | exact G].
    assert (Hge : bpow radix2 (-900) <= B (fdiv n d)).
    { destruct (Rlt_le_dec (B (fdiv n d)) (bpow radix2 (-900))) as [L' | G']; [exfalso | exact G'].
      assert (Hcc : atan2_cmp_is (fdiv n d) atan2_tiny Lt = true)
        by (apply (proj2 (cmp_val (fdiv n d) atan2_tiny Lt Fq Ft)); rewrite Vt; apply Rcompare_Lt; exact L').
      rewrite Hc in Hcc. discriminate Hcc. }
    pose proof (rndF_le_bpow (-901) t ltac:(lia) (Rlt_le _ _ L)) as H. rewrite <- Bq in H.
    assert (bpow radix2 (-901) < bpow radix2 (-900)) by (apply bpow_lt; lia). lra. }
  destruct (atan2_fast_ok n d f Fn Fd Pn Hnd Hq) as [yh [yl [ph [pl [Hf [Fyh [Fyl [Fph [Fpl [Dy [Dp [Ly [Uy [Ey [Ep [Hph0 [Hpl Hs]]]]]]]]]]]]]]]]].
  fold t in Ey, Ep.
  assert (HY4 : atan t <= PI / 4) by (rewrite <- atan_1; apply atan_le; exact Ht1).
  destruct (form_range f (atan t) (atan_pos t Pt) HY4) as [Z0 Z4]. fold Z in Z0, Z4.
  destruct (atan2_accurate_ok n d f ph pl Fn Fd Fph Fpl Pn Hnd Hq Hph0 Hpl Ep) as [Vq Eq].
  fold t in Eq. fold Z in Eq.
  assert (Eq' : Rabs (qval (atan2_accurate_value n d f (ph, pl)) - Z) <= bndM * Z) by exact Eq.
  destruct (accurate_ulp _ Z Vq Eq' Z0 Z4) as [_ [Bv _]].
  exists (qval (atan2_accurate_value n d f (ph, pl))). split.
  - assert (Body : angle_body n d f = Q256.to_f64 (atan2_accurate_value n d f (ph, pl))).
    { unfold angle_body. cbv zeta. rewrite Hc. unfold atan2_main. rewrite Hf. cbv iota.
      rewrite Hf in Hd. cbn [fst] in Hd. rewrite Hd. reflexivity. }
    rewrite Body. exact Bv.
  - rewrite (Rabs_pos_eq Z) by lra. apply Rle_trans with (1 := Eq').
    apply Rmult_le_compat_r; [lra | ]. unfold bndM. bpow_num. interval with (i_prec 200).
Qed.

Lemma angle_exact a b neg : finite a -> finite b -> 0 < B a -> 0 < B b ->
  exists v, B (atan2_angle a b neg) = rndF v /\
    Rabs (v - angle_real (B a) (B b) neg) <= bpow radix2 (-190) * Rabs (angle_real (B a) (B b) neg).
Proof.
  intros Fa Fb Pa Pb. rewrite angle_unfold.
  destruct (atan2_cmp_is a b Gt) eqn:Hs.
  - assert (Hgt : B b < B a).
    { pose proof (proj1 (cmp_val a b Gt Fa Fb) Hs) as H. apply Rcompare_Gt_inv in H. exact H. }
    destruct (angle_core_exact b a (angle_form true neg) Fb Fa Pb ltac:(lra)) as [v Hv].
    assert (Z : form_value (angle_form true neg) (atan (B b / B a)) = angle_real (B a) (B b) neg).
    { unfold angle_real. destruct (Rle_dec (B a) (B b)) as [L | G]; [lra | ]. destruct neg; reflexivity. }
    rewrite Z in Hv. exists v. exact Hv.
  - assert (Hle : B a <= B b).
    { destruct (Rle_dec (B a) (B b)) as [L | G]; [exact L | exfalso].
      assert (Hcc : atan2_cmp_is a b Gt = true) by (apply (proj2 (cmp_val a b Gt Fa Fb)); apply Rcompare_Gt; lra).
      rewrite Hs in Hcc. discriminate Hcc. }
    destruct (angle_core_exact a b (angle_form false neg) Fa Fb Pa Hle) as [v Hv].
    assert (Z : form_value (angle_form false neg) (atan (B a / B b)) = angle_real (B a) (B b) neg).
    { unfold angle_real. destruct (Rle_dec (B a) (B b)) as [L | G]; [ | lra]. destruct neg; reflexivity. }
    rewrite Z in Hv. exists v. exact Hv.
Qed.

(** [(1/2 + 2^-137)] ulp of the exact angle, every finite nonzero pair; no
    hypothesis. *)
Theorem atan2_entry_ulp_exact y x : finite y -> finite x -> B y <> 0 -> B x <> 0 ->
  finite (atan2_entry y x) /\
  Rabs (B (atan2_entry y x) - atan2R (B y) (B x)) <=
    (/ 2 + bpow radix2 (-137)) * ulp radix2 (FLT_exp (-1074) 53) (atan2R (B y) (B x)).
Proof.
  intros Fy Fx Ny Nx.
  split; [exact (proj1 (atan2_entry_finite y x Fy Fx Ny Nx)) | ].
  assert (Hny : asin_is_nan y = false) by (destruct y; first [reflexivity | discriminate Fy]).
  assert (Hnx : asin_is_nan x = false) by (destruct x; first [reflexivity | discriminate Fx]).
  destruct (abs_split y Fy) as [ny [Ry [Hay [Fay [Nay Hsy]]]]].
  destruct (abs_split x Fx) as [nx [Rx [Hax [Fax [Nax Hsx]]]]].
  set (a := b64_of_bits ny) in *. set (b := b64_of_bits nx) in *.
  assert (Pa : 0 < B a) by (destruct Hsy as [[_ E] | [_ E]]; [lra | lra]).
  assert (Pb : 0 < B b) by (destruct Hsx as [[_ E] | [_ E]]; [lra | lra]).
  set (neg := negb (Z.land (bits_of_b64 x) asin_sign_bit =? 0)%Z).
  destruct (cls_pos a Fay Pa) as [E0a Eia]. destruct (cls_pos b Fax Pb) as [E0b Eib].
  assert (Ent : atan2_entry y x = asin_with_sign (atan2_angle a b neg) y).
  { rewrite (entry_eval y x Hny Hnx), Hay, Hax. fold neg. unfold entry_mag. rewrite E0a, E0b, Eia, Eib. reflexivity. }
  destruct (angle_ok a b neg Fay Fax Pa Pb) as [FM [NM _]].
  destruct (angle_exact a b neg Fay Fax Pa Pb) as [v [Mv Ev]].
  set (M := atan2_angle a b neg) in *.
  destruct (ws_nonneg M y FM NM) as [_ [Wp Wn]].
  pose proof (angle_real_pos (B a) (B b) neg Pa Pb) as Zpos.
  set (Z := angle_real (B a) (B b) neg) in *.
  assert (Core : Rabs (B M - Z) <= (/ 2 + bpow radix2 (-137)) * ulp radix2 (FLT_exp (-1074) 53) Z).
  { rewrite Mv.
    pose proof (relative_ulp_error (bpow radix2 (-190)) Z v
      ltac:(split; [apply bpow_ge_0 | apply bpow_lt; lia]) Ev) as R.
    change (FLT_exp emin prec) with (FLT_exp (-1074) 53) in R.
    apply Rle_trans with (1 := R). apply Rmult_le_compat_r; [apply ulp_ge_0 | ].
    apply Rplus_le_compat_l. rewrite <- bpow_plus. apply bpow_le. lia. }
  assert (Hy : B y = B a \/ B y = - B a) by (destruct Hsy as [[_ E] | [_ E]]; [left; exact E | right; exact E]).
  assert (Hneg : (neg = true) <-> (exists m, bits_of_b64 x = (m + 2 ^ 63)%Z /\ (0 <= m < 2 ^ 63)%Z)).
  { unfold neg. destruct Hsx as [[Hb _] | [Hb _]]; rewrite Hb.
    - unfold asin_sign_bit. rewrite (proj1 (land_sign nx Rx)). simpl. split; [discriminate | intros [m [Hm Hr]]; lia].
    - unfold asin_sign_bit. rewrite (proj2 (land_sign nx Rx)). simpl. split; [intros _; exists nx; split; [reflexivity | exact Rx] | reflexivity]. }
  assert (Hx : (B x = B b /\ neg = false) \/ (B x = - B b /\ neg = true)).
  { destruct Hsx as [[Hb' E] | [Hb' E]].
    - left. split; [exact E | ]. destruct neg eqn:En; [exfalso | reflexivity].
      destruct (proj1 Hneg eq_refl) as [m [Hm Hr]]. lia.
    - right. split; [exact E | ]. destruct neg eqn:En; [reflexivity | exfalso].
      assert (Ht : false = true) by (apply (proj2 Hneg); exists nx; split; [exact Hb' | exact Rx]). discriminate Ht. }
  destruct (sign_finish Z (B y) (B x) neg (B a) (B b) Pa Pb eq_refl Hy Hx) as [sgn [Hs [Hsp [Hpos' Hneg']]]].
  assert (Hw : B (asin_with_sign M y) = sgn * B M).
  { destruct Hsy as [[Hby By] | [Hby By]].
    - rewrite (Hpos' By), Rmult_1_l. apply Wp. lia.
    - rewrite (Hneg' By). replace (-1 * B M) with (- B M) by ring. apply Wn. lia. }
  rewrite Ent, Hw, Hsp.
  destruct Hs as [-> | ->].
  - rewrite !Rmult_1_l. exact Core.
  - replace (-1 * B M - -1 * Z) with (- (B M - Z)) by ring. rewrite Rabs_Ropp.
    replace (-1 * Z) with (- Z) by ring. rewrite ulp_opp. exact Core.
Qed.

(** * The sign of the result *)

Lemma sign_of_bits (z : f64) : Bsign 53 1024 z = (2 ^ 63 <=? bits_of_b64 z)%Z.
Proof.
  unfold bits_of_b64.
  pose proof (split_bits_of_binary_float_correct 52 11 eq_refl eq_refl z) as H.
  apply (f_equal (fun t => fst (fst t))) in H.
  change (2 ^ 63)%Z with (2 ^ 52 * 2 ^ 11)%Z.
  unfold split_bits in H. cbn [fst] in H. rewrite H.
  destruct z; try reflexivity. unfold split_bits_of_binary_float. cbv zeta.
  match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Lemma with_sign_sign v x : Bsign 53 1024 (asin_with_sign v x) = Bsign 53 1024 x.
Proof.
  set (n := Z.land (bits_of_b64 v) (asin_sign_bit - 1)).
  assert (Rn : (0 <= n < 2 ^ 63)%Z).
  { unfold n, asin_sign_bit. replace (2 ^ 63 - 1)%Z with (Z.ones 63) by reflexivity.
    rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. }
  assert (Bits : forall m, (0 <= m < 2 ^ 64)%Z -> bits_of_b64 (b64_of_bits m) = m).
  { intros m Hm. unfold bits_of_b64, b64_of_bits.
    exact (bits_of_binary_float_of_bits 52 11 eq_refl eq_refl eq_refl m Hm). }
  rewrite !sign_of_bits. unfold asin_with_sign, aw. fold n.
  destruct (land_sign_any (bits_of_b64 x) (bits_range x)) as [[L E] | [G [m' [_ [_ E]]]]]; rewrite E.
  - rewrite Z.lor_0_r, Bits by lia.
    rewrite (proj2 (Z.leb_gt _ _)), (proj2 (Z.leb_gt _ _)) by lia. reflexivity.
  - rewrite (lor_sign n Rn), Bits by lia.
    rewrite (proj2 (Z.leb_le _ _)), (proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.

(** The result has [y]'s sign, for every pair without a NaN. *)
Theorem atan2_entry_sign y x : asin_is_nan y = false -> asin_is_nan x = false ->
  Bsign 53 1024 (atan2_entry y x) = Bsign 53 1024 y.
Proof. intros Hy Hx. rewrite (entry_eval y x Hy Hx). apply with_sign_sign. Qed.

(** So every zero result, an underflowed one included, is [y]'s signed zero. *)
Theorem atan2_entry_zero_sign y x : asin_is_nan y = false -> asin_is_nan x = false ->
  finite (atan2_entry y x) -> B (atan2_entry y x) = 0 ->
  atan2_entry y x = B754_zero 53 1024 (Bsign 53 1024 y).
Proof.
  intros Hy Hx F Z0. destruct (fin_zero_inv _ F Z0) as [s E].
  pose proof (atan2_entry_sign y x Hy Hx) as S. rewrite E in S |- *. cbn [Bsign] in S. rewrite S. reflexivity.
Qed.

(** [x = +inf] against a finite [y]: the zero with [y]'s sign. *)
Theorem atan2_entry_x_pos_inf y : finite y ->
  atan2_entry y (B754_infinity 53 1024 false) = B754_zero 53 1024 (Bsign 53 1024 y).
Proof.
  intros Fy. assert (Hy : asin_is_nan y = false) by exact (nan_false_fin y Fy).
  assert (T : finite (atan2_entry y (B754_infinity 53 1024 false)) /\
              B (atan2_entry y (B754_infinity 53 1024 false)) = 0).
  { destruct (Req_dec (B y) 0) as [Z0 | NZ].
    - destruct (fin_zero_inv y Fy Z0) as [sy ->].
      rewrite (entry_y_zero_x_pos sy (B754_infinity 53 1024 false) eq_refl) by (vm_compute; reflexivity).
      split; reflexivity.
    - destruct (table_x_inf y false Fy NZ) as [F [P N]]. cbv iota in P, N.
      split; [exact F | ].
      destruct (Z_lt_ge_dec (bits_of_b64 y) (2 ^ 63)) as [L | G].
      + rewrite (P L). exact (proj1 zero_val).
      + rewrite (N ltac:(lia)), (proj1 zero_val). ring. }
  destruct T as [F Z0]. exact (atan2_entry_zero_sign y (B754_infinity 53 1024 false) Hy eq_refl F Z0).
Qed.
