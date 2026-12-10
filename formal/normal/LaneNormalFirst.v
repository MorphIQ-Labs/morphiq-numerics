(** [center_first_parts] on SIMD lanes (normal_distribution/lanes.rs): the
    scalar operation sequence of [NormalCenterFirst.normal_center_first_parts64]
    in every lane, for [2^-33 <= |x| <= 1/2]. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool.
From Flocq Require Import Core Mult_error IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add Binary64Mul Binary64Grid IEEE64 IEEE64Add IEEE64Mul IEEE64Eft RoundingConstant RoundingTest Encodings
  LaneModel LaneInt LaneDw LaneTwoProd.
Require Import StageGappa ErfcxDecision NormalComparisons NormalConstants NormalCenterFastConstants NormalCenterFastWords NormalCenterFirst NormalTailFirst NormalFastDecision NormalCenterFastSquare NormalFastDispatch NormalPublicModel NormalTailThresholdConstants Ln1pLemmas
  LaneNormalPdf LaneNormalCenter.
Open Scope R_scope.

Lemma tp_lane fma (a b : vec) i Ea Eb : finite (a i) -> finite (b i) ->
  Rabs (B (a i)) <= bpow radix2 Ea -> Rabs (B (b i)) <= bpow radix2 Eb ->
  (-537 <= Ea <= 994)%Z -> (-537 <= Eb <= 994)%Z -> (Ea + Eb <= 1020)%Z ->
  bpow radix2 (-969) <= Rabs (B (a i) * B (b i)) ->
  dw_at (vtwo_prod fma a b) i = two_prod64 (a i) (b i).
Proof.
  intros Fa Fb Ba Bb Ha Hb Hab D.
  pose proof (vtwo_prod_snd fma Ea Eb a b i Fa Fb Ba Bb Ha Hb Hab (or_intror D)) as SP.
  unfold dw_at. rewrite SP.
  pose proof (two_prod64_fst (a i) (b i)) as PF.
  destruct (two_prod64 (a i) (b i)) as [p q]. cbn [fst snd] in PF |- *.
  f_equal; try reflexivity. symmetry. exact PF.
Qed.

(** A product's word and its magnitude. *)
Lemma fmul_rng a b e1 e2 : finite a -> finite b -> (-1022 <= e1)%Z -> (-1022 <= e2)%Z -> (e2 <= 4)%Z ->
  bpow radix2 e1 <= Rabs (B a * B b) <= bpow radix2 e2 ->
  finite (fmul a b) /\ bpow radix2 e1 <= Rabs (B (fmul a b)) <= bpow radix2 e2.
Proof.
  intros Fa Fb E1 E3 E2 [L U].
  assert (U16 : Rabs (B a * B b) <= 16).
  { eapply Rle_trans; [exact U |]. assert (bpow radix2 e2 <= bpow radix2 4) by (apply bpow_le; lia). change (bpow radix2 4) with 16 in H. exact H. }
  destruct (fmul16 a b Fa Fb U16) as [F V]. split; [exact F |]. rewrite V. split.
  - apply abs_round_ge_generic; [exact _ | exact _ | apply fmt_pow; lia | exact L].
  - apply abs_round_le_generic; [exact _ | exact _ | apply fmt_pow; lia | exact U].
Qed.

Section First.
Variable fma : bool.
Variable x : vec.

Definition cf_z : vec * vec := nc_z fma x.
Definition cf_e1 : vec * vec := vtwo_prod fma (vsplat normal_center_1_hi) (fst cf_z).
Definition cf_e1l : vec :=
  vadd (snd cf_e1) (vadd (vmul (vsplat normal_center_1_hi) (snd cf_z)) (vmul (vsplat normal_center_1_lo) (fst cf_z))).
Definition cf_t3 : vec := vadd (vsplat normal_center_3_hi) (vmul (fst cf_z) (nc_tail fma x 8)).
Definition cf_e2 : vec :=
  vmul (vmul (fst cf_z) (fst cf_z)) (vadd (vsplat normal_center_2_hi) (vmul (fst cf_z) cf_t3)).
Definition cf_d : vec * vec := vtwo_prod fma (vsplat normal_density_hi) x.
Definition cf_dl : vec := vadd (snd cf_d) (vmul (vsplat normal_density_lo) x).
Definition cf_q : vec * vec := vtwo_prod fma (fst cf_d) (fst cf_e1).
Definition cf_rest : vec :=
  vadd cf_dl (vadd (snd cf_q) (vadd (vadd (vmul (fst cf_d) cf_e1l) (vmul cf_dl (fst cf_e1))) (vmul (fst cf_d) cf_e2))).
Definition cf_s : dwv := vfast_two_sum (fst cf_d) (fst cf_q).
Definition cf_parts : dwv := vfast_two_sum (fst cf_s) (vadd (snd cf_s) cf_rest).

End First.

Local Opaque fadd fsub fmul fneg flt fle b64_abs bits_of_b64 b64_of_bits.

Lemma cf_parts_lane fma (x : vec) i : finite (x i) -> bpow radix2 (-33) <= Rabs (B (x i)) <= /2 ->
  dw_at (cf_parts fma x) i = normal_center_first_parts64 (x i).
Proof.
  intros F X.
  pose proof (nc_facts (x i) F X) as Fc. pose proof (nc_z_lane fma x i F X) as ZL.
  unfold normal_center_square_tail64 in Fc.
  destruct (two_prod64 (x i) (x i)) as [zh zl] eqn:TP.
  destruct Fc as [Fzh [Fzl [Ft [Zlo [Zhi [_ [_ [_ [_ [_ [_ Tt]]]]]]]]]]].
  unfold dw_at in ZL. destruct (dw_inj _ _ _ _ ZL) as [Z1 Z2].
  pose proof (nc_tail_lane fma x i zh 8 Z1) as TL.
  destruct normal_center_1_hi_ok as [Fc1 Hc1]. destruct normal_center_1_lo_ok as [Fc1l Hc1l].
  destruct normal_center_2_hi_ok as [Fc2 Hc2]. destruct normal_center_3_hi_ok as [Fc3 Hc3].
  destruct normal_density_hi_ok as [Fdh Hdh]. destruct normal_density_lo_ok as [Fdl Hdl].
  pose proof (bpow_gt_0 radix2 (-66)) as P66.
  assert (Ac1 : 1/8 <= Rabs (B normal_center_1_hi) <= 1/4) by (rewrite Hc1; interval with (i_prec 80)).
  assert (Adh : 1/4 <= Rabs (B normal_density_hi) <= 1/2) by (rewrite Hdh; interval with (i_prec 80)).
  (* e1 = two_prod c1 zh *)
  assert (Pz : 0 < B zh) by (pose proof (bpow_gt_0 radix2 (-66)); lra).
  assert (E1 : dw_at (cf_e1 fma x) i = two_prod64 normal_center_1_hi zh).
  { unfold cf_e1.
    assert (Fa : finite (vsplat normal_center_1_hi i)) by exact Fc1.
    assert (Fb : finite (fst (cf_z fma x) i)) by (unfold cf_z; rewrite Z1; exact Fzh).
    pose proof (tp_lane fma (vsplat normal_center_1_hi) (fst (cf_z fma x)) i (-2) (-2) Fa Fb
      ltac:(change (bpow radix2 (-2)) with (/4); change (vsplat normal_center_1_hi i) with normal_center_1_hi; lra)
      ltac:(change (bpow radix2 (-2)) with (/4); unfold cf_z; rewrite Z1; rewrite Rabs_pos_eq by lra; lra)
      ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(change (vsplat normal_center_1_hi i) with normal_center_1_hi; unfold cf_z; rewrite Z1;
            rewrite Rabs_mult, (Rabs_pos_eq (B zh)) by lra;
            apply Rle_trans with (bpow radix2 (-69)); [apply bpow_le; lia |];
            assert (bpow radix2 (-69) = bpow radix2 (-3) * bpow radix2 (-66)) by (rewrite <- bpow_plus; reflexivity);
            rewrite H; change (bpow radix2 (-3)) with (/8); nra)) as T.
    unfold cf_z in T. rewrite Z1 in T. exact T. }
  destruct (two_prod64 normal_center_1_hi zh) as [e1h e1p] eqn:TP1.
  pose proof (two_prod64_fst normal_center_1_hi zh) as PF1. rewrite TP1 in PF1. cbn [fst] in PF1.
  destruct (fmul_rng normal_center_1_hi zh (-69) (-2) Fc1 Fzh ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(rewrite Rabs_mult, (Rabs_pos_eq (B zh)) by lra; split;
      [ assert (bpow radix2 (-69) = bpow radix2 (-3) * bpow radix2 (-66)) by (rewrite <- bpow_plus; reflexivity);
        rewrite H; change (bpow radix2 (-3)) with (/8); nra
      | change (bpow radix2 (-2)) with (/4); nra ])) as [Fe1h Re1].
  rewrite <- PF1 in Fe1h, Re1.
  (* d = two_prod dens_hi x *)
  assert (Fxi : finite (x i)) by exact F.
  assert (Dd : dw_at (cf_d fma x) i = two_prod64 normal_density_hi (x i)).
  { unfold cf_d.
    pose proof (tp_lane fma (vsplat normal_density_hi) x i (-1) (-1) Fdh Fxi
      ltac:(change (bpow radix2 (-1)) with (/2); change (vsplat normal_density_hi i) with normal_density_hi; lra)
      ltac:(change (bpow radix2 (-1)) with (/2); lra) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(change (vsplat normal_density_hi i) with normal_density_hi; rewrite Rabs_mult;
            apply Rle_trans with (bpow radix2 (-35)); [apply bpow_le; lia |];
            assert (bpow radix2 (-35) = /4 * bpow radix2 (-33)) by (replace (-35)%Z with (-2 + -33)%Z by lia; rewrite bpow_plus; change (bpow radix2 (-2)) with (/4); ring);
            rewrite H; apply Rmult_le_compat; try lra; apply bpow_ge_0 || lra)) as T.
    exact T. }
  destruct (two_prod64 normal_density_hi (x i)) as [dh dp] eqn:TPD.
  pose proof (two_prod64_fst normal_density_hi (x i)) as PFD. rewrite TPD in PFD. cbn [fst] in PFD.
  destruct (fmul_rng normal_density_hi (x i) (-35) (-2) Fdh F ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(rewrite Rabs_mult; split;
      [ assert (bpow radix2 (-35) = /4 * bpow radix2 (-33)) by (replace (-35)%Z with (-2 + -33)%Z by lia; rewrite bpow_plus; change (bpow radix2 (-2)) with (/4); ring);
        rewrite H; apply Rmult_le_compat; try lra; apply bpow_ge_0 || lra
      | change (bpow radix2 (-2)) with (/4); nra ])) as [Fdh' Rdh].
  rewrite <- PFD in Fdh', Rdh.
  (* q = two_prod dh e1h *)
  unfold dw_at in Dd. destruct (dw_inj _ _ _ _ Dd) as [D1 D2].
  assert (E1' : (fst (cf_e1 fma x) i, snd (cf_e1 fma x) i) = (e1h, e1p)) by (unfold dw_at in E1; rewrite E1; reflexivity).
  destruct (dw_inj _ _ _ _ E1') as [H1 H2].
  assert (Dq : dw_at (cf_q fma x) i = two_prod64 dh e1h).
  { unfold cf_q.
    assert (Fa : finite (fst (cf_d fma x) i)) by (rewrite D1; exact Fdh').
    assert (Fb : finite (fst (cf_e1 fma x) i)) by (rewrite H1; exact Fe1h).
    pose proof (tp_lane fma (fst (cf_d fma x)) (fst (cf_e1 fma x)) i (-2) (-2) Fa Fb
      ltac:(rewrite D1; change (bpow radix2 (-2)) with (/4); exact (proj2 Rdh))
      ltac:(rewrite H1; exact (proj2 Re1)) ltac:(lia) ltac:(lia) ltac:(lia)
      ltac:(rewrite D1, H1, Rabs_mult; apply Rle_trans with (bpow radix2 (-104)); [apply bpow_le; lia |];
            assert (bpow radix2 (-104) = bpow radix2 (-35) * bpow radix2 (-69)) by (rewrite <- bpow_plus; reflexivity);
            rewrite H; apply Rmult_le_compat; try apply bpow_ge_0; [exact (proj1 Rdh) | exact (proj1 Re1)])) as T.
    rewrite D1, H1 in T. exact T. }
  destruct (two_prod64 dh e1h) as [q qp] eqn:TPQ.
  unfold dw_at in Dq. destruct (dw_inj _ _ _ _ Dq) as [Q1 Q2].
  assert (Z1' : fst (cf_z fma x) i = zh) by exact Z1.
  assert (Z2' : snd (cf_z fma x) i = zl) by exact Z2.
  set (e1l := fadd e1p (fadd (fmul normal_center_1_hi zl) (fmul normal_center_1_lo zh))).
  set (dl := fadd dp (fmul normal_density_lo (x i))).
  set (t3 := fadd normal_center_3_hi (fmul zh (NormalCenterFastTail.normal_center_tail64 zh 8))).
  set (e2 := fmul (fmul zh zh) (fadd normal_center_2_hi (fmul zh t3))).
  assert (Hrest : cf_rest fma x i = fadd dl (fadd qp (fadd (fadd (fmul dh e1l) (fmul dl e1h)) (fmul dh e2)))).
  { unfold cf_rest, cf_dl, cf_e1l, cf_e2, cf_t3, cf_z. cbv [vadd vmul vsplat].
    rewrite D2, H1, H2, Q2, D1. unfold cf_z in Z1'. rewrite Z1, Z2, TL. reflexivity. }
  pose proof (vfast_two_sum_lane (fst (cf_d fma x)) (fst (cf_q fma x)) i) as V1.
  rewrite D1, Q1 in V1.
  destruct (fast_two_sum64 dh q) as [s s2] eqn:FS.
  assert (S1 : fst (cf_s fma x) i = s) by exact (f_equal fst V1).
  assert (S2 : snd (cf_s fma x) i = s2) by exact (f_equal snd V1).
  pose proof (vfast_two_sum_lane (fst (cf_s fma x)) (vadd (snd (cf_s fma x)) (cf_rest fma x)) i) as V2.
  unfold normal_center_first_parts64. rewrite TP, TP1, TPD, TPQ, FS.
  unfold dw_at, cf_parts. rewrite V2. cbv [vadd]. rewrite S1, S2, Hrest. reflexivity.
Qed.

Local Transparent fadd fsub fmul fneg flt fle b64_abs bits_of_b64 b64_of_bits.

(** Neither [cdf] nor [centered] has a special value on the central interval. *)
Lemma special_none_central op x : (op = NormalCdf \/ op = NormalCentered) -> finite x ->
  bpow radix2 (-33) <= Rabs (B x) <= /2 -> normal_special64 op x = None.
Proof.
  intros Op F X.
  assert (Nn : is_nan 53 1024 x = false) by (destruct x; try reflexivity; cbn in F; discriminate).
  assert (Fz : finite normal_zero) by reflexivity. assert (Zv : B normal_zero = 0) by reflexivity.
  pose proof (bpow_gt_0 radix2 (-33)) as P33.
  assert (Ne : normal_eq x normal_zero = false).
  { destruct (normal_eq x normal_zero) eqn:E; [| reflexivity]. exfalso.
    apply (normal_eq_true _ _ F Fz) in E. rewrite Zv in E. rewrite E, Rabs_R0 in X. lra. }
  unfold normal_special64. rewrite Nn, Ne.
  assert (Xa : Rabs (B x) <= /2) by exact (proj2 X).
  destruct X as [X1 X2]. apply Rabs_le_inv in X2 as [Xl Xh].
  destruct Op as [-> | ->].
  - destruct normal_cdf_one_ok as [Fo Ov]. destruct normal_tail_zero_ok as [Ft Tv].
    assert (Fn : finite (fneg normal_tail_zero)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Ft).
    assert (Nv : B (fneg normal_tail_zero) = - B normal_tail_zero) by apply B2R_Bopp.
    assert (Big : 8 < 4668184281381965 / 2 ^ 49) by interval with (i_prec 80).
    assert (Big2 : 8 < 5416339707476952 / 2 ^ 47) by interval with (i_prec 80).
    assert (E1 : normal_le normal_cdf_one x = false) by (apply (normal_le_false _ _ Fo F); rewrite Ov; lra).
    assert (E2 : normal_le x (fneg normal_tail_zero) = false) by (apply (normal_le_false _ _ F Fn); rewrite Nv, Tv; lra).
    rewrite E1, E2. reflexivity.
  - destruct normal_centered_half_ok as [Fo Ov].
    assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact F).
    assert (Big : 8 < 4714361854172776 / 2 ^ 49) by interval with (i_prec 80).
    assert (E1 : normal_le normal_centered_half (b64_abs x) = false).
    { apply (normal_le_false _ _ Fo Fa). rewrite Ov, B_abs. lra. }
    rewrite E1. reflexivity.
Qed.

Lemma first_stage_central op x : (op = NormalCdf \/ op = NormalCentered) -> finite x ->
  bpow radix2 (-33) <= Rabs (B x) <= /2 -> normal_first64 op x = normal_center_first64 op x.
Proof.
  intros Op F X.
  assert (Fa : finite (b64_abs x)) by (unfold b64_abs; destruct x; exact F).
  assert (F36 : finite normal_thirty_six) by (exact (bits_finite 4630263366890291200 false 5066549580791808 (-47) eq_refl)).
  assert (V36 : B normal_thirty_six = 36) by (change (5066549580791808 * bpow radix2 (-47) = 36); bpow_num; field).
  destruct (erfcx_pow2_ok (-1) ltac:(lia)) as [Fh Hv].
  destruct (erfcx_pow2_ok (-33) ltac:(lia)) as [Fs Sv]. change (bpow radix2 (-1)) with (/2) in Hv.
  assert (E1 : normal_lt normal_thirty_six (b64_abs x) = false).
  { apply (normal_lt_false _ _ F36 Fa). rewrite B_abs, V36. lra. }
  assert (E2 : normal_le (b64_abs x) (erfcx_pow2 (-1)) = true).
  { apply (normal_le_true _ _ Fa Fh). rewrite B_abs, Hv. lra. }
  assert (E3 : normal_lt (b64_abs x) (erfcx_pow2 (-33)) = false).
  { apply (normal_lt_false _ _ Fa Fs). rewrite B_abs, Sv. lra. }
  destruct Op as [-> | ->]; unfold normal_first64; rewrite E1, E2, E3; reflexivity.
Qed.

(** The first stage's acceptance on lanes ([center_first]). *)
Definition cfa_e (p : dwv) : vec := vmul (vabs (fst p)) (vsplat normal_tail_first_e).
Definition cfa_cdf (p : dwv) : dwv :=
  let uv := vfast_two_sum (vsplat (erfcx_pow2 (-1))) (fst p) in (fst uv, vadd (snd uv) (snd p)).
Definition cfa_low (y : dwv) (e : vec) : vec := vadd (fst y) (vsub (snd y) e).
Definition cfa_high (y : dwv) (e : vec) : vec := vadd (fst y) (vadd (snd y) e).
Definition cfa_ok (y : dwv) (e : vec) : vmask := veq_u (vto_bits (cfa_low y e)) (vto_bits (cfa_high y e)).

Lemma cfa_scalar y e i v : cfa_ok y e i = true -> cfa_low y e i = v ->
  normal_interval_decide64 (fst y i) (snd y i) (e i) = Some v.
Proof.
  intros D L.
  assert (G : normal_interval_decide64 (fst y i) (snd y i) (e i) =
    if Z.eqb (bits_of_b64 (cfa_low y e i)) (bits_of_b64 (cfa_high y e i)) then Some (cfa_low y e i) else None) by reflexivity.
  assert (D' : Z.eqb (bits_of_b64 (cfa_low y e i)) (bits_of_b64 (cfa_high y e i)) = true) by exact D.
  rewrite G, D', L. reflexivity.
Qed.

Lemma entry_of_first op x v : normal_special64 op x = None -> normal_first64 op x = Some v -> normal_entry64 op x = v.
Proof. intros S F. unfold normal_entry64, normal_regular64. rewrite S, F. reflexivity. Qed.

Local Opaque fadd fsub fmul fneg flt fle b64_abs bits_of_b64 b64_of_bits.

Theorem cf_entry_cent fma x i : finite (x i) -> bpow radix2 (-33) <= Rabs (B (x i)) <= /2 ->
  cfa_ok (cf_parts fma x) (cfa_e (cf_parts fma x)) i = true ->
  normal_entry64 NormalCentered (x i) = cfa_low (cf_parts fma x) (cfa_e (cf_parts fma x)) i.
Proof.
  intros F X D.
  pose proof (cfa_scalar _ _ i _ D eq_refl) as Dec.
  pose proof (cf_parts_lane fma x i F X) as P. unfold dw_at in P.
  destruct (normal_center_first_parts64 (x i)) as [ch cl] eqn:CP.
  pose proof (f_equal fst P) as P1. pose proof (f_equal snd P) as P2. cbn [fst snd] in P1, P2.
  rewrite P1, P2 in Dec.
  assert (E : cfa_e (cf_parts fma x) i = fmul (b64_abs ch) normal_tail_first_e) by (unfold cfa_e, vmul, vabs, vsplat; rewrite P1; reflexivity).
  rewrite E in Dec.
  assert (F1 : normal_first64 NormalCentered (x i) = Some (cfa_low (cf_parts fma x) (cfa_e (cf_parts fma x)) i)).
  { rewrite (first_stage_central NormalCentered (x i) (or_intror eq_refl) F X). unfold normal_center_first64. rewrite CP. exact Dec. }
  exact (entry_of_first _ _ _ (special_none_central _ _ (or_intror eq_refl) F X) F1).
Qed.

Theorem cf_entry_cdf fma x i : finite (x i) -> bpow radix2 (-33) <= Rabs (B (x i)) <= /2 ->
  cfa_ok (cfa_cdf (cf_parts fma x)) (cfa_e (cf_parts fma x)) i = true ->
  normal_entry64 NormalCdf (x i) = cfa_low (cfa_cdf (cf_parts fma x)) (cfa_e (cf_parts fma x)) i.
Proof.
  intros F X D.
  pose proof (cfa_scalar _ _ i _ D eq_refl) as Dec.
  pose proof (cf_parts_lane fma x i F X) as P. unfold dw_at in P.
  destruct (normal_center_first_parts64 (x i)) as [ch cl] eqn:CP.
  pose proof (f_equal fst P) as P1. pose proof (f_equal snd P) as P2. cbn [fst snd] in P1, P2.
  pose proof (vfast_two_sum_lane (vsplat (erfcx_pow2 (-1))) (fst (cf_parts fma x)) i) as V.
  change (vsplat (erfcx_pow2 (-1)) i) with (erfcx_pow2 (-1)) in V. rewrite P1 in V.
  destruct (fast_two_sum64 (erfcx_pow2 (-1)) ch) as [u v] eqn:FS.
  assert (V1 : fst (vfast_two_sum (vsplat (erfcx_pow2 (-1))) (fst (cf_parts fma x))) i = u) by exact (f_equal fst V).
  assert (V2 : snd (vfast_two_sum (vsplat (erfcx_pow2 (-1))) (fst (cf_parts fma x))) i = v) by exact (f_equal snd V).
  assert (U1 : fst (cfa_cdf (cf_parts fma x)) i = u) by exact V1.
  assert (U2 : snd (cfa_cdf (cf_parts fma x)) i = fadd v cl) by (unfold cfa_cdf; cbv [vadd]; cbn [fst snd]; rewrite V2, P2; reflexivity).
  rewrite U1, U2 in Dec.
  assert (E : cfa_e (cf_parts fma x) i = fmul (b64_abs ch) normal_tail_first_e) by (unfold cfa_e, vmul, vabs, vsplat; rewrite P1; reflexivity).
  rewrite E in Dec.
  assert (F1 : normal_first64 NormalCdf (x i) = Some (cfa_low (cfa_cdf (cf_parts fma x)) (cfa_e (cf_parts fma x)) i)).
  { rewrite (first_stage_central NormalCdf (x i) (or_introl eq_refl) F X). unfold normal_center_first64. rewrite CP, FS. exact Dec. }
  exact (entry_of_first _ _ _ (special_none_central _ _ (or_introl eq_refl) F X) F1).
Qed.
