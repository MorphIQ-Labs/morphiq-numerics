(** [erfcx]'s middle positive tail on lanes ([asymptotic] in
    [crates/morphiq-numerics/src/erfcx/lanes.rs]): on every lane with
    [16 <= x <= 512] the pair it returns is the scalar [middle64] of the lane's
    argument.

    The four error-free products ([x * (1/x)], [yh * yh] and the two
    double-word products) are Dekker-exact on their lane values, whose ranges
    the scalar lemmas give ([middle_lane]); every other operation is the
    scalar's, in its order. *)

From Coq Require Import Reals ZArith Lia Lra List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add IEEE64Mul IEEE64Eft LaneModel LaneInt LaneDw LaneTwoProd.
Require Import StageGappa ErfcxReciprocal ErfcxSquare ErfcxEntryTables ErfcxMiddlePolynomial ErfcxProduct
  ErfcxMiddleValue LaneLn1p LaneLogRadix.
Open Scope R_scope.

Section Lanes.
Variable fma : bool.

Definition er_recip (x : vec) : dwv :=
  let yh := vdiv (vsplat one) x in
  let sp := vtwo_prod fma x yh in
  (yh, vmul (vsub (vsub (vsplat one) (fst sp)) (snd sp)) yh).

Definition er_square (y : dwv) : dwv :=
  let sp := vtwo_prod fma (fst y) (fst y) in
  (fst sp, vadd (snd sp) (vmul (vmul (vsplat two) (fst y)) (snd y))).

Definition er_poly (th : vec) : vec :=
  vadd (vsplat pa0) (vmul th (vadd (vsplat pa1) (vmul th (vadd (vsplat pa2) (vmul th
  (vadd (vsplat pa3) (vmul th (vadd (vsplat pa4) (vmul th (vadd (vsplat pa5) (vmul th
  (vadd (vsplat pa6) (vmul th (vsplat pa7)))))))))))))).

Definition er_correction (t : dwv) : dwv :=
  let th := fst t in let tl := snd t in
  let pp := er_poly th in
  let w1 := vfast_two_sum (vsplat one) (vmul (vsplat neg_half) th) in
  let v := vmul (vmul th (vadd th (vmul (vsplat two) tl))) pp in
  let w2 := vfast_two_sum (fst w1) v in
  (fst w2, vadd (snd w2) (vsub (snd w1) (vmul (vsplat half) tl))).

Definition er_middle (x : vec) : dwv :=
  let r := er_recip x in
  let c := er_correction (er_square r) in
  let z := vmul_dw fma (vsplat cs, vsplat csl) r in
  vmul_dw fma z c.
End Lanes.

Definition dw_at (d : dwv) (i : nat) : f64 * f64 := (fst d i, snd d i).

Lemma dw_inj d i a b : dw_at d i = (a, b) -> fst d i = a /\ snd d i = b.
Proof. intros H. split; [exact (f_equal fst H) | exact (f_equal snd H)]. Qed.

Ltac inj H a b := destruct (dw_inj _ _ _ _ H) as [a b]; clear H.

Lemma dom_of v : /1073741824 <= Rabs v -> bpow radix2 (-969) <= Rabs v.
Proof.
  intros H. apply Rle_trans with (bpow radix2 (-30)); [apply bpow_le; lia | ].
  change (bpow radix2 (-30)) with (/1073741824). exact H.
Qed.

Lemma abs_le_pos v e r : bpow radix2 e = r -> 0 <= v <= r -> Rabs v <= bpow radix2 e.
Proof. intros E [A B]. rewrite E, Rabs_pos_eq by lra. exact B. Qed.

Lemma er_correction_lane t i : dw_at (er_correction t) i = correction64 (fst t i) (snd t i).
Proof. reflexivity. Qed.

Lemma er_recip_lane fma x i : finite (x i) -> 16 <= B (x i) <= 512 ->
  dw_at (er_recip fma x) i = reciprocal64 (x i).
Proof.
  intros Fx X.
  pose proof (reciprocal_ieee (x i) Fx X) as R.
  unfold reciprocal64 in R |- *.
  destruct (two_prod64 (x i) (fdiv one (x i))) as [p pe] eqn:TP.
  cbn iota in R. destruct R as [Fyh [Fyl [[Yh1 Yh2] _]]]. destruct X as [X1 X2].
  assert (Pr : 16 * /512 <= B (x i) * B (fdiv one (x i)))
    by (apply Rmult_le_compat; [lra | lra | lra | lra]).
  pose proof (vtwo_prod_snd fma 9 (-4) x (vdiv (vsplat one) x) i Fx Fyh
    (abs_le_pos (B (x i)) 9 512 ltac:(reflexivity) ltac:(split; lra))
    (abs_le_pos (B (fdiv one (x i))) (-4) (/16) ltac:(reflexivity) ltac:(split; lra))
    ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(right; apply dom_of; change (B (vdiv (vsplat one) x i)) with (B (fdiv one (x i))); rewrite Rabs_mult, (Rabs_pos_eq (B (x i))) by lra;
          rewrite (Rabs_pos_eq (B (fdiv one (x i)))) by lra;
          lra)) as SP.
  pose proof (two_prod64_fst (x i) (fdiv one (x i))) as PF. rewrite TP in PF. cbn [fst] in PF.
  assert (L : dw_at (er_recip fma x) i = (fdiv one (x i),
    fmul (fsub (fsub one (fmul (x i) (fdiv one (x i)))) (snd (vtwo_prod fma x (vdiv (vsplat one) x)) i)) (fdiv one (x i))))
    by reflexivity.
  change (vdiv (vsplat one) x i) with (fdiv one (x i)) in SP.
  rewrite L, SP, TP. cbn [snd]. rewrite PF. reflexivity.
Qed.

Lemma dom_cs yh : /512 <= B yh <= /16 -> in_two_prod_domain (B cs) (B yh).
Proof.
  intros [Y1 Y2]. destruct cs_range as [[C1 C2] [C3 _]].
  right. apply dom_of. rewrite Rabs_mult, (Rabs_pos_eq (B cs)) by lra. rewrite (Rabs_pos_eq (B yh)) by lra.
  assert (Pr : /2 * /512 <= B cs * B yh) by (apply Rmult_le_compat; lra). lra.
Qed.

Lemma dom_zw zh w : /2^21 <= B zh <= 8 -> 998/1000 <= B w <= 1001/1000 -> in_two_prod_domain (B zh) (B w).
Proof.
  intros [Z1 Z2] [W1 W2]. right. apply dom_of.
  replace (2^21) with 2097152 in Z1 by ring.
  assert (0 < B zh) by (assert (0 < /2097152) by (apply Rinv_0_lt_compat; lra); lra).
  rewrite Rabs_mult, (Rabs_pos_eq (B zh)) by lra. rewrite (Rabs_pos_eq (B w)) by lra.
  assert (Pr : /2097152 * (998/1000) <= B zh * B w) by (apply Rmult_le_compat; lra). lra.
Qed.

Lemma product64_mul64 ah al bh bl : product64 ah al bh bl = mul64 ah al bh bl.
Proof. reflexivity. Qed.

Lemma er_square_lane fma r i yh yl : fst r i = yh -> snd r i = yl -> finite yh -> /512 <= B yh <= /16 ->
  dw_at (er_square fma r) i = square64 yh yl.
Proof.
  intros H1 H2 Fy [Y1 Y2].
  unfold square64. destruct (two_prod64 yh yh) as [p e] eqn:TP.
  pose proof (vtwo_prod_snd fma (-4) (-4) (fst r) (fst r) i ltac:(rewrite H1; exact Fy) ltac:(rewrite H1; exact Fy)
    (abs_le_pos (B (fst r i)) (-4) (/16) ltac:(reflexivity) ltac:(rewrite H1; split; lra))
    (abs_le_pos (B (fst r i)) (-4) (/16) ltac:(reflexivity) ltac:(rewrite H1; split; lra))
    ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(right; apply dom_of; rewrite H1, Rabs_mult, (Rabs_pos_eq (B yh)) by lra;
          assert (Pr : /512 * /512 <= B yh * B yh) by (apply Rmult_le_compat; lra); lra)) as SP.
  rewrite H1 in SP.
  pose proof (two_prod64_fst yh yh) as PF. rewrite TP in PF. cbn [fst] in PF.
  assert (L : dw_at (er_square fma r) i = (fmul (fst r i) (fst r i),
    fadd (snd (vtwo_prod fma (fst r) (fst r)) i) (fmul (fmul two (fst r i)) (snd r i)))) by reflexivity.
  rewrite L, SP, H1, H2, TP. cbn [snd]. rewrite PF. reflexivity.
Qed.

Theorem er_middle_lane fma x i : finite (x i) -> 16 <= B (x i) <= 512 ->
  dw_at (er_middle fma x) i = middle64 (x i).
Proof.
  intros Fx X.
  pose proof (er_recip_lane fma x i Fx X) as Rl.
  pose proof (reciprocal_ieee (x i) Fx X) as R.
  pose proof (reciprocal_square_ieee (x i) Fx X) as Sq.
  unfold reciprocal_square64 in Sq. unfold middle64.
  destruct (reciprocal64 (x i)) as [yh yl] eqn:RR.
  destruct R as [Fyh [Fyl [Yh [Yl [Yq Ye]]]]].
  unfold dw_at in Rl. inj Rl H1 H2.
  pose proof (er_square_lane fma (er_recip fma x) i yh yl H1 H2 Fyh Yh) as Sl.
  destruct (square64 yh yl) as [th tl] eqn:SQ.
  destruct Sq as [Fth [Ftl [Th [Te Tq]]]].
  unfold dw_at in Sl. inj Sl T1 T2.
  pose proof (correction_ieee th tl Fth Ftl Th Tq) as W.
  pose proof (er_correction_lane (er_square fma (er_recip fma x)) i) as Cl.
  rewrite T1, T2 in Cl.
  destruct (correction64 th tl) as [w wl] eqn:CW.
  destruct W as [Fw [Fwl [We [Wh Wq]]]].
  destruct cs_ok as [Fcs [_ _]]. destruct csl_ok as [Fcsl [_ _]].
  destruct cs_range as [Ch [Chlo Cq]].
  assert (Yq' : - /2^51 <= B yl/B yh <= /2^51) by nra.
  pose proof (product_ieee cs csl yh yl Fcs Fcsl Fyh Fyl ltac:(lra) ltac:(lra) Cq Yq') as Z.
  assert (Zl : dw_at (vmul_dw fma (vsplat cs, vsplat csl) (er_recip fma x)) i = product64 cs csl yh yl).
  { rewrite product64_mul64.
    pose proof (vmul_dw_lane fma (vsplat cs, vsplat csl) (er_recip fma x) i 0 (-4) Fcs (eq_ind_r (fun v => finite v) Fyh H1)
      (abs_le_pos (B cs) 0 1 ltac:(reflexivity) ltac:(split; lra))
      (abs_le_pos (B (fst (er_recip fma x) i)) (-4) (/16) ltac:(reflexivity) ltac:(rewrite H1; split; lra))
      ltac:(lia) ltac:(lia) ltac:(lia)
      (eq_ind_r (fun v => in_two_prod_domain (B (fst (vsplat cs, vsplat csl) i)) (B v)) (dom_cs yh Yh) H1)) as M.
    exact (eq_trans M (f_equal2 (mul64 cs csl) H1 H2)). }
  destruct (product64 cs csl yh yl) as [zh zl] eqn:PZ.
  destruct Z as [Fzh [Fzl [Ze [Zh [Zq Zscale]]]]].
  assert (CZ : 9/8192 <= B cs*B yh <= 5/128) by nra.
  assert (Zid : B zh = (B zh/(B cs*B yh))*(B cs*B yh)) by (field; split; lra).
  assert (Zh' : /1024 <= B zh <= 2).
  { set (p := B cs*B yh) in *. set (r := B zh/p) in *. clear - CZ Zscale Zid. nra. }
  pose proof (vmul_dw_lane fma (vmul_dw fma (vsplat cs, vsplat csl) (er_recip fma x))
    (er_correction (er_square fma (er_recip fma x))) i 3 1) as M2.
  unfold dw_at in Zl. inj Zl Z1 Z2. unfold dw_at in Cl. inj Cl Cw1 Cw2.
  assert (Zr : 0 <= B zh <= 8) by lra.
  assert (Wr : 0 <= B w <= 2) by lra.
  unfold er_middle. rewrite (product64_mul64 zh zl w wl).
  refine (eq_trans (M2 (eq_ind_r (fun v => finite v) Fzh Z1) (eq_ind_r (fun v => finite v) Fw Cw1)
    (abs_le_pos _ 3 8 ltac:(reflexivity) (eq_ind_r (fun v => 0 <= B v <= 8) Zr Z1))
    (abs_le_pos _ 1 2 ltac:(reflexivity) (eq_ind_r (fun v => 0 <= B v <= 2) Wr Cw1))
    ltac:(lia) ltac:(lia) ltac:(lia)
    (eq_ind_r (fun v => in_two_prod_domain (B (fst (vmul_dw fma (vsplat cs, vsplat csl) (er_recip fma x)) i)) (B v))
      (eq_ind_r (fun u => in_two_prod_domain (B u) (B w)) (dom_zw zh w Zh Wh) Z1) Cw1))
    (f_equal4 mul64 Z1 Z2 Cw1 Cw2)).
Qed.
