(** Raw-word transcription of both normal quantile tiers. The two log
    arguments are instantiated by the existing IEEE models in the driver;
    no Rust reduction, table index or floating-point intermediate crosses
    the extraction boundary. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List.
From Flocq Require Import Core Sterbenz IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add Binary64Mul IEEE64 IEEE64Add
  IEEE64Mul IEEE64Eft Encodings.
Require Import QuantileTable QuantileRounding.
Open Scope Z_scope.

Definition quantile_word (cell : list Z) i := b64_of_bits (nth i cell 0).

Definition quantile_rest (cell : list Z) t :=
  let c i := quantile_word cell (2+i)%nat in
  let t2 := fmul t t in
  let t4 := fmul t2 t2 in
  let pair i := fadd (c i) (fmul t (c (S i))) in
  let four i := fadd (pair i) (fmul t2 (pair (i+2)%nat)) in
  let upper := fadd (four 4%nat) (fmul t4 (four 8%nat)) in
  fadd (fmul t2 (pair 2%nat)) (fmul t4 upper).

Definition quantile_linear c0 c1 t :=
  let '(p, pe) := two_prod64 t c1 in
  let '(s, se) := two_sum64 c0 p in (s, pe, se).

Definition quantile_eval (fast : bool) cell t low :=
  let word := quantile_word cell in
  let rest := quantile_rest cell t in
  let c0 := word 2%nat in
  let c1 := word 3%nat in
  if fast then fadd (fadd c0 (fmul t c1)) rest else
  let '(s, pe, se) := quantile_linear c0 c1 t in
  let lo := fadd (word 14%nat)
                (fadd (fmul t (word 15%nat)) (fmul low c1)) in
  fadd s (fadd (fadd lo (fadd pe se)) rest).

Definition quantile_cell (fast : bool) i t0 low :=
  let cell := nth (Z.to_nat i) quantile_cells nil in
  let word := quantile_word cell in
  let mid := word 0%nat in
  let scale := word 1%nat in
  let t := fmul (if i <? 23 then fsub mid t0 else fsub t0 mid) scale in
  quantile_eval fast cell t (fmul low scale).

Definition quantile_one := b64_of_bits (1023 * 2^52).
Definition quantile_q p := if p <? 1022 * 2^52 then b64_of_bits p
                           else fsub quantile_one (b64_of_bits p).
Definition quantile_center_index q :=
  if q <? 1021 * 2^52 then (q - 1020 * 2^52) / 2^49
  else Z.min 22 (8 + (q - 1021 * 2^52) / 2^48).
Definition quantile_log_index y := 23 + (y - 1024 * 2^52) / 2^48.

Definition quantile_regular (fast : bool)
    (log1 : f64 -> f64) (log2 : f64 -> f64 * f64) p :=
  let q := quantile_q p in
  let b := bits_of_b64 q in
  let zero := b64_of_bits 0 in
  let z :=
    if b <? 1020 * 2^52 then
      let '(h,l) := if fast then (log1 q, zero) else log2 q in
      let y := fneg h in
      quantile_cell fast (quantile_log_index (bits_of_b64 y)) y (fneg l)
    else quantile_cell fast (quantile_center_index b) q zero in
  bits_of_b64 (if p <? 1022 * 2^52 then fneg z else z).

Definition quantile_entry fast log1 log2 p :=
  let m := p mod 2^63 in
  if 2047 * 2^52 <? m then p else
  if m =? 0 then 4095 * 2^52 else
  if p =? 1023 * 2^52 then 2047 * 2^52 else
  if p =? 1022 * 2^52 then 0 else
  if 1023 * 2^52 <? p then 2047 * 2^52 + 2^51 else
  quantile_regular fast log1 log2 p.

Theorem quantile_special fast log1 log2 :
  let f := quantile_entry fast log1 log2 in
  f 0 = 4095 * 2^52 /\ f (2^63) = 4095 * 2^52 /\
  f (1022 * 2^52) = 0 /\ f (1023 * 2^52) = 2047 * 2^52 /\
  f (2047 * 2^52) = 2047 * 2^52 + 2^51 /\
  f (4095 * 2^52) = 2047 * 2^52 + 2^51.
Proof. repeat split; reflexivity. Qed.

Theorem quantile_nan fast log1 log2 p :
  2047 * 2^52 < p mod 2^63 -> quantile_entry fast log1 log2 p = p.
Proof. intro H; unfold quantile_entry.
  rewrite (proj2 (Z.ltb_lt _ _) H); reflexivity. Qed.

Theorem quantile_outside fast log1 log2 p :
  p mod 2^63 <= 2047 * 2^52 -> p mod 2^63 <> 0 -> 1023 * 2^52 < p ->
  quantile_entry fast log1 log2 p = 2047 * 2^52 + 2^51.
Proof.
  intros H N P. unfold quantile_entry.
  rewrite (proj2 (Z.ltb_ge _ _) H), (proj2 (Z.eqb_neq _ _) N),
    (proj2 (Z.eqb_neq p (1023*2^52)) ltac:(lia)),
    (proj2 (Z.eqb_neq p (1022*2^52)) ltac:(lia)),
    (proj2 (Z.ltb_lt _ _) P). reflexivity.
Qed.

Theorem quantile_center_index_ok q :
  1020 * 2^52 <= q < 1022 * 2^52 -> 0 <= quantile_center_index q < 23.
Proof.
  intros H; unfold quantile_center_index.
  destruct (q <? 1021 * 2^52) eqn:L.
  - apply Z.ltb_lt in L. split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia.
  - apply Z.ltb_ge in L.
    assert (0 <= (q - 1021 * 2^52) / 2^48) by (apply Z.div_pos; lia).
    lia.
Qed.

(** The Rust index uses the high 16 bits and a saturating subtraction.
    Count each upper-binade bin twice, then halve and cap at cell 22. *)
Theorem quantile_center_bins q :
  1020 * 2^52 <= q < 1022 * 2^52 ->
  let bin := q / 2^48 - 16320 in
  0 <= bin < 32 /\
  Z.min 22 ((bin + Z.max 0 (bin - 16)) / 2) = quantile_center_index q.
Proof.
  intros H. unfold quantile_center_index.
  assert (D : forall x y, 0 < y -> y * (x/y) <= x < y * (x/y) + y).
  { intros x y Hy. pose proof (Z.div_mod x y ltac:(lia)).
    pose proof (Z.mod_pos_bound x y Hy). lia. }
  pose proof (D q (2^48) ltac:(lia)).
  pose proof (D (q - 1020 * 2^52) (2^49) ltac:(lia)).
  pose proof (D (q - 1021 * 2^52) (2^48) ltac:(lia)).
  pose proof (D (q / 2^48 - 16320 + Z.max 0 (q / 2^48 - 16320 - 16)) 2 ltac:(lia)).
  destruct (q <? 1021 * 2^52) eqn:L.
  - apply Z.ltb_lt in L. cbn zeta. lia.
  - apply Z.ltb_ge in L. cbn zeta. lia.
Qed.

Theorem quantile_log_index_ok y :
  1024 * 2^52 <= y < 1032 * 2^52 + 8 * 2^48 ->
  23 <= quantile_log_index y < Z.of_nat (length quantile_cells).
Proof.
  change (Z.of_nat (length quantile_cells)) with 159.
  intros H. unfold quantile_log_index.
  assert (0 <= (y - 1024 * 2^52) / 2^48) by (apply Z.div_pos; lia).
  assert ((y - 1024 * 2^52) / 2^48 < 136) by (apply Z.div_lt_upper_bound; lia).
  lia.
Qed.

Open Scope R_scope.

Theorem quantile_upper_exact x : finite x -> /2 <= B x <= 1 ->
  finite (fsub quantile_one x) /\ B (fsub quantile_one x) = 1 - B x.
Proof.
  intros Fx H.
  assert (F : finite quantile_one) by reflexivity.
  assert (O : B quantile_one = 1).
  { unfold quantile_one. rewrite (bits_val (1023*2^52) false 4503599627370496 52 eq_refl).
    change (4503599627370496 / 2^52 = 1). field. }
  destruct (fsub_ok 1 0 _ _ F Fx ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as [Fs V].
  - unfold bnd; rewrite O; change (bpow radix2 0) with 1.
    rewrite Rabs_pos_eq by lra. lra.
  - split; [exact Fs|]. rewrite V. rewrite round_generic.
    + now rewrite O.
    + exact _.
    + apply sterbenz; [exact _ | exact _ | apply B_fmt | apply B_fmt | rewrite O; lra].
Qed.

Theorem quantile_linear_exact a b t :
  finite a -> finite b -> finite t ->
  Rabs (B a) <= 64 -> /64 <= B b <= 1 -> Rabs (B t) <= 1 ->
  (B t = 0 \/ bpow radix2 (-49) <= Rabs (B t)) ->
  let '(s, pe, se) := quantile_linear a b t in
  finite s /\ finite pe /\ finite se /\ B s + B pe + B se = B a + B t * B b /\
  B pe = B t * B b - rndF (B t * B b) /\
  B s = rndF (B a + rndF (B t * B b)).
Proof.
  intros Fa Fb Ft A Bnd T L.
  assert (D : in_two_prod_domain (B t) (B b)).
  { destruct L as [L|L].
    - left; rewrite L; ring.
    - right; rewrite Rabs_mult, (Rabs_pos_eq (B b)) by lra.
      apply Rle_trans with (bpow radix2 (-49) * bpow radix2 (-6)).
      + rewrite <- bpow_plus; apply bpow_le; lia.
      + apply Rmult_le_compat; try apply bpow_ge_0; [exact L |].
        change (bpow radix2 (-6)) with (/64). lra. }
  assert (Tb : Rabs (B t) <= bpow radix2 0) by exact T.
  assert (Bb : Rabs (B b) <= bpow radix2 0) by (rewrite Rabs_pos_eq by lra; exact (proj2 Bnd)).
  pose proof (two_prod_ieee 0 0 t b Ft Fb Tb Bb ltac:(lia) ltac:(lia) ltac:(lia) D) as E.
  pose proof (two_prod64_ok 0 0 t b Ft Fb (bnd_of_pow _ _ Tb) (bnd_of_pow _ _ Bb)
              ltac:(lia) ltac:(lia) ltac:(lia)) as R.
  unfold quantile_linear. destruct (two_prod64 t b) as [p pe].
  destruct E as [Fp [Fe [Ep P]]]. destruct R as [_ [_ [_ [Bound _]]]].
  assert (Ap : Rabs (B a) <= bpow radix2 1020).
  { apply Rle_trans with (bpow radix2 6); [exact A | apply bpow_le; lia]. }
  assert (Pp : Rabs (B p) <= bpow radix2 1020).
  { apply Rle_trans with (bpow radix2 0); [|apply bpow_le; lia].
    unfold bnd in Bound; cbn [fst] in Bound; rewrite Rmult_1_l in Bound. exact Bound. }
  pose proof (two_sum_ieee a p Fa Fp Ap Pp) as S.
  destruct (two_sum64 a p) as [s se].
  destruct S as [Fs [Fse [Es V]]]. rewrite <- Ep. repeat split; try assumption; lra.
Qed.
