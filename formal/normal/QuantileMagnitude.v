(** Magnitude kernel at the original reduced probability. Both log
    implementations here are the ones used by the extraction driver. *)
From Coq Require Import Reals ZArith Lia Lra Psatz.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 IEEE64Add LaneModel SignBits.
Require Import Quantile QuantileLog QuantileIntervals QuantileIndex QuantileReduction
  QuantileCompose QuantileAnchorTable QuantileBounds QuantileCells QuantileRoot
  QuantileAnchors QuantileShift QuantileAnalytic NormalTailAnalytic.
Open Scope R_scope.

Definition qmag fast q :=
  if (bits_of_b64 q <? 1020*2^52)%Z then
    let '(h,l) := qlog fast q in
    let y := fneg h in
    quantile_cell fast (quantile_log_index (bits_of_b64 y)) y (fneg l)
  else quantile_cell fast (quantile_center_index (bits_of_b64 q)) q (b64_of_bits 0).

Lemma qcell_eq fast j y l : (0 <= j)%Z ->
  let i := Z.to_nat j in
  quantile_cell fast j y l =
  quantile_eval fast (qrow i) (qt i y) (fmul l (qscale_word i)).
Proof.
  intros J i. unfold quantile_cell,qt,qmid,qscale_word,qrow,qtail,i.
  destruct (Z.ltb_spec j 23), (Nat.leb_spec 23 (Z.to_nat j)); try lia; reflexivity.
Qed.

Lemma qdirect_result i fast q root :
  (i < 23)%nat -> (qstart i <= bits_of_b64 q < qstop i)%Z ->
  finite q -> normal_tail root = B q -> Rabs root <= 6/5 ->
  let l := fmul (b64_of_bits 0) (qscale_word i) in
  finite (quantile_eval fast (qrow i) (qt i q) l) /\
  qsteps fast root (B (quantile_eval fast (qrow i) (qt i q) l)).
Proof.
  intros I W F Q R l. assert (J : (i < 159)%nat) by lia.
  assert (C : qtail i = false) by (apply Nat.leb_gt; exact I).
  destruct (quantile_reduction_ok _ _ J F W) as [Ft [T [G [E M]]]].
  rewrite C in E.
  pose proof (proj1 (proj2 (proj2 (quantile_index_ok _ _ J W)))) as Fs.
  assert (Z : B (b64_of_bits 0) = 0) by reflexivity.
  destruct (QuantileIEEE.qmul_ok (b64_of_bits 0) _ eq_refl Fs
    ltac:(rewrite Z,Rmult_0_l,Rabs_R0; lra)) as [Fl L].
  rewrite Z,Rmult_0_l,round_0 in L by exact _. fold l in L,Fl.
  apply quantile_direct_steps; try assumption.
  - apply quantile_anchors; exact J.
  - unfold qcoordinate. split; [exact Ft|]. split; [exact T|]. split; [exact G|].
    split; [exact Fl|]. rewrite L,Rabs_R0. split; [lra|].
    intro H. specialize (M H). split; lra.
  - intro H. specialize (M H). lra.
  - exact (eq_trans Q E).
Qed.

Theorem quantile_magnitude_ok fast q :
  finite q -> 0 < B q < /2 ->
  exists root, 0 < root < 39 /\ normal_tail root = B q /\
    finite (qmag fast q) /\ qsteps fast root (B (qmag fast q)).
Proof.
  intros F P. destruct (qpositive_bits q F (proj1 P)) as [W V].
  set (w := bits_of_b64 q) in *.
  assert (A : Va 0 = 0) by (change (0*bpow radix2 (-1074)=0); ring).
  assert (B0 : Va 1 = bpow radix2 (-1074)) by (change (1*bpow radix2 (-1074)=bpow radix2 (-1074)); ring).
  assert (C : Va (1020*2^52) = /8)
    by (change (4503599627370496*/36028797018963968 = /8); field).
  assert (D : Va (1022*2^52) = /2)
    by (change (4503599627370496*/9007199254740992 = /2); field).
  assert (G : (0 < w < 1022*2^52)%Z).
  { destruct (Z.eq_dec w 0) as [Z|Z]; [rewrite Z in V; lra|].
    destruct (Z.eq_dec w (1022*2^52)) as [Z1|Z1]; [rewrite Z1 in V; lra|].
    destruct (Z_lt_ge_dec w (1022*2^52)); [lia|].
    pose proof (Va_lt (1022*2^52) w ltac:(lia)). lra. }
  assert (H : bpow radix2 (-1074) <= B q).
  { destruct (Z.eq_dec w 1) as [Z|Z]; [rewrite Z in V; lra|].
    pose proof (Va_lt 1 w ltac:(lia)). lra. }
  destruct (quantile_root_exists (B q) ltac:(lra)) as [root [R [Q [Lo Hi]]]].
  exists root. split; [exact R|]. split; [exact Q|].
  unfold qmag. fold w. destruct (Z.ltb_spec w (1020*2^52)).
  - assert (T : bpow radix2 (-1074) <= B q < /8).
    { pose proof (Va_lt w (1020*2^52) ltac:(lia)). lra. }
    pose proof (qlog_error fast q F T) as L.
    destruct (qlog fast q) as [a b]. cbn zeta in L. destruct L as [Fy [Fl [E X]]].
    pose proof (qlog_range _ T) as Z.
    pose proof (qlog_words _ _ Fy Z E) as Y.
    pose proof (quantile_log_segment _ Y) as [I S].
    rewrite qcell_eq by (pose proof (quantile_log_index_ok _ Y); lia).
    set (i := Z.to_nat (quantile_log_index (bits_of_b64 (fneg a)))) in *.
    assert (C1 : qtail i = true) by (apply Nat.leb_le; lia).
    destruct (quantile_shift_ok i fast _ _ _ (proj2 I) C1 S Fy Fl Z E X)
      as [Coord [x [Xt [Shift Eq]]]].
    apply (quantile_log_steps _ _ _ _ x _ (proj2 I) (quantile_anchors _ (proj2 I))
      C1 Coord Xt Shift (Lo (proj2 T))).
    unfold quantile_log_cell. rewrite <- Eq,Ropp_involutive,exp_ln by lra. exact Q.
  - assert (T : /8 <= B q).
    { destruct (Z.eq_dec w (1020*2^52)) as [Z|Z]; [rewrite Z in V; lra|].
      pose proof (Va_lt (1020*2^52) w ltac:(lia)). lra. }
    pose proof (quantile_center_segment w ltac:(lia)) as [I S].
    rewrite qcell_eq by (pose proof (quantile_center_index_ok w ltac:(lia)); lia).
    apply qdirect_result; [exact I|exact S|exact F|exact Q|exact (Hi T)].
Qed.
