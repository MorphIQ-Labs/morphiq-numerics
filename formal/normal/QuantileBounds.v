(** Replay magnitude certificates directly from the binary64 table.
    All table words are exact multiples of 2^-256. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List Bool.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 Encodings Binary64Add.
Require Import Quantile QuantileTable QuantileIEEE QuantileRounding.
Local Open Scope Z_scope.

Definition qdecode w :=
  match binary_float_of_bits_aux 52 11 w with
  | F754_zero _ => (true,0)
  | F754_finite s m e => (-256 <=? e, cond_Zopp s (Zpos m)*2^(e+256))
  | _ => (false,0)
  end.
Definition qraw c i := qdecode (nth (2+i)%nat c 0).
Definition qz c i := snd (qraw c i).
Definition qden := 2^256.
Definition qbase c med := 99 * (if med : bool then qz c 1%nat else qz c 0%nat - qz c 1%nat).
Definition qlead (tail : bool) := if tail then 114 else 205.

Definition qtest c med tail :=
  let a := qz c 0%nat in let b := qz c 1%nat in let f := qbase c med in
  forallb (fun i => fst (qraw c i)) (seq 0 14) &&
  (100*qden <=? 16*f) && (f <=? 6400*qden) &&
  (Z.abs a <=? 64*qden) && (qden <=? 64*b) && (b <=? qden) &&
  (100*Z.abs a <=? 2*f) && (100*b <=? 2*f) &&
  (10000*(Z.abs a+2*b) <=? qlead tail*f) &&
  (if med then (a =? 0) && (qz c 12%nat =? 0) else true) &&
  (10000000000*Z.abs (qz c 12%nat) <=? f) &&
  (10000000000*Z.abs (qz c 13%nat) <=? f) &&
  forallb (fun i => if Nat.ltb i 4
    then 1000000*Z.abs (qz c i) <=? 11*f
    else 100000000*Z.abs (qz c i) <=? 3*f) (seq 2 10).

Definition qrow i := nth i quantile_cells nil.
Definition qmedian i := Nat.eqb i 22.
Definition qtail i := Nat.leb 23 i.

Theorem quantile_table_check i : (i < 159)%nat ->
  qtest (qrow i) (qmedian i) (qtail i) = true.
Proof.
  assert (H : forallb (fun j => qtest (qrow j) (qmedian j) (qtail j)) (seq 0 159) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. intro I. apply H. apply in_seq. lia.
Qed.

Open Scope R_scope.
Definition qreal z := IZR z / IZR qden.
Lemma qdecode_ok c i : fst (qraw c i) = true ->
  finite (qc c i) /\ B (qc c i) = qreal (qz c i).
Proof.
  unfold qc, quantile_word, qz, qraw, qdecode.
  generalize (nth (2+i)%nat c 0%Z). intros w.
  destruct (binary_float_of_bits_aux 52 11 w) as [s|s| |s m e] eqn:D;
    cbn [fst snd]; try discriminate; intro E.
  - split; [now apply (bits_finite_zero _ s)|].
    rewrite (bits_zero _ s D). unfold qreal, Rdiv. ring.
  - split; [now apply (bits_finite _ s m e)|].
    apply Z.leb_le in E.
    unfold b64_of_bits, binary_float_of_bits. rewrite B2R_FF2B, D.
    unfold FF2R, F2R, qreal, qden. cbn [Fnum Fexp].
    change 2%Z with (radix_val radix2) at 1 2.
    rewrite mult_IZR, (IZR_Zpower radix2 (e+256)) by lia.
    rewrite (IZR_Zpower radix2 256) by lia.
    rewrite bpow_plus. field. apply Rgt_not_eq, bpow_gt_0.
Qed.
