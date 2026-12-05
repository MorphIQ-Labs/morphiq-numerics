(** The proved IEEE 754 definitions (formal/binary64/IEEE64*.v), extracted to
    OCaml on raw binary64 bits, so formal/extraction/driver.ml can run them on
    the cross-check corpus and compare with the Rust library bit for bit. This
    ties the definitions the theorems describe to the code that ships: a
    mistranscribed operation shows as a mismatch. *)

From Coq Require Import ZArith List Extraction ExtrOcamlBasic.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 IEEE64Add IEEE64Mul IEEE64Div IEEE64Sqrt SqrtAlgorithm.
Require DwExp.
Require FastReduceEntry FastReduceViews.
Require FastReduceFirstTerm.
From Binary64 Require Reduce Energy ReductionBatch MaximumEncoding.

Definition of_bits (z : Z) : f64 := b64_of_bits z.
Definition pair_bits (p : f64 * f64) : Z * Z := (bits_of_b64 (fst p), bits_of_b64 (snd p)).

Definition x_two_sum a b := pair_bits (two_sum64 (of_bits a) (of_bits b)).
Definition x_fast_two_sum a b := pair_bits (fast_two_sum64 (of_bits a) (of_bits b)).
Definition x_two_prod a b := pair_bits (two_prod64 (of_bits a) (of_bits b)).
Definition x_add_f64 xh xl y := pair_bits (add_f64_64 (of_bits xh) (of_bits xl) (of_bits y)).
Definition x_add xh xl yh yl := pair_bits (add64 (of_bits xh) (of_bits xl) (of_bits yh) (of_bits yl)).
Definition x_sub xh xl yh yl := pair_bits (sub64 (of_bits xh) (of_bits xl) (of_bits yh) (of_bits yl)).
Definition x_mul_f64 xh xl y := pair_bits (mul_f64_64 (of_bits xh) (of_bits xl) (of_bits y)).
Definition x_mul xh xl yh yl := pair_bits (mul64 (of_bits xh) (of_bits xl) (of_bits yh) (of_bits yl)).
Definition x_div_f64 xh xl y := pair_bits (div_f64_64 (of_bits xh) (of_bits xl) (of_bits y)).
Definition x_div xh xl yh yl := pair_bits (div64 (of_bits xh) (of_bits xl) (of_bits yh) (of_bits yl)).
(** sqrt.rs's transcription, proved equal to [fsqrt] (SqrtAlgorithm.v). *)
Definition x_sqrt x := bits_of_b64 (sqrt_rs (of_bits x)).
(** exp_split's transcription (formal/fast/DwExp.v): a presence flag, the
    value's words and the exponent offset by 4096, or four zeros for [None]. *)
Definition x_exp_split xh xl : Z * Z * Z * Z :=
  match DwExp.dwexp64 (of_bits xh) (of_bits xl) with
  | Some (zh, zl, k) => (1%Z, bits_of_b64 zh, bits_of_b64 zl, (k + 4096)%Z)
  | None => (0%Z, 0%Z, 0%Z, 0%Z)
  end.

(** The slice reductions (formal/binary64/Reduce.v). *)
Definition of_list (l : list Z) : list f64 := List.map of_bits l.
Definition x_sum x := bits_of_b64 (Reduce.sum64 (of_list x)).
Definition x_sum2 x := bits_of_b64 (Reduce.sum2_64 (of_list x)).
Definition x_dot x y := bits_of_b64 (Reduce.dot64 (of_list x) (of_list y)).
Definition x_dot2 x y := bits_of_b64 (Reduce.dot2_64 (of_list x) (of_list y)).
Definition x_sum_squares x := bits_of_b64 (Reduce.sum_squares64 (of_list x)).
Definition x_sum_squares2 x := bits_of_b64 (Reduce.sum_squares2_64 (of_list x)).
Definition x_max_abs x := bits_of_b64 (Reduce.max_abs64 (of_list x)).
Definition x_distance_energy x y :=
  pair_bits (Energy.distance_energy64 (combine (of_list x) (of_list y))).
Definition x_complex_energy x y :=
  bits_of_b64 (Energy.complex64 (combine (of_list x) (of_list y))).
Definition x_fast_distance_energy x y :=
  pair_bits (FastReduceFirstTerm.seeded_pair (combine (of_list x) (of_list y))).
Definition x_fast_complex_energy x y :=
  bits_of_b64 (FastReduceFirstTerm.seeded_complex (combine (of_list x) (of_list y))).

Definition batch_view nr nc rs cs data : ReductionBatch.view :=
  {| ReductionBatch.storage := of_list data;
     ReductionBatch.row_count := Z.to_nat nr;
     ReductionBatch.column_count := Z.to_nat nc;
     ReductionBatch.row_stride := Z.to_nat rs;
     ReductionBatch.column_stride := Z.to_nat cs |}.
(* Prefix the output count so even a zero-row corpus line has an output word. *)
Definition batch_bits (values : list f64) :=
  Z.of_nat (length values) :: map bits_of_b64 values.
Definition x_sum_rows nr nc rs cs data :=
  batch_bits (ReductionBatch.sum_rows64 (batch_view nr nc rs cs data)).
Definition x_squares_rows nr nc rs cs data :=
  batch_bits (ReductionBatch.squares_rows64 (batch_view nr nc rs cs data)).
Definition x_maximum_rows nr nc rs cs data :=
  batch_bits (ReductionBatch.maximum_rows64 (batch_view nr nc rs cs data)).
Definition x_maximum_encoding := MaximumEncoding.encoding_maximum.
Definition x_maximum_encoding_rows nr nc rs cs data :=
  let values := map (fun r =>
    MaximumEncoding.encoding_maximum
      (map (fun c => nth (r * Z.to_nat rs + c * Z.to_nat cs)%nat data 0%Z)
        (seq 0 (Z.to_nat nc)))) (seq 0 (Z.to_nat nr)) in
  Z.of_nat (length values) :: values.
Definition x_dot_rows nr nc rs cs data shared :=
  batch_bits (ReductionBatch.dot_rows64 (batch_view nr nc rs cs data) (of_list shared)).
Definition x_complex_rows nr nc rs cs data ni ci ri si imaginary :=
  batch_bits (ReductionBatch.complex_rows64
    (batch_view nr nc rs cs data) (batch_view ni ci ri si imaginary)).
Definition x_fast_complex_rows nr nc rs cs data ni ci ri si imaginary :=
  batch_bits (FastReduceFirstTerm.seeded_rows
    (batch_view nr nc rs cs data) (batch_view ni ci ri si imaginary)).

Extraction "crosscheck.ml" x_sum x_sum2 x_dot x_dot2 x_sum_squares x_sum_squares2 x_max_abs
  x_distance_energy x_complex_energy
  x_fast_distance_energy x_fast_complex_energy x_fast_complex_rows
  x_sum_rows x_squares_rows x_maximum_rows x_dot_rows x_complex_rows
  x_maximum_encoding x_maximum_encoding_rows
  x_two_sum x_fast_two_sum x_two_prod x_add_f64 x_add x_sub
  x_mul_f64 x_mul x_div_f64 x_div x_sqrt x_exp_split.
