(* Runs the extracted Q128 and Q256 transcriptions, rounding tests, exp's
   stages, exp's fallback reduction, fast value, accurate path and
   small-argument path, ln's reduction, ln's and ln_1p's accurate values and
   ln_1p's screens and stages H and B, asin's reduction, series, fast
   path, accurate path and entry, and asinh's fast path, exponential, accurate
   path and entry, and atan2's entry, fast path and accurate path (InternalCrosscheck.v) on the internal
   cross-check corpus and compares each result with the Rust library's.

   Each line is "op args : result". A value is "n e k l1 .. lk": its sign
   (0 or 1), its exponent in decimal, its limb count and its 64-bit limbs in
   hex, least significant first; a binary64 is 16 hex digits; a rounding
   test's result is a binary64 or "none"; a reduction's is its six words, a
   fast value's its two, an exp stage line's is n, r1, j and k, then each
   stage's two words and its test's result, an ln_1p stage's s, lo, eps and
   its test's result, and the ln_1p screens' 0 or 1 each. Exits 1 on a
   mismatch or a malformed line. *)

open Internalcrosscheck

let rec pos_of_u64 n =
  if n = 1L then XH
  else
    let rest = pos_of_u64 (Int64.shift_right_logical n 1) in
    if Int64.logand n 1L = 1L then XI rest else XO rest

let z_of_u64 n = if n = 0L then Z0 else Zpos (pos_of_u64 n)

let rec pos_of_int n =
  if n = 1 then XH else
  let rest = pos_of_int (n lsr 1) in
  if n land 1 = 1 then XI rest else XO rest

let z_of_int n = if n = 0 then Z0 else if n > 0 then Zpos (pos_of_int n) else Zneg (pos_of_int (-n))

let rec u64_of_pos = function
  | XH -> 1L
  | XO p -> Int64.shift_left (u64_of_pos p) 1
  | XI p -> Int64.logor (Int64.shift_left (u64_of_pos p) 1) 1L

let u64_of_z = function Z0 -> 0L | Zpos p -> u64_of_pos p | Zneg _ -> failwith "negative limb"

let rec int_of_pos = function XH -> 1 | XO p -> 2 * int_of_pos p | XI p -> 2 * int_of_pos p + 1

let int_of_z = function Z0 -> 0 | Zpos p -> int_of_pos p | Zneg p -> - (int_of_pos p)

let hex s = Int64.of_string ("0x" ^ s)

(* A value from the tokens, and the tokens after it. *)
let value = function
  | n :: e :: k :: rest ->
      let k = int_of_string k in
      let rec take i acc rest =
        if i = 0 then (List.rev acc, rest)
        else match rest with x :: r -> take (i - 1) (z_of_u64 (hex x) :: acc) r | [] -> failwith "short value" in
      let (l, rest) = take k [] rest in
      ((n = "1", z_of_int (int_of_string e), l), rest)
  | _ -> failwith "malformed value"

let show (n, e, l) =
  String.concat " " ((if n then "1" else "0") :: string_of_int (int_of_z e) :: string_of_int (List.length l)
    :: List.map (fun z -> Printf.sprintf "%016Lx" (u64_of_z z)) l)

let show_bits z = Printf.sprintf "%016Lx" (u64_of_z z)

let show_opt = function None -> "none" | Some z -> show_bits z

let compute op args =
  match op with
  | "trig_select" ->
      (match args with
       | [k; n; c] ->
           let (use_cos, negate) = x_trig_select (z_of_int (int_of_string k)) (n = "1") (c = "1") in
           (if use_cos then "1" else "0") ^ " " ^ (if negate then "1" else "0")
       | _ -> failwith "trig_select takes a quadrant, sign and function")
  | "trig_accurate" ->
      (match args with
       | [x; n; c] ->
           let (((qn, qe), ql), rounded) = x_trig_accurate (z_of_u64 (hex x)) (n = "1") (c = "1") in
           show (qn, qe, ql) ^ " " ^ show_bits rounded
       | _ -> failwith "trig_accurate takes a magnitude, sign and function")
  | "trig_tan_parts" ->
      (match args with
       | [x; n] ->
           let ((((nn, ne), nl), ((dn, de), dl)), negate) = x_trig_tan_parts (z_of_u64 (hex x)) (n = "1") in
           show (nn, ne, nl) ^ " " ^ show (dn, de, dl) ^ " " ^ (if negate then "1" else "0")
       | _ -> failwith "trig_tan_parts takes a magnitude and sign")
  | "trig_tan_accurate" ->
      (match args with
       | [x; n] ->
           let (((qn, qe), ql), rounded) = x_trig_tan_accurate (z_of_u64 (hex x)) (n = "1") in
           show (qn, qe, ql) ^ " " ^ show_bits rounded
       | _ -> failwith "trig_tan_accurate takes a magnitude and sign")
  | "trig_products" ->
      (match args with
       | [i; h; l] -> String.concat " " (List.map show_bits
           (x_trig_products (z_of_int (int_of_string i)) (z_of_u64 (hex h)) (z_of_u64 (hex l))))
       | _ -> failwith "trig_products takes a table index and two residual words")
  | "trig_mul" ->
      (match args with
       | [xh; xl; yh; yl] -> String.concat " " (List.map show_bits
           (x_trig_mul (z_of_u64 (hex xh)) (z_of_u64 (hex xl)) (z_of_u64 (hex yh)) (z_of_u64 (hex yl))))
       | _ -> failwith "trig_mul takes four double-word components")
  | "checked_div" ->
      (match args with
       | [xh; xl; yh; yl] ->
           (match x_checked_div (z_of_u64 (hex xh)) (z_of_u64 (hex xl))
              (z_of_u64 (hex yh)) (z_of_u64 (hex yl)) with
            | Some (h, l) -> show_bits h ^ " " ^ show_bits l
            | None -> "none")
       | _ -> failwith "checked_div takes four binary64 words")
  | "checked_op" ->
      (match args with
       | [o; a; b; c; d] ->
           let w x = z_of_u64 (hex x) in
           String.concat " " (List.map show_bits (x_checked_op (w o) (w a) (w b) (w c) (w d)))
       | _ -> failwith "checked_op takes an operation and four binary64 words")
  | "eft_public" ->
      (match args with
       | [o; a; b; c; d] ->
           let w x = z_of_u64 (hex x) in
           String.concat " " (List.map show_bits (x_eft_public (w o) (w a) (w b) (w c) (w d)))
       | _ -> failwith "eft_public takes an operation and four binary64 words")
  | "splitmix" ->
      (match args with
       | [x] -> String.concat " " (List.map show_bits (x_splitmix (z_of_u64 (hex x))))
       | _ -> failwith "splitmix takes a state")
  | "xoshiro" ->
      (match args with
       | [a; b; c; d] ->
           let w x = z_of_u64 (hex x) in
           String.concat " " (List.map show_bits (x_xoshiro (w a) (w b) (w c) (w d)))
       | _ -> failwith "xoshiro takes four state words")
  | "normal_pair" ->
      (match args with
       | [a; b] ->
           String.concat " " (List.map show_bits (x_normal_pair (z_of_u64 (hex a)) (z_of_u64 (hex b))))
       | _ -> failwith "normal_pair takes two words")
  | "ulp" ->
      (match args with
       | [a; b] ->
           String.concat " " (List.map show_bits (x_ulp (z_of_u64 (hex a)) (z_of_u64 (hex b))))
       | _ -> failwith "ulp takes two binary64 words")
  | "slice_exp" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 0) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_exp2" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 1) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_expm1" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 2) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_ln" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 3) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_ln1p" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 4) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_log2" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 5) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_log10" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 6) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_sin" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 7) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_cos" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 8) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_tan" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 9) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_asin" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 10) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_asinh" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 11) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_erfcx" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 12) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_normal_pdf" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 13) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_normal_cdf" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 14) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_normal_ccdf" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 15) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_normal_centered" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 16) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_normal_log_cdf" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 17) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_fast_exp" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 18) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_fast_exp_coarse" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 19) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_fast_ln" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 20) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_fast_cdf" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 21) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_fast_log_cdf" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 22) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_atan2" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 23) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_sincos" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 24) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_bvn_each" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 25) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "slice_bvn_one" ->
      String.concat " " (List.map show_bits (x_slice (z_of_int 26) (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "log_sum_exp_pairs" ->
      let rec pairs = function
        | a :: b :: rest ->
            x_log_sum_exp [z_of_u64 (hex a); z_of_u64 (hex b)] :: pairs rest
        | _ -> [] in
      String.concat " " (List.map show_bits (pairs args))
  | "from_parts" ->
      (match args with
       | [a; b] -> String.concat " " (List.map show_bits (x_from_parts (z_of_u64 (hex a)) (z_of_u64 (hex b))))
       | _ -> failwith "from_parts takes two words")
  | "absolute_bound_bvn" -> show_bits x_absolute_bound_bvn
  | "bound_bvn" ->
      (match args with
       | [r] -> show_bits (x_bound_bvn (z_of_u64 (hex r)))
       | _ -> failwith "bound_bvn takes a correlation")
  | "bounded_bvn" ->
      (match args with
       | [x; y; r] ->
           String.concat " " (List.map show_bits
             (x_bounded_bvn (z_of_u64 (hex x)) (z_of_u64 (hex y)) (z_of_u64 (hex r))))
       | _ -> failwith "bounded_bvn takes three words")
  | "fast_normal_pair" ->
      (match args with
       | [a; b] -> String.concat " " (List.map show_bits (x_fast_normal_pair (z_of_u64 (hex a)) (z_of_u64 (hex b))))
       | _ -> failwith "fast_normal_pair takes two words")
  | "lanes_exp" ->
      String.concat " " (List.map show_bits (x_lanes_exp (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "lanes_expm1" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_expm1 (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_expm1 takes a flag and its words")
  | "lanes_ln" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_ln (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_ln takes a flag and its words")
  | "lanes_ln1p" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_ln1p (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_ln1p takes a flag and its words")
  | "lanes_log2" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_log2 (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_log2 takes a flag and its words")
  | "lanes_log10" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_log10 (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_log10 takes a flag and its words")
  | "lanes_normal_pdf" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_normal_pdf (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_normal_pdf takes a flag and its words")
  | "lanes_normal_cdf" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_normal_cdf (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_normal_cdf takes a flag and its words")
  | "lanes_normal_ccdf" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_normal_ccdf (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_normal_ccdf takes a flag and its words")
  | "lanes_normal_centered" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_normal_centered (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_normal_centered takes a flag and its words")
  | "lanes_normal_log_cdf" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_normal_log_cdf (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_normal_log_cdf takes a flag and its words")
  | "lanes_fast_exp" ->
      String.concat " "
        (List.map show_bits (x_lanes_fast_exp (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "lanes_fast_exp_coarse" ->
      String.concat " "
        (List.map show_bits (x_lanes_fast_exp_coarse (List.map (fun x -> z_of_u64 (hex x)) args)))
  | "lanes_fast_ln" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_fast_ln (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_fast_ln takes a flag and its words")
  | "lanes_fast_ln_normal" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_fast_ln_normal (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_fast_ln_normal takes a flag and its words")
  | "lanes_fast_cdf" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_fast_cdf (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_fast_cdf takes a flag and its words")
  | "lanes_fast_log_cdf" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_fast_log_cdf (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_fast_log_cdf takes a flag and its words")
  | "lanes_bvn_one" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_bvn_one (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_bvn_one takes a flag and its words")
  | "lanes_bvn_each" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_bvn_each (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_bvn_each takes a flag and its words")
  | "lanes_asinh" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_asinh (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_asinh takes a flag and its words")
  | "lanes_tridiag" ->
      (match args with
       | w :: n :: ws ->
           (match x_lanes_tridiag (z_of_int (int_of_string w)) (z_of_int (int_of_string n)) (List.map (fun x -> z_of_u64 (hex x)) ws) with
            | [] -> "err"
            | out -> String.concat " " (List.map show_bits out))
       | _ -> failwith "lanes_tridiag takes a width, an order and its words")
  | "lanes_sin" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_sin (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_sin takes a flag and its words")
  | "lanes_cos" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_cos (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_cos takes a flag and its words")
  | "lanes_tan" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_tan (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_tan takes a flag and its words")
  | "lanes_sincos" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_sincos (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_sincos takes a flag and its words")
  | "lanes_erfcx" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_erfcx (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_erfcx takes a flag and its words")
  | "lanes_asin" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_asin (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_asin takes a flag and its words")
  | "lanes_atan2" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_atan2 (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_atan2 takes a flag and its words")
  | "lanes_exp2" ->
      (match args with
       | fma :: ws ->
           String.concat " "
             (List.map show_bits (x_lanes_exp2 (z_of_int (int_of_string fma)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | [] -> failwith "lanes_exp2 takes a flag and its words")
  | "tridiagonal" ->
      (match args with
       | n :: ws ->
           String.concat " "
             (List.map show_bits (x_tridiagonal (z_of_u64 (hex n)) (List.map (fun x -> z_of_u64 (hex x)) ws)))
       | _ -> failwith "tridiagonal takes an order and its words")
  | "moments" ->
      (match args with
       | k :: n :: samples ->
           let n = Int64.to_int (hex n) in
           let words = List.map (fun x -> z_of_u64 (hex x)) samples in
           let xs = List.filteri (fun i _ -> i < n) words in
           let ys = List.filteri (fun i _ -> i >= n) words in
           String.concat " " (List.map show_bits (x_moments (z_of_u64 (hex k)) xs ys))
       | _ -> failwith "moments takes the doublings, a count and the samples")
  | "quotient_range" ->
      (match args with
       | [_; _; _; _] ->
           let accepted, exponents = x_quotient_range (List.map (fun x -> z_of_u64 (hex x)) args) in
           String.concat " " ((if accepted then "1" else "0") ::
             List.map (fun e -> string_of_int (int_of_z e)) exponents)
       | _ -> failwith "quotient_range takes four binary64 words")
  | "trig_tan_fast" ->
      (match args with
       | [x; n] ->
           let quotient, decision = x_trig_tan_fast (z_of_u64 (hex x)) (n = "1") in
           (match quotient with Some (h, l) -> show_bits h ^ " " ^ show_bits l | None -> "none") ^
           " " ^ (match decision with Some y -> show_bits y | None -> "none")
       | _ -> failwith "trig_tan_fast takes a magnitude and sign")
  | "trig_entry" ->
      (match args with
       | [x] -> String.concat " " (List.map show_bits (x_trig_entry (z_of_u64 (hex x))))
       | _ -> failwith "trig_entry takes one binary64 input")
  | "trig_finish" ->
      (match args with
       | [x; n; c] ->
           let (((h, l), decision), result) = x_trig_finish (z_of_u64 (hex x)) (n = "1") (c = "1") in
           show_bits h ^ " " ^ show_bits l ^ " " ^ show_opt decision ^ " " ^ show_bits result
       | _ -> failwith "trig_finish takes a magnitude, sign and function")
  | "trig_fastq" ->
      let ((n, e, l), rest) = value args in
      if rest <> [] then failwith "trig_fastq takes one Q256 value";
      String.concat " " (List.map show_bits (x_trig_fastq n e l))
  | "trig_input" ->
      let ((n, e, l), rest) = value args in
      if rest <> [] then failwith "trig_input takes one Q256 value";
      String.concat " " (List.map show_bits (x_trig_input n e l))
  | "trig_residual" ->
      (match args with
       | [h; l] -> String.concat " " (List.map show_bits (x_trig_residual (z_of_u64 (hex h)) (z_of_u64 (hex l))))
       | _ -> failwith "trig_residual takes two residual words")
  | "trig_tail" ->
      (match args with
       | [x] -> String.concat " " (List.map show_bits (x_trig_tail (z_of_u64 (hex x))))
       | _ -> failwith "trig_tail takes a residual word")
  | "trig_table" ->
      (match args with
       | [i] -> String.concat " " (List.map show_bits (x_trig_table (z_of_int (int_of_string i))))
       | _ -> failwith "trig_table takes an index")
  | "trig_series" ->
      let ((n, e, l), _) = value args in
      let (((sn, se), sl), ((cn, ce), cl)) = x_trig_series n e l in
      show (sn, se, sl) ^ " " ^ show (cn, ce, cl)
  | "trig_reduce" ->
      let (quadrant, ((n, e), l)) = x_trig_reduce (z_of_u64 (hex (List.hd args))) in
      string_of_int (int_of_z quadrant) ^ " " ^ show (n, e, l)
  | "q256_top" ->
      let ((n, e, l), _) = value args in
      string_of_int (int_of_z (x_q256_top n e l))
  | "q256_mul_pow2" ->
      let ((n, e, l), rest) = value args in
      (match rest with
       | [power] ->
           let ((n, e), l) = x_q256_mul_pow2 n e l (z_of_int (int_of_string power)) in
           show (n, e, l)
       | _ -> failwith "q256_mul_pow2 takes a value and exponent")
  | "q128_mul" | "q128_add" | "q256_mul" | "q256_add" ->
      let ((n1, e1, l1), rest) = value args in
      let ((n2, e2, l2), _) = value rest in
      let f = match op with
        | "q128_mul" -> x_q128_mul | "q128_add" -> x_q128_add
        | "q256_mul" -> x_q256_mul | _ -> x_q256_add in
      let ((n, e), l) = f n1 e1 l1 n2 e2 l2 in show (n, e, l)
  | "q128_to_f64" | "q256_to_f64" ->
      let ((n, e, l), _) = value args in
      show_bits ((if op = "q128_to_f64" then x_q128_to_f64 else x_q256_to_f64) n e l)
  | "q128_from_f64" | "q256_from_f64" ->
      let bits = z_of_u64 (hex (List.hd args)) in
      let ((n, e), l) = (if op = "q128_from_f64" then x_q128_from_f64 else x_q256_from_f64) bits in show (n, e, l)
  | "decide_with" ->
      (match args with
       | [hi; lo; eps] -> show_opt (x_decide_with (z_of_u64 (hex hi)) (z_of_u64 (hex lo)) (z_of_u64 (hex eps)))
       | _ -> failwith "decide_with takes three words")
  | "decide_scaled" ->
      (match args with
       | [hi; lo; eps; k] ->
           show_opt (x_decide_scaled (z_of_u64 (hex hi)) (z_of_u64 (hex lo)) (z_of_u64 (hex eps)) (z_of_int (int_of_string k)))
       | _ -> failwith "decide_scaled takes three words and an exponent")
  | "fast_exp" ->
      (match args with
       | [x; fallback] -> show_bits (x_fast_exp (z_of_u64 (hex x)) (z_of_u64 (hex fallback)))
       | _ -> failwith "fast_exp takes input and strong fallback result")
  | "fast_exp_coarse" ->
      (match args with
       | [x; fallback] -> show_bits (x_fast_exp_coarse (z_of_u64 (hex x)) (z_of_u64 (hex fallback)))
       | _ -> failwith "fast_exp_coarse takes input and strong fallback result")
  | "fast_random" ->
      (match args with
       | [u; phi] -> String.concat " " (List.map show_bits
           (x_fast_random (z_of_u64 (hex u)) (z_of_u64 (hex phi))))
       | _ -> failwith "fast_random takes a unit uniform and folded angle")
  | "norm_inv" | "fast_norm_inv" ->
      (match args with
       | [x] -> show_bits (x_quantile (op = "fast_norm_inv") (z_of_u64 (hex x)))
       | _ -> failwith (op ^ " takes an input word"))
  | "fast_ln" ->
      (match args with
       | [x] -> show_bits (x_fast_ln (z_of_u64 (hex x)))
       | _ -> failwith "fast_ln takes an input word")
  | "fast_erfcx" | "fast_normal" | "fast_log_cdf" ->
      (match args with
       | [x] -> let f = match op with
             | "fast_erfcx" -> x_fast_erfcx
             | "fast_normal" -> x_fast_normal
             | _ -> x_fast_log_cdf in
           show_bits (f (z_of_u64 (hex x)))
       | _ -> failwith (op ^ " takes a word"))
  | "erfcx_entry" ->
      (match args with
       | [x] -> show_bits (x_erfcx_entry (z_of_u64 (hex x)))
       | _ -> failwith "erfcx_entry takes a word")
  | "normal_entry_pdf" | "normal_entry_cdf" | "normal_entry_ccdf" | "normal_entry_center" | "normal_entry_log" ->
      (match args with
       | [x] -> let f = match op with
             | "normal_entry_pdf" -> x_normal_entry_pdf
             | "normal_entry_cdf" -> x_normal_entry_cdf
             | "normal_entry_ccdf" -> x_normal_entry_ccdf
             | "normal_entry_center" -> x_normal_entry_center
             | _ -> x_normal_entry_log in
           show_bits (f (z_of_u64 (hex x)))
       | _ -> failwith (op ^ " takes a word"))
  | "normal_accurate_gaussian" | "normal_accurate_density" | "normal_accurate_center" | "normal_accurate_central_cdf" ->
      (match args with
       | [x] ->
           let f = match op with
             | "normal_accurate_gaussian" -> x_normal_accurate_gaussian
             | "normal_accurate_density" -> x_normal_accurate_density
             | "normal_accurate_center" -> x_normal_accurate_center
             | _ -> x_normal_accurate_central_cdf in
           let ((n, e), l) = f (z_of_u64 (hex x)) in show (n, e, l)
       | _ -> failwith "normal accurate component takes a word")
  | "normal_gaussian" ->
      (match args with
       | [x] -> let (k, words) = x_normal_gaussian (z_of_u64 (hex x)) in
           String.concat " " (string_of_int (int_of_z k) :: List.map show_bits words)
       | _ -> failwith "normal_gaussian takes a word")
  | "normal_density_fast" | "normal_density_first" | "normal_tail_first_cdf" | "normal_tail_first_center" | "normal_center_first_cdf" | "normal_center_first_center" | "normal_center_small" | "normal_center_fast"
  | "normal_center_central" | "normal_cdf_central" | "normal_log_central" | "normal_tail_fast"
  | "normal_outer_cdf" | "normal_outer_center_positive" | "normal_outer_center_negative" | "normal_log_negative" | "normal_log_positive" | "normal_log_far_tail" | "normal_finite_density" | "normal_finite_tail" | "normal_log_first" ->
      (match args with
       | [x] -> let f = match op with
             | "normal_density_fast" -> x_normal_density_fast
             | "normal_density_first" -> x_normal_density_first
             | "normal_tail_first_cdf" -> x_normal_tail_first_cdf
             | "normal_tail_first_center" -> x_normal_tail_first_center
             | "normal_center_first_cdf" -> x_normal_center_first_cdf
             | "normal_center_first_center" -> x_normal_center_first_center
             | "normal_center_small" -> x_normal_center_small
             | "normal_center_fast" -> x_normal_center_fast
             | "normal_center_central" -> x_normal_center_central
             | "normal_cdf_central" -> x_normal_cdf_central
             | "normal_log_central" -> x_normal_log_central
             | "normal_tail_fast" -> x_normal_tail_fast
             | "normal_outer_cdf" -> x_normal_outer_cdf
             | "normal_outer_center_positive" -> x_normal_outer_center_positive
             | "normal_outer_center_negative" -> x_normal_outer_center_negative
             | "normal_log_negative" -> x_normal_log_negative
             | "normal_finite_density" -> x_normal_finite_density
             | "normal_finite_tail" -> x_normal_finite_tail
             | "normal_log_first" -> x_normal_log_first
             | "normal_log_far_tail" -> x_normal_log_far_tail
             | _ -> x_normal_log_positive in
           let (words, decision) = f (z_of_u64 (hex x)) in
           String.concat " " (List.map show_bits words @ [show_opt decision])
       | _ -> failwith (op ^ " takes a word"))
  | "normal_center_tail" ->
      (match args with
       | [x] -> String.concat " " (List.map show_bits (x_normal_center_tail (z_of_u64 (hex x))))
       | _ -> failwith "normal_center_tail takes a word")
  | "normal_fast_scaled_argument" | "normal_erfcx_fast_scaled" ->
      (match args with
       | [x] -> let f = if op = "normal_fast_scaled_argument" then x_normal_fast_scaled_argument else x_normal_erfcx_fast_scaled in
           String.concat " " (List.map show_bits (f (z_of_u64 (hex x))))
       | _ -> failwith (op ^ " takes a word"))
  | "normal_center_shape" ->
      (match args with
       | [x] -> String.concat " " (List.map show_bits (x_normal_center_shape (z_of_u64 (hex x))))
       | _ -> failwith "normal_center_shape takes a word")
  | "normal_accurate_outer_cdf" | "normal_accurate_outer_center" | "normal_accurate_log_positive"
  | "normal_accurate_log_central" | "normal_accurate_log_negative" ->
      (match args with
       | [x] ->
           let f = match op with
             | "normal_accurate_outer_cdf" -> x_normal_accurate_outer_cdf
             | "normal_accurate_outer_center" -> x_normal_accurate_outer_center
             | "normal_accurate_log_positive" -> x_normal_accurate_log_positive
             | "normal_accurate_log_central" -> x_normal_accurate_log_central
             | _ -> x_normal_accurate_log_negative in
           let ((n, e), l) = f (z_of_u64 (hex x)) in show (n, e, l)
       | _ -> failwith "normal accurate composition takes a word")
  | "normal_erfcx_asym" ->
      let ((n, e, l), _) = value args in
      let ((n, e), l) = x_normal_erfcx_asym n e l in show (n, e, l)
  | "normal_erfcx_small_table" ->
      let ((n, e, l), _) = value args in
      let ((n, e), l) = x_normal_erfcx_small_table n e l in show (n, e, l)
  | "normal_erfcx_extended_table" ->
      let ((n, e, l), _) = value args in
      let ((n, e), l) = x_normal_erfcx_extended_table n e l in show (n, e, l)
  | "normal_erfcx_positive" ->
      let ((n, e, l), _) = value args in
      let ((n, e), l) = x_normal_erfcx_positive n e l in show (n, e, l)
  | "normal_logarithm" ->
      let ((n, e, l), _) = value args in
      let ((n, e), l) = x_normal_logarithm n e l in show (n, e, l)
  | "normal_log_complement" ->
      let ((n, e, l), _) = value args in
      let ((n, e), l) = x_normal_log_complement n e l in show (n, e, l)
  | "normal_accurate_tail" ->
      (match args with
       | [x] -> let ((n, e), l) = x_normal_accurate_tail (z_of_u64 (hex x)) in show (n, e, l)
       | _ -> failwith "normal_accurate_tail takes a word")
  | "normal_scaled_argument" ->
      (match args with
       | [x] -> let ((n, e), l) = x_normal_scaled_argument (z_of_u64 (hex x)) in show (n, e, l)
       | _ -> failwith "normal_scaled_argument takes a word")
  | "normal_accurate_tail_asym" ->
      (match args with
       | [x] -> let ((n, e), l) = x_normal_accurate_tail_asym (z_of_u64 (hex x)) in show (n, e, l)
       | _ -> failwith "normal_accurate_tail_asym takes a word")
  | "erfcx_accurate_exp" ->
      (match args with
       | [s; se] -> let ((n, e), l) = x_erfcx_accurate_exp (z_of_u64 (hex s)) (z_of_u64 (hex se)) in show (n, e, l)
       | _ -> failwith "erfcx_accurate_exp takes two words")
  | "erfcx_accurate_negative" ->
      (match args with
       | [x] -> let ((n, e), l) = x_erfcx_accurate_negative (z_of_u64 (hex x)) in show (n, e, l)
       | _ -> failwith "erfcx_accurate_negative takes a word")
  | "erfcx_accurate_taylor" ->
      (match args with
       | [x] -> let ((n, e), l) = x_erfcx_accurate_taylor (z_of_u64 (hex x)) in show (n, e, l)
       | _ -> failwith "erfcx_accurate_taylor takes a word")
  | "erfcx_accurate_tail" ->
      (match args with
       | [x] -> let ((n, e), l) = x_erfcx_accurate_tail (z_of_u64 (hex x)) in show (n, e, l)
       | _ -> failwith "erfcx_accurate_tail takes a word")
  | "erfcx_table_fast" ->
      (match args with
       | [x] -> show_opt (x_erfcx_table_fast (z_of_u64 (hex x)))
       | _ -> failwith "erfcx_table_fast takes a word")
  | "erfcx_tail_scaled_fast" ->
      (match args with
       | [x] -> show_opt (x_erfcx_tail_scaled_fast (z_of_u64 (hex x)))
       | _ -> failwith "erfcx_tail_scaled_fast takes a word")
  | "erfcx_tail_subnormal_fast" ->
      (match args with
       | [x] -> show_opt (x_erfcx_tail_subnormal_fast (z_of_u64 (hex x)))
       | _ -> failwith "erfcx_tail_subnormal_fast takes a word")
  | "erfcx_middle_fast" | "erfcx_tail_unscaled_fast" ->
      (match args with
       | [x] -> show_opt ((if op = "erfcx_middle_fast" then x_erfcx_middle_fast
                          else x_erfcx_tail_unscaled_fast) (z_of_u64 (hex x)))
       | _ -> failwith (op ^ " takes a word"))
  | "erfcx_reflection_fast" ->
      (match args with
       | [x] -> show_opt (x_erfcx_reflection_fast (z_of_u64 (hex x)))
       | _ -> failwith "erfcx_reflection_fast takes a word")
  | "erfcx_reflection_value" ->
      (match args with
       | [x] ->
           let (k,words) = x_erfcx_reflection_value (z_of_u64 (hex x)) in
           String.concat " " (string_of_int (int_of_z k) :: List.map show_bits words)
       | _ -> failwith "erfcx_reflection_value takes a word")
  | "erfcx_reflection_square" ->
      (match args with
       | [x] -> String.concat " " (List.map show_bits (x_erfcx_reflection_square (z_of_u64 (hex x))))
       | _ -> failwith "erfcx_reflection_square takes a word")
  | "erfcx_reflection_exp" ->
      (match args with
       | [s;se] ->
           let (k,words) = x_erfcx_reflection_exp (z_of_u64 (hex s)) (z_of_u64 (hex se)) in
           String.concat " " (string_of_int (int_of_z k) :: List.map show_bits words)
       | _ -> failwith "erfcx_reflection_exp takes two words")
  | "erfcx_table_value" ->
      (match args with
       | [x] -> String.concat " " (List.map show_bits (x_erfcx_table_value (z_of_u64 (hex x))))
       | _ -> failwith "erfcx_table_value takes a word")
  | "erfcx_table_reduce" ->
      (match args with
       | [x] ->
           let ((i,e),words) = x_erfcx_table_reduce (z_of_u64 (hex x)) in
           String.concat " " (string_of_int (int_of_z i) :: string_of_int (int_of_z e) :: List.map show_bits words)
       | _ -> failwith "erfcx_table_reduce takes a word")
  | "erfcx_table_leading" ->
      (match args with
       | [i; x] -> String.concat " " (List.map show_bits
           (x_erfcx_table_leading (z_of_int (int_of_string i)) (z_of_u64 (hex x))))
       | _ -> failwith "erfcx_table_leading takes an index and a word")
  | "erfcx_table_split" ->
      (match args with
       | [x; e] -> String.concat " " (List.map show_bits
           (x_erfcx_table_split (z_of_u64 (hex x)) (z_of_int (int_of_string e))))
       | _ -> failwith "erfcx_table_split takes a word and an exponent")
  | "erfcx_product" ->
      (match args with
       | [ah; al; bh; bl] -> String.concat " " (List.map show_bits
           (x_erfcx_product (z_of_u64 (hex ah)) (z_of_u64 (hex al)) (z_of_u64 (hex bh)) (z_of_u64 (hex bl))))
       | _ -> failwith "erfcx_product takes four words")
  | "erfcx_reciprocal" | "erfcx_reciprocal_square" | "erfcx_reciprocal_correction" | "erfcx_middle" | "erfcx_quotient" | "erfcx_scaled_quotient" | "erfcx_tail_correction" | "erfcx_tail" ->
      (match args with
       | [x] ->
           let f = match op with
             | "erfcx_reciprocal" -> x_erfcx_reciprocal
             | "erfcx_reciprocal_square" -> x_erfcx_reciprocal_square
             | "erfcx_reciprocal_correction" -> x_erfcx_reciprocal_correction
             | "erfcx_middle" -> x_erfcx_middle
             | "erfcx_tail_correction" -> x_erfcx_tail_correction
             | "erfcx_tail" -> x_erfcx_tail
             | "erfcx_quotient" -> x_erfcx_quotient
             | _ -> x_erfcx_scaled_quotient in
           String.concat " " (List.map show_bits (f (z_of_u64 (hex x))))
       | _ -> failwith "erfcx reciprocal operations take one word")
  | "reduce" ->
      (match args with
       | [x] -> String.concat " " (List.map show_bits (x_reduce (z_of_u64 (hex x))))
       | _ -> failwith "reduce takes one word")
  | "accurate" ->
      (match args with
       | [x; j; k] ->
           let ((n, e), l) = x_accurate (z_of_u64 (hex x)) (z_of_int (int_of_string j)) (z_of_int (int_of_string k)) in
           show (n, e, l)
       | _ -> failwith "accurate takes a word, a table index and a scale")
  | "small" ->
      (match args with
       | [x] ->
           let ((h, ((n, e), l)), v) = x_small (z_of_u64 (hex x)) in
           String.concat " " [show_bits h; show (n, e, l); show_bits v]
       | _ -> failwith "small takes one word")
  | "stage" ->
      (match args with
       | [x] ->
           let ((((((nr, j), k), a), ra), b), rb) = x_stage (z_of_u64 (hex x)) in
           String.concat " "
             (List.map show_bits nr @ [string_of_int (int_of_z j); string_of_int (int_of_z k)]
              @ List.map show_bits a @ [show_opt ra] @ List.map show_bits b @ [show_opt rb])
       | _ -> failwith "stage takes one word")
  | "ln_fast" | "ln1p_fast" | "log2_fast" | "log10_fast" ->
      (match args with
       | [x] ->
           let f = match op with
             | "ln_fast" -> x_ln_fast
             | "log2_fast" -> x_log2_fast
             | "log10_fast" -> x_log10_fast
             | _ -> x_ln1p_fast in
           let (words, result) = f (z_of_u64 (hex x)) in
           String.concat " " (List.map show_bits words @ [show_opt result])
       | _ -> failwith "logarithm fast value takes one word")
  | "ln_entry" | "ln1p_entry" | "log2_entry" | "log10_entry" | "log2_accurate_result" | "log10_accurate_result" ->
      (match args with
       | [x] ->
           let f = match op with
             | "ln_entry" -> x_ln_entry
             | "log2_entry" -> x_log2_entry
             | "log10_entry" -> x_log10_entry
             | "log2_accurate_result" -> x_log2_accurate_result
             | "log10_accurate_result" -> x_log10_accurate_result
             | _ -> x_ln1p_entry in
           show_bits (f (z_of_u64 (hex x)))
       | _ -> failwith "logarithm entry takes one word")
  | "expm1_small" ->
      (match args with
       | [x] ->
           let (((words, result), ((n, e), l)), rounded) = x_expm1_small (z_of_u64 (hex x)) in
           String.concat " " (List.map show_bits words @ [show_opt result; show (n, e, l); show_bits rounded])
       | _ -> failwith "expm1_small takes one word")
  | "expm1_general" ->
      (match args with
       | [x] ->
           let (((((j, k), words), result), ((n, e), l)), rounded) = x_expm1_general (z_of_u64 (hex x)) in
           String.concat " " ([string_of_int (int_of_z j); string_of_int (int_of_z k)]
             @ List.map show_bits words @ [show_opt result; show (n, e, l); show_bits rounded])
       | _ -> failwith "expm1_general takes one word")
  | "expm1_entry" ->
      (match args with
       | [x] -> show_bits (x_expm1_entry (z_of_u64 (hex x)))
       | _ -> failwith "expm1_entry takes one word")
  | "exp_entry" | "exp_fallback" ->
      (match args with
       | [x] -> show_bits ((if op = "exp_entry" then x_exp_entry else x_exp_fallback) (z_of_u64 (hex x)))
       | _ -> failwith "exp entries take one word")
  | "log_norm_pdf" ->
      (match args with
       | [x] -> show_bits (x_log_norm_pdf (z_of_u64 (hex x)))
       | _ -> failwith "log_norm_pdf takes one word")
  | "log_diff_exp" ->
      (match args with
       | [a; b] -> show_bits (x_log_diff_exp (z_of_u64 (hex a)) (z_of_u64 (hex b)))
       | _ -> failwith "log_diff_exp takes two words")
  | "log_sum_exp" ->
      show_bits (x_log_sum_exp (List.map (fun x -> z_of_u64 (hex x)) args))
  | "log_sum_exp_normalize" ->
      (match args with
       | [a; b] ->
           let (sum, ((code, p), q)) = x_log_sum_exp_normalize (z_of_u64 (hex a)) (z_of_u64 (hex b)) in
           String.concat " " (List.map show_bits [sum; code; p; q])
       | _ -> failwith "log_sum_exp_normalize takes two words")
  | "log_normalize" ->
      (match args with
       | outputs :: x ->
           String.concat " " (List.map show_bits
             (x_log_normalize (z_of_u64 (hex outputs)) (List.map (fun x -> z_of_u64 (hex x)) x)))
       | [] -> failwith "log_normalize takes an output length and words")
  | "interval" ->
      (match args with
       | [code; al; au; bl; bu] ->
           let w x = z_of_u64 (hex x) in
           String.concat " " (List.map show_bits (x_interval (w code) (w al) (w au) (w bl) (w bu)))
       | _ -> failwith "interval takes an operation and four words")
  | "interval_contains" ->
      (match args with
       | [al; au; v] ->
           show_bits (x_interval_contains (z_of_u64 (hex al)) (z_of_u64 (hex au)) (z_of_u64 (hex v)))
       | _ -> failwith "interval_contains takes three words")
  | "exp2_entry" ->
      (match args with
       | [x] -> show_bits (x_exp2_entry (z_of_u64 (hex x)))
       | _ -> failwith "exp2_entry takes one word")
  | "exp2_fast" ->
      (match args with
       | [x] ->
           let (words, result) = x_exp2_fast (z_of_u64 (hex x)) in
           String.concat " " (List.map show_bits words @ [show_opt result])
       | _ -> failwith "exp2_fast takes one word")
  | "exp2_fallback" ->
      (match args with
       | [x] ->
           let (((j, k), d), ((n, e), l)) = x_exp2_fallback (z_of_u64 (hex x)) in
           String.concat " " [string_of_int (int_of_z j); string_of_int (int_of_z k);
                              show_bits d; show (n, e, l)]
       | _ -> failwith "exp2_fallback takes one word")
  | "exp2_stages" | "expm1_stages" ->
      (match args with
       | [x] -> show_opt ((if op = "exp2_stages" then x_exp2_stages else x_expm1_stages) (z_of_u64 (hex x)))
       | _ -> failwith (op ^ " takes one word"))
  | "ln_reduce" ->
      (match args with
       | [x] ->
           let (((e, i), words), ((n, ex), l)) = x_ln_reduce (z_of_u64 (hex x)) in
           String.concat " "
             (string_of_int (int_of_z e) :: string_of_int (int_of_z i)
              :: List.map show_bits words @ [show (n, ex, l)])
       | _ -> failwith "ln_reduce takes one word")
  | "ln_accurate" | "ln_1p_accurate" | "log2_accurate" | "log10_accurate" ->
      (match args with
       | [x] ->
           let f = match op with
             | "ln_accurate" -> x_ln_accurate
             | "log2_accurate" -> x_log2_accurate
             | "log10_accurate" -> x_log10_accurate
             | _ -> x_ln_1p_accurate in
           let ((n, e), l) = f (z_of_u64 (hex x)) in show (n, e, l)
       | _ -> failwith (op ^ " takes one word"))
  | "ln1p_screens" ->
      (match args with
       | [x] ->
           let (h, b) = x_ln1p_screens (z_of_u64 (hex x)) in
           (if h then "1" else "0") ^ " " ^ (if b then "1" else "0")
       | _ -> failwith "ln1p_screens takes one word")
  | "ln1p_h" | "ln1p_b" ->
      (match args with
       | [x] ->
           let (words, v) = (if op = "ln1p_h" then x_ln1p_h else x_ln1p_b) (z_of_u64 (hex x)) in
           String.concat " " (List.map show_bits words @ [show_opt v])
       | _ -> failwith (op ^ " takes one word"))
  | "fast" ->
      (match args with
       | [rh; rl; j] ->
           String.concat " " (List.map show_bits
             (x_fast (z_of_u64 (hex rh)) (z_of_u64 (hex rl)) (z_of_int (int_of_string j))))
       | _ -> failwith "fast takes two words and a table index")
  | "atan2_entry" ->
      (match args with
       | [y; x] -> show_bits (x_atan2_entry (z_of_u64 (hex y)) (z_of_u64 (hex x)))
       | _ -> failwith "atan2_entry takes two words")
  | "atan2_fast" ->
      (match args with
       | [n; d; f] ->
           let (words, decided) = x_atan2_fast (z_of_u64 (hex n)) (z_of_u64 (hex d)) (z_of_int (int_of_string f)) in
           String.concat " " (List.map show_bits words @ [show_opt decided])
       | _ -> failwith "atan2_fast takes two words and a form")
  | "atan2_accurate" ->
      (match args with
       | [n; d; f; ph; pl] ->
           let ((n, e), l) = x_atan2_accurate (z_of_u64 (hex n)) (z_of_u64 (hex d)) (z_of_int (int_of_string f))
             (z_of_u64 (hex ph)) (z_of_u64 (hex pl)) in
           show (n, e, l)
       | _ -> failwith "atan2_accurate takes two words, a form and two words")
  | "asinh_entry" ->
      (match args with
       | [x] -> show_bits (x_asinh_entry (z_of_u64 (hex x)))
       | _ -> failwith "asinh_entry takes one word")
  | "asinh_fast" ->
      (match args with
       | [x] ->
           let (words, decided) = x_asinh_fast (z_of_u64 (hex x)) in
           String.concat " " (List.map show_bits words @ [show_opt decided])
       | _ -> failwith "asinh_fast takes one word")
  | "asinh_exp" ->
      let ((n, e, l), _) = value args in
      let (((n, e), l), k) = x_asinh_exp n e l in
      show (n, e, l) ^ " " ^ string_of_int (int_of_z k)
  | "asinh_accurate" ->
      (match args with
       | [x; yh; yl] ->
           let ((n, e), l) = x_asinh_accurate (z_of_u64 (hex x)) (z_of_u64 (hex yh)) (z_of_u64 (hex yl)) in
           show (n, e, l)
       | _ -> failwith "asinh_accurate takes three words")
  | "asin_entry" ->
      (match args with
       | [x] -> show_bits (x_asin_entry (z_of_u64 (hex x)))
       | _ -> failwith "asin_entry takes one word")
  | "asin_reduced" ->
      (match args with
       | [x] ->
           let (direct, words) = x_asin_reduced (z_of_u64 (hex x)) in
           String.concat " " ((if direct then "1" else "0") :: List.map show_bits words)
       | _ -> failwith "asin_reduced takes one word")
  | "asin_series" ->
      (match args with
       | [zh; zl] ->
           String.concat " " (List.map show_bits (x_asin_series (z_of_u64 (hex zh)) (z_of_u64 (hex zl))))
       | _ -> failwith "asin_series takes two words")
  | "asin_fast" ->
      (match args with
       | [x] ->
           let (words, decided) = x_asin_fast (z_of_u64 (hex x)) in
           String.concat " " (List.map show_bits words @ [show_opt decided])
       | _ -> failwith "asin_fast takes one word")
  | "asin_accurate" ->
      (match args with
       | [direct; x; sh; sl] ->
           let ((n, e), l) = x_asin_accurate (direct = "1") (z_of_u64 (hex x)) (z_of_u64 (hex sh)) (z_of_u64 (hex sl)) in
           show (n, e, l)
       | _ -> failwith "asin_accurate takes a branch and three words")
  | "asin_sincos" ->
      (match args with
       | [sh; sl] ->
           let (((n1, e1), l1), ((n2, e2), l2)) = x_asin_sincos (z_of_u64 (hex sh)) (z_of_u64 (hex sl)) in
           show (n1, e1, l1) ^ " " ^ show (n2, e2, l2)
       | _ -> failwith "asin_sincos takes two words")
  | "asin_recip" ->
      let ((n, e, l), _) = value args in
      let ((n, e), l) = x_asin_recip n e l in show (n, e, l)
  | "q256_from_limbs" ->
      let ((n, e, l), _) = value args in
      let ((n, e), l) = x_q256_from_limbs n e l in show (n, e, l)
  | _ -> failwith ("unknown operation " ^ op)

let () =
  let file = open_in Sys.argv.(1) in
  let lines = ref 0 and failures = ref 0 in
  (try
     while true do
       let line = input_line file in
       (* The bivariate normal's lines are bvndriver.ml's. *)
       if String.length line >= 4 && String.sub line 0 4 = "bvn_" then () else begin
       incr lines;
       match String.split_on_char ':' line with
       | [lhs; rhs] ->
           let words s = List.filter (( <> ) "") (String.split_on_char ' ' s) in
           (match words lhs with
            | op :: args ->
                let expected = String.concat " " (words rhs) in
                let got = compute op args in
                if got <> expected then begin
                  incr failures;
                  if !failures <= 20 then
                    Printf.eprintf "mismatch: %s: Rust %s, extracted %s\n" (String.trim lhs) expected got
                end
            | [] -> failwith ("malformed line " ^ string_of_int !lines))
       | _ -> failwith ("malformed line " ^ string_of_int !lines)
       end
     done
   with End_of_file -> ());
  Printf.printf "internal crosscheck: %d cases, %d mismatches\n" !lines !failures;
  if !failures > 0 || !lines = 0 then exit 1
