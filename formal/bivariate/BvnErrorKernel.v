(** The transcription of the bivariate normal's published error values
    (crates/morphiq-numerics/src/bivariate_normal/mod.rs: [ABSOLUTE_ERROR_BOUND],
    [LOW_RULE_BOUNDS], [CLOSED_FORM_BOUND], [SINGLE_PHI_BOUND], [HIGH_BOUND_*],
    [regime_bound], [rule_index], [absolute_error_bound], [bounded]) on binary64
    encodings, over [BvnKernel]. The proofs are in [BvnErrorModel]. *)
From Coq Require Import ZArith Bool List.
Import ListNotations.
From Flocq Require Import IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64.
Require Import BvnKernel.

Definition kabsolute_bound := aw 0x3cbad008917a85c3.  (* 3.721e-16 *)
Definition low_rule_bounds : list f64 :=
  [aw 0x3cadd8a4327c004a; aw 0x3cb0a70ae4e9b67d; aw 0x3cb3e52562cbac62;
   aw 0x3cb543a2595e4768; aw 0x3cb9154fc5cecf6a; aw 0x3cbad008917a85c3].
  (* 2.071e-16, 2.311e-16, 2.761e-16, 2.951e-16, 3.481e-16, 3.721e-16 *)
Definition kclosed_bound := aw 0x3ca87fe49aab41e0.  (* 1.7e-16 *)
Definition ksingle_bound := aw 0x3c906ddb8edf4445.  (* 5.7e-17 *)
Definition khigh_positive := aw 0x3cb3853914889a36.  (* 2.709e-16 *)
Definition khigh_negative := aw 0x3cb80624fc426fbb.  (* 3.334e-16 *)

Definition rule_index (nodes : nat) : nat :=
  match nodes with 6 => 0 | 8 => 1 | 12 => 2 | 14 => 3 | 20 => 4 | _ => 5 end%nat.

(** [regime_bound]; [is_sign_negative] is the sign bit. *)
Definition regime_bound (r : regime) (nodes : nat) (rho : f64) : f64 :=
  match r with
  | Independent | Countermonotone => kclosed_bound
  | Comonotone => ksingle_bound
  | Low => nth (rule_index nodes) low_rule_bounds k0
  | High => if Bsign 53 1024 rho then khigh_negative else khigh_positive
  end.

(** [absolute_error_bound]. *)
Definition absolute_error_bound (rho : f64) : f64 :=
  match regime_of rho with
  | None => knan
  | Some r => regime_bound r (2 * length (fst (low_correlation_rule rho))) rho
  end.

(** [BivariateNormal::absolute_error_bound]. *)
Definition table_error_bound (t : table) : f64 :=
  regime_bound (t_regime t) (length (t_nodes t)) (t_rho t).

(** [bounded]: the value and its error. *)
Definition bounded (value bound : f64) : f64 * f64 :=
  if fisnan value then (value, knan) else (value, bound).

(** [bivariate_norm_cdf_bounded]. *)
Definition bivariate_norm_cdf_bounded (L : lib) (x y rho : f64) : f64 * f64 :=
  match build_table L rho with
  | Some t => bounded (cdf L t x y) (table_error_bound t)
  | None => (knan, knan)
  end.

(** One element of [bivariate_norm_cdf_bounded_slice], whose value is
    [bivariate_norm_cdf]'s and whose bound is [absolute_error_bound]'s. *)
Definition bounded_slice_element (L : lib) (x y rho : f64) : f64 * f64 :=
  bounded (bivariate_norm_cdf L x y rho) (absolute_error_bound rho).
