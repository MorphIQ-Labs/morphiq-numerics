(** Negative controls evaluated by the same integer checkers. *)
From Coq Require Import ZArith List.
Require Import QuantileBounds QuantilePolynomial QuantileReplay QuantileProjection
  QuantileIntervals QuantileAnchors.
Import ListNotations.
Open Scope Z_scope.

(** The median needs the low linear word even for the closest inputs. *)
Example quantile_reject_missing_low :
  let c := qrow 22 in let a := qwitness 22 in
  qprojection a c true false = true /\
  qprojection a (firstn 15 c ++ [0]) true false = false.
Proof. vm_compute. split; reflexivity. Qed.

(** A perturbation of the quadratic term leaves both t=0 data unchanged. *)
Example quantile_reject_residual :
  let a := qwitness 158 in let b := qb 158 in
  zprcheck a b = true /\
  zprcheck (zpadd a [0;0;2^206]) b = false.
Proof. vm_compute. split; reflexivity. Qed.

(** An adjacent word cannot be substituted for a log-cell endpoint. *)
Example quantile_reject_shifted_endpoint :
  let lo := qstart 23 in let v := qm128 23 - qh128 23 in
  qword128 lo v = true /\ qword128 (lo+1) v = false.
Proof. vm_compute. split; reflexivity. Qed.
