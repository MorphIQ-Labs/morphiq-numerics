(** [linalg::tridiagonal] (crates/morphiq-numerics/src/linalg/tridiagonal.rs),
    transcribed on binary64: the three admissions, the Thomas factorization and
    solve, the combined single pass, the obstacle sweep with its check, policy
    iteration after a refused sweep, and the certificates. A matrix is the lists [lower], [diagonal] and [upper] of the
    Rust slices, of lengths [n - 1], [n] and [n - 1]. Caller buffers and their
    partial contents on failure are not modeled: an operation returns its output
    or its refusal. Interval arithmetic is [IntervalOps.v]'s. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import Binary64Add IEEE64 Encodings.
Require Import Exp2 LnEntry IntervalOps.
Import ListNotations.
Open Scope R_scope.

Inductive td_error :=
| TdShape | TdNonFinite | TdNotDominant (row : nat) | TdNonPositiveDiagonal (row : nat)
| TdSameSignLink (link : nat) | TdZeroPivot (row : nat) | TdRange | TdNotComplementary (row : nat).

Definition res (A : Type) : Type := (td_error + A)%type.
Definition bind {A C} (x : res A) (f : A -> res C) : res C :=
  match x with inl e => inl e | inr a => f a end.
Notation "'let?' x := e 'in' f" := (bind e (fun x => f))
  (at level 200, x pattern, e at level 100, f at level 200).

Definition zero : f64 := it_zero.
Definition finb (x : f64) : bool := Binary.is_finite 53 1024 x.
Definition isz (x : f64) : bool := lf_eq x zero.
Definition at_ (l : list f64) (i : nat) : f64 := nth i l zero.

Record matrix := Mat { m_lower : list f64; m_diag : list f64; m_upper : list f64 }.
Definition order (a : matrix) : nat := length (m_diag a).

(** [lower.len() == upper.len() == n.saturating_sub(1)]. *)
Definition shaped (a : matrix) : bool :=
  Nat.eqb (length (m_lower a)) (order a - 1) && Nat.eqb (length (m_upper a)) (order a - 1).
Definition all_finite (l : list f64) : bool := forallb finb l.
Definition finite_matrix (a : matrix) : bool :=
  all_finite (m_lower a) && all_finite (m_diag a) && all_finite (m_upper a).

(** * Dominance admission *)

(** [step_down]: the predecessor by bit selection. *)
Definition step_down (x : f64) : f64 :=
  let bits := bits_of_b64 x in
  let magnitude := (bits mod 2 ^ 63)%Z in
  b64_of_bits
    (if (magnitude =? 0)%Z then (2 ^ 63 + 1)%Z
     else if (bits =? magnitude)%Z then (bits - 1)%Z else (bits + 1)%Z).

Definition row_bound (d a b : f64) : f64 :=
  let row := b64_abs d in
  let row := if isz a then row else step_down (fsub row (b64_abs a)) in
  if isz b then row else step_down (fsub row (b64_abs b)).

(** Row [i]'s neighbours: [lower[i-1]] and [upper[i]], zero where absent. *)
Definition left_of (a : matrix) (i : nat) : f64 :=
  match i with O => zero | S k => at_ (m_lower a) k end.
Definition bounds (a : matrix) : list f64 :=
  map (fun i => row_bound (at_ (m_diag a) i) (left_of a i) (at_ (m_upper a) i)) (seq 0 (order a)).

Definition positive (x : f64) : bool := flt zero x.

(** [f64::MAX]. *)
Definition max_bits : Z := 9218868437227405311.
(** The margin: the least bit pattern of the bounds, from [f64::MAX]'s. *)
Definition margin_of (l : list f64) : f64 :=
  b64_of_bits (fold_left (fun m r => Z.min m (bits_of_b64 r)) l max_bits).

Fixpoint first_refused (i : nat) (l : list f64) : option nat :=
  match l with
  | [] => None
  | r :: rest => if positive r then first_refused (S i) rest else Some i
  end.

(** [DominantTridiagonal::new]: the margin. *)
Definition dominant_new (a : matrix) : res f64 :=
  if negb (shaped a) then inl TdShape else
  if negb (finite_matrix a) then inl TdNonFinite else
  match first_refused 0 (bounds a) with
  | Some i => inl (TdNotDominant i)
  | None => inr (if Nat.eqb (order a) 0 then zero else margin_of (bounds a))
  end.

(** [SignTridiagonal::new]. *)
Fixpoint first_nonpositive (i : nat) (l : list f64) : option nat :=
  match l with
  | [] => None
  | d :: rest => if fle d zero then Some i else first_nonpositive (S i) rest
  end.
Definition same_sign (l u : f64) : bool :=
  negb (isz l) && negb (isz u) && Bool.eqb (Bsign 53 1024 l) (Bsign 53 1024 u).
Fixpoint first_same_sign (i : nat) (ls us : list f64) : option nat :=
  match ls, us with
  | l :: ls', u :: us' => if same_sign l u then Some i else first_same_sign (S i) ls' us'
  | _, _ => None
  end.
Definition sign_new (a : matrix) : res unit :=
  if negb (shaped a) then inl TdShape else
  if negb (finite_matrix a) then inl TdNonFinite else
  match first_nonpositive 0 (m_diag a) with
  | Some i => inl (TdNonPositiveDiagonal i)
  | None => match first_same_sign 0 (m_lower a) (m_upper a) with
            | Some i => inl (TdSameSignLink i)
            | None => inr tt
            end
  end.

(** [UnpivotedTridiagonal::new]. *)
Definition unpivoted_new (a : matrix) : res unit :=
  if negb (shaped a) then inl TdShape else
  if negb (finite_matrix a) then inl TdNonFinite else inr tt.

(** * Factorization *)

Definition normalized_step (upper previous : f64) : f64 := fdiv upper previous.
Definition pivot_step (d l c : f64) : f64 := fsub d (fmul l c).
Definition forward_step (r l previous pivot : f64) : f64 := fdiv (fsub r (fmul l previous)) pivot.

(** The rows after the first: pivots and normalized upper coefficients. *)
Fixpoint factor_rows (i : nat) (ds ls us : list f64) (previous : f64) : res (list f64 * list f64) :=
  match ds, ls, us with
  | d :: ds', l :: ls', u :: us' =>
      let c := normalized_step u previous in
      if negb (finb c) then inl TdRange else
      let p := pivot_step d l c in
      if negb (finb p) then inl TdRange else
      if isz p then inl (TdZeroPivot i) else
      let? (ps, cs) := factor_rows (S i) ds' ls' us' p in
      inr (p :: ps, c :: cs)
  | _, _, _ => inr ([], [])
  end.

(** [Coefficients::factor_into] with buffers of the right lengths. *)
Definition factor (a : matrix) : res (list f64 * list f64) :=
  match m_diag a with
  | [] => inr ([], [])
  | d :: ds =>
      if negb (finb d) then inl TdRange else
      if isz d then inl (TdZeroPivot 0) else
      let? (ps, cs) := factor_rows 1 ds (m_lower a) (m_upper a) d in
      inr (d :: ps, cs)
  end.

(** * Substitution *)

Fixpoint forward_rows (rs ps ls : list f64) (previous : f64) : res (list f64) :=
  match rs, ps, ls with
  | r :: rs', p :: ps', l :: ls' =>
      let y := forward_step r l previous p in
      if negb (finb y) then inl TdRange else
      let? ys := forward_rows rs' ps' ls' y in inr (y :: ys)
  | _, _, _ => inr []
  end.

Definition forward (lower rhs pivots : list f64) : res (list f64) :=
  match rhs, pivots with
  | r :: rs, p :: ps =>
      let y := fdiv r p in
      if negb (finb y) then inl TdRange else
      let? ys := forward_rows rs ps lower y in inr (y :: ys)
  | _, _ => inr []
  end.

(** Back substitution, from the last row; the last value is not recomputed. *)
Fixpoint backward (ys cs : list f64) : res (list f64) :=
  match ys, cs with
  | y :: ((_ :: _) as ys'), c :: cs' =>
      let? xs := backward ys' cs' in
      let x := fsub y (fmul c (hd zero xs)) in
      if negb (finb x) then inl TdRange else inr (x :: xs)
  | _, _ => inr ys
  end.

Definition solve (a : matrix) (pivots upper rhs : list f64) : res (list f64) :=
  if negb (Nat.eqb (length rhs) (order a)) then inl TdShape else
  if negb (all_finite rhs) then inl TdNonFinite else
  let? ys := forward (m_lower a) rhs pivots in backward ys upper.

(** * The combined single pass *)

(** Rows after the first: pivots, normalized uppers, forward values and the running
    [pivot * 0] check; no row is refused here. *)
Fixpoint pass_rows (ds ls us rs : list f64) (previous_pivot previous check : f64)
  : list f64 * list f64 * list f64 * f64 :=
  match ds, ls, us, rs with
  | d :: ds', l :: ls', u :: us', r :: rs' =>
      let c := normalized_step u previous_pivot in
      let p := pivot_step d l c in
      let y := forward_step r l previous p in
      let '(ps, cs, ys, k) := pass_rows ds' ls' us' rs' p y (fadd check (fmul p zero)) in
      (p :: ps, c :: cs, y :: ys, k)
  | _, _, _, _ => ([], [], [], check)
  end.

(** [Coefficients::factor_solve]: margin, pivots, normalized uppers and solution. *)
Definition single_pass (a : matrix) (rhs : list f64) : option (f64 * list f64 * list f64 * list f64) :=
  match m_diag a with
  | [] => Some (zero, [], [], [])
  | d :: ds =>
      if negb (finb d) || isz d then None else
      let y := fdiv (hd zero rhs) d in
      if negb (finb y) then None else
      let '(ps, cs, ys, check) := pass_rows ds (m_lower a) (m_upper a) (tl rhs) d y zero in
      if negb (forallb positive (bounds a)) || negb (isz check) then None else
      match backward (y :: ys) cs with
      | inl _ => None
      | inr x => Some (margin_of (bounds a), d :: ps, cs, x)
      end
  end.

(** The separate sequence [new], [factor_into], [solve_into]. *)
Definition separately (a : matrix) (rhs : list f64) : res (f64 * list f64 * list f64 * list f64) :=
  let? m := dominant_new a in
  let? (ps, cs) := factor a in
  let? x := solve a ps cs rhs in
  inr (m, ps, cs, x).

(** [DominantTridiagonal::factor_solve_into] with factor and output buffers of the
    right lengths. *)
Definition factor_solve (a : matrix) (rhs : list f64) : res (f64 * list f64 * list f64 * list f64) :=
  match (if shaped a && Nat.eqb (length rhs) (order a) then single_pass a rhs else None) with
  | Some r => inr r
  | None => separately a rhs
  end.

(** [min_abs_pivot]. *)
Definition min_abs_pivot (pivots : list f64) : option f64 :=
  match map b64_abs pivots with
  | [] => None
  | p :: ps => Some (fold_left (fun a b => if flt a b then a else b) ps p)
  end.

(** * The obstacle sweep *)

Definition raise (x floor : f64) : f64 := if flt x floor then floor else x.

Fixpoint backward_obstacle (ys cs gs : list f64) : res (list f64) :=
  match ys, cs, gs with
  | [y], _, g :: _ => inr [raise y g]
  | y :: ys', c :: cs', g :: gs' =>
      let? xs := backward_obstacle ys' cs' gs' in
      let x := fsub y (fmul c (hd zero xs)) in
      if negb (finb x) then inl TdRange else inr (raise x g :: xs)
  | _, _, _ => inr ys
  end.

Definition keps : f64 := b64_of_bits 4372995238176751616.   (* [f64::EPSILON] *)
Definition keta : f64 := b64_of_bits 1.                     (* [f64::from_bits(1)] *)
Definition kfive : f64 := b64_of_bits 4617315517961601024.
Definition keight : f64 := b64_of_bits 4620693217682128896.
Definition kone : f64 := b64_of_bits 4607182418800017408.

Definition underflow_allowance (matrix_scale solution_scale : f64) : f64 :=
  fmul (fmul (fmul keight keta) matrix_scale) solution_scale.

(** Row [i] of the complementarity check. *)
Definition check_row (a : matrix) (pivots cs rhs obstacle x : list f64) (i : nat) : res unit :=
  let n := order a in
  let '(lo_, prev, prev_c) :=
    match i with O => (zero, zero, zero) | S k => (at_ (m_lower a) k, at_ x k, at_ cs k) end in
  let '(up_, next, c) :=
    if Nat.ltb (i + 1) n then (at_ (m_upper a) i, at_ x (i + 1), at_ cs i) else (zero, zero, zero) in
  let pivot := at_ pivots i in
  let residual :=
    fsub (fadd (fadd (fmul lo_ prev) (fmul (at_ (m_diag a) i) (at_ x i))) (fmul up_ next)) (at_ rhs i) in
  let factored :=
    fadd (fmul (b64_abs lo_) (fadd (b64_abs prev) (fmul (b64_abs prev_c) (b64_abs (at_ x i)))))
         (fmul (b64_abs pivot) (fadd (b64_abs (at_ x i)) (fmul (b64_abs c) (b64_abs next)))) in
  let roundoff := fmul (fmul kfive keps) (fadd factored (b64_abs (at_ rhs i))) in
  let matrix_scale := fadd (fadd kone (b64_abs lo_)) (b64_abs pivot) in
  let solution_scale :=
    fadd (fadd (fadd kone (b64_abs prev)) (b64_abs (at_ x i))) (b64_abs next) in
  if negb (finb residual && finb roundoff && finb matrix_scale && finb solution_scale)
  then inl TdRange else
  let contact := lf_eq (at_ x i) (at_ obstacle i) in
  if flt residual (b64_opp roundoff) || (negb contact && flt roundoff residual) then
    let bound := fadd roundoff (underflow_allowance matrix_scale solution_scale) in
    if flt residual (b64_opp bound) || (negb contact && flt bound residual)
    then inl (TdNotComplementary i) else inr tt
  else inr tt.

Fixpoint check_rows (f : nat -> res unit) (rows : list nat) : res unit :=
  match rows with
  | [] => inr tt
  | i :: rest => let? _ := f i in check_rows f rest
  end.

(** [solve_obstacle_into]: the sweep and its verdict. On a refusal at a row the
    output holds the unverified sweep, so both are returned. *)
Definition solve_obstacle (a : matrix) (pivots cs rhs obstacle : list f64)
  : res (list f64 * res unit) :=
  if negb (Nat.eqb (length rhs) (order a) && Nat.eqb (length obstacle) (order a)) then inl TdShape else
  if negb (all_finite rhs && all_finite obstacle) then inl TdNonFinite else
  let? ys := forward (m_lower a) rhs pivots in
  let? x := backward_obstacle ys cs obstacle in
  inr (x, check_rows (check_row a pivots cs rhs obstacle x) (seq 0 (order a))).

(** * Certificates *)

Definition of_outcome (r : outcome) : res interval :=
  match r with inl _ => inl TdRange | inr i => inr i end.

(** [point_product]: [FiniteInterval::new] of the product's neighbours. *)
Definition point_product (x y : f64) : res interval :=
  let p := fmul x y in of_outcome (it_new (it_down p) (it_up p)).

Definition residual_row (a : matrix) (rhs x : list f64) (i : nat) : res f64 :=
  let? row := point_product (at_ (m_diag a) i) (at_ x i) in
  let? row :=
    match i with
    | O => inr row
    | S k => let? t := point_product (at_ (m_lower a) k) (at_ x k) in of_outcome (it_add row t)
    end in
  let? row :=
    if Nat.ltb (i + 1) (order a)
    then let? t := point_product (at_ (m_upper a) i) (at_ x (i + 1)) in of_outcome (it_add row t)
    else inr row in
  match it_point (at_ rhs i) with
  | inl _ => inl TdNonFinite
  | inr b => let? row := of_outcome (it_sub row b) in inr (hi (it_abs row))
  end.

Fixpoint residual_rows (f : nat -> res f64) (rows : list nat) (acc : f64) : res f64 :=
  match rows with
  | [] => inr acc
  | i :: rest => let? r := f i in residual_rows f rest (it_max acc r)
  end.

Definition certify_residual (a : matrix) (rhs x : list f64) : res f64 :=
  if negb (Nat.eqb (length rhs) (order a) && Nat.eqb (length x) (order a)) then inl TdShape else
  if negb (all_finite rhs && all_finite x) then inl TdNonFinite else
  residual_rows (residual_row a rhs x) (seq 0 (order a)) zero.

(** [ThomasFactors::certify]: the residual bound and the solution-error bound. *)
Definition certify (a : matrix) (margin : f64) (rhs x : list f64) : res (f64 * f64) :=
  let? rho := certify_residual a rhs x in
  if Nat.eqb (order a) 0 then inr (rho, zero) else
  let e := it_up (fdiv rho margin) in
  if negb (finb e) then inl TdRange else inr (rho, e).

(** * Policy iteration after a refused sweep *)

(** The fewest policy solves [solve_obstacle_policy_into] allows, and how many
    times it may release a row before it never takes the row again. Each row
    then changes at most [2 * policy_releases] times, so the loop allows
    [2 * policy_releases * n + 1] solves where that is more ([policy_limit]). *)
Definition policy_solves : nat := 64.
Definition policy_releases : nat := 3.
Definition policy_limit (n : nat) : nat := Nat.max policy_solves (2 * policy_releases * n + 1).

(** The system whose flagged rows are [x = obstacle]: the row [(0, 1, 0)] and
    the obstacle as right-hand side. *)
Definition pinned (a : matrix) (flags : list bool) (rhs obstacle : list f64) : matrix * list f64 :=
  let n := order a in
  let f i := nth i flags false in
  (Mat (map (fun k => if f (S k) then zero else at_ (m_lower a) k) (seq 0 (n - 1)))
       (map (fun i => if f i then kone else at_ (m_diag a) i) (seq 0 n))
       (map (fun i => if f i then zero else at_ (m_upper a) i) (seq 0 (n - 1))),
   map (fun i => if f i then at_ obstacle i else at_ rhs i) (seq 0 n)).

(** One policy solve: the kernel's factorization and solve of the pinned system.
    Any failure is [Range]. *)
Definition policy_solve (a : matrix) (flags : list bool) (rhs obstacle : list f64) : res (list f64) :=
  let '(a', rhs') := pinned a flags rhs obstacle in
  match factor a' with
  | inl _ => inl TdRange
  | inr (ps, cs) => match solve a' ps cs rhs' with inl _ => inl TdRange | inr x => inr x end
  end.

(** The rows at their obstacle. *)
Definition contacts (x obstacle : list f64) (n : nat) : list bool :=
  map (fun i => lf_eq (at_ x i) (at_ obstacle i)) (seq 0 n).

Definition first_below (x obstacle : list f64) (n : nat) : option nat :=
  find (fun i => flt (at_ x i) (at_ obstacle i)) (seq 0 n).

(** The next policy at row [i]: a contact row stays unless its residual is below
    its bound (the check of a row at its obstacle); another row is taken if it
    is below its obstacle. *)
Definition next_flag (a : matrix) (pivots cs rhs obstacle x : list f64) (i : nat) : res bool :=
  if lf_eq (at_ x i) (at_ obstacle i) then
    match check_row a pivots cs rhs x x i with
    | inl TdRange => inl TdRange
    | inl _ => inr false
    | inr _ => inr true
    end
  else inr (flt (at_ x i) (at_ obstacle i)).

Fixpoint collect {A : Type} (f : nat -> res A) (rows : list nat) : res (list A) :=
  match rows with
  | [] => inr []
  | i :: rest => let? v := f i in let? vs := collect f rest in inr (v :: vs)
  end.

Fixpoint same_flags (p q : list bool) : bool :=
  match p, q with
  | [], [] => true
  | b :: p', c :: q' => Bool.eqb b c && same_flags p' q'
  | _, _ => false
  end.

(** The next policy: a row the policy holds stays where [next_flag] takes it;
    another row is taken where [next_flag] takes it, unless it has been released
    [policy_releases] times. *)
Definition next_policy (takes flags : list bool) (releases : list nat) (n : nat) : list bool :=
  map (fun i => nth i takes false && (nth i flags false || Nat.ltb (nth i releases O) policy_releases))
    (seq 0 n).

(** Each row's releases so far: one more where this policy holds the row and the
    next does not. *)
Definition next_releases (flags next : list bool) (releases : list nat) (n : nat) : list nat :=
  map (fun i => if nth i flags false && negb (nth i next false) then S (nth i releases O) else nth i releases O)
    (seq 0 n).

(** [count] is the number of this policy solve, [refused] the row the last
    iterate (or the sweep) failed at, [flags] the policy and [releases] how many
    times each row has been released. *)
Fixpoint policy_loop (fuel count refused : nat) (a : matrix) (pivots cs rhs obstacle : list f64)
  (flags : list bool) (releases : list nat) : res (list f64 * nat) :=
  match fuel with
  | O => inl (TdNotComplementary refused)
  | S fuel' =>
      let n := order a in
      let? x := policy_solve a flags rhs obstacle in
      let continue row :=
        let? takes := collect (next_flag a pivots cs rhs obstacle x) (seq 0 n) in
        let next := next_policy takes flags releases n in
        if same_flags next flags then inl (TdNotComplementary row)
        else policy_loop fuel' (S count) row a pivots cs rhs obstacle next
               (next_releases flags next releases n) in
      match check_rows (check_row a pivots cs rhs obstacle x) (seq 0 n), first_below x obstacle n with
      | inr tt, None => inr (x, count)
      | inr tt, Some row => continue row
      | inl (TdNotComplementary row), _ => continue row
      | inl e, _ => inl e
      end
  end.

(** [solve_obstacle_policy_into] with workspace of the right lengths: the output
    and the number of policy solves. *)
Definition solve_obstacle_policy (a : matrix) (pivots cs rhs obstacle : list f64)
  : res (list f64 * nat) :=
  match solve_obstacle a pivots cs rhs obstacle with
  | inl e => inl e
  | inr (x, inr tt) => inr (x, O)
  | inr (x, inl (TdNotComplementary row)) =>
      policy_loop (policy_limit (order a)) 1 row a pivots cs rhs obstacle (contacts x obstacle (order a))
        (repeat O (order a))
  | inr (_, inl e) => inl e
  end.
