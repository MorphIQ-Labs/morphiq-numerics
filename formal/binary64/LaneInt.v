(** The integer, fused and gather operations of the lane model that [ln],
    [ln_1p] and the radix logarithms use besides those of [LaneModel]
    (docs/lanes.md, docs/arch.md): wrapping 64-bit integer lanes, logical
    shifts, the fused multiply-add where the backend has one, and the table
    gathers, which read one word of a table at an index each lane holds. *)

From Coq Require Import ZArith Lia.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 Encodings LaneModel.

Open Scope Z_scope.

Definition vor_u (a b : words) : words := fun i => Z.lor (a i) (b i).
Definition vshr_u (a : words) (n : Z) : words := fun i => Z.shiftr (a i) n.
Definition vshl_u (a : words) (n : Z) : words := fun i => (Z.shiftl (a i) n) mod two64.
Definition vadd_u (a b : words) : words := fun i => (a i + b i) mod two64.
Definition vnot_m (m : vmask) : vmask := fun i => negb (m i).
Definition vfma (a b c : vec) : vec := fun i => b64_fma mode_NE (a i) (b i) (c i).

(** [gather_pair_wrapped] on a table of [n] words: each lane's word at
    [index & (n − 2)] and the next one. *)
Definition vgather_pair_first (tab : Z -> Z) (n : Z) (index : words) : words :=
  fun i => tab (Z.land (index i) (n - 2)).
Definition vgather_pair_second (tab : Z -> Z) (n : Z) (index : words) : words :=
  fun i => tab (Z.land (index i) (n - 2) + 1).
Definition vand_m (a b : vmask) : vmask := fun i => (a i && b i)%bool.

(** The identity on a vector. Its meaning is the vector itself; it marks a value
    that several operations read, so that an evaluation which runs the model
    (the extraction compared with the kernels, formal/extraction) computes it
    once per lane, not once per reader. *)
Definition vshare {A : Type} (v : nat -> A) : nat -> A := v.
