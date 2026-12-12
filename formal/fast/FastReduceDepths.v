(** All-length integer comparisons. Source graph correspondence is a separate
    obligation; these are not sampled length checks. *)
From Coq Require Import ZArith Lia.
Require Import FastReduceArmDepths.
Open Scope Z_scope.

Definition K n :=
  if n <=? 0 then 0 else
  if n <? 32 then
    if n <=? 1 then 1 else
    if n <=? 2 then 2 else
    if n <=? 4 then 3 else
    if n <=? 8 then 4 else
    if n <=? 16 then 5 else 6
  else (n+31)/32+5.

Definition avx2_dot n := if n <? 16 then n else n/16+4+n mod 16.
Definition avx512_dot n :=
  if n <? 16 then n else
  if n <? 32 then 6+n mod 16 else
  n/32+6+(n mod 32)/16+n mod 16.
Definition strided_dot n := if n <? 4 then n else n/4+2+n mod 4.
Definition x86_conj n := if n <? 8 then n+1 else n/8+4+n mod 8.

Theorem K_le_H n : 0 < n -> K n <= H n.
Proof.
  intros N. unfold K, H. small_H; try lia.
  all: try (destruct (div_bounds n 16 ltac:(lia)) as [D R];
            destruct (div_bounds (n+31) 32 ltac:(lia)) as [E S];
            destruct (div_bounds (n+15) 16 ltac:(lia)) as [F T]; lia).
Qed.

Theorem K_le_n n : 0 < n -> K n <= n.
Proof. intros N. pose proof (K_le_H n N). pose proof (H_le_n n N). lia. Qed.

Theorem H_le_avx2 n : 0 < n -> H n <= avx2_dot n.
Proof.
  intros N. unfold avx2_dot. destruct (Z.ltb_spec n 16).
  - apply H_le_n, N.
  - unfold FastReduceArmDepths.H. destruct (Z.ltb_spec n 16); [lia |].
    destruct (div_bounds n 16 ltac:(lia)) as [D R].
    destruct (div_bounds (n+15) 16 ltac:(lia)) as [E S].
    destruct (Z.eq_dec (n mod 16) 0); lia.
Qed.

Theorem K_le_avx2 n : 0 < n -> K n <= avx2_dot n.
Proof. intros N. pose proof (K_le_H n N). pose proof (H_le_avx2 n N). lia. Qed.

Theorem K_le_avx512 n : 0 < n -> K n <= avx512_dot n.
Proof.
  intros N. unfold avx512_dot. destruct (Z.ltb_spec n 16).
  - apply K_le_n, N.
  - unfold K. small_H; try lia.
    all: destruct (div_bounds n 32 ltac:(lia)) as [D R];
         destruct (div_bounds (n+31) 32 ltac:(lia)) as [E S];
         destruct (div_bounds n 16 ltac:(lia)) as [F T];
         destruct (div_bounds (n mod 32) 16 ltac:(lia)) as [G U]; lia.
Qed.

Theorem H_le_strided n : 0 < n -> H n <= strided_dot n.
Proof.
  intros N. unfold strided_dot. destruct (Z.ltb_spec n 4).
  - apply H_le_n, N.
  - unfold FastReduceArmDepths.H. small_H;
      destruct (div_bounds n 4 ltac:(lia)) as [D R];
      destruct (div_bounds (n+15) 16 ltac:(lia)) as [E S]; lia.
Qed.

Theorem K_le_strided n : 0 < n -> K n <= strided_dot n.
Proof. intros N. pose proof (K_le_H n N). pose proof (H_le_strided n N). lia. Qed.

Theorem H_complex_le_avx2_flat n : 0 < n -> H n+1 <= avx2_dot (2*n).
Proof.
  intros N. unfold avx2_dot. destruct (Z.ltb_spec (2*n) 16).
  - pose proof (H_le_n n N). lia.
  - unfold FastReduceArmDepths.H. small_H;
      destruct (div_bounds (2*n) 16 ltac:(lia)) as [D R];
      destruct (div_bounds (n+15) 16 ltac:(lia)) as [E S];
      destruct (div_bounds n 8 ltac:(lia)) as [F T]; nia.
Qed.

Theorem K_complex_le_avx512_flat n : 0 < n -> K n+1 <= avx512_dot (2*n).
Proof.
  intros N. unfold avx512_dot.
  destruct (Z.ltb_spec (2*n) 16).
  - pose proof (K_le_n n N). lia.
  - unfold K. small_H;
      destruct (div_bounds (2*n) 32 ltac:(lia)) as [D R];
      destruct (div_bounds (n+31) 32 ltac:(lia)) as [E S];
      destruct (div_bounds (2*n) 16 ltac:(lia)) as [F T];
      destruct (div_bounds ((2*n) mod 32) 16 ltac:(lia)) as [G U]; nia.
Qed.

Theorem H_complex_le_x86_conj n : 0 < n -> H n+1 <= x86_conj n.
Proof.
  intros N. unfold x86_conj. destruct (Z.ltb_spec n 8).
  - pose proof (H_le_n n N). lia.
  - unfold FastReduceArmDepths.H. small_H;
      destruct (div_bounds n 8 ltac:(lia)) as [D R];
      destruct (div_bounds (n+15) 16 ltac:(lia)) as [E S]; lia.
Qed.

Theorem K_all_E n : 0 < n ->
  K n <= hd n /\ K n <= n /\ K n <= avx2_dot n /\
  K n <= avx512_dot n /\ K n <= strided_dot n.
Proof.
  intros N. repeat split.
  - pose proof (K_le_H n N). pose proof (energy_depth_le_reference n N). lia.
  - apply K_le_n, N.
  - apply K_le_avx2, N.
  - apply K_le_avx512, N.
  - apply K_le_strided, N.
Qed.

Theorem K_all_C n : 0 < n ->
  K n+1 <= hd (2*n) /\ K n+1 <= avx2_dot (2*n) /\
  K n+1 <= avx512_dot (2*n) /\ K n+1 <= hz n /\
  K n+1 <= x86_conj n /\ K n+1 <= n+1.
Proof.
  intros N. pose proof (K_le_H n N). repeat split.
  - pose proof (complex_depth_le_flat n N). lia.
  - pose proof (H_complex_le_avx2_flat n N). lia.
  - apply K_complex_le_avx512_flat, N.
  - pose proof (complex_depth_le_conjugate n N). lia.
  - pose proof (H_complex_le_x86_conj n N). lia.
  - pose proof (K_le_n n N). lia.
Qed.

Definition max_length := 2^58-256.
Theorem length_certificate n : 0 < n ->
  (n <= max_length <-> K n+2 < 2^53).
Proof.
  intros N. unfold K, max_length. small_H; try lia.
  destruct (div_bounds (n+31) 32 ltac:(lia)) as [D R].
  lia.
Qed.

Print Assumptions K_all_E.
Print Assumptions K_all_C.
Print Assumptions length_certificate.
