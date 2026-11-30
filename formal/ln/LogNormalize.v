(** [normalize_log_weights]
    (crates/morphiq-numerics/src/log_space/normalize.rs), transcribed on
    binary64: its refusals, the bound of docs/log_normalize.md on every
    normalized entry, the returned radius, and its agreement with
    [log_sum_exp] and with the pair normalization's refusals. Correct rounding
    of [exp] at the arguments that occur is a hypothesis, as in LogSumExp.v.

    The transcription returns entries only on success, so the code's leaving
    the output slice unchanged on error is not part of it. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core Relative IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Eft Encodings.
From Binary64 Require Reduce.
Require Import Exp2 ExpAccurate ExpFast ExpEntry LnEntry LogDiffExp LogSumExp.
Import ListNotations.

Open Scope R_scope.

Notation u := Reduce.u.
Notation F := fmtF.
Notation t74 := ld_t74.
Notation t75 := ld_t75.

(** * The transcription *)

Inductive nz_error :=
  | LengthMismatch | NoMass | Invalid (i : nat) | TooManyFiniteTerms | NotRepresentable (i : nat).

(** [MAX_NORMALIZE_TERMS]. *)
Definition nz_max : Z := 1048577.
(** [RELATIVE] and [SUBNORMAL_FACTOR] (normalize_constants.rs). *)
Definition nz_relative : f64 := b64_of_bits 4382002437431492608.   (* 0x3cd0000000000000 *)
Definition nz_factor : Z := 4.

(** [f64::next_up] on a value that is not a NaN. *)
Definition next_up (x : f64) : f64 :=
  if is_nan 53 1024 x then x
  else Bsucc 53 1024 eq_refl eq_refl ltac:(discriminate) unop_nan_pl64 x.

(** [f64::max] of non-NaN values; which zero it returns does not reach any
    result. *)
Definition nz_larger (a b : f64) : f64 := if flt a b then b else a.

Definition nz_radius (finite_count : Z) (largest : f64) : f64 :=
  if Z.eqb finite_count 1 then Reduce.zero
  else next_up (fadd (next_up (fmul nz_relative largest))
                     (b64_of_bits (nz_factor * finite_count))).

(** The classification pass. *)
Fixpoint scan (x : list f64) (i : nat) (m : f64) (j : nat) (count : Z)
  : nz_error + (f64 * nat * Z) :=
  match x with
  | [] => if Z.eqb count 0 then inl NoMass else inr (m, j, count)
  | v :: r =>
      if lf_eq v lf_neg_inf then scan r (S i) m j count else
      if negb (is_finite 53 1024 v) then inl (Invalid i) else
      if Z.ltb nz_max (count + 1) then inl TooManyFiniteTerms else
      if flt m v then scan r (S i) v i (count + 1) else scan r (S i) m j (count + 1)
  end.

Definition normalized (m corr v : f64) : f64 := fsub (fsub v m) corr.

(** The validation pass. *)
Fixpoint validate (x : list f64) (i : nat) (m corr largest : f64) : nz_error + f64 :=
  match x with
  | [] => inr largest
  | v :: r =>
      if lf_eq v lf_neg_inf then validate r (S i) m corr largest else
      let p := normalized m corr v in
      if negb (is_finite 53 1024 p) then inl (NotRepresentable i) else
      validate r (S i) m corr (nz_larger largest (fneg p))
  end.

(** Success: the entries, the log total and the radius. *)
Definition nz_result : Type := nz_error + (list f64 * f64 * f64).

Definition nz_general (x : list f64) (outputs : nat) : nz_result :=
  if negb (Nat.eqb (length x) outputs) then inl LengthMismatch else
  match scan x 0 lf_neg_inf 0 0 with
  | inl e => inl e
  | inr (m, j, count) =>
      let tail := lse_total (lse_terms x 0 j m lse_start) in
      let corr := ln1p_entry tail in
      match validate x 0 m corr Reduce.zero with
      | inl e => inl e
      | inr largest =>
          inr (map (normalized m corr) x, lse_finish m tail, nz_radius count largest)
      end
  end.

Definition nz_pair (a b : f64) : nz_result :=
  let hi := flt a b in
  let m := if hi then b else a in
  let lower := if hi then a else b in
  let '(dh, dl) := two_sum64 lower (fneg m) in
  let tail := lse_total (lse_add lse_start (exp_entry dh) dl) in
  let corr := ln1p_entry tail in
  let low := fsub dh corr in
  if negb (is_finite 53 1024 low) then inl (NotRepresentable (if hi then 0 else 1)) else
  let p_hi := fsub Reduce.zero corr in
  inr (if hi then [low; p_hi] else [p_hi; low], lse_finish m tail, nz_radius 2 (fneg low)).

Definition normalize (x : list f64) (outputs : nat) : nz_result :=
  match x, outputs with
  | [v], 1%nat =>
      if is_finite 53 1024 v then inr ([Reduce.zero], v, Reduce.zero) else nz_general x outputs
  | [a; b], 2%nat =>
      if is_finite 53 1024 a && is_finite 53 1024 b then nz_pair a b else nz_general x outputs
  | _, _ => nz_general x outputs
  end.

(** * The classification *)

(** [f64] and [binary_float 53 1024] are the same type; rewriting needs one
    spelling. *)
Ltac one_type := unfold f64 in *.

Definition count_finite (x : list f64) : Z := Z.of_nat (length (finites x)).

Lemma finites_cons v x : finites (v :: x) = if is_finite 53 1024 v then v :: finites x else finites x.
Proof. reflexivity. Qed.

Lemma neg_inf_not_finite : is_finite 53 1024 lf_neg_inf = false.
Proof. vm_compute. reflexivity. Qed.

Lemma count_cons_finite v x : finite v -> count_finite (v :: x) = (1 + count_finite x)%Z.
Proof.
  intros Fv. unfold count_finite. rewrite finites_cons.
  assert (E : is_finite 53 1024 v = true) by exact Fv. rewrite E. cbn [length]. lia.
Qed.

Lemma count_cons_zero x : count_finite (lf_neg_inf :: x) = count_finite x.
Proof. unfold count_finite. rewrite finites_cons, neg_inf_not_finite. reflexivity. Qed.

Lemma count_pos x : (0 <= count_finite x)%Z.
Proof. unfold count_finite. lia. Qed.

(** An entry the classification refuses. *)
Definition invalid (v : f64) : Prop := lf_eq v lf_neg_inf = false /\ is_finite 53 1024 v = false.

Lemma classify v : elem v \/ invalid v.
Proof.
  destruct (lf_eq v lf_neg_inf) eqn:E; [left; right; apply eq_neg_only; exact E | ].
  destruct (is_finite 53 1024 v) eqn:Fv; [left; left; exact Fv | right; split; assumption].
Qed.

(** The pass over elements the code accepts. *)
Lemma scan_valid pre : Forall elem pre -> forall rest i m j count,
  (0 <= count)%Z -> (count + count_finite pre <= nz_max)%Z ->
  exists m' j', scan (pre ++ rest) i m j count
                = scan rest (i + length pre) m' j' (count + count_finite pre).
Proof.
  intros H. induction H as [ | v pre Ev H IH]; intros rest i m j count C0 Cm; unfold f64 in *.
  - exists m, j. cbn [app length]. rewrite Nat.add_0_r.
    change (count_finite []) with 0%Z. rewrite Z.add_0_r. reflexivity.
  - cbn [app scan length]. replace (i + S (length pre))%nat with (S i + length pre)%nat by lia.
    destruct Ev as [Fv | ->].
    + rewrite (eq_neg_finite v Fv). assert (E : is_finite 53 1024 v = true) by exact Fv. rewrite E. cbn [negb].
      pose proof (count_cons_finite v pre Fv) as Q. unfold f64 in Q. rewrite Q in Cm. rewrite Q.
      pose proof (count_pos pre) as P.
      assert (L : Z.ltb nz_max (count + 1) = false) by (apply Z.ltb_ge; lia). rewrite L.
      rewrite Z.add_assoc. destruct (flt m v); apply IH; lia.
    + rewrite (proj1 (proj2 (proj2 neg_inf_facts))).
      pose proof (count_cons_zero pre) as Q0. one_type. rewrite Q0 in Cm. rewrite Q0. apply IH; assumption.
Qed.

(** * §Domain and failures *)

Theorem normalize_length_mismatch x outputs : length x <> outputs ->
  normalize x outputs = inl LengthMismatch.
Proof.
  intros H.
  assert (G : nz_general x outputs = inl LengthMismatch).
  { unfold nz_general. apply Nat.eqb_neq in H. rewrite H. reflexivity. }
  unfold normalize. destruct x as [ | a [ | b [ | c r]]]; try exact G;
    destruct outputs as [ | [ | [ | n]]]; try exact G; exfalso; apply H; reflexivity.
Qed.

(** The shortcuts run only on finite entries, so a refused entry reaches the
    general path. *)
Lemma normalize_not_all_finite x outputs : Exists (fun v => is_finite 53 1024 v = false) x ->
  normalize x outputs = nz_general x outputs.
Proof.
  intros H. unfold normalize. destruct x as [ | a [ | b [ | c r]]]; try reflexivity;
    destruct outputs as [ | [ | [ | n]]]; try reflexivity.
  - inversion H as [ ? ? E | ? ? E]; subst; [rewrite E; reflexivity | inversion E].
  - inversion H as [ ? ? E | ? ? E]; subst; [rewrite E; reflexivity | ].
    inversion E as [ ? ? E2 | ? ? E2]; subst; [rewrite E2, andb_false_r; reflexivity | inversion E2].
Qed.

(** Empty input, or every entry [-∞]. *)
Theorem normalize_zero_mass x : Forall (fun v => v = lf_neg_inf) x ->
  normalize x (length x) = inl NoMass.
Proof.
  intros H.
  assert (G : nz_general x (length x) = inl NoMass).
  { unfold nz_general. rewrite Nat.eqb_refl. cbn [negb].
    assert (E : Forall elem x) by (apply Forall_impl with (2 := H); intros v ->; right; reflexivity).
    assert (C : count_finite x = 0%Z).
    { clear E. induction H as [ | v x Hv H IH]; [reflexivity | subst v; rewrite count_cons_zero; exact IH]. }
    destruct (scan_valid x E [] 0%nat lf_neg_inf 0%nat 0%Z ltac:(lia) ltac:(unfold nz_max; lia)) as [m [j S]].
    rewrite app_nil_r in S. rewrite S, C. reflexivity. }
  destruct x as [ | a x]; [exact G | ].
  rewrite normalize_not_all_finite; [exact G | ].
  inversion H; subst. constructor. apply neg_inf_not_finite.
Qed.

(** The first NaN or [+∞], when the finite entries before it are within the
    limit. *)
Theorem normalize_invalid pre v post : Forall elem pre -> invalid v ->
  (count_finite pre <= nz_max)%Z ->
  normalize (pre ++ v :: post) (length (pre ++ v :: post)) = inl (Invalid (length pre)).
Proof.
  intros Hp [Ne Nf] C.
  rewrite normalize_not_all_finite.
  2: { apply Exists_app. right. constructor. exact Nf. }
  unfold nz_general. rewrite Nat.eqb_refl. cbn [negb].
  destruct (scan_valid pre Hp (v :: post) 0%nat lf_neg_inf 0%nat 0%Z ltac:(lia) ltac:(lia)) as [m [j S]].
  rewrite S. cbn [scan Nat.add]. rewrite Ne, Nf. reflexivity.
Qed.

Lemma normalize_long x outputs : (2 < length x)%nat -> normalize x outputs = nz_general x outputs.
Proof.
  intros H. destruct x as [ | a [ | b [ | c r]]]; cbn [length] in H; try lia. reflexivity.
Qed.

(** A finite entry past the limit. *)
Theorem normalize_too_many pre v post : Forall elem pre -> finite v ->
  count_finite pre = nz_max ->
  normalize (pre ++ v :: post) (length (pre ++ v :: post)) = inl TooManyFiniteTerms.
Proof.
  intros Hp Fv C.
  assert (Long : (2 < length (pre ++ v :: post))%nat).
  { assert (Z.of_nat (length (finites pre)) = nz_max) by exact C.
    assert (L : (length (finites pre) <= length pre)%nat).
    { clear. induction pre as [ | a l IH]; [apply le_n | rewrite finites_cons; destruct (is_finite 53 1024 a); cbn [length]; lia]. }
    unfold nz_max in H. rewrite app_length. cbn [length]. lia. }
  rewrite normalize_long by exact Long.
  unfold nz_general. rewrite Nat.eqb_refl. cbn [negb].
  destruct (scan_valid pre Hp (v :: post) 0%nat lf_neg_inf 0%nat 0%Z ltac:(lia) ltac:(lia)) as [m [j S]].
  rewrite S, C. cbn [scan]. rewrite (eq_neg_finite v Fv).
  assert (E : is_finite 53 1024 v = true) by exact Fv. rewrite E. cbn [negb].
  assert (L : Z.ltb nz_max (0 + nz_max + 1) = true) by (apply Z.ltb_lt; lia). rewrite L. reflexivity.
Qed.

(** * The general path on accepted input *)

(** A success of the classification means every entry was accepted, and [m] at
    [j] is a maximum. *)
Lemma scan_elem x : forall i m j count r, scan x i m j count = inr r -> (0 <= count)%Z ->
  (count <= nz_max)%Z ->
  Forall elem x /\ (count + count_finite x <= nz_max)%Z /\
  snd r = (count + count_finite x)%Z /\ (0 < snd r)%Z.
Proof.
  induction x as [ | v x IH]; intros i m j count r H C0 Cm; cbn [scan] in H.
  - destruct (Z.eqb count 0) eqn:Z; [discriminate | ]. apply Z.eqb_neq in Z. injection H as <-.
    change (count_finite []) with 0%Z. rewrite Z.add_0_r. cbn [snd]. repeat split; try constructor; lia.
  - destruct (lf_eq v lf_neg_inf) eqn:Ne.
    + apply eq_neg_only in Ne. subst v. destruct (IH _ _ _ _ _ H C0 Cm) as [A [B' [C D]]].
      pose proof (count_cons_zero x) as Q. one_type. rewrite Q. split; [constructor; [right; reflexivity | exact A] | repeat split; assumption].
    + destruct (is_finite 53 1024 v) eqn:Fv; cbn [negb] in H; [ | discriminate].
      destruct (Z.ltb nz_max (count + 1)) eqn:L; [discriminate | ]. apply Z.ltb_ge in L.
      assert (K : scan x (S i) (if flt m v then v else m) (if flt m v then i else j) (count + 1) = inr r)
        by (destruct (flt m v); exact H).
      destruct (IH _ _ _ _ _ K ltac:(lia) L) as [A [B' [C D]]].
      pose proof (count_cons_finite v x Fv) as Q. one_type. rewrite Q. split; [constructor; [left; exact Fv | exact A] | repeat split; lia].
Qed.

(** The classification finds [shift]'s maximum. *)
Lemma scan_shift x : Forall elem x -> forall i m j (found_j : option nat) count r,
  scan x i m j count = inr r ->
  match found_j with None => m = lf_neg_inf /\ count = 0%Z
  | Some k => k = j /\ finite m /\ (0 < count)%Z end ->
  shift_from x i false m found_j = inr (fst (fst r), snd (fst r)).
Proof.
  intros Hx. destruct neg_inf_facts as [Nn [Np [Nq Nl]]].
  induction Hx as [ | v x Ev Hx IH]; intros i m j fj count r H Hf; cbn [scan shift_from] in *.
  - destruct (Z.eqb count 0) eqn:Z; [discriminate | ]. apply Z.eqb_neq in Z. injection H as <-.
    destruct fj as [k | ]; [destruct Hf as [-> _]; reflexivity | destruct Hf; lia].
  - destruct Ev as [Fv | ->].
    + rewrite (eq_neg_finite v Fv) in H. assert (E : is_finite 53 1024 v = true) by exact Fv. rewrite E in H.
      cbn [negb] in H. destruct (Z.ltb nz_max (count + 1)); [discriminate | ].
      rewrite (finite_not_nan v Fv), (eq_pos_finite v Fv).
      assert (C : (0 <= count)%Z) by (destruct fj; destruct Hf; lia).
      destruct (flt m v) eqn:L.
      * apply (IH _ _ _ (Some i) _ _ H). repeat split; try assumption; lia.
      * destruct fj as [k | ].
        { destruct Hf as [-> [Fm Cp]]. apply (IH _ _ _ (Some j) _ _ H). repeat split; try assumption; lia. }
        destruct Hf as [-> _]. rewrite (flt_from_neg v Fv) in L. discriminate.
    + rewrite Nq in H. rewrite Nn, Np.
      assert (L : flt m lf_neg_inf = false).
      { destruct fj as [k | ]; [destruct Hf as [_ [Fm _]]; apply flt_to_neg, finite_not_nan; exact Fm | ].
        destruct Hf as [-> _]. exact Nl. }
      rewrite L. apply (IH _ _ _ fj _ _ H Hf).
Qed.

(** The whole situation after a successful classification. *)
Lemma scan_facts x m j count : scan x 0 lf_neg_inf 0 0 = inr (m, j, count) ->
  Forall elem x /\ count = count_finite x /\ (1 <= count <= nz_max)%Z /\
  shift x = inr (m, j) /\ finite m /\ nth_error x j = Some m /\
  (forall v, In v x -> finite v -> B v <= B m).
Proof.
  intros S.
  destruct (scan_elem x _ _ _ _ _ S ltac:(lia) ltac:(unfold nz_max; lia)) as [Hx [Cm [Cs Cp]]].
  cbn [snd] in Cs, Cp.
  assert (Sh : shift x = inr (m, j)).
  { exact (scan_shift x Hx 0%nat lf_neg_inf 0%nat None 0%Z _ S (conj eq_refl eq_refl)). }
  assert (Some : exists v, In v x /\ finite v).
  { assert (N : finites x <> []).
    { intros E. unfold count_finite in Cs. rewrite E in Cs. cbn in Cs. lia. }
    destruct (finites x) as [ | v l] eqn:E; [contradiction | ].
    exists v. assert (In v (finites x)) by (rewrite E; left; reflexivity). apply filter_In in H. exact H. }
  destruct (shift_max x Hx Some) as [m' [j' [E [Fm [Hn Hmax]]]]].
  rewrite Sh in E. injection E as <- <-.
  repeat split; try assumption; lia.
Qed.

(** * The correction at the maximum *)

(** [log_sum_exp]'s [t̂] for the classified input. *)
Definition nz_tail (x : list f64) (m : f64) (j : nat) : f64 := lse_total (lse_terms x 0 j m lse_start).

Definition nz_hyp (x : list f64) : Prop :=
  forall top v, In top x -> In v x -> finite top -> finite v ->
    (forall w, In w x -> finite w -> B w <= B top) -> exp_far (fst (two_sum64 v (fneg top))).

Lemma correction x m j count : scan x 0 lf_neg_inf 0 0 = inr (m, j, count) -> nz_hyp x ->
  let corr := ln1p_entry (nz_tail x m j) in
  let L := lse_exact x - B m in
  finite corr /\ 0 <= B corr /\ 0 <= L <= 20 /\
  (count = 1%Z -> corr = Reduce.zero /\ L = 0) /\
  exists eta, 0 <= eta /\ (1 + u) * eta <= (2 * IZR count - 1) * t74 /\
              Rabs (B corr - L) <= ls_rel * L + eta.
Proof.
  intros S Hyp corr L.
  destruct (scan_facts x m j count S) as [Hx [Cc [Cr [Sh [Fm [Hn Hmax]]]]]].
  destruct (split_at x m Fm 0%nat j (Nat.le_0_l j) ltac:(rewrite Nat.sub_0_r; exact Hn)) as [Ms Ls].
  set (l := others x 0 j) in *.
  assert (Im : In m x) by (apply nth_error_In with j; exact Hn).
  assert (Cl : count = (Z.of_nat (length l) + 1)%Z).
  { rewrite Cc. unfold count_finite. rewrite Ls. lia. }
  assert (Short : (Z.of_nat (length l) <= 1048576)%Z) by (unfold nz_max in Cr; lia).
  assert (Terms : forall v, In v l -> finite v /\ B v <= B m /\ exp_far (fst (two_sum64 v (fneg m)))).
  { intros v Hv. destruct (others_in x 0 j v Hv) as [Iv Fv].
    split; [exact Fv | split; [apply Hmax; assumption | apply Hyp; assumption]]. }
  assert (Tail : nz_tail x m j = lse_total (fold_left Reduce.sum2_step (summands m l) lse_start)).
  { unfold nz_tail. rewrite (lse_terms_sum x m Hx). reflexivity. }
  assert (LE : L = ln (1 + tail (B m) l)).
  { unfold L, lse_exact. rewrite Ms, (mass_tail (B m) l).
    replace (exp (B m) + exp (B m) * tail (B m) l) with (exp (B m) * (1 + tail (B m) l)) by ring.
    pose proof (tail_pos (B m) l). rewrite ln_mult, ln_exp by (try apply exp_pos; lra). ring. }
  destruct (correction_bound m l Fm Short Terms) as [_ [_ [_ [Fc [C0 [Lr [eta [e0 [eb Err]]]]]]]]].
  rewrite <- Tail in Fc, C0, Err. fold corr in Fc, C0, Err. rewrite <- LE in Lr, Err.
  split; [exact Fc | split; [exact C0 | split; [exact Lr | split]]].
  - intros One. assert (Nil : l = []).
    { assert (length l = 0%nat) by lia. destruct l; [reflexivity | discriminate]. }
    split.
    + unfold corr. rewrite Tail, Nil. vm_compute. reflexivity.
    + rewrite LE, Nil. unfold tail. cbn [map Reduce.total]. rewrite Rplus_0_r. exact ln_1.
  - exists eta. split; [exact e0 | split; [ | exact Err]].
    rewrite Cl, plus_IZR, <- INR_IZR_INZ.
    replace (2 * (INR (length l) + 1) - 1) with (2 * INR (length l) + 1) by ring. exact eb.
Qed.

(** * One normalized entry *)

(** [C = 4 + 2^-7]. *)
Definition nz_C : R := 4 + / 128.

Lemma nz_constants :
  0 < u <= / 1000 /\ (1 + u) * u <= (3 + / 256) * u /\ u + (3 + / 256) * u <= nz_C * u /\
  0 <= ls_rel /\ (1 + u) * ls_rel <= (3 + / 256) * u /\
  nz_C * u / (1 - nz_C * u) <= 8 * u /\ 2 / (1 - nz_C * u) <= 4 /\ 0 < 1 - nz_C * u.
Proof.
  destruct ls_final_constants as [_ [_ [_ [_ [[r0 _] Rel]]]]].
  unfold nz_C, u, Reduce.u in *. repeat split; try assumption; interval with (i_prec 100).
Qed.

(** [p̂ = RN(RN(x - m) - L̂)] against [p = (x - m) - L]. *)
Lemma entry_bound m corr v L eta n : finite m -> finite corr -> finite v -> B v <= B m ->
  0 <= B corr -> 0 <= L -> 0 <= eta -> (1 + u) * eta <= (2 * n - 1) * t74 ->
  Rabs (B corr - L) <= ls_rel * L + eta ->
  finite (normalized m corr v) ->
  let ph := B (normalized m corr v) in
  let p := (B v - B m) - L in
  ph <= 0 /\ Rabs (ph - p) <= nz_C * u * Rabs p + 2 * n * t74.
Proof.
  intros Fm Fc Fv Le C0 L0 e0 eb Err Fp ph p.
  destruct nz_constants as [[u0 u1] [K1 [K2 [r0 [Rel _]]]]].
  assert (T : 0 < t74) by apply bpow_gt_0.
  unfold normalized in Fp. destruct (Reduce.fsub_inv _ _ Fp) as [Fd [_ Ep]].
  destruct (Reduce.fsub_inv _ _ Fd) as [_ [_ Ed]].
  set (d := B v - B m) in *. set (dh := B (fsub v m)) in *.
  assert (dle : d <= 0) by (unfold d; lra).
  assert (dh0 : dh <= 0).
  { rewrite Ed. apply round_le_generic; auto with typeclass_instances. apply generic_format_0. }
  assert (Eph : ph = rndF (dh - B corr)) by (unfold ph, normalized; exact Ep).
  split.
  { rewrite Eph. apply round_le_generic; auto with typeclass_instances; [apply generic_format_0 | lra]. }
  assert (E1 : Rabs (dh - d) <= u * Rabs d).
  { rewrite Ed. unfold d, Rminus.
    apply (Reduce.plus_error_u (B v) (- B m)); [apply B_fmt | apply generic_format_opp, B_fmt]. }
  assert (E2 : Rabs (ph - (dh - B corr)) <= u * Rabs (dh - B corr)).
  { rewrite Eph. unfold Rminus.
    apply (Reduce.plus_error_u dh (- B corr)); [apply B_fmt | apply generic_format_opp, B_fmt]. }
  assert (Pabs : Rabs p = Rabs d + L).
  { unfold p. fold d. rewrite (Rabs_left1 (d - L)) by lra. rewrite (Rabs_left1 d) by exact dle. ring. }
  assert (E3 : Rabs ((dh - B corr) - p) <= u * Rabs d + (ls_rel * L + eta)).
  { replace ((dh - B corr) - p) with ((dh - d) + - (B corr - L)) by (unfold p; fold d; ring).
    apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp. lra. }
  assert (E4 : Rabs (dh - B corr) <= Rabs p + (u * Rabs d + (ls_rel * L + eta))).
  { replace (dh - B corr) with (p + ((dh - B corr) - p)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  replace (ph - p) with ((ph - (dh - B corr)) + ((dh - B corr) - p)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  assert (E5 : u * Rabs (dh - B corr) <= u * (Rabs p + (u * Rabs d + (ls_rel * L + eta))))
    by (apply Rmult_le_compat_l; lra).
  apply Rle_trans with (u * Rabs p + (1 + u) * (u * Rabs d + (ls_rel * L + eta))); [lra | ].
  assert (A1 : (1 + u) * u * Rabs d <= (3 + / 256) * u * Rabs d) by (apply Rmult_le_compat_r; [apply Rabs_pos | exact K1]).
  assert (A2 : (1 + u) * ls_rel * L <= (3 + / 256) * u * L) by (apply Rmult_le_compat_r; assumption).
  assert (A3 : (u + (3 + / 256) * u) * Rabs p <= nz_C * u * Rabs p) by (apply Rmult_le_compat_r; [apply Rabs_pos | exact K2]).
  assert (A4 : (2 * n - 1) * t74 <= 2 * n * t74) by (apply Rmult_le_compat_r; lra).
  replace ((1 + u) * (u * Rabs d + (ls_rel * L + eta)))
    with ((1 + u) * u * Rabs d + (1 + u) * ls_rel * L + (1 + u) * eta) by ring.
  replace ((u + (3 + / 256) * u) * Rabs p)
    with (u * Rabs p + (3 + / 256) * u * Rabs d + (3 + / 256) * u * L) in A3 by (rewrite Pabs; ring).
  lra.
Qed.

(** * The radius *)

Lemma next_up_above y : finite y -> 0 <= B y <= bpow radix2 1000 ->
  finite (next_up y) /\ B (next_up y) = succ radix2 (FLT_exp emin prec) (B y).
Proof.
  intros Fy By. unfold next_up. rewrite (finite_not_nan y Fy).
  pose proof (Bsucc_correct 53 1024 eq_refl eq_refl (fun H => ltac:(discriminate H)) unop_nan_pl64 y Fy) as C.
  change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp emin prec) in C.
  rewrite Rlt_bool_true in C; [destruct C as [C1 [C2 _]]; split; assumption | ].
  apply Rle_lt_trans with (succ radix2 (FLT_exp emin prec) (bpow radix2 1000)).
  - apply succ_le; auto with typeclass_instances; [apply B_fmt | | lra].
    apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
  - rewrite succ_eq_pos by apply bpow_ge_0. rewrite ulp_bpow.
    change (FLT_exp emin prec (1000 + 1)) with 948%Z.
    apply Rle_lt_trans with (bpow radix2 1000 + bpow radix2 1000).
    + apply Rplus_le_compat_l. apply bpow_le. lia.
    + replace (bpow radix2 1000 + bpow radix2 1000) with (bpow radix2 1001)
        by (change (bpow radix2 1001) with (bpow radix2 (1 + 1000)); rewrite bpow_plus; change (bpow radix2 1) with 2; ring).
      apply bpow_lt. lia.
Qed.

(** One step up covers the rounding that produced [y]. *)
Lemma next_up_covers z y : finite y -> B y = rndF z -> 0 <= B y <= bpow radix2 1000 ->
  finite (next_up y) /\ z <= B (next_up y) /\ B y <= B (next_up y).
Proof.
  intros Fy Ey By. destruct (next_up_above y Fy By) as [Fn En].
  split; [exact Fn | split; rewrite En].
  - rewrite Ey. apply succ_round_ge_id; auto with typeclass_instances.
  - apply succ_ge_id.
Qed.

Lemma subnormal_value z : (0 < z < 2 ^ 52)%Z ->
  finite (b64_of_bits z) /\ B (b64_of_bits z) = IZR z * t74.
Proof.
  intros H.
  assert (Aux : binary_float_of_bits_aux 52 11 z = F754_finite false (Z.to_pos z) (-1074)).
  { unfold binary_float_of_bits_aux, split_bits.
    assert (E1 : Z.leb (2 ^ 52 * 2 ^ 11) z = false).
    { apply Z.leb_gt. apply Z.lt_trans with (1 := proj2 H). reflexivity. }
    cbv zeta. rewrite E1, (Z.mod_small z (2 ^ 52)) by lia. rewrite (Z.div_small z (2 ^ 52)) by lia.
    change (Zeq_bool (0 mod 2 ^ 11) 0) with true. cbv iota.
    destruct z as [ | p | p]; try lia. reflexivity. }
  unfold b64_of_bits, binary_float_of_bits. split.
  - rewrite is_finite_FF2B, Aux. reflexivity.
  - rewrite B2R_FF2B, Aux. unfold FF2R, F2R. cbn [Fnum Fexp SpecFloat.cond_Zopp].
    rewrite Z2Pos.id by lia. reflexivity.
Qed.

(** The returned radius is finite and at least [8u·a + 4n·2^-1074]. *)
Lemma radius_covers n a : (2 <= n <= nz_max)%Z -> finite a -> 0 <= B a ->
  finite (nz_radius n a) /\ 8 * u * B a + 4 * IZR n * t74 <= B (nz_radius n a).
Proof.
  intros Hn Fa A0. destruct nz_constants as [[u0 u1] _].
  assert (T : 0 < t74 <= / 1000) by (split; [apply bpow_gt_0 | unfold ld_t74; interval]).
  assert (R : finite nz_relative /\ B nz_relative = bpow radix2 (-50)).
  { split; [exact (bits_finite 4382002437431492608 false 4503599627370496 (-102) eq_refl) | ].
    unfold nz_relative. rewrite (bits_val 4382002437431492608 false 4503599627370496 102 eq_refl).
    cbn [SpecFloat.cond_Zopp]. change (bpow radix2 (-50)) with (/ 1125899906842624). field. }
  destruct R as [Fr Vr].
  assert (R8 : B nz_relative = 8 * u).
  { rewrite Vr. change (bpow radix2 (-50)) with (/ 1125899906842624). unfold u, Reduce.u. field. }
  assert (Amax : B a <= bpow radix2 1024).
  { pose proof (abs_B2R_lt_emax 53 1024 a). pose proof (Rle_abs (B a)). lra. }
  assert (Prod : 0 <= B nz_relative * B a <= bpow radix2 974).
  { rewrite Vr. split; [apply Rmult_le_pos; [apply bpow_ge_0 | exact A0] | ].
    change (bpow radix2 974) with (bpow radix2 (-50 + 1024)). rewrite bpow_plus.
    apply Rmult_le_compat_l; [apply bpow_ge_0 | exact Amax]. }
  assert (F974 : F (bpow radix2 974)) by (apply generic_format_bpow; unfold FLT_exp, emin, prec; lia).
  assert (Rnd : 0 <= rndF (B nz_relative * B a) <= bpow radix2 974).
  { split; [apply round_ge_generic | apply round_le_generic]; auto with typeclass_instances; try apply generic_format_0; lra. }
  pose proof (Bmult_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE nz_relative a) as C.
  change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp emin prec) in C.
  change (round_mode mode_NE) with (Znearest ne) in C.
  rewrite Rlt_bool_true in C.
  2: { rewrite Rabs_pos_eq by apply Rnd. apply Rle_lt_trans with (1 := proj2 Rnd). apply bpow_lt. lia. }
  destruct C as [Vm0 [Fm _]].
  assert (Vm : B (fmul nz_relative a) = rndF (B nz_relative * B a)) by exact Vm0. clear Vm0.
  assert (Fm' : finite (fmul nz_relative a)).
  { change (is_finite 53 1024 (fmul nz_relative a) = true). etransitivity; [exact Fm | ]. assert (E1 : is_finite 53 1024 nz_relative = true) by exact Fr.
    assert (E2 : is_finite 53 1024 a = true) by exact Fa. rewrite E1, E2. reflexivity. }
  assert (Small974 : bpow radix2 974 <= bpow radix2 1000) by (apply bpow_le; lia).
  destruct (next_up_covers (B nz_relative * B a) (fmul nz_relative a) Fm' Vm) as [F1 [C1 M1]].
  { rewrite Vm. lra. }
  set (rel := next_up (fmul nz_relative a)) in *.
  assert (RelB : 0 <= B rel <= bpow radix2 975).
  { split; [rewrite Vm in M1; lra | ].
    destruct (next_up_above (fmul nz_relative a) Fm' ltac:(rewrite Vm; lra)) as [_ En]. fold rel in En. rewrite En.
    apply Rle_trans with (succ radix2 (FLT_exp emin prec) (bpow radix2 974)).
    - apply succ_le; auto with typeclass_instances; [apply B_fmt | rewrite Vm; apply Rnd].
    - rewrite succ_eq_pos by apply bpow_ge_0. rewrite ulp_bpow. change (FLT_exp emin prec (974 + 1)) with 922%Z.
      apply Rle_trans with (bpow radix2 974 + bpow radix2 974).
      + apply Rplus_le_compat_l. apply bpow_le. lia.
      + right. change (bpow radix2 975) with (bpow radix2 (1 + 974)). rewrite bpow_plus. change (bpow radix2 1) with 2. ring. }
  assert (Factor : (0 < nz_factor * n < 2 ^ 52)%Z).
  { unfold nz_factor, nz_max in *. change (2 ^ 52)%Z with 4503599627370496%Z. lia. }
  destruct (subnormal_value _ Factor) as [Fabs Vabs]. set (abs_ := b64_of_bits (nz_factor * n)) in *.
  assert (Vabs' : B abs_ = 4 * IZR n * t74) by (rewrite Vabs; unfold nz_factor; rewrite mult_IZR; ring).
  assert (Nr : 0 <= IZR n <= 1048577) by (unfold nz_max in Hn; split; apply IZR_le; lia).
  assert (AbsB : 0 <= B abs_ <= 1).
  { rewrite Vabs'. split.
    - repeat apply Rmult_le_pos; lra.
    - apply Rle_trans with (4 * 1048577 * t74).
      + apply Rmult_le_compat_r; lra.
      + unfold ld_t74. interval. }
  assert (F975 : F (bpow radix2 976)) by (apply generic_format_bpow; unfold FLT_exp, emin, prec; lia).
  assert (Sum : 0 <= B rel + B abs_ <= bpow radix2 976).
  { split; [lra | ]. apply Rle_trans with (bpow radix2 975 + bpow radix2 975).
    - assert (1 <= bpow radix2 975) by (change 1 with (bpow radix2 0); apply bpow_le; lia). lra.
    - right. change (bpow radix2 976) with (bpow radix2 (1 + 975)). rewrite bpow_plus. change (bpow radix2 1) with 2. ring. }
  assert (Rs : 0 <= rndF (B rel + B abs_) <= bpow radix2 976).
  { split; [apply round_ge_generic | apply round_le_generic]; auto with typeclass_instances; try apply generic_format_0; lra. }
  pose proof (Bplus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE rel abs_ F1 Fabs) as D.
  change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp emin prec) in D.
  change (round_mode mode_NE) with (Znearest ne) in D.
  rewrite Rlt_bool_true in D.
  2: { rewrite Rabs_pos_eq by apply Rs. apply Rle_lt_trans with (1 := proj2 Rs). apply bpow_lt. lia. }
  destruct D as [Va0 [Fa0 _]].
  assert (Va : B (fadd rel abs_) = rndF (B rel + B abs_)) by exact Va0.
  assert (Fa' : finite (fadd rel abs_)) by exact Fa0. clear Va0 Fa0.
  assert (Small976 : bpow radix2 976 <= bpow radix2 1000) by (apply bpow_le; lia).
  destruct (next_up_covers (B rel + B abs_) (fadd rel abs_) Fa' Va) as [F2 [C2 _]].
  { rewrite Va. lra. }
  unfold nz_radius. assert (E : Z.eqb n 1 = false) by (apply Z.eqb_neq; lia). rewrite E. fold abs_ rel.
  split; [exact F2 | ]. rewrite R8 in C1. rewrite Vabs' in C2 at 1. lra.
Qed.

(** From the bound in terms of [p] to one in terms of [p̂]. *)
Lemma radius_bound ph p a n : 0 <= n -> Rabs (ph - p) <= nz_C * u * Rabs p + 2 * n * t74 ->
  Rabs ph <= a -> Rabs (ph - p) <= 8 * u * a + 4 * n * t74.
Proof.
  intros Hn H Ha. destruct nz_constants as [[u0 u1] [_ [_ [_ [_ [K8 [K4 D]]]]]]].
  assert (T : 0 < t74) by apply bpow_gt_0.
  assert (C0 : 0 <= nz_C * u) by (unfold nz_C; lra).
  assert (A0 : 0 <= a) by (pose proof (Rabs_pos ph); lra).
  assert (P : Rabs p <= a + Rabs (ph - p)).
  { replace p with (ph + - (ph - p)) at 1 by ring. apply Rle_trans with (1 := Rabs_triang _ _).
    rewrite Rabs_Ropp. lra. }
  set (e := Rabs (ph - p)) in *.
  assert (Q : e * (1 - nz_C * u) <= nz_C * u * a + 2 * n * t74).
  { assert (nz_C * u * Rabs p <= nz_C * u * (a + e)) by (apply Rmult_le_compat_l; assumption). lra. }
  assert (R : e <= nz_C * u / (1 - nz_C * u) * a + 2 / (1 - nz_C * u) * (n * t74)).
  { apply Rmult_le_reg_r with (1 - nz_C * u); [exact D | ].
    replace ((nz_C * u / (1 - nz_C * u) * a + 2 / (1 - nz_C * u) * (n * t74)) * (1 - nz_C * u))
      with (nz_C * u * a + 2 * n * t74) by (field; lra). exact Q. }
  apply Rle_trans with (1 := R). replace (4 * n * t74) with (4 * (n * t74)) by ring.
  apply Rplus_le_compat; apply Rmult_le_compat_r; try assumption. apply Rmult_le_pos; lra.
Qed.

(** * The validation pass *)

Lemma validate_ok m corr x : forall i largest a,
  validate x i m corr largest = inr a -> Forall elem x -> finite largest -> 0 <= B largest ->
  (forall v, In v x -> finite v -> finite (normalized m corr v) -> B (normalized m corr v) <= 0) ->
  finite a /\ B largest <= B a /\
  forall v, In v x -> finite v -> finite (normalized m corr v) /\ - B (normalized m corr v) <= B a.
Proof.
  induction x as [ | v x IH]; intros i largest a H Hx Fl L0 Neg; cbn [validate] in H.
  - injection H as <-. split; [exact Fl | split; [apply Rle_refl | intros v []]].
  - inversion Hx as [ | ? ? Ev Hx']; subst.
    assert (Neg' : forall w, In w x -> finite w -> finite (normalized m corr w) -> B (normalized m corr w) <= 0)
      by (intros w Hw; apply Neg; right; exact Hw).
    destruct Ev as [Fv | ->].
    + rewrite (eq_neg_finite v Fv) in H. set (p := normalized m corr v) in *.
      destruct (is_finite 53 1024 p) eqn:Fp; cbn [negb] in H; [ | discriminate].
      assert (Pn : B p <= 0) by (apply Neg; [left; reflexivity | exact Fv | exact Fp]).
      assert (Fn : finite (fneg p)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fp).
      assert (Vn : B (fneg p) = - B p) by (unfold fneg, b64_opp; apply B2R_Bopp).
      assert (Larger : finite (nz_larger largest (fneg p)) /\ B largest <= B (nz_larger largest (fneg p))
                       /\ - B p <= B (nz_larger largest (fneg p))).
      { unfold nz_larger. destruct (flt largest (fneg p)) eqn:Lt.
        - apply (flt_true _ _ Fl Fn) in Lt. split; [exact Fn | lra].
        - apply (flt_false _ _ Fl Fn) in Lt. split; [exact Fl | lra]. }
      destruct Larger as [Fg [G1 G2]].
      destruct (IH _ _ _ H Hx' Fg ltac:(lra) Neg') as [Fa [Ga All]].
      split; [exact Fa | split; [lra | ]].
      intros w [<- | Hw] Fw; [split; [exact Fp | fold p; lra] | apply All; assumption].
    + rewrite (proj1 (proj2 (proj2 neg_inf_facts))) in H.
      destruct (IH _ _ _ H Hx' Fl L0 Neg') as [Fa [Ga All]].
      split; [exact Fa | split; [exact Ga | ]].
      intros w [<- | Hw] Fw; [destruct (neg_not_finite Fw) | apply All; assumption].
Qed.

(** [-∞] stays [-∞]: exact zero mass. *)
Lemma normalized_zero_mass m corr : finite m -> finite corr -> normalized m corr lf_neg_inf = lf_neg_inf.
Proof.
  intros Fm Fc. unfold normalized. rewrite neg_inf_is.
  destruct m as [s | s | | s mm e H]; try discriminate Fm;
    destruct corr as [s' | s' | | s' mm' e' H']; try discriminate Fc; reflexivity.
Qed.

(** The maximum's own entry, with no other mass, is exactly [+0]. *)
Lemma normalized_max_zero m : finite m -> normalized m Reduce.zero m = Reduce.zero.
Proof.
  intros Fm. unfold normalized. destruct m as [s | s | | s mm e H]; try discriminate Fm.
  - destruct s; vm_compute; reflexivity.
  - assert (Z : fsub (B754_finite 53 1024 s mm e H) (B754_finite 53 1024 s mm e H) = Reduce.zero).
    { unfold fsub, b64_minus. cbn [Bminus]. rewrite Z.sub_diag. vm_compute. reflexivity. }
    rewrite Z. vm_compute. reflexivity.
Qed.

(** What success guarantees for one entry. *)
Definition entry_ok (x : list f64) (radius v out : f64) : Prop :=
  if is_finite 53 1024 v then
    let p := B v - lse_exact x in
    finite out /\ B out <= 0 /\
    Rabs (B out - p) <= nz_C * u * Rabs p + 2 * IZR (count_finite x) * t74 /\
    Rabs (B out - p) <= B radius
  else out = lf_neg_inf.

Lemma general_success x outputs out total radius : nz_general x outputs = inr (out, total, radius) ->
  nz_hyp x ->
  length x = outputs /\ Forall elem x /\ (1 <= count_finite x <= nz_max)%Z /\
  total = log_sum_exp x /\ finite radius /\ Forall2 (entry_ok x radius) x out /\
  (count_finite x = 1%Z -> radius = Reduce.zero /\
     Forall2 (fun v o => is_finite 53 1024 v = true -> o = Reduce.zero /\ total = v) x out).
Proof.
  intros H Hyp. unfold nz_general in H.
  destruct (Nat.eqb (length x) outputs) eqn:Len; cbn [negb] in H; [apply Nat.eqb_eq in Len | discriminate].
  destruct (scan x 0 lf_neg_inf 0 0) as [e | [[m j] count]] eqn:S; [discriminate | ].
  destruct (scan_facts x m j count S) as [Hx [Cc [Cr [Sh [Fm [Hn Hmax]]]]]].
  change (lse_total (lse_terms x 0 j m lse_start)) with (nz_tail x m j) in H.
  destruct (correction x m j count S Hyp) as [Fc [C0 [Lr [One [eta [e0 [eb Err]]]]]]].
  set (corr := ln1p_entry (nz_tail x m j)) in *. set (L := lse_exact x - B m) in *.
  destruct (validate x 0 m corr Reduce.zero) as [e | a] eqn:V; [discriminate | ].
  injection H as <- <- <-.
  assert (Entry : forall v, In v x -> finite v -> finite (normalized m corr v) ->
    B (normalized m corr v) <= 0 /\
    Rabs (B (normalized m corr v) - (B v - lse_exact x))
      <= nz_C * u * Rabs (B v - lse_exact x) + 2 * IZR count * t74).
  { intros v Iv Fv Fp.
    pose proof (entry_bound m corr v L eta (IZR count) Fm Fc Fv (Hmax v Iv Fv) C0 (proj1 Lr) e0 eb Err Fp) as E.
    cbv zeta in E. replace (B v - B m - L) with (B v - lse_exact x) in E by (unfold L; ring). exact E. }
  assert (Z0 : 0 <= B Reduce.zero) by (rewrite Reduce.zero_val; apply Rle_refl).
  destruct (validate_ok m corr x _ _ _ V Hx Reduce.zero_finite Z0
              (fun v Iv Fv Fp => proj1 (Entry v Iv Fv Fp))) as [Fa [A0 All]].
  rewrite Reduce.zero_val in A0.
  assert (Total : lse_finish m (nz_tail x m j) = log_sum_exp x).
  { rewrite log_sum_exp_general. unfold lse_general. rewrite Sh. reflexivity. }
  assert (Radius : finite (nz_radius count a) /\
                   forall v, In v x -> finite v ->
                     Rabs (B (normalized m corr v) - (B v - lse_exact x)) <= B (nz_radius count a)).
  { destruct (Z.eq_dec count 1) as [C1 | C1].
    - unfold nz_radius. rewrite C1. cbn [Z.eqb Pos.eqb]. split; [exact Reduce.zero_finite | ].
      intros v Iv Fv. destruct (One C1) as [Ec EL].
      (* the only finite entry is the maximum *)
      assert (v = m).
      { assert (Ex : length (finites x) = 1%nat) by (unfold count_finite in Cc; lia).
        assert (Iv' : In v (finites x)) by (apply filter_In; split; assumption).
        assert (Im' : In m (finites x)) by (apply filter_In; split; [apply nth_error_In with j; exact Hn | exact Fm]).
        destruct (finites x) as [ | w [ | w' r]]; try discriminate.
        destruct Iv' as [<- | []]. destruct Im' as [<- | []]. reflexivity. }
      subst v.
      assert (N : normalized m corr m = Reduce.zero) by (rewrite Ec; apply normalized_max_zero; exact Fm).
      rewrite N, Reduce.zero_val. replace (0 - (B m - lse_exact x)) with 0.
      + rewrite Rabs_R0. apply Rle_refl.
      + unfold L in EL. lra.
    - destruct (radius_covers count a ltac:(lia) Fa A0) as [Fr Cov]. split; [exact Fr | ].
      intros v Iv Fv. destruct (All v Iv Fv) as [Fp Pa].
      destruct (Entry v Iv Fv Fp) as [Pn Bd].
      apply Rle_trans with (2 := Cov). apply radius_bound with (p := B v - lse_exact x).
      + apply IZR_le. lia.
      + exact Bd.
      + rewrite Rabs_left1 by exact Pn. exact Pa. }
  destruct Radius as [Fr Rb].
  split; [exact Len | split; [exact Hx | split; [rewrite <- Cc; exact Cr | split; [exact Total | split; [exact Fr | split]]]]].
  - assert (G : forall l, incl l x -> Forall2 (entry_ok x (nz_radius count a)) l (map (normalized m corr) l)).
    { induction l as [ | v l IH]; intros I; cbn [map]; constructor.
      2: { apply IH. intros w Hw. apply I. right. exact Hw. }
      assert (Iv : In v x) by (apply I; left; reflexivity).
      unfold entry_ok. destruct (is_finite 53 1024 v) eqn:Fv.
      - destruct (All v Iv Fv) as [Fp _]. destruct (Entry v Iv Fv Fp) as [Pn Bd].
        cbv zeta. rewrite <- Cc. split; [exact Fp | split; [exact Pn | split; [exact Bd | apply Rb; assumption]]].
      - rewrite Forall_forall in Hx. destruct (Hx v Iv) as [Fv' | ->].
        + assert (is_finite 53 1024 v = true) by exact Fv'. congruence.
        + apply normalized_zero_mass; assumption. }
    apply G, incl_refl.
  - intros C1. rewrite <- Cc in C1. split.
    + unfold nz_radius. rewrite C1. reflexivity.
    + assert (G : forall l, incl l x -> Forall2 (fun v o => is_finite 53 1024 v = true ->
                  o = Reduce.zero /\ lse_finish m (nz_tail x m j) = v) l (map (normalized m corr) l)).
      { induction l as [ | v l IH]; intros I; cbn [map]; constructor.
        2: { apply IH. intros w Hw. apply I. right. exact Hw. }
        intros Fv. assert (Iv : In v x) by (apply I; left; reflexivity).
        (* the only finite entry is the maximum *)
        assert (Ex : length (finites x) = 1%nat) by (unfold count_finite in Cc; lia).
        assert (E : finites x = [m]).
        { assert (Im' : In m (finites x)) by (apply filter_In; split; [apply nth_error_In with j; exact Hn | exact Fm]).
          destruct (finites x) as [ | w [ | w' r]]; try discriminate. destruct Im' as [<- | []]. reflexivity. }
        assert (Q : v = m).
        { assert (Iv' : In v (finites x)) by (apply filter_In; split; assumption).
          rewrite E in Iv'. destruct Iv' as [Q | []]. symmetry. exact Q. }
        subst v. destruct (One C1) as [Ec _]. split.
        - rewrite Ec. apply normalized_max_zero. exact Fm.
        - rewrite Total. apply log_sum_exp_single; assumption. }
      apply G, incl_refl.
Qed.

(** An unrepresentable entry is a finite one whose normalized value is not
    finite, and the first such: it is never turned into zero mass. *)
Lemma validate_error m corr x : forall i largest k,
  validate x i m corr largest = inl k ->
  exists pre v post, x = pre ++ v :: post /\ k = NotRepresentable (i + length pre) /\
    lf_eq v lf_neg_inf = false /\ is_finite 53 1024 (normalized m corr v) = false /\
    Forall (fun w => lf_eq w lf_neg_inf = true \/ is_finite 53 1024 (normalized m corr w) = true) pre.
Proof.
  induction x as [ | v x IH]; intros i largest k H; cbn [validate] in H; [discriminate | ].
  destruct (lf_eq v lf_neg_inf) eqn:Ne.
  - destruct (IH _ _ _ H) as [pre [w [post [E [K [A [C D]]]]]]].
    exists (v :: pre), w, post. cbn [app length]. rewrite E.
    replace (i + Datatypes.S (length pre))%nat with (Datatypes.S i + length pre)%nat by lia.
    repeat split; try assumption. constructor; [left; exact Ne | exact D].
  - destruct (is_finite 53 1024 (normalized m corr v)) eqn:Fp; cbn [negb] in H.
    + destruct (IH _ _ _ H) as [pre [w [post [E [K [A [C D]]]]]]].
      exists (v :: pre), w, post. cbn [app length]. rewrite E.
      replace (i + Datatypes.S (length pre))%nat with (Datatypes.S i + length pre)%nat by lia.
      repeat split; try assumption. constructor; [right; exact Fp | exact D].
    + injection H as <-. exists [], v, x. cbn [app length]. rewrite Nat.add_0_r.
      repeat split; try assumption. constructor.
Qed.

Theorem normalize_unrepresentable x outputs i : nz_general x outputs = inl (NotRepresentable i) ->
  exists m j v, shift x = inr (m, j) /\ nth_error x i = Some v /\ finite v /\
    is_finite 53 1024 (normalized m (ln1p_entry (nz_tail x m j)) v) = false.
Proof.
  intros H. unfold nz_general in H.
  destruct (Nat.eqb (length x) outputs); cbn [negb] in H; [ | discriminate].
  destruct (scan x 0 lf_neg_inf 0 0) as [e | [[m j] count]] eqn:S.
  { injection H as ->. exfalso. clear -S. revert S.
    generalize 0%nat at 1. generalize lf_neg_inf. generalize 0%nat. generalize 0%Z.
    induction x as [ | w x IH]; intros c j m k S; cbn [scan] in S.
    - destruct (Z.eqb c 0); discriminate.
    - destruct (lf_eq w lf_neg_inf); [eapply IH; exact S | ].
      destruct (negb (is_finite 53 1024 w)); [discriminate | ].
      destruct (Z.ltb nz_max (c + 1)); [discriminate | ].
      destruct (flt m w); eapply IH; exact S. }
  destruct (scan_facts x m j count S) as [Hx [_ [_ [Sh _]]]].
  change (lse_total (lse_terms x 0 j m lse_start)) with (nz_tail x m j) in H.
  destruct (validate x 0 m (ln1p_entry (nz_tail x m j)) Reduce.zero) as [e | a] eqn:V; [ | discriminate].
  injection H as ->.
  destruct (validate_error _ _ _ _ _ _ V) as [pre [v [post [E [K [A [C _]]]]]]].
  injection K as K. cbn [Nat.add] in K.
  exists m, j, v. split; [exact Sh | ].
  assert (Hn : nth_error x i = Some v).
  { rewrite E, K, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  split; [exact Hn | split; [ | exact C]].
  rewrite Forall_forall in Hx. destruct (Hx v (nth_error_In _ _ Hn)) as [Fv | ->]; [exact Fv | ].
  rewrite (proj1 (proj2 (proj2 neg_inf_facts))) in A. discriminate.
Qed.

(** * The shortcuts return the general path's bits *)

Lemma sub_is_add_neg x y : finite x -> finite y -> fsub x y = fadd x (fneg y).
Proof.
  intros Fx Fy. unfold fsub, fadd, fneg, b64_minus, b64_plus, b64_opp.
  destruct x as [sx | sx | | sx mx ex Hx]; try discriminate Fx;
    destruct y as [sy | sy | | sy my ey Hy]; try discriminate Fy; cbn [Bminus Bplus Bopp];
    try reflexivity.
  unfold Zminus. rewrite <- cond_Zopp_negb. reflexivity.
Qed.

Lemma singleton_is_general v : finite v -> nz_general [v] 1 = inr ([Reduce.zero], v, Reduce.zero).
Proof.
  intros Fv. unfold nz_general. cbn [length Nat.eqb negb scan].
  rewrite (eq_neg_finite v Fv). assert (E : is_finite 53 1024 v = true) by exact Fv. rewrite E. cbn [negb].
  change (Z.ltb nz_max (0 + 1)) with false. cbv iota.
  rewrite (flt_from_neg v Fv). cbn [Z.add Z.eqb lse_terms Nat.eqb orb].
  assert (Z : lse_total lse_start = Reduce.zero) by apply total_start. rewrite Z.
  assert (C : ln1p_entry Reduce.zero = Reduce.zero) by (vm_compute; reflexivity). rewrite C.
  pose proof (normalized_max_zero v Fv) as N.
  cbn [validate map]. rewrite (eq_neg_finite v Fv), N.
  change (is_finite 53 1024 Reduce.zero) with true. cbn [negb].
  unfold lse_finish. rewrite zero_is_zero. reflexivity.
Qed.

(** Every zero has the same successor, so the product's sign of zero does not
    reach the radius. *)
Lemma next_up_zero s s' : next_up (B754_zero 53 1024 s) = next_up (B754_zero 53 1024 s').
Proof. reflexivity. Qed.

Lemma relative_zero s : exists s', fmul nz_relative (B754_zero 53 1024 s) = B754_zero 53 1024 s'.
Proof.
  assert (R : finite nz_relative)
    by exact (bits_finite 4382002437431492608 false 4503599627370496 (-102) eq_refl).
  destruct nz_relative as [sr | sr | sr pl H | sr mr er H]; try discriminate R;
    eexists; reflexivity.
Qed.

(** Which zero the radius is given does not matter. *)
Lemma radius_same n a b : finite a -> finite b -> B a = B b -> nz_radius n a = nz_radius n b.
Proof.
  intros Fa Fb E. unfold nz_radius. destruct (Z.eqb n 1); [reflexivity | ].
  f_equal. f_equal.
  destruct (Req_dec (B a) 0) as [Z | Nz].
  - assert (Zb : B b = 0) by lra.
    destruct a as [s | s | | s mm e H]; try discriminate Fa.
    2: { exfalso. cbn [B2R] in Z. apply eq_0_F2R in Z. destruct s; discriminate Z. }
    destruct b as [s' | s' | | s' mm' e' H']; try discriminate Fb.
    2: { exfalso. cbn [B2R] in Zb. apply eq_0_F2R in Zb. destruct s'; discriminate Zb. }
    destruct (relative_zero s) as [r Er]. destruct (relative_zero s') as [r' Er'].
    rewrite Er, Er'. apply next_up_zero.
  - f_equal. f_equal. apply B2R_inj; try assumption.
    + destruct a as [s | s | | s mm e H]; try discriminate Fa; [exfalso; apply Nz; reflexivity | reflexivity].
    + destruct b as [s | s | | s mm e H]; try discriminate Fb; [exfalso; apply Nz; rewrite E; reflexivity | reflexivity].
Qed.

(** Two finite entries: [nz_pair] is the general path, bit for bit. *)
Theorem pair_matches_general a b : finite a -> finite b -> nz_hyp [a; b] ->
  nz_pair a b = nz_general [a; b] 2.
Proof.
  intros Fa Fb Hyp.
  set (hi := flt a b). set (m := if hi then b else a). set (low_in := if hi then a else b).
  set (j := if hi then 1%nat else 0%nat).
  assert (Fm : finite m) by (unfold m; destruct hi; assumption).
  assert (Fl : finite low_in) by (unfold low_in; destruct hi; assumption).
  assert (Ea : is_finite 53 1024 a = true) by exact Fa.
  assert (Eb : is_finite 53 1024 b = true) by exact Fb.
  assert (S : scan [a; b] 0 lf_neg_inf 0 0 = inr (m, j, 2%Z)).
  { cbn [scan]. rewrite (eq_neg_finite a Fa), (eq_neg_finite b Fb), Ea, Eb. cbn [negb].
    change (Z.ltb nz_max (0 + 1)) with false. cbv iota. rewrite (flt_from_neg a Fa).
    change (Z.ltb nz_max (0 + 1 + 1)) with false. cbv iota.
    unfold m, j, hi. destruct (flt a b); reflexivity. }
  destruct (two_sum64 low_in (fneg m)) as [dh dl] eqn:TS.
  assert (Tail : nz_tail [a; b] m j = lse_total (lse_add lse_start (exp_entry dh) dl)).
  { unfold nz_tail, m, j, low_in in *. destruct hi; cbn [lse_terms Nat.eqb orb].
    - rewrite (eq_neg_finite a Fa), TS. reflexivity.
    - rewrite (eq_neg_finite b Fb), TS. reflexivity. }
  destruct (correction [a; b] m j 2 S Hyp) as [Fc [C0 [Lr [_ [eta [e0 [eb Err]]]]]]].
  rewrite Tail in Fc, C0, Err.
  set (tl := lse_total (lse_add lse_start (exp_entry dh) dl)) in *. set (corr := ln1p_entry tl) in *.
  assert (Dh : dh = fsub low_in m).
  { rewrite (sub_is_add_neg low_in m Fl Fm). change (fadd low_in (fneg m)) with (fst (two_sum64 low_in (fneg m))).
    rewrite TS. reflexivity. }
  assert (Sub : fsub m m = Reduce.zero).
  { clear -Fm. destruct m as [s | s | | s mm e H]; try discriminate Fm.
    - destruct s; vm_compute; reflexivity.
    - unfold fsub, b64_minus. cbn [Bminus]. rewrite Z.sub_diag. vm_compute. reflexivity. }
  assert (Nhi : normalized m corr m = fsub Reduce.zero corr) by (unfold normalized; rewrite Sub; reflexivity).
  assert (Nlo : normalized m corr low_in = fsub dh corr) by (unfold normalized; rewrite <- Dh; reflexivity).
  (* the maximum's entry is always finite *)
  assert (Lm : B low_in <= B m).
  { unfold low_in, m, hi. destruct (flt a b) eqn:E.
    - apply (flt_true _ _ Fa Fb) in E. lra.
    - apply (flt_false _ _ Fa Fb) in E. exact E. }
  assert (Big : Rabs (B corr) <= 100).
  { assert (eta <= 1).
    { assert (eta <= (1 + u) * eta).
      { rewrite <- (Rmult_1_l eta) at 1. apply Rmult_le_compat_r; [exact e0 | ].
        destruct nz_constants as [[u0 _] _]. lra. }
      assert ((2 * 2 - 1) * t74 <= 1) by (unfold ld_t74; interval). lra. }
    destruct nz_constants as [[u0 u1] [_ [_ [r0 [Rel _]]]]].
    assert (R1 : ls_rel <= 1).
    { assert (ls_rel <= (1 + u) * ls_rel) by (rewrite <- (Rmult_1_l ls_rel) at 1; apply Rmult_le_compat_r; lra). lra. }
    assert (ls_rel * (lse_exact [a; b] - B m) <= 1 * 20) by (apply Rmult_le_compat; lra).
    rewrite Rabs_pos_eq by exact C0. apply Rabs_le_inv in Err. lra. }
  destruct (add_finite Reduce.zero (fneg corr) Reduce.zero_finite) as [Fz _].
  { unfold fneg, b64_opp. rewrite is_finite_Bopp. exact Fc. }
  { unfold fneg, b64_opp. rewrite B2R_Bopp, Rabs_Ropp. exact Big. }
  assert (Fhi : finite (fsub Reduce.zero corr)) by (rewrite (sub_is_add_neg _ _ Reduce.zero_finite Fc); exact Fz).
  assert (Ehi : is_finite 53 1024 (fsub Reduce.zero corr) = true) by exact Fhi.
  assert (Pair : nz_pair a b =
    if negb (is_finite 53 1024 (fsub dh corr)) then inl (NotRepresentable (if hi then 0%nat else 1%nat))
    else inr (if hi then [fsub dh corr; fsub Reduce.zero corr] else [fsub Reduce.zero corr; fsub dh corr],
              lse_finish m tl, nz_radius 2 (fneg (fsub dh corr)))).
  { unfold nz_pair. cbv zeta.
    change (two_sum64 (if flt a b then a else b) (fneg (if flt a b then b else a)))
      with (two_sum64 low_in (fneg m)).
    rewrite TS. reflexivity. }
  rewrite Pair. clear Pair.
  unfold nz_general. cbn [length Nat.eqb negb]. rewrite S.
  change (lse_total (lse_terms [a; b] 0 j m lse_start)) with (nz_tail [a; b] m j). rewrite Tail. fold tl corr.
  assert (Va : normalized m corr a = if hi then fsub dh corr else fsub Reduce.zero corr).
  { unfold m, low_in in *. destruct hi; assumption. }
  assert (Vb : normalized m corr b = if hi then fsub Reduce.zero corr else fsub dh corr).
  { unfold m, low_in in *. destruct hi; assumption. }
  cbn [validate map]. rewrite (eq_neg_finite a Fa), (eq_neg_finite b Fb), Va, Vb.
  destruct (is_finite 53 1024 (fsub dh corr)) eqn:Flow; cbn [negb].
  2: { destruct hi; [rewrite Flow; reflexivity | rewrite Ehi; cbn [negb]; rewrite Flow; reflexivity]. }
  (* both entries are finite: the larger magnitude is the lower entry's *)
  assert (Neg : B (fsub dh corr) <= B (fsub Reduce.zero corr) <= 0).
  { destruct (Reduce.fsub_inv _ _ Flow) as [Fdh [_ El]].
    destruct (Reduce.fsub_inv _ _ Fhi) as [_ [_ Eh]].
    assert (Dn : B dh <= 0).
    { rewrite Dh in Fdh |- *. destruct (Reduce.fsub_inv _ _ Fdh) as [_ [_ Ed]]. rewrite Ed.
      apply round_le_generic; auto with typeclass_instances; [apply generic_format_0 | lra]. }
    rewrite El, Eh, Reduce.zero_val. split.
    - apply round_le; auto with typeclass_instances. lra.
    - apply round_le_generic; auto with typeclass_instances; [apply generic_format_0 | lra]. }
  assert (Fnl : finite (fneg (fsub dh corr))) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Flow).
  assert (Fnh : finite (fneg (fsub Reduce.zero corr))) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fhi).
  assert (Vnl : B (fneg (fsub dh corr)) = - B (fsub dh corr)) by (unfold fneg, b64_opp; apply B2R_Bopp).
  assert (Vnh : B (fneg (fsub Reduce.zero corr)) = - B (fsub Reduce.zero corr)) by (unfold fneg, b64_opp; apply B2R_Bopp).
  assert (Largest : forall x y,
    (x = fneg (fsub dh corr) /\ y = fneg (fsub Reduce.zero corr)) \/
    (x = fneg (fsub Reduce.zero corr) /\ y = fneg (fsub dh corr)) ->
    let g := nz_larger (nz_larger Reduce.zero x) y in
    finite g /\ B g = B (fneg (fsub dh corr))).
  { assert (Step : forall p q, finite p -> finite q ->
      finite (nz_larger p q) /\ B (nz_larger p q) = Rmax (B p) (B q)).
    { intros p q Fp Fq. unfold nz_larger. destruct (flt p q) eqn:E.
      - apply (flt_true _ _ Fp Fq) in E. split; [exact Fq | rewrite Rmax_right; lra].
      - apply (flt_false _ _ Fp Fq) in E. split; [exact Fp | rewrite Rmax_left; lra]. }
    intros x y H g.
    assert (Fx : finite x /\ finite y) by (destruct H as [[-> ->] | [-> ->]]; split; assumption).
    destruct Fx as [Fx Fy]. destruct (Step Reduce.zero x Reduce.zero_finite Fx) as [F1 V1].
    destruct (Step _ y F1 Fy) as [F2 V2]. split; [exact F2 | ]. unfold g. rewrite V2, V1, Reduce.zero_val.
    destruct H as [[-> ->] | [-> ->]]; rewrite Vnl, Vnh.
    - rewrite (Rmax_right 0) by lra. apply Rmax_left. lra.
    - rewrite (Rmax_right 0) by lra. apply Rmax_right. lra. }
  destruct hi.
  - rewrite Flow, Ehi. cbn [negb].
    destruct (Largest _ _ (or_introl (conj eq_refl eq_refl))) as [Fg Vg].
    rewrite (radius_same 2 _ _ Fg Fnl Vg). reflexivity.
  - rewrite Ehi. cbn [negb]. rewrite Flow. cbn [negb].
    destruct (Largest _ _ (or_intror (conj eq_refl eq_refl))) as [Fg Vg].
    rewrite (radius_same 2 _ _ Fg Fnl Vg). reflexivity.
Qed.

(** Both shortcuts are the general path. *)
Theorem normalize_is_general x outputs : nz_hyp x -> normalize x outputs = nz_general x outputs.
Proof.
  intros Hyp. unfold normalize. destruct x as [ | a [ | b [ | c r]]]; try reflexivity;
    destruct outputs as [ | [ | [ | n]]]; try reflexivity.
  - destruct (is_finite 53 1024 a) eqn:Fa; [symmetry; apply singleton_is_general; exact Fa | reflexivity].
  - destruct (is_finite 53 1024 a) eqn:Fa; [ | reflexivity].
    destruct (is_finite 53 1024 b) eqn:Fb; cbn [andb]; [ | reflexivity].
    apply pair_matches_general; assumption.
Qed.

(** * The contract *)

(** Every success: the entries within the document's bound and within the
    returned radius, nonpositive, zero mass kept exactly, and the log total
    [log_sum_exp]'s bit for bit. [count_finite x] is the document's [n]. *)
Theorem normalize_bounded x outputs out total radius : nz_hyp x ->
  normalize x outputs = inr (out, total, radius) ->
  length x = outputs /\ Forall elem x /\ (1 <= count_finite x <= nz_max)%Z /\
  total = log_sum_exp x /\ finite radius /\ Forall2 (entry_ok x radius) x out /\
  (count_finite x = 1%Z -> radius = Reduce.zero /\
     Forall2 (fun v o => is_finite 53 1024 v = true -> o = Reduce.zero /\ total = v) x out).
Proof.
  intros Hyp H. rewrite (normalize_is_general x outputs Hyp) in H.
  apply general_success; assumption.
Qed.

(** A single finite entry: positive zero, its own bits as the total, radius 0. *)
Theorem normalize_singleton v : finite v ->
  normalize [v] 1 = inr ([Reduce.zero], v, Reduce.zero).
Proof. intros Fv. unfold normalize. assert (E : is_finite 53 1024 v = true) by exact Fv. rewrite E. reflexivity. Qed.

(** * The pair normalization refuses the same pairs *)

Definition same_error (e : norm_error) : nz_error :=
  match e with
  | InvalidWeight i => Invalid i
  | ZeroMass => NoMass
  | Unrepresentable i => NotRepresentable i
  end.

Theorem pair_refusals_agree a b : nz_hyp [a; b] ->
  match snd (and_normalize a b) with
  | inl e => normalize [a; b] 2 = inl (same_error e)
  | inr _ => exists r, normalize [a; b] 2 = inr r
  end.
Proof.
  intros Hyp. destruct neg_inf_facts as [Nn [Np [Nq Nl]]].
  assert (Bad : forall v, ~ elem v -> invalid v).
  { intros v H. destruct (classify v) as [E | E]; [contradiction | exact E]. }
  assert (Bad' : forall v, invalid v -> is_nan 53 1024 v = true \/ v = ld_inf).
  { intros v [E1 E2]. destruct (is_nan 53 1024 v) eqn:N; [left; reflexivity | right].
    destruct (inf_cases v N) as [H | [H | H]].
    - assert (is_finite 53 1024 v = true) by exact H. congruence.
    - rewrite pos_inf_is. exact H.
    - rewrite H, <- neg_inf_is, Nq in E1. discriminate. }
  destruct (classify a) as [Ea | Ia].
  2: { rewrite (and_normalize_invalid_first a b (Bad' a Ia)). cbn [same_error].
       apply (normalize_invalid [] a [b] (Forall_nil _) Ia). unfold nz_max. cbn. lia. }
  destruct (classify b) as [Eb | Ib].
  2: { rewrite (and_normalize_invalid_second a b Ea (Bad' b Ib)). cbn [same_error].
       assert (C : (count_finite [a] <= nz_max)%Z).
       { unfold count_finite, nz_max. rewrite finites_cons. destruct (is_finite 53 1024 a); cbn; lia. }
       apply (normalize_invalid [a] b [] (Forall_cons _ Ea (Forall_nil _)) Ib C). }
  destruct Ea as [Fa | ->]; destruct Eb as [Fb | ->].
  - pose proof (and_normalize_finite a b Fa Fb) as AN. cbv zeta in AN.
    assert (Far : exp_far (fst (two_sum64 (if flt a b then a else b) (fneg (if flt a b then b else a))))).
    { apply Hyp.
      - destruct (flt a b); cbn; auto.
      - destruct (flt a b); cbn; auto.
      - destruct (flt a b); assumption.
      - destruct (flt a b); assumption.
      - intros w Hw Fw. destruct (flt a b) eqn:E.
        + apply (flt_true _ _ Fa Fb) in E. destruct Hw as [<- | [<- | []]]; lra.
        + apply (flt_false _ _ Fa Fb) in E. destruct Hw as [<- | [<- | []]]; lra. }
    specialize (AN Far).
    assert (Short : normalize [a; b] 2 = nz_pair a b).
    { unfold normalize. assert (Ea : is_finite 53 1024 a = true) by exact Fa.
      assert (Eb : is_finite 53 1024 b = true) by exact Fb. rewrite Ea, Eb. reflexivity. }
    rewrite Short. clear Short. unfold nz_pair.
    set (low := if flt a b then a else b) in *. set (top := if flt a b then b else a) in *.
    destruct (two_sum64 low (fneg top)) as [dh dl] eqn:TS. cbn [fst] in AN.
    destruct AN as [[Inf R] | [Fd [R _]]]; rewrite R.
    + cbn [same_error].
      assert (E0 : dh = lf_neg_inf).
      { change dh with (fst (dh, dl)). rewrite <- TS. exact Inf. }
      rewrite E0.
      assert (C : forall c, finite c -> is_finite 53 1024 (fsub lf_neg_inf c) = false).
      { intros c Fc. rewrite neg_inf_is. destruct c as [s | s | | s mm e H]; try discriminate Fc; reflexivity. }
      assert (Fc : finite (ln1p_entry (lse_total (lse_add lse_start (exp_entry lf_neg_inf) dl)))).
      { assert (E : exp_entry lf_neg_inf = c_zero) by (vm_compute; reflexivity). rewrite E.
        unfold lse_add. assert (Z : lf_eq c_zero c_zero = true) by (vm_compute; reflexivity). rewrite Z.
        rewrite total_start. assert (Q : ln1p_entry Reduce.zero = Reduce.zero) by (vm_compute; reflexivity).
        rewrite Q. exact Reduce.zero_finite. }
      rewrite (C _ Fc). reflexivity.
    + (* a finite gap: the lower entry stays finite *)
      assert (Fdh : finite dh).
      { change dh with (fst (dh, dl)). rewrite <- TS. exact Fd. }
      assert (Ft : finite top) by (unfold top; destruct (flt a b); assumption).
      assert (Fl : finite low) by (unfold low; destruct (flt a b); assumption).
      assert (S : scan [a; b] 0 lf_neg_inf 0 0 = inr (top, if flt a b then 1%nat else 0%nat, 2%Z)).
      { assert (Ea : is_finite 53 1024 a = true) by exact Fa.
        assert (Eb : is_finite 53 1024 b = true) by exact Fb.
        cbn [scan]. rewrite (eq_neg_finite a Fa), (eq_neg_finite b Fb), Ea, Eb. cbn [negb].
        change (Z.ltb nz_max (0 + 1)) with false. cbv iota. rewrite (flt_from_neg a Fa).
        change (Z.ltb nz_max (0 + 1 + 1)) with false. cbv iota. unfold top. destruct (flt a b); reflexivity. }
      destruct (correction _ _ _ _ S Hyp) as [Fc [C0 [Lr [_ [eta [e0 [eb Err]]]]]]].
      assert (Tail : nz_tail [a; b] top (if flt a b then 1%nat else 0%nat)
                     = lse_total (lse_add lse_start (exp_entry dh) dl)).
      { unfold nz_tail, low, top in *. destruct (flt a b); cbn [lse_terms Nat.eqb orb].
        - rewrite (eq_neg_finite a Fa), TS. reflexivity.
        - rewrite (eq_neg_finite b Fb), TS. reflexivity. }
      rewrite Tail in Fc, C0, Err.
      set (corr := ln1p_entry (lse_total (lse_add lse_start (exp_entry dh) dl))) in *.
      assert (Big : Rabs (B corr) <= 100).
      { assert (eta <= 1).
        { assert (eta <= (1 + u) * eta).
          { rewrite <- (Rmult_1_l eta) at 1. apply Rmult_le_compat_r; [exact e0 | ].
            destruct nz_constants as [[u0 _] _]. lra. }
          assert ((2 * 2 - 1) * t74 <= 1) by (unfold ld_t74; interval). lra. }
        destruct nz_constants as [[u0 u1] [_ [_ [r0 [Rel _]]]]].
        assert (R1 : ls_rel <= 1).
        { assert (ls_rel <= (1 + u) * ls_rel) by (rewrite <- (Rmult_1_l ls_rel) at 1; apply Rmult_le_compat_r; lra). lra. }
        assert (ls_rel * (lse_exact [a; b] - B top) <= 1 * 20) by (apply Rmult_le_compat; lra).
        rewrite Rabs_pos_eq by exact C0. apply Rabs_le_inv in Err. lra. }
      assert (Fnc : finite (fneg corr)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fc).
      destruct (add_finite dh (fneg corr) Fdh Fnc) as [Fs _].
      { unfold fneg, b64_opp. rewrite B2R_Bopp, Rabs_Ropp. exact Big. }
      rewrite <- (sub_is_add_neg dh corr Fdh Fc) in Fs.
      assert (E : is_finite 53 1024 (fsub dh corr) = true) by exact Fs. rewrite E. cbn [negb].
      eexists. reflexivity.
  - destruct (and_normalize_zero_subtrahend a Fa) as [R _]. rewrite R.
    rewrite (normalize_is_general [a; lf_neg_inf] 2 Hyp).
    assert (Ea : is_finite 53 1024 a = true) by exact Fa.
    unfold nz_general. cbn [length Nat.eqb negb scan]. rewrite (eq_neg_finite a Fa), Nq, Ea. cbn [negb].
    change (Z.ltb nz_max (0 + 1)) with false. cbv iota. rewrite (flt_from_neg a Fa). cbn [Z.add Z.eqb].
    cbn [lse_terms Nat.eqb orb]. rewrite Nq.
    change (lse_total lse_start) with (lse_total lse_start). rewrite total_start.
    assert (C : ln1p_entry Reduce.zero = Reduce.zero) by (vm_compute; reflexivity). rewrite C.
    pose proof (normalized_max_zero a Fa) as N.
    cbn [validate]. rewrite (eq_neg_finite a Fa), Nq, N.
    change (is_finite 53 1024 Reduce.zero) with true. cbn [negb]. eexists. reflexivity.
  - destruct (and_normalize_zero_subtrahend b Fb) as [_ R]. rewrite R.
    rewrite (normalize_is_general [lf_neg_inf; b] 2 Hyp).
    assert (Eb : is_finite 53 1024 b = true) by exact Fb.
    unfold nz_general. cbn [length Nat.eqb negb scan]. rewrite Nq, (eq_neg_finite b Fb), Eb. cbn [negb].
    change (Z.ltb nz_max (0 + 1)) with false. cbv iota. rewrite (flt_from_neg b Fb). cbn [Z.add Z.eqb].
    cbn [lse_terms Nat.eqb orb]. rewrite Nq. rewrite total_start.
    assert (C : ln1p_entry Reduce.zero = Reduce.zero) by (vm_compute; reflexivity). rewrite C.
    pose proof (normalized_max_zero b Fb) as N.
    cbn [validate]. rewrite Nq, (eq_neg_finite b Fb), N.
    change (is_finite 53 1024 Reduce.zero) with true. cbn [negb]. eexists. reflexivity.
  - rewrite and_normalize_zero_mass. cbn [same_error].
    apply (normalize_zero_mass [lf_neg_inf; lf_neg_inf]). repeat constructor.
Qed.
