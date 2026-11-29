(** [log_sum_exp] and [log_sum_exp_and_normalize]
    (crates/morphiq-numerics/src/log_space/mod.rs), transcribed on binary64
    over the proved public entries, with their special values and the error
    bound of docs/log_space.md §4. Correct rounding of [exp] at the arguments
    that occur rests on its published mantissa distances, taken as
    hypotheses. *)

From Coq Require Import ZArith Reals Lia Lra Psatz Bool List.
From Flocq Require Import Core Relative IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add IEEE64Eft Encodings.
From Binary64 Require Reduce.
Require Import Exp2 ExpAccurate ExpFast ExpEntry LnEntry LogDiffExp.
Import ListNotations.

Open Scope R_scope.

Notation u := Reduce.u.
Notation F := fmtF.
Notation t74 := ld_t74.
Notation t75 := ld_t75.

(** * The transcription *)

(** [shift]: [inl] where §1 decides the result, else the maximum and its first
    index. *)
Fixpoint shift_from (x : list f64) (i : nat) (pinf : bool) (m : f64) (j : option nat)
  : f64 + (f64 * nat) :=
  match x with
  | [] => if pinf then inl ld_inf else
          match j with None => inl lf_neg_inf | Some j => inr (m, j) end
  | v :: r =>
      if is_nan 53 1024 v then inl v else
      if lf_eq v ld_inf then shift_from r (S i) true m j else
      if flt m v then shift_from r (S i) pinf v (Some i) else shift_from r (S i) pinf m j
  end.
Definition shift (x : list f64) := shift_from x 0 false lf_neg_inf None.

(** [Sum2Stream::add]. *)
Definition lse_add (st : f64 * f64) (eh dl : f64) : f64 * f64 :=
  if lf_eq eh c_zero then st else Reduce.sum2_step (Reduce.sum2_step st eh) (fmul eh dl).
Definition lse_total (st : f64 * f64) : f64 := fadd (fst st) (snd st).
Definition lse_start : f64 * f64 := (Reduce.zero, Reduce.zero).

(** [scalar_terms]. *)
Fixpoint lse_terms (x : list f64) (i j : nat) (m : f64) (st : f64 * f64) : f64 * f64 :=
  match x with
  | [] => st
  | v :: r =>
      lse_terms r (S i) j m
        (if Nat.eqb i j || lf_eq v lf_neg_inf then st
         else let '(dh, dl) := two_sum64 v (fneg m) in lse_add st (exp_entry dh) dl)
  end.

Definition lse_finish (m t : f64) : f64 :=
  if lf_eq t c_zero then m else fadd m (ln1p_entry t).

Definition lse_general (x : list f64) : f64 :=
  match shift x with
  | inl y => y
  | inr (m, j) => lse_finish m (lse_total (lse_terms x 0 j m lse_start))
  end.

Definition pair_sum (a b : f64) : f64 :=
  if is_nan 53 1024 a then a else
  if is_nan 53 1024 b then b else
  if lf_eq a ld_inf || lf_eq b ld_inf then ld_inf else
  let '(m, v) := if flt a b then (b, a) else (a, b) in
  if lf_eq v lf_neg_inf then m else
  let '(dh, dl) := two_sum64 v (fneg m) in
  lse_finish m (lse_total (lse_add lse_start (exp_entry dh) dl)).

Definition log_sum_exp (x : list f64) : f64 :=
  match x with [a; b] => pair_sum a b | _ => lse_general x end.

(** * Comparisons with the infinities *)

Definition elem (v : f64) : Prop := finite v \/ v = lf_neg_inf.

Lemma inf_cases v : is_nan 53 1024 v = false -> finite v \/ v = ld_pos \/ v = ld_neg.
Proof. destruct v as [s | s | s p H | s m e H]; intros N; try discriminate; auto. destruct s; auto. Qed.

Lemma neg_inf_is : lf_neg_inf = ld_neg.
Proof. vm_compute. reflexivity. Qed.
Lemma pos_inf_is : ld_inf = ld_pos.
Proof. vm_compute. reflexivity. Qed.

Lemma eq_pos_finite v : finite v -> lf_eq v ld_inf = false.
Proof. rewrite pos_inf_is. destruct v as [s | s | | s m e H]; try discriminate; intros _; destruct s; reflexivity. Qed.
Lemma eq_neg_finite v : finite v -> lf_eq v lf_neg_inf = false.
Proof. rewrite neg_inf_is. destruct v as [s | s | | s m e H]; try discriminate; intros _; destruct s; reflexivity. Qed.
Lemma flt_from_neg v : finite v -> flt lf_neg_inf v = true.
Proof. rewrite neg_inf_is. destruct v as [s | s | | s m e H]; try discriminate; intros _; destruct s; reflexivity. Qed.
Lemma flt_to_neg v : is_nan 53 1024 v = false -> flt v lf_neg_inf = false.
Proof. rewrite neg_inf_is. destruct v as [s | s | s p H | s m e H]; intros N; try discriminate; destruct s; reflexivity. Qed.

Lemma neg_inf_facts :
  is_nan 53 1024 lf_neg_inf = false /\ lf_eq lf_neg_inf ld_inf = false /\
  lf_eq lf_neg_inf lf_neg_inf = true /\ flt lf_neg_inf lf_neg_inf = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

Lemma pos_inf_facts : is_nan 53 1024 ld_inf = false /\ lf_eq ld_inf ld_inf = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma eq_pos_only v : lf_eq v ld_inf = true -> v = ld_inf.
Proof.
  rewrite pos_inf_is. destruct v as [s | s | s p H | s m e H]; destruct s; intros E; try discriminate E; reflexivity.
Qed.
Lemma eq_neg_only v : lf_eq v lf_neg_inf = true -> v = lf_neg_inf.
Proof.
  rewrite neg_inf_is. destruct v as [s | s | s p H | s m e H]; destruct s; intros E; try discriminate E; reflexivity.
Qed.

Lemma total_start : lse_total lse_start = Reduce.zero.
Proof. vm_compute. reflexivity. Qed.
Lemma zero_is_zero : lf_eq Reduce.zero c_zero = true.
Proof. vm_compute. reflexivity. Qed.

(** * Decision 9: the pair specialization is the general path *)

Theorem pair_is_general a b : pair_sum a b = lse_general [a; b].
Proof.
  destruct neg_inf_facts as [Nn [Np [Nq Nl]]]. destruct pos_inf_facts as [Pn Pq].
  unfold pair_sum, lse_general, shift. cbn [shift_from].
  destruct (is_nan 53 1024 a) eqn:Na; [reflexivity | ].
  destruct (is_nan 53 1024 b) eqn:Nb.
  { destruct (lf_eq a ld_inf); [reflexivity | ]. destruct (flt lf_neg_inf a); reflexivity. }
  destruct (lf_eq a ld_inf) eqn:Ia; cbn [orb].
  { destruct (lf_eq b ld_inf); [reflexivity | ]. destruct (flt lf_neg_inf b); reflexivity. }
  destruct (lf_eq b ld_inf) eqn:Ib; cbn [orb].
  { destruct (flt lf_neg_inf a); reflexivity. }
  assert (Ea : elem a).
  { destruct (inf_cases a Na) as [H | [H | H]]; [left; exact H | | right; rewrite neg_inf_is; exact H].
    rewrite H, <- pos_inf_is, Pq in Ia. discriminate. }
  assert (Eb : elem b).
  { destruct (inf_cases b Nb) as [H | [H | H]]; [left; exact H | | right; rewrite neg_inf_is; exact H].
    rewrite H, <- pos_inf_is, Pq in Ib. discriminate. }
  destruct Ea as [Fa | ->].
  - rewrite (flt_from_neg a Fa). destruct Eb as [Fb | ->].
    + destruct (flt a b) eqn:L; cbn [lse_terms Nat.eqb orb].
      * rewrite (eq_neg_finite a Fa). destruct (two_sum64 a (fneg b)) as [dh dl]. reflexivity.
      * rewrite (eq_neg_finite b Fb). destruct (two_sum64 b (fneg a)) as [dh dl]. reflexivity.
    + rewrite (flt_to_neg a Na). cbn [lse_terms Nat.eqb orb]. rewrite Nq.
      unfold lse_finish. rewrite total_start, zero_is_zero. reflexivity.
  - rewrite Nl. destruct Eb as [Fb | ->].
    + rewrite (flt_from_neg b Fb). cbn [lse_terms Nat.eqb orb]. rewrite Nq.
      unfold lse_finish. rewrite total_start, zero_is_zero. reflexivity.
    + rewrite Nl, Nq. reflexivity.
Qed.

Theorem log_sum_exp_general x : log_sum_exp x = lse_general x.
Proof.
  destruct x as [ | a [ | b [ | c r]]]; try reflexivity. apply pair_is_general.
Qed.

(** * §1's special values *)

Lemma shift_nan pre v post : Forall (fun w => is_nan 53 1024 w = false) pre ->
  is_nan 53 1024 v = true -> forall i p m j, shift_from (pre ++ v :: post) i p m j = inl v.
Proof.
  intros Hp Nv. induction Hp as [ | w pre Nw Hp IH]; intros i p m j; cbn [app shift_from].
  - rewrite Nv. reflexivity.
  - rewrite Nw. destruct (lf_eq w ld_inf); [apply IH | ]. destruct (flt m w); apply IH.
Qed.

Theorem log_sum_exp_first_nan pre v post : Forall (fun w => is_nan 53 1024 w = false) pre ->
  is_nan 53 1024 v = true -> log_sum_exp (pre ++ v :: post) = v.
Proof.
  intros Hp Nv. rewrite log_sum_exp_general. unfold lse_general, shift.
  rewrite (shift_nan pre v post Hp Nv). reflexivity.
Qed.

Lemma shift_inf x : Forall (fun w => is_nan 53 1024 w = false) x ->
  forall i p m j, (p = true \/ In ld_inf x) -> shift_from x i p m j = inl ld_inf.
Proof.
  intros Hx. induction Hx as [ | w x Nw Hx IH]; intros i p m j H; cbn [shift_from].
  - destruct H as [-> | []]. reflexivity.
  - rewrite Nw. destruct (lf_eq w ld_inf) eqn:I; [apply IH; left; reflexivity | ].
    assert (H' : p = true \/ In ld_inf x).
    { destruct H as [H | [H | H]]; [left; exact H | | right; exact H].
      rewrite H in I. rewrite (proj2 pos_inf_facts) in I. discriminate. }
    destruct (flt m w); apply IH; exact H'.
Qed.

Theorem log_sum_exp_infinite x : Forall (fun w => is_nan 53 1024 w = false) x ->
  In ld_inf x -> log_sum_exp x = ld_inf.
Proof.
  intros Hx I. rewrite log_sum_exp_general. unfold lse_general, shift.
  rewrite (shift_inf x Hx) by (right; exact I). reflexivity.
Qed.

Lemma shift_empty x : Forall (fun v => v = lf_neg_inf) x ->
  forall i, shift_from x i false lf_neg_inf None = inl lf_neg_inf.
Proof.
  intros Hx. destruct neg_inf_facts as [Nn [Np [_ Nl]]].
  induction Hx as [ | v x E Hx IH]; intros i; cbn [shift_from]; [reflexivity | ].
  subst v. rewrite Nn, Np, Nl. apply IH.
Qed.

(** An empty slice, or one holding only [-∞]. *)
Theorem log_sum_exp_zero_mass x : Forall (fun v => v = lf_neg_inf) x -> log_sum_exp x = lf_neg_inf.
Proof.
  intros Hx. rewrite log_sum_exp_general. unfold lse_general, shift. rewrite (shift_empty x Hx). reflexivity.
Qed.

(** * The maximum *)

(** What [shift] has found after the elements [done]. *)
Definition found (seen : list f64) (m : f64) (j : option nat) : Prop :=
  match j with
  | None => m = lf_neg_inf /\ Forall (fun v => v = lf_neg_inf) seen
  | Some j => finite m /\ nth_error seen j = Some m /\
              forall v, In v seen -> finite v -> B v <= B m
  end.

Lemma neg_not_finite : ~ finite lf_neg_inf.
Proof. rewrite neg_inf_is. discriminate. Qed.

Lemma found_step seen v m j : elem v -> found seen m j ->
  found (seen ++ [v]) (if flt m v then v else m) (if flt m v then Some (length seen) else j).
Proof.
  intros Ev Hf. destruct neg_inf_facts as [Nn [_ [_ Nl]]].
  destruct j as [j | ]; cbn [found] in Hf.
  - destruct Hf as [Fm [Hn Hmax]].
    assert (Lj : (j < length seen)%nat) by (apply nth_error_Some; rewrite Hn; discriminate).
    destruct Ev as [Fv | ->].
    + destruct (flt m v) eqn:L; cbn [found].
      * apply (flt_true _ _ Fm Fv) in L. split; [exact Fv | split].
        { rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
        intros w Hw Fw. apply in_app_or in Hw as [Hw | [<- | []]]; [ | apply Rle_refl].
        specialize (Hmax w Hw Fw). lra.
      * apply (flt_false _ _ Fm Fv) in L. split; [exact Fm | split].
        { rewrite nth_error_app1 by exact Lj. exact Hn. }
        intros w Hw Fw. apply in_app_or in Hw as [Hw | [<- | []]]; [apply Hmax; assumption | exact L].
    + rewrite flt_to_neg by (destruct m; try reflexivity; discriminate Fm). cbn [found].
      split; [exact Fm | split].
      * rewrite nth_error_app1 by exact Lj. exact Hn.
      * intros w Hw Fw. apply in_app_or in Hw as [Hw | [<- | []]]; [apply Hmax; assumption | ].
        destruct (neg_not_finite Fw).
  - destruct Hf as [-> All]. destruct Ev as [Fv | ->].
    + rewrite (flt_from_neg v Fv). cbn [found]. split; [exact Fv | split].
      * rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
      * intros w Hw Fw. apply in_app_or in Hw as [Hw | [<- | []]]; [ | apply Rle_refl].
        rewrite Forall_forall in All. rewrite (All w Hw) in Fw. destruct (neg_not_finite Fw).
    + rewrite Nl. cbn [found]. split; [reflexivity | ].
      apply Forall_app. split; [exact All | constructor; [reflexivity | constructor]].
Qed.

Lemma shift_found x : Forall elem x -> forall seen m j, found seen m j ->
  exists m' j', shift_from x (length seen) false m j
                = match j' with None => inl lf_neg_inf | Some k => inr (m', k) end
                /\ found (seen ++ x) m' j'.
Proof.
  intros Hx. destruct neg_inf_facts as [Nn [Np _]].
  induction Hx as [ | v x Ev Hx IH]; intros seen m j Hf; cbn [shift_from].
  - exists m, j. rewrite app_nil_r. split; [destruct j; reflexivity | exact Hf].
  - assert (Nv : is_nan 53 1024 v = false) by (destruct Ev as [Fv | ->]; [apply finite_not_nan; exact Fv | exact Nn]).
    assert (Iv : lf_eq v ld_inf = false) by (destruct Ev as [Fv | ->]; [apply eq_pos_finite; exact Fv | exact Np]).
    rewrite Nv, Iv.
    pose proof (found_step seen v m j Ev Hf) as Step.
    assert (Len : S (length seen) = length (seen ++ [v])) by (rewrite app_length; cbn [length]; lia).
    replace (seen ++ v :: x) with ((seen ++ [v]) ++ x) by (rewrite <- app_assoc; reflexivity).
    rewrite Len. destruct (flt m v); apply IH; exact Step.
Qed.

(** With a finite element, [shift] returns a maximum and a position of it. *)
Lemma shift_max x : Forall elem x -> (exists v, In v x /\ finite v) ->
  exists m j, shift x = inr (m, j) /\ finite m /\ nth_error x j = Some m /\
              forall v, In v x -> finite v -> B v <= B m.
Proof.
  intros Hx [v [Iv Fv]].
  destruct (shift_found x Hx [] lf_neg_inf None (conj eq_refl (Forall_nil _))) as [m [j [E H]]].
  cbn [app length] in E, H. destruct j as [j | ]; cbn [found] in H.
  - exists m, j. destruct H as [Fm [Hn Hmax]]. repeat split; assumption.
  - destruct H as [_ All]. rewrite Forall_forall in All. rewrite (All v Iv) in Fv. destruct (neg_not_finite Fv).
Qed.

(** * The other terms *)

(** The finite elements. *)
Definition finites (x : list f64) : list f64 := filter (is_finite 53 1024) x.

(** The finite elements other than position [j]. *)
Fixpoint others (x : list f64) (i j : nat) : list f64 :=
  match x with
  | [] => []
  | v :: r => if Nat.eqb i j || negb (is_finite 53 1024 v) then others r (S i) j
              else v :: others r (S i) j
  end.

Definition mass (l : list f64) : R := Reduce.total (map (fun v => exp (B v)) l).
(** [t = Σ e^(v - m)]. *)
Definition tail (m : R) (l : list f64) : R := Reduce.total (map (fun v => exp (B v - m)) l).

Lemma tail_pos m l : 0 <= tail m l.
Proof. unfold tail. induction l as [ | a l IH]; cbn [map Reduce.total]; [lra | pose proof (exp_pos (B a - m)); lra]. Qed.

Lemma mass_tail m l : mass l = exp m * tail m l.
Proof.
  unfold mass, tail. induction l as [ | a l IH]; cbn [map Reduce.total]; [ring | ].
  rewrite IH, Rmult_plus_distr_l, <- exp_plus. f_equal. f_equal. ring.
Qed.

Lemma others_skip x : forall i j, (j < i)%nat -> others x i j = finites x.
Proof.
  induction x as [ | v x IH]; intros i j H; cbn [others finites filter]; [reflexivity | ].
  assert (E : Nat.eqb i j = false) by (apply Nat.eqb_neq; lia). rewrite E. cbn [orb].
  rewrite IH by lia. destruct (is_finite 53 1024 v); reflexivity.
Qed.

Lemma split_at x m : finite m -> forall i j, (i <= j)%nat -> nth_error x (j - i) = Some m ->
  mass (finites x) = exp (B m) + mass (others x i j) /\
  length (finites x) = S (length (others x i j)).
Proof.
  intros Fm. induction x as [ | v x IH]; intros i j Hij Hn.
  - destruct (j - i)%nat; discriminate.
  - cbn [others finites filter]. fold (finites x). destruct (Nat.eqb i j) eqn:E; cbn [orb].
    + apply Nat.eqb_eq in E. subst j. rewrite Nat.sub_diag in Hn. cbn [nth_error] in Hn. injection Hn as ->.
      assert (Fm' : is_finite 53 1024 m = true) by exact Fm. rewrite Fm'.
      rewrite others_skip by lia. split; reflexivity.
    + apply Nat.eqb_neq in E.
      assert (Hn' : nth_error x (j - S i) = Some m).
      { replace (j - i)%nat with (S (j - S i)) in Hn by lia. exact Hn. }
      destruct (IH (S i) j ltac:(lia) Hn') as [M L].
      destruct (is_finite 53 1024 v) eqn:Fv; cbn [negb].
      * unfold mass in *. cbn [map Reduce.total length]. rewrite M, L. split; [ring | reflexivity].
      * split; assumption.
Qed.

Lemma others_in x : forall i j v, In v (others x i j) -> In v x /\ finite v.
Proof.
  induction x as [ | w x IH]; intros i j v H; cbn [others] in H; [destruct H | ].
  destruct (Nat.eqb i j || negb (is_finite 53 1024 w)) eqn:E.
  - destruct (IH _ _ _ H) as [A C]. split; [right; exact A | exact C].
  - apply orb_false_iff in E as [_ E]. apply negb_false_iff in E.
    destruct H as [<- | H]; [split; [left; reflexivity | exact E] | ].
    destruct (IH _ _ _ H) as [A C]. split; [right; exact A | exact C].
Qed.

(** The summands one term contributes, and all of them in order. *)
Definition term (m v : f64) : list f64 :=
  let '(dh, dl) := two_sum64 v (fneg m) in
  if lf_eq (exp_entry dh) c_zero then [] else [exp_entry dh; fmul (exp_entry dh) dl].
Definition summands (m : f64) (l : list f64) : list f64 := flat_map (term m) l.

Lemma lse_terms_sum x m : Forall elem x -> forall i j st,
  lse_terms x i j m st = fold_left Reduce.sum2_step (summands m (others x i j)) st.
Proof.
  intros Hx. destruct neg_inf_facts as [_ [_ [Nq _]]].
  induction Hx as [ | v x Ev Hx IH]; intros i j st; cbn [lse_terms others]; [reflexivity | ].
  rewrite IH. destruct (Nat.eqb i j) eqn:E; cbn [orb]; [reflexivity | ].
  destruct Ev as [Fv | ->].
  - rewrite (eq_neg_finite v Fv). assert (Fv' : is_finite 53 1024 v = true) by exact Fv. rewrite Fv'. cbn [negb].
    unfold summands. cbn [flat_map]. rewrite fold_left_app. f_equal.
    unfold term, lse_add. destruct (two_sum64 v (fneg m)) as [dh dl].
    destruct (lf_eq (exp_entry dh) c_zero); reflexivity.
  - rewrite Nq. assert (E2 : is_finite 53 1024 lf_neg_inf = false) by (vm_compute; reflexivity).
    rewrite E2. reflexivity.
Qed.

(** * One term *)

Definition ls_D : R := 746 * u.
Definition ls_eps : R := (u * (1 + ls_D * (1 + u)) + ls_D * u + 2 * (ls_D * ls_D)) / (1 - ls_D).
Definition ls_rho : R := (1 + u) * (1 + ls_D * (1 + u)) / (1 - ls_D).
Definition ls_alpha : R := 3 / 2 * t74.

Lemma ls_D_ok : 0 < u <= / 1000 /\ 0 < ls_D <= / 1000.
Proof. unfold ls_D, u, Reduce.u. repeat split; lra. Qed.

Lemma ls_const : 0 <= ls_eps /\ 1 <= ls_rho <= 2 /\ 0 < t74 <= / 1000 /\ 0 < t75 /\ t74 = 2 * t75.
Proof.
  unfold ls_eps, ls_rho, ls_D, u, Reduce.u.
  split; [interval with (i_prec 100) | split; [split; interval with (i_prec 100) | ]].
  split; [split; [apply bpow_gt_0 | unfold t74; interval] | split; [apply bpow_gt_0 | apply t74_75]].
Qed.

(** What [exp] needs at [dh] (docs/exp.md §8.5). *)
Definition exp_far (dh : f64) : Prop :=
  finite dh -> B c_x_zero < B dh ->
  (/ 2 ^ 30 <= Rabs (B dh) -> midpoint_far (exp (B dh)) (/ 2 ^ 113)) /\
  (/ 2 ^ 54 <= Rabs (B dh) < / 2 ^ 30 -> midpoint_far (exp (B dh)) (/ 2 ^ 158)).

Lemma exact_op x y z : F z -> Rabs z < bpow radix2 1024 -> finite x -> finite y -> B x - B y = z ->
  finite (fsub x y) /\ B (fsub x y) = z.
Proof.
  intros Fz Hz Fx Fy E.
  pose proof (Bminus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y Fx Fy) as C.
  change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp emin prec) in C. rewrite E in C.
  rewrite (round_generic radix2 (FLT_exp emin prec) _ z Fz) in C.
  rewrite Rlt_bool_true in C by exact Hz. destruct C as [C1 [C2 _]]. split; [exact C2 | exact C1].
Qed.

Lemma exact_add x y z : F z -> Rabs z < bpow radix2 1024 -> finite x -> finite y -> B x + B y = z ->
  finite (fadd x y) /\ B (fadd x y) = z.
Proof.
  intros Fz Hz Fx Fy E.
  pose proof (Bplus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE x y Fx Fy) as C.
  change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp emin prec) in C. rewrite E in C.
  rewrite (round_generic radix2 (FLT_exp emin prec) _ z Fz) in C.
  rewrite Rlt_bool_true in C by exact Hz. destruct C as [C1 [C2 _]]. split; [exact C2 | exact C1].
Qed.

(** Equal operands, of any size: the reduction is exactly zero. *)
Lemma equal_reduction v m : finite v -> finite m -> B v = B m ->
  let '(dh, dl) := two_sum64 v (fneg m) in
  finite dh /\ finite dl /\ B dh = 0 /\ B dl = 0.
Proof.
  intros Fv Fm E.
  assert (Fn : finite (fneg m)) by (unfold fneg, b64_opp; rewrite is_finite_Bopp; exact Fm).
  assert (Vn : B (fneg m) = - B v) by (unfold fneg, b64_opp; rewrite B2R_Bopp, E; reflexivity).
  assert (Z0 : F 0) by apply generic_format_0.
  assert (A0 : Rabs 0 < bpow radix2 1024) by (rewrite Rabs_R0; apply bpow_gt_0).
  assert (Av : Rabs (B v) < bpow radix2 1024) by apply abs_B2R_lt_emax.
  unfold two_sum64.
  destruct (exact_add v (fneg m) 0 Z0 A0 Fv Fn ltac:(rewrite Vn; ring)) as [Fs Vs].
  set (s := fadd v (fneg m)) in *.
  destruct (exact_op s (fneg m) (B v) (B_fmt v) Av Fs Fn ltac:(rewrite Vs, Vn; ring)) as [Fa Va].
  set (a' := fsub s (fneg m)) in *.
  assert (Fnv : F (- B v)) by (apply generic_format_opp, B_fmt).
  destruct (exact_op s a' (- B v) Fnv ltac:(rewrite Rabs_Ropp; exact Av) Fs Fa ltac:(rewrite Vs, Va; ring)) as [Fb Vb].
  set (b' := fsub s a') in *.
  destruct (exact_op v a' 0 Z0 A0 Fv Fa ltac:(rewrite Va; ring)) as [Fda Vda].
  destruct (exact_op (fneg m) b' 0 Z0 A0 Fn Fb ltac:(rewrite Vn, Vb; ring)) as [Fdb Vdb].
  destruct (exact_add (fsub v a') (fsub (fneg m) b') 0 Z0 A0 Fda Fdb ltac:(rewrite Vda, Vdb; ring)) as [Fq Vq].
  repeat split; assumption.
Qed.

(** The summands add to a non-negative value that their magnitudes do not
    much exceed. *)
Definition nonneg_sum (s : list f64) : Prop :=
  0 <= Reduce.total (Reduce.values s) /\
  Reduce.atotal (Reduce.values s) <= 3 * Reduce.total (Reduce.values s).

(** A term's summands against [e^(v - m)]. *)
Definition term_ok (e : R) (s : list f64) : Prop :=
  Forall (fun w => finite w /\ Rabs (B w) <= 1) s /\
  (length s <= 2)%nat /\
  Rabs (Reduce.total (Reduce.values s) - e) <= ls_eps * e + ls_alpha /\
  Reduce.atotal (Reduce.values s) <= ls_rho * e + ls_alpha /\
  nonneg_sum s.

(** A dropped term. *)
Lemma term_dropped e : 0 < e <= 1001 / 1000 * t74 -> term_ok e [].
Proof.
  intros He. destruct ls_const as [E0 [R1 [T [T5 T7]]]].
  unfold term_ok, nonneg_sum, ls_alpha. cbn [Reduce.values map Reduce.total Reduce.atotal length].
  split; [constructor | split; [lia | ]].
  assert (0 <= ls_eps * e) by (apply Rmult_le_pos; lra).
  assert (0 <= ls_rho * e) by (apply Rmult_le_pos; lra).
  rewrite Rminus_0_l, Rabs_Ropp, Rabs_pos_eq by lra. repeat split; lra.
Qed.

(** A retained term: [eh = RN(e^dh)], [p = RN(eh·dl)]. *)
Lemma term_kept (dh dl : R) (eh p : f64) : F (B eh) -> finite eh -> finite p ->
  B eh = rndF (exp dh) -> B p = rndF (B eh * dl) -> Rabs dl <= ls_D -> dh <= 0 -> 0 < B eh ->
  B eh <= 1 -> term_ok (exp (dh + dl)) [eh; p].
Proof.
  intros Feh Fe Fp Ve Vp D Hd ehpos ehb.
  destruct ls_D_ok as [[u0 u1] [D0 D1]]. destruct ls_const as [E0 [R1 [T [T5 T7]]]].
  set (E := exp dh). assert (Epos : 0 < E) by apply exp_pos.
  set (e := exp (dh + dl)). assert (epos : 0 < e) by apply exp_pos.
  assert (Ee : e = E * exp dl) by apply exp_plus.
  destruct (rnd_model E) as [e1 [n1 [He1 [Hn1 M1]]]]. unfold E in M1 at 1. rewrite <- Ve in M1. fold E in M1.
  destruct (rnd_model (B eh * dl)) as [e2 [n2 [He2 [Hn2 M2]]]]. rewrite <- Vp in M2.
  assert (Pb : Rabs (B p) <= B eh).
  { rewrite Vp. apply abs_round_le_generic; auto with typeclass_instances.
    rewrite Rabs_mult, (Rabs_pos_eq (B eh)) by lra. rewrite <- (Rmult_1_r (B eh)) at 2. apply Rmult_le_compat_l; lra. }
  assert (B2 : Rabs (1 + e2) <= 1 + u).
  { apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_R1. lra. }
  assert (Bde : Rabs (dl * (1 + e2)) <= ls_D * (1 + u)).
  { rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  assert (Bfac : Rabs (1 + dl * (1 + e2)) <= 1 + ls_D * (1 + u)).
  { apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_R1. lra. }
  assert (DU : 0 <= ls_D * (1 + u) <= / 500).
  { split; [apply Rmult_le_pos; lra | ]. apply Rle_trans with (/ 1000 * (1001 / 1000)); [apply Rmult_le_compat; lra | lra]. }
  assert (Edl : 1 - ls_D <= exp dl) by (pose proof (exp_ineq1_le dl); apply Rabs_le_inv in D; lra).
  assert (EleE : E <= e / (1 - ls_D)).
  { apply Rmult_le_reg_r with (1 - ls_D); [lra | ]. replace (e / (1 - ls_D) * (1 - ls_D)) with e by (field; lra).
    rewrite Ee. apply Rmult_le_compat_l; lra. }
  assert (Tn : t75 * (1 + ls_D * (1 + u)) + t75 <= ls_alpha).
  { unfold ls_alpha. rewrite T7.
    assert (t75 * (1 + ls_D * (1 + u)) <= t75 * 2) by (apply Rmult_le_compat_l; lra). lra. }
  unfold term_ok. split.
  { constructor; [split; [exact Fe | rewrite Rabs_pos_eq; lra] | ].
    constructor; [split; [exact Fp | lra] | constructor]. }
  split; [cbn [length]; lia | ].
  unfold nonneg_sum. cbn [Reduce.values map Reduce.total Reduce.atotal]. rewrite !Rplus_0_r. split; [ | split].
  - set (r := exp dl - 1 - dl).
    assert (Rr : Rabs r <= 2 * (ls_D * ls_D)).
    { unfold r. apply Rle_trans with (1 := exp_near dl ltac:(lra)). apply Rmult_le_compat_l; [lra | ].
      replace (dl * dl) with (Rabs dl * Rabs dl) by (rewrite <- Rabs_mult; apply Rabs_pos_eq; nra).
      apply Rmult_le_compat; try apply Rabs_pos; assumption. }
    set (rel := e1 * (1 + dl * (1 + e2)) + (dl * e2 + - r)).
    assert (Split : B eh + B p - e = E * rel + (n1 * (1 + dl * (1 + e2)) + n2)).
    { rewrite M2, M1, Ee. unfold rel, r. ring. }
    assert (Brel : Rabs rel <= u * (1 + ls_D * (1 + u)) + ls_D * u + 2 * (ls_D * ls_D)).
    { unfold rel. apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rplus_assoc. apply Rplus_le_compat.
      - rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption.
      - apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_Ropp, Rabs_mult.
        apply Rplus_le_compat; [apply Rmult_le_compat; try apply Rabs_pos; assumption | exact Rr]. }
    rewrite Split. apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat.
    + rewrite Rabs_mult, (Rabs_pos_eq E) by lra.
      apply Rle_trans with (e / (1 - ls_D) * (u * (1 + ls_D * (1 + u)) + ls_D * u + 2 * (ls_D * ls_D))).
      * apply Rmult_le_compat; [lra | apply Rabs_pos | exact EleE | exact Brel].
      * right. unfold ls_eps. field. lra.
    + apply Rle_trans with (2 := Tn). apply Rle_trans with (1 := Rabs_triang _ _).
      apply Rplus_le_compat; [ | exact Hn2]. rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption.
  - rewrite (Rabs_pos_eq (B eh)) by lra.
    assert (Pm : Rabs (B p) <= B eh * (ls_D * (1 + u)) + t75).
    { rewrite M2. apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat; [ | exact Hn2].
      replace (B eh * dl * (1 + e2)) with (B eh * (dl * (1 + e2))) by ring.
      rewrite Rabs_mult, (Rabs_pos_eq (B eh)) by lra. apply Rmult_le_compat_l; lra. }
    assert (Ehb : B eh <= E * (1 + u) + t75).
    { rewrite M1. apply Rabs_le_inv in He1. apply Rabs_le_inv in Hn1.
      assert (E * (1 + e1) <= E * (1 + u)) by (apply Rmult_le_compat_l; lra). lra. }
    apply Rle_trans with (B eh * (1 + ls_D * (1 + u)) + t75); [lra | ].
    apply Rle_trans with ((E * (1 + u) + t75) * (1 + ls_D * (1 + u)) + t75).
    { apply Rplus_le_compat_r, Rmult_le_compat_r; lra. }
    replace ((E * (1 + u) + t75) * (1 + ls_D * (1 + u)) + t75)
      with (E * ((1 + u) * (1 + ls_D * (1 + u))) + (t75 * (1 + ls_D * (1 + u)) + t75)) by ring.
    apply Rplus_le_compat; [ | exact Tn].
    apply Rle_trans with (e / (1 - ls_D) * ((1 + u) * (1 + ls_D * (1 + u)))).
    { apply Rmult_le_compat_r; [apply Rmult_le_pos; lra | exact EleE]. }
    right. unfold ls_rho. field. lra.
  - assert (Half : Rabs (B p) <= B eh / 2).
    { assert (Z : Rabs (B eh * dl) <= B eh / 1000).
      { rewrite Rabs_mult, (Rabs_pos_eq (B eh)) by lra. unfold Rdiv. apply Rmult_le_compat_l; lra. }
      destruct (Rlt_or_le (Rabs (B eh * dl)) t75) as [Tiny | Big].
      - assert (P0 : B p = 0).
        { rewrite Vp. apply rnd_near_tiny; [apply generic_format_0 | rewrite Rabs_R0; unfold ld_t75; interval with (i_prec 100) | ].
          rewrite Rminus_0_r. exact Tiny. }
        rewrite P0, Rabs_R0. lra.
      - destruct (rnd_model (B eh * dl)) as [e3 [n3 [He3 [Hn3 M3]]]]. rewrite Vp, M3.
        apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_mult.
        assert (B13 : Rabs (1 + e3) <= 2).
        { apply Rle_trans with (1 := Rabs_triang _ _). rewrite Rabs_R1. lra. }
        assert (Rabs (B eh * dl) * Rabs (1 + e3) <= Rabs (B eh * dl) * 2)
          by (apply Rmult_le_compat_l; [apply Rabs_pos | exact B13]).
        lra. }
    pose proof (Rabs_le_inv _ _ Half) as H2. rewrite (Rabs_pos_eq (B eh)) by lra. lra.
Qed.

Lemma term_bound m v : finite m -> finite v -> B v <= B m -> exp_far (fst (two_sum64 v (fneg m))) ->
  term_ok (exp (B v - B m)) (term m v).
Proof.
  intros Fm Fv Le Far.
  destruct ls_D_ok as [[u0 u1] [D0 D1]]. destruct ls_const as [E0 [R1 [T [T5 T7]]]].
  assert (Czero : finite c_zero /\ B c_zero = 0) by (split; [exact c_zero_finite | exact c_zero_val]).
  assert (Zlow : B c_x_zero < -700) by (rewrite c_x_zero_val; interval).
  set (d := B v - B m). assert (dle : d <= 0) by (unfold d; lra).
  (* the reduction, or a gap so large that the term is dropped *)
  assert (Cases :
    (let '(dh, dl) := two_sum64 v (fneg m) in
       finite dh /\ finite dl /\ B dh = rndF d /\ B dh + B dl = d) \/
    (lf_eq (exp_entry (fst (two_sum64 v (fneg m)))) c_zero = true /\ exp d <= t74)).
  { assert (Huge : Rabs (B m) <= bpow radix2 1020 /\ Rabs (B v) <= bpow radix2 1020 \/
                   B v = B m \/ B v < B m /\ bpow radix2 966 <= B m - B v).
    { destruct (Rle_or_lt (Rabs (B m)) (bpow radix2 1020)) as [Hm | Hm];
        [destruct (Rle_or_lt (Rabs (B v)) (bpow radix2 1020)) as [Hv | Hv]; [left; split; assumption | ] | ];
        (destruct (Req_dec (B v) (B m)) as [Q | Q]; [right; left; exact Q | right; right; split; [lra | ]];
         rewrite <- (Rabs_pos_eq (B m - B v)) by lra).
      - rewrite Rabs_minus_sym. apply huge_gap; [apply B_fmt | apply B_fmt | exact Hv | exact Q].
      - apply huge_gap; [apply B_fmt | apply B_fmt | exact Hm | lra]. }
    destruct Huge as [[Hm Hv] | [Q | [Lt Gap]]].
    - left. pose proof (reduction_exact m v Fm Fv Hm Hv) as R. exact R.
    - left. pose proof (equal_reduction v m Fv Fm Q) as R. destruct (two_sum64 v (fneg m)) as [dh dl].
      destruct R as [Fd [Fl [Vd Vl]]]. assert (Z : d = 0) by (unfold d; lra).
      rewrite Z, round_0 by auto with typeclass_instances. repeat split; try assumption. lra.
    - right. pose proof (huge_difference m v Fm Fv Lt Gap) as H. cbv zeta in H.
      assert (B966 : 800 <= bpow radix2 966)
        by (apply Rle_trans with (bpow radix2 10); [change (bpow radix2 10) with 1024; lra | apply bpow_le; lia]).
      split.
      + destruct H as [[Fd Vd] | Inf].
        * set (dh := fst (two_sum64 v (fneg m))) in *.
          assert (Below : B dh < B c_x_overflow)
            by (rewrite c_x_overflow_val; assert (0 < 6243314768165360 / 2 ^ 43) by interval; lra).
          assert (Cz : B dh <= B c_x_zero)
            by (rewrite c_x_zero_val; assert (-800 <= -6554261109157970 / 2 ^ 43) by interval; lra).
          destruct (exp_entry_finite dh Fd ltac:(intros [K _]; lra)) as [_ V]. destruct (V Below) as [Fe Ve].
          apply (proj2 (lf_eq_ok _ _ Fe (proj1 Czero))). rewrite Ve, (proj2 Czero).
          apply rnd_near_tiny; [apply generic_format_0 | rewrite Rabs_R0; unfold ld_t75; interval with (i_prec 100) | ].
          rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos).
          apply Rle_lt_trans with (exp (-800)).
          { destruct (Req_dec (B dh) (-800)) as [K | K]; [rewrite K; apply Rle_refl | left; apply exp_increasing; lra]. }
          unfold ld_t75. interval with (i_prec 100).
        * rewrite Inf. vm_compute. reflexivity.
      + apply Rle_trans with (exp (-800)).
        * unfold d. destruct (Req_dec (B v - B m) (-800)) as [K | K]; [rewrite K; apply Rle_refl | left; apply exp_increasing; lra].
        * unfold ld_t74. interval with (i_prec 100). }
  unfold term. destruct (two_sum64 v (fneg m)) as [dh dl] eqn:TS. cbn [fst] in Far, Cases.
  destruct Cases as [[Fd [Fl [Ed Es]]] | [Z Small]].
  2: { rewrite Z. apply term_dropped. split; [apply exp_pos | lra]. }
  assert (dhle : B dh <= 0).
  { rewrite Ed. apply round_le_generic; auto with typeclass_instances. apply generic_format_0. }
  assert (Tail : Rabs (B dl) <= u * Rabs (B dh))
    by (apply (reduction_tail (B v) (B m) (B dh) (B dl) (B_fmt v) (B_fmt m) Ed Es)).
  assert (Below : B dh < B c_x_overflow).
  { rewrite c_x_overflow_val. assert (0 < 6243314768165360 / 2 ^ 43) by interval. lra. }
  destruct (exp_entry_finite dh Fd) as [_ V].
  { intros [K _]. exact (Far Fd K). }
  destruct (V Below) as [Fe Ve]. set (eh := exp_entry dh) in *.
  destruct (lf_eq eh c_zero) eqn:Z.
  - apply (lf_eq_ok _ _ Fe (proj1 Czero)) in Z. rewrite (proj2 Czero) in Z.
    apply term_dropped. split; [apply exp_pos | ].
    assert (E74 : exp (B dh) < t74).
    { destruct (Rlt_or_le (exp (B dh)) t74) as [K | K]; [exact K | exfalso].
      assert (t74 <= B eh).
      { rewrite Ve. apply round_ge_generic; auto with typeclass_instances.
        apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
      lra. }
    rewrite <- Es. rewrite (Rabs_left1 (B dh)) in Tail by exact dhle. apply Rabs_le_inv in Tail.
    destruct (Rlt_or_le (B dh) (-746)) as [Low | High].
    + apply Rle_trans with (exp (-746 * (1 - u))).
      * assert (X : B dh + B dl <= -746 * (1 - u)).
        { assert (B dh * (1 - u) <= -746 * (1 - u)) by (apply Rmult_le_compat_r; lra). lra. }
        destruct (Rle_lt_or_eq_dec _ _ X) as [K | K]; [left; apply exp_increasing; exact K | rewrite K; apply Rle_refl].
      * unfold ld_t74, u, Reduce.u. interval with (i_prec 200).
    + rewrite exp_plus. apply Rle_trans with (t74 * (1001 / 1000)); [ | lra].
      apply Rmult_le_compat; try (left; apply exp_pos); [lra | ].
      apply Rle_trans with (exp ls_D).
      * assert (X : B dl <= ls_D).
        { unfold ls_D. assert (u * - B dh <= u * 746) by (apply Rmult_le_compat_l; lra). lra. }
        destruct (Rle_lt_or_eq_dec _ _ X) as [K | K]; [left; apply exp_increasing; exact K | rewrite K; apply Rle_refl].
      * unfold ls_D, u, Reduce.u. interval with (i_prec 100).
  - assert (Ne : B eh <> 0).
    { intros K. assert (lf_eq eh c_zero = true) by (apply (lf_eq_ok _ _ Fe (proj1 Czero)); rewrite (proj2 Czero); exact K).
      congruence. }
    assert (ehpos : 0 < B eh).
    { assert (0 <= B eh).
      { rewrite Ve. apply round_ge_generic; auto with typeclass_instances; [apply generic_format_0 | left; apply exp_pos]. }
      lra. }
    assert (Dlow : -746 < B dh).
    { destruct (Rlt_or_le (-746) (B dh)) as [K | K]; [exact K | exfalso]. apply Ne. rewrite Ve.
      apply rnd_near_tiny; [apply generic_format_0 | rewrite Rabs_R0; unfold ld_t75; interval with (i_prec 100) | ].
      rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos).
      apply Rle_lt_trans with (exp (-746)).
      - destruct (Req_dec (B dh) (-746)) as [Q | Q]; [rewrite Q; apply Rle_refl | left; apply exp_increasing; lra].
      - unfold ld_t75. interval with (i_prec 100). }
    assert (ehb : B eh <= 1).
    { rewrite Ve. apply round_le_generic; auto with typeclass_instances.
      - change 1 with (bpow radix2 0). apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
      - rewrite <- exp_0. destruct (Rle_lt_or_eq_dec _ _ dhle) as [K | K]; [left; apply exp_increasing; exact K | rewrite K; apply Rle_refl]. }
    assert (D : Rabs (B dl) <= ls_D).
    { apply Rle_trans with (1 := Tail). unfold ls_D. rewrite (Rabs_left1 (B dh)) by exact dhle.
      rewrite (Rmult_comm 746). apply Rmult_le_compat_l; lra. }
    assert (Pm : Rabs (B eh * B dl) <= 1).
    { rewrite Rabs_mult, (Rabs_pos_eq (B eh)) by lra. rewrite <- (Rmult_1_r 1).
      apply Rmult_le_compat; try apply Rabs_pos; lra. }
    destruct (fmul_ok 1 0 eh dl Fe Fl ltac:(lia) ltac:(lia) ltac:(change (2 ^ (1024 - 0))%Z with (2 ^ 1024)%Z;
      apply (Z.pow_gt_1 2 1024); lia) ltac:(lia)) as [Fp Vp].
    { unfold bnd. change (bpow radix2 0) with 1. lra. }
    rewrite <- Es.
    apply (term_kept (B dh) (B dl) eh (fmul eh dl) (B_fmt eh) Fe Fp Ve Vp D dhle ehpos ehb).
Qed.

(** All the terms together. *)
Lemma terms_bound m l : finite m ->
  (forall v, In v l -> finite v /\ B v <= B m /\ exp_far (fst (two_sum64 v (fneg m)))) ->
  let s := summands m l in
  let t := tail (B m) l in
  Forall (fun w => finite w /\ Rabs (B w) <= 1) s /\
  (length s <= 2 * length l)%nat /\
  Rabs (Reduce.total (Reduce.values s) - t) <= ls_eps * t + INR (length l) * ls_alpha /\
  Reduce.atotal (Reduce.values s) <= ls_rho * t + INR (length l) * ls_alpha /\
  nonneg_sum s.
Proof.
  intros Fm. induction l as [ | v l IH]; intros H.
  - cbv zeta. unfold summands, tail, nonneg_sum. cbn [flat_map Reduce.values map Reduce.total Reduce.atotal length].
    change (INR 0) with 0. rewrite Rminus_0_r, Rabs_R0, !Rmult_0_r, Rmult_0_l, Rplus_0_r.
    split; [constructor | split; [lia | repeat split; lra]].
  - destruct (H v (or_introl eq_refl)) as [Fv [Le Far]].
    destruct (term_bound m v Fm Fv Le Far) as [A [Len [Er [Ab [Sg Sg3]]]]].
    destruct (IH (fun w Hw => H w (or_intror Hw))) as [A' [Len' [Er' [Ab' [Sg' Sg3']]]]].
    cbn zeta. unfold nonneg_sum, summands in *. cbn [flat_map length]. fold (summands m l) in *.
    unfold tail in *. cbn [map Reduce.total]. fold (tail (B m) l) in *.
    assert (Tot : forall a b, Reduce.total (Reduce.values (a ++ b))
                  = Reduce.total (Reduce.values a) + Reduce.total (Reduce.values b)).
    { intros a b. unfold Reduce.values. induction a as [ | x a IHa]; cbn [app map Reduce.total]; [ring | rewrite IHa; ring]. }
    assert (Atot : forall a b, Reduce.atotal (Reduce.values (a ++ b))
                  = Reduce.atotal (Reduce.values a) + Reduce.atotal (Reduce.values b)).
    { intros a b. unfold Reduce.values. induction a as [ | x a IHa]; cbn [app map Reduce.atotal]; [ring | rewrite IHa; ring]. }
    rewrite S_INR. split; [apply Forall_app; split; assumption | split; [rewrite app_length; lia | ]].
    rewrite Tot, Atot. split.
    + set (x := Reduce.total (Reduce.values (term m v))) in *.
      set (y := Reduce.total (Reduce.values (summands m l))) in *.
      replace (x + y - (exp (B v - B m) + tail (B m) l))
        with ((x - exp (B v - B m)) + (y - tail (B m) l)) by ring.
      apply Rle_trans with (1 := Rabs_triang _ _). lra.
    + repeat split; lra.
Qed.

(** * Sum2 over the summands *)

Lemma INR_bound n : (Z.of_nat n <= 4194304)%Z -> INR n <= 4194304.
Proof. intros H. rewrite INR_IZR_INZ. apply IZR_le. exact H. Qed.

(** Every intermediate value stays small, so nothing overflows. *)
Lemma stream_finite l : Forall (fun w => finite w /\ Rabs (B w) <= 1) l ->
  forall pi sigma k, finite pi -> finite sigma -> Rabs (B pi) <= INR k -> Rabs (B sigma) <= INR k ->
  (Z.of_nat (k + length l) <= 4194304)%Z ->
  let st := fold_left Reduce.sum2_step l (pi, sigma) in
  finite (fst st) /\ finite (snd st) /\
  Rabs (B (fst st)) <= INR (k + length l) /\ Rabs (B (snd st)) <= INR (k + length l).
Proof.
  intros Hl. induction Hl as [ | a l [Fa Ha] Hl IH]; intros pi sigma k Fp Fs Bp Bs Hk; cbv zeta.
  - cbn [fold_left fst snd length]. rewrite Nat.add_0_r. repeat split; assumption.
  - cbn [fold_left length] in *.
    assert (Kb : INR k <= 4194304) by (apply INR_bound; lia).
    assert (Big : 4194305 <= bpow radix2 1020).
    { apply Rle_trans with (bpow radix2 23); [change (bpow radix2 23) with 8388608; lra | apply bpow_le; lia]. }
    assert (K1 : F (INR (S k))).
    { rewrite INR_IZR_INZ. apply generic_format_FLT.
      apply (FLT_spec radix2 emin prec _ (Float radix2 (Z.of_nat (S k)) 0)).
      - unfold F2R. cbn [Fnum Fexp bpow]. ring.
      - cbn [Fnum]. change (Zpower radix2 prec) with 9007199254740992%Z. lia.
      - cbn [Fexp]. unfold emin. lia. }
    pose proof (two_sum_ieee pi a Fp Fa ltac:(lra) ltac:(lra)) as T.
    assert (Step : Reduce.sum2_step (pi, sigma) a
                   = (fst (two_sum64 pi a), fadd sigma (snd (two_sum64 pi a)))).
    { unfold Reduce.sum2_step. cbn [fst snd]. destruct (two_sum64 pi a); reflexivity. }
    rewrite Step. clear Step.
    destruct (two_sum64 pi a) as [next q]. cbn [fst snd]. destruct T as [Fn [Fq [En Ex]]].
    assert (Bn : Rabs (B next) <= INR (S k)).
    { rewrite En. apply abs_round_le_generic; auto with typeclass_instances.
      apply Rle_trans with (1 := Rabs_triang _ _). rewrite S_INR. lra. }
    assert (Bq : Rabs (B q) <= 1).
    { replace (B q) with (- (rndF (B pi + B a) - (B pi + B a))) by (rewrite <- En; lra).
      rewrite Rabs_Ropp. apply Rle_trans with (2 := Ha).
      apply Reduce.plus_error_term. apply B_fmt. }
    assert (Bsq : Rabs (B sigma + B q) <= INR (S k)).
    { apply Rle_trans with (1 := Rabs_triang _ _). rewrite S_INR. lra. }
    assert (SKb : INR (S k) <= 4194304) by (apply INR_bound; lia).
    destruct (fadd_ok 4194304 0 sigma q Fs Fq ltac:(lia) ltac:(lia)
      ltac:(change (2 ^ (1024 - 0))%Z with (2 ^ 1024)%Z; apply Z.lt_le_trans with (2 ^ 23)%Z;
            [reflexivity | apply Z.pow_le_mono_r; lia]) ltac:(lia)) as [Fsq Vsq].
    { unfold bnd. change (bpow radix2 0) with 1. rewrite Rmult_1_r. lra. }
    assert (Bs' : Rabs (B (fadd sigma q)) <= INR (S k)).
    { rewrite Vsq. apply abs_round_le_generic; auto with typeclass_instances. }
    specialize (IH next (fadd sigma q) (S k) Fn Fsq Bn Bs' ltac:(lia)). cbv zeta in IH.
    replace (k + S (length l))%nat with (S k + length l)%nat by lia. exact IH.
Qed.

Definition ls_G : R := 2097152 * u / (1 - 2097152 * u).

Lemma ls_G_ok : 0 <= ls_G <= / 1000000.
Proof. unfold ls_G, u, Reduce.u. split; interval with (i_prec 100). Qed.

Lemma gamma_G n : (Z.of_nat n <= 2097152)%Z -> 0 <= Reduce.gamma n <= ls_G.
Proof.
  intros H. assert (N : INR n <= 2097152) by (rewrite INR_IZR_INZ; apply IZR_le; exact H).
  pose proof (pos_INR n) as P. destruct ls_D_ok as [[u0 u1] _].
  assert (Nu : INR n * u <= 2097152 * u) by (apply Rmult_le_compat_r; lra).
  assert (S1 : 2097152 * u < 1) by (unfold u, Reduce.u; lra).
  split; [apply Reduce.gamma_pos; lra | ].
  unfold Reduce.gamma, ls_G, Rdiv. apply Rmult_le_compat.
  - apply Rmult_le_pos; lra.
  - left. apply Rinv_0_lt_compat. lra.
  - exact Nu.
  - apply Rinv_le; lra.
Qed.

(** [t̂] against the exact sum of its summands. *)
Lemma stream_bound l : Forall (fun w => finite w /\ Rabs (B w) <= 1) l ->
  (Z.of_nat (length l) <= 2097152)%Z ->
  let t := lse_total (fold_left Reduce.sum2_step l lse_start) in
  let s := Reduce.total (Reduce.values l) in
  finite t /\
  Rabs (B t - s) <= u * Rabs s + ls_G * ls_G * Reduce.atotal (Reduce.values l).
Proof.
  intros Hl Hn t s. destruct ls_G_ok as [G0 G1]. destruct ls_D_ok as [[u0 u1] _].
  assert (Z0 : Rabs (B Reduce.zero) <= INR 0) by (rewrite Reduce.zero_val, Rabs_R0; simpl; lra).
  destruct (stream_finite l Hl Reduce.zero Reduce.zero 0%nat Reduce.zero_finite Reduce.zero_finite Z0 Z0
    ltac:(cbn [Nat.add]; lia)) as [Fp [Fs [Bp Bs]]].
  set (st := fold_left Reduce.sum2_step l (Reduce.zero, Reduce.zero)) in *.
  cbn [Nat.add] in Bp, Bs.
  assert (Nb : INR (length l) <= 2097152) by (rewrite INR_IZR_INZ; apply IZR_le; exact Hn).
  destruct (fadd_ok 4194304 0 (fst st) (snd st) Fp Fs ltac:(lia) ltac:(lia)
    ltac:(change (2 ^ (1024 - 0))%Z with (2 ^ 1024)%Z; apply Z.lt_le_trans with (2 ^ 23)%Z;
          [reflexivity | apply Z.pow_le_mono_r; lia]) ltac:(lia)) as [Ft Vt].
  { unfold bnd. change (bpow radix2 0) with 1. rewrite Rmult_1_r.
    apply Rle_trans with (1 := Rabs_triang _ _). apply Rle_trans with (INR (length l) + INR (length l)).
    - apply Rplus_le_compat; [exact Bp | exact Bs].
    - lra. }
  split; [exact Ft | ].
  unfold t, lse_total, lse_start. fold st. rewrite Vt.
  destruct (Reduce.fold_sum2_inv l Reduce.zero Reduce.zero Fp Fs) as [_ [_ [E1 E2]]].
  fold st in E1, E2. rewrite E1, E2, Reduce.zero_val. unfold s.
  pose proof (Reduce.values_fmt l) as Fv.
  assert (Lv : length (Reduce.values l) = length l) by apply map_length.
  destruct (Reduce.values l) as [ | a r] eqn:V.
  - cbn. rewrite Rplus_0_l, round_0 by auto with typeclass_instances.
    rewrite Rminus_0_r, Rabs_R0, !Rmult_0_r. lra.
  - inversion Fv as [ | x y Fa Fr]; subst x y. cbn [length] in Lv.
    assert (First : Reduce.rsum 0 (a :: r) = Reduce.rsum a r).
    { unfold Reduce.rsum. cbn [fold_left]. rewrite Rplus_0_l, round_generic by auto with typeclass_instances. reflexivity. }
    assert (Errs : Reduce.rsum 0 (Reduce.errors 0 (a :: r)) = Reduce.rsum 0 (Reduce.errors a r)).
    { cbn [Reduce.errors]. rewrite Rplus_0_l, round_generic by auto with typeclass_instances.
      rewrite Rminus_diag_eq by reflexivity. unfold Reduce.rsum. cbn [fold_left].
      rewrite Rplus_0_l, round_0 by auto with typeclass_instances. reflexivity. }
    rewrite First, Errs.
    assert (Rn : (Z.of_nat (length r) <= 2097152)%Z) by lia.
    destruct (gamma_G _ Rn) as [g0 g1].
    assert (Hm : INR (S (length r)) * u < 1).
    { rewrite Lv. apply Rle_lt_trans with (2097152 * u); [apply Rmult_le_compat_r; lra | unfold u, Reduce.u; lra]. }
    apply Rle_trans with (1 := Reduce.sum2_real a r Fa Fr Hm).
    apply Rplus_le_compat_l. apply Rmult_le_compat_r; [apply Reduce.atotal_pos | ].
    apply Rmult_le_compat; assumption.
Qed.

(** * The logarithm and the result *)

Definition ls_delta : R := ls_eps + u * (1 + ls_eps) + ls_G * ls_G * ls_rho.
Definition ls_c : R := 1 + u + ls_G * ls_G.
Definition ls_a : R := ls_delta / (1 - ls_delta - / 1000000).
Definition ls_rel : R := ld_k_b + (1 + ld_k_b) * ls_a.

Lemma ls_final_constants :
  0 < ls_delta <= / 1000000 /\ 1 <= ls_c <= 10001 / 10000 /\ 0 <= ld_k_b <= / 1000000 /\
  0 <= ls_a <= / 1000000 /\ 0 <= ls_rel <= / 1000000 /\ (1 + u) * ls_rel <= (3 + / 256) * u.
Proof.
  unfold ls_rel, ls_a, ls_c, ls_delta, ls_eps, ls_rho, ls_G, ls_D, ld_k_b, u, Reduce.u.
  repeat split; interval with (i_prec 200).
Qed.

(** [t̂] against [t], from the two bounds. *)
Lemma combine_bounds k S A t that :
  0 <= t -> INR k <= 1048576 ->
  Rabs (S - t) <= ls_eps * t + INR k * ls_alpha ->
  A <= ls_rho * t + INR k * ls_alpha ->
  Rabs (that - S) <= u * Rabs S + ls_G * ls_G * A ->
  Rabs (that - t) <= ls_delta * t + INR k * ls_alpha * ls_c.
Proof.
  intros t0 Hk E1 E2 E3. destruct ls_G_ok as [G0 G1]. destruct ls_D_ok as [[u0 u1] _].
  destruct ls_const as [P0 [R1 [T _]]].
  assert (GG : 0 <= ls_G * ls_G) by (apply Rmult_le_pos; lra).
  assert (SS : Rabs S <= t + (ls_eps * t + INR k * ls_alpha)).
  { replace S with (t + (S - t)) by ring. apply Rle_trans with (1 := Rabs_triang _ _).
    rewrite (Rabs_pos_eq t t0). lra. }
  replace (that - t) with ((that - S) + (S - t)) by ring.
  apply Rle_trans with (1 := Rabs_triang _ _).
  assert (U1 : u * Rabs S <= u * (t + (ls_eps * t + INR k * ls_alpha))) by (apply Rmult_le_compat_l; lra).
  assert (U2 : ls_G * ls_G * A <= ls_G * ls_G * (ls_rho * t + INR k * ls_alpha))
    by (apply Rmult_le_compat_l; assumption).
  unfold ls_delta, ls_c. lra.
Qed.

Lemma ln_ratio_bounds t : 0 <= t -> t / (1 + t) <= ln (1 + t) <= t.
Proof.
  intros H. split.
  - pose proof (ln_upper (/ (1 + t)) ltac:(apply Rinv_0_lt_compat; lra)) as K.
    rewrite ln_Rinv in K by lra. replace (t / (1 + t)) with (1 - / (1 + t)) by (field; lra). lra.
  - pose proof (ln_upper (1 + t) ltac:(lra)). lra.
Qed.

(** [RN(m + L̂)] never overflows for a small [L̂]. *)
Lemma add_finite m l : finite m -> finite l -> Rabs (B l) <= 100 ->
  finite (fadd m l) /\ B (fadd m l) = rndF (B m + B l).
Proof.
  intros Fm Fl Hl.
  pose proof (Bplus_correct 53 1024 eq_refl eq_refl binop_nan_pl64 mode_NE m l Fm Fl) as C.
  change (FLT_exp (3 - 1024 - 53) 53) with (FLT_exp emin prec) in C.
  change (round_mode mode_NE) with (Znearest ne) in C.
  rewrite Rlt_bool_true in C.
  - destruct C as [C1 [C2 _]]. split; [exact C2 | exact C1].
  - pose proof (abs_B2R_le_emax_minus_prec 53 1024 eq_refl m) as M.
    pose proof (Reduce.plus_error_term (B m) (B l) (B_fmt m)) as E.
    set (r := rndF (B m + B l)) in *.
    assert (R : Rabs r <= Rabs (B m) + 2 * Rabs (B l)).
    { replace r with (B m + (B l + (r - (B m + B l)))) by ring.
      apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat_l.
      apply Rle_trans with (1 := Rabs_triang _ _). lra. }
    assert (G : 400 < bpow radix2 (1024 - 53)).
    { apply Rlt_le_trans with (bpow radix2 9); [change (bpow radix2 9) with 512; lra | apply bpow_le; lia]. }
    lra.
Qed.

Lemma tail_le m l : (forall v, In v l -> B v <= m) -> tail m l <= INR (length l).
Proof.
  unfold tail. induction l as [ | w l IH]; intros H; cbn [map Reduce.total length]; [simpl; lra | ].
  rewrite S_INR. pose proof (H w (or_introl eq_refl)) as Le.
  assert (exp (B w - m) <= 1).
  { rewrite <- exp_0. destruct (Req_dec (B w - m) 0) as [Q | Q]; [rewrite Q; apply Rle_refl | left; apply exp_increasing; lra]. }
  specialize (IH (fun v Hv => H v (or_intror Hv))). lra.
Qed.

(** [L̂ = ln_1p(t̂)] against [L = ln(1 + t)], with [t̂] and [L̂] non-negative. *)
Lemma correction_bound m l : finite m -> (Z.of_nat (length l) <= 1048576)%Z ->
  (forall v, In v l -> finite v /\ B v <= B m /\ exp_far (fst (two_sum64 v (fneg m)))) ->
  let that := lse_total (fold_left Reduce.sum2_step (summands m l) lse_start) in
  let L := ln (1 + tail (B m) l) in
  finite that /\ 0 <= B that /\
  Rabs (B that - tail (B m) l) <= ls_delta * tail (B m) l + INR (length l) * ls_alpha * ls_c /\
  finite (ln1p_entry that) /\ 0 <= B (ln1p_entry that) /\ 0 <= L <= 20 /\
  exists eta, 0 <= eta /\ (1 + u) * eta <= (2 * INR (length l) + 1) * t74 /\
              Rabs (B (ln1p_entry that) - L) <= ls_rel * L + eta.
Proof.
  intros Fm Hk H that L. unfold f64 in *.
  destruct ls_D_ok as [[u0 u1] _]. destruct ls_const as [P0 [R1 [T [T5 T7]]]].
  destruct ls_final_constants as [[d0 d1] [[c0 c1] [[kb0 kb1] [[a0 a1] [[r0 r1] Rel]]]]].
  destruct ls_G_ok as [G0 G1].
  destruct (terms_bound m l Fm H) as [Fs [Len [E1 [E2 [Sg Sg3]]]]].
  assert (Short : (Z.of_nat (length (summands m l)) <= 2097152)%Z).
  { apply Z.le_trans with (Z.of_nat (2 * length l)); [apply Nat2Z.inj_le; exact Len | ].
    rewrite Nat2Z.inj_mul. change (Z.of_nat 2) with 2%Z.
    apply Z.le_trans with (2 * 1048576)%Z; [apply Z.mul_le_mono_nonneg_l; [discriminate | exact Hk] | discriminate]. }
  destruct (stream_bound (summands m l) Fs Short) as [Ft E3].
  change (lse_total (fold_left Reduce.sum2_step (summands m l) lse_start)) with that in Ft, E3.
  set (k := length l) in *. set (t := tail (B m) l) in *.
  assert (t0 : 0 <= t) by apply tail_pos.
  assert (Kb : 0 <= INR k <= 1048576).
  { split; [apply pos_INR | rewrite INR_IZR_INZ; apply IZR_le; exact Hk]. }
  pose proof (combine_bounds k _ _ t (B that) t0 (proj2 Kb) E1 E2 E3) as Diff.
  assert (That0 : 0 <= B that).
  { set (S := Reduce.total (Reduce.values (summands m l))) in *.
    set (A := Reduce.atotal (Reduce.values (summands m l))) in *.
    rewrite (Rabs_pos_eq S Sg) in E3.
    assert (GG : 0 <= ls_G * ls_G) by (apply Rmult_le_pos; lra).
    assert (G2 : ls_G * ls_G <= / 1000000).
    { apply Rle_trans with (/ 1000000 * / 1000000); [apply Rmult_le_compat; lra | lra]. }
    assert (ls_G * ls_G * A <= ls_G * ls_G * (3 * S)) by (apply Rmult_le_compat_l; assumption).
    assert (ls_G * ls_G * (3 * S) <= / 1000000 * (3 * S)) by (apply Rmult_le_compat_r; lra).
    assert (u * S <= / 1000 * S) by (apply Rmult_le_compat_r; lra).
    apply Rabs_le_inv in E3. lra. }
  set (eta := INR k * ls_alpha * ls_c) in *.
  assert (eta0 : 0 <= eta).
  { unfold eta, ls_alpha. repeat apply Rmult_le_pos; lra. }
  assert (etab : eta <= INR k * (151 / 100) * t74).
  { unfold eta, ls_alpha. replace (INR k * (3 / 2 * t74) * ls_c) with (INR k * t74 * (3 / 2 * ls_c)) by ring.
    replace (INR k * (151 / 100) * t74) with (INR k * t74 * (151 / 100)) by ring.
    apply Rmult_le_compat_l; [apply Rmult_le_pos; lra | lra]. }
  assert (etasmall : eta <= / 1000000000).
  { apply Rle_trans with (1 := etab). apply Rle_trans with (1048576 * (151 / 100) * t74).
    - apply Rmult_le_compat_r; [lra | ]. apply Rmult_le_compat_r; lra.
    - unfold ld_t74. interval. }
  assert (kt : 0 <= INR k * t74) by (apply Rmult_le_pos; lra).
  destruct (ln_ratio_bounds t t0) as [Ll Lu]. fold L in Ll, Lu.
  assert (L0 : 0 <= L).
  { apply Rle_trans with (2 := Ll). apply Rmult_le_pos; [exact t0 | left; apply Rinv_0_lt_compat; lra]. }
  assert (Lb : L <= 20).
  { apply Rle_trans with (ln (1 + 1048576)); [ | interval].
    unfold L. apply ln_le; [fold t; lra | ]. apply Rplus_le_compat_l. fold t.
    apply Rle_trans with (INR k); [ | lra]. apply tail_le. intros v Hv. exact (proj1 (proj2 (H v Hv))). }
  set (M := ln (1 + B that)).
  destruct (ln1p_entry_regular that Ft ltac:(lra)) as [Fl [v [Vv Hv]]]. fold M in Hv.
  rewrite (pow2_neg 123) in Hv; change (- Z.of_nat 123)%Z with (-123)%Z in Hv.
  assert (B123 : 0 <= bpow radix2 (-123) <= / 2).
  { split; [apply bpow_ge_0 | ]. change (/ 2) with (bpow radix2 (-1)). apply bpow_le. lia. }
  assert (M0 : 0 <= M) by (unfold M; rewrite <- ln_1; apply ln_le; lra).
  assert (V0 : 0 <= v).
  { pose proof (Rabs_le_inv _ _ Hv) as H2. rewrite (Rabs_pos_eq M M0) in H2.
    assert (bpow radix2 (-123) * M <= / 2 * M) by (apply Rmult_le_compat_r; lra). lra. }
  assert (Corr0 : 0 <= B (ln1p_entry that)).
  { rewrite Vv. apply round_ge_generic; auto with typeclass_instances. apply generic_format_0. }
  (* M against L *)
  set (z := (B that - t) / (1 + t)).
  assert (zb : Rabs z <= ls_delta * L + eta).
  { unfold z, Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ (1 + t))) by (left; apply Rinv_0_lt_compat; lra).
    apply Rle_trans with ((ls_delta * t + eta) * / (1 + t)).
    - apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | exact Diff].
    - replace ((ls_delta * t + eta) * / (1 + t)) with (ls_delta * (t / (1 + t)) + eta * / (1 + t)) by (field; lra).
      apply Rplus_le_compat; [apply Rmult_le_compat_l; lra | ].
      rewrite <- (Rmult_1_r eta) at 2. apply Rmult_le_compat_l; [exact eta0 | ].
      rewrite <- Rinv_1. apply Rinv_le; lra. }
  assert (zs : Rabs z <= ls_delta + / 1000000000).
  { unfold z, Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ (1 + t))) by (left; apply Rinv_0_lt_compat; lra).
    apply Rle_trans with ((ls_delta * t + eta) * / (1 + t)).
    - apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | exact Diff].
    - apply Rmult_le_reg_r with (1 + t); [lra | ]. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
      assert (0 <= / 1000000000 * t) by (apply Rmult_le_pos; lra).
      assert (0 <= ls_delta) by lra. lra. }
  assert (zdom : Rabs z <= ls_delta + / 1000000) by lra.
  assert (ML : Rabs (M - L) <= ls_a * L + eta / (1 - ls_delta - / 1000000)).
  { assert (E : M - L = ln (1 + z)).
    { unfold M, L. fold t. rewrite <- ln_div by lra. f_equal. unfold z. field. lra. }
    rewrite E. assert (Q : Rabs (1 + z - 1) <= Rabs z) by (right; f_equal; ring).
    assert (zlt : Rabs z < 1) by lra.
    apply Rle_trans with (1 := abs_ln_near (1 + z) (Rabs z) Q zlt).
    apply Rle_trans with ((ls_delta * L + eta) / (1 - ls_delta - / 1000000)).
    - unfold Rdiv. apply Rmult_le_compat; [apply Rabs_pos | left; apply Rinv_0_lt_compat; lra | exact zb | apply Rinv_le; lra].
    - right. unfold ls_a. field. lra. }
  set (b := eta / (1 - ls_delta - / 1000000)) in *.
  assert (b0 : 0 <= b) by (apply Rmult_le_pos; [exact eta0 | left; apply Rinv_0_lt_compat; lra]).
  assert (bb : b <= eta * (1 + / 100000)).
  { unfold b, Rdiv. apply Rmult_le_compat_l; [exact eta0 | ].
    apply Rmult_le_reg_r with (1 - ls_delta - / 1000000); [lra | ]. rewrite Rinv_l by lra. lra. }
  destruct (rnd_model v) as [e4 [n4 [He4 [Hn4 M4]]]].
  assert (Vb : Rabs v <= (1 + bpow radix2 (-123)) * Rabs M).
  { replace v with (M + (v - M)) by ring. apply Rle_trans with (1 := Rabs_triang _ _). lra. }
  assert (Mb : Rabs M <= L + (ls_a * L + b)).
  { replace M with (L + (M - L)) by ring. apply Rle_trans with (1 := Rabs_triang _ _).
    rewrite (Rabs_pos_eq L L0). lra. }
  assert (Err : Rabs (B (ln1p_entry that) - L) <= ls_rel * L + ((1 + ld_k_b) * b + t75)).
  { rewrite Vv.
    assert (Step : Rabs (rndF v - L) <= ld_k_b * Rabs M + t75 + (ls_a * L + b)).
    { replace (rndF v - L) with ((v * e4 + n4) + ((v - M) + (M - L))) by (rewrite M4; ring).
      apply Rle_trans with (1 := Rabs_triang _ _).
      apply Rle_trans with ((u * ((1 + bpow radix2 (-123)) * Rabs M) + t75) + (bpow radix2 (-123) * Rabs M + (ls_a * L + b))).
      - apply Rplus_le_compat.
        + apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat; [ | exact Hn4].
          rewrite Rabs_mult, Rmult_comm. apply Rmult_le_compat; try apply Rabs_pos; assumption.
        + apply Rle_trans with (1 := Rabs_triang _ _). apply Rplus_le_compat; assumption.
      - right. unfold ld_k_b. ring. }
    apply Rle_trans with (1 := Step).
    apply Rle_trans with (ld_k_b * (L + (ls_a * L + b)) + t75 + (ls_a * L + b)).
    - assert (ld_k_b * Rabs M <= ld_k_b * (L + (ls_a * L + b))) by (apply Rmult_le_compat_l; lra). lra.
    - right. unfold ls_rel. ring. }
  set (eta' := (1 + ld_k_b) * b + t75) in *.
  assert (e'0 : 0 <= eta') by (unfold eta'; assert (0 <= (1 + ld_k_b) * b) by (apply Rmult_le_pos; lra); lra).
  assert (e'b : (1 + u) * eta' <= (2 * INR k + 1) * t74).
  { assert (S1 : (1 + ld_k_b) * b <= (1 + / 1000000) * (eta * (1 + / 100000))) by (apply Rmult_le_compat; lra).
    assert (S2 : eta' <= 152 / 100 * (INR k * t74) + t75) by (unfold eta'; lra).
    apply Rle_trans with ((1 + / 1000) * (152 / 100 * (INR k * t74) + t75)).
    - apply Rmult_le_compat; unfold u, Reduce.u; lra.
    - rewrite T7. rewrite T7 in kt. lra. }
  repeat (split; [assumption || lra | ]).
  exists eta'. repeat split; assumption.
Qed.

(** §4's bound for a finite [m] and the terms [l] besides it. *)
Lemma finish_bound m l : finite m -> (Z.of_nat (length l) <= 1048576)%Z ->
  (forall v, In v l -> finite v /\ B v <= B m /\ exp_far (fst (two_sum64 v (fneg m)))) ->
  let y := lse_finish m (lse_total (fold_left Reduce.sum2_step (summands m l) lse_start)) in
  let L := ln (1 + tail (B m) l) in
  finite y /\
  Rabs (B y - (B m + L)) <= u * Rabs (B m + L) + (3 + / 256) * u * L + (2 * INR (length l) + 1) * t74.
Proof.
  intros Fm Hk H y L. unfold f64 in *.
  destruct ls_D_ok as [[u0 u1] _]. destruct ls_const as [P0 [R1 [T [T5 T7]]]].
  destruct ls_final_constants as [[d0 d1] [[c0 c1] [[kb0 kb1] [[a0 a1] [[r0 r1] Rel]]]]].
  destruct (correction_bound m l Fm Hk H) as [Ft [_ [Diff [Fl [_ [[L0 Lb] [eta' [e'0 [e'b Err]]]]]]]]].
  fold L in L0, Lb, Err.
  set (k := length l) in *. set (t := tail (B m) l) in *.
  set (that := lse_total (fold_left Reduce.sum2_step (summands m l) lse_start)) in *.
  assert (t0 : 0 <= t) by apply tail_pos.
  assert (Kb : 0 <= INR k <= 1048576).
  { split; [apply pos_INR | rewrite INR_IZR_INZ; apply IZR_le; exact Hk]. }
  assert (kt : 0 <= INR k * t74) by (apply Rmult_le_pos; lra).
  assert (Czero : finite c_zero /\ B c_zero = 0) by (split; [exact c_zero_finite | exact c_zero_val]).
  unfold y, lse_finish.
  change (lse_total (fold_left Reduce.sum2_step (summands m l) lse_start)) with that.
  destruct (lf_eq that c_zero) eqn:Z.
  - apply (lf_eq_ok _ _ Ft (proj1 Czero)) in Z. rewrite (proj2 Czero) in Z.
    rewrite Z in Diff. rewrite Rminus_0_l, Rabs_Ropp, (Rabs_pos_eq t t0) in Diff.
    split; [exact Fm | ].
    replace (B m - (B m + L)) with (- L) by ring. rewrite Rabs_Ropp, (Rabs_pos_eq L L0).
    destruct (ln_ratio_bounds t t0) as [_ Lu]. fold L in Lu.
    assert (tb : t <= (151 / 100 * (1 + / 100000)) * (INR k * t74)).
    { assert (INR k * ls_alpha * ls_c <= INR k * t74 * (151 / 100)).
      { unfold ls_alpha. replace (INR k * (3 / 2 * t74) * ls_c) with (INR k * t74 * (3 / 2 * ls_c)) by ring.
        apply Rmult_le_compat_l; lra. }
      assert (t * (1 - / 1000000) <= INR k * t74 * (151 / 100)).
      { assert (ls_delta * t <= / 1000000 * t) by (apply Rmult_le_compat_r; lra). lra. }
      lra. }
    assert (0 <= u * Rabs (B m + L)) by (apply Rmult_le_pos; [lra | apply Rabs_pos]).
    assert (0 <= (3 + / 256) * u * L) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra | exact L0]).
    lra.
  - assert (Small : Rabs (B (ln1p_entry that)) <= 100).
    { replace (B (ln1p_entry that)) with (L + (B (ln1p_entry that) - L)) by ring.
      apply Rle_trans with (1 := Rabs_triang _ _). rewrite (Rabs_pos_eq L L0).
      assert (ls_rel * L <= / 1000000 * 20) by (apply Rmult_le_compat; lra).
      assert (eta' <= / 2).
      { apply Rle_trans with ((1 + u) * eta').
        - rewrite <- (Rmult_1_l eta') at 1. apply Rmult_le_compat_r; lra.
        - apply Rle_trans with (1 := e'b). apply Rle_trans with ((2 * 1048576 + 1) * t74).
          + apply Rmult_le_compat_r; lra.
          + unfold ld_t74. interval. }
      lra. }
    destruct (add_finite m (ln1p_entry that) Fm Fl Small) as [Fy Vy].
    split; [exact Fy | ]. rewrite Vy.
    set (lh := B (ln1p_entry that)) in *.
    pose proof (Reduce.plus_error_u (B m) lh (B_fmt m) (B_fmt _)) as A.
    replace (rndF (B m + lh) - (B m + L)) with ((rndF (B m + lh) - (B m + lh)) + (lh - L)) by ring.
    apply Rle_trans with (1 := Rabs_triang _ _).
    assert (S : Rabs (B m + lh) <= Rabs (B m + L) + Rabs (lh - L)).
    { replace (B m + lh) with ((B m + L) + (lh - L)) by ring. apply Rabs_triang. }
    assert (uS : u * Rabs (B m + lh) <= u * (Rabs (B m + L) + Rabs (lh - L)))
      by (apply Rmult_le_compat_l; lra).
    assert (K : (1 + u) * Rabs (lh - L) <= (3 + / 256) * u * L + (2 * INR k + 1) * t74).
    { apply Rle_trans with ((1 + u) * (ls_rel * L + eta')); [apply Rmult_le_compat_l; lra | ].
      replace ((1 + u) * (ls_rel * L + eta')) with (((1 + u) * ls_rel) * L + (1 + u) * eta') by ring.
      apply Rplus_le_compat; [apply Rmult_le_compat_r; assumption | exact e'b]. }
    lra.
Qed.

(** §4: the bound, for up to [2^20 + 1] finite elements. [m] is a maximum of
    the finite elements, so [y - m] is the document's [L], and [k] is the
    number of finite elements less one. *)
Definition lse_exact (x : list f64) : R := ln (mass (finites x)).

Theorem log_sum_exp_bounded x m : Forall elem x -> In m x -> finite m ->
  (forall v, In v x -> finite v -> B v <= B m) ->
  (Z.of_nat (length (finites x)) <= 1048577)%Z ->
  (forall top v, In top x -> In v x -> finite top -> finite v -> B top = B m ->
     exp_far (fst (two_sum64 v (fneg top)))) ->
  let y := lse_exact x in
  let k := Nat.pred (length (finites x)) in
  finite (log_sum_exp x) /\
  Rabs (B (log_sum_exp x) - y)
    <= u * Rabs y + (3 + / 256) * u * (y - B m) + (2 * INR k + 1) * t74.
Proof.
  intros Hx Im Fm Max Hn Far y k.
  destruct (shift_max x Hx (ex_intro _ m (conj Im Fm))) as [top [j [E [Ft [Hj Mt]]]]].
  assert (It : In top x) by (apply nth_error_In with j; exact Hj).
  assert (Eq : B top = B m) by (apply Rle_antisym; [apply Max; assumption | apply Mt; assumption]).
  destruct (split_at x top Ft 0%nat j (Nat.le_0_l j) ltac:(rewrite Nat.sub_0_r; exact Hj)) as [Ms Ls].
  set (l := others x 0 j) in *.
  assert (Kl : k = length l) by (unfold k; rewrite Ls; reflexivity).
  assert (Y : y = B top + ln (1 + tail (B top) l)).
  { unfold y, lse_exact. rewrite Ms, (mass_tail (B top) l).
    replace (exp (B top) + exp (B top) * tail (B top) l) with (exp (B top) * (1 + tail (B top) l)) by ring.
    pose proof (tail_pos (B top) l). rewrite ln_mult, ln_exp by (try apply exp_pos; lra). reflexivity. }
  assert (Terms : forall v, In v l -> finite v /\ B v <= B top /\ exp_far (fst (two_sum64 v (fneg top)))).
  { intros v Hv. destruct (others_in x 0 j v Hv) as [Iv Fv].
    split; [exact Fv | split; [apply Mt; assumption | apply Far; assumption]]. }
  assert (Short : (Z.of_nat (length l) <= 1048576)%Z).
  { apply Z.succ_le_mono. rewrite <- Nat2Z.inj_succ.
    apply Z.le_trans with (Z.of_nat (length (finites x))); [apply Nat2Z.inj_le; rewrite Ls; apply le_n | exact Hn]. }
  destruct (finish_bound top l Ft Short Terms) as [Fy Bd].
  rewrite log_sum_exp_general. unfold lse_general. rewrite E, (lse_terms_sum x top Hx). fold l.
  split; [exact Fy | ]. rewrite Kl, Y, <- Eq.
  replace (B top + ln (1 + tail (B top) l) - B top) with (ln (1 + tail (B top) l)) by ring.
  exact Bd.
Qed.

(** A single finite element among any [-∞] is returned exactly, [-0] included. *)
Theorem log_sum_exp_single x m : Forall elem x -> finites x = [m] -> log_sum_exp x = m.
Proof.
  intros Hx One.
  assert (Im : In m x /\ finite m).
  { assert (In m (finites x)) by (rewrite One; left; reflexivity). apply filter_In in H. exact H. }
  destruct Im as [Im Fm].
  destruct (shift_max x Hx (ex_intro _ m (conj Im Fm))) as [top [j [E [Ft [Hj _]]]]].
  assert (It : top = m).
  { assert (In top (finites x)) by (apply filter_In; split; [apply nth_error_In with j; exact Hj | exact Ft]).
    rewrite One in H. destruct H as [H | []]. symmetry. exact H. }
  destruct (split_at x top Ft 0%nat j (Nat.le_0_l j) ltac:(rewrite Nat.sub_0_r; exact Hj)) as [_ Ls].
  rewrite One in Ls. cbn [length] in Ls.
  assert (Nil : others x 0 j = []) by (destruct (others x 0 j); [reflexivity | discriminate]).
  rewrite log_sum_exp_general. unfold lse_general. rewrite E, (lse_terms_sum x top Hx), Nil.
  cbn [summands flat_map fold_left]. unfold lse_finish. rewrite total_start, zero_is_zero. exact It.
Qed.

(** * [log_sum_exp_and_normalize] *)

Inductive norm_error := InvalidWeight (i : nat) | ZeroMass | Unrepresentable (i : nat).

(** One pair; [exp_slice] and [ln_1p_slice] are the scalar functions in the
    scalar build. *)
Definition and_normalize (a b : f64) : f64 * (norm_error + f64 * f64) :=
  let hi := flt a b in
  let top := if hi then b else a in
  let low := if hi then a else b in
  let '(d, dl) := two_sum64 low (fneg top) in
  let e := exp_entry d in
  let t := lse_total (lse_add lse_start e dl) in
  let p_hi := fneg (ln1p_entry e) in
  (match shift [a; b] with inl y => y | inr (m, _) => lse_finish m t end,
   if is_nan 53 1024 a || lf_eq a ld_inf then inl (InvalidWeight 0)
   else if is_nan 53 1024 b || lf_eq b ld_inf then inl (InvalidWeight 1)
   else if lf_eq top lf_neg_inf then inl ZeroMass
   else if is_finite 53 1024 low && lf_eq d lf_neg_inf then inl (Unrepresentable (if hi then 0 else 1))
   else inr (if hi then (fadd d p_hi, p_hi) else (p_hi, fadd d p_hi))).

(** The log-sum is [log_sum_exp]'s, bit for bit. *)
Theorem and_normalize_sum a b : fst (and_normalize a b) = log_sum_exp [a; b].
Proof.
  cbn [log_sum_exp]. rewrite pair_is_general.
  destruct neg_inf_facts as [Nn [Np [Nq Nl]]].
  unfold and_normalize, lse_general.
  destruct (two_sum64 (if flt a b then a else b) (fneg (if flt a b then b else a))) as [d dl] eqn:TS.
  cbn [fst]. destruct (shift [a; b]) as [y | [m j]] eqn:S; [reflexivity | ].
  f_equal. f_equal.
  (* shift's maximum is the pair's, and its position is the other one *)
  unfold shift in S. cbn [shift_from] in S.
  destruct (is_nan 53 1024 a) eqn:Na; [discriminate | ].
  destruct (lf_eq a ld_inf) eqn:Ia.
  { destruct (is_nan 53 1024 b); [discriminate | ]. destruct (lf_eq b ld_inf); [discriminate | ].
    destruct (flt lf_neg_inf b); discriminate. }
  destruct (is_nan 53 1024 b) eqn:Nb; [destruct (flt lf_neg_inf a); discriminate | ].
  destruct (lf_eq b ld_inf) eqn:Ib; [destruct (flt lf_neg_inf a); discriminate | ].
  assert (Ea : elem a).
  { destruct (inf_cases a Na) as [H | [H | H]]; [left; exact H | | right; rewrite neg_inf_is; exact H].
    rewrite H, <- pos_inf_is, (proj2 pos_inf_facts) in Ia. discriminate. }
  assert (Eb : elem b).
  { destruct (inf_cases b Nb) as [H | [H | H]]; [left; exact H | | right; rewrite neg_inf_is; exact H].
    rewrite H, <- pos_inf_is, (proj2 pos_inf_facts) in Ib. discriminate. }
  destruct Ea as [Fa | ->].
  - rewrite (flt_from_neg a Fa) in S. destruct Eb as [Fb | ->].
    + destruct (flt a b) eqn:Lt; injection S as <- <-; cbn [lse_terms Nat.eqb orb].
      * rewrite (eq_neg_finite a Fa), TS. reflexivity.
      * rewrite (eq_neg_finite b Fb), TS. reflexivity.
    + rewrite (flt_to_neg a Na) in S, TS. injection S as <- <-. cbn [lse_terms Nat.eqb orb]. rewrite Nq.
      assert (D : exp_entry d = c_zero).
      { assert (Z : d = lf_neg_inf).
        { change d with (fst (d, dl)). rewrite <- TS.
          destruct a as [s | s | | s mm ee Hh]; try discriminate Fa; destruct s; vm_compute; reflexivity. }
        rewrite Z. vm_compute. reflexivity. }
      rewrite D. reflexivity.
  - rewrite Nl in S. destruct Eb as [Fb | ->].
    + rewrite (flt_from_neg b Fb) in S, TS. injection S as <- <-. cbn [lse_terms Nat.eqb orb]. rewrite Nq.
      assert (D : exp_entry d = c_zero).
      { assert (Z : d = lf_neg_inf).
        { change d with (fst (d, dl)). rewrite <- TS.
          destruct b as [s | s | | s mm ee Hh]; try discriminate Fb; destruct s; vm_compute; reflexivity. }
        rewrite Z. vm_compute. reflexivity. }
      rewrite D. reflexivity.
    + rewrite Nl in S. discriminate.
Qed.

(** The refusals of §1. *)
Theorem and_normalize_invalid_first a b : is_nan 53 1024 a = true \/ a = ld_inf ->
  snd (and_normalize a b) = inl (InvalidWeight 0).
Proof.
  intros H. unfold and_normalize. destruct (two_sum64 _ _) as [d dl]. cbn [snd].
  assert (E : is_nan 53 1024 a || lf_eq a ld_inf = true).
  { destruct H as [-> | ->]; [reflexivity | rewrite (proj2 pos_inf_facts); apply orb_true_r]. }
  rewrite E. reflexivity.
Qed.

Theorem and_normalize_invalid_second a b : elem a -> is_nan 53 1024 b = true \/ b = ld_inf ->
  snd (and_normalize a b) = inl (InvalidWeight 1).
Proof.
  intros Ea H. destruct neg_inf_facts as [Nn [Np _]].
  unfold and_normalize. destruct (two_sum64 _ _) as [d dl]. cbn [snd].
  assert (E : is_nan 53 1024 a || lf_eq a ld_inf = false).
  { destruct Ea as [Fa | ->]; [rewrite (finite_not_nan a Fa), (eq_pos_finite a Fa); reflexivity | rewrite Nn, Np; reflexivity]. }
  assert (E' : is_nan 53 1024 b || lf_eq b ld_inf = true).
  { destruct H as [-> | ->]; [reflexivity | rewrite (proj2 pos_inf_facts); apply orb_true_r]. }
  rewrite E, E'. reflexivity.
Qed.

Theorem and_normalize_zero_mass : snd (and_normalize lf_neg_inf lf_neg_inf) = inl ZeroMass.
Proof. vm_compute. reflexivity. Qed.

Theorem and_normalize_zero_subtrahend a : finite a ->
  snd (and_normalize a lf_neg_inf) = inr (b64_of_bits 9223372036854775808, lf_neg_inf) /\
  snd (and_normalize lf_neg_inf a) = inr (lf_neg_inf, b64_of_bits 9223372036854775808).
Proof.
  intros Fa. destruct neg_inf_facts as [Nn [Np [Nq Nl]]].
  assert (Na : is_nan 53 1024 a = false) by (apply finite_not_nan; exact Fa).
  assert (Gap : fst (two_sum64 lf_neg_inf (fneg a)) = lf_neg_inf).
  { destruct a as [s | s | | s mm ee Hh]; try discriminate Fa; destruct s; vm_compute; reflexivity. }
  assert (E : exp_entry lf_neg_inf = c_zero) by (vm_compute; reflexivity).
  assert (P : fneg (ln1p_entry c_zero) = b64_of_bits 9223372036854775808) by (vm_compute; reflexivity).
  assert (Q : fadd lf_neg_inf (b64_of_bits 9223372036854775808) = lf_neg_inf) by (vm_compute; reflexivity).
  assert (Low : is_finite 53 1024 lf_neg_inf = false) by (vm_compute; reflexivity).
  split; unfold and_normalize.
  - rewrite (flt_to_neg a Na). destruct (two_sum64 lf_neg_inf (fneg a)) as [d dl]. cbn [fst] in Gap. subst d.
    cbn [snd]. rewrite Na, (eq_pos_finite a Fa), Nn, Np, (eq_neg_finite a Fa), Low. cbn [orb andb].
    rewrite E, P, Q. reflexivity.
  - rewrite (flt_from_neg a Fa). destruct (two_sum64 lf_neg_inf (fneg a)) as [d dl]. cbn [fst] in Gap. subst d.
    cbn [snd]. rewrite Na, (eq_pos_finite a Fa), Nn, Np, (eq_neg_finite a Fa), Low. cbn [orb andb].
    rewrite E, P, Q. reflexivity.
Qed.

(** A finite gap, or one that overflowed downward. *)
Lemma gap_cases low top : finite low -> finite top -> B low <= B top ->
  let d := fst (two_sum64 low (fneg top)) in
  (finite d /\ B d <= 0) \/ d = lf_neg_inf.
Proof.
  intros Fl Ft Le d.
  assert (Exact : forall dh dl, two_sum64 low (fneg top) = (dh, dl) -> finite dh -> B dh = rndF (B low - B top) ->
                  finite dh /\ B dh <= 0).
  { intros dh dl _ Fd Vd. split; [exact Fd | ]. rewrite Vd.
    apply round_le_generic; auto with typeclass_instances; [apply generic_format_0 | lra]. }
  assert (Cases : Rabs (B top) <= bpow radix2 1020 /\ Rabs (B low) <= bpow radix2 1020 \/
                  B low = B top \/ B low < B top /\ bpow radix2 966 <= B top - B low).
  { destruct (Rle_or_lt (Rabs (B top)) (bpow radix2 1020)) as [Hm | Hm];
      [destruct (Rle_or_lt (Rabs (B low)) (bpow radix2 1020)) as [Hv | Hv]; [left; split; assumption | ] | ];
      (destruct (Req_dec (B low) (B top)) as [Q | Q]; [right; left; exact Q | right; right; split; [lra | ]];
       rewrite <- (Rabs_pos_eq (B top - B low)) by lra).
    - rewrite Rabs_minus_sym. apply huge_gap; [apply B_fmt | apply B_fmt | exact Hv | exact Q].
    - apply huge_gap; [apply B_fmt | apply B_fmt | exact Hm | lra]. }
  destruct Cases as [[Hm Hv] | [Q | [Lt Gap]]].
  - left. pose proof (reduction_exact top low Ft Fl Hm Hv) as R. unfold d.
    destruct (two_sum64 low (fneg top)) as [dh dl] eqn:T. cbn [fst].
    destruct R as [Fd [_ [Vd _]]]. exact (Exact dh dl eq_refl Fd Vd).
  - left. pose proof (equal_reduction low top Fl Ft Q) as R. unfold d.
    destruct (two_sum64 low (fneg top)) as [dh dl]. cbn [fst].
    destruct R as [Fd [_ [Vd _]]]. split; [exact Fd | lra].
  - pose proof (huge_difference top low Ft Fl Lt Gap) as H. cbv zeta in H. fold d in H.
    destruct H as [[Fd Vd] | Inf]; [left; split; [exact Fd | ] | right; rewrite neg_inf_is; exact Inf].
    pose proof (bpow_ge_0 radix2 966). lra.
Qed.

(** Two finite entries: an overflowed gap is refused; otherwise
    [p[hi] = -ln_1p(exp(d))], [p[lo] = d + p[hi]], and [p[lo] <= p[hi] <= 0]. *)
Theorem and_normalize_finite a b : finite a -> finite b ->
  let hi := flt a b in
  let top := if hi then b else a in
  let low := if hi then a else b in
  let d := fst (two_sum64 low (fneg top)) in
  exp_far d ->
  (d = lf_neg_inf /\ snd (and_normalize a b) = inl (Unrepresentable (if hi then 0 else 1))) \/
  (finite d /\
   let p_hi := fneg (ln1p_entry (exp_entry d)) in
   let p_lo := fadd d p_hi in
   snd (and_normalize a b) = inr (if hi then (p_lo, p_hi) else (p_hi, p_lo)) /\
   finite p_hi /\ finite p_lo /\ B p_lo <= B p_hi <= 0).
Proof.
  intros Fa Fb hi top low d Far.
  assert (Ft : finite top) by (unfold top; destruct hi; assumption).
  assert (Fl : finite low) by (unfold low; destruct hi; assumption).
  assert (Le : B low <= B top).
  { unfold low, top, hi. destruct (flt a b) eqn:E.
    - apply (flt_true _ _ Fa Fb) in E. lra.
    - apply (flt_false _ _ Fa Fb) in E. exact E. }
  assert (Res : snd (and_normalize a b)
    = if lf_eq d lf_neg_inf then inl (Unrepresentable (if hi then 0 else 1))
      else inr (if hi then (fadd d (fneg (ln1p_entry (exp_entry d))), fneg (ln1p_entry (exp_entry d)))
                else (fneg (ln1p_entry (exp_entry d)), fadd d (fneg (ln1p_entry (exp_entry d)))))).
  { unfold and_normalize. cbv delta [d low top hi].
    assert (Fa' : is_finite 53 1024 a = true) by exact Fa.
    assert (Fb' : is_finite 53 1024 b = true) by exact Fb.
    destruct (flt a b).
    - destruct (two_sum64 a (fneg b)) as [dh dl]. cbn [fst snd].
      rewrite (finite_not_nan a Fa), (finite_not_nan b Fb), (eq_pos_finite a Fa), (eq_pos_finite b Fb),
        (eq_neg_finite b Fb), Fa'. reflexivity.
    - destruct (two_sum64 b (fneg a)) as [dh dl]. cbn [fst snd].
      rewrite (finite_not_nan a Fa), (finite_not_nan b Fb), (eq_pos_finite a Fa), (eq_pos_finite b Fb),
        (eq_neg_finite a Fa), Fb'. reflexivity. }
  rewrite Res. destruct neg_inf_facts as [_ [_ [Nq _]]].
  assert (G : (finite d /\ B d <= 0) \/ d = lf_neg_inf) by exact (gap_cases low top Fl Ft Le).
  destruct G as [[Fd Dle] | Inf].
  2: { left. split; [exact Inf | ]. rewrite Inf, Nq. reflexivity. }
  right. split; [exact Fd | ]. cbv zeta. rewrite (eq_neg_finite d Fd).
  split; [reflexivity | ].
  assert (Below : B d < B c_x_overflow).
  { rewrite c_x_overflow_val. assert (0 < 6243314768165360 / 2 ^ 43) by interval. lra. }
  destruct (exp_entry_finite d Fd) as [_ V].
  { intros [K _]. exact (Far Fd K). }
  destruct (V Below) as [Fe Ve]. set (e := exp_entry d) in *.
  assert (E0 : 0 <= B e).
  { rewrite Ve. apply round_ge_generic; auto with typeclass_instances; [apply generic_format_0 | left; apply exp_pos]. }
  assert (E1 : B e <= 1).
  { rewrite Ve. apply round_le_generic; auto with typeclass_instances.
    - change 1 with (bpow radix2 0). apply generic_format_bpow. unfold FLT_exp, emin, prec. lia.
    - rewrite <- exp_0. destruct (Rle_lt_or_eq_dec _ _ Dle) as [K | K]; [left; apply exp_increasing; exact K | rewrite K; apply Rle_refl]. }
  destruct (ln1p_entry_regular e Fe ltac:(lra)) as [Fln [v [Vv Hv]]].
  rewrite (pow2_neg 123) in Hv; change (- Z.of_nat 123)%Z with (-123)%Z in Hv.
  set (M := ln (1 + B e)) in *.
  assert (M0 : 0 <= M) by (unfold M; rewrite <- ln_1; apply ln_le; lra).
  assert (M1 : M <= 1) by (unfold M; pose proof (ln_upper (1 + B e) ltac:(lra)); lra).
  assert (B123 : 0 <= bpow radix2 (-123) <= / 2).
  { split; [apply bpow_ge_0 | ]. change (/ 2) with (bpow radix2 (-1)). apply bpow_le. lia. }
  rewrite (Rabs_pos_eq M M0) in Hv. apply Rabs_le_inv in Hv.
  assert (Small : bpow radix2 (-123) * M <= / 2 * M) by (apply Rmult_le_compat_r; lra).
  assert (V0 : 0 <= v) by lra. assert (V2 : v <= 2) by lra.
  assert (Lb : 0 <= B (ln1p_entry e) <= 2).
  { rewrite Vv. split.
    - apply round_ge_generic; auto with typeclass_instances. apply generic_format_0.
    - apply round_le_generic; auto with typeclass_instances.
      change 2 with (bpow radix2 1). apply generic_format_bpow. unfold FLT_exp, emin, prec. lia. }
  set (p := fneg (ln1p_entry e)).
  assert (Fp : finite p) by (unfold p, fneg, b64_opp; rewrite is_finite_Bopp; exact Fln).
  assert (Vp : B p = - B (ln1p_entry e)) by (unfold p, fneg, b64_opp; apply B2R_Bopp).
  destruct (add_finite d p Fd Fp) as [Fs Vs].
  { rewrite Vp, Rabs_Ropp, Rabs_pos_eq; lra. }
  split; [exact Fp | split; [exact Fs | split; [ | lra]]].
  rewrite Vs. apply round_le_generic; auto with typeclass_instances; [apply B_fmt | lra].
Qed.
