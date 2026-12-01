(** The stored rules against the exact Gauss-Legendre rules, rule by rule
    ([BvnGauss.v]): the nodes the low-correlation proofs and the panel proofs assume
    exist, their abscissas roots of [P_n] and their weights the Gauss weights. The
    checks run on the stored bits of [BvnTables.v]. *)
From Coq Require Import Reals ZArith Lia Lra Psatz List.
Import ListNotations.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Interval Require Import Tactic.
From Binary64 Require Import Binary64Add IEEE64 IEEE64Add.
Require Import BvnKernel BvnTables BvnLift BvnRule BvnData BvnRules BvnBudget BvnRefineLow BvnGauss.
Require BvnHighAssembly BvnHighRound BvnHighJoin.
Open Scope R_scope.

(** * The low-correlation rules *)

(** A node of the exact [n]-point rule. *)
Definition gauss_node (n : nat) (nd : NodeS) : Prop :=
  fst (leg n (nxs nd)) = 0 /\ nW nd = gw n (nxs nd).

Definition low_table (n : nat) (A : R) (xs ws : list Z) (dats : list Dat) (Kh : R) : Prop :=
  exists nodes, nodes_match Kh (combine xs ws) nodes /\
    List.Forall2 (ok A Kh) nodes dats /\ List.Forall (gauss_node n) nodes.

Lemma low_nil n A Kh : exists nodes, nodes_match Kh [] nodes /\
  List.Forall2 (ok A Kh) nodes [] /\ List.Forall (gauss_node n) nodes.
Proof. exists []. repeat split; constructor. Qed.

(** One stored abscissa and weight: its positive node and its mirror. *)
Lemma low_cons n A Kh xz wz r d1 d2 ds m wl wh :
  low_data n xz wz = Some (m, wl, wh) ->
  dat_ok A d1 -> dat_ok A d2 ->
  dtaulo d1 <= (unit m + 1) / 2 -> (unit (m + wd) + 1) / 2 <= dtauhi d1 ->
  dtaulo d2 <= (1 - unit (m + wd)) / 2 -> (1 - unit m) / 2 <= dtauhi d2 ->
  / 4096 <= unit wl -> unit wh <= dwhi d1 -> unit wh <= dwhi d2 ->
  (exists nodes, nodes_match Kh r nodes /\ List.Forall2 (ok A Kh) nodes ds /\ List.Forall (gauss_node n) nodes) ->
  exists nodes, nodes_match Kh ((xz, wz) :: r) nodes /\
    List.Forall2 (ok A Kh) nodes (d1 :: d2 :: ds) /\ List.Forall (gauss_node n) nodes.
Proof.
  intros D O1 O2 L1 U1 L2 U2 Wl W1 W2 [nodes [Hm [Ho Hg]]].
  destruct (low_data_ok n xz wz m wl wh D) as [x [[Hr [_ [Rx Rw]]] [Hx [Hb Hw]]]].
  set (w := gw n x) in *.
  set (xh := B (aw xz)) in *. set (wh' := B (aw wz)) in *.
  set (p := mkN 1 x xh w wh' (rndF (wh' * Kh))).
  set (q := mkN (-1) x xh w wh' (rndF (wh' * Kh))).
  exists (p :: q :: nodes). split; [| split].
  - cbn [nodes_match]. split; [| split; [| exact Hm]]; repeat split.
  - constructor; [| constructor; [| exact Ho]]; (split; [| assumption]);
      unfold node_enc, tau_of; cbn [nsgn nxs nxh nW nwh nkw p q];
      (split; [lra |]); (split; [exact Hx |]); (split; [lra |]);
      (split; [symmetry; exact Rx |]); (split; [lra |]); (split; [symmetry; exact Rw | reflexivity]).
  - constructor; [| constructor; [| exact Hg]]; split; [exact Hr | reflexivity | exact Hr | reflexivity].
Qed.

Ltac bound := cbn [dtaulo dtauhi dwhi]; unfold unit, wd, Er, E, Ex; interval with (i_prec 200).

Ltac low_step :=
  match goal with
  | |- context [nodes_match _ ((?xz, ?wz) :: _)] =>
      match goal with |- context [gauss_node ?n] =>
      let v := eval vm_compute in (low_data n xz wz) in
      match v with
      | Some (?m, ?wl, ?wh) =>
          eapply (low_cons n _ _ xz wz _ _ _ _ m wl wh);
          [ vm_cast_no_check (eq_refl v)
          | eapply Forall_inv; eassumption
          | eapply Forall_inv, Forall_inv_tail; eassumption
          | bound | bound | bound | bound | bound | bound | bound
          | match goal with H : List.Forall (dat_ok _) (_ :: _ :: _) |- _ =>
              apply Forall_inv_tail, Forall_inv_tail in H end ]
      end
      end
  end.

Ltac low_all dats ok_all :=
  unfold low_table, dats; pose proof ok_all as Hall; unfold dats in Hall;
  repeat match goal with |- context [combine ?a ?b] =>
    let c := eval vm_compute in (combine a b) in change (combine a b) with c end;
  repeat low_step; apply low_nil.

Theorem low_table_6 Kh : low_table 6 A6 gl6_x gl6_w dats_6 Kh.
Proof. low_all dats_6 dat_ok_6. Qed.
Theorem low_table_8 Kh : low_table 8 A8 gl8_x gl8_w dats_8 Kh.
Proof. low_all dats_8 dat_ok_8. Qed.
Theorem low_table_12 Kh : low_table 12 A12 gl12_x gl12_w dats_12 Kh.
Proof. low_all dats_12 dat_ok_12. Qed.
Theorem low_table_14 Kh : low_table 14 A14 gl14_x gl14_w dats_14 Kh.
Proof. low_all dats_14 dat_ok_14. Qed.
Theorem low_table_20 Kh : low_table 20 A20 gl20_x gl20_w dats_20 Kh.
Proof. low_all dats_20 dat_ok_20. Qed.
Theorem low_table_24 Kh : low_table 24 A24 gl24_x gl24_w dats_24 Kh.
Proof. low_all dats_24 dat_ok_24. Qed.

(** * The panel rules *)

(** A node of the exact [n]-point rule as the panels use it: a root [t], the unit square
    of [t] or of its mirror, and the root's weight. *)
Definition gauss_panel (n : nat) (e : R * R) : Prop :=
  exists t s, (s = 1 \/ s = -1) /\ fst (leg n t) = 0 /\ fst e = square (s * t) /\ snd e = gw n t.

Definition near_list (n : nat) (stored : list (f64 * f64)) (e : list (R * R)) : Prop :=
  List.Forall2 BvnHighJoin.node_near (map (fun xw => (B (fst xw), B (snd xw))) stored) e
  /\ List.Forall (gauss_panel n) e.

Definition mass (e : list (R * R)) : R := BvnHighSum.ssum (map snd e).

Lemma near_one x w y : 1 / 4 <= x <= 1 -> 1 / 1000 <= w <= 1 / 2 -> rndF x = y -> forall wz, rndF w = wz ->
  BvnHighJoin.node_near (y, wz) (x, w).
Proof.
  intros Hx Hw <- wz <-. unfold BvnHighJoin.node_near. cbn [fst snd].
  assert (R : forall v, 1 / 1000 <= v -> BvnHighRound.rel v (rndF v) BvnHighRound.u).
  { intros v Hv. unfold BvnHighRound.rel. rewrite (Rabs_pos_eq v) by lra.
    pose proof (BvnHighRound.rnd_rel_big v) as H. rewrite (Rabs_pos_eq v) in H by lra.
    apply H. apply Rle_trans with (bpow radix2 (-10)); [apply bpow_le; lia |].
    change (bpow radix2 (-10)) with (/ 1024). lra. }
  repeat split; try (apply R; lra); lra.
Qed.

(** The rules with their weights summing to at most [m] units. *)
Definition bounded (n : nat) (stored : list (f64 * f64)) (total : R) : Prop :=
  exists e, near_list n stored e /\ mass e <= total.

Lemma bounded_nil n : bounded n [] 0.
Proof. exists []. split; [split; constructor | unfold mass; simpl; lra]. Qed.

Lemma bounded_cons n xp xm wz m wl wh stored total :
  panel_data n xp xm wz = Some (m, wl, wh) ->
  1 / 1000 <= unit wl -> unit wh <= 1 / 2 ->
  bounded n stored total ->
  bounded n ((aw xp, aw wz) :: (aw xm, aw wz) :: stored) (2 * unit wh + total).
Proof.
  intros D Wl Wh [e [[Hn Hg] Hs]].
  destruct (panel_data_ok n xp xm wz m wl wh D) as [t [Hr [Ht [Rp [Rm [Rw Hw]]]]]].
  exists ((square t, gw n t) :: (square (- t), gw n t) :: e). split; [split |].
  - cbn [map fst snd]. constructor; [| constructor; [| exact Hn]].
    + apply near_one; [| lra | exact Rp | exact Rw]. unfold square. nra.
    + apply near_one; [| lra | exact Rm | exact Rw]. unfold square. nra.
  - constructor; [| constructor; [| exact Hg]].
    + exists t, 1. cbn [fst snd]. rewrite Rmult_1_l. auto.
    + exists t, (-1). cbn [fst snd]. replace (-1 * t) with (- t) by ring. auto.
  - unfold mass in *. cbn [map snd BvnHighSum.ssum]. lra.
Qed.

Lemma bounded_centre n wz wl wh :
  centre_data n wz = Some (wl, wh) -> 1 / 1000 <= unit wl -> unit wh <= 1 / 2 ->
  bounded n [(kcentre_square, aw wz)] (unit wh).
Proof.
  intros D Wl Wh. destruct (centre_data_ok n wz wl wh D) as [Hr [Rw Hw]].
  exists [(square 0, gw n 0)]. split; [split |].
  - cbn [map fst snd]. constructor; [| constructor].
    assert (S : square 0 = 9 / 16) by (unfold square; field).
    apply near_one; [rewrite S; lra | lra | | exact Rw].
    assert (K : B kcentre_square = 9 / 16) by exact (proj1 (proj2 exb_kcentre_square)).
    rewrite S, <- K. apply round_generic; [apply valid_rnd_N | apply B_fmt].
  - constructor; [| constructor]. exists 0, 1. cbn [fst snd]. rewrite Rmult_1_l. auto.
  - unfold mass. cbn [map snd BvnHighSum.ssum]. lra.
Qed.

Lemma bounded_weaken n stored t t' : bounded n stored t -> t <= t' -> bounded n stored t'.
Proof. intros [e [H1 H2]] H. exists e. split; [exact H1 | lra]. Qed.

Ltac panel_step :=
  match goal with
  | |- bounded ?n ((aw ?xp, aw ?wz) :: (aw ?xm, aw ?wz) :: _) _ =>
      let v := eval vm_compute in (panel_data n xp xm wz) in
      match v with
      | Some (?m, ?wl, ?wh) =>
          eapply (bounded_cons n xp xm wz m wl wh);
          [ vm_cast_no_check (eq_refl v) | bound | bound | ]
      end
  end.

Ltac panel_end :=
  match goal with
  | |- bounded ?n [(kcentre_square, aw ?wz)] _ =>
      let v := eval vm_compute in (centre_data n wz) in
      match v with
      | Some (?wl, ?wh) =>
          eapply (bounded_centre n wz wl wh); [ vm_cast_no_check (eq_refl v) | bound | bound ]
      end
  | |- bounded ?n [] _ => apply bounded_nil
  end.

Theorem panel_table (wide : bool) :
  bounded (if wide then 16 else 15)%nat (panel_nodes (panel_rule_of wide)) (2001 / 1000).
Proof.
  destruct wide; unfold panel_rule_of, panel_nodes, gl16_w, gl16_xp, gl16_xm, gl15_w, gl15_xp, gl15_xm, gl15_w0;
    cbn [combine flat_map app].
  all: eapply bounded_weaken; [ repeat panel_step; panel_end | bound ].
Qed.

(** The exact panel rules: the panels' table hypothesis holds of nodes that are roots of
    [P_16] and [P_15] with their Gauss weights. *)
Theorem panel_tables : exists exact : bool -> list (R * R),
  BvnHighJoin.table_near exact /\
  forall wide : bool, List.Forall (gauss_panel (if wide then 16 else 15)%nat) (exact wide).
Proof.
  destruct (panel_table true) as [e1 [[A1 G1] S1]]. destruct (panel_table false) as [e0 [[A0 G0] S0]].
  exists (fun wide : bool => if wide then e1 else e0). split.
  - intros [|]; split; assumption.
  - intros [|]; assumption.
Qed.
