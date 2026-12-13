(** The bivariate normal's published error values ([BvnErrorKernel], transcribed from
    crates/morphiq-numerics/src/bivariate_normal/mod.rs): the returned value is at least
    the proved bound of the regime the correlation selects and at most
    [ABSOLUTE_ERROR_BOUND], the table's bound is the free function's, and the NaN rule. *)
From Coq Require Import Reals ZArith Lia Lra Psatz Bool List.
Import ListNotations.
From Flocq Require Import Core IEEE754.Binary IEEE754.Bits.
From Binary64 Require Import IEEE64 IEEE64Add Encodings.
Require Import BvnKernel BvnTables BvnErrorKernel.
Require BvnPublic.
Open Scope R_scope.

Local Notation finite := (fun x : f64 => Binary.is_finite 53 1024 x = true).
Local Notation B := (B2R 53 1024).

(** * The table's bound is the free function's *)

Lemma rule_lengths rho : (BvnPublic.rule_of rho < 6)%nat ->
  length (fst (low_correlation_rule rho)) = length (snd (low_correlation_rule rho)) /\
  rule_index (2 * length (fst (low_correlation_rule rho))) = BvnPublic.rule_of rho.
Proof.
  unfold low_correlation_rule, BvnPublic.rule_of.
  generalize (low_rule_index (fabs rho) low_rule_limits). intros i H.
  destruct i as [| [| [| [| [| [| i]]]]]]; [.. | lia]; vm_compute; split; reflexivity.
Qed.

Lemma low_pairs_length L asr k xw : length (low_pairs L asr k xw) = (2 * length xw)%nat.
Proof.
  unfold low_pairs. induction xw as [| p rest IH]; [reflexivity |].
  cbn [flat_map app length]. rewrite IH. lia.
Qed.

Theorem table_bound_is_absolute L rho t : build_table L rho = Some t ->
  table_error_bound t = absolute_error_bound rho.
Proof.
  unfold build_table, absolute_error_bound, table_error_bound.
  destruct (regime_of rho) as [r |]; [| discriminate].
  destruct r; try (intros H; injection H as <-; reflexivity).
  destruct (low_correlation_rule rho) as [xs ws] eqn:E. intros H. injection H as <-.
  cbn [t_regime t_nodes t_rho]. unfold regime_bound. f_equal. f_equal.
  unfold low_nodes. rewrite low_pairs_length, combine_length.
  pose proof (rule_lengths rho (BvnPublic.rule_of_lt rho)) as [Len _]. rewrite E in Len. cbn [fst snd] in *.
  rewrite <- Len, Nat.min_id. reflexivity.
Qed.

(** The slice form is the scalar form. *)
Theorem bounded_slice_element_is_scalar L x y rho :
  bounded_slice_element L x y rho = bivariate_norm_cdf_bounded L x y rho.
Proof.
  unfold bounded_slice_element, bivariate_norm_cdf_bounded, bivariate_norm_cdf.
  destruct (build_table L rho) as [t |] eqn:E; [| reflexivity].
  rewrite (table_bound_is_absolute L rho t E). reflexivity.
Qed.

(** * The constants are at least the proved bounds *)

(** The proved bound of the regime [rho] selects: [BvnClosed.public_independent_ok],
    [public_countermonotone_ok], [public_comonotone_ok], [BvnPublic.public_low_ok]
    ([rule_bound_of]), [BvnHighEnd.high_pos_end] and [high_neg_end_*]. *)
Definition proved_bound (r : regime) (rho : f64) : R :=
  match r with
  | Independent | Countermonotone => 17 / 10 ^ 17
  | Comonotone => 57 / 10 ^ 18
  | Low => nth (BvnPublic.rule_of rho) BvnPublic.rule_bound_of 0
  | High => if Bsign 53 1024 rho then 3333 / 10 ^ 19 else 2708 / 10 ^ 19
  end.

Ltac value bits m e :=
  change (aw bits) with (b64_of_bits bits); rewrite (bits_val bits false m e eq_refl);
  cbn [SpecFloat.cond_Zopp].

Lemma constant_ok bits m e (r : R) :
  Binary.is_finite 53 1024 (aw bits) = true -> B (aw bits) = IZR m / 2 ^ e ->
  r <= IZR m / 2 ^ e <= IZR 7547084613518787 / 2 ^ 104 ->
  Binary.is_finite 53 1024 (aw bits) = true /\ r <= B (aw bits) <= IZR 7547084613518787 / 2 ^ 104.
Proof. intros F V H. split; [exact F |]. rewrite V. exact H. Qed.

Lemma absolute_bound_value : finite kabsolute_bound /\ B kabsolute_bound = IZR 7547084613518787 / 2 ^ 104.
Proof.
  split; [exact (bits_finite 4376038723162899907 false 7547084613518787 (-104) eq_refl) |].
  unfold kabsolute_bound. value 4376038723162899907%Z 7547084613518787%positive 104%nat. reflexivity.
Qed.

Ltac constant bits m e name :=
  unfold name; apply (constant_ok bits (Zpos m) e);
  [ vm_compute; reflexivity
  | value bits m e; reflexivity
  | cbn [nth BvnPublic.rule_bound_of]; split; lra ].

(** Every admitted correlation: the returned bound is finite, at least the proved bound of
    its regime, and at most [ABSOLUTE_ERROR_BOUND]. *)
Theorem absolute_error_bound_ok rho r : regime_of rho = Some r ->
  finite (absolute_error_bound rho) /\
  proved_bound r rho <= B (absolute_error_bound rho) <= B kabsolute_bound.
Proof.
  intros H. unfold absolute_error_bound. rewrite H, (proj2 absolute_bound_value).
  destruct r; cbn [regime_bound proved_bound].
  - constant 4370884058187252192%Z 6896019265241568%positive 105%nat kclosed_bound.
  - constant 4364108828684272709%Z 4624389389632581%positive 106%nat ksingle_bound.
  - constant 4370884058187252192%Z 6896019265241568%positive 105%nat kclosed_bound.
  - pose proof (rule_lengths rho (BvnPublic.rule_of_lt rho)) as [_ I]. rewrite I.
    pose proof (BvnPublic.rule_of_lt rho) as Lt. revert Lt. generalize (BvnPublic.rule_of rho).
    intros i Lt. destruct i as [| [| [| [| [| [| i]]]]]]; [.. | lia]; cbn [nth low_rule_bounds].
    + change (aw 0x3cadd8a4327c004a) with (aw 4372389012979843146).
      apply (constant_ok 4372389012979843146 8400974057832522 105%nat);
        [vm_compute; reflexivity | value 4372389012979843146%Z 8400974057832522%positive 105%nat; reflexivity
        | cbn [nth BvnPublic.rule_bound_of]; split; lra].
    + change (aw 0x3cb0a70ae4e9b67d) with (aw 4373178903408785021).
      apply (constant_ok 4373178903408785021 4687264859403901 104%nat);
        [vm_compute; reflexivity | value 4373178903408785021%Z 4687264859403901%positive 104%nat; reflexivity
        | cbn [nth BvnPublic.rule_bound_of]; split; lra].
    + change (aw 0x3cb3e52562cbac62) with (aw 4374091611840949346).
      apply (constant_ok 4374091611840949346 5599973291568226 104%nat);
        [vm_compute; reflexivity | value 4374091611840949346%Z 5599973291568226%positive 104%nat; reflexivity
        | cbn [nth BvnPublic.rule_bound_of]; split; lra].
    + change (aw 0x3cb543a2595e4768) with (aw 4374476977623418728).
      apply (constant_ok 4374476977623418728 5985339074037608 104%nat);
        [vm_compute; reflexivity | value 4374476977623418728%Z 5985339074037608%positive 104%nat; reflexivity
        | cbn [nth BvnPublic.rule_bound_of]; split; lra].
    + change (aw 0x3cb9154fc5cecf6a) with (aw 4375551945332412266).
      apply (constant_ok 4375551945332412266 7060306783031146 104%nat);
        [vm_compute; reflexivity | value 4375551945332412266%Z 7060306783031146%positive 104%nat; reflexivity
        | cbn [nth BvnPublic.rule_bound_of]; split; lra].
    + change (aw 0x3cbad008917a85c3) with (aw 4376038723162899907).
      apply (constant_ok 4376038723162899907 7547084613518787 104%nat);
        [vm_compute; reflexivity | value 4376038723162899907%Z 7547084613518787%positive 104%nat; reflexivity
        | cbn [nth BvnPublic.rule_bound_of]; split; lra].
  - destruct (Bsign 53 1024 rho).
    + constant 4375253793911238587%Z 6762155361857467%positive 104%nat khigh_negative.
    + constant 4373986143311010358%Z 5494504761629238%positive 104%nat khigh_positive.
Qed.

(** A saturated result's error ([BvnSpecials.public_saturated_ok]) is within every
    regime's bound. *)
Theorem saturated_bound_ok rho r : regime_of rho = Some r ->
  57 / 10 ^ 18 <= B (absolute_error_bound rho).
Proof.
  intros H. destruct (absolute_error_bound_ok rho r H) as [_ [L _]].
  apply Rle_trans with (2 := L). destruct r; cbn [proved_bound]; try lra.
  - pose proof (BvnPublic.rule_of_lt rho) as Lt. revert Lt. generalize (BvnPublic.rule_of rho).
    intros i Lt. destruct i as [| [| [| [| [| [| i]]]]]]; [.. | lia]; cbn [nth BvnPublic.rule_bound_of]; lra.
  - destruct (Bsign 53 1024 rho); lra.
Qed.

(** * The NaN rule *)

Theorem bounded_invalid L x y rho : regime_of rho = None ->
  bivariate_norm_cdf_bounded L x y rho = (knan, knan) /\ absolute_error_bound rho = knan.
Proof.
  intros H. unfold bivariate_norm_cdf_bounded, build_table, absolute_error_bound. rewrite H. split; reflexivity.
Qed.

Theorem bounded_nan_threshold L x y rho : fisnan x = true \/ fisnan y = true ->
  bivariate_norm_cdf_bounded L x y rho = (knan, knan).
Proof.
  intros H. unfold bivariate_norm_cdf_bounded. destruct (build_table L rho) as [t |]; [| reflexivity].
  assert (E : cdf L t x y = knan).
  { unfold cdf, degenerate_limit.
    destruct (fle x y); destruct H as [H | H]; rewrite H; rewrite ?orb_true_r; reflexivity. }
  rewrite E. reflexivity.
Qed.

(** The value is the unbounded function's, and a number carries its correlation's bound. *)
Theorem bounded_value_and_error L x y rho :
  fst (bivariate_norm_cdf_bounded L x y rho) = bivariate_norm_cdf L x y rho /\
  (fisnan (bivariate_norm_cdf L x y rho) = false ->
   snd (bivariate_norm_cdf_bounded L x y rho) = absolute_error_bound rho) /\
  (fisnan (bivariate_norm_cdf L x y rho) = true ->
   snd (bivariate_norm_cdf_bounded L x y rho) = knan).
Proof.
  rewrite <- bounded_slice_element_is_scalar. unfold bounded_slice_element, bounded.
  destruct (fisnan (bivariate_norm_cdf L x y rho)); repeat split; intros; try reflexivity; discriminate.
Qed.
