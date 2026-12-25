(** Lane placement of the existing seeded 32-residue graph.
    No floating-point associativity or add-zero identity is assumed. *)
From Coq Require Import ZArith Lia List Bool.
From Binary64 Require Import IEEE64 Reduce Energy ReductionBatch.
Require Import FastReduceBinary FastReduceFirstTerm FastReduceIndexed.
Open Scope Z_scope.

Definition vstate A := Z -> Z -> tree A.
Definition vzero {A} : vstate A := fun _ _ => Tzero.
Definition vfrom {A} w (s : tstate A) : vstate A :=
  fun q lane => s (q*w+lane).
Definition vupdate {A} w i a (s : vstate A) : vstate A :=
  fun q lane =>
    if (q =? (i mod 32)/w) && (lane =? (i mod 32) mod w) then
      match s q lane with Tzero => Tleaf a | t => Tadd t (Tleaf a) end
    else s q lane.
Fixpoint vfeed {A} w i (xs : list A) (s : vstate A) : vstate A :=
  match xs with
  | nil => s
  | a::rest => vfeed w (i+1) rest (vupdate w i a s)
  end.

Lemma coordinate_test w i q lane :
  0<w -> 0<=lane<w ->
  ((q =? (i mod 32)/w) && (lane =? (i mod 32) mod w)) =
  ((q*w+lane) =? i mod 32).
Proof.
  intros W Lane. apply eq_true_iff_eq.
  rewrite andb_true_iff, !Z.eqb_eq.
  split.
  - intros [Q L]. subst.
    pose proof (Z.div_mod (i mod 32) w ltac:(lia)). nia.
  - intros E. split.
    + apply Z.div_unique with (r:=lane); lia.
    + apply Z.mod_unique with (q:=q); lia.
Qed.

(** Every logical update reaches exactly the same residue, and retains its
    previous expression. This holds for arbitrary input length and values. *)
Theorem vector_scalar_feed {A} w (xs : list A) :
  0<w ->
  forall i (v : vstate A) (s : tstate A),
  (forall q lane, 0<=lane<w -> v q lane=s (q*w+lane)) ->
  forall q lane, 0<=lane<w ->
  vfeed w i xs v q lane=seed_feed i xs s (q*w+lane).
Proof.
  intros W. induction xs as [|a rest IH]; intros i v s E q lane L.
  - apply E; exact L.
  - cbn [vfeed seed_feed]. apply IH; [|exact L].
    intros q' lane' L'. unfold vupdate,seed_update.
    rewrite coordinate_test by assumption.
    rewrite E by assumption. reflexivity.
Qed.

Corollary initial_vector_feed {A} w (xs : list A) q lane :
  0<w -> 0<=lane<w ->
  vfeed w 0 xs vzero q lane=seed_feed 0 xs tinitial (q*w+lane).
Proof.
  intros W L. apply vector_scalar_feed; auto.
Qed.

(** Pairwise-add gathers adjacent lanes of the first vector, then of the
    second. Scalar width one adds the two scalar vectors instead. *)
Fixpoint vmerge {A} levels w (v : vstate A) q lane : tree A :=
  match levels with
  | O => v q lane
  | S k =>
    if w =? 1 then
      Tadd (vmerge k w v (2*q) 0) (vmerge k w v (2*q+1) 0)
    else
      let input_q := 2*q + lane/(w/2) in
      let input_lane := 2*(lane mod (w/2)) in
      Tadd (vmerge k w v input_q input_lane)
           (vmerge k w v input_q (input_lane+1))
  end.
Fixpoint horizontal {A} levels (v : Z -> tree A) lane : tree A :=
  match levels with
  | O => v lane
  | S k => Tadd (horizontal k v lane)
                (horizontal k v (lane+2^Z.of_nat k))
  end.
Definition lane_root {A} w (v : vstate A) : tree A :=
  match w with
  | 1 => horizontal 0 (vmerge 5 1 v 0) 0
  | 2 => horizontal 1 (vmerge 4 2 v 0) 0
  | 4 => horizontal 2 (vmerge 3 4 v 0) 0
  | 8 => horizontal 3 (vmerge 2 8 v 0) 0
  | _ => Tzero
  end.

Definition short_root {A} w (v : vstate A) : tree A :=
  match w with
  | 1 => horizontal 0 (vmerge 2 1 (vmerge 3 1 v) 0) 0
  | 2 => horizontal 1 (vmerge 2 2 (vmerge 2 2 v) 0) 0
  | 4 => horizontal 2 (vmerge 2 4 (vmerge 1 4 v) 0) 0
  | 8 => horizontal 3 (vmerge 2 8 (vmerge 0 8 v) 0) 0
  | _ => Tzero
  end.
Definition width_ok w := w=1 \/ w=2 \/ w=4 \/ w=8.

(** Exact expression-tree equality for arbitrary leaf expressions; hence no
    NaN/zero/rounding assumption is hidden in a change of lane placement. *)
Theorem adjacent_tree_all_widths {A} w (s : tstate A) :
  width_ok w -> lane_root w (vfrom w s)=tmerge 5 s 0.
Proof.
  intros W. destruct W as [W|[W|[W|W]]]; subst w; reflexivity.
Qed.
Theorem short_schedule_all_widths {A} w (v : vstate A) :
  width_ok w -> short_root w v=lane_root w v.
Proof.
  intros W. destruct W as [W|[W|[W|W]]]; subst w; reflexivity.
Qed.

(** Two lanes: finish each 16-residue distance subtree independently.
    Three pairwise levels and one horizontal level precede the root. *)
Theorem distance_half_roots_exact {A} (s : tstate A) :
  let halves := vmerge 3 2 (vfrom 2 s) in
  Tadd (horizontal 1 (halves 0) 0) (horizontal 1 (halves 1) 0) =
    tmerge 5 s 0.
Proof. reflexivity. Qed.

(** Each register holds the two separately rounded component squares.
    The first pairwise level forms the terms, not a sum across columns. *)
Theorem native_pair_subtrees_exact {A} (squares : vstate A) :
  horizontal 1 (vmerge 2 2 (vmerge 3 2 squares) 0) 0 =
    tmerge 5 (fun i => Tadd (squares i 0) (squares i 1)) 0.
Proof. reflexivity. Qed.

Theorem all_lengths_all_widths {A} w (xs : list A) :
  width_ok w ->
  lane_root w (vfeed w 0 xs vzero)=tmerge 5 (seed_feed 0 xs tinitial) 0.
Proof.
  intros W. destruct W as [W|[W|[W|W]]]; subst w;
    cbv - [vfeed seed_feed vzero tinitial];
    repeat rewrite initial_vector_feed by lia;
    reflexivity.
Qed.

(** Short rows cannot contain a second update to any residue. Missing leaves
    stay Tzero; short_schedule_all_widths retains every addition above them. *)
Theorem single_block_no_repeated_residue n i j :
  0<=n<=32 -> 0<=i<n -> 0<=j<n ->
  i mod 32=j mod 32 -> i=j.
Proof.
  intros N I J E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

(** Complete-row ownership is stronger than minimal component ownership. *)
Theorem native_pair_reads_within_real_owner start n len c :
  0<=start -> 0<n -> start+2*n<=len -> 0<=c<n ->
  0<=start+2*c<len /\ 0<=start+2*c+1<len.
Proof. lia. Qed.
Theorem minimal_real_span_does_not_admit_pairs start n :
  0<n -> ~ (start+2*n<=start+2*n-1).
Proof. lia. Qed.
Theorem matching_imaginary_origin real_origin imaginary_origin c :
  imaginary_origin=real_origin+1 ->
  imaginary_origin+2*c=real_origin+2*c+1.
Proof. lia. Qed.
Theorem checked_row_start v r limit :
  checked_extent v ->
  (length (storage v)<=limit)%nat ->
  (r<row_count v)%nat -> (0<column_count v)%nat ->
  (r*row_stride v<limit /\ r*row_stride v<length (storage v))%nat.
Proof.
  intros E Limit Row Col.
  pose proof (checked_offset v r 0 E Row Col) as Bound.
  unfold offset in Bound. lia.
Qed.
Theorem pair_term_lane_mapping start half lane :
  0<half -> 0<=lane<2*half ->
  (if lane <? half then start+2*lane
   else start+2*half+2*(lane-half))=start+2*lane.
Proof. intros. destruct (lane <? half); lia. Qed.
Theorem full_vector_read_bounds w q lane :
  0<w -> 0<=q -> (q+1)*w<=32 -> 0<=lane<w ->
  0<=q*w+lane<32.
Proof. nia. Qed.
Theorem partial_lane_present count w lane :
  0<=count<=w -> 0<=lane<w ->
  (lane <? count)=true <-> 0<=lane<count.
Proof. intros. rewrite Z.ltb_lt. lia. Qed.
Theorem coordinate_roundtrip w q lane :
  0<w -> 0<=lane<w ->
  (q*w+lane)/w=q /\ (q*w+lane) mod w=lane.
Proof.
  intros. split; symmetry.
  - apply Z.div_unique with (r:=lane); lia.
  - apply Z.mod_unique with (q:=q); lia.
Qed.

(** Whole-batch capabilities: zero dimensions are handled before these guards.
    Strides are nonnegative; no disjointness of rows is assumed. The extent is
    checked against the original real borrow, not pointer adjacency. *)
Theorem whole_pair_extent rows n step len r c :
  0<rows -> 0<n -> 0<=step ->
  (rows-1)*step+2*n<=len -> 0<=r<rows -> 0<=c<n ->
  0<=r*step /\ r*step+2*n<=len /\
  0<=r*step+2*c<len /\ 0<=r*step+2*c+1<len.
Proof. nia. Qed.

Theorem whole_pair_origin re_origin im_origin re_step im_step r c :
  im_origin=re_origin+1 -> im_step=re_step ->
  im_origin+r*im_step+2*c=re_origin+r*re_step+2*c+1.
Proof. intros. subst. ring. Qed.

(** Single-row execution uses the existing checked row-local capability.
    No premise equating row strides is needed for row zero. *)
Theorem single_pair_steps_irrelevant re_step im_step re_origin im_origin c :
  im_origin=re_origin+1 ->
  re_origin+0*re_step+2*c=re_origin+2*c /\
  im_origin+0*im_step+2*c=re_origin+2*c+1.
Proof. intros. subst. split; ring. Qed.
Theorem single_pair_complete_extent n len c :
  0<n -> 2*n<=len -> 0<=c<n ->
  0<=2*c<len /\ 0<=2*c+1<len.
Proof. lia. Qed.
Theorem single_pair_length n :
  0<=n -> (2*n)/2=n.
Proof. intros. replace (2*n) with (n*2) by ring.
  apply Z.div_mul. lia. Qed.

Theorem column_packet_access rows n len c start w lane :
  0<rows -> 0<=n -> rows*n<=len -> 0<=c<n ->
  0<w -> 0<=start -> start+w<=rows -> 0<=lane<w ->
  0<=c*rows+start+lane<len /\
  c*rows<=c*rows+start /\
  c*rows+start+w<=(c+1)*rows.
Proof. nia. Qed.

(** The final packet may hold fewer rows than lanes. Its present lanes read
    only elements of their own column, inside the checked extent; its absent
    lanes perform no access. *)
Theorem column_last_packet_access rows n len c start w lane :
  0<rows -> 0<=n -> rows*n<=len -> 0<=c<n ->
  0<w -> 0<=start<rows -> rows<start+w -> 0<=lane<rows-start ->
  0<=c*rows+start+lane<len /\
  c*rows<=c*rows+start /\ c*rows+start+lane<(c+1)*rows.
Proof. nia. Qed.

(** Division partitions independent rows into full packets and a final,
    incomplete packet. Every full-packet row has exactly one (packet,lane)
    coordinate. *)
Theorem row_packet_partition rows w :
  0<=rows -> 0<w ->
  0<=rows/w*w<=rows /\ 0<=rows-rows/w*w<w.
Proof.
  intros R W.
  pose proof (Z.div_mod rows w ltac:(lia)).
  pose proof (Z.mod_pos_bound rows w W).
  pose proof (Z.div_pos rows w ltac:(lia) ltac:(lia)).
  nia.
Qed.
Theorem row_packet_unique w q lane q' lane' :
  0<w -> 0<=lane<w -> 0<=lane'<w ->
  q*w+lane=q'*w+lane' -> q=q' /\ lane=lane'.
Proof.
  intros W L L' E.
  pose proof (coordinate_roundtrip w q lane W L) as [Q R].
  pose proof (coordinate_roundtrip w q' lane' W L') as [Q' R'].
  rewrite E in Q,R. lia.
Qed.

(** Pointwise eight-column subtree schedule. A lane is a row, not a residue.
    No horizontal operation occurs and all zero-leaf edges remain present. *)
Definition row_subtree8 {A} (v : Z -> Z -> tree A) c lane :=
  let ab := Tadd (v c lane) (v (c+1) lane) in
  let cd := Tadd (v (c+2) lane) (v (c+3) lane) in
  let ef := Tadd (v (c+4) lane) (v (c+5) lane) in
  let gh := Tadd (v (c+6) lane) (v (c+7) lane) in
  Tadd (Tadd ab cd) (Tadd ef gh).
Definition row_packet_tree {A} (v : Z -> Z -> tree A) lane :=
  Tadd (Tadd (row_subtree8 v 0 lane) (row_subtree8 v 8 lane))
       (Tadd (row_subtree8 v 16 lane) (row_subtree8 v 24 lane)).

Theorem row_lane_projection {A} (v : Z -> Z -> tree A) lane :
  row_packet_tree v lane=tmerge 5 (fun c=>v c lane) 0.
Proof. reflexivity. Qed.

(** Each quarter consumes eight columns and skips 24 to reach the
    same residue in the next block. Its final prefix contains exactly the
    columns still present, including the case of an empty prefix. *)
Theorem column_quarter_visit blocks tail lo i :
  0 < blocks -> 0 <= tail < 32 -> 0 <= lo <= 24 -> 0 <= i < 8 ->
  32 * (blocks - 1) + lo + 8 + 24 = 32 * blocks + lo /\
  0 <= 32 * (blocks - 1) + lo + i < 32 * blocks /\
  (i < Z.min 8 (Z.max 0 (tail - lo)) <->
   32 * blocks + lo + i < 32 * blocks + tail).
Proof. lia. Qed.

(** Rows longer than one block: each lane's residues take the first 32
    terms as seeds, then ordered additions, so the residue-quarter passes give
    indexed_state; the quarter roots and their combination are the pointwise
    tree. No floating-point identity is used. *)
Theorem long_row_packet_exact {A} (rows : Z -> list A) lane :
  row_packet_tree (fun c lane=>indexed_state (rows lane) c) lane =
    tmerge 5 (seed_feed 0 (rows lane) tinitial) 0.
Proof. rewrite row_lane_projection. apply indexed_graph_exact. Qed.

Theorem short_row_packet_exact {A} (rows : Z -> list A) w lane :
  width_ok w -> 0<=lane<w -> (length (rows lane)<=32)%nat ->
  row_packet_tree (fun c lane=>direct_initial (rows lane) c) lane =
    tmerge 5 (seed_feed 0 (rows lane) tinitial) 0.
Proof.
  intros W L N. rewrite row_lane_projection.
  apply merge_pointwise. intros c.
  rewrite direct_initial_prefix, firstn_all2 by exact N. reflexivity.
Qed.

(** A 33rd column updates residue zero before any merge edge. *)
Definition one_tail_state {A} (prefix : list A) tail : tstate A := fun c =>
  let seed := direct_initial (prefix ++ tail::nil) c in
  if c =? 0 then Tadd seed (Tleaf tail) else seed.

Lemma one_tail_state_exact {A} (prefix : list A) tail c :
  (length prefix=32)%nat ->
  one_tail_state prefix tail c = seed_feed 0 (prefix ++ tail::nil) tinitial c.
Proof.
  intros Length. rewrite <- indexed_state_exact. unfold indexed_state.
  assert (Tail : skipn 32 (prefix ++ tail::nil) = tail::nil).
  { rewrite skipn_app, skipn_all2 by lia. now rewrite Length. }
  rewrite Tail. reflexivity.
Qed.

Theorem one_tail_row_packet_exact {A} (prefix : list A) tail row :
  (length prefix=32)%nat ->
  row_packet_tree (fun c _ => one_tail_state prefix tail c) row =
  tmerge 5 (seed_feed 0 (prefix ++ tail::nil) tinitial) 0.
Proof.
  intros Length. rewrite row_lane_projection. apply merge_pointwise.
  intros c. now apply one_tail_state_exact.
Qed.

Theorem short_one_tail_exact {A} w (prefix : list A) tail :
  width_ok w -> (length prefix=32)%nat ->
  short_root w (vfrom w (one_tail_state prefix tail)) =
  tmerge 5 (seed_feed 0 (prefix ++ tail::nil) tinitial) 0.
Proof.
  intros W Length. rewrite short_schedule_all_widths, adjacent_tree_all_widths by exact W.
  apply merge_pointwise. intros c. now apply one_tail_state_exact.
Qed.

Theorem eight_block_zero_residues {A} (xs : list A) c :
  (length xs=8)%nat -> 8<=c -> direct_initial xs c=Tzero.
Proof.
  intros L C. unfold direct_initial.
  destruct ((0<=?c) && (c<?32)); [|reflexivity].
  assert (N : (length xs<=Z.to_nat c)%nat).
  { apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. lia. }
  apply nth_error_None in N. now rewrite N.
Qed.

(** A scalar reference schedule reduces each eight-leaf subtree before
    the last two levels. This schedule holds for either
    projection, with no assumption about the term's value or rounding. *)
Definition distance_subtree8 {A} w (s : tstate A) start : tree A :=
  let v := vfrom w (fun i => s (start+i)) in
  match w with
  | 1 => horizontal 0 (vmerge 3 1 v 0) 0
  | 2 => horizontal 1 (vmerge 2 2 v 0) 0
  | 4 => horizontal 2 (vmerge 1 4 v 0) 0
  | 8 => horizontal 3 (v 0) 0
  | _ => Tzero
  end.

Lemma distance_subtree8_exact {A} w (s : tstate A) start :
  width_ok w -> distance_subtree8 w s start = tmerge 3 s start.
Proof.
  intros W.
  transitivity (tmerge 3 (fun i => s (start+i)) 0).
  - destruct W as [W|[W|[W|W]]]; subst w; reflexivity.
  - assert (Shift : forall k c,
        tmerge k (fun i => s (start+i)) c=tmerge k s (start+c)).
    { induction k as [|k IH]; intros c; cbn [tmerge]; [reflexivity|].
      rewrite !IH.
      now replace (start+(c+2^Z.of_nat k)) with (start+c+2^Z.of_nat k) by lia. }
    now rewrite Shift, Z.add_0_r.
Qed.

Definition distance_short_tree {A} w (s : tstate A) : tree A :=
  Tadd (Tadd (distance_subtree8 w s 0) (distance_subtree8 w s 8))
       (Tadd (distance_subtree8 w s 16) (distance_subtree8 w s 24)).

Theorem short_distance_schedule_exact {A} w (xs : list A) :
  width_ok w -> (length xs<=32)%nat ->
  distance_short_tree w (direct_initial xs) =
    tmerge 5 (seed_feed 0 xs tinitial) 0.
Proof.
  intros W N. unfold distance_short_tree.
  rewrite !distance_subtree8_exact by exact W.
  change (tmerge 5 (direct_initial xs) 0 =
          tmerge 5 (seed_feed 0 xs tinitial) 0).
  apply merge_pointwise. intros c.
  rewrite direct_initial_prefix, firstn_all2 by exact N. reflexivity.
Qed.

Theorem short_distance_one_tail_exact {A} w (prefix : list A) tail :
  width_ok w -> (length prefix=32)%nat ->
  distance_short_tree w (one_tail_state prefix tail) =
  tmerge 5 (seed_feed 0 (prefix ++ tail::nil) tinitial) 0.
Proof.
  intros W Length. unfold distance_short_tree.
  rewrite !distance_subtree8_exact by exact W.
  change (tmerge 5 (one_tail_state prefix tail) 0 =
          tmerge 5 (seed_feed 0 (prefix ++ tail::nil) tinitial) 0).
  apply merge_pointwise. intros c. now apply one_tail_state_exact.
Qed.

(** Padding an incomplete chunk's two borrowed inputs supplies the same
    positive-zero leaves as the seeded model. A completely empty chunk
    supplies the positive-zero root of all its internal edges. *)
Theorem short_distance_padding :
  distance_term64 (zero, zero) = zero /\
  fmul zero zero = zero /\ fadd zero zero = zero.
Proof. repeat split; reflexivity. Qed.

(** Width-four half placement: vector q contains residues
    [2q; 2q+1; 2q+16; 2q+17]. Each half-pairwise instruction adds the
    adjacent pair of the first vector, then that of the second vector,
    independently in each 128-bit half. These are expression trees, so this
    proof preserves operand order without assuming associativity. *)
Definition halves_from {A} (s : tstate A) : vstate A :=
  fun q lane => s (2*q + lane mod 2 + 16*(lane/2)).
Fixpoint halves_merge {A} levels (v : vstate A) q lane : tree A :=
  match levels with
  | O => v q lane
  | S k =>
      let input_q := 2*q + lane mod 2 in
      let input_lane := 2*(lane/2) in
      Tadd (halves_merge k v input_q input_lane)
           (halves_merge k v input_q (input_lane+1))
  end.
Definition halves_root {A} (v : vstate A) : tree A :=
  horizontal 2 (halves_merge 3 v 0) 0.

Theorem halves_tree_exact {A} (s : tstate A) :
  halves_root (halves_from s) = tmerge 5 s 0.
Proof. reflexivity. Qed.

Theorem halves_one_tail_exact {A} (prefix : list A) tail :
  (length prefix=32)%nat ->
  halves_root (halves_from (one_tail_state prefix tail)) =
  tmerge 5 (seed_feed 0 (prefix ++ tail::nil) tinitial) 0.
Proof.
  intros Length. rewrite halves_tree_exact.
  apply merge_pointwise. intros c. now apply one_tail_state_exact.
Qed.

(** Keeping the short distance subtrees in lanes through the last merge
    gives precisely the scalar reference tree. Width-four full blocks can
    instead use the half placement; its leaves and operand order agree too. *)
Theorem distance_vector_matches_scalar {A} w (s : tstate A) :
  width_ok w -> short_root w (vfrom w s) = distance_short_tree w s.
Proof.
  intros W. rewrite short_schedule_all_widths, adjacent_tree_all_widths by exact W.
  unfold distance_short_tree. rewrite !distance_subtree8_exact by exact W.
  reflexivity.
Qed.

Theorem distance_halves_matches_scalar {A} (s : tstate A) :
  halves_root (halves_from s) = distance_short_tree 4 s.
Proof.
  rewrite halves_tree_exact. unfold distance_short_tree.
  rewrite !distance_subtree8_exact by (unfold width_ok; auto).
  reflexivity.
Qed.

(** The three load classes used by independently strided rows all read the
    same logical component. The stride-two path loads two full vectors only
    when both lie in the original span; otherwise the generic checked load
    reads precisely the live components, including the last one. *)
Theorem stride_two_deinterleave w lane :
  (w=2 \/ w=4 \/ w=8) -> 0<=lane<w ->
  (if lane <? w/2 then 2*lane else w+2*(lane-w/2)) = 2*lane.
Proof.
  intros W L.
  assert (Even : w=2*(w/2)) by (destruct W as [W|[W|W]]; subst w; reflexivity).
  destruct (lane <? w/2); [reflexivity|lia].
Qed.

Theorem strided_packet_access start stride columns len c count lane :
  0<=start -> 0<=stride -> 0<columns ->
  start+(columns-1)*stride<len ->
  0<=c -> 0<count -> c+count<=columns -> 0<=lane<count ->
  0<=start+(c+lane)*stride<len.
Proof. intros. nia. Qed.

(** Long native pairs in either unit at width four use the within-half pair sum, which
    places four consecutive residues in order [0;2;1;3]. Restoring the middle
    two lanes before merging gives the original tree. The same permutation
    must be applied to the present-lane mask of a partial final vector. *)
Definition middle_swap lane :=
  if lane =? 1 then 2 else if lane =? 2 then 1 else lane.
Definition scaled_pair_from {A} (s : tstate A) : vstate A :=
  fun q lane => s (4*q+middle_swap lane).
Definition restore_middle {A} (v : vstate A) : vstate A :=
  fun q lane => v q (middle_swap lane).

Theorem middle_swap_involution lane : middle_swap (middle_swap lane)=lane.
Proof.
  unfold middle_swap.
  destruct (Z.eqb_spec lane 1) as [E|E]; [subst; reflexivity|].
  destruct (Z.eqb_spec lane 2) as [F|F]; [subst; reflexivity|].
  apply Z.eqb_neq in E,F. rewrite E,F. reflexivity.
Qed.

(** Independent residue updates commute with this placement, with no
    assumption on the arithmetic operation or its values. *)
Theorem pair_placement_update {A} (op : tree A -> tree A -> tree A) (s t : tstate A) q lane :
  op (scaled_pair_from s q lane) (scaled_pair_from t q lane) =
  scaled_pair_from (fun i => op (s i) (t i)) q lane.
Proof. reflexivity. Qed.

Theorem pair_placement_convert {A B} (convert : tree A -> tree B) (s : tstate A) q lane :
  convert (scaled_pair_from s q lane) =
  scaled_pair_from (fun i => convert (s i)) q lane.
Proof. reflexivity. Qed.

Theorem scaled_pair_restored_tree {A} (s : tstate A) :
  lane_root 4 (restore_middle (scaled_pair_from s))=tmerge 5 s 0.
Proof. reflexivity. Qed.

(** Fold lane restoration into the first adjacent merge, pairing groups
    sixteen leaves apart. The next two levels use the half placement. *)
Definition pair_halves_first {A} (v : vstate A) : vstate A :=
  fun q lane =>
    if lane <? 2 then Tadd (v q lane) (v q (lane+2))
    else Tadd (v (q+4) (lane-2)) (v (q+4) lane).

Theorem pair_halves_tree_exact {A} (s : tstate A) :
  horizontal 2 (halves_merge 2 (pair_halves_first (scaled_pair_from s)) 0) 0 =
  tmerge 5 s 0.
Proof. reflexivity. Qed.

(** Natural four-leaf groups use the ordinary pairwise add at the same
    first merge. Its output already has the required half placement. *)
Definition natural_halves_first {A} (v : vstate A) : vstate A :=
  fun q lane =>
    if lane <? 2 then Tadd (v q (2*lane)) (v q (2*lane+1))
    else Tadd (v (q+4) (2*(lane-2))) (v (q+4) (2*(lane-2)+1)).

Theorem natural_halves_tree_exact {A} (s : tstate A) :
  horizontal 2 (halves_merge 2 (natural_halves_first (vfrom 4 s)) 0) 0 =
  tmerge 5 s 0.
Proof. reflexivity. Qed.

Definition scaled_pair_tail_mask count :=
  if count =? 1 then 1 else if count =? 2 then 5
  else if count =? 3 then 7 else 15.

Theorem scaled_pair_tail_present count lane :
  1<=count<=4 -> 0<=lane<4 ->
  Z.testbit (scaled_pair_tail_mask count) lane=(middle_swap lane <? count).
Proof.
  intros C L.
  assert (Cases : count=1 \/ count=2 \/ count=3 \/ count=4) by lia.
  assert (Lanes : lane=0 \/ lane=1 \/ lane=2 \/ lane=3) by lia.
  destruct Cases as [E|[E|[E|E]]]; destruct Lanes as [F|[F|[F|F]]];
    subst count lane; reflexivity.
Qed.

Print Assumptions halves_tree_exact.
Print Assumptions halves_one_tail_exact.
Print Assumptions stride_two_deinterleave.
Print Assumptions strided_packet_access.
Print Assumptions middle_swap_involution.
Print Assumptions pair_placement_update.
Print Assumptions pair_placement_convert.
Print Assumptions pair_halves_tree_exact.
Print Assumptions natural_halves_tree_exact.
Print Assumptions scaled_pair_restored_tree.
Print Assumptions scaled_pair_tail_present.

Print Assumptions vector_scalar_feed.
Print Assumptions all_lengths_all_widths.
Print Assumptions short_schedule_all_widths.
Print Assumptions native_pair_reads_within_real_owner.
Print Assumptions checked_row_start.
Print Assumptions whole_pair_extent.
Print Assumptions whole_pair_origin.
Print Assumptions single_pair_steps_irrelevant.
Print Assumptions single_pair_complete_extent.
Print Assumptions single_pair_length.
Print Assumptions column_packet_access.
Print Assumptions column_last_packet_access.
Print Assumptions column_quarter_visit.
Print Assumptions long_row_packet_exact.
Print Assumptions row_packet_partition.
Print Assumptions row_packet_unique.
Print Assumptions row_lane_projection.
Print Assumptions short_row_packet_exact.
Print Assumptions one_tail_row_packet_exact.
Print Assumptions short_one_tail_exact.
Print Assumptions eight_block_zero_residues.
Print Assumptions short_distance_one_tail_exact.
