From Stdlib Require Import Lia List ZArith Sorting.Sorted.
Require Import Primitives Extraction_Types Extraction_FunsExternal Extraction_Funs.
Import ListNotations.
Import Primitives.Primitives Extraction_Types.Extraction_Types.
Import Extraction_FunsExternal.Extraction_FunsExternal Extraction_Funs.Extraction_Funs.
Local Open Scope nat_scope.
Local Open Scope Primitives_scope.

Lemma prefix_cut {T} (p : T -> bool) (xs : list T)
    (ordered : StronglySorted (fun x y => p y = true -> p x = true) xs) :
    exists k, k <= length xs /\
      forall i x, nth_error xs i = Some x -> p x = Nat.ltb i k.
Proof.
  induction ordered as [| x xs ordered [k [bound cut]] monotone].
  - exists 0. split; [lia | intros [] ? H; discriminate].
  - destruct (p x) eqn:head.
    + exists (S k). split; [simpl; lia |].
      intros [| i] y at_i; cbn in at_i.
      * injection at_i as <-. exact head.
      * exact (cut i y at_i).
    + exists 0. split; [lia |].
      intros [| i] y at_i; cbn in at_i.
      * injection at_i as <-. exact head.
      * apply nth_error_In in at_i.
        rewrite Forall_forall in monotone.
        destruct (p y) eqn:hy; [| reflexivity].
        specialize (monotone y at_i hy). congruence.
Qed.

Lemma sorted_cuts (xs : list u32) (value : u32)
    (ordered : StronglySorted (fun x y => (to_Z x <= to_Z y)%Z) xs) :
    exists low high, low <= high /\ high <= length xs /\
      (forall i x, nth_error xs i = Some x -> (x s< value) = Nat.ltb i low) /\
      (forall i x, nth_error xs i = Some x -> to_Z x = to_Z value <-> low <= i < high).
Proof.
  assert (lt_sorted : StronglySorted (fun x y => (y s< value) = true ->
      (x s< value) = true) xs).
  { induction ordered as [| x xs ordered IH H].
    - constructor.
    - constructor; [exact IH |].
      rewrite Forall_forall in *. intros y hy.
      specialize (H y hy). unfold scalar_ltb. lia. }
  assert (le_sorted : StronglySorted (fun x y => (y s<= value) = true ->
      (x s<= value) = true) xs).
  { clear lt_sorted. induction ordered as [| x xs ordered IH H].
    - constructor.
    - constructor; [exact IH |].
      rewrite Forall_forall in *. intros y hy.
      specialize (H y hy). unfold scalar_leb. lia. }
  destruct (prefix_cut _ _ lt_sorted) as [low [low_bound lt_cut]].
  destruct (prefix_cut _ _ le_sorted) as [high [high_bound le_cut]].
  assert (cuts_ordered : low <= high).
  { destruct (Nat.le_gt_cases low high) as [H | H]; [exact H |].
    destruct (nth_error xs high) as [x |] eqn:at_high.
    - specialize (lt_cut _ _ at_high). specialize (le_cut _ _ at_high).
      unfold scalar_ltb in lt_cut. unfold scalar_leb in le_cut.
      rewrite (proj2 (Nat.ltb_lt _ _) H) in lt_cut.
      rewrite Nat.ltb_irrefl in le_cut.
      apply Z.ltb_lt in lt_cut. apply Z.leb_gt in le_cut. lia.
    - eapply Nat.le_trans; [exact low_bound |]. apply nth_error_None. exact at_high. }
  exists low, high. split; [exact cuts_ordered |]. split; [exact high_bound |].
  split; [exact lt_cut |].
  intros i x at_i.
  specialize (lt_cut _ _ at_i). specialize (le_cut _ _ at_i).
  unfold scalar_ltb in lt_cut. unfold scalar_leb in le_cut.
  split.
  - intros same. rewrite same in lt_cut, le_cut.
    rewrite Z.ltb_irrefl in lt_cut. rewrite Z.leb_refl in le_cut.
    symmetry in lt_cut, le_cut.
    now apply Nat.ltb_ge in lt_cut; apply Nat.ltb_lt in le_cut.
  - intros [low_i i_high].
    rewrite (proj2 (Nat.ltb_ge _ _) low_i) in lt_cut.
    rewrite (proj2 (Nat.ltb_lt _ _) i_high) in le_cut.
    apply Z.ltb_ge in lt_cut. apply Z.leb_le in le_cut.
    lia.
Qed.

Lemma mk_scalar_ok (ty : scalar_ty) (n : Z)
    (bounds : (scalar_min ty <= n <= scalar_max ty)%Z) :
    exists result, mk_scalar ty n = Ok result /\ to_Z result = n.
Proof.
  assert (in_bounds : scalar_in_bounds ty n = true).
  { unfold scalar_in_bounds, scalar_ge_min, scalar_le_max. lia. }
  unfold mk_scalar. generalize (scalar_in_bounds_valid ty n).
  rewrite in_bounds. intro check. simpl.
  eexists. split; reflexivity.
Qed.

Lemma usize_index (i : usize) : Z.of_nat (usize_to_nat i) = to_Z i.
Proof.
  unfold usize_to_nat. apply Z2Nat.id.
  exact (proj1 (proj2_sig i)).
Qed.

Lemma u32_index (i : u32) : Z.of_nat (Z.to_nat (to_Z i)) = to_Z i.
Proof.
  apply Z2Nat.id. exact (proj1 (proj2_sig i)).
Qed.

Lemma range_get_ok {T} (s : slice T) (first last : nat)
    (bounds : first <= last <= length (proj1_sig s)) :
    slice_range_get s first last = Ok (Some (slice_segment s first last)).
Proof.
  unfold slice_range_get.
  destruct bounds as [ordered upper].
  now rewrite (proj2 (Nat.leb_le _ _) ordered), (proj2 (Nat.leb_le _ _) upper).
Qed.

Lemma segment_length {T} (s : slice T) (first last : nat)
    (upper : last <= length (proj1_sig s)) :
    length (proj1_sig (slice_segment s first last)) = last - first.
Proof.
  cbn [slice_segment proj1_sig].
  rewrite length_firstn, length_skipn. lia.
Qed.

Lemma nth_skipn {T} (xs : list T) (start i : nat) :
    nth_error (skipn start xs) i = nth_error xs (start + i).
Proof. apply nth_error_skipn. Qed.

Lemma nth_segment {T} (s : slice T) (first last i : nat)
    (bound : i < last - first) :
    nth_error (proj1_sig (slice_segment s first last)) i =
    nth_error (proj1_sig s) (first + i).
Proof.
  cbn [slice_segment proj1_sig].
  rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) bound).
  apply nth_skipn.
Qed.

Local Notation start := core_ops_range_Range_start.
Local Notation stop := core_ops_range_Range_end_.
Local Notation cell_index x := (Z.to_nat (to_Z x)).
Local Notation under_value :=
  dense_trie_search_closure_Insts_CoreOpsFunctionFnMutTupleShared1U32Bool.
Local Notation equal_value :=
  dense_trie_search_closure_1_Insts_CoreOpsFunctionFnMutTupleShared1U32Bool.

(* A sorted subrange of any valid length yields precisely the matching indices. *)
Theorem search_correct (cells : slice u32) (range : core_ops_range_Range u32) (value : u32)
    (bounds : cell_index (start range) <= cell_index (stop range) <= length (proj1_sig cells))
    (ordered : StronglySorted (fun x y => (to_Z x <= to_Z y)%Z)
      (proj1_sig (slice_segment cells (cell_index (start range)) (cell_index (stop range))))) :
    exists found, dense_trie_search cells range value = Ok found /\
      cell_index (start range) <= cell_index (start found) <= cell_index (stop found) /\
      cell_index (stop found) <= cell_index (stop range) /\
      forall i, i < length (proj1_sig cells) ->
        (cell_index (start range) <= i < cell_index (stop range) /\
          option_map to_Z (nth_error (proj1_sig cells) i) = Some (to_Z value)) <->
        cell_index (start found) <= i < cell_index (stop found).
Proof.
  set (a := cell_index (start range)) in *.
  set (b := cell_index (stop range)) in *.
  set (part := slice_segment cells a b) in *.
  assert (len_part : length (proj1_sig part) = b - a).
  { apply segment_length. lia. }
  destruct (sorted_cuts _ value ordered) as [low [high [range_cuts [high_bound [lt_cut eq_cut]]]]].
  assert (a_bound : (0 <= Z.of_nat a <= u32_max)%Z).
  { unfold a. rewrite u32_index. exact (proj2_sig (start range)). }
  assert (b_bound : (0 <= Z.of_nat b <= u32_max)%Z).
  { unfold b. rewrite u32_index. exact (proj2_sig (stop range)). }
  pose proof usize_max_bound.
  destruct (mk_scalar_ok Usize (to_Z (start range))) as [first [first_cast first_value]].
  { change (0 <= to_Z (start range) <= usize_max)%Z.
    assert (Z.of_nat a = to_Z (start range)) by (unfold a; apply u32_index). lia. }
  destruct (mk_scalar_ok Usize (to_Z (stop range))) as [last [last_cast last_value]].
  { change (0 <= to_Z (stop range) <= usize_max)%Z.
    assert (Z.of_nat b = to_Z (stop range)) by (unfold b; apply u32_index). lia. }
  assert (first_index : usize_to_nat first = a) by (unfold usize_to_nat, a; now rewrite first_value).
  assert (last_index : usize_to_nat last = b) by (unfold usize_to_nat, b; now rewrite last_value).
  destruct (mk_scalar_ok Usize (Z.of_nat low)) as [lo [_ lo_value]].
  { change (0 <= Z.of_nat low <= usize_max)%Z. lia. }
  assert (lo_index : usize_to_nat lo = low) by (unfold usize_to_nat; rewrite lo_value; lia).
  pose proof (partition_point_split under_value part value (fun x => x s< value) lo)
    as below.
  assert (low_result : core_slice_Slice_partition_point under_value part value = Ok lo).
  { apply below; [reflexivity | lia |].
    now rewrite lo_index. }
  set (tail := slice_segment part low (length (proj1_sig part))).
  assert (len_tail : length (proj1_sig tail) = b - a - low).
  { unfold tail. rewrite segment_length by lia. lia. }
  destruct (mk_scalar_ok Usize (Z.of_nat (high - low))) as [count [_ count_value]].
  { change (0 <= Z.of_nat (high - low) <= usize_max)%Z. lia. }
  assert (count_index : usize_to_nat count = high - low)
    by (unfold usize_to_nat; rewrite count_value; lia).
  assert (count_result : core_slice_Slice_partition_point equal_value tail value = Ok count).
  { apply (partition_point_split equal_value tail value (fun x => x s= value) count).
    - reflexivity.
    - rewrite count_index, len_tail. lia.
    - intros i x at_i.
      assert (i_bound : i < length (proj1_sig tail)).
      { apply nth_error_Some. rewrite at_i. discriminate. }
      unfold tail in at_i. rewrite nth_segment in at_i by lia.
      specialize (eq_cut _ _ at_i). rewrite count_index.
      unfold scalar_eqb.
      destruct (Z.eqb_spec (to_Z x) (to_Z value)) as [same | different].
      + apply eq_cut in same. symmetry. apply Nat.ltb_lt. lia.
      + symmetry. apply Nat.ltb_ge.
        destruct (Nat.le_gt_cases (high - low) i) as [ordered_i | inside].
        * exact ordered_i.
        * exfalso. apply different. apply eq_cut. lia. }
  destruct (mk_scalar_ok Usize (to_Z lo + to_Z count)) as [hi [hi_sum hi_value]].
  { change (0 <= to_Z lo + to_Z count <= usize_max)%Z.
    rewrite lo_value, count_value. lia. }
  destruct (mk_scalar_ok U32 (to_Z lo)) as [lo32 [lo_cast lo32_value]].
  { change (0 <= to_Z lo <= u32_max)%Z. rewrite lo_value. lia. }
  destruct (mk_scalar_ok U32 (to_Z hi)) as [hi32 [hi_cast hi32_value]].
  { change (0 <= to_Z hi <= u32_max)%Z. rewrite hi_value, lo_value, count_value. lia. }
  destruct (mk_scalar_ok U32 (to_Z (start range) + to_Z lo32))
    as [out_low [out_low_sum out_low_value]].
  { change (0 <= to_Z (start range) + to_Z lo32 <= u32_max)%Z.
    rewrite <- (u32_index (start range)), lo32_value, lo_value. change (0 <= Z.of_nat a + Z.of_nat low <= u32_max)%Z. lia. }
  destruct (mk_scalar_ok U32 (to_Z (start range) + to_Z hi32))
    as [out_high [out_high_sum out_high_value]].
  { change (0 <= to_Z (start range) + to_Z hi32 <= u32_max)%Z.
    rewrite <- (u32_index (start range)), hi32_value, hi_value, lo_value, count_value.
    change (0 <= Z.of_nat a + (Z.of_nat low + Z.of_nat (high - low)) <= u32_max)%Z. lia. }
  assert (low_index : cell_index out_low = a + low).
  { apply Nat2Z.inj. rewrite u32_index, out_low_value, lo32_value, lo_value.
    rewrite <- (u32_index (start range)). lia. }
  assert (high_index : cell_index out_high = a + high).
  { apply Nat2Z.inj. rewrite u32_index, out_high_value, hi32_value, hi_value, lo_value, count_value.
    rewrite <- (u32_index (start range)). lia. }
  assert (index_part : core_slice_index_Slice_index
      (core_slice_index_SliceIndexRangeUsizeSliceInst u32) cells (mk_core_ops_range_Range first last) =
      Ok part).
  { unfold core_slice_index_Slice_index.
    change (bind (slice_range_get cells (usize_to_nat first) (usize_to_nat last))
      (fun x => match x with None => Fail_ Failure | Some s => Ok s end) = Ok part).
    rewrite first_index, last_index, range_get_ok by exact bounds. reflexivity. }
  assert (index_tail : core_slice_index_Slice_index
      (core_ops_range_RangeFromUsize_Insts_CoreSliceIndexSliceIndexSliceSlice u32)
      part (mkcore_ops_range_RangeFrom_t lo) = Ok tail).
  { unfold core_slice_index_Slice_index.
    change (bind (slice_range_get part (usize_to_nat lo) (length (proj1_sig part)))
      (fun x => match x with None => Fail_ Failure | Some s => Ok s end) = Ok tail).
    rewrite lo_index, range_get_ok by lia. reflexivity. }
  exists (mk_core_ops_range_Range out_low out_high).
  split.
  - unfold dense_trie_search, scalar_cast, usize_add, u32_add, scalar_add.
    rewrite first_cast. cbn [bind]. rewrite last_cast. cbn [bind].
    rewrite index_part. cbn [bind].
    rewrite low_result. cbn [bind].
    lazymatch goal with |- bind ?compute ?next = ?out =>
      change (bind (core_slice_index_Slice_index
        (core_ops_range_RangeFromUsize_Insts_CoreSliceIndexSliceIndexSliceSlice u32)
        part (mkcore_ops_range_RangeFrom_t lo)) next = out)
    end.
    rewrite index_tail. cbn [bind].
    rewrite count_result. cbn [bind].
    rewrite hi_sum. cbn [bind]. rewrite lo_cast. cbn [bind].
    rewrite out_low_sum. cbn [bind]. rewrite hi_cast. cbn [bind].
    now rewrite out_high_sum.
  - cbn [start stop]. rewrite low_index, high_index.
    split; [lia |]. split; [lia |]. intros i i_bound. split.
    + intros [[lower upper] actual].
      destruct (nth_error (proj1_sig cells) i) as [x |] eqn:at_i; [| discriminate].
      injection actual as same.
      assert (at_part : nth_error (proj1_sig part) (i - a) = Some x).
      { unfold part. rewrite nth_segment by lia.
        replace (a + (i - a)) with i by lia. exact at_i. }
      pose proof (proj1 (eq_cut _ _ at_part) same). lia.
    + intros result_range. split; [lia |].
      assert (within_part : i - a < length (proj1_sig part)) by lia.
      destruct (nth_error (proj1_sig part) (i - a)) as [x |] eqn:at_part.
      * pose proof (proj2 (eq_cut _ _ at_part) ltac:(lia)) as same.
        unfold part in at_part. rewrite nth_segment in at_part by lia.
        replace (a + (i - a)) with i in at_part by lia.
        rewrite at_part. simpl. now rewrite same.
      * apply nth_error_None in at_part. lia.
Qed.
