Definition slice_segment {T : Type} (s : slice T) (first last : nat) : slice T.
Proof.
  refine (exist _ (firstn (last - first) (skipn first (proj1_sig s))) _).
  pose proof (proj2_sig s).
  rewrite length_firstn, length_skipn.
  apply Z.le_trans with (Z.of_nat (length (proj1_sig s))); [| assumption].
  apply Nat2Z.inj_le. eapply Nat.le_trans; [apply Nat.le_min_r | apply Nat.le_sub_l].
Defined.

Definition slice_range_get {T : Type} (s : slice T) (first last : nat)
    : result (option (slice T)) :=
  Ok (if andb (Nat.leb first last) (Nat.leb last (length (proj1_sig s)))
      then Some (slice_segment s first last) else None).

Definition core_slice_index_SliceIndexRangeUsizeSlice_get {T : Type}
    (i : core_ops_range_Range usize) (s : slice T) : result (option (slice T)) :=
  slice_range_get s (usize_to_nat (core_ops_range_Range_start i))
                    (usize_to_nat (core_ops_range_Range_end_ i)).

Definition slice_range_index {T : Type} (s : slice T) (first last : nat)
    : result (slice T) :=
  bind (slice_range_get s first last)
    (fun part => match part with Some x => Ok x | None => Fail_ Failure end).

Definition slice_range_write {T : Type} (s : slice T) (first last : nat)
    (replacement : slice T) : slice T.
Proof.
  destruct (le_dec first last) as [ordered |]; [| exact s].
  destruct (le_dec last (length (proj1_sig s))) as [within |]; [| exact s].
  destruct (Nat.eq_dec (length (proj1_sig replacement)) (last - first))
    as [same_length |]; [| exact s].
  refine (exist _ (firstn first (proj1_sig s) ++ proj1_sig replacement ++
    skipn last (proj1_sig s)) _).
  rewrite !length_app, length_firstn, length_skipn, same_length.
  rewrite Nat.min_l by lia.
  replace (first + (last - first + (length (proj1_sig s) - last)))%nat
    with (length (proj1_sig s)) by lia.
  exact (proj2_sig s).
Defined.

Definition slice_range_get_mut {T : Type} (s : slice T) (first last : nat)
    : result (option (slice T) * (option (slice T) -> slice T)) :=
  bind (slice_range_get s first last) (fun part =>
    Ok (part, fun updated =>
      match updated with
      | Some replacement => slice_range_write s first last replacement
      | None => s
      end)).

Definition slice_range_index_mut {T : Type} (s : slice T) (first last : nat)
    : result (slice T * (slice T -> slice T)) :=
  bind (slice_range_index s first last)
    (fun part => Ok (part, slice_range_write s first last)).

Definition core_slice_index_SliceIndexRangeUsizeSlice_get_mut {T : Type}
    (i : core_ops_range_Range usize) (s : slice T) :=
  slice_range_get_mut s (usize_to_nat (core_ops_range_Range_start i))
                        (usize_to_nat (core_ops_range_Range_end_ i)).

Definition core_slice_index_SliceIndexRangeUsizeSlice_index {T : Type}
    (i : core_ops_range_Range usize) (s : slice T) :=
  slice_range_index s (usize_to_nat (core_ops_range_Range_start i))
                      (usize_to_nat (core_ops_range_Range_end_ i)).

Definition core_slice_index_SliceIndexRangeUsizeSlice_index_mut {T : Type}
    (i : core_ops_range_Range usize) (s : slice T) :=
  slice_range_index_mut s (usize_to_nat (core_ops_range_Range_start i))
                          (usize_to_nat (core_ops_range_Range_end_ i)).

Definition core_slice_index_SliceIndexRangeUsizeSlice_get_unchecked {T : Type}
    (i : core_ops_range_Range usize) (s : const_raw_ptr (slice T))
    : result (const_raw_ptr (slice T)) :=
  bind (core_slice_index_SliceIndexRangeUsizeSlice_index i (const_raw_ptr_v _ s))
    (fun part => Ok {| const_raw_ptr_v := part |}).

Definition core_slice_index_SliceIndexRangeUsizeSlice_get_unchecked_mut {T : Type}
    (i : core_ops_range_Range usize) (s : mut_raw_ptr (slice T))
    : result (mut_raw_ptr (slice T)) :=
  bind (core_slice_index_SliceIndexRangeUsizeSlice_index i (mut_raw_ptr_v _ s))
    (fun part => Ok {| mut_raw_ptr_v := part |}).
