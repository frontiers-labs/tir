Lemma list_update_length {T} (xs : list T) i v :
    length (list_update xs i v) = length xs.
Proof. revert i. induction xs; intros [| i]; simpl; auto. Qed.

Definition slice_index_write {T} (s : slice T) (i : usize) (v : T) : slice T.
Proof.
  refine (exist _ (list_update (proj1_sig s) (usize_to_nat i) v) _).
  rewrite list_update_length. exact (proj2_sig s).
Defined.

Definition core_slice_index_usize_get {T} (i : usize) (s : slice T)
    : result (option T) := Ok (nth_error (proj1_sig s) (usize_to_nat i)).

Definition core_slice_index_usize_get_mut {T} (i : usize) (s : slice T)
    : result (option T * (option T -> slice T)) :=
  Ok (nth_error (proj1_sig s) (usize_to_nat i), fun updated =>
    match updated with None => s | Some v => slice_index_write s i v end).

Definition core_slice_index_usize_index {T} (i : usize) (s : slice T) : result T :=
  match nth_error (proj1_sig s) (usize_to_nat i) with
  | Some v => Ok v
  | None => Fail_ Failure
  end.

Definition core_slice_index_usize_index_mut {T} (i : usize) (s : slice T)
    : result (T * (T -> slice T)) :=
  bind (core_slice_index_usize_index i s) (fun v => Ok (v, slice_index_write s i)).

Definition core_slice_index_usize_get_unchecked {T} (i : usize) (s : const_raw_ptr (slice T))
    : result (const_raw_ptr T) :=
  bind (core_slice_index_usize_index i (const_raw_ptr_v _ s))
    (fun v => Ok {| const_raw_ptr_v := v |}).

Definition core_slice_index_usize_get_unchecked_mut {T} (i : usize) (s : mut_raw_ptr (slice T))
    : result (mut_raw_ptr T) :=
  bind (core_slice_index_usize_index i (mut_raw_ptr_v _ s))
    (fun v => Ok {| mut_raw_ptr_v := v |}).

Definition core_slice_index_SliceIndexUsizeSliceInst (T : Type) :
  core_slice_index_SliceIndex usize (slice T) T := {|
  core_slice_index_SliceIndex_get := core_slice_index_usize_get;
  core_slice_index_SliceIndex_get_mut := core_slice_index_usize_get_mut;
  core_slice_index_SliceIndex_get_unchecked := core_slice_index_usize_get_unchecked;
  core_slice_index_SliceIndex_get_unchecked_mut := core_slice_index_usize_get_unchecked_mut;
  core_slice_index_SliceIndex_index := core_slice_index_usize_index;
  core_slice_index_SliceIndex_index_mut := core_slice_index_usize_index_mut;
|}.

Definition alloc_vec_Vec_index {T Idx Output : Type}
    (inst : core_slice_index_SliceIndex Idx (slice T) Output)
    (xs : alloc_vec_Vec T) (i : Idx) : result Output :=
  core_slice_index_SliceIndex_index inst i xs.

Definition alloc_vec_Vec_index_mut {T Idx Output : Type}
    (inst : core_slice_index_SliceIndex Idx (slice T) Output)
    (xs : alloc_vec_Vec T) (i : Idx) : result (Output * (Output -> alloc_vec_Vec T)) :=
  core_slice_index_SliceIndex_index_mut inst i xs.
