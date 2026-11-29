Require Import Primitives Extraction_Types.
Import Primitives.Primitives Extraction_Types.Extraction_Types.
From Stdlib Require Import List.

Module Extraction_FunsExternal.

Definition core_ops_range_RangeFromUsize_Insts_CoreSliceIndexSliceIndexSliceSlice_get
    {T : Type} (r : core_ops_range_RangeFrom_t usize) (s : slice T)
    : result (option (slice T)) :=
  slice_range_get s (usize_to_nat (core_ops_range_RangeFrom_start r))
                    (length (proj1_sig s)).

Definition core_ops_range_RangeFromUsize_Insts_CoreSliceIndexSliceIndexSliceSlice_index
    {T : Type} (r : core_ops_range_RangeFrom_t usize) (s : slice T) :=
  slice_range_index s (usize_to_nat (core_ops_range_RangeFrom_start r))
                      (length (proj1_sig s)).

Definition core_ops_range_RangeFromUsize_Insts_CoreSliceIndexSliceIndexSliceSlice_index_mut
    {T : Type} (r : core_ops_range_RangeFrom_t usize) (s : slice T) :=
  slice_range_index_mut s (usize_to_nat (core_ops_range_RangeFrom_start r))
                          (length (proj1_sig s)).

Definition core_ops_range_RangeFromUsize_Insts_CoreSliceIndexSliceIndexSliceSlice_get_mut
    {T : Type} (r : core_ops_range_RangeFrom_t usize) (s : slice T) :=
  slice_range_get_mut s (usize_to_nat (core_ops_range_RangeFrom_start r))
                        (length (proj1_sig s)).

Definition core_ops_range_RangeFromUsize_Insts_CoreSliceIndexSliceIndexSliceSlice_get_unchecked
    {T : Type} (r : core_ops_range_RangeFrom_t usize) (s : const_raw_ptr (slice T))
    : result (const_raw_ptr (slice T)) :=
  bind (core_ops_range_RangeFromUsize_Insts_CoreSliceIndexSliceIndexSliceSlice_index r
    (const_raw_ptr_v _ s)) (fun part => Ok {| const_raw_ptr_v := part |}).

Definition core_ops_range_RangeFromUsize_Insts_CoreSliceIndexSliceIndexSliceSlice_get_unchecked_mut
    {T : Type} (r : core_ops_range_RangeFrom_t usize) (s : mut_raw_ptr (slice T))
    : result (mut_raw_ptr (slice T)) :=
  bind (core_ops_range_RangeFromUsize_Insts_CoreSliceIndexSliceIndexSliceSlice_index r
    (mut_raw_ptr_v _ s)) (fun part => Ok {| mut_raw_ptr_v := part |}).

(* Rust's partition_point contract for a partitioned predicate and unchanged closure. *)
Parameter core_slice_Slice_partition_point :
  forall {T F : Type}, core_ops_function_FnMut_t F T bool -> slice T -> F -> result usize.

Parameter partition_point_split :
  forall {T F : Type} (fn : core_ops_function_FnMut_t F T bool)
    (s : slice T) (c : F) (p : T -> bool) (k : usize),
    (forall x, In x (proj1_sig s) -> core_ops_function_FnMut_t_call_mut fn c x = Ok (p x, c)) ->
    (usize_to_nat k <= length (proj1_sig s))%nat ->
    (forall i x, nth_error (proj1_sig s) i = Some x -> p x = Nat.ltb i (usize_to_nat k)) ->
    core_slice_Slice_partition_point fn s c = Ok k.

End Extraction_FunsExternal.
