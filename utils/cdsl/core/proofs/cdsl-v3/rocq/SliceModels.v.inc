Definition slice_len {T : Type} (s : slice T) : usize.
Proof.
  refine (exist _ (Z.of_nat (length (proj1_sig s))) _).
  change (0 <= Z.of_nat (length (proj1_sig s)) <= usize_max).
  split; [lia | exact (proj2_sig s)].
Defined.

Definition slice_index_usize {T : Type} (s : slice T) (i : usize) : result T :=
  match nth_error (proj1_sig s) (Z.to_nat (to_Z i)) with
  | Some x => Ok x
  | None => Fail_ Failure
  end.
