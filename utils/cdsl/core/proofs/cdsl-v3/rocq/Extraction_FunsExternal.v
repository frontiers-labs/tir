From Stdlib Require Import List ZArith Lia.
Require Import Primitives.
Import ListNotations Primitives.Primitives.
Module Extraction_FunsExternal.

Definition alloc_alloc_Global : Type := unit.

Definition vec_pop_tail {T : Type} (v : alloc_vec_Vec T) : alloc_vec_Vec T.
Proof.
  refine (exist _ (rev (tl (rev (proj1_sig v)))) _).
  rewrite length_rev.
  pose proof (proj2_sig v) as Hbound.
  change (Z.of_nat (length (proj1_sig v)) <= usize_max) in Hbound.
  rewrite <- (length_rev (proj1_sig v)) in Hbound.
  destruct (rev (proj1_sig v)); simpl in *; lia.
Defined.

Definition alloc_vec_Vec_pop {T : Type} (_ : Type) (v : alloc_vec_Vec T) :
    result (option T * alloc_vec_Vec T) :=
  Ok (hd_error (rev (proj1_sig v)), vec_pop_tail v).

Definition alloc_vec_Vec_deref_mut {T : Type} (v : alloc_vec_Vec T) :
    slice T * (slice T -> alloc_vec_Vec T) :=
  (v, fun s => s).

Definition core_slice_Slice_reverse {T : Type} (v : slice T) : slice T.
Proof.
  destruct v as [xs Hxs].
  refine (exist _ (rev xs) _).
  now rewrite length_rev.
Defined.

End Extraction_FunsExternal.
