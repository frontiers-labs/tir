Module Extraction_TypesExternal.

Definition alloc_alloc_Global : Type := unit.
Definition alloc_rc_Rc_t (T : Type) : Type := T.
Definition core_hash_BuildHasherDefault_t (_ : Type) : Type := unit.
Definition std_collections_hash_map_HashMap_t (K V _ _ : Type) : Type := list (K * V).

(* The selected functions do not operate on vectors. The list model keeps
   recursive AST and semantic value declarations strictly positive. *)
Definition alloc_vec_Vec (T : Type) : Type := list T.

End Extraction_TypesExternal.
