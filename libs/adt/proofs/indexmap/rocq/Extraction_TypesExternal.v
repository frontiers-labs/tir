Module Extraction_TypesExternal.

(* Only the partial key-to-value function is observable in this model. *)
Definition std_collections_hash_map_HashMap_t (K V S A : Type) : Type := K -> option V.
Definition core_hash_BuildHasherDefault_t (H : Type) : Type := unit.
Definition alloc_alloc_Global : Type := unit.
Definition std_collections_hash_map_OccupiedEntry_t (K V A : Type) : Type := V.
Definition std_collections_hash_map_VacantEntry_t (K V A : Type) : Type := K * option V.

Parameter hashmap_fxhash_FxHasher_t : Type.

End Extraction_TypesExternal.
