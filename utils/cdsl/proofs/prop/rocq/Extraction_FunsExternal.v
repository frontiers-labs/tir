From Stdlib Require Import List ZArith.
Require Import Primitives Extraction_TypesExternal Extraction_Types.
Import Primitives.Primitives Extraction_TypesExternal.Extraction_TypesExternal
  Extraction_Types.Extraction_Types.
Module Extraction_FunsExternal.
Import ListNotations.
Local Open Scope Primitives_scope.

Definition core_borrow_Borrow_Blanket_borrow {T : Type} (x : T) : result T := Ok x.

Definition U64_Insts_CoreDefaultDefault_default : result u64 := Ok 0%u64.

Definition core_hash_BuildHasherDefault_Insts_CoreHashBuildHasher_build_hasher
    {H : Type} (default : core_default_Default_t H) (_ : core_hash_Hasher_t H)
    (_ : core_hash_BuildHasherDefault_t H) : result H :=
  core_default_Default_t_default default.

Definition U32_Insts_CoreHashHash_hash {H : Type} (hasher : core_hash_Hasher_t H)
    (key : u32) (state : H) : result H :=
  core_hash_Hasher_t_write_u32 hasher state key.

(* The generated trait dictionary carries these callbacks. The associative
   lookup model below does not invoke them. *)
Parameter fxhasher_callbacks : core_hash_Hasher_t core_FxHasher_t.

Definition core_FxHasher_Insts_CoreHashHasher_finish := core_hash_Hasher_t_finish fxhasher_callbacks.
Definition core_FxHasher_Insts_CoreHashHasher_write := core_hash_Hasher_t_write fxhasher_callbacks.
Definition core_FxHasher_Insts_CoreHashHasher_write_u32 := core_hash_Hasher_t_write_u32 fxhasher_callbacks.
Definition core_FxHasher_Insts_CoreHashHasher_write_u64 := core_hash_Hasher_t_write_u64 fxhasher_callbacks.
Definition core_FxHasher_Insts_CoreHashHasher_write_usize := core_hash_Hasher_t_write_usize fxhasher_callbacks.

(* The map model observes lookup by key equality. The extracted calls use the
   blanket identity Borrow implementation and scalar equality on Sym. *)
Fixpoint lookup {K V Q : Type} (borrow : K -> result Q) (eq : Q -> Q -> result bool)
    (entries : list (K * V)) (key : Q) : result (option V) :=
  match entries with
  | nil => Ok None
  | (k, v) :: tail =>
      k' <- borrow k;
      equal <- eq k' key;
      if equal then Ok (Some v) else lookup borrow eq tail key
  end.

Definition std_collections_hash_map_HashMap_get {K V S A Q H : Type}
    (_ : core_cmp_Eq_t K) (_ : core_hash_Hash_t K) (_ : core_hash_BuildHasher_t S H)
    (borrow : core_borrow_Borrow_t K Q) (_ : core_hash_Hash_t Q) (eq : core_cmp_Eq_t Q)
    (entries : std_collections_hash_map_HashMap_t K V S A) (key : Q) : result (option V) :=
  lookup (core_borrow_Borrow_t_borrow borrow)
    (core_cmp_PartialEq_t_eq (core_cmp_Eq_tcore_cmp_Eq_t_PartialEqInst eq)) entries key.

Definition alloc_rc_Rc_new {T : Type} (x : T) : result (alloc_rc_Rc_t T) := Ok x.

Definition alloc_rc_Rc_Insts_CoreOpsDerefDeref_deref {T : Type} (_ : Type)
    (x : alloc_rc_Rc_t T) : result T := Ok x.

Definition alloc_rc_Rc_Insts_CoreConvertAsRef_as_ref {T : Type} (_ : Type)
    (x : alloc_rc_Rc_t T) : result T := Ok x.

(* Normalization and diagnostic formatting are external to the sort policy.
   The proof states the required normalization observations explicitly. *)
Parameter nbe_apply_closure
  :
  std_collections_hash_map_HashMap_t core_Sym_t (alloc_rc_Rc_t core_Value_t)
    (core_hash_BuildHasherDefault_t core_FxHasher_t) alloc_alloc_Global ->
    core_Interner_t -> core_Closure_t -> alloc_rc_Rc_t core_Value_t -> result
    (core_result_Result_t (alloc_rc_Rc_t core_Value_t) error_Error_t)
.

Parameter check_prop_elim_error
  :
  check_Signature_t -> u32 -> alloc_rc_Rc_t core_Value_t -> alloc_rc_Rc_t
    core_Value_t -> result (error_Error_t * check_Signature_t)
.

End Extraction_FunsExternal.
