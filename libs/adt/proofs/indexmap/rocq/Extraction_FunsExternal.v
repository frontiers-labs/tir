Require Import Primitives Extraction_TypesExternal Extraction_Types.
Import Primitives.Primitives Extraction_TypesExternal.Extraction_TypesExternal.
Import Extraction_Types.Extraction_Types.

Module Extraction_FunsExternal.

Definition core_hash_BuildHasherDefault_Insts_CoreHashBuildHasher_build_hasher
    {H : Type} (default : core_default_Default_t H) (_ : core_hash_Hasher_t H)
    (_ : core_hash_BuildHasherDefault_t H) : result H :=
  core_default_Default_t_default default.

Definition core_hash_BuildHasherDefault_Insts_CoreDefaultDefault_default (H : Type)
    : result (core_hash_BuildHasherDefault_t H) := Ok tt.

Definition core_option_Option_map {T U F : Type} (inst : core_ops_function_FnOnce_t F T U)
    (x : option T) (f : F) : result (option U) :=
  match x with
  | None => Ok None
  | Some x => bind (core_ops_function_FnOnce_t_call_once inst f x) (fun y => Ok (Some y))
  end.

Parameter hashmap_fxhash_FxHasher_Insts_CoreDefaultDefault_default :
  result hashmap_fxhash_FxHasher_t.
Parameter hashmap_fxhash_FxHasher_Insts_CoreHashHasher_write :
  hashmap_fxhash_FxHasher_t -> slice u8 -> result hashmap_fxhash_FxHasher_t.
Parameter hashmap_fxhash_FxHasher_Insts_CoreHashHasher_finish :
  hashmap_fxhash_FxHasher_t -> result u64.

Local Definition fx_hasher : core_hash_Hasher_t hashmap_fxhash_FxHasher_t :=
  mkcore_hash_Hasher_t hashmap_fxhash_FxHasher_Insts_CoreHashHasher_finish
    hashmap_fxhash_FxHasher_Insts_CoreHashHasher_write.

Definition rust_eq {K} (eq : core_cmp_Eq_t K) : K -> K -> result bool :=
  core_cmp_PartialEq_t_eq (core_cmp_Eq_tcore_cmp_Eq_t_PartialEqInst eq).

(* Rust equality agrees with Rocq equality. Hash callbacks succeed with the
   selected hasher. The pure callback gives a stable hash for equal keys. *)
Record LawfulKeys {K} (eq : core_cmp_Eq_t K) (hash : core_hash_Hash_t K) : Prop := {
  keys_eq : forall x y, exists b, rust_eq eq x y = Ok b /\ (b = true <-> x = y);
  keys_hash : forall k, exists state,
    bind hashmap_fxhash_FxHasher_Insts_CoreDefaultDefault_default
      (core_hash_Hash_t_hash hash fx_hasher k) = Ok state
}.

(* A successful entry request may require allocation and available bucket space. *)
Parameter CanEntry :
  forall {K V S A}, std_collections_hash_map_HashMap_t K V S A -> K -> bool.

Definition map_set {K V} (eq : core_cmp_Eq_t K) (m : K -> option V)
    (k : K) (v : V) (q : K) : option V :=
  match rust_eq eq q k with
  | Ok true => Some v
  | _ => m q
  end.

Definition std_collections_hash_map_HashMap_entry {K V S A H}
    (eq : core_cmp_Eq_t K) (_ : core_hash_Hash_t K) (_ : core_hash_BuildHasher_t S H)
    (m : std_collections_hash_map_HashMap_t K V S A) (k : K)
    : result (std_collections_hash_map_Entry_t K V A *
        (std_collections_hash_map_Entry_t K V A -> std_collections_hash_map_HashMap_t K V S A)) :=
  if @CanEntry K V S A m k then
    let e := match m k with
      | Some v => Std_collections_hash_map_Entry_Occupied v
      | None => Std_collections_hash_map_Entry_Vacant (k, None)
      end in
    Ok (e, fun updated =>
      match updated with
      | Std_collections_hash_map_Entry_Occupied _ => m
      | Std_collections_hash_map_Entry_Vacant (key, Some v) => map_set eq m key v
      | Std_collections_hash_map_Entry_Vacant (_, None) => m
      end)
  else Fail_ Failure.

(* General borrowed lookup remains abstract. The theorem uses identity Borrow. *)
Parameter std_collections_hash_map_HashMap_get :
  forall {K V S A Q H} (eq : core_cmp_Eq_t K) (hash : core_hash_Hash_t K)
    (build : core_hash_BuildHasher_t S H) (borrow : core_borrow_Borrow_t K Q),
    core_hash_Hash_t Q -> core_cmp_Eq_t Q ->
    std_collections_hash_map_HashMap_t K V S A -> Q -> result (option V).

Parameter get_identity :
  forall {K V S A H} (eq : core_cmp_Eq_t K) (hash : core_hash_Hash_t K)
    (build : core_hash_BuildHasher_t S H) (borrow : core_borrow_Borrow_t K K)
    (m : std_collections_hash_map_HashMap_t K V S A) (k : K),
    (forall x, core_borrow_Borrow_t_borrow borrow x = Ok x) ->
    LawfulKeys eq hash ->
    @std_collections_hash_map_HashMap_get K V S A K H eq hash build borrow hash eq m k = Ok (m k).

Definition std_collections_hash_map_HashMapKVSGlobal_Insts_CoreDefaultDefault_default
    (K V : Type) {S : Type} (_ : core_default_Default_t S)
    : result (std_collections_hash_map_HashMap_t K V S alloc_alloc_Global) :=
  Ok (fun _ => None).

Definition std_collections_hash_map_OccupiedEntry_get {K V A}
    (entry : std_collections_hash_map_OccupiedEntry_t K V A) : result V := Ok entry.

Definition std_collections_hash_map_VacantEntry_key {K V A}
    (entry : std_collections_hash_map_VacantEntry_t K V A) : result K := Ok (fst entry).

Definition std_collections_hash_map_VacantEntry_insert {K V A}
    (entry : std_collections_hash_map_VacantEntry_t K V A) (v : V)
    : result (V * (V -> std_collections_hash_map_VacantEntry_t K V A)) :=
  Ok (v, fun x => (fst entry, Some x)).

End Extraction_FunsExternal.
