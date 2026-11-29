From Stdlib Require Import Lia List ZArith.
Require Import Primitives Extraction_TypesExternal Extraction_Types Extraction_FunsExternal Extraction_Funs.
Import ListNotations.
Import Primitives.Primitives Extraction_TypesExternal.Extraction_TypesExternal.
Import Extraction_Types.Extraction_Types Extraction_FunsExternal.Extraction_FunsExternal.
Import Extraction_Funs.Extraction_Funs.
Local Open Scope nat_scope.

Local Notation IndexMap := hashmap_indexmap_IndexMap_t.
Local Notation indices := hashmap_indexmap_IndexMap_indices.
Local Notation keys := hashmap_indexmap_IndexMap_keys.
Local Notation values := hashmap_indexmap_IndexMap_values.
Local Notation elems := alloc_vec_Vec_to_list.

Definition items {K V} (m : IndexMap K V) : list (K * V) :=
  combine (elems (keys m)) (elems (values m)).

(* Every key occurs once, and its hash index is exactly its position. *)
Record Valid {K V} (m : IndexMap K V) : Prop := {
  same_length : length (elems (keys m)) = length (elems (values m));
  unique : NoDup (elems (keys m));
  indexed : forall q n,
    (exists i, indices m q = Some i /\ usize_to_nat i = n) <->
    nth_error (elems (keys m)) n = Some q
}.

Lemma with_index {K V} (m : IndexMap K V) (valid : Valid m) (q : K) (i : usize) :
    indices m q = Some i -> nth_error (elems (keys m)) (usize_to_nat i) = Some q.
Proof. intro at_i. apply (indexed _ valid). now exists i. Qed.

Lemma value_exists {K V} (m : IndexMap K V) (valid : Valid m) (q : K) (i : usize)
    (at_i : indices m q = Some i) :
    exists v, nth_error (elems (values m)) (usize_to_nat i) = Some v.
Proof.
  apply (with_index _ valid) in at_i.
  destruct (nth_error (elems (values m)) (usize_to_nat i)) eqn:at_value.
  - now eexists.
  - apply nth_error_None in at_value.
    assert (key_bound : usize_to_nat i < length (elems (keys m))).
    { apply nth_error_Some. rewrite at_i. discriminate. }
    pose proof (same_length _ valid). lia.
Qed.

Lemma lookup_none {K V} (m : IndexMap K V) (valid : Valid m) (q : K) :
    indices m q = None <-> ~ In q (elems (keys m)).
Proof.
  split.
  - intros absent in_keys.
    apply In_nth_error in in_keys as [n at_n].
    apply (indexed _ valid) in at_n as [i [found _]]. congruence.
  - intros absent. destruct (indices m q) as [i |] eqn:found; [| reflexivity].
    apply (with_index _ valid) in found.
    apply nth_error_In in found. contradiction.
Qed.

Lemma combine_nth {K V} (ks : list K) (vs : list V) (i : nat) (k : K) (v : V) :
    nth_error (combine ks vs) i = Some (k, v) <->
    nth_error ks i = Some k /\ nth_error vs i = Some v.
Proof.
  revert vs i. induction ks as [| key ks IH]; intros [| val vs] [| i];
    simpl; try solve [split; [discriminate | intros [Hk Hv]; congruence]].
  - split.
    + intros H. injection H as -> ->. auto.
    + intros [Hk Hv]. now injection Hk as ->; injection Hv as ->.
  - apply IH.
Qed.

Theorem new_valid {K V} (eq : core_cmp_Eq_t K) (hash : core_hash_Hash_t K) :
    exists m : IndexMap K V,
      hashmap_indexmap_IndexMap_new V eq hash = Ok m /\ Valid m /\ items m = [].
Proof.
  eexists. split; [reflexivity |]. split; [| reflexivity].
  constructor.
  - reflexivity.
  - constructor.
  - intros q n. destruct n; simpl; split.
    all: try discriminate. all: intros [i [H _]]; discriminate.
Qed.

Lemma vec_index {V} (xs : alloc_vec_Vec V) i v
    (in_bounds : nth_error (elems xs) (usize_to_nat i) = Some v) :
    alloc_vec_Vec_index (core_slice_index_SliceIndexUsizeSliceInst V) xs i = Ok v.
Proof.
  change ((match nth_error (elems xs) (usize_to_nat i) with
    | Some value => Ok value
    | None => Fail_ Failure
    end) = Ok v).
  now rewrite in_bounds.
Qed.

Theorem get_correct {K V} (eq : core_cmp_Eq_t K) (hash : core_hash_Hash_t K)
    (borrow : core_borrow_Borrow_t K K)
    (hborrow : forall k, core_borrow_Borrow_t_borrow borrow k = Ok k)
    (lawful : LawfulKeys eq hash)
    (m : IndexMap K V) (valid : Valid m) (k : K) :
    exists value, hashmap_indexmap_IndexMap_get eq hash borrow hash eq m k = Ok value /\
      (value = None <-> ~ In k (elems (keys m))) /\
      forall v, value = Some v <-> In (k, v) (items m).
Proof.
  unfold hashmap_indexmap_IndexMap_get. rewrite get_identity by assumption.
  destruct (indices m k) as [i |] eqn:at_i.
  - destruct (value_exists _ valid _ _ at_i) as [v at_v].
    exists (Some v).
    split.
    { cbn [bind core_option_Option_map
        hashmap_indexmap_IndexMap_get_closure_Insts_CoreOpsFunctionFnOnceTupleShared0UsizeShared1V
        core_ops_function_FnOnce_t_call_once
        hashmap_indexmap_IndexMap_get_closure_Insts_CoreOpsFunctionFnOnceTupleShared0UsizeShared1V_call_once].
      unfold hashmap_indexmap_IndexMap_get_closure_Insts_CoreOpsFunctionFnOnceTupleShared0UsizeShared1V_call_once.
      now rewrite (vec_index _ _ _ at_v). }
    split.
    + pose proof (nth_error_In _ _ (with_index _ valid _ _ at_i)).
      split; [discriminate | contradiction].
    + intros w. split.
      * intros H. injection H as <-. apply nth_error_In with (n := usize_to_nat i).
        apply combine_nth. split; [now apply (with_index _ valid) | exact at_v].
      * intros present. apply In_nth_error in present as [n at_n].
        apply combine_nth in at_n as [at_key at_value].
        apply (indexed _ valid) in at_key as [j [at_j index_j]].
        assert (i = j) by congruence. subst j n. congruence.
  - exists None. split; [reflexivity |]. split.
    + split; [intros _; now apply (lookup_none _ valid) | auto].
    + intros v. split; [discriminate |].
      intros present. apply In_nth_error in present as [n at_n].
      apply combine_nth in at_n as [at_key _].
      apply (indexed _ valid) in at_key as [i [found _]]. congruence.
Qed.

Lemma vec_index_mut {V} (xs : alloc_vec_Vec V) i v
    (in_bounds : nth_error (elems xs) (usize_to_nat i) = Some v) :
    alloc_vec_Vec_index_mut (core_slice_index_SliceIndexUsizeSliceInst V) xs i =
    Ok (v, slice_index_write xs i).
Proof.
  change (bind (alloc_vec_Vec_index (core_slice_index_SliceIndexUsizeSliceInst V) xs i)
    (fun value => Ok (value, slice_index_write xs i)) = Ok (v, slice_index_write xs i)).
  now rewrite (vec_index _ _ _ in_bounds).
Qed.

Parameter CanPush : forall {V}, alloc_vec_Vec V -> V -> Prop.

Lemma push_ok {V} (xs : alloc_vec_Vec V) v
    (bound : (Z.of_nat (length (elems xs)) < usize_max)%Z)
    (_ : CanPush xs v) :
    exists updated, alloc_vec_Vec_push xs v = Ok updated /\ elems updated = elems xs ++ [v].
Proof.
  assert (fits : scalar_le_max Usize (Z.of_nat (length (elems xs ++ [v]))) = true).
  { unfold scalar_le_max. apply Bool.orb_true_iff. right.
    apply Z.leb_le. change (Z.of_nat (length (elems xs ++ [v])) <= usize_max)%Z.
    rewrite length_app. simpl. lia. }
  unfold alloc_vec_Vec_push, alloc_vec_Vec_bind, bind.
  generalize (scalar_le_max_valid Usize (Z.of_nat (length (elems xs ++ [v])))).
  rewrite fits. intro check. eexists. split; reflexivity.
Qed.

Lemma combine_update {K V} (ks : list K) (vs : list V) i k v
    (at_i : nth_error ks i = Some k) :
    combine ks (list_update vs i v) = list_update (combine ks vs) i (k, v).
Proof.
  revert vs i at_i. induction ks as [| key ks IH]; intros [| val vs] [| i] at_i; simpl in *;
    try reflexivity.
  - now injection at_i as ->.
  - now rewrite (IH vs i at_i).
Qed.

Lemma combine_snoc {K V} (ks : list K) (vs : list V) k v
    (same : length ks = length vs) :
    combine (ks ++ [k]) (vs ++ [v]) = combine ks vs ++ [(k, v)].
Proof.
  revert vs same. induction ks as [| key ks IH]; intros [| val vs] same;
    simpl in *; try discriminate; [reflexivity |].
  f_equal. apply IH. lia.
Qed.

Lemma NoDup_snoc {K} (ks : list K) k :
    NoDup ks -> ~ In k ks -> NoDup (ks ++ [k]).
Proof.
  intros unique absent. apply (NoDup_Add (Add_app k ks [])).
  now rewrite app_nil_r.
Qed.

Lemma len_index {V} (xs : alloc_vec_Vec V) :
    usize_to_nat (alloc_vec_Vec_len xs) = length (elems xs).
Proof. unfold usize_to_nat, to_Z, alloc_vec_Vec_len, alloc_vec_Vec_length. simpl. lia. Qed.

Lemma valid_snoc {K V} (m : IndexMap K V) (valid : Valid m)
    (eq : core_cmp_Eq_t K) (hash : core_hash_Hash_t K) (lawful : LawfulKeys eq hash)
    (k : K) (v : V) (absent : indices m k = None) (ks : alloc_vec_Vec K) (vs : alloc_vec_Vec V)
    (app_keys : elems ks = elems (keys m) ++ [k])
    (app_values : elems vs = elems (values m) ++ [v]) :
    Valid (mkhashmap_indexmap_IndexMap_t
      (map_set eq (indices m) k (alloc_vec_Vec_len (values m))) ks vs).
Proof.
  pose proof (same_length _ valid) as same.
  pose proof (proj1 (lookup_none _ valid _) absent) as not_in.
  constructor; cbn [keys values indices]; rewrite ?app_keys, ?app_values.
  - rewrite !length_app, same. reflexivity.
  - apply NoDup_snoc; [exact (unique _ valid) | exact not_in].
  - intros q n.
    destruct (keys_eq _ _ lawful q k) as [b [cmp eqb_iff]].
    unfold map_set. rewrite cmp.
    destruct b.
    + assert (q = k) by (apply eqb_iff; reflexivity). subst q.
      split.
      * intros [i [index_at at_n]]. injection index_at as <-. subst n.
        rewrite len_index, <- same, nth_error_app2 by lia.
        now rewrite Nat.sub_diag.
      * intros at_n. exists (alloc_vec_Vec_len (values m)). split; [reflexivity |].
        rewrite len_index, <- same.
        destruct (Nat.lt_ge_cases n (length (elems (keys m)))) as [inside | after].
        -- rewrite nth_error_app1 in at_n by exact inside.
           apply nth_error_In in at_n. contradiction.
        -- rewrite nth_error_app2 in at_n by exact after.
           destruct (n - length (elems (keys m))) eqn:local; [lia |].
           destruct n0; discriminate.
    + assert (different : q <> k) by (intros same_q; apply eqb_iff in same_q; discriminate).
      rewrite (indexed _ valid).
      destruct (Nat.lt_ge_cases n (length (elems (keys m)))) as [inside | after].
      * now rewrite nth_error_app1.
      * rewrite nth_error_app2 by exact after.
        assert (outside : nth_error (elems (keys m)) n = None)
          by (apply nth_error_None; exact after).
        rewrite outside. split; [discriminate |].
        intros at_n. apply nth_error_In in at_n.
        destruct at_n as [equal | []]. exfalso. apply different. symmetry. exact equal.
Qed.

(* Insert preserves the invariant and implements the sequence update.
   Growth and faithful cloning are required only for a new key. *)
Theorem insert_correct {K V} (clone : core_clone_Clone K)
    (eq : core_cmp_Eq_t K) (hash : core_hash_Hash_t K) (lawful : LawfulKeys eq hash)
    (m : IndexMap K V) (valid : Valid m) (k : K) (v : V)
    (entry_ok : @CanEntry K usize (core_hash_BuildHasherDefault_t hashmap_fxhash_FxHasher_t)
      alloc_alloc_Global (indices m) k = true)
    (growth : indices m k = None -> CanPush (keys m) k /\ CanPush (values m) v)
    (clone_ok : indices m k = None -> core_clone_Clone_clone clone k = Ok k)
    (capacity : indices m k = None -> (Z.of_nat (length (elems (keys m))) < usize_max)%Z) :
    exists old m', hashmap_indexmap_IndexMap_insert clone eq hash m k v = Ok (old, m') /\ Valid m' /\
      match indices m k with
      | None => old = None /\ items m' = items m ++ [(k, v)]
      | Some i => old = nth_error (elems (values m)) (usize_to_nat i) /\
          keys m' = keys m /\ items m' = list_update (items m) (usize_to_nat i) (k, v)
      end.
Proof.
  pose proof (same_length _ valid) as same.
  unfold hashmap_indexmap_IndexMap_insert at 1.
  unfold std_collections_hash_map_HashMap_entry. rewrite entry_ok.
  destruct (indices m k) as [i |] eqn:at_i.
  - destruct (value_exists _ valid _ _ at_i) as [old at_value].
    cbn [bind std_collections_hash_map_OccupiedEntry_get].
    rewrite (vec_index_mut _ _ _ at_value). cbn [bind core_mem_replace].
    eexists _, _. split; [reflexivity |].
    split.
    + constructor; cbn [keys values indices slice_index_write elems proj1_sig].
      * now rewrite list_update_length.
      * exact (unique _ valid).
      * exact (indexed _ valid).
    + split; [symmetry; exact at_value |].
      split; [reflexivity |].
      unfold items. cbn [keys values slice_index_write elems proj1_sig].
      apply combine_update. now apply (with_index _ valid).
  - specialize (clone_ok eq_refl). specialize (capacity eq_refl).
    destruct (growth eq_refl) as [keys_grow values_grow].
    destruct (push_ok _ _ capacity keys_grow) as [ks [ks_result app_keys]].
    destruct (push_ok (values m) v ltac:(now rewrite <- same) values_grow)
      as [vs [vs_result app_values]].
    cbn [bind std_collections_hash_map_VacantEntry_key fst].
    rewrite clone_ok. cbn [bind]. rewrite ks_result.
    cbn [bind std_collections_hash_map_VacantEntry_insert fst].
    rewrite vs_result. cbn [bind].
    eexists _, _. split; [reflexivity |].
    split.
    + exact (valid_snoc _ valid _ _ lawful _ _ at_i _ _ app_keys app_values).
    + split; [reflexivity |].
      unfold items. cbn [keys values]. rewrite app_keys, app_values.
      now apply combine_snoc.
Qed.
