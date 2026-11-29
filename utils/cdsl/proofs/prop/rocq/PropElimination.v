From Stdlib Require Import List ZArith.
Require Import Primitives Extraction_TypesExternal Extraction_Types Extraction_FunsExternal Extraction_Funs.
Import Primitives.Primitives Extraction_TypesExternal.Extraction_TypesExternal
  Extraction_Types.Extraction_Types Extraction_FunsExternal.Extraction_FunsExternal
  Extraction_Funs.Extraction_Funs.
Local Open Scope Primitives_scope.

Definition find_symbol {A : Type} (name : core_Sym_t) (entries : list (core_Sym_t * A)) : option A :=
  option_map snd (find (fun entry => to_Z (fst entry) =? to_Z name)%Z entries).

Definition declared_sort (sig : check_Signature_t) (name : core_Sym_t) : ast_Sort_t :=
  match find_symbol name (check_Signature_inds sig) with
  | Some ind => core_IndDecl_isort ind
  | None =>
      match find_symbol name (check_Signature_opaque_types sig) with
      | Some (_, sort) => sort
      | None => Ast_Sort_Type
      end
  end.

Definition observe_codomain (sig : check_Signature_t) (lvl : u32) (clos : core_Closure_t) :=
  nbe_apply_closure (check_Signature_values sig) (check_Signature_interner sig) clos
    (Core_Value_Neutral (Core_Neutral_Var (check_Signature_sym_wild sig) lvl)).

(* A universe itself has sort Type. A Pi whose codomain evaluates to Prop
   is classified as Prop by the compiler's sort policy. *)
Inductive PropositionType (sig : check_Signature_t) : u32 -> core_Value_t -> Prop :=
| InductiveProp lvl name args :
    declared_sort sig name = Ast_Sort_Prop ->
    PropositionType sig lvl (Core_Value_Ind name args)
| PiUniverseProp lvl param dom clos :
    observe_codomain sig lvl clos = Ok (Core_result_Result_Ok (Core_Value_Sort Ast_Sort_Prop)) ->
    PropositionType sig lvl (Core_Value_Pi param dom clos)
| PiInductiveProp lvl param dom clos name args :
    observe_codomain sig lvl clos = Ok (Core_result_Result_Ok (Core_Value_Ind name args)) ->
    declared_sort sig name = Ast_Sort_Prop ->
    PropositionType sig lvl (Core_Value_Pi param dom clos)
| PiNestedProp lvl param dom clos next_lvl next_param next_dom next_clos :
    observe_codomain sig lvl clos =
      Ok (Core_result_Result_Ok (Core_Value_Pi next_param next_dom next_clos)) ->
    u32_add lvl 1%u32 = Ok next_lvl ->
    PropositionType sig next_lvl (Core_Value_Pi next_param next_dom next_clos) ->
    PropositionType sig lvl (Core_Value_Pi param dom clos).

Local Lemma lookup_symbol {A : Type} (name : core_Sym_t) (entries : list (core_Sym_t * A)) :
  lookup core_borrow_Borrow_Blanket_borrow core_Sym_Insts_CoreCmpPartialEqSym_eq entries name =
    Ok (find_symbol name entries).
Proof.
  unfold find_symbol.
  induction entries as [| [key value] rest IH].
  - reflexivity.
  - cbn [lookup core_borrow_Borrow_Blanket_borrow core_Sym_Insts_CoreCmpPartialEqSym_eq
      bind find fst].
    unfold scalar_eqb.
    destruct (to_Z key =? to_Z name)%Z; [reflexivity | exact IH].
Qed.

Local Lemma hash_map_get_symbol {A : Type} (name : core_Sym_t)
    (entries : list (core_Sym_t * A)) :
  std_collections_hash_map_HashMap_get (A := alloc_alloc_Global)
    core_Sym_Insts_CoreCmpEq core_Sym_Insts_CoreHashHash
    (core_hash_BuildHasherDefault_Insts_CoreHashBuildHasher core_FxHasher_Insts_CoreDefaultDefault
      core_FxHasher_Insts_CoreHashHasher)
    (core_borrow_Borrow_Blanket core_Sym_t) core_Sym_Insts_CoreHashHash core_Sym_Insts_CoreCmpEq
    entries name = Ok (find_symbol name entries).
Proof. apply lookup_symbol. Qed.

Local Ltac simplify_sort :=
  cbn [check_Signature_sort_of_type alloc_rc_Rc_Insts_CoreConvertAsRef_as_ref alloc_rc_Rc_new bind].

Local Ltac use_declared_sort H sig name :=
  lazymatch type of H with
  | ?run = Ok _ =>
      let E := fresh in
      assert (E : run = Ok (declared_sort sig name)) by
        (simplify_sort; rewrite !hash_map_get_symbol; unfold declared_sort;
         destruct (find_symbol name (check_Signature_inds sig));
         [reflexivity | destruct (find_symbol name (check_Signature_opaque_types sig))
           as [[params opaque_sort] |]; reflexivity]);
      rewrite E in H; injection H as <-
  end.

Theorem production_sort_classifies_prop fuel sig lvl ty sort :
  check_Signature_sort_of_type fuel sig lvl ty = Ok sort ->
  (sort = Ast_Sort_Prop <-> PropositionType sig lvl ty).
Proof.
  revert lvl ty sort.
  induction fuel as [| fuel IH]; intros lvl ty sort.
  { discriminate. }
  destruct ty as [universe | param dom clos | | name args | | | | | ];
    try (simplify_sort; intro H; inversion H; subst; split; [discriminate | inversion 1]).
  - destruct universe; simplify_sort; intro H; inversion H; subst;
      (split; [discriminate | inversion 1]).
  - simplify_sort.
    fold (observe_codomain sig lvl clos).
    destruct (observe_codomain sig lvl clos) as [observed | failure] eqn:Hcod; cbn [bind].
    2: discriminate.
    destruct observed as [cod | err].
    2: {
      intro H; inversion H; subst.
      split; [discriminate | inversion 1; congruence].
    }
    destruct cod as [universe | next_param next_dom next_clos | | name args | | | | | ];
      try (intro H; inversion H; subst; split; [discriminate | inversion 1; congruence]).
    + destruct universe.
      * intro H; inversion H; subst. split; [discriminate | inversion 1; congruence].
      * intro H; inversion H; subst. split; [intro; now apply PiUniverseProp | reflexivity].
    + destruct (u32_add lvl 1%u32) as [next_lvl | failure] eqn:Hnext.
      2: discriminate.
      cbn [bind]. intro H.
      split.
      * intro Hprop. eapply PiNestedProp; [exact Hcod | exact Hnext | now apply (IH _ _ _ H)].
      * inversion 1; try congruence.
        match goal with
        | Hobs : observe_codomain _ _ _ = _, Hadd : u32_add _ _ = _,
          Hprop : PropositionType sig ?l (Core_Value_Pi ?p ?d ?c) |- _ =>
            rewrite Hcod in Hobs; inversion Hobs; subst;
            rewrite Hnext in Hadd; inversion Hadd; subst;
            now apply (IH _ _ _ H)
        end.
    + intro H. use_declared_sort H sig name.
      split.
      * intro Hprop. eapply PiInductiveProp with (name := name) (args := args); assumption.
      * inversion 1; try congruence.
  - intro H. use_declared_sort H sig name.
    split; [now constructor | inversion 1; assumption].
Qed.

Definition check_accepts fuel sig lvl scrut result : Prop :=
  exists sig', check_check_prop_elim fuel sig lvl scrut result =
    Ok (Core_result_Result_Ok tt, sig').

Theorem production_prop_elimination fuel sig lvl scrut result scrut_sort result_sort :
  check_Signature_sort_of_type fuel sig lvl scrut = Ok scrut_sort ->
  check_Signature_sort_of_type fuel sig lvl result = Ok result_sort ->
  (check_accepts fuel sig lvl scrut result <->
    (PropositionType sig lvl scrut -> PropositionType sig lvl result)).
Proof.
  intros Hscrut Hresult.
  pose proof (production_sort_classifies_prop _ _ _ _ _ Hscrut) as Hs.
  pose proof (production_sort_classifies_prop _ _ _ _ _ Hresult) as Hr.
  rewrite <- Hs, <- Hr.
  unfold check_accepts, check_check_prop_elim, check_Signature_is_prop_type.
  rewrite Hscrut, Hresult.
  destruct scrut_sort, result_sort;
    cbn [bind tir_cdsl_core_kernel_core_prop_elim_allowed];
    try solve [split; [intros _ H; first [exact H | reflexivity | discriminate] |
      intros _; exists sig; reflexivity]].
  destruct (check_prop_elim_error sig lvl scrut result) as [[msg sig'] | failure].
  all: split; [intros (? & H); discriminate | intro H; specialize (H eq_refl); discriminate].
Qed.

Theorem production_erasure_classification fuel sig lvl ty sort :
  check_Signature_sort_of_type fuel sig lvl ty = Ok sort ->
  (erase_is_erased_type fuel sig lvl ty = Ok true <->
    (exists universe, ty = Core_Value_Sort universe) \/ PropositionType sig lvl ty).
Proof.
  intro Hsort.
  pose proof (production_sort_classifies_prop _ _ _ _ _ Hsort) as H.
  rewrite <- H.
  unfold erase_is_erased_type.
  cbn [alloc_rc_Rc_Insts_CoreConvertAsRef_as_ref bind].
  destruct ty; cbn [bind].
  1: split; [left; eauto | reflexivity].
  all: unfold check_Signature_is_prop_type; rewrite Hsort.
  all: destruct sort; cbn [bind];
    [split; [discriminate | intros [[? Hbad] | Hbad]; discriminate] |
     split; [intros _; right; reflexivity | reflexivity]].
Qed.
