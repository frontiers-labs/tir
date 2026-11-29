From Stdlib Require Import Bool Lia List ZArith.
Require Import KernelSpec KernelCalculus Primitives Extraction_Types Extraction_Funs Tegg.
Import ListNotations Primitives.Primitives Extraction_Types.Extraction_Types
  Extraction_Funs.Extraction_Funs.
Local Open Scope Primitives_scope.

Fixpoint toRustTy (t : Ty) : kernel_core_Ty_t :=
  match t with
  | TInt => Kernel_core_Ty_Int
  | TBool => Kernel_core_Ty_Bool
  | TProof => Kernel_core_Ty_Proof
  | TOpt t => Kernel_core_Ty_Opt (toRustTy t)
  | TArr a b => Kernel_core_Ty_Arr (toRustTy a) (toRustTy b)
  end.

Fixpoint fromRustTy (t : kernel_core_Ty_t) : Ty :=
  match t with
  | Kernel_core_Ty_Int => TInt
  | Kernel_core_Ty_Bool => TBool
  | Kernel_core_Ty_Proof => TProof
  | Kernel_core_Ty_Opt t => TOpt (fromRustTy t)
  | Kernel_core_Ty_Arr a b => TArr (fromRustTy a) (fromRustTy b)
  end.

Fixpoint fromRustCtx (ctx : kernel_core_TyList_t) : list Ty :=
  match ctx with
  | Kernel_core_TyList_Nil => []
  | Kernel_core_TyList_Cons head tail => fromRustTy head :: fromRustCtx tail
  end.

Fixpoint fromRustTerm (t : kernel_core_Term_t) : Term :=
  match t with
  | Kernel_core_Term_Var i => Var (usize_to_nat i)
  | Kernel_core_Term_LitInt n => LitInt (to_Z n)
  | Kernel_core_Term_LitBool b => LitBool b
  | Kernel_core_Term_Add a b => Add (fromRustTerm a) (fromRustTerm b)
  | Kernel_core_Term_Lam dom body => Lam (fromRustTy dom) (fromRustTerm body)
  | Kernel_core_Term_App f a => App (fromRustTerm f) (fromRustTerm a)
  | Kernel_core_Term_LetE ann rhs body => LetE (fromRustTy ann) (fromRustTerm rhs) (fromRustTerm body)
  | Kernel_core_Term_NoneE elem => NoneE (fromRustTy elem)
  | Kernel_core_Term_SomeE v => SomeE (fromRustTerm v)
  | Kernel_core_Term_MatchOpt s n c => MatchOpt (fromRustTerm s) (fromRustTerm n) (fromRustTerm c)
  | Kernel_core_Term_MkProof => MkProof
  | Kernel_core_Term_MatchProof s b => MatchProof (fromRustTerm s) (fromRustTerm b)
  end.

Fixpoint fromRustML (e : kernel_core_MlExpr_t) : MLExpr :=
  match e with
  | Kernel_core_MlExpr_Var i => MLVar (usize_to_nat i)
  | Kernel_core_MlExpr_LitInt n => MLLitInt (to_Z n)
  | Kernel_core_MlExpr_LitBool b => MLLitBool b
  | Kernel_core_MlExpr_Add a b => MLAdd (fromRustML a) (fromRustML b)
  | Kernel_core_MlExpr_Lam b => MLLam (fromRustML b)
  | Kernel_core_MlExpr_App f a => MLApp (fromRustML f) (fromRustML a)
  | Kernel_core_MlExpr_LetE v b => MLLetE (fromRustML v) (fromRustML b)
  | Kernel_core_MlExpr_None => MLNone
  | Kernel_core_MlExpr_Some v => MLSome (fromRustML v)
  | Kernel_core_MlExpr_MatchOpt s n c => MLMatchOpt (fromRustML s) (fromRustML n) (fromRustML c)
  | Kernel_core_MlExpr_Erased => MLErased
  end.

Lemma from_to_ty (t : Ty) : fromRustTy (toRustTy t) = t.
Proof. induction t; simpl; congruence. Qed.

Lemma to_from_ty (t : kernel_core_Ty_t) : toRustTy (fromRustTy t) = t.
Proof. induction t; simpl; congruence. Qed.

(* Aeneas gives recursive functions and loops a fuel argument. *)
Record converges {A} (f : nat -> result A) (x : A) : Prop := {
  eventually_ok : exists min, forall fuel, (min <= fuel)%nat -> f fuel = Ok x;
  sound_at_every_fuel : forall fuel, f fuel = Fail_ OutOfFuel \/ f fuel = Ok x
}.

Lemma converges_known {A} (f : nat -> result A) (x : A) : (forall n, f n = Ok x) -> converges f x.
Proof. intro H. constructor; [exists 0%nat |]; auto. Qed.

Lemma converges_const {A} (x : A) : converges (fun _ => Ok x) x.
Proof. apply converges_known. reflexivity. Qed.

Lemma converges_step {A} (f : nat -> result A) (x : A) :
  f O = Fail_ OutOfFuel -> converges (fun n => f (S n)) x -> converges f x.
Proof.
  intros Hzero [(min & H) Hsound]. constructor.
  - exists (S min). intros [|n] Hn; [lia|]. apply H. lia.
  - intros [|n]; [left; exact Hzero|exact (Hsound n)].
Qed.

Lemma converges_bind {A B} (f : nat -> result A) (g : nat -> A -> result B) (x : A) (y : B) :
  converges f x -> converges (fun n => g n x) y ->
  converges (fun n => bind (f n) (g n)) y.
Proof.
  intros [(m1 & H1) HS1] [(m2 & H2) HS2]. constructor.
  - exists (Nat.max m1 m2). intros n Hn. rewrite H1 by lia. apply H2. lia.
  - intro n. destruct (HS1 n) as [Hfail|Hok]; [rewrite Hfail; now left|rewrite Hok; apply HS2].
Qed.

Lemma rust_ty_clone (t : kernel_core_Ty_t) : converges (fun n => kernel_core_ty_clone n t) t.
Proof.
  induction t; (apply converges_step; [reflexivity|]); cbn [kernel_core_ty_clone]; try apply converges_const.
  - eapply converges_bind; [exact IHt|apply converges_const].
  - eapply converges_bind; [exact IHt1|].
    eapply converges_bind; [exact IHt2|apply converges_const].
Qed.

Lemma rust_ty_list_clone (ctx : kernel_core_TyList_t) :
  converges (fun n => kernel_core_ty_list_clone n ctx) ctx.
Proof.
  induction ctx; (apply converges_step; [reflexivity|]); cbn [kernel_core_ty_list_clone]; try apply converges_const.
  eapply converges_bind; [apply rust_ty_clone|].
  eapply converges_bind; [exact IHctx|apply converges_const].
Qed.

Lemma rust_ty_is_prop (t : kernel_core_Ty_t) :
  converges (fun n => kernel_core_ty_is_prop n t) (Ty_isProp (fromRustTy t)).
Proof. induction t; (apply converges_step; [reflexivity|]); cbn [kernel_core_ty_is_prop]; first [apply converges_const|exact IHt2]. Qed.

Lemma rust_ty_eq (a b : kernel_core_Ty_t) :
  converges (fun n => kernel_core_ty_eq n a b)
    (if ty_eq_dec (fromRustTy a) (fromRustTy b) then true else false).
Proof.
  revert b. induction a; intros b; destruct b; (apply converges_step; [reflexivity|]); cbn [kernel_core_ty_eq fromRustTy];
    try (apply converges_const).
  - specialize (IHa b). destruct (ty_eq_dec (fromRustTy a) (fromRustTy b));
      destruct (ty_eq_dec (TOpt (fromRustTy a)) (TOpt (fromRustTy b))); try congruence; exact IHa.
  - specialize (IHa1 b1). specialize (IHa2 b2).
    destruct (ty_eq_dec (fromRustTy a1) (fromRustTy b1)).
    + eapply converges_bind; [exact IHa1|].
      destruct (ty_eq_dec (fromRustTy a2) (fromRustTy b2));
        destruct (ty_eq_dec (TArr (fromRustTy a1) (fromRustTy a2))
          (TArr (fromRustTy b1) (fromRustTy b2))); try congruence; exact IHa2.
    + eapply converges_bind; [exact IHa1|].
      destruct (ty_eq_dec (TArr (fromRustTy a1) (fromRustTy a2))
        (TArr (fromRustTy b1) (fromRustTy b2))); [congruence|apply converges_const].
Qed.

Theorem rust_prop_elim_allowed (scrut result : bool) :
  kernel_core_prop_elim_allowed scrut result = Ok (negb scrut || result).
Proof. now destruct scrut. Qed.

Theorem rust_prop_elim_guard_sound (b : bool) :
  kernel_core_prop_elim_allowed true b = Ok true -> b = true.
Proof. cbn. congruence. Qed.

Lemma rust_ctx_get (ctx : kernel_core_TyList_t) (i : usize) :
  converges (fun n => kernel_core_ctx_get n ctx i)
    (option_map toRustTy (nth_error (fromRustCtx ctx) (usize_to_nat i))).
Proof.
  revert i. induction ctx as [|ty ctx IH]; intro i; (apply converges_step; [reflexivity|]); cbn [kernel_core_ctx_get fromRustCtx].
  - rewrite nth_error_nil. apply converges_const.
  - unfold scalar_eqb. change (to_Z 0%usize) with 0%Z.
    pose proof (usize_bounds i).
    destruct (to_Z i =? 0)%Z eqn:E.
    + apply Z.eqb_eq in E. unfold usize_to_nat. rewrite E. cbn.
      rewrite to_from_ty. eapply converges_bind; [apply rust_ty_clone|apply converges_const].
    + apply Z.eqb_neq in E.
      destruct (usize_sub_ok i 1%usize ltac:(change (1 <= to_Z i)%Z; lia)) as (j & Hj & Ej).
      change (to_Z j = to_Z i - 1)%Z in Ej.
      replace (usize_to_nat i) with (S (usize_to_nat j))
        by (unfold usize_to_nat; lia).
      eapply converges_bind; [apply converges_known; intro n; exact Hj|].
      apply IH.
Qed.

(* A recursive inference returns a type or finishes the branch with None. *)
Local Ltac infer_subterm IH ctx ty :=
  specialize (IH ctx);
  cbn [fromRustCtx] in IH; rewrite ?from_to_ty in IH;
  lazymatch type of IH with
  | converges _ (option_map toRustTy ?inferred) =>
      destruct inferred as [ty|]; cbn [option_map] in IH;
      (eapply converges_bind; [exact IH|]); try apply converges_const
  end.

Theorem rust_infer_type_refines (ctx : kernel_core_TyList_t) (t : kernel_core_Term_t) :
  converges (fun n => kernel_core_infer_type n ctx t)
    (option_map toRustTy (specInferType (fromRustCtx ctx) (fromRustTerm t))).
Proof.
  revert ctx.
  induction t as [i | z | b | a IHa b IHb | dom body IHbody | f IHf a IHa |
                  ann rhs IHrhs body IHbody | elem | v IHv |
                  s IHs n IHn c IHc | | s IHs b IHb];
    intro ctx; (apply converges_step; [reflexivity|]); cbn [fromRustTerm specInferType kernel_core_infer_type];
    try apply converges_const.
  - apply rust_ctx_get.
  - infer_subterm IHa ctx ta.
    destruct ta; try apply converges_const.
    infer_subterm IHb ctx tb.
    destruct tb; apply converges_const.
  - eapply converges_bind; [apply rust_ty_clone|].
    eapply converges_bind; [apply rust_ty_list_clone|].
    specialize (IHbody (Kernel_core_TyList_Cons dom ctx)). simpl in IHbody.
    destruct (specInferType (fromRustTy dom :: fromRustCtx ctx) (fromRustTerm body));
      (eapply converges_bind; [exact IHbody|]); simpl; try rewrite to_from_ty; apply converges_const.
  - infer_subterm IHf ctx tf.
    destruct tf as [| | |elem|dom cod]; try apply converges_const.
    infer_subterm IHa ctx ta.
    pose proof (rust_ty_eq (toRustTy ta) (toRustTy dom)) as Heq.
    rewrite !from_to_ty in Heq. destruct (ty_eq_dec ta dom).
    + eapply converges_bind; [exact Heq|].
      eapply converges_bind; [apply rust_ty_clone|apply converges_const].
    + eapply converges_bind; [exact Heq|apply converges_const].
  - infer_subterm IHrhs ctx tr.
    pose proof (rust_ty_eq (toRustTy tr) ann) as Heq.
    rewrite from_to_ty in Heq. destruct (ty_eq_dec tr (fromRustTy ann)).
    + eapply converges_bind; [exact Heq|].
      eapply converges_bind; [apply rust_ty_clone|].
      eapply converges_bind; [apply rust_ty_list_clone|].
      apply (IHbody (Kernel_core_TyList_Cons ann ctx)).
    + eapply converges_bind; [exact Heq|apply converges_const].
  - simpl. rewrite to_from_ty.
    eapply converges_bind; [apply rust_ty_clone|apply converges_const].
  - infer_subterm IHv ctx tv.
  - infer_subterm IHs ctx ts.
    destruct ts as [| | |elem|dom cod]; try apply converges_const.
    eapply converges_bind; [apply rust_ty_clone|].
    eapply converges_bind; [apply rust_ty_list_clone|].
    infer_subterm IHn ctx tn.
    infer_subterm IHc (Kernel_core_TyList_Cons (toRustTy elem) ctx) tc.
    pose proof (rust_ty_eq (toRustTy tn) (toRustTy tc)) as Heq.
    rewrite !from_to_ty in Heq. destruct (ty_eq_dec tn tc).
    + eapply converges_bind; [exact Heq|].
      eapply converges_bind; [apply rust_ty_clone|apply converges_const].
    + eapply converges_bind; [exact Heq|apply converges_const].
  - infer_subterm IHs ctx ts.
    destruct ts; try apply converges_const.
    infer_subterm IHb ctx tb.
    pose proof (rust_ty_is_prop (toRustTy tb)) as Hp. rewrite from_to_ty in Hp.
    destruct (Ty_isProp tb).
    + eapply converges_bind; [exact Hp|].
      eapply converges_bind; [apply converges_known; reflexivity|].
      eapply converges_bind; [apply rust_ty_clone|apply converges_const].
    + eapply converges_bind; [exact Hp|].
      eapply converges_bind; [apply converges_known; reflexivity|apply converges_const].
Qed.

Definition observes {A B} (f : nat -> result A) (convert : A -> B) (x : B) : Prop :=
  exists out, converges f out /\ convert out = x.

Lemma observes_const {A B} (out : A) (convert : A -> B) (x : B) :
  convert out = x -> observes (fun _ => Ok out) convert x.
Proof. intro H. exists out. split; [apply converges_const|exact H]. Qed.

Lemma observes_step {A B} (f : nat -> result A) (convert : A -> B) (x : B) :
  f O = Fail_ OutOfFuel -> observes (fun n => f (S n)) convert x ->
  observes f convert x.
Proof.
  intros Hzero (out & Hrun & E). exists out. split; [now apply converges_step|exact E].
Qed.

Lemma observes_bind {A B C} (f : nat -> result A) (g : nat -> A -> result B)
  (x : A) (convert : B -> C) (y : C) :
  converges f x -> observes (fun n => g n x) convert y ->
  observes (fun n => bind (f n) (g n)) convert y.
Proof.
  intros H (out & Hrun & E). exists out. split; [eapply converges_bind; eassumption|exact E].
Qed.

Local Ltac erase_recurse IH ctx :=
  let out := fresh "out" in let Hrun := fresh "Hrun" in let E := fresh "E" in
  destruct (IH ctx) as (out & Hrun & E);
  eapply observes_bind; [exact Hrun|].

Theorem rust_erase_term_refines (ctx : kernel_core_TyList_t) (t : kernel_core_Term_t) :
  observes (fun n => kernel_core_erase_term n ctx t) fromRustML
    (specEraseTerm (fromRustCtx ctx) (fromRustTerm t)).
Proof.
  revert ctx.
  induction t as [i | z | b | a IHa b IHb | dom body IHbody | f IHf a IHa |
                  ann rhs IHrhs body IHbody | elem | v IHv |
                  s IHs n IHn c IHc | | s IHs b IHb]; intro ctx;
    match goal with
    | |- observes (fun n => kernel_core_erase_term n ?ctx ?t) _ _ =>
        pose proof (rust_infer_type_refines ctx t) as Hinfer;
        cbn [fromRustTerm] in Hinfer;
        (apply observes_step; [reflexivity|]);
        cbn [fromRustTerm specEraseTerm kernel_core_erase_term];
        let term := eval cbn [fromRustTerm] in (fromRustTerm t) in
        destruct (specInferType (fromRustCtx ctx) term) as [ty|];
        (eapply observes_bind; [exact Hinfer|]); try (apply observes_const; reflexivity)
    end;
    pose proof (rust_ty_is_prop (toRustTy ty)) as Hp; rewrite from_to_ty in Hp;
    destruct (Ty_isProp ty); (eapply observes_bind; [exact Hp|]);
    try (apply observes_const; reflexivity).
  - erase_recurse IHa ctx. erase_recurse IHb ctx.
    apply observes_const. cbn [fromRustML]. congruence.
  - eapply observes_bind; [apply rust_ty_clone|].
    eapply observes_bind; [apply rust_ty_list_clone|].
    erase_recurse IHbody (Kernel_core_TyList_Cons dom ctx).
    apply observes_const. cbn [fromRustML fromRustCtx] in *. congruence.
  - erase_recurse IHf ctx. erase_recurse IHa ctx.
    apply observes_const. cbn [fromRustML]. congruence.
  - eapply observes_bind; [apply rust_ty_clone|].
    eapply observes_bind; [apply rust_ty_list_clone|].
    erase_recurse IHrhs ctx. erase_recurse IHbody (Kernel_core_TyList_Cons ann ctx).
    apply observes_const. cbn [fromRustML fromRustCtx] in *. congruence.
  - erase_recurse IHv ctx.
    apply observes_const. cbn [fromRustML]. congruence.
  - pose proof (rust_infer_type_refines ctx s) as Hs.
    destruct (specInferType (fromRustCtx ctx) (fromRustTerm s)) as [ty_s|];
      (eapply observes_bind; [exact Hs|]); try (apply observes_const; reflexivity).
    destruct ty_s as [| | |elem|dom cod]; try (apply observes_const; reflexivity).
    eapply observes_bind; [apply rust_ty_clone|].
    eapply observes_bind; [apply rust_ty_list_clone|].
    erase_recurse IHs ctx. erase_recurse IHn ctx. erase_recurse IHc (Kernel_core_TyList_Cons (toRustTy elem) ctx).
    apply observes_const. cbn [fromRustML fromRustCtx] in *. rewrite from_to_ty in *. congruence.
Qed.

Theorem rust_infer_type_sound (ctx : kernel_core_TyList_t) (t : kernel_core_Term_t)
  (ty : kernel_core_Ty_t) (fuel : nat) :
  kernel_core_infer_type fuel ctx t = Ok (Some ty) ->
  HasType (fromRustCtx ctx) (fromRustTerm t) (fromRustTy ty).
Proof.
  intro Hrun. destruct (rust_infer_type_refines ctx t) as [_ Hsound].
  specialize (Hsound fuel). rewrite Hrun in Hsound. destruct Hsound as [Hbad|Hgood]; [discriminate|].
  apply specInferType_sound.
  destruct (specInferType (fromRustCtx ctx) (fromRustTerm t)) as [spec_ty|]; inversion Hgood; subst.
  now rewrite from_to_ty.
Qed.

Theorem rust_infer_type_complete (ctx : kernel_core_TyList_t) (t : kernel_core_Term_t) (ty : Ty) :
  HasType (fromRustCtx ctx) (fromRustTerm t) ty ->
  converges (fun n => kernel_core_infer_type n ctx t) (Some (toRustTy ty)).
Proof.
  intro Htype. pose proof (rust_infer_type_refines ctx t) as Hrun.
  now rewrite (specInferType_complete Htype) in Hrun.
Qed.

Theorem rust_erase_prop (ctx : kernel_core_TyList_t) (t : kernel_core_Term_t) (ty : Ty) :
  HasType (fromRustCtx ctx) (fromRustTerm t) ty ->
  Ty_isProp ty = true ->
  observes (fun n => kernel_core_erase_term n ctx t) fromRustML MLErased.
Proof.
  intros Htype Hprop.
  pose proof (rust_erase_term_refines ctx t) as Hrun.
  now rewrite (specEraseTerm_prop Htype Hprop) in Hrun.
Qed.

Theorem rust_erase_simulation (t t' : kernel_core_Term_t) (ty : Ty) :
  HasType [] (fromRustTerm t) ty ->
  StepStar (fromRustTerm t) (fromRustTerm t') ->
  exists m m',
    converges (fun n => kernel_core_erase_term n Kernel_core_TyList_Nil t) m /\
    converges (fun n => kernel_core_erase_term n Kernel_core_TyList_Nil t') m' /\
    MLStepStar (fromRustML m) (fromRustML m').
Proof.
  intros Htype Hstep.
  destruct (rust_erase_term_refines Kernel_core_TyList_Nil t) as (m & Hm & E).
  destruct (rust_erase_term_refines Kernel_core_TyList_Nil t') as (m' & Hm' & E').
  exists m, m'. split; [exact Hm|]. split; [exact Hm'|].
  rewrite E, E'. exact (specEraseTerm_simulation Htype Hstep).
Qed.

Theorem rust_erase_preserves_int (t : kernel_core_Term_t) (z : Z) :
  HasType [] (fromRustTerm t) TInt ->
  StepStar (fromRustTerm t) (LitInt z) ->
  exists m, converges (fun n => kernel_core_erase_term n Kernel_core_TyList_Nil t) m /\
    MLStepStar (fromRustML m) (MLLitInt z).
Proof.
  intros Htype Hstep.
  destruct (rust_erase_term_refines Kernel_core_TyList_Nil t) as (m & Hm & E).
  exists m. split; [exact Hm|]. rewrite E. exact (specEraseTerm_simulation Htype Hstep).
Qed.

Theorem rust_erase_preserves_bool (t : kernel_core_Term_t) (b : bool) :
  HasType [] (fromRustTerm t) TBool ->
  StepStar (fromRustTerm t) (LitBool b) ->
  exists m, converges (fun n => kernel_core_erase_term n Kernel_core_TyList_Nil t) m /\
    MLStepStar (fromRustML m) (MLLitBool b).
Proof.
  intros Htype Hstep.
  destruct (rust_erase_term_refines Kernel_core_TyList_Nil t) as (m & Hm & E).
  exists m. split; [exact Hm|]. rewrite E. exact (specEraseTerm_simulation Htype Hstep).
Qed.
