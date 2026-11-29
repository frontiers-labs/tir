From Stdlib Require Import List ZArith.
Require Import KernelSpec.
Import ListNotations.
Set Implicit Arguments.

Definition Ren := nat -> nat.
Definition Sub := nat -> Term.

Definition liftRen (r : Ren) : Ren :=
  fun i => match i with 0 => 0 | S j => S (r j) end.

Fixpoint rename (r : Ren) (t : Term) : Term :=
  match t with
  | Var i => Var (r i)
  | LitInt n => LitInt n
  | LitBool b => LitBool b
  | Add a b => Add (rename r a) (rename r b)
  | Lam A b => Lam A (rename (liftRen r) b)
  | App f a => App (rename r f) (rename r a)
  | LetE A a b => LetE A (rename r a) (rename (liftRen r) b)
  | NoneE A => NoneE A
  | SomeE v => SomeE (rename r v)
  | MatchOpt s n c => MatchOpt (rename r s) (rename r n) (rename (liftRen r) c)
  | MkProof => MkProof
  | MatchProof s b => MatchProof (rename r s) (rename r b)
  end.

Definition liftSub (s : Sub) : Sub :=
  fun i => match i with 0 => Var 0 | S j => rename S (s j) end.

Fixpoint substTerm (s : Sub) (t : Term) : Term :=
  match t with
  | Var i => s i
  | LitInt n => LitInt n
  | LitBool b => LitBool b
  | Add a b => Add (substTerm s a) (substTerm s b)
  | Lam A b => Lam A (substTerm (liftSub s) b)
  | App f a => App (substTerm s f) (substTerm s a)
  | LetE A a b => LetE A (substTerm s a) (substTerm (liftSub s) b)
  | NoneE A => NoneE A
  | SomeE v => SomeE (substTerm s v)
  | MatchOpt t n c => MatchOpt (substTerm s t) (substTerm s n) (substTerm (liftSub s) c)
  | MkProof => MkProof
  | MatchProof t b => MatchProof (substTerm s t) (substTerm s b)
  end.

Definition subst0 (a : Term) : Sub :=
  fun i => match i with 0 => a | S j => Var j end.

Definition instantiate (b a : Term) := substTerm (subst0 a) b.

Inductive IsValue : Term -> Prop :=
| VInt n : IsValue (LitInt n)
| VBool b : IsValue (LitBool b)
| VLam A b : IsValue (Lam A b)
| VNone A : IsValue (NoneE A)
| VSome v : IsValue v -> IsValue (SomeE v)
| VProof : IsValue MkProof.

Inductive Step : Term -> Term -> Prop :=
| StepAddL a a' b : Step a a' -> Step (Add a b) (Add a' b)
| StepAddR n b b' : Step b b' -> Step (Add (LitInt n) b) (Add (LitInt n) b')
| StepAddBeta n m : Step (Add (LitInt n) (LitInt m)) (LitInt (n + m))
| StepAppL f f' a : Step f f' -> Step (App f a) (App f' a)
| StepAppR f a a' : IsValue f -> Step a a' -> Step (App f a) (App f a')
| StepAppBeta A b v : IsValue v -> Step (App (Lam A b) v) (instantiate b v)
| StepLetRhs A r r' b : Step r r' -> Step (LetE A r b) (LetE A r' b)
| StepLetBeta A v b : IsValue v -> Step (LetE A v b) (instantiate b v)
| StepSome v v' : Step v v' -> Step (SomeE v) (SomeE v')
| StepMatchOpt s s' n c : Step s s' -> Step (MatchOpt s n c) (MatchOpt s' n c)
| StepMatchNone A n c : Step (MatchOpt (NoneE A) n c) n
| StepMatchSome v n c : IsValue v -> Step (MatchOpt (SomeE v) n c) (instantiate c v)
| StepMatchProof s s' b : Step s s' -> Step (MatchProof s b) (MatchProof s' b)
| StepProofBeta b : Step (MatchProof MkProof b) b.

Inductive StepStar : Term -> Term -> Prop :=
| StarRefl t : StepStar t t
| StarStep a b c : Step a b -> StepStar b c -> StepStar a c.

Lemma step_star_trans a b c : StepStar a b -> StepStar b c -> StepStar a c.
Proof. intros H; induction H; eauto using StepStar. Qed.

Definition RenTyped (Γ Δ : Ctx) (r : Ren) :=
  forall i T, nth_error Γ i = Some T -> nth_error Δ (r i) = Some T.

Lemma liftRen_typed Γ Δ r A :
  RenTyped Γ Δ r -> RenTyped (A :: Γ) (A :: Δ) (liftRen r).
Proof. intros H [|i] T E; simpl in *; auto. Qed.

Lemma rename_typing Γ Δ t T r :
  HasType Γ t T -> RenTyped Γ Δ r -> HasType Δ (rename r t) T.
Proof.
  intro H; revert Δ r; induction H; intros Δ r Hr; simpl;
    eauto using HasType, liftRen_typed.
  eapply HTMatchOpt with (A := A); eauto using liftRen_typed.
Qed.

Lemma weakening Γ t T A : HasType Γ t T -> HasType (A :: Γ) (rename S t) T.
Proof. intro H; eapply rename_typing; [exact H | now intros i B E]. Qed.

Definition SubTyped (Γ Δ : Ctx) (s : Sub) :=
  forall i T, nth_error Γ i = Some T -> HasType Δ (s i) T.

Lemma liftSub_typed Γ Δ s A :
  SubTyped Γ Δ s -> SubTyped (A :: Γ) (A :: Δ) (liftSub s).
Proof. intros H [|i] T E; simpl in *; eauto using HasType, weakening. Qed.

Lemma subst_typing Γ Δ t T s :
  HasType Γ t T -> SubTyped Γ Δ s -> HasType Δ (substTerm s t) T.
Proof.
  intro H; revert Δ s; induction H; intros Δ sigma Hs; simpl;
    eauto using HasType, liftSub_typed.
  eapply HTMatchOpt with (A := A); eauto using liftSub_typed.
Qed.

Lemma instantiate_typing Γ body arg A B :
  HasType (A :: Γ) body B -> HasType Γ arg A -> HasType Γ (instantiate body arg) B.
Proof.
  intros Hb Ha; eapply subst_typing; [exact Hb |].
  intros [|i] T E; simpl in *.
  - now injection E as <-.
  - now constructor.
Qed.

Theorem preservation t t' T :
  HasType [] t T -> Step t t' -> HasType [] t' T.
Proof.
  intros Ht Hs; revert T Ht.
  induction Hs; intros T Ht; inversion Ht; subst;
    eauto using HasType, instantiate_typing.
  all: match goal with
  | H : HasType _ (Lam _ _) _ |- _ => inversion H; subst
  | H : HasType _ (SomeE _) _ |- _ => inversion H; subst
  end; eauto using instantiate_typing.
Qed.

Lemma canonical_int v : IsValue v -> HasType [] v TInt -> exists n, v = LitInt n.
Proof. intros HV HT; inversion HV; subst; inversion HT; eauto. Qed.

Lemma canonical_arr v A B :
  IsValue v -> HasType [] v (TArr A B) -> exists b, v = Lam A b.
Proof. intros HV HT; inversion HV; subst; inversion HT; subst; eauto. Qed.

Lemma canonical_opt v A : IsValue v -> HasType [] v (TOpt A) ->
  v = NoneE A \/ exists w, IsValue w /\ v = SomeE w.
Proof. intros HV HT; inversion HV; subst; inversion HT; subst; eauto. Qed.

Lemma canonical_proof v : IsValue v -> HasType [] v TProof -> v = MkProof.
Proof. intros HV HT; inversion HV; subst; inversion HT; reflexivity. Qed.

Theorem progress t T : HasType [] t T -> IsValue t \/ exists t', Step t t'.
Proof.
  intro H; remember [] as Γ eqn:E in H.
  induction H; subst; try solve [left; constructor]; try discriminate.
  - destruct i; discriminate.
  - destruct (IHHasType1 eq_refl) as [Va | [a' Ha']]; [|right; eauto using Step].
    destruct (canonical_int Va H) as [n ->].
    destruct (IHHasType2 eq_refl) as [Vb | [b' Hb']]; [|right; eauto using Step].
    destruct (canonical_int Vb H0) as [m ->].
    right; eauto using Step.
  - destruct (IHHasType1 eq_refl) as [Vf | [f' Hf']]; [|right; eauto using Step].
    destruct (canonical_arr Vf H) as [body ->].
    destruct (IHHasType2 eq_refl) as [Va | [a' Ha']]; right; eauto using Step.
  - destruct (IHHasType1 eq_refl) as [Vr | [r' Hr']]; right; eauto using Step.
  - destruct (IHHasType eq_refl) as [Vv | [v' Hv']];
      eauto using IsValue, Step.
  - destruct (IHHasType1 eq_refl) as [Vs | [s' Hs']]; [|right; eauto using Step].
    destruct (canonical_opt Vs H) as [-> | [w [Vw ->]]]; right; eauto using Step.
  - destruct (IHHasType1 eq_refl) as [Vs | [s' Hs']]; [|right; eauto using Step].
    rewrite (canonical_proof Vs H); right; eauto using Step.
Qed.

Theorem type_soundness t t' T : HasType [] t T -> StepStar t t' ->
  HasType [] t' T /\ (IsValue t' \/ exists t'', Step t' t'').
Proof.
  intros HT HS; revert HT.
  induction HS; eauto using preservation, progress.
Qed.

Theorem prop_elim_into_type_impossible s b T :
  Ty_isProp T = false -> ~ HasType [] (MatchProof s b) T.
Proof. intros E H; inversion H; subst; congruence. Qed.

Theorem specEraseTerm_prop Γ t T :
  HasType Γ t T -> Ty_isProp T = true -> specEraseTerm Γ t = MLErased.
Proof.
  intros H HP; pose proof (specInferType_complete H) as E.
  destruct t; cbn [specEraseTerm]; rewrite E, HP; reflexivity.
Qed.

Fixpoint mlRename (r : Ren) (t : MLExpr) : MLExpr :=
  match t with
  | MLVar i => MLVar (r i)
  | MLLitInt n => MLLitInt n
  | MLLitBool b => MLLitBool b
  | MLAdd a b => MLAdd (mlRename r a) (mlRename r b)
  | MLLam b => MLLam (mlRename (liftRen r) b)
  | MLApp f a => MLApp (mlRename r f) (mlRename r a)
  | MLLetE a b => MLLetE (mlRename r a) (mlRename (liftRen r) b)
  | MLNone => MLNone
  | MLSome v => MLSome (mlRename r v)
  | MLMatchOpt s n c => MLMatchOpt (mlRename r s) (mlRename r n) (mlRename (liftRen r) c)
  | MLErased => MLErased
  end.

Definition MLSub := nat -> MLExpr.

Definition mlLiftSub (s : MLSub) : MLSub :=
  fun i => match i with 0 => MLVar 0 | S j => mlRename S (s j) end.

Fixpoint mlSubst (s : MLSub) (t : MLExpr) : MLExpr :=
  match t with
  | MLVar i => s i
  | MLLitInt n => MLLitInt n
  | MLLitBool b => MLLitBool b
  | MLAdd a b => MLAdd (mlSubst s a) (mlSubst s b)
  | MLLam b => MLLam (mlSubst (mlLiftSub s) b)
  | MLApp f a => MLApp (mlSubst s f) (mlSubst s a)
  | MLLetE a b => MLLetE (mlSubst s a) (mlSubst (mlLiftSub s) b)
  | MLNone => MLNone
  | MLSome v => MLSome (mlSubst s v)
  | MLMatchOpt t n c => MLMatchOpt (mlSubst s t) (mlSubst s n) (mlSubst (mlLiftSub s) c)
  | MLErased => MLErased
  end.

Definition mlSubst0 (a : MLExpr) : MLSub :=
  fun i => match i with 0 => a | S j => MLVar j end.

Definition mlInstantiate (b a : MLExpr) := mlSubst (mlSubst0 a) b.

Definition eraseHead (Γ : Ctx) (t : Term) : MLExpr :=
  match t with
  | Var i => MLVar i
  | LitInt n => MLLitInt n
  | LitBool b => MLLitBool b
  | Add a b => MLAdd (specEraseTerm Γ a) (specEraseTerm Γ b)
  | Lam dom body => MLLam (specEraseTerm (dom :: Γ) body)
  | App f a => MLApp (specEraseTerm Γ f) (specEraseTerm Γ a)
  | LetE ty rhs body => MLLetE (specEraseTerm Γ rhs) (specEraseTerm (ty :: Γ) body)
  | NoneE _ => MLNone
  | SomeE v => MLSome (specEraseTerm Γ v)
  | MatchOpt s n c =>
      match specInferType Γ s with
      | Some (TOpt elem) =>
          MLMatchOpt (specEraseTerm Γ s) (specEraseTerm Γ n) (specEraseTerm (elem :: Γ) c)
      | _ => MLErased
      end
  | MkProof | MatchProof _ _ => MLErased
  end.

Lemma erase_typed Γ t T : HasType Γ t T ->
  specEraseTerm Γ t = if Ty_isProp T then MLErased else eraseHead Γ t.
Proof.
  intro H; pose proof (specInferType_complete H) as E.
  destruct t; cbn [specEraseTerm eraseHead]; now rewrite E.
Qed.

Lemma erase_rename Γ Δ t T r : HasType Γ t T -> RenTyped Γ Δ r ->
  specEraseTerm Δ (rename r t) = mlRename r (specEraseTerm Γ t).
Proof.
  intro H; revert Δ r.
  induction H; intros Δ r Hr; cbn [rename]; try reflexivity.
  - rewrite (erase_typed (@HTVar _ _ _ H)).
    rewrite (erase_typed (@HTVar _ _ _ (Hr _ _ H))).
    now destruct (Ty_isProp T).
  - rewrite (erase_typed (HTAdd H H0)), (erase_typed (HTAdd (rename_typing H Hr) (rename_typing H0 Hr))).
    cbn [eraseHead Ty_isProp mlRename]; now rewrite (IHHasType1 Δ r Hr), (IHHasType2 Δ r Hr).
  - pose proof (liftRen_typed A Hr) as Hr'.
    rewrite (erase_typed (HTLam H)), (erase_typed (HTLam (rename_typing H Hr'))).
    cbn [Ty_isProp].
    destruct (Ty_isProp B); [reflexivity|].
    cbn [eraseHead mlRename]; now rewrite (IHHasType _ _ Hr').
  - rewrite (erase_typed (HTApp H H0)), (erase_typed (HTApp (rename_typing H Hr) (rename_typing H0 Hr))).
    destruct (Ty_isProp B); [reflexivity|].
    cbn [eraseHead mlRename]; now rewrite (IHHasType1 _ _ Hr), (IHHasType2 _ _ Hr).
  - pose proof (liftRen_typed A Hr) as Hr'.
    rewrite (erase_typed (HTLet H H0)), (erase_typed (HTLet (rename_typing H Hr) (rename_typing H0 Hr'))).
    destruct (Ty_isProp B); [reflexivity|].
    cbn [eraseHead mlRename]; now rewrite (IHHasType1 _ _ Hr), (IHHasType2 _ _ Hr').
  - rewrite (erase_typed (HTSome H)), (erase_typed (HTSome (rename_typing H Hr))).
    cbn [eraseHead Ty_isProp mlRename]; now rewrite (IHHasType _ _ Hr).
  - pose proof (liftRen_typed A Hr) as Hr'.
    rewrite (erase_typed (HTMatchOpt H H0 H1)).
    rewrite (erase_typed (HTMatchOpt (rename_typing H Hr) (rename_typing H0 Hr) (rename_typing H1 Hr'))).
    destruct (Ty_isProp B); [reflexivity|].
    cbn [eraseHead].
    rewrite (specInferType_complete H), (specInferType_complete (rename_typing H Hr)).
    cbn [mlRename]; now rewrite (IHHasType1 _ _ Hr), (IHHasType2 _ _ Hr), (IHHasType3 _ _ Hr').
  - rewrite (specEraseTerm_prop (HTMatchProof H H0 H1) H1).
    pose proof (specEraseTerm_prop (rename_typing (HTMatchProof H H0 H1) Hr) H1) as E.
    exact E.
Qed.

Definition SubErased (Γ Δ : Ctx) (s : Sub) (rho : MLSub) :=
  forall i T, nth_error Γ i = Some T -> Ty_isProp T = false -> specEraseTerm Δ (s i) = rho i.

Lemma liftSub_erased Γ Δ s rho A : SubTyped Γ Δ s -> SubErased Γ Δ s rho ->
  SubErased (A :: Γ) (A :: Δ) (liftSub s) (mlLiftSub rho).
Proof.
  intros HT HE [|i] T E HP.
  - cbn [liftSub mlLiftSub]; rewrite (erase_typed (@HTVar (A :: Δ) 0 T E)), HP; reflexivity.
  - change (specEraseTerm (A :: Δ) (rename S (s i)) = mlRename S (rho i)).
    assert (HR : RenTyped Δ (A :: Δ) S) by now intros j B H.
    now rewrite (erase_rename (HT _ _ E) HR), (HE _ _ E HP).
Qed.

Lemma erase_subst Γ Δ t T s rho : HasType Γ t T ->
  SubTyped Γ Δ s -> SubErased Γ Δ s rho ->
  specEraseTerm Δ (substTerm s t) = mlSubst rho (specEraseTerm Γ t).
Proof.
  intro H; revert Δ s rho.
  induction H; intros Δ sigma rho HT HE; cbn [substTerm]; try reflexivity.
  - rewrite (erase_typed (@HTVar _ _ _ H)).
    destruct (Ty_isProp T) eqn:HP.
    + now rewrite (specEraseTerm_prop (HT _ _ H) HP).
    + exact (HE _ _ H HP).
  - rewrite (erase_typed (HTAdd H H0)), (erase_typed (HTAdd (subst_typing H HT) (subst_typing H0 HT))).
    cbn [eraseHead Ty_isProp mlSubst]; now rewrite (IHHasType1 _ _ _ HT HE), (IHHasType2 _ _ _ HT HE).
  - pose proof (liftSub_typed A HT) as HT'.
    pose proof (liftSub_erased A HT HE) as HE'.
    rewrite (erase_typed (HTLam H)), (erase_typed (HTLam (subst_typing H HT'))).
    cbn [Ty_isProp]; destruct (Ty_isProp B); [reflexivity|].
    cbn [eraseHead mlSubst]; now rewrite (IHHasType _ _ _ HT' HE').
  - rewrite (erase_typed (HTApp H H0)), (erase_typed (HTApp (subst_typing H HT) (subst_typing H0 HT))).
    destruct (Ty_isProp B); [reflexivity|].
    cbn [eraseHead mlSubst]; now rewrite (IHHasType1 _ _ _ HT HE), (IHHasType2 _ _ _ HT HE).
  - pose proof (liftSub_typed A HT) as HT'.
    pose proof (liftSub_erased A HT HE) as HE'.
    rewrite (erase_typed (HTLet H H0)), (erase_typed (HTLet (subst_typing H HT) (subst_typing H0 HT'))).
    destruct (Ty_isProp B); [reflexivity|].
    cbn [eraseHead mlSubst]; now rewrite (IHHasType1 _ _ _ HT HE), (IHHasType2 _ _ _ HT' HE').
  - rewrite (erase_typed (HTSome H)), (erase_typed (HTSome (subst_typing H HT))).
    cbn [eraseHead Ty_isProp mlSubst]; now rewrite (IHHasType _ _ _ HT HE).
  - pose proof (liftSub_typed A HT) as HT'.
    pose proof (liftSub_erased A HT HE) as HE'.
    rewrite (erase_typed (HTMatchOpt H H0 H1)).
    rewrite (erase_typed (HTMatchOpt (subst_typing H HT) (subst_typing H0 HT) (subst_typing H1 HT'))).
    destruct (Ty_isProp B); [reflexivity|].
    cbn [eraseHead].
    rewrite (specInferType_complete H), (specInferType_complete (subst_typing H HT)).
    cbn [mlSubst]; now rewrite (IHHasType1 _ _ _ HT HE), (IHHasType2 _ _ _ HT HE), (IHHasType3 _ _ _ HT' HE').
  - rewrite (specEraseTerm_prop (HTMatchProof H H0 H1) H1).
    pose proof (specEraseTerm_prop (subst_typing (HTMatchProof H H0 H1) HT) H1) as E.
    exact E.
Qed.

Lemma erase_instantiate Γ b a A B : HasType (A :: Γ) b B -> HasType Γ a A ->
  specEraseTerm Γ (instantiate b a) =
  mlInstantiate (specEraseTerm (A :: Γ) b) (specEraseTerm Γ a).
Proof.
  intros HB HA; apply (erase_subst HB).
  - intros [|i] T E; simpl in *; [now injection E as <- | now constructor].
  - intros [|i] T E HP; [reflexivity|].
    cbn [subst0 mlSubst0].
    now rewrite (erase_typed (@HTVar Γ i T E)), HP.
Qed.

Inductive MLValue : MLExpr -> Prop :=
| MLVInt n : MLValue (MLLitInt n)
| MLVBool b : MLValue (MLLitBool b)
| MLVLam b : MLValue (MLLam b)
| MLVNone : MLValue MLNone
| MLVSome v : MLValue v -> MLValue (MLSome v)
| MLVErased : MLValue MLErased.

Inductive MLStep : MLExpr -> MLExpr -> Prop :=
| MLStepAddL a a' b : MLStep a a' -> MLStep (MLAdd a b) (MLAdd a' b)
| MLStepAddR n b b' : MLStep b b' -> MLStep (MLAdd (MLLitInt n) b) (MLAdd (MLLitInt n) b')
| MLStepAddBeta n m : MLStep (MLAdd (MLLitInt n) (MLLitInt m)) (MLLitInt (n + m))
| MLStepAppL f f' a : MLStep f f' -> MLStep (MLApp f a) (MLApp f' a)
| MLStepAppR f a a' : MLValue f -> MLStep a a' -> MLStep (MLApp f a) (MLApp f a')
| MLStepAppBeta b v : MLValue v -> MLStep (MLApp (MLLam b) v) (mlInstantiate b v)
| MLStepLetRhs r r' b : MLStep r r' -> MLStep (MLLetE r b) (MLLetE r' b)
| MLStepLetBeta v b : MLValue v -> MLStep (MLLetE v b) (mlInstantiate b v)
| MLStepSome v v' : MLStep v v' -> MLStep (MLSome v) (MLSome v')
| MLStepMatchOpt s s' n c : MLStep s s' -> MLStep (MLMatchOpt s n c) (MLMatchOpt s' n c)
| MLStepMatchNone n c : MLStep (MLMatchOpt MLNone n c) n
| MLStepMatchSome v n c : MLValue v -> MLStep (MLMatchOpt (MLSome v) n c) (mlInstantiate c v).

Inductive MLStepStar : MLExpr -> MLExpr -> Prop :=
| MLStarRefl t : MLStepStar t t
| MLStarStep a b c : MLStep a b -> MLStepStar b c -> MLStepStar a c.

Lemma mlStar_single a b : MLStep a b -> MLStepStar a b.
Proof. eauto using MLStepStar. Qed.

Lemma mlStar_trans a b c : MLStepStar a b -> MLStepStar b c -> MLStepStar a c.
Proof. intro H; induction H; eauto using MLStepStar. Qed.

Lemma mlStar_context (f : MLExpr -> MLExpr) a b :
  (forall x y, MLStep x y -> MLStep (f x) (f y)) ->
  MLStepStar a b -> MLStepStar (f a) (f b).
Proof. intros Hf H; induction H; eauto using MLStepStar. Qed.

Lemma erase_match Γ s n c A B :
  HasType Γ s (TOpt A) -> HasType Γ n B -> HasType (A :: Γ) c B ->
  Ty_isProp B = false ->
  specEraseTerm Γ (MatchOpt s n c) =
  MLMatchOpt (specEraseTerm Γ s) (specEraseTerm Γ n) (specEraseTerm (A :: Γ) c).
Proof.
  intros HS HN HC HP.
  rewrite (erase_typed (HTMatchOpt HS HN HC)), HP.
  cbn [eraseHead]; now rewrite (specInferType_complete HS).
Qed.

Lemma erase_value v T : IsValue v -> HasType [] v T -> MLValue (specEraseTerm [] v).
Proof.
  intros HV; revert T; induction HV; intros T HT; inversion HT; subst;
    try solve [cbn; constructor].
  - rewrite (erase_typed HT); cbn [Ty_isProp eraseHead].
    destruct (Ty_isProp B); constructor.
  - rewrite (erase_typed HT); cbn [Ty_isProp eraseHead].
    constructor; eauto.
Qed.

Lemma erased_step t t' T : HasType [] t T -> Step t t' ->
  MLStepStar (specEraseTerm [] t) (specEraseTerm [] t').
Proof.
  intros HT HS; revert T HT.
  induction HS; intros T HT; pose proof (preservation HT ltac:(eauto using Step)) as HT';
    destruct (Ty_isProp T) eqn:HP;
    try solve [rewrite (specEraseTerm_prop HT HP), (specEraseTerm_prop HT' HP); constructor];
    inversion HT; subst; try congruence.
  - rewrite (erase_typed HT), (erase_typed HT'); cbn [Ty_isProp eraseHead].
    eapply (mlStar_context (fun e => MLAdd e _)); eauto using MLStep.
  - rewrite (erase_typed HT), (erase_typed HT'); cbn [Ty_isProp eraseHead].
    eapply (mlStar_context (MLAdd (MLLitInt n))); eauto using MLStep.
  - rewrite (erase_typed HT); cbn [Ty_isProp eraseHead specEraseTerm specInferType].
    apply mlStar_single; constructor.
  - rewrite (erase_typed HT), (erase_typed HT'), HP; cbn [eraseHead].
    eapply (mlStar_context (fun e => MLApp e _)); eauto using MLStep.
  - rewrite (erase_typed HT), (erase_typed HT'), HP; cbn [eraseHead].
    eapply (mlStar_context (MLApp (specEraseTerm [] f))); eauto using MLStep, erase_value.
  - match goal with H : HasType _ (Lam _ _) _ |- _ => inversion H; subst end.
    rewrite (erase_typed HT), HP; cbn [eraseHead].
    match goal with H : HasType _ (Lam _ _) _ |- _ => rewrite (erase_typed H) end.
    cbn [Ty_isProp]; rewrite HP; cbn [eraseHead].
    erewrite erase_instantiate by eassumption.
    apply mlStar_single; apply MLStepAppBeta; eauto using erase_value.
  - rewrite (erase_typed HT), (erase_typed HT'), HP; cbn [eraseHead].
    eapply (mlStar_context (fun e => MLLetE e _)); eauto using MLStep.
  - rewrite (erase_typed HT), HP; cbn [eraseHead].
    erewrite erase_instantiate by eassumption.
    apply mlStar_single; apply MLStepLetBeta; eauto using erase_value.
  - rewrite (erase_typed HT), (erase_typed HT'); cbn [Ty_isProp eraseHead].
    eapply (mlStar_context MLSome); eauto using MLStep.
  - erewrite !erase_match by eauto using preservation.
    eapply (mlStar_context (fun e => MLMatchOpt e _ _)); eauto using MLStep.
  - erewrite erase_match by eassumption.
    apply mlStar_single; constructor.
  - match goal with H : HasType _ (SomeE _) _ |- _ => inversion H; subst end.
    erewrite erase_match by eassumption.
    match goal with H : HasType _ (SomeE _) _ |- _ => rewrite (erase_typed H) end.
    cbn [Ty_isProp eraseHead]; erewrite erase_instantiate by eassumption.
    apply mlStar_single; apply MLStepMatchSome; eauto using erase_value.
Qed.

Theorem specEraseTerm_simulation t t' T : HasType [] t T -> StepStar t t' ->
  MLStepStar (specEraseTerm [] t) (specEraseTerm [] t').
Proof.
  intros HT HS; revert HT; induction HS; intros HT.
  - constructor.
  - eapply mlStar_trans; eauto using erased_step, preservation.
Qed.

Print Assumptions preservation.
Print Assumptions progress.
Print Assumptions specEraseTerm_simulation.

Record KernelImpl := {
  propElimAllowed : bool -> bool -> bool;
  inferType : Ctx -> Term -> option Ty;
  eraseTerm : Ctx -> Term -> MLExpr
}.

Record KernelConformance (k : KernelImpl) : Prop := {
  guard_sound : forall b, propElimAllowed k true b = true -> b = true;
  infer_sound : forall Γ t T, inferType k Γ t = Some T -> HasType Γ t T;
  infer_complete : forall Γ t T, HasType Γ t T -> inferType k Γ t = Some T;
  erase_prop : forall Γ t T, HasType Γ t T -> Ty_isProp T = true -> eraseTerm k Γ t = MLErased;
  erase_simulation : forall t t' T, HasType [] t T -> StepStar t t' ->
    MLStepStar (eraseTerm k [] t) (eraseTerm k [] t');
  erase_preserves_int : forall t n, HasType [] t TInt -> StepStar t (LitInt n) ->
    MLStepStar (eraseTerm k [] t) (MLLitInt n);
  erase_preserves_bool : forall t b, HasType [] t TBool -> StepStar t (LitBool b) ->
    MLStepStar (eraseTerm k [] t) (MLLitBool b)
}.

Theorem kernel_conformance_of_refines k :
  (forall s r, propElimAllowed k s r = if s then r else true) ->
  (forall Γ t, inferType k Γ t = specInferType Γ t) ->
  (forall Γ t, eraseTerm k Γ t = specEraseTerm Γ t) ->
  KernelConformance k.
Proof.
  intros Hguard Hinfer Herase; constructor; intros.
  - now rewrite Hguard in H.
  - rewrite Hinfer in H; eauto using specInferType_sound.
  - rewrite Hinfer; eauto using specInferType_complete.
  - rewrite Herase; eauto using specEraseTerm_prop.
  - rewrite !Herase; eauto using specEraseTerm_simulation.
  - rewrite Herase; exact (specEraseTerm_simulation H H0).
  - rewrite Herase; exact (specEraseTerm_simulation H H0).
Qed.

Print Assumptions kernel_conformance_of_refines.
