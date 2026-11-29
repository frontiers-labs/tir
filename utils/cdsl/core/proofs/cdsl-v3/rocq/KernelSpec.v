From Stdlib Require Import Bool List ZArith.
Import ListNotations.
Set Implicit Arguments.

Inductive Ty :=
| TInt | TBool | TProof | TOpt (elem : Ty) | TArr (dom cod : Ty).

Fixpoint Ty_isProp (ty : Ty) : bool :=
  match ty with
  | TProof => true
  | TArr _ cod => Ty_isProp cod
  | _ => false
  end.

Definition ty_eq_dec (a b : Ty) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Inductive Term :=
| Var (index : nat)
| LitInt (value : Z)
| LitBool (value : bool)
| Add (lhs rhs : Term)
| Lam (dom : Ty) (body : Term)
| App (fn arg : Term)
| LetE (ty : Ty) (rhs body : Term)
| NoneE (elem : Ty)
| SomeE (value : Term)
| MatchOpt (scrutinee on_none on_some : Term)
| MkProof
| MatchProof (scrutinee body : Term).

Definition Ctx := list Ty.

Inductive HasType : Ctx -> Term -> Ty -> Prop :=
| HTVar Γ i T : nth_error Γ i = Some T -> HasType Γ (Var i) T
| HTInt Γ n : HasType Γ (LitInt n) TInt
| HTBool Γ b : HasType Γ (LitBool b) TBool
| HTAdd Γ a b : HasType Γ a TInt -> HasType Γ b TInt -> HasType Γ (Add a b) TInt
| HTLam Γ A B body : HasType (A :: Γ) body B -> HasType Γ (Lam A body) (TArr A B)
| HTApp Γ f a A B : HasType Γ f (TArr A B) -> HasType Γ a A -> HasType Γ (App f a) B
| HTLet Γ A rhs body B : HasType Γ rhs A -> HasType (A :: Γ) body B -> HasType Γ (LetE A rhs body) B
| HTNone Γ A : HasType Γ (NoneE A) (TOpt A)
| HTSome Γ v A : HasType Γ v A -> HasType Γ (SomeE v) (TOpt A)
| HTMatchOpt Γ s n c A B :
    HasType Γ s (TOpt A) -> HasType Γ n B -> HasType (A :: Γ) c B ->
    HasType Γ (MatchOpt s n c) B
| HTProof Γ : HasType Γ MkProof TProof
| HTMatchProof Γ s b B :
    HasType Γ s TProof -> HasType Γ b B -> Ty_isProp B = true ->
    HasType Γ (MatchProof s b) B.

Fixpoint specInferType (Γ : Ctx) (t : Term) : option Ty :=
  match t with
  | Var i => nth_error Γ i
  | LitInt _ => Some TInt
  | LitBool _ => Some TBool
  | Add a b =>
      match specInferType Γ a, specInferType Γ b with
      | Some TInt, Some TInt => Some TInt
      | _, _ => None
      end
  | Lam dom body => option_map (TArr dom) (specInferType (dom :: Γ) body)
  | App f a =>
      match specInferType Γ f, specInferType Γ a with
      | Some (TArr dom cod), Some ta => if ty_eq_dec ta dom then Some cod else None
      | _, _ => None
      end
  | LetE ty rhs body =>
      match specInferType Γ rhs with
      | Some tr => if ty_eq_dec tr ty then specInferType (ty :: Γ) body else None
      | None => None
      end
  | NoneE elem => Some (TOpt elem)
  | SomeE v => option_map TOpt (specInferType Γ v)
  | MatchOpt s n c =>
      match specInferType Γ s with
      | Some (TOpt elem) =>
          match specInferType Γ n, specInferType (elem :: Γ) c with
          | Some rn, Some rc => if ty_eq_dec rn rc then Some rn else None
          | _, _ => None
          end
      | _ => None
      end
  | MkProof => Some TProof
  | MatchProof s b =>
      match specInferType Γ s, specInferType Γ b with
      | Some TProof, Some res => if Ty_isProp res then Some res else None
      | _, _ => None
      end
  end.

Theorem specInferType_sound Γ t T : specInferType Γ t = Some T -> HasType Γ t T.
Proof.
  revert Γ T.
  induction t; intros Γ T H; simpl in H;
    try (inversion H; subst; solve [eauto using HasType]).
  - destruct (specInferType Γ t1) as [A|] eqn:HA; try discriminate.
    destruct A; try discriminate.
    destruct (specInferType Γ t2) as [B|] eqn:HB; try discriminate.
    destruct B; inversion H; subst; eauto using HasType.
  - destruct (specInferType (dom :: Γ) t) as [B|] eqn:HB; inversion H; subst; eauto using HasType.
  - destruct (specInferType Γ t1) as [F|] eqn:HF; try discriminate.
    destruct F; try discriminate.
    destruct (specInferType Γ t2) as [A|] eqn:HA; try discriminate.
    destruct (ty_eq_dec A F1); inversion H; subst; eauto using HasType.
  - destruct (specInferType Γ t1) as [A|] eqn:HA; try discriminate.
    destruct (ty_eq_dec A ty); try discriminate.
    subst; eauto using HasType.
  - destruct (specInferType Γ t) as [A|] eqn:HA; inversion H; subst; eauto using HasType.
  - destruct (specInferType Γ t1) as [S|] eqn:HS; try discriminate.
    destruct S; try discriminate.
    destruct (specInferType Γ t2) as [N|] eqn:HN; try discriminate.
    destruct (specInferType (S :: Γ) t3) as [C|] eqn:HC; try discriminate.
    destruct (ty_eq_dec N C); inversion H; subst; eauto using HasType.
  - destruct (specInferType Γ t1) as [S|] eqn:HS; try discriminate.
    destruct S; try discriminate.
    destruct (specInferType Γ t2) as [B|] eqn:HB; try discriminate.
    destruct (Ty_isProp B) eqn:HP; inversion H; subst; eauto using HasType.
Qed.

Theorem specInferType_complete Γ t T : HasType Γ t T -> specInferType Γ t = Some T.
Proof.
  intro H; induction H; simpl; try assumption; try reflexivity;
    try rewrite IHHasType; try rewrite IHHasType1; try rewrite IHHasType2;
    try rewrite IHHasType3; try rewrite H1; try reflexivity;
    repeat match goal with
    | |- context [ty_eq_dec ?x ?x] => destruct (ty_eq_dec x x); [|contradiction]
    end; reflexivity.
Qed.

Inductive MLExpr :=
| MLVar (index : nat)
| MLLitInt (value : Z)
| MLLitBool (value : bool)
| MLAdd (lhs rhs : MLExpr)
| MLLam (body : MLExpr)
| MLApp (fn arg : MLExpr)
| MLLetE (rhs body : MLExpr)
| MLNone
| MLSome (value : MLExpr)
| MLMatchOpt (scrutinee on_none on_some : MLExpr)
| MLErased.

Fixpoint specEraseTerm (Γ : Ctx) (t : Term) : MLExpr :=
  match specInferType Γ t with
  | None => MLErased
  | Some ty =>
      if Ty_isProp ty then MLErased else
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
      end
  end.
