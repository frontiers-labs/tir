import Std

namespace Graphlog.Elaboration

/-- Clients supply catalog identifiers and already normalized indices. -/
inductive Ty (C I V : Type) where
  | var (v : V)
  | con (id : C) (indices : List I)
  | app (fn arg : Ty C I V)
  deriving DecidableEq, Repr

structure Signature (C I V : Type) where
  inputs : List (Ty C I V)
  outputs : List (Ty C I V)
  deriving DecidableEq, Repr

abbrev Ground (C I : Type) := Ty C I Empty

/-- All variables in a top-level declaration are universally quantified. -/
abbrev Scheme (C I : Type) := Signature C I Nat

variable {C I V W : Type}

def Ty.vars : Ty C I V → List V
  | .var v => [v]
  | .con .. => []
  | .app f a => f.vars ++ a.vars

def Ty.subst (σ : V → Ty C I W) : Ty C I V → Ty C I W
  | .var v => σ v
  | .con c is => .con c is
  | .app f a => .app (f.subst σ) (a.subst σ)

def Signature.subst (s : Signature C I V) (σ : V → Ty C I W) : Signature C I W :=
  ⟨s.inputs.map (Ty.subst σ), s.outputs.map (Ty.subst σ)⟩

/-- Number the free variables of a solved declaration in order of first use. -/
def generalize (s : Signature C I Nat) : Scheme C I :=
  let vars := ((s.inputs ++ s.outputs).flatMap Ty.vars).eraseDups
  s.subst fun v => .var (vars.idxOf v)

/-- Start above all live metavariables. Return the next unused identifier. -/
def instantiate (s : Scheme C I) (first : Nat) : Signature C I Nat × Nat :=
  let next := ((s.inputs ++ s.outputs).flatMap Ty.vars).foldl (fun n v => max n (v+1)) 0
  (s.subst fun v => .var (first + v), first + next)

abbrev Subst (C I : Type) := Nat → Ty C I Nat
abbrev Constraint (C I : Type) := Ty C I Nat × Ty C I Nat

/-- Eliminate metavariables only when every leaf is known. -/
def Ty.ground : Ty C I Nat → Option (Ground C I)
  | .var _ => none
  | .con c is => some (.con c is)
  | .app f a => do return .app (← f.ground) (← a.ground)

private theorem ground_sound {t : Ty C I Nat} {u : Ground C I}
    (h : t.ground = some u) : t = u.subst Empty.elim := by
  induction t generalizing u with
  | var => contradiction
  | con => cases h; rfl
  | app f a hf ha =>
    simp only [Ty.ground, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, h₁, _, h₂, rfl⟩ := h
    rw [hf h₁, ha h₂]
    rfl

private theorem outputs_ground {ts : List (Ty C I Nat)} {us : List (Ground C I)}
    (h : ts.mapM Ty.ground = some us) : ts = us.map (Ty.subst Empty.elim) := by
  induction ts generalizing us with
  | nil => cases h; rfl
  | cons t ts ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, h₁, _, h₂, rfl⟩ := h
    rw [ground_sound h₁, ih h₂]
    rfl

private theorem subst_ground (t : Ground C I) (σ : Subst C I) :
    (t.subst Empty.elim).subst σ = t.subst Empty.elim := by
  induction t with
  | var x => exact nomatch x
  | con => rfl
  | app _ _ hf ha => simp [Ty.subst, hf, ha]

/-- An output-only variable cannot be inferred from input columns. -/
def Determined (s : Scheme C I) : Prop :=
  ∀ v ∈ s.outputs.flatMap Ty.vars, v ∈ s.inputs.flatMap Ty.vars

instance (s : Scheme C I) : Decidable (Determined s) := by
  unfold Determined
  infer_instance

variable [DecidableEq C] [DecidableEq I]

/-- Find the first variable at which two type trees disagree. A rigid mismatch
has no binding and will fail the final equality check. -/
private def binding : Ty C I Nat → Ty C I Nat → Option (Nat × Ty C I Nat)
  | .var x, t => if t = .var x then none else some (x, t)
  | t, .var x => some (x, t)
  | .app f a, .app g b => binding f g <|> binding a b
  | _, _ => none

/-- Each binding eliminates a variable throughout the remaining problem.
There can be at most as many bindings as variables in the original equations. -/
private def solve (eqs : List (Constraint C I)) : Nat → Subst C I → Option (Subst C I)
  | 0, σ => some σ
  | n+1, σ =>
    match eqs.findSome? (fun (l,r) => binding (l.subst σ) (r.subst σ)) with
    | none => some σ
    | some (x,t) =>
      if x ∈ t.vars then none
      else solve eqs n (fun v => (σ v).subst fun y => if y = x then t else .var y)

def Solves (eqs : List (Constraint C I)) (σ : Subst C I) : Prop :=
  ∀ e ∈ eqs, e.1.subst σ = e.2.subst σ

def unify (eqs : List (Constraint C I)) : Option (Subst C I) :=
  let vars := eqs.flatMap fun (l,r) => l.vars ++ r.vars
  match solve eqs vars.eraseDups.length Ty.var with
  | none => none
  | some σ => if ∀ e ∈ eqs, e.1.subst σ = e.2.subst σ then some σ else none

theorem unify_sound {eqs : List (Constraint C I)} {σ : Subst C I}
    (h : unify eqs = some σ) : Solves eqs σ := by
  simp only [unify] at h
  split at h
  · contradiction
  · split at h
    · cases h
      assumption
    · contradiction

/-- Infer a common substitution for fresh declaration columns and call-site types. -/
def infer (s : Signature C I Nat) (actual : List (Ty C I Nat)) : Option (Subst C I) :=
  if s.inputs.length = actual.length then unify (s.inputs.zip actual) else none

theorem infer_sound {s : Signature C I Nat} {actual : List (Ty C I Nat)} {σ : Subst C I}
    (h : infer s actual = some σ) : (s.subst σ).inputs = actual.map (Ty.subst σ) := by
  unfold infer at h
  split at h
  · rename_i len
    have mapped := List.map_congr_left (unify_sound h)
    change ((s.inputs.zip actual).map (Ty.subst σ ∘ Prod.fst)) =
      (s.inputs.zip actual).map (Ty.subst σ ∘ Prod.snd) at mapped
    rw [← List.map_map, ← List.map_map, List.map_fst_zip (Nat.le_of_eq len),
      List.map_snd_zip (Nat.le_of_eq len.symm)] at mapped
    exact mapped
  · contradiction

/-- A ground call has no live metavariables, so the scheme's own numbering is fresh. -/
def specialize (s : Scheme C I) (actual : List (Ground C I)) :
    Option (Signature C I Empty) :=
  if Determined s then do
    let σ ← infer s (actual.map (Ty.subst Empty.elim))
    return ⟨actual, ← (s.subst σ).outputs.mapM Ty.ground⟩
  else none

theorem reject_ambiguous {s : Scheme C I} (h : ¬ Determined s) (actual : List (Ground C I)) :
    specialize s actual = none := by
  simp [specialize, h]

theorem specialize_sound {s : Scheme C I} {actual : List (Ground C I)}
    {result : Signature C I Empty} (h : specialize s actual = some result) :
    result.inputs = actual ∧ ∃ σ : Subst C I, s.subst σ = result.subst Empty.elim := by
  unfold specialize at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨σ, hin, _, hout, rfl⟩ := h
    have inputs := infer_sound hin
    rw [List.map_map] at inputs
    simp only [Function.comp_def, subst_ground] at inputs
    refine ⟨rfl, σ, ?_⟩
    change Signature.mk (s.subst σ).inputs (s.subst σ).outputs = _
    rw [inputs, outputs_ground hout]
    rfl
  · contradiction

example : specialize (C := Nat) (I := Nat)
    ⟨[.app (.con 1 [3]) (.var 0), .var 0], [.var 0]⟩
    [.app (.con 1 [3]) (.con 2 []), .con 2 []] =
    some ⟨[.app (.con 1 [3]) (.con 2 []), .con 2 []], [.con 2 []]⟩ := by decide

end Graphlog.Elaboration
