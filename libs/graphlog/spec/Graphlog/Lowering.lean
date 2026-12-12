import Graphlog.Closure

namespace Graphlog.Lowering

/-- Each named table declares its column sorts in order. -/
abbrev Schema (S : Type) := Nat → Option (List S)

/-- Payloads are opaque IDs interpreted at the sort of their column. -/
structure Row where
  table : Nat
  values : List Nat
  deriving DecidableEq

inductive Term (S : Type) where
  | var (name : Nat) (sort : S)
  | lit (value : Nat) (sort : S)

structure Atom (S : Type) where
  table : Nat
  args : List (Term S)

structure Clause (S : Type) where
  body : List (Atom S)
  head : Atom S

variable {S : Type}

def Row.Valid (schema : Schema S) (row : Row) : Prop :=
  (schema row.table).map List.length = some row.values.length

instance (schema : Schema S) (row : Row) : Decidable (row.Valid schema) := by
  unfold Row.Valid
  infer_instance

def Term.sort : Term S → S
  | .var _ s | .lit _ s => s

def Atom.vars (a : Atom S) : List (Nat × S) :=
  a.args.filterMap fun
    | .var x s => some (x, s)
    | .lit .. => none

def Clause.binders (c : Clause S) := c.body.flatMap Atom.vars

/-- Check each signature, require bound outputs and one sort per variable name. -/
def Clause.Safe (schema : Schema S) (c : Clause S) : Prop :=
  (∀ a ∈ c.head :: c.body, schema a.table = some (a.args.map Term.sort)) ∧
  (∀ v ∈ c.head.vars, v ∈ c.binders) ∧
  (∀ v ∈ c.binders, ∀ w ∈ c.binders, v.1 = w.1 → v.2 = w.2)

instance [DecidableEq S] (schema : Schema S) (c : Clause S) : Decidable (c.Safe schema) := by
  unfold Clause.Safe
  infer_instance

def Atom.ground (env : Nat → Nat) (a : Atom S) : Row :=
  ⟨a.table, a.args.map fun
    | .var x _ => env x
    | .lit v _ => v⟩

private def assignments (domain : List Nat) : List Nat → List (Nat → Nat)
  | [] => [fun _ => 0]
  | x :: xs => domain.flatMap fun value =>
      (assignments domain xs).map fun env y => if y = x then value else env y

private theorem assignments_cover (domain names : List Nat) (env : Nat → Nat)
    (h : ∀ x ∈ names, env x ∈ domain) :
    ∃ e ∈ assignments domain names, ∀ x ∈ names, e x = env x := by
  induction names with
  | nil => simp [assignments]
  | cons x xs ih =>
    obtain ⟨f, hf, same⟩ := ih fun y hy => h y (by simp [hy])
    refine ⟨_, List.mem_flatMap.mpr ⟨env x, h x (by simp), List.mem_map.mpr ⟨f, hf, rfl⟩⟩, ?_⟩
    intro y hy
    split
    · rw [‹y = x›]
    · exact same y ((List.mem_cons.mp hy).resolve_left ‹_›)

/-- One assignment must satisfy every atom, including repeated uses of a name. -/
def Clause.Fires (facts : List Row) (row : Row) (env : Nat → Nat) (c : Clause S) : Prop :=
  (∀ a ∈ c.body, a.ground env ∈ facts) ∧ c.head.ground env = row

private theorem ground_eq {e env : Nat → Nat} (a : Atom S)
    (same : ∀ v ∈ a.vars, e v.1 = env v.1) : a.ground e = a.ground env := by
  unfold Atom.ground
  congr 1
  apply List.map_congr_left
  intro t ht
  cases t with
  | lit => rfl
  | var x s => exact same (x, s) (List.mem_filterMap.mpr ⟨_, ht, rfl⟩)

private def lower (domain : List Nat) (c : Clause S) : List (Rule Row) :=
  (assignments domain (c.binders.map Prod.fst).eraseDups).map fun env =>
    ⟨c.body.map (Atom.ground env), c.head.ground env⟩

def Clause.literals (c : Clause S) : List Nat :=
  (c.head :: c.body).flatMap fun a => a.args.filterMap fun
    | .lit v _ => some v
    | .var .. => none

/-- All input and generated values must be representable by the supplied domain. -/
def Valid (schema : Schema S) (domain : List Nat) (clauses : List (Clause S))
    (facts : List Row) : Prop :=
  (∀ c ∈ clauses, c.Safe schema ∧ ∀ x ∈ c.literals, x ∈ domain) ∧
  (∀ r ∈ facts, r.Valid schema ∧ ∀ x ∈ r.values, x ∈ domain)

variable [DecidableEq S] (schema : Schema S) (domain : List Nat) (clauses : List (Clause S))
  (facts : List Row)

instance : Decidable (Valid schema domain clauses facts) := by
  unfold Valid
  infer_instance

/-- Validate the whole program before enumerating ground instances. -/
def compile : Option (List (Rule Row)) :=
  if Valid schema domain clauses facts then some (clauses.flatMap (lower domain)) else none

theorem compile_success : (compile schema domain clauses facts).isSome ↔
    Valid schema domain clauses facts := by
  simp [compile]

variable {schema domain clauses facts}

omit [DecidableEq S] in
private theorem bound_values {c : Clause S} {env : Nat → Nat}
    (valid : Valid schema domain clauses facts) (body : ∀ a ∈ c.body, a.ground env ∈ facts) :
    ∀ v ∈ c.binders, env v.1 ∈ domain := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp hv
  obtain ⟨t, ht, eq⟩ := List.mem_filterMap.mp hv
  apply (valid.2 _ (body a ha)).2
  apply List.mem_map.mpr
  cases t <;> simp at eq
  subst v
  exact ⟨_, ht, rfl⟩

/-- The finite grounding captures every substitution that matches the input rows. -/
theorem mem_step_compile {rules : List (Rule Row)} {row : Row}
    (ok : compile schema domain clauses facts = some rules) :
    row ∈ step rules facts ↔ row ∈ facts ∨
      ∃ c ∈ clauses, ∃ env, c.Fires facts row env := by
  unfold compile at ok
  split at ok
  · rename_i valid
    cases ok
    rw [mem_step]
    apply or_congr_right
    constructor
    · rintro ⟨r, hr, body, head⟩
      obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨env, _, rfl⟩ := List.mem_map.mp hr
      exact ⟨c, hc, env, fun a ha => body _ (List.mem_map_of_mem ha), head⟩
    · rintro ⟨c, hc, env, body, head⟩
      have bound := bound_values valid body
      obtain ⟨e, he, same⟩ := assignments_cover domain (c.binders.map Prod.fst).eraseDups env
        (by simpa using bound)
      have agree : ∀ v ∈ c.binders, e v.1 = env v.1 := by simpa using same
      refine ⟨_, List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨e, he, rfl⟩⟩, ?_, ?_⟩
      · intro b hb
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
        exact (ground_eq a fun v hv => agree v (List.mem_flatMap.mpr ⟨a, ha, hv⟩)).symm ▸ body a ha
      · exact (ground_eq c.head fun v hv => agree v ((valid.1 c hc).1.2.1 v hv)).trans head
  · contradiction

/-- Later rounds can reuse the same ground rules. -/
theorem compile_step {rules : List (Rule Row)}
    (ok : compile schema domain clauses facts = some rules) :
    compile schema domain clauses (step rules facts) = some rules := by
  have valid := (compile_success schema domain clauses facts).mp (by simp [ok])
  have next : Valid schema domain clauses (step rules facts) := by
    refine ⟨valid.1, ?_⟩
    intro row hr
    rcases (mem_step_compile ok).mp hr with old | ⟨c, hc, env, body, rfl⟩
    · exact valid.2 row old
    obtain ⟨⟨signature, bound, _⟩, literals⟩ := valid.1 c hc
    constructor
    · simp [Row.Valid, Atom.ground, signature c.head (by simp)]
    · intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      cases t with
      | lit v _ =>
        exact literals v (List.mem_flatMap.mpr ⟨c.head, by simp, List.mem_filterMap.mpr ⟨_, ht, rfl⟩⟩)
      | var x s =>
        exact bound_values valid body (x, s) (bound _ (List.mem_filterMap.mpr ⟨_, ht, rfl⟩))
  simpa [compile, valid, next] using ok

end Graphlog.Lowering
