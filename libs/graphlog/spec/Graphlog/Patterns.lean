import Graphlog.Lowering
import Graphlog.Frontier

namespace Graphlog.Patterns

open Lowering
variable {S : Type} [DecidableEq S]

structure Variable where
  id : Nat

/-- A pattern uses variable IDs in the value positions of a fact. One invocation
operates on one scope and one class sort. Symbols retain all their indices. -/
abbrev Pattern (S : Type) := Rule (Fact Variable S Variable)

inductive Relation (S : Type) where
  | app (sym : S)
  | equal
  | property
  deriving DecidableEq

private def fields : Fact Variable S Variable → Relation S × List Variable
  | .app a => (.app a.sym, a.out :: a.args)
  | .eq x y => (.equal, [x,y])
  | .holds x => (.property, [x])

private def decode (names : List (Relation S)) (row : Row) : Option (Fact Nat S Nat) :=
  match names[row.table]?, row.values with
  | some (.app sym), out :: args => some (.app ⟨sym, args, out⟩)
  | some .equal, [x,y] => some (.eq x y)
  | some .property, [x] => some (.holds x)
  | _, _ => none

/-- All range, arity and variable checks are shared with ordinary clauses.
Only table identities change. Grounding is an oracle for indexed joins. -/
def instantiate (arity : S → Nat) (patterns : List (Pattern S)) (ids : List Nat) :
    Option (List (Rule (Fact Nat S Nat))) := do
  let names := (patterns.flatMap fun p => (p.head :: p.body).map (fun f => (fields f).1)).eraseDups
  let schema : Schema Unit := fun i => names[i]?.map fun tag =>
    List.replicate (match tag with | .app s => arity s + 1 | .equal => 2 | .property => 1) ()
  let atom := fun f =>
    let (tag, xs) := fields f
    Atom.mk (names.idxOf tag) (xs.map fun x => Term.var x.id ())
  let clauses := patterns.map fun p => Clause.mk (p.body.map atom) (atom p.head)
  let rules ← compile schema ids clauses []
  rules.mapM fun r => do return ⟨← r.body.mapM (decode names), ← decode names r.head⟩

/-- Rebuild from active requests. No pre-reserved e-node pool is visible to users. -/
def query (rules : List (Rule (Fact Nat S Nat))) :=
  Frontier.rebuild (Frontier.enabled rules)

theorem query_positive (rules : List (Rule (Fact Nat S Nat))) :
    Frontier.Positive (query rules) :=
  Frontier.rebuild_positive (Frontier.enabled_positive rules)

/-- A constructor request has no output ID yet. The raw logical key includes
the symbol and ordered children. Physical class IDs may coalesce later. -/
structure Request (S A : Type) where
  symbol : S
  children : List A
  deriving DecidableEq

/-- An interned raw ID cannot denote two different requests. The allocator
owns a namespace disjoint from external IDs. -/
structure Interner (S A : Type) where
  key : Request S A → A
  unique : ∀ x y, key x = key y → x = y
  external : A → Prop
  fresh : ∀ x, ¬ external (key x)

abbrev Signal (A S P : Type) := Fact A S (Sum P (Request S A))

variable {A P : Type} [DecidableEq A] [DecidableEq P]

def allocate (pool : Interner S A) : Frontier.Instances (Signal A S P) :=
  fun facts => facts.filterMap fun f => match f with
    | .holds (.inr req) =>
      some ⟨[f], .app ⟨req.symbol, req.children, pool.key req⟩⟩
    | _ => none

/-- An expanding program can issue further requests after each rebuild. -/
def expand (pool : Interner S A) (q : Frontier.Instances (Signal A S P)) :=
  Frontier.rebuild fun facts => q facts ++ allocate pool facts

theorem expand_positive (pool : Interner S A) {q : Frontier.Instances (Signal A S P)}
    (pos : Frontier.Positive q) : Frontier.Positive (expand pool q) := by
  apply Frontier.rebuild_positive
  intro xs ys h r hr
  rcases List.mem_append.mp hr with old | alloc
  · exact List.mem_append.mpr (.inl (pos _ _ h old))
  obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp alloc
  exact List.mem_append.mpr (.inr (List.mem_filterMap.mpr ⟨a, h ha, eq⟩))

theorem allocated (pool : Interner S A) {q : Frontier.Instances (Signal A S P)}
    {facts : List (Signal A S P)} (fixed : Frontier.ClosedAt (expand pool q) facts)
    {req : Request S A} (active : Fact.holds (.inr req) ∈ facts) :
    Fact.app ⟨req.symbol, req.children, pool.key req⟩ ∈ facts := by
  apply fixed ⟨[.holds (.inr req)], .app ⟨req.symbol, req.children, pool.key req⟩⟩
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_filterMap.mpr ⟨_, active, rfl⟩))))
  · simpa

end Graphlog.Patterns
