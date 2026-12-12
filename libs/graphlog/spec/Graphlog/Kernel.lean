import Graphlog.Plan
import Graphlog.Elaboration
import Graphlog.Lowering
import Graphlog.Frontier
import Graphlog.Parallel

namespace Graphlog.Kernel
open Elaboration Lowering Parallel Frontier

/-- Each resolved table ID denotes one specialization of a column scheme. -/
structure Binding (C I : Type) where
  id : Nat
  scheme : Scheme C I
  arguments : List (Ground C I)

variable {C I : Type} [DecidableEq C] [DecidableEq I]

def catalog (bindings : List (Binding C I)) : Option (Schema (Ground C I)) := do
  guard (bindings.map Binding.id).Nodup
  let columns ← bindings.mapM fun b => do
    let sig ← specialize b.scheme b.arguments
    return (b.id, sig.outputs)
  return fun id => columns.lookup id

/-- The caller supplies declarations, positive clauses and a snapshot. All column
and domain checks precede partitioning. -/
def prepare (bindings : List (Binding C I)) (clauses : List (Clause (Ground C I)))
    (facts : List Row) : Option (List (Rule Row)) := do
  let schema ← catalog bindings
  let values := (facts.flatMap Row.values ++ clauses.flatMap Clause.literals).eraseDups
  compile schema values clauses facts

variable {F : Type} [DecidableEq F]

/-- Any partitioning of the dirty rules has the same logical step. -/
theorem published_delta (c : Cursor F) (rules : List (Rule F)) (v : Nat)
    {lanes : List (Lane (Snapshot.mk v c.facts))}
    (cover : Covers (pending c rules) lanes) (a : F) :
    a ∈ (Parallel.publish ⟨v,c.facts⟩ (.complete lanes cover)).facts ↔
      a ∈ step rules c.facts :=
  (published_membership cover a).trans (delta_step c rules a)

/-- Relate the published result to the original variable bindings. -/
theorem published_clause {bindings : List (Binding C I)}
    {clauses : List (Clause (Ground C I))} {rules : List (Rule Row)}
    (c : Cursor Row) (v : Nat) (ok : prepare bindings clauses c.facts = some rules)
    {lanes : List (Lane (Snapshot.mk v c.facts))} (cover : Covers (pending c rules) lanes)
    (row : Row) :
    row ∈ (Parallel.publish ⟨v,c.facts⟩ (.complete lanes cover)).facts ↔
      row ∈ c.facts ∨ ∃ clause ∈ clauses, ∃ env, clause.Fires c.facts row env := by
  rw [published_delta c rules v cover]
  simp only [prepare, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨schema, _, checked⟩ := ok
  exact mem_step_compile checked

/-- A concrete two-worker plan. The partition point can be anywhere. -/
def batch (c : Cursor F) (rules : List (Rule F)) (v split : Nat) :
    Round ⟨v,c.facts⟩ (pending c rules) :=
  let worklist := pending c rules
  let base : Snapshot F := ⟨v,c.facts⟩
  let parts := [worklist.take split, worklist.drop split]
  let cover : Covers worklist (parts.map (work base)) :=
    (covers_work _ _).mpr (by intro r; simp [parts])
  .complete _ cover

def round (c : Cursor F) (rules : List (Rule F)) (v split : Nat) : Snapshot F :=
  Parallel.publish ⟨v,c.facts⟩ (batch c rules v split)

theorem round_step (c : Cursor F) (rules : List (Rule F)) (v split : Nat) (a : F) :
    a ∈ (round c rules v split).facts ↔ a ∈ step rules c.facts := by
  unfold round batch
  exact published_delta c rules v _ a

/-- Only the next private barrier reads these facts. The enclosing transaction
publishes the requested final bindings once, after its closure check. -/
def next (c : Cursor F) (rules : List (Rule F)) (v split : Nat) : Cursor F :=
  ⟨c.facts, rules, (round c rules v split).facts, fun a h => (round_step c rules v split a).mpr h⟩

/-- Coverage preserves the declared schema and finite domain. The next barrier
can therefore reuse the same lowering, independent of lane order and duplicates. -/
theorem reuse {S : Type} [DecidableEq S] {schema : Schema S} {domain : List Nat}
    {clauses : List (Clause S)} {rules : List (Rule Row)}
    (c : Cursor Row) (v split : Nat)
    (ok : compile schema domain clauses c.facts = some rules) :
    compile schema domain clauses (next c rules v split).facts = some rules := by
  have full := compile_step ok
  have valid := (compile_success schema domain clauses _).mp (Option.isSome_of_eq_some full)
  have out : Valid schema domain clauses (next c rules v split).facts :=
    ⟨valid.1, fun row hr => valid.2 row ((round_step c rules v split row).mp hr)⟩
  simpa [compile, valid, out] using full

/-- A plan reads the current barrier only. Partitioning can change every round. -/
def plan (rules : List (Rule F)) : Plan rules (Nat × Cursor F) where
  read state a := a ∈ state.2.facts
  advance state :=
    let (version, c) := state
    let split := ((pending c rules).length + 1) / 2
    (version + 1, next c rules version split)
  correct := by
    rintro ⟨v,c⟩ facts same a
    refine (round_step c rules v _ a).trans ?_
    simp only [mem_step, same]

def close (rules : List (Rule F)) (seed : List F) : List F :=
  (Nat.repeat (plan rules).advance rules.length (0, start seed)).2.facts

/-- The concrete partitioned plan yields exactly the least closed extension. -/
theorem close_least (rules : List (Rule F)) (seed : List F) (a : F) :
    a ∈ close rules seed ↔
      ∀ model, seed ⊆ model → Closed rules model → a ∈ model :=
  ((plan rules).simulate rules.length (0, start seed) seed (fun _ => Iff.rfl) a).trans run_least

end Graphlog.Kernel
