import Graphlog.Closure

namespace Graphlog

/-- A ground application. The symbol includes all semantic indices. -/
structure App (α σ : Type) where
  sym : σ
  args : List α
  out : α

variable {α σ : Type}

/-- Equivalence ranges over `nodes`. For an e-graph, include every argument,
output and endpoint of a seed equality in this finite domain. -/
def IsCongruence (nodes : List α) (apps : List (App α σ)) (eqs : List (α × α)) : Prop :=
  (∀ x ∈ nodes, (x, x) ∈ eqs) ∧
  (∀ x ∈ nodes, ∀ y ∈ nodes, (x, y) ∈ eqs → (y, x) ∈ eqs) ∧
  (∀ x ∈ nodes, ∀ y ∈ nodes, ∀ z ∈ nodes, (x, y) ∈ eqs → (y, z) ∈ eqs → (x, z) ∈ eqs) ∧
  (∀ a ∈ apps, ∀ b ∈ apps, a.sym = b.sym → a.args.length = b.args.length →
    (∀ i, ∀ ha : i < a.args.length, ∀ hb : i < b.args.length,
      (a.args[i], b.args[i]) ∈ eqs) → (a.out, b.out) ∈ eqs)

/-- Ground Horn rules for equivalence and congruence on the supplied applications. -/
def congruenceRules [DecidableEq σ] (nodes : List α) (apps : List (App α σ)) :
    List (Rule (α × α)) :=
  let refl := nodes.map fun x => Rule.mk [] (x, x)
  let symm := nodes.flatMap fun x => nodes.map fun y => Rule.mk [(x, y)] (y, x)
  let trans := nodes.flatMap fun x => nodes.flatMap fun y =>
    nodes.map fun z => Rule.mk [(x, y), (y, z)] (x, z)
  let congr := apps.flatMap fun a =>
    let compatible := apps.filter fun b => decide (a.sym = b.sym ∧ a.args.length = b.args.length)
    compatible.map fun b => Rule.mk (a.args.zip b.args) (a.out, b.out)
  refl ++ (symm ++ (trans ++ congr))

private theorem forall_mem_zip (xs ys : List α) (eqs : List (α × α)) :
    (∀ p ∈ xs.zip ys, p ∈ eqs) ↔
      ∀ i, ∀ hx : i < xs.length, ∀ hy : i < ys.length, (xs[i], ys[i]) ∈ eqs := by
  simp only [List.forall_mem_iff_forall_getElem, List.getElem_zip, List.length_zip,
    Nat.lt_min]
  exact ⟨fun h i hx hy => h i ⟨hx, hy⟩, fun h i hi => h i hi.1 hi.2⟩

/-- A relation satisfies the generated rules exactly when it is a congruence. -/
theorem closed_congruenceRules_iff [DecidableEq σ] (nodes : List α) (apps : List (App α σ))
    (eqs : List (α × α)) :
    Closed (congruenceRules nodes apps) eqs ↔ IsCongruence nodes apps eqs := by
  simp only [Closed, congruenceRules, IsCongruence, List.forall_mem_append,
    List.forall_mem_flatMap, List.forall_mem_map, List.forall_mem_filter,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, true_implies, decide_eq_true_eq, and_imp, forall_mem_zip]

end Graphlog
