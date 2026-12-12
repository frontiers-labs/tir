import Graphlog.Congruence

namespace Graphlog

deriving instance DecidableEq, Repr for App

/-- A rule may enable an application, merge IDs, or assert an ordinary proposition. -/
inductive Fact (α σ P : Type) where
  | app (a : App α σ)
  | eq (x y : α)
  | holds (p : P)
  deriving DecidableEq, Repr

variable {α σ P : Type}

/-- The equality relation asserted by a snapshot. -/
def equalities (facts : List (Fact α σ P)) : List (α × α) :=
  facts.filterMap fun
    | .eq x y => some (x, y)
    | _ => none

theorem mem_equalities {facts : List (Fact α σ P)} {x y : α} :
    (x, y) ∈ equalities facts ↔ Fact.eq x y ∈ facts := by
  induction facts with
  | nil => simp [equalities]
  | cons a rest ih =>
    cases a <;> simp [equalities] at ih ⊢ <;> grind

/-- Stop scanning once no rule adds a fact. -/
def runUntilStable [DecidableEq α] (rules : List (Rule α)) (facts : List α) : Nat → List α
  | 0 => facts
  | n + 1 =>
    let next := step rules facts
    if next = facts then facts else runUntilStable rules next n

theorem runUntilStable_eq_run [DecidableEq α] (rules : List (Rule α)) (facts : List α)
    (fuel : Nat) : runUntilStable rules facts fuel = run rules facts fuel := by
  induction fuel generalizing facts with
  | zero => rfl
  | succ n ih =>
    rw [runUntilStable, run]
    split
    · rename_i h
      rw [h, run_eq_of_closed (step_eq_iff_closed.mp h)]
    · exact ih _

/-- Both rows must exist before equal arguments can merge their outputs. -/
def saturationRules [DecidableEq σ] (nodes : List α) (apps : List (App α σ))
    (rules : List (Rule (Fact α σ P))) : List (Rule (Fact α σ P)) :=
  let pair := fun p : α × α => Fact.eq (σ := σ) (P := P) p.1 p.2
  let equiv := (congruenceRules (σ := σ) nodes []).map fun r =>
    Rule.mk (r.body.map pair) (pair r.head)
  let congr := apps.flatMap fun a =>
    let compatible := apps.filter fun b => decide (a.sym = b.sym ∧ a.args.length = b.args.length)
    compatible.map fun b => Rule.mk (.app a :: .app b :: (a.args.zip b.args).map pair)
      (.eq a.out b.out)
  rules ++ (equiv ++ congr)

variable [DecidableEq α] [DecidableEq σ] [DecidableEq P]

/-- Only asserted rows in the supplied finite pool participate in congruence. -/
def activeApps (apps : List (App α σ)) (facts : List (Fact α σ P)) : List (App α σ) :=
  apps.filter fun a => decide (Fact.app a ∈ facts)

/-- The caller cannot forget a seed or a possible constructor. Ordinary predicate
arguments are opaque. Supply isolated IDs as extra nodes if they need reflexivity. -/
def domain (rules : List (Rule (Fact α σ P))) (seed : List (Fact α σ P))
    (isolated : List α := []) : List α × List (App α σ) :=
  let atoms := seed ++ rules.flatMap fun r => r.head :: r.body
  let apps := atoms.filterMap fun
    | .app a => some a
    | _ => none
  let ids := atoms.flatMap fun
    | .app a => a.out :: a.args
    | .eq x y => [x,y]
    | .holds _ => []
  ((isolated ++ ids).eraseDups, apps.eraseDups)

def theory (rules : List (Rule (Fact α σ P))) (seed : List (Fact α σ P))
    (isolated : List α := []) : List (Rule (Fact α σ P)) :=
  let (nodes, apps) := domain rules seed isolated
  saturationRules nodes apps rules

def saturate (rules : List (Rule (Fact α σ P))) (seed : List (Fact α σ P))
    (isolated : List α := []) : List (Fact α σ P) :=
  let allRules := theory rules seed isolated
  runUntilStable allRules seed allRules.length

variable {nodes : List α} {apps : List (App α σ)}
    {rules : List (Rule (Fact α σ P))} {facts seed : List (Fact α σ P)}

theorem closed_saturationRules_iff :
    Closed (saturationRules nodes apps rules) facts ↔
      Closed rules facts ∧ IsCongruence nodes (activeApps apps facts) (equalities facts) := by
  rw [← closed_congruenceRules_iff]
  simp only [Closed, saturationRules, congruenceRules, activeApps,
    List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map,
    List.forall_mem_filter, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, true_implies, decide_eq_true_eq,
    and_imp, and_assoc, Prod.forall, mem_equalities]
  repeat' apply and_congr Iff.rfl
  exact ⟨fun h a ha fa b hb fb hs hl => h a ha b hb hs hl fa fb,
    fun h a ha b hb hs hl fa fb => h a ha fa b hb fb hs hl⟩

theorem saturate_closed (isolated : List α) :
    let (ids, pool) := domain rules seed isolated
    let result := saturate rules seed isolated
    seed ⊆ result ∧ Closed rules result ∧
      IsCongruence ids (activeApps pool result) (equalities result) := by
  simp only [saturate, theory, runUntilStable_eq_run]
  exact ⟨subset_run _ _ _, closed_saturationRules_iff.mp (run_closed _ _)⟩

theorem saturate_least (isolated : List α) {a : Fact α σ P} :
    let (ids, pool) := domain rules seed isolated
    a ∈ saturate rules seed isolated ↔
      ∀ model, seed ⊆ model → Closed rules model →
        IsCongruence ids (activeApps pool model) (equalities model) → a ∈ model := by
  simp only [saturate, theory, runUntilStable_eq_run, run_least, closed_saturationRules_iff, and_imp]

/-- At any fuel, a successful fixed-point check denotes the same least result. -/
theorem early_exact {R : List (Rule α)} {input : List α} {n : Nat}
    (h : step R (runUntilStable R input n) = runUntilStable R input n) :
    ∀ a, a ∈ runUntilStable R input n ↔ a ∈ run R input R.length := by
  rw [runUntilStable_eq_run] at *
  intro a
  exact ⟨fun ha => run_sound (subset_run R input _) (run_closed R input) n ha,
    fun ha => run_sound (subset_run R input _) (step_eq_iff_closed.mp h) R.length ha⟩

/-- First equivalent ID in the given order, defaulting to the input if none exists. -/
def representative (nodes : List α) (facts : List (Fact α σ P)) (x : α) : α :=
  (nodes.find? fun y => decide (Fact.eq x y ∈ facts)).getD x

theorem representative_eq {x y : α}
    (congr : IsCongruence nodes apps (equalities facts))
    (hx : x ∈ nodes) (hy : y ∈ nodes) (eq : Fact.eq x y ∈ facts) :
    representative nodes facts x = representative nodes facts y := by
  obtain ⟨refl, symm, trans, _⟩ := congr
  have xy := mem_equalities.mpr eq
  have same : nodes.find? (fun z => decide (Fact.eq x z ∈ facts)) =
      nodes.find? (fun z => decide (Fact.eq y z ∈ facts)) := by
    rw [← List.head?_filter, ← List.head?_filter]
    apply congrArg List.head?
    apply List.filter_congr
    intro z hz
    simp only [decide_eq_decide, ← mem_equalities]
    exact ⟨trans y hy x hx z hz (symm x hx y hy xy), trans x hx y hy z hz xy⟩
  unfold representative
  rw [same]
  cases h : nodes.find? (fun z => decide (Fact.eq y z ∈ facts)) with
  | none =>
    exact absurd (decide_eq_true (mem_equalities.mp (refl y hy)))
      (List.find?_eq_none.mp h y hy)
  | some => rfl

end Graphlog
