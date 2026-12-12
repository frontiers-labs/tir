import Graphlog.Closure

namespace Graphlog

variable {α : Type}

/-- An observable fact must follow in every closed extension of the input. -/
def Entails (rules : List (Rule α)) (input : List α) (a : α) : Prop :=
  ∀ model, input ⊆ model → Closed rules model → a ∈ model

/-- Reusing derived facts is sound when an edit only adds inputs and rules. -/
theorem Entails.weaken {rules more : List (Rule α)} {input next : List α} {a : α}
    (h : Entails rules input a) (addRules : rules ⊆ more) (addFacts : input ⊆ next) :
    Entails more next a :=
  fun model ext closed =>
    h model (addFacts.trans ext) (fun r hr => closed r (addRules hr))

inductive Answer (claim : Prop) where
  | yes (proof : claim)
  | no (refutation : ¬ claim)
  | unknown

/-- Only a closed result can witness absence. -/
def ask [DecidableEq α] (rules : List (Rule α)) (input : List α) (fuel : Nat)
    (a : α) : Answer (Entails rules input a) :=
  let seen := run rules input fuel
  if found : a ∈ seen then
    .yes fun _ ext closed => run_sound ext closed fuel found
  else if fixed : step rules seen = seen then
    .no fun h => found (h seen (subset_run rules input fuel) (step_eq_iff_closed.mp fixed))
  else
    .unknown

theorem ask_complete [DecidableEq α] (rules : List (Rule α)) (input : List α) (a : α) :
    ask rules input rules.length a ≠ .unknown := by
  simp [ask, step_eq_iff_closed, run_closed]
  split <;> simp

end Graphlog
