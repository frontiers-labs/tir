import Graphlog.Closure

namespace Graphlog

variable {α S : Type} [DecidableEq α]

/-- A plan chooses its own state. Membership is the only observable property. -/
structure Plan (rules : List (Rule α)) (S : Type) where
  read : S → α → Prop
  advance : S → S
  correct : ∀ s facts, (∀ a, read s a ↔ a ∈ facts) →
    ∀ a, read (advance s) a ↔ a ∈ step rules facts

variable {rules : List (Rule α)}

theorem Plan.simulate (p : Plan rules S) (fuel : Nat) (s : S) (facts : List α)
    (start : ∀ a, p.read s a ↔ a ∈ facts) :
    ∀ a, p.read (Nat.repeat p.advance fuel s) a ↔ a ∈ run rules facts fuel := by
  induction fuel generalizing s facts with
  | zero => exact start
  | succ n ih =>
    have shift : Nat.repeat p.advance (n + 1) s = Nat.repeat p.advance n (p.advance s) := by
      clear ih
      induction n with
      | zero => rfl
      | succ _ h => exact congrArg p.advance h
    rw [shift]
    exact ih _ _ (p.correct s facts start)

end Graphlog
