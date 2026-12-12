import Graphlog.Closure
import Graphlog.Fixpoint

namespace Graphlog

open Fixpoint
variable {α : Type} [DecidableEq α]

/-- Relation membership is one instance of a keyed lattice. -/
def relation (facts : List α) (a : α) : Bool := decide (a ∈ facts)

def Rule.transfer (r : Rule α) : Transfer (α → Bool) where
  eval seen a := decide (a = r.head) && r.body.all seen
  mono := by
    intro x y le a
    change _ = true → _ = true
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact fun h => ⟨h.1, fun b hb => le b (h.2 b hb)⟩

theorem transfer_closed (rules : List (Rule α)) (facts : List α) :
    Fixpoint.Closed (rules.map Rule.transfer) (relation facts) ↔ Graphlog.Closed rules facts := by
  simp only [Fixpoint.Closed, List.forall_mem_map, Graphlog.Closed]
  constructor
  · intro h r hr body
    have result : relation facts r.head = true :=
      h r hr r.head (by simpa [Rule.transfer, relation] using body)
    simpa [relation] using result
  · intro h r hr a
    change _ = true → _ = true
    simp [Rule.transfer, relation]
    grind

theorem step_membership (rules : List (Rule α)) (facts : List α) :
    Fixpoint.step (rules.map Rule.transfer) (relation facts) =
      relation (Graphlog.step rules facts) := by
  induction rules with
  | nil => rfl
  | cons r rs ih =>
    change (r.transfer.eval (relation facts) ⊔ Fixpoint.step (rs.map Rule.transfer)
      (relation facts)) = _
    rw [ih]
    funext a
    change (_ || _) = _
    apply Bool.eq_iff_iff.mpr
    simp [Rule.transfer, relation, mem_step]
    grind

end Graphlog
