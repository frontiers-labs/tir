import Graphlog.Fixpoint
import Graphlog.Relation

namespace Graphlog.Fixpoint

variable {V K : Type} [Join V]

/-- Combine all updates to one binding, including collisions after canonicalization. -/
def merge (xs : List V) : V := xs.foldr join bottom

theorem merge_below (xs : List V) (v : V) :
    merge xs ⊑ v ↔ ∀ x ∈ xs, x ⊑ v := by
  induction xs with
  | nil => simp [merge, Join.least]
  | cons x xs ih =>
    change x ⊔ merge xs ⊑ v ↔ _
    rw [Join.join_below, ih, List.forall_mem_cons]

theorem merge_ext {xs ys : List V} (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    merge xs = merge ys := by
  apply Join.antisymm
  · rw [merge_below]
    exact fun x hx => (merge_below ys _).mp (Join.refl _) x ((same x).mp hx)
  · rw [merge_below]
    exact fun x hx => (merge_below xs _).mp (Join.refl _) x ((same x).mpr hx)

def group [DecidableEq K] (rows : List (K × V)) (key : K) : V :=
  merge (image rows [key])

theorem group_below [DecidableEq K] (rows : List (K × V)) (k : K) (v : V) :
    group rows k ⊑ v ↔ ∀ w, (k,w) ∈ rows → w ⊑ v := by
  simp [group, merge_below, mem_image]

/-- Cost relaxation over a fact table. A missing path cannot contribute. -/
def relax [DecidableEq K] (src dst : K) (weight : Nat) : Transfer (K → Option Nat) where
  eval costs k := if k = dst then (costs src).map (· + weight) else none
  mono := by
    intro x y le k
    by_cases h : k = dst
    · have hxy : CostBelow (x src) (y src) := le src
      simp only [h, ↓reduceIte]
      change CostBelow _ _
      cases hx : x src <;> cases hy : y src <;> simp [hx, hy, CostBelow] at * <;> omega
    · simp [h, Join.refl]

end Graphlog.Fixpoint
