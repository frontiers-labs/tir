import Std

namespace Graphlog

variable {K V : Type} [DecidableEq K]

/-- Relational image. Each pair is an edge, and its endpoints may have different types. -/
def image (edges : List (K × V)) (keys : List K) : List V :=
  (edges.filter fun e => decide (e.1 ∈ keys)).map Prod.snd

theorem mem_image {edges : List (K × V)} {keys : List K} {v : V} :
    v ∈ image edges keys ↔ ∃ k ∈ keys, (k, v) ∈ edges := by
  simp [image, and_comm]

/-- Reading a relation as a partial function must expose competing values. -/
inductive Lookup (V : Type) where
  | absent
  | unique (value : V)
  | conflict
  deriving DecidableEq

variable [DecidableEq V]

/-- Use after projection on a single key or a whole equivalence class. -/
def resolve : List V → Lookup V
  | [] => .absent
  | v :: vs => if ∀ w ∈ vs, w = v then .unique v else .conflict

variable {vs : List V} {v : V}

theorem resolve_unique :
    resolve vs = .unique v ↔ v ∈ vs ∧ ∀ w ∈ vs, w = v := by
  cases vs with
  | nil => simp [resolve]
  | cons x xs =>
    rw [resolve]
    split <;> simp <;> grind

theorem resolve_absent : resolve vs = .absent ↔ vs = [] := by
  cases vs with
  | nil => simp [resolve]
  | cons x xs => rw [resolve]; split <;> simp

theorem resolve_conflict : resolve vs = .conflict ↔ ∃ x ∈ vs, ∃ y ∈ vs, x ≠ y := by
  cases vs with
  | nil => simp [resolve]
  | cons x xs =>
    rw [resolve]
    split <;> simp <;> grind

end Graphlog
