import Graphlog.Database
import Graphlog.Selection

namespace Graphlog

/-- Cost rows are supplied by the program. Only reachable alternatives admitted
to the problem need prices. Missing costs and ambiguous costs are distinct. -/
inductive PriceError (N : Type) where
  | missing (key : N)
  | conflict (key : N)
  deriving DecidableEq, Repr

variable {C N : Type}

def price [DecidableEq N] (costs : List (N × Nat)) (n : N) : Except (PriceError N) Nat :=
  match resolve (image costs [n]) with
  | .absent => .error (.missing n)
  | .conflict => .error (.conflict n)
  | .unique v => .ok v

theorem price_iff [DecidableEq N] (costs : List (N × Nat)) (n : N) (v : Nat) :
    price costs n = .ok v ↔ (n,v) ∈ costs ∧ ∀ w, (n,w) ∈ costs → w = v := by
  have hits (w : Nat) : (n,w) ∈ costs ↔ w ∈ image costs [n] := by simp [mem_image]
  simp only [hits, ← resolve_unique, price]
  cases resolve (image costs [n]) <;> simp

/-- The guard checks a whole parent-first witness, including resource constraints. -/
structure Problem (C N : Type) where
  rows : List (Candidate C N)
  roots : List C
  cost : N → Nat
  guard : List (Candidate C N) → Bool

def Problem.valid (p : Problem C N) := Feasible p.rows p.roots p.guard

/-- Results are indexed by their input, including costs, roots and the guard. -/
inductive Solution (p : Problem C N) where
  | optimal (rows : List (Candidate C N)) (valid : p.valid rows)
      (minimum : ∀ other, p.valid other → dagCost p.cost rows ≤ dagCost p.cost other)
  | feasible (rows : List (Candidate C N)) (valid : p.valid rows)
  | infeasible (proof : ¬ ∃ rows, p.valid rows)
  | unknown

def Problem.exact [DecidableEq C] (p : Problem C N) : Solution p :=
  match h : extract p.rows p.roots p.cost p.guard with
  | some rows => .optimal rows (extract_optimal h).1 (extract_optimal h).2
  | none => .infeasible (extract_none_iff.mp h)

/-- Validation for untrusted incumbent solutions. -/
def checkOrder [DecidableEq C] (needed : List C) : List (Candidate C N) → Bool
  | [] => true
  | r :: rs => decide (r.owner ∈ needed ∧ r.children ⊆ rs.map Candidate.owner) &&
      checkOrder (r.children ++ needed) rs

theorem checkOrder_iff [DecidableEq C] (needed : List C) (rs : List (Candidate C N)) :
    checkOrder needed rs ↔ Rooted needed rs := by
  induction rs generalizing needed <;> simp [checkOrder, Rooted, *, and_assoc]

def Problem.check [DecidableEq C] [DecidableEq N] (p : Problem C N)
    (rs : List (Candidate C N)) : Bool :=
  let keys := rs.map Candidate.owner
  decide (rs ⊆ p.rows ∧ keys.Nodup ∧ p.roots ⊆ keys) && checkOrder p.roots rs && p.guard rs

theorem Problem.check_iff [DecidableEq C] [DecidableEq N] (p : Problem C N)
    (rs : List (Candidate C N)) : p.check rs ↔ p.valid rs := by
  simp [check, valid, Feasible, checkOrder_iff]
  grind

end Graphlog
