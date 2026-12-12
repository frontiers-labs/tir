import Std

namespace Graphlog

/-- An alternative for a class in context, with a stable node identity. -/
structure Candidate (C N : Type) where
  owner : C
  node : N
  children : List C
  deriving Repr, DecidableEq

variable {C N : Type}

/-- Each selected class pays for its node once, independent of fanout. -/
def dagCost (cost : N → Nat) (selected : List (Candidate C N)) : Nat :=
  (selected.map fun row => cost row.node).sum

/-- Each row is a root or a child of an earlier row. Its own children occur later. -/
def Rooted (needed : List C) (selected : List (Candidate C N)) : Prop :=
  match selected with
  | [] => True
  | row :: rest =>
    row.owner ∈ needed ∧ row.children ⊆ rest.map Candidate.owner ∧
    Rooted (row.children ++ needed) rest

/-- A parent-first schedule chooses once per class and satisfies the whole-DAG guard. -/
def Feasible (rows : List (Candidate C N)) (roots : List C)
    (effects : List (Candidate C N) → Bool) (selected : List (Candidate C N)) : Prop :=
  selected ⊆ rows ∧ (selected.map Candidate.owner).Nodup ∧ Rooted roots selected ∧
  roots ⊆ selected.map Candidate.owner ∧ effects selected

variable [DecidableEq C]

private def schedules (rows : List (Candidate C N)) (needed : List C) (fuel : Nat) :
    List (List (Candidate C N)) :=
  match fuel with
  | 0 => [[]]
  | n + 1 =>
    [] :: (rows.filter fun row => row.owner ∈ needed).flatMap fun row =>
      let remaining := rows.filter fun other => other.owner ≠ row.owner
      let tails := schedules remaining (row.children ++ needed) n
      (tails.filter fun rest => row.children ⊆ rest.map Candidate.owner).map (row :: ·)

variable {rows selected : List (Candidate C N)} {roots : List C}
  {cost : N → Nat} {effects : List (Candidate C N) → Bool}

private theorem mem_schedules {fuel : Nat} (bound : rows.length ≤ fuel) :
    selected ∈ schedules rows roots fuel ↔
      selected ⊆ rows ∧ (selected.map Candidate.owner).Nodup ∧ Rooted roots selected := by
  induction fuel generalizing rows roots selected with
  | zero =>
    have : rows = [] := by simpa using bound
    cases selected <;> simp [schedules, this, Rooted]
  | succ n ih =>
    cases selected with
    | nil => simp [schedules, Rooted]
    | cons row rest =>
      simp only [schedules, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
        List.mem_filter, decide_eq_true_eq, List.mem_map, List.cons.injEq]
      simp only [← and_assoc, exists_eq_right, List.cons_subset, List.map_cons,
        List.nodup_cons, Rooted]
      by_cases h : row ∈ rows
      · have smaller : (rows.filter fun other => other.owner ≠ row.owner).length ≤ n := by
          have lt : (rows.filter fun other => other.owner ≠ row.owner).length < rows.length :=
            List.length_filter_lt_length_iff_exists.mpr ⟨row, h, by simp⟩
          omega
        rw [ih smaller]
        simp only [List.subset_def, List.mem_filter, decide_eq_true_eq, List.mem_map]
        grind
      · simp [h]

private def feasibleSchedules (rows : List (Candidate C N)) (roots : List C)
    (effects : List (Candidate C N) → Bool) :=
  (schedules rows roots rows.length).filter fun selected =>
    decide (roots ⊆ selected.map Candidate.owner) && effects selected

private theorem mem_feasibleSchedules :
    selected ∈ feasibleSchedules rows roots effects ↔ Feasible rows roots effects selected := by
  simp [feasibleSchedules, mem_schedules (Nat.le_refl rows.length), Feasible, and_assoc]

/-- Exhaustive oracle for small inputs. Every choice removes at least one candidate,
so the row count suffices even when alternatives contain cycles. -/
def extract (rows : List (Candidate C N)) (roots : List C) (cost : N → Nat)
    (effects : List (Candidate C N) → Bool) : Option (List (Candidate C N)) :=
  (feasibleSchedules rows roots effects).minOn? (dagCost cost)

theorem extract_optimal (result : extract rows roots cost effects = some selected) :
    Feasible rows roots effects selected ∧
    ∀ other, Feasible rows roots effects other → dagCost cost selected ≤ dagCost cost other := by
  unfold extract at result
  refine ⟨mem_feasibleSchedules.mp (List.minOn?_mem result), ?_⟩
  intro other feasible
  rw [← List.minOn_eq_of_minOn?_eq_some result]
  exact List.apply_minOn_le_of_mem (mem_feasibleSchedules.mpr feasible)

theorem extract_none_iff :
    extract rows roots cost effects = none ↔ ¬ ∃ selected, Feasible rows roots effects selected := by
  simp only [← mem_feasibleSchedules, extract, not_exists]
  rw [← List.eq_nil_iff_forall_not_mem]
  cases feasibleSchedules rows roots effects <;> simp [List.minOn?_cons_eq_some_minOn]

end Graphlog
