import Std

namespace Graphlog

/-- A positive ground rule requires every fact in its body. -/
structure Rule (α : Type) where
  body : List α
  head : α
  deriving DecidableEq

variable {α : Type}

/-- Every enabled rule already has its head in the facts. -/
def Closed (rules : List (Rule α)) (facts : List α) : Prop :=
  ∀ r ∈ rules, (∀ a ∈ r.body, a ∈ facts) → r.head ∈ facts

variable [DecidableEq α]

/-- Test all bodies against the same snapshot and insert each new head once. -/
def step (rules : List (Rule α)) (facts : List α) : List α :=
  match rules with
  | [] => facts
  | r :: rs =>
    let next := step rs facts
    if ∀ a ∈ r.body, a ∈ facts then next.insert r.head else next

/-- Apply the rules for the given number of simultaneous rounds. -/
def run (rules : List (Rule α)) (facts : List α) (fuel : Nat) : List α :=
  match fuel with
  | 0 => facts
  | n + 1 => run rules (step rules facts) n

variable {rules : List (Rule α)} {facts : List α} {a : α}

theorem mem_step : a ∈ step rules facts ↔
    a ∈ facts ∨ ∃ r ∈ rules, (∀ b ∈ r.body, b ∈ facts) ∧ r.head = a := by
  induction rules with
  | nil => simp [step]
  | cons r rs ih =>
    rw [step]
    split <;> simp only [List.mem_insert_iff, ih, List.mem_cons] <;> grind

theorem step_eq_iff_closed : step rules facts = facts ↔ Closed rules facts := by
  constructor
  · intro h r hr body
    have mem : r.head ∈ step rules facts := mem_step.mpr (.inr ⟨r, hr, body, rfl⟩)
    rwa [h] at mem
  · intro h
    induction rules with
    | nil => rfl
    | cons r rs ih =>
      rw [Closed, List.forall_mem_cons] at h
      simp only [step, ih h.2]
      split
      · rename_i body
        exact List.insert_of_mem (h.1 body)
      · rfl

theorem run_eq_of_closed (closed : Closed rules facts) (fuel : Nat) :
    run rules facts fuel = facts := by
  induction fuel with
  | zero => rfl
  | succ _ ih => rw [run, step_eq_iff_closed.mpr closed, ih]

theorem subset_run (rules : List (Rule α)) (facts : List α) (fuel : Nat) :
    facts ⊆ run rules facts fuel := by
  induction fuel generalizing facts with
  | zero => exact List.Subset.refl facts
  | succ n ih => exact fun _ h => ih _ (mem_step.mpr (.inl h))

theorem run_nodup (rules : List (Rule α)) (initial : facts.Nodup) (fuel : Nat) :
    (run rules facts fuel).Nodup := by
  induction fuel generalizing facts with
  | zero => exact initial
  | succ n ih =>
    apply ih
    clear ih
    induction rules with
    | nil => exact initial
    | cons r rs tail =>
      simp only [step, List.insert_eq]
      split
      · split <;> simp_all
      · exact tail

theorem run_invariant (P : α → Prop) (initial : ∀ a ∈ facts, P a)
    (preserved : ∀ r ∈ rules, (∀ a ∈ r.body, P a) → P r.head) (fuel : Nat) :
    ∀ a ∈ run rules facts fuel, P a := by
  induction fuel generalizing facts with
  | zero => exact initial
  | succ n ih =>
    apply ih
    intro a ha
    rcases mem_step.mp ha with old | ⟨r, hr, body, rfl⟩
    · exact initial a old
    · exact preserved r hr fun b hb => initial b (body b hb)

theorem run_sound {model : List α} (extendsFacts : facts ⊆ model)
    (closed : Closed rules model) (fuel : Nat) : run rules facts fuel ⊆ model :=
  fun a => run_invariant (· ∈ model) (fun _ h => extendsFacts h) closed fuel a

-- Each productive round removes at least one previously missing head from pending.
private theorem closed_of_cover (pending : List α) (fuel : Nat)
    (bound : pending.length ≤ fuel)
    (cover : ∀ r ∈ rules, r.head ∈ facts ∨ r.head ∈ pending) :
    Closed rules (run rules facts fuel) := by
  induction fuel generalizing facts pending with
  | zero =>
    have : pending = [] := by simpa using bound
    exact fun r hr _ => by simpa [run, this] using cover r hr
  | succ n ih =>
    by_cases closed : Closed rules facts
    · rwa [run_eq_of_closed closed]
    simp only [Closed, Classical.not_forall] at closed
    obtain ⟨r, hr, body, fresh⟩ := closed
    have mem := (cover r hr).resolve_left fresh
    apply ih (pending.erase r.head)
    · rw [List.length_erase_of_mem mem]
      omega
    · intro s hs
      by_cases eq : s.head = r.head
      · exact .inl (mem_step.mpr (.inr ⟨r, hr, body, eq.symm⟩))
      · exact (cover s hs).imp (fun h => mem_step.mpr (.inl h)) (List.mem_erase_of_ne eq).mpr

theorem run_closed (rules : List (Rule α)) (facts : List α) :
    Closed rules (run rules facts rules.length) :=
  closed_of_cover (rules.map Rule.head) _ (by simp) fun _ hr => .inr (List.mem_map_of_mem hr)

theorem run_least : a ∈ run rules facts rules.length ↔
    ∀ model, facts ⊆ model → Closed rules model → a ∈ model :=
  ⟨fun h _ ext closed => run_sound ext closed _ h,
   fun h => h _ (subset_run rules facts _) (run_closed rules facts)⟩

end Graphlog
