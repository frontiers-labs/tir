import Std

namespace Graphlog.Fixpoint

/-- Order by information gained. Joining two states gives their least upper bound. -/
class Join (α : Type) where
  Below : α → α → Prop
  bottom : α
  join : α → α → α
  refl (x : α) : Below x x
  trans {x y z : α} : Below x y → Below y z → Below x z
  antisymm {x y : α} : Below x y → Below y x → x = y
  least (x : α) : Below bottom x
  join_below {x y z : α} : Below (join x y) z ↔ Below x z ∧ Below y z

export Join (Below bottom join)
scoped infix:50 " ⊑ " => Below
scoped infixl:65 " ⊔ " => join

instance : Join Bool where
  Below x y := x = true → y = true
  bottom := false
  join := (· || ·)
  refl _ := id
  trans h g := g ∘ h
  antisymm := by decide
  least := by simp
  join_below := by simp [or_imp]

/-- An absent cost is infinity. A smaller finite cost carries more information. -/
def CostBelow : Option Nat → Option Nat → Prop
  | none, _ => True
  | some _, none => False
  | some x, some y => y ≤ x

instance : Join (Option Nat) where
  Below := CostBelow
  bottom := none
  join
    | none, y => y
    | x, none => x
    | some x, some y => some (min x y)
  refl x := by cases x <;> simp [CostBelow]
  trans := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [CostBelow] <;> omega
  antisymm := by
    intro x y
    cases x <;> cases y <;> simp [CostBelow] <;> omega
  least _ := trivial
  join_below := by
    intro x y z
    cases x <;> cases y <;> cases z <;> simp [CostBelow, Nat.le_min]

variable {α β κ : Type} [Join α] [Join β]

instance : Join (α × β) where
  Below x y := x.1 ⊑ y.1 ∧ x.2 ⊑ y.2
  bottom := (bottom, bottom)
  join x y := (x.1 ⊔ y.1, x.2 ⊔ y.2)
  refl _ := ⟨Join.refl _, Join.refl _⟩
  trans h g := ⟨Join.trans h.1 g.1, Join.trans h.2 g.2⟩
  antisymm h g := Prod.ext (Join.antisymm h.1 g.1) (Join.antisymm h.2 g.2)
  least _ := ⟨Join.least _, Join.least _⟩
  join_below := by simp only [Join.join_below]; grind

instance : Join (κ → α) where
  Below x y := ∀ k, x k ⊑ y k
  bottom _ := bottom
  join x y k := x k ⊔ y k
  refl _ _ := Join.refl _
  trans h g k := Join.trans (h k) (g k)
  antisymm h g := funext fun k => Join.antisymm (h k) (g k)
  least _ _ := Join.least _
  join_below := by simp [Join.join_below, forall_and]

/-- A rule proposes information monotonically. The engine retains the old state. -/
structure Transfer (α : Type) [Join α] where
  eval : α → α
  mono : ∀ {x y : α}, x ⊑ y → eval x ⊑ eval y

/-- No rule can improve the state. -/
def Closed (rules : List (Transfer α)) (x : α) : Prop :=
  ∀ r ∈ rules, r.eval x ⊑ x

/-- Read a common snapshot for the whole batch. -/
def step (rules : List (Transfer α)) (x : α) : α :=
  rules.foldr (fun r acc => r.eval x ⊔ acc) x

/-- A worklist can use singleton batches, a simultaneous schedule full batches. -/
def execute (schedule : List (List (Transfer α))) (x : α) : α :=
  schedule.foldl (fun acc batch => step batch acc) x

/-- A schedule can repeat or omit rules but cannot introduce new ones. -/
def Valid (rules : List (Transfer α)) (schedule : List (List (Transfer α))) : Prop :=
  ∀ batch ∈ schedule, batch ⊆ rules

/-- The least common closed extension of the seed. -/
def Least (rules : List (Transfer α)) (seed x : α) : Prop :=
  seed ⊑ x ∧ Closed rules x ∧ ∀ y, seed ⊑ y → Closed rules y → x ⊑ y

variable {rules : List (Transfer α)} {x y seed : α}
    {s t : List (List (Transfer α))}

theorem step_below : step rules x ⊑ y ↔ x ⊑ y ∧ ∀ r ∈ rules, r.eval x ⊑ y := by
  induction rules with
  | nil => simp [step]
  | cons r rs ih =>
    change r.eval x ⊔ step rs x ⊑ y ↔ _
    rw [Join.join_below, ih, List.forall_mem_cons]
    grind

theorem below_step (rules : List (Transfer α)) (x : α) : x ⊑ step rules x :=
  (step_below.mp (Join.refl (step rules x))).1

theorem step_eq_iff_closed : step rules x = x ↔ Closed rules x :=
  ⟨fun h => (step_below.mp (show step rules x ⊑ x by rw [h]; exact Join.refl _)).2,
   fun h => Join.antisymm (step_below.mpr ⟨Join.refl x, h⟩) (below_step rules x)⟩

theorem below_execute (s : List (List (Transfer α))) (x : α) : x ⊑ execute s x := by
  induction s generalizing x with
  | nil => exact Join.refl x
  | cons batch _ ih => exact Join.trans (below_step batch x) (ih _)

theorem step_sound {batch : List (Transfer α)} (valid : batch ⊆ rules)
    (initial : seed ⊑ y) (closed : Closed rules y) : step batch seed ⊑ y :=
  step_below.mpr ⟨initial, fun r hr => Join.trans (r.mono initial) (closed r (valid hr))⟩

theorem execute_sound (valid : Valid rules s) (initial : seed ⊑ y) (closed : Closed rules y) :
    execute s seed ⊑ y := by
  induction s generalizing seed with
  | nil => exact initial
  | cons batch rest ih =>
    rw [Valid, List.forall_mem_cons] at valid
    exact ih valid.2 (step_sound valid.1 initial closed)

theorem execute_least (valid : Valid rules s) (closed : Closed rules (execute s seed)) :
    Least rules seed (execute s seed) :=
  ⟨below_execute s seed, closed, fun _ => execute_sound valid⟩

theorem schedule_independent (vs : Valid rules s) (vt : Valid rules t)
    (cs : Closed rules (execute s seed)) (ct : Closed rules (execute t seed)) :
    execute s seed = execute t seed :=
  Join.antisymm (execute_sound vs (below_execute t seed) ct)
    (execute_sound vt (below_execute s seed) cs)

/-- Partial answers at the budget limit still have at least one enabled improvement. -/
inductive Result (α : Type) where
  | closed (state : α)
  | cutoff (state : α)
  deriving Repr, DecidableEq

variable [DecidableEq α]

/-- Count productive rounds only. Even at zero budget, test for closure. -/
def run (rules : List (Transfer α)) (x : α) (fuel : Nat) : Result α :=
  let next := step rules x
  if next = x then .closed x
  else match fuel with
    | 0 => .cutoff x
    | n + 1 => run rules next n

theorem run_spec (rules : List (Transfer α)) (seed : α) (fuel : Nat) :
    match run rules seed fuel with
    | .closed x => Least rules seed x
    | .cutoff x => seed ⊑ x ∧ ¬Closed rules x ∧ ∀ y, seed ⊑ y → Closed rules y → x ⊑ y := by
  fun_induction run rules seed fuel with
  | case1 _ _ _ h => exact ⟨Join.refl _, step_eq_iff_closed.mp h, fun _ h _ => h⟩
  | case2 _ _ h => exact ⟨Join.refl _, mt step_eq_iff_closed.mpr h, fun _ h _ => h⟩
  | case3 x next _ n ih =>
    cases h : run rules next n <;> rw [h] at ih <;>
      exact ⟨Join.trans (below_step rules x) ih.1, ih.2.1, fun y hy c =>
        ih.2.2 y (step_sound (List.Subset.refl _) hy c) c⟩

/-- A natural rank decreasing on each productive round bounds the required budget. -/
theorem run_terminates (rules : List (Transfer α)) (rank : α → Nat)
    (decreases : ∀ x, step rules x ≠ x → rank (step rules x) < rank x)
    (fuel : Nat) (bound : rank seed ≤ fuel) : ∃ x, run rules seed fuel = .closed x := by
  fun_induction run rules seed fuel with
  | case1 => exact ⟨_, rfl⟩
  | case2 x _ h =>
    have := decreases x h
    omega
  | case3 x _ h _ ih => exact ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (decreases x h) bound))

end Graphlog.Fixpoint
