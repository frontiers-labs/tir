import Graphlog.Saturation

namespace Graphlog

namespace Frontier

variable {F : Type} [DecidableEq F]

/-- At the next barrier the compiler can discover more ground instances, including
new congruence obligations. Old instances need only inspect newly true premises. -/
structure Cursor (F : Type) [DecidableEq F] where
  previous : List F
  scanned : List (Rule F)
  facts : List F
  delivered : step scanned previous ⊆ facts

def start (facts : List F) : Cursor F := ⟨[], [], facts, by simp [step]⟩

def dirty (c : Cursor F) (r : Rule F) : Prop :=
  r ∉ c.scanned ∨ ∃ b ∈ r.body, b ∈ c.facts ∧ b ∉ c.previous

instance (c : Cursor F) (r : Rule F) : Decidable (dirty c r) := by
  unfold dirty
  infer_instance

def pending (c : Cursor F) (rules : List (Rule F)) :=
  rules.filter fun r => decide (r.head ∉ c.facts ∧ r.body ⊆ c.facts ∧ dirty c r)

/-- Includes matches with several new inputs, and newly discovered rules whose
premises are all old. Empty-body rules run on their first appearance. -/
theorem delta_step (c : Cursor F) (rules : List (Rule F)) (a : F) :
    a ∈ step (pending c rules) c.facts ↔ a ∈ step rules c.facts := by
  rw [mem_step, mem_step]
  constructor
  · exact Or.imp_right fun ⟨r, hr, h⟩ => ⟨r, (List.mem_filter.mp hr).1, h⟩
  rintro (old | ⟨r, hr, body, rfl⟩)
  · exact .inl old
  by_cases known : r.head ∈ c.facts
  · exact .inl known
  by_cases work : dirty c r
  · exact .inr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true ⟨known, fun _ h => body _ h, work⟩⟩, body, rfl⟩
  simp only [dirty, not_or, Decidable.not_not, not_exists, not_and] at work
  exact .inl (c.delivered (mem_step.mpr (.inr
    ⟨r, work.1, fun b hb => work.2 b hb (body b hb), rfl⟩)))

def advance (c : Cursor F) (rules : List (Rule F)) : Cursor F :=
  ⟨c.facts, rules, step (pending c rules) c.facts, fun a h => (delta_step c rules a).mpr h⟩

/-- Recomputing the active rule relation can grow the constructor universe.
This function denotes an already lowered query over the immutable snapshot. -/
abbrev Instances (F : Type) := List F → List (Rule F)

def ClosedAt (q : Instances F) (facts : List F) := Closed (q facts) facts

/-- This oracle spends one unit per productive logical round. The extra probe
only distinguishes a closed boundary from a still enabled consequence. -/
inductive Stop (q : Instances F) where
  | closed (facts : List F) (fixed : ClosedAt q facts)
  | cutoff (facts : List F) (openWork : ¬ ClosedAt q facts)

def drive (q : Instances F) (c : Cursor F) (fuel : Nat) : Stop q :=
  let rules := q c.facts
  let next := advance c rules
  if h : next.facts ⊆ c.facts then
    .closed c.facts (fun r hr body =>
      h ((delta_step c rules r.head).mpr (mem_step.mpr (.inr ⟨r, hr, body, rfl⟩))))
  else match fuel with
    | 0 => .cutoff c.facts (by
        intro closed
        apply h
        intro a ha
        have inFull := (delta_step c rules a).mp ha
        rwa [step_eq_iff_closed.mpr closed] at inFull)
    | n + 1 => drive q next n

/-- A query is positive when every earlier rule instance remains justified under
extensions. Changing a sealed negative input or removing rows starts a fresh cursor. -/
def Positive (q : Instances F) := ∀ xs ys, xs ⊆ ys → q xs ⊆ q ys

def Stop.rows {q : Instances F} : Stop q → List F
  | .closed facts _ | .cutoff facts _ => facts

theorem drive_bounds {q : Instances F} (pos : Positive q) (c : Cursor F)
    (fuel : Nat) {model : List F} (seed : c.facts ⊆ model) (fixed : ClosedAt q model) :
    c.facts ⊆ (drive q c fuel).rows ∧ (drive q c fuel).rows ⊆ model := by
  induction fuel generalizing c with
  | zero => rw [drive]; split <;> exact ⟨List.Subset.refl _, seed⟩
  | succ n ih =>
    rw [drive]
    split
    · exact ⟨List.Subset.refl _, seed⟩
    · have h : (advance c (q c.facts)).facts ⊆ model := by
        intro a ha
        rcases mem_step.mp ((delta_step c _ a).mp ha) with old | ⟨r, hr, body, rfl⟩
        · exact seed old
        · exact fixed r (pos _ _ seed hr) fun b hb => seed (body b hb)
      obtain ⟨left, right⟩ := ih _ h
      exact ⟨fun _ ha => left (mem_step.mpr (.inl ha)), right⟩

/-- Active e-nodes supply the congruence domain afresh at each barrier. -/
def rebuild {A S P : Type} [DecidableEq A] [DecidableEq S] [DecidableEq P]
    (query : Instances (Fact A S P)) : Instances (Fact A S P) :=
  fun facts => theory (query facts) facts

theorem drive_extends (q : Instances F) (c : Cursor F) (fuel : Nat) :
    c.facts ⊆ (drive q c fuel).rows := by
  induction fuel generalizing c with
  | zero => rw [drive]; split <;> exact List.Subset.refl _
  | succ n ih =>
    rw [drive]
    split
    · exact List.Subset.refl _
    · exact fun _ ha => ih (advance c (q c.facts)) (mem_step.mpr (.inl ha))

theorem closed_least {q : Instances F} (pos : Positive q) (c : Cursor F)
    {fuel : Nat} {facts : List F} {fixed : ClosedAt q facts}
    (result : drive q c fuel = .closed facts fixed) (a : F) :
    a ∈ facts ↔ ∀ model, c.facts ⊆ model → ClosedAt q model → a ∈ model := by
  have ext := drive_extends q c fuel
  rw [result] at ext
  refine ⟨fun ha model seed final => ?_, fun h => h facts ext fixed⟩
  have bound := (drive_bounds pos c fuel seed final).2
  rw [result] at bound
  exact bound ha

/-- Only instantiated positive bodies enable new constructor requests. -/
def enabled (rules : List (Rule F)) : Instances F :=
  fun facts => rules.filter fun r => decide (r.body ⊆ facts)

theorem enabled_positive (rules : List (Rule F)) : Positive (enabled rules) := by
  intro xs ys h r hr
  obtain ⟨mem, fire⟩ := List.mem_filter.mp hr
  exact List.mem_filter.mpr ⟨mem, decide_eq_true ((of_decide_eq_true fire).trans h)⟩

variable {A S P : Type} [DecidableEq A] [DecidableEq S] [DecidableEq P]

private theorem grow {X Y : Type} {xs ys : List X} {f g : X → List Y}
    (h : xs ⊆ ys) (body : ∀ x, f x ⊆ g x) : xs.flatMap f ⊆ ys.flatMap g := by
  intro a ha
  obtain ⟨x, hx, member⟩ := List.mem_flatMap.mp ha
  exact List.mem_flatMap.mpr ⟨x, h hx, body x member⟩

private theorem both {X : Type} {a b c d : List X}
    (l : a ⊆ c) (r : b ⊆ d) : a ++ b ⊆ c ++ d :=
  fun _ h => List.mem_append.mpr ((List.mem_append.mp h).imp (@l _) (@r _))

private theorem mapped {X Y : Type} {xs ys : List X} (f : X → Y) (h : xs ⊆ ys) :
    xs.map f ⊆ ys.map f := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact List.mem_map.mpr ⟨x, h hx, rfl⟩

theorem rebuild_positive {q : Instances (Fact A S P)} (positive : Positive q) :
    Positive (rebuild q) := by
  intro xs ys h
  have rules := positive xs ys h
  have atoms : (xs ++ (q xs).flatMap (fun r => r.head :: r.body)) ⊆
      (ys ++ (q ys).flatMap (fun r => r.head :: r.body)) :=
    both h (grow rules fun _ => List.Subset.refl _)
  have nodes : (domain (q xs) xs).1 ⊆ (domain (q ys) ys).1 := by
    simp only [domain, List.nil_append, List.subset_def, List.mem_eraseDups, List.mem_flatMap]
    exact fun ⟨f, hf, hi⟩ => ⟨f, atoms hf, hi⟩
  have apps : (domain (q xs) xs).2 ⊆ (domain (q ys) ys).2 := by
    simp only [domain, List.subset_def, List.mem_eraseDups, List.mem_filterMap]
    exact fun ⟨f, hf, hi⟩ => ⟨f, atoms hf, hi⟩
  unfold rebuild theory saturationRules congruenceRules
  apply both rules
  apply both
  · apply mapped
    apply both (mapped _ nodes)
    apply both (grow nodes fun _ => mapped _ nodes)
    apply both (grow nodes fun _ => grow nodes fun _ => mapped _ nodes)
    exact List.Subset.refl _
  · apply grow apps
    intro a
    apply mapped
    intro b hb
    exact List.mem_filter.mpr ⟨apps (List.mem_filter.mp hb).1, (List.mem_filter.mp hb).2⟩

end Frontier
end Graphlog
