import Graphlog.Closure

namespace Graphlog.Parallel

/-- A published relation and its monotonically increasing version. -/
structure Snapshot (α : Type) where
  version : Nat
  facts : List α
  deriving DecidableEq

variable {α : Type} [DecidableEq α]

/-- Every private result belongs to the snapshot the worker read. -/
structure Lane (base : Snapshot α) where
  rules : List (Rule α)
  facts : List α
  correct : ∀ a, a ∈ facts ↔ a ∈ step rules base.facts

/-- Evaluate one partition without observing any other worker's output. -/
def work (base : Snapshot α) (rules : List (Rule α)) : Lane base :=
  ⟨rules, step rules base.facts, fun _ => Iff.rfl⟩

variable {base : Snapshot α} {rules : List (Rule α)} {lanes : List (Lane base)}

/-- Lanes may overlap or finish repeatedly, but must cover exactly the declared rules. -/
def Covers (rules : List (Rule α)) (lanes : List (Lane base)) : Prop :=
  ∀ r, r ∈ rules ↔ ∃ lane ∈ lanes, r ∈ lane.rules

theorem covers_work (base : Snapshot α) (parts : List (List (Rule α))) :
    Covers rules (parts.map (work base)) ↔ ∀ r, r ∈ rules ↔ r ∈ parts.flatten := by
  simp only [Covers, List.mem_flatten, List.mem_map, work]
  grind

/-- Keep the input even when no workers were needed. -/
def merge (base : Snapshot α) (lanes : List (Lane base)) : List α :=
  (base.facts ++ lanes.flatMap Lane.facts).eraseDups

theorem mem_merge (cover : Covers rules lanes) (a : α) :
    a ∈ merge base lanes ↔ a ∈ step rules base.facts := by
  rw [merge, List.mem_eraseDups, List.mem_append, List.mem_flatMap, mem_step]
  by_cases old : a ∈ base.facts
  · simp [old]
  rw [or_iff_right old, or_iff_right old]
  constructor
  · rintro ⟨lane, done, hit⟩
    obtain ⟨r, hr, enabled⟩ := (mem_step.mp ((lane.correct a).mp hit)).resolve_left old
    exact ⟨r, (cover r).mpr ⟨lane, done, hr⟩, enabled⟩
  · rintro ⟨r, hr, enabled⟩
    obtain ⟨lane, done, assigned⟩ := (cover r).mp hr
    exact ⟨lane, done, (lane.correct a).mpr (mem_step.mpr (.inr ⟨r, assigned, enabled⟩))⟩

theorem completion_order {other : List (Lane base)}
    (left : Covers rules lanes) (right : Covers rules other) (a : α) :
    a ∈ merge base lanes ↔ a ∈ merge base other :=
  (mem_merge left a).trans (mem_merge right a).symm

/-- Only a complete round carries evidence that every declared rule ran. -/
inductive Round (base : Snapshot α) (rules : List (Rule α)) where
  | pending
  | failed
  | complete (lanes : List (Lane base)) (cover : Covers rules lanes)

/-- Compare and publish atomically. Equal version numbers alone cannot identify a snapshot. -/
def publish (current : Snapshot α) : Round base rules → Snapshot α
  | .pending | .failed => current
  | .complete lanes _ =>
    if current = base then ⟨base.version + 1, merge base lanes⟩ else current

theorem publish_pending (current : Snapshot α) :
    publish current (.pending : Round base rules) = current := rfl

theorem publish_failed (current : Snapshot α) :
    publish current (.failed : Round base rules) = current := rfl

theorem publish_stale {current : Snapshot α} (stale : current ≠ base) (round : Round base rules) :
    publish current round = current := by
  cases round <;> simp [publish, stale]

theorem publish_complete (cover : Covers rules lanes) :
    publish base (.complete lanes cover) = ⟨base.version + 1, merge base lanes⟩ := by
  simp [publish]

theorem published_membership (cover : Covers rules lanes) (a : α) :
    a ∈ (publish base (.complete lanes cover)).facts ↔ a ∈ step rules base.facts := by
  rw [publish_complete]
  exact mem_merge cover a

/-- Neither a retry nor a competing writer can commit against a superseded snapshot. -/
theorem no_double_commit {otherRules : List (Rule α)} (cover : Covers rules lanes)
    (other : Round base otherRules) :
    publish (publish base (.complete lanes cover)) other = publish base (.complete lanes cover) := by
  apply publish_stale
  rw [publish_complete]
  intro eq
  exact Nat.succ_ne_self _ (congrArg Snapshot.version eq)

/-- Workers report against assignments from a sealed plan. A retry may duplicate
an assignment. A foreign one fails the round, even if it produced no rows. -/
def collect (base : Snapshot α) (rules : List (Rule α)) (parts : List (List (Rule α))) :
    Round base rules :=
  if allowed : parts.flatten ⊆ rules then
    if all : rules ⊆ parts.flatten then
      .complete (parts.map (work base))
        ((covers_work base parts).mpr (fun _ => ⟨fun h => all h, fun h => allowed h⟩))
    else .pending
  else .failed

theorem collect_missing (parts : List (List (Rule α))) (missing : ¬ rules ⊆ parts.flatten)
    (current : Snapshot α) : publish current (collect base rules parts) = current := by
  unfold collect
  split <;> rfl

theorem collect_extra (parts : List (List (Rule α))) (extra : ¬ parts.flatten ⊆ rules)
    (current : Snapshot α) : publish current (collect base rules parts) = current := by
  simp [collect, extra, publish]

end Graphlog.Parallel
