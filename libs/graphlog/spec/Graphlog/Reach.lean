import Graphlog.Plan
import Graphlog.Relation

namespace Graphlog

variable {V : Type}

/-- Each edge instantiates the rule reached(y) ← reached(x), edge(x,y). -/
def reachRules (edges : List (V × V)) : List (Rule V) :=
  edges.map fun (x, y) => ⟨[x], y⟩

inductive Path (edges : List (V × V)) (source : V) : V → Prop where
  | here : Path edges source source
  | via {x y : V} : Path edges source x → (x, y) ∈ edges → Path edges source y

variable [DecidableEq V]

/-- An alternative plan evaluates the join directly without materializing rules. -/
def joinPlan (edges : List (V × V)) : Plan (reachRules edges) (List V) where
  read seen v := v ∈ seen
  advance seen := (seen ++ image edges seen).eraseDups
  correct := by
    intro seen facts start v
    simp only [mem_step, reachRules, mem_image, List.mem_eraseDups, List.mem_append, start]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨k, hk, edge⟩
      exact ⟨_, List.mem_map_of_mem edge, by simpa, rfl⟩
    · rintro ⟨r, hr, body, rfl⟩
      obtain ⟨⟨k, w⟩, edge, rfl⟩ := List.mem_map.mp hr
      exact ⟨k, body k (by simp), edge⟩

theorem path_iff {edges : List (V × V)} {source v : V} {seen : List V}
    (fuel : Nat) (execution : seen = run (reachRules edges) [source] fuel)
    (done : Closed (reachRules edges) seen) :
    v ∈ seen ↔ Path edges source v := by
  constructor
  · rw [execution]
    apply run_invariant (Path edges source) _ _ fuel v
    · simpa using Path.here (edges := edges) (source := source)
    · simp only [reachRules, List.forall_mem_map, List.forall_mem_singleton]
      exact fun e h p => .via p h
  · intro path
    induction path with
    | here => rw [execution]; exact subset_run _ _ _ (by simp)
    | via p edge ih =>
      exact done _ (List.mem_map_of_mem edge) (by simpa)

theorem join_paths (edges : List (V × V)) (source v : V) :
    v ∈ Nat.repeat (joinPlan edges).advance edges.length [source] ↔ Path edges source v := by
  let rules := reachRules edges
  have same := (joinPlan edges).simulate rules.length [source] [source] (fun _ => Iff.rfl) v
  have count : edges.length = rules.length := by simp [rules, reachRules]
  rw [count]
  exact same.trans (path_iff rules.length rfl (run_closed rules [source]))

end Graphlog
