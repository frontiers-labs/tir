import Graphlog.Congruence
import Graphlog.Relation

namespace Graphlog

/-- Fin n makes it impossible to omit a seed endpoint or an application node. -/
abbrev Node (n : Nat) := Fin n

variable {n : Nat} {σ V : Type} [DecidableEq σ]

def eqRules (apps : List (App (Node n) σ)) :=
  congruenceRules (List.finRange n) apps

def classes (apps : List (App (Node n) σ)) (seeds : List (Node n × Node n)) :=
  let rules := eqRules apps
  run rules seeds rules.length

theorem least_congruence {apps : List (App (Node n) σ)} {seeds : List (Node n × Node n)}
    {x y : Node n} :
    (x, y) ∈ classes apps seeds ↔
      ∀ rel, seeds ⊆ rel → IsCongruence (List.finRange n) apps rel → (x, y) ∈ rel := by
  simp only [classes, run_least, eqRules, closed_congruenceRules_iff]

/-- Pull a relation on raw keys back along equality. Values here retain raw identity. -/
def byClass (apps : List (App (Node n) σ)) (seeds : List (Node n × Node n))
    (rows : List (Node n × V)) (x : Node n) : List V :=
  image rows (image (classes apps seeds) [x])

theorem mem_byClass {apps : List (App (Node n) σ)} {seeds : List (Node n × Node n)}
    {rows : List (Node n × V)} {x : Node n} {v : V} :
    v ∈ byClass apps seeds rows x ↔
      ∃ y, (x, y) ∈ classes apps seeds ∧ (y, v) ∈ rows := by
  simp [byClass, mem_image]

end Graphlog
