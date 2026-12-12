import Std

namespace Graphlog

/-- Only declared operators can enter a dataflow. Iteration lives inside a fixed point. -/
inductive Program (Op : Type → Type → Type) : Type → Type → Type 1 where
  | input {A : Type} : Program Op A A
  | apply {A B : Type} : Op A B → Program Op A B
  | bind {A B C : Type} : Program Op A B → Program Op B C → Program Op A C
  | pair {A B C : Type} : Program Op A B → Program Op A C → Program Op A (B × C)

namespace Program
variable {Op : Type → Type → Type} {A B C D E : Type}

abbrev Interpretation (Op : Type → Type → Type) (E : Type) :=
  ∀ {I O : Type}, Op I O → I → Except E O

/-- Products express independent reads. Error priority is lexical, even in a parallel plan. -/
def eval (meaning : Interpretation Op E) : {I O : Type} → Program Op I O → I → Except E O
  | _, _, .input, x => .ok x
  | _, _, .apply op, x => meaning op x
  | _, _, .bind p q, x => (eval meaning p x).bind (eval meaning q)
  | _, _, .pair p q, x => do return (← eval meaning p x, ← eval meaning q x)

variable (m : Interpretation Op E) (p : Program Op A B)

theorem substitute (q : Program Op B C) (r : Program Op C D) (x : A) :
    eval m (.bind (.bind p q) r) x = eval m (.bind p (.bind q r)) x := by
  simp only [eval]
  cases eval m p x <;> rfl

/-- Both sides of a fan-out see the same version. -/
theorem fanout (q : Program Op A C) {x : A} {b : B} {c : C}
    (l : eval m p x = .ok b) (r : eval m q x = .ok c) :
    eval m (.pair p q) x = .ok (b,c) := by
  simp [eval, l, r]; rfl

/-- Refinement of individual operators lifts to every composed program. -/
theorem congr (other : Interpretation Op E)
    (same : ∀ {I O : Type} (op : Op I O) (x : I), m op x = other op x) :
    eval m p = eval other p := by
  induction p with
  | input => rfl
  | apply op => exact funext (same op)
  | bind p q hp hq | pair p q hp hq => funext x; simp [eval, hp, hq]

end Program

/-- The caller may publish only a complete successful result. -/
def publish {A E : Type} (previous : A) : Except E A → A
  | .ok next => next
  | .error _ => previous

/-- A proof, model or timeout belongs to the exact proposition queried. -/
inductive Decision (Model : Type) (counterexample : Model → Prop) where
  | proven (certificate : ∀ m, ¬ counterexample m)
  | refuted (model : Model) (witness : counterexample model)
  | unknown

end Graphlog
