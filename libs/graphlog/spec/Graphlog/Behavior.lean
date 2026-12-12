import Std

namespace Graphlog

/-- A typed vector of input or result slots. -/
def Slots {S : Type} (value : S → Type) : List S → Type
  | [] => Unit
  | s :: ss => value s × Slots value ss

variable {S : Type}

/-- An edge names an earlier result or a graph input of the required sort. -/
inductive Wire : List S → S → Type where
  | here {s : S} {rest : List S} : Wire (s :: rest) s
  | next {s t : S} {rest : List S} : Wire rest s → Wire (t :: rest) s

abbrev Wires (scope : List S) := Slots (Wire scope)

/-- Each step introduces a block of result slots. The same slot can feed many uses. -/
inductive Behavior (P : List S → List S → Type) : List S → List S → Type where
  | yield {ctx outs : List S} : Wires ctx outs → Behavior P ctx outs
  | node {ctx ins results outs : List S} : P ins results → Wires ctx ins →
      Behavior P (results ++ ctx) outs → Behavior P ctx outs

namespace Behavior
variable {P : List S → List S → Type} {V : S → Type}

private def read : {ctx : List S} → {s : S} → Wire ctx s → Slots V ctx → V s
  | _, _, .here, env => env.1
  | _, _, .next w, env => read w env.2

private def gather {ctx : List S} (env : Slots V ctx) :
    {ins : List S} → Wires ctx ins → Slots V ins
  | [], _ => ()
  | _ :: _, refs => (read refs.1 env, gather env refs.2)

private def extend {ctx : List S} (env : Slots V ctx) :
    {results : List S} → Slots V results → Slots V (results ++ ctx)
  | [], _ => env
  | _ :: _, vals => (vals.1, extend env vals.2)

/-- The only interpretation supplied externally is for the shared vocabulary. -/
abbrev Algebra (P : List S → List S → Type) (V : S → Type) :=
  ∀ {ins outs : List S}, P ins outs → Slots V ins → Slots V outs

def eval (alg : Algebra P V) :
    {ctx outs : List S} → Behavior P ctx outs → Slots V ctx → Slots V outs
  | _, _, .yield refs, env => gather env refs
  | _, _, .node op refs body, env =>
    eval alg body (extend env (alg op (gather env refs)))

end Behavior
end Graphlog
