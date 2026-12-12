import Graphlog.Database
import Graphlog.Behavior
import Graphlog.SSA

namespace Tir

open Graphlog (Slots Behavior)

/-- Interned types are local to a catalog. Symbols include all normalized parameters. -/
inductive Literal where
  | integer (x : Int)
  | flag (x : Bool)
  | text (x : String)
  | typeId (ty : String)
  | list (xs : List Literal)
  deriving Repr, BEq

structure Symbol where
  dialect : String
  name : String
  indices : List Literal
  deriving Repr, BEq

inductive Port where
  | value (ty : String)
  | literal (kind : String)
  | region (inputs outputs : List String)
  deriving DecidableEq

inductive Identity
  | structural | occurrence

structure Signature where
  symbol : Symbol
  inputs : List Port
  outputs : List String
  interfaces : List Symbol
  assembly : Option String
  identity : Identity

/-- A semantic domain is supplied by the dialect, including typed expression literals. -/
structure Domains where
  value : String → Type
  literal : String → Type
  region : List String → List String → Type

def Domains.interpret (d : Domains) : Port → Type
  | .value ty => d.value ty
  | .literal k => d.literal k
  | .region ins outs => d.region ins outs

/-- The semantics of a declaration are graph data over the shared vocabulary.
An absent body supports structural IR only. No fallback by operation name. -/
structure Declaration (P : List Port → List Port → Type) where
  sig : Signature
  behavior : Option (Behavior P sig.inputs (sig.outputs.map Port.value))

/-- A catalog version fixes the interned type IDs and the typed declarations.
Normalize a dialect definition before adding it. Two meanings for one key are illegal. -/
structure Catalog (P : List Port → List Port → Type) where
  types : Graphlog.TableFn String Symbol
  operations : List (Declaration P)
  unique : (operations.map fun op => op.sig.symbol).Nodup

inductive Representation
  | cfg | region | machine
  deriving DecidableEq

/-- Per-occurrence identity survives even if two pure terms hash to one class. -/
structure Occurrence where
  graph : Nat
  form : Representation
  region : Nat
  index : Nat
  deriving DecidableEq

structure Instance (refs : Domains) (sig : Signature) where
  id : Occurrence
  operands : Slots refs.interpret sig.inputs
  metadata : List (String × (k : String) × refs.literal k)

def Instance.key {d : Domains} {s : Signature} (op : Instance d s) :=
  let origin := match s.identity with
    | .structural => none
    | .occurrence => some op.id.index
  (op.id.graph, op.id.form, op.id.region, origin, s.symbol, op.operands, s.outputs)

theorem key_scope {d : Domains} {s : Signature} {a b : Instance d s} (h : a.key = b.key) :
    a.id.graph = b.id.graph ∧ a.id.form = b.id.form ∧ a.id.region = b.id.region := by
  simp only [Instance.key, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem effect_identity {d : Domains} {s : Signature} {a b : Instance d s}
    (mode : s.identity = .occurrence) (h : a.key = b.key) : a.id = b.id := by
  simp [Instance.key, mode] at h
  obtain ⟨hg, hf, hr, hi, _⟩ := h
  change Occurrence.mk _ _ _ _ = Occurrence.mk _ _ _ _
  rw [hg, hf, hr, hi]

theorem metadata_irrelevant {d : Domains} {s : Signature} (op : Instance d s)
    (m : List (String × (k : String) × d.literal k)) :
    ({ op with metadata := m } : Instance d s).key = op.key := rfl

/-- A nested region declares its complete boundary. A loop carries values through
ports instead of adding a cycle to the selected expression DAG. -/
structure Boundary where
  inputs : List String
  outputs : List String

def gamma (ins outs : List String) (cases : List Int) (arms : List Boundary) : Bool :=
  cases.Nodup && arms.length == cases.length + 1 &&
    arms.all fun a => a.inputs == ins && a.outputs == outs

def theta (carried results : List String) (body : Boundary) : Bool :=
  body.inputs == carried && body.outputs == ("i1" :: (carried ++ results))

/-- The state operand and result are distinct typed slots of the same operation. -/
def load (ty : String) : Signature :=
  ⟨⟨"ptr", "load", [.typeId ty]⟩, [.value "ptr", .value "memory"], [ty, "memory"],
    [⟨"tir", "MemoryRead", []⟩], none, .occurrence⟩

end Tir
