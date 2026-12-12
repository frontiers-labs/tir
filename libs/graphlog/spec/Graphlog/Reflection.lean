import Graphlog.Schema
import Graphlog.Semantics

namespace Tir.Reflection

open Graphlog Semantics

/- A small TIR vocabulary for the RV32I register-immediate profile. A literal port
is distinct from a register even when their raw bit patterns happen to agree. -/
def reg := Port.value "i32"
def imm := Port.literal "bits<12>"

inductive Binary where
  | add | xor | mul
  deriving DecidableEq, Repr

inductive Extension where
  | signed | unsigned
  deriving DecidableEq, Repr

def Extension.expand (mode : Extension) (i : BitVec 12) : BitVec 32 :=
  match mode with
  | .signed => i.signExtend 32
  | .unsigned => i.setWidth 32

inductive Primitive : List Port → List Port → Type where
  | extend (mode : Extension) : Primitive [imm] [reg]
  | binary (op : Binary) : Primitive [reg, reg] [reg]

/-- Symbolic projection of one result. The profile admits exactly one immediate port. -/
inductive Term where
  | x | rhs | extended (mode : Extension)
  | binary (op : Binary) (a b : Term)
  deriving DecidableEq, Repr

private def symbolic : Port → Type
  | .value _ => Term
  | _ => Unit

private def reflect : Behavior.Algebra Primitive symbolic
  | _, _, .extend mode, _ => (.extended mode, ())
  | _, _, .binary op, (a, b, _) => (.binary op a b, ())

/-- The concrete interpreter consumes the very terms used as synthesis keys. -/
def Term.eval (x : Word 32) (rhs : Word 32) (i : Option (BitVec 12)) : Term → Word 32
  | .x => x
  | .rhs => rhs
  | .extended m => i.map m.expand
  | .binary op a b =>
    let l := a.eval x rhs i
    let r := b.eval x rhs i
    match op with
    | .add => addi l r
    | .mul => muli l r
    | .xor => do return (← l) ^^^ (← r)

abbrev Decl := Declaration Primitive

/-- Only the pure, single-result profile is eligible here. An unmodeled declaration
must not obtain a meaning from its name. -/
private def body? (d : Decl) (ins : List Port) : Option (Behavior Primitive ins [reg]) := do
  let .structural := d.sig.identity | none
  guard d.sig.interfaces.isEmpty
  let g ← d.behavior
  if h : d.sig.inputs = ins ∧ d.sig.outputs.map Port.value = [reg] then
    some (h.2 ▸ h.1 ▸ g)
  else none

def source? (d : Decl) : Option Term := do
  let g ← body? d [reg, reg]
  return (g.eval reflect (.x, .rhs, ())).1

def target? (d : Decl) : Option Term := do
  let g ← body? d [reg, imm]
  return (g.eval reflect (.x, (), ())).1

/-- Normalized unflagged dialect operations. Flags are specialized before this step. -/
def operation (symbol : Symbol) (op : Binary) : Decl :=
  ⟨⟨symbol, [reg, reg], ["i32"], [], none, .structural⟩,
    some (.node (.binary op) (.here, .next .here, ()) (.yield (.here, ())))⟩

/-- Normalized TMDL behavior. The extension feeds input one of the arithmetic node. -/
def instruction (symbol : Symbol) (op : Binary) (mode : Extension) : Decl :=
  ⟨⟨symbol, [reg, imm], ["i32"], [], none, .structural⟩,
    some (.node (.extend mode) (.next .here, ())
      (.node (.binary op) (.next .here, .here, ()) (.yield (.here, ()))))⟩

theorem operation_meaning (id : Symbol) (op : Binary) :
    source? (operation id op) = some (.binary op .x .rhs) := by rfl

theorem instruction_meaning (id : Symbol) (op : Binary) (m : Extension) :
    target? (instruction id op m) = some (.binary op .x (.extended m)) := by rfl

end Tir.Reflection
