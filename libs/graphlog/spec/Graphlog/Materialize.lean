import Graphlog.Optimize

namespace Tir.Optimize
open Graphlog

/-- Instruction IDs and ordered SSA operands remain available to downstream rules. -/
structure Output where
  region : Region
  code : List (Instr × Op)
  returns : Op

def Output.cfg (out : Output) : CFG :=
  ⟨0, [⟨params, out.code.map Prod.snd ++ [out.returns], []⟩]⟩

private def operandTypes (i : Instr) : List String :=
  (signature i).inputs.filterMap fun
    | .value ty => some ty
    | _ => none

/-- Resolve all class uses against a single definition table. -/
private def materialize (g : Region) : Except Failure Output := do
  let ports := g.nodes.filterMap fun a => match a.sym with
    | .arg k => some (a.out, Value.mk ⟨0,0⟩ (.param k))
    | _ => none
  let body := g.nodes.filter fun a => match a.sym with
    | .arg _ => false
    | _ => true
  let defs := ports ++ body.zipIdx.map fun (a, i) => (a.out, Value.mk ⟨0,0⟩ (.result i 0))
  unless (defs.map Prod.fst).Nodup do throw .invalidRegion
  let resolveUses := fun (args : List Nat) (types : List String) => do
    unless args.length == types.length do throw .invalidRegion
    (args.zip types).mapM fun (id, ty) => do
      let some v := (image defs [id]).head? | throw .invalidRegion
      return (v, ty)
  let code ← body.mapM fun a => do
    let operands ← resolveUses a.args (operandTypes a.sym)
    return (a.sym, Op.mk operands (signature a.sym).outputs)
  let returned ← resolveUses g.yields ["i32","memory"]
  return ⟨g, code, ⟨returned, []⟩⟩

/-- A straight-line state chain. The store's last operand must be the predecessor
state, and the region must yield the final state. -/
def linearState (g : Region) : Bool :=
  let states := g.nodes.filterMap fun a => match a.sym with
    | .arg 2 | .store _ => some a.out
    | _ => none
  let uses := g.nodes.filterMap fun a => match a.sym with
    | .store _ => a.args[2]?
    | _ => none
  let writes := events (g.nodes.map App.sym)
  writes == g.writes && decide writes.Nodup &&
    states == uses ++ g.yields.drop 1 &&
    g.nodes.all fun a => match a.sym with
      | .arg k => a.args.isEmpty && k < params.length
      | _ => true

abbrev Checked := { out : Output // linearState out.region ∧
  materialize out.region = .ok out ∧ out.cfg.check }

def validate (g : Region) : Except Failure Checked := do
  if state : linearState g then
    match h : materialize g with
    | .error e => throw e
    | .ok out =>
      if check : out.cfg.check then
        return ⟨out, by
          have same : out.region = g := by
            unfold materialize at h
            simp only [Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at h
            split at h <;> first | contradiction | skip
            repeat' first | contradiction | split at h
            cases h
            rfl
          rw [same]
          exact ⟨state, h, check⟩⟩
      else throw .invalidSSA
  else throw .invalidRegion

def selected (c : Chosen) : Region :=
  let rows := c.rows.reverse.map fun a => App.mk a.node.1 a.children a.owner
  ⟨rows, c.roots, events (rows.map App.sym)⟩

structure Input where
  region : Region
  costs : Costs
  budget : Nat

inductive Operator : Type → Type → Type where
  | alternatives : Operator Input Frozen
  | prices : Operator Input Costs
  | solve : Operator (Frozen × Costs) Chosen
  | emit : Operator Chosen (Checked × Nat)

def meaning : Program.Interpretation Operator Failure
  | _, _, .alternatives, i => do
    let _ ← validate i.region
    explore i.region i.budget
  | _, _, .prices, i => .ok i.costs
  | _, _, .solve, (g, costs) => choose g costs
  | _, _, .emit, c => do return (← validate (selected c), c.total)

def selection : Program Operator Input Chosen :=
  .bind (.pair (.apply .alternatives) (.apply .prices)) (.apply .solve)

def compile : Program Operator Input (Checked × Nat) := .bind selection (.apply .emit)

/-- One downstream query over the replacement SSA graph. Duplicate uses are distinct. -/
def usesOf (out : Output) (producer : Nat) : List (Nat × Nat) :=
  let ops := out.code.map Prod.snd ++ [out.returns]
  ops.zipIdx.flatMap fun (op, i) =>
    op.operands.zipIdx.filterMap fun ((v, _), slot) => match v.source with
      | .result n 0 => if n = producer then some (i, slot) else none
      | _ => none

end Tir.Optimize
