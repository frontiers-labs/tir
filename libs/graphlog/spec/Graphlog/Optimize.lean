import Graphlog.Patterns
import Graphlog.Extraction
import Graphlog.Program
import Graphlog.Schema
import Graphlog.Reach

namespace Tir.Optimize
open Graphlog

/-- Instantiated operations of one wrapping i32 region. Arguments include the state port.
The occurrence ID distinguishes two otherwise identical stores. -/
inductive Instr where
  | arg (slot : Nat)
  | constant (n : Nat)
  | addi | muli | store (occurrence : Nat)
  deriving Repr, DecidableEq

def params := ["i32", "ptr", "memory"]

def signature : Instr → Signature
  | .arg slot => ⟨⟨"region","port",[.integer slot]⟩, [], (params[slot]?).toList, [], none, .structural⟩
  | .constant n => ⟨⟨"builtin","constant",[.typeId "i32", .integer n]⟩, [], ["i32"], [], none, .structural⟩
  | .addi => ⟨⟨"builtin","addi",[.typeId "i32", .list []]⟩,
      [.value "i32", .value "i32"], ["i32"], [], none, .structural⟩
  | .muli => ⟨⟨"builtin","muli",[.typeId "i32"]⟩,
      [.value "i32", .value "i32"], ["i32"], [], none, .structural⟩
  | .store _ => ⟨⟨"ptr","store",[.typeId "i32"]⟩,
      [.value "i32", .value "ptr", .value "memory"], ["memory"],
      [⟨"tir","MemoryWrite",[]⟩], none, .occurrence⟩

abbrev Row := App Nat Instr
abbrev Assertion := Fact Nat Instr Nat
abbrev Costs := List (Instr × Nat)

structure Region where
  nodes : List Row
  yields : List Nat
  writes : List Nat

/-- Both the return and the store use the same arithmetic result. -/
def source : Region := ⟨[
    ⟨.arg 0, [], 0⟩, ⟨.arg 1, [], 1⟩, ⟨.arg 2, [], 2⟩, ⟨.constant 2, [], 3⟩,
    ⟨.muli, [0,3], 4⟩, ⟨.constant 0, [], 5⟩, ⟨.addi, [4,5], 6⟩,
    ⟨.store 0, [6,1,2], 7⟩], [6,7], [0]⟩

inductive Failure where
  | openSnapshot | invalidRegion | cost (error : PriceError Instr) | infeasible
  | unproved | invalidSSA
  deriving Repr, DecidableEq

/-- Client-supplied equations and a unary property for definedness. -/
def patterns (literals : List Nat) : List (Patterns.Pattern Instr) :=
  let x : Patterns.Variable := ⟨0⟩
  let rhs : Patterns.Variable := ⟨1⟩
  let result : Patterns.Variable := ⟨2⟩
  let k : Patterns.Variable := ⟨3⟩
  let binary := fun op => Fact.app ⟨op, [x,rhs], result⟩
  let lit := fun n => Fact.app ⟨Instr.constant n, [], k⟩
  (literals.map fun n => ⟨[lit n], .holds k⟩) ++ [
    ⟨[.holds x, .eq x rhs], .holds rhs⟩,
    ⟨[binary .addi, lit 0, .eq rhs k], .eq result x⟩,
    ⟨[binary .muli, lit 2, .eq rhs k], .app ⟨.addi, [x,x], result⟩⟩,
    ⟨[binary .muli, lit 0, .eq rhs k, .holds x], .eq result k⟩]

structure Frozen where
  alternatives : List Row
  roots : List Nat
  writes : List Nat

def explore (g : Region) (budget : Nat) : Except Failure Frozen := do
  let values := g.nodes.filter fun a => (signature a.sym).outputs == ["i32"]
  let literals := values.filterMap fun a => match a.sym with
    | .constant k => some k
    | _ => none
  let some rules := Patterns.instantiate (fun op => (signature op).inputs.length)
      (patterns literals.eraseDups) (values.map App.out).eraseDups | throw .invalidRegion
  let seed : List Assertion := g.nodes.map Fact.app
  let .closed facts _ := Frontier.drive (Patterns.query rules) (Frontier.start seed) budget
    | throw .openSnapshot
  let (ids, pool) := domain [] facts
  let repr := representative ids facts
  let rows := (activeApps pool facts).map fun a =>
    { a with args := a.args.map repr, out := repr a.out }
  return ⟨rows, g.yields.map repr, g.writes⟩

abbrev Priced := Candidate Nat (Instr × Nat)

/-- The selected effect trace must match the source, including occurrence IDs. -/
def events (code : List Instr) : List Nat := code.filterMap fun
  | .store id => some id
  | _ => none

def problem (g : Frozen) (costs : Costs) : Except Failure (Problem Nat (Instr × Nat)) := do
  let dependencies := g.alternatives.flatMap fun a => a.args.map (a.out, ·)
  let paths := reachRules dependencies
  let needed := runUntilStable paths g.roots paths.length
  let rows ← (g.alternatives.filter fun a => a.out ∈ needed).mapM fun a => do
    let c ← (price costs a.sym).mapError Failure.cost
    return Candidate.mk a.out (a.sym, c) a.args
  return ⟨rows, g.roots, Prod.snd, fun rs =>
    events (rs.reverse.map fun r => r.node.1) == g.writes⟩

structure Chosen where
  rows : List Priced
  roots : List Nat
  total : Nat

def choose (g : Frozen) (costs : Costs) : Except Failure Chosen := do
  let p ← problem g costs
  match p.exact with
  | .optimal rows _ _ => return ⟨rows, p.roots, dagCost p.cost rows⟩
  | .infeasible _ => throw .infeasible
  | .feasible .. | .unknown => throw .unproved

end Tir.Optimize
