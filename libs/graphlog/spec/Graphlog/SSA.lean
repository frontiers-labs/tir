import Graphlog.Reach

namespace Tir

open Graphlog

structure BlockId where
  region : Nat
  index : Nat

inductive Definition where
  | param (index : Nat)
  | result (op index : Nat)

structure Value where
  block : BlockId
  source : Definition

/-- Type names stand for interned TIR types. Each operand records its expected type. -/
structure Op where
  operands : List (Value × String)
  results : List String

structure Edge where
  target : BlockId
  args : List Value

structure Block where
  params : List String
  ops : List Op
  successors : List Edge

/-- Block zero is the entry. List positions identify blocks and operations within their owner. -/
structure CFG where
  region : Nat
  blocks : List Block

def CFG.block? (g : CFG) (id : BlockId) : Option Block :=
  if id.region = g.region then g.blocks[id.index]? else none

/-- Only resolved successors contribute to reachability. The checker rejects all dangling edges. -/
def CFG.edges (g : CFG) : List (Nat × Nat) :=
  g.blocks.zipIdx.flatMap fun (b, i) =>
    b.successors.filterMap fun e => (g.block? e.target).map fun _ => (i, e.target.index)

private def reached (edges : List (Nat × Nat)) :=
  Nat.repeat (joinPlan edges).advance edges.length [0]

/-- Dominance requires a reachable use. Removing edges into the definition leaves
exactly the paths that bypass it, except when the definition is the entry. -/
def CFG.dominates (g : CFG) (d b : Nat) : Bool :=
  !g.blocks.isEmpty && decide (b ∈ reached g.edges) &&
    (d == 0 || !decide (b ∈ reached (g.edges.filter fun e => e.2 != d)))

/-- A walk records every visited block, most recent first, including repeated visits. -/
inductive Walk (edges : List (Nat × Nat)) : Nat → List Nat → Prop where
  | entry : Walk edges 0 [0]
  | step {x y : Nat} {xs : List Nat} :
      Walk edges x xs → (x, y) ∈ edges → Walk edges y (y :: xs)

private theorem bypass_iff (edges : List (Nat × Nat)) (d b : Nat) :
    d ≠ 0 ∧ Path (edges.filter fun e => e.2 != d) 0 b ↔
      ∃ xs, Walk edges b xs ∧ d ∉ xs := by
  constructor
  · rintro ⟨hne, path⟩
    induction path with
    | here => exact ⟨[0], .entry, by simp [hne]⟩
    | via _ edge ih =>
      obtain ⟨xs, walk, avoids⟩ := ih
      simp only [List.mem_filter, bne_iff_ne] at edge
      exact ⟨_, .step walk edge.1, by simp [avoids, Ne.symm edge.2]⟩
  · rintro ⟨xs, walk, avoids⟩
    induction walk with
    | entry => exact ⟨by simpa using avoids, .here⟩
    | step _ edge ih =>
      simp only [List.mem_cons, not_or] at avoids
      obtain ⟨hne, path⟩ := ih avoids.2
      exact ⟨hne, .via path (by simp [edge, Ne.symm avoids.1])⟩

theorem dominates_iff (g : CFG) (d b : Nat) :
    g.dominates d b ↔ g.blocks ≠ [] ∧ Path g.edges 0 b ∧
      ∀ xs, Walk g.edges b xs → d ∈ xs := by
  have bypass := not_congr (bypass_iff g.edges d b)
  simp [not_and] at bypass
  rw [← bypass]
  by_cases h : d = 0 <;> simp [CFG.dominates, reached, join_paths, and_assoc, h]

/-- Resolve a use immediately before operation `pos`. Parameters precede every operation. -/
private def CFG.typeAt? (g : CFG) (site pos : Nat) (v : Value) : Option String := do
  let b ← g.block? v.block
  let localDef := v.block.index == site
  guard (localDef || g.dominates v.block.index site)
  match v.source with
  | .param i => b.params[i]?
  | .result op i =>
    guard (!localDef || op < pos)
    let producer ← b.ops[op]?
    producer.results[i]?

/-- Each outgoing edge supplies all destination parameters in order. Even parallel
edges evaluate their own arguments at the end of the predecessor. -/
private def CFG.checkEdge (g : CFG) (site pos : Nat) (e : Edge) : Bool :=
  match g.block? e.target with
  | none => false
  | some dst => e.args.mapM (g.typeAt? site pos) == some dst.params

/-- Reject empty regions and unreachable blocks. Backedges obey the usual argument checks. -/
def CFG.check (g : CFG) : Bool :=
  let reachable := reached g.edges
  !g.blocks.isEmpty && g.blocks.zipIdx.all fun (b, i) =>
    decide (i ∈ reachable) &&
    (b.ops.zipIdx.all fun (op, pos) =>
      op.operands.all fun (v, ty) => g.typeAt? i pos v == some ty) &&
    b.successors.all (g.checkEdge i b.ops.length)

inductive Case where
  | good | wrongScope | wrongType | bypass
  deriving DecidableEq

/-- Both arms define result zero and pass it to the same join parameter. -/
def diamond (variant : Case) : CFG :=
  let result (i : Nat) : Value := ⟨⟨0, i⟩, .result 0 0⟩
  let arm (i : Nat) (ty : String) : Block :=
    ⟨[], [⟨[], [ty]⟩], [⟨⟨0, 3⟩, [result i]⟩]⟩
  let value : Value := match variant with
    | .wrongScope => ⟨⟨1, 3⟩, .param 0⟩
    | .bypass => result 1
    | _ => ⟨⟨0, 3⟩, .param 0⟩
  let entry : Block := ⟨[], [], [⟨⟨0, 1⟩, []⟩, ⟨⟨0, 2⟩, []⟩]⟩
  let join : Block := ⟨["i32"], [⟨[(value, "i32")], []⟩], []⟩
  let right := arm 2 (if variant = .wrongType then "i64" else "i32")
  ⟨0, [entry, arm 1 "i32", right, join]⟩

theorem diamond_check (variant : Case) :
    (diamond variant).check ↔ variant = .good := by
  cases variant <;> decide

end Tir
