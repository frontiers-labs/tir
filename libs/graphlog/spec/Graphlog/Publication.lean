import Graphlog.Materialize

namespace Tir.Optimize
open Graphlog

/-- The region is authoritative. Code, returns and uses are projections of it. -/
inductive Name where
  | nodes | roots | writes | instructions | returns | prices | uses
  deriving DecidableEq

def RowOf : Name → Type
  | .nodes => Row
  | .roots | .writes => Nat
  | .instructions => Instr × Op
  | .returns => Op
  | .prices => Instr × Nat
  | .uses => Nat × Nat × Nat

abbrev Tables := Database RowOf

def install (db : Tables) (checked : Checked) : Tables :=
  let out := checked.val
  let uses := (List.range out.code.length).flatMap fun k =>
    (usesOf out k).map fun site => (k,site)
  let db := bindTable db .nodes out.region.nodes
  let db := bindTable db .roots out.region.yields
  let db := bindTable db .writes out.region.writes
  let db := bindTable db .instructions out.code
  let db := bindTable db .returns [out.returns]
  bindTable db .uses uses

def readRegion (db : Tables) : Region := ⟨db .nodes, db .roots, db .writes⟩

theorem next_input (db : Tables) (g : Checked) :
    readRegion (install db g) = g.val.region := by simp [readRegion, install, bindTable]

theorem installed_code (db : Tables) (g : Checked) :
    install db g .instructions = g.val.code := by simp [install, bindTable]

theorem prices_preserved (db : Tables) (g : Checked) :
    install db g .prices = db .prices := by simp [install, bindTable]

theorem installed_use (db : Tables) (g : Checked) (k op slot : Nat) :
    (k,op,slot) ∈ (install db g .uses : List (Nat × Nat × Nat)) ↔
      k < g.val.code.length ∧ (op,slot) ∈ usesOf g.val k := by
  simp only [install, read_bound]
  change (k,op,slot) ∈ (List.range g.val.code.length).flatMap (fun n =>
    (usesOf g.val n).map (Prod.mk n)) ↔ _
  simp [List.mem_flatMap]

/-- On failure the diagnostic is retained by the caller and all old tables survive. -/
private def commit (db : Tables) (result : Except Failure (Checked × Nat)) : Tables :=
  publish db (result.map fun r => install db r.1)

theorem reject_atomic (db : Tables) (e : Failure) : commit db (.error e) = db := rfl

theorem no_stale_uses (old new : Checked) (db : Tables) :
    install (install db old) new = install db new := by
  funext t
  cases t <;> simp [install, bindTable]

def initial (costs : Costs) : Tables :=
  bindTable (fun _ => []) .prices costs

def runProgram (db : Tables) (budget : Nat) : Tables × Except Failure Nat :=
  let result := Program.eval meaning compile ⟨readRegion db, db .prices, budget⟩
  (commit db result, result.map Prod.snd)

theorem failed_run (db : Tables) (budget : Nat) (e : Failure)
    (h : (runProgram db budget).2 = .error e) : (runProgram db budget).1 = db := by
  unfold runProgram at *
  generalize Program.eval meaning compile ⟨readRegion db, db .prices, budget⟩ = result at *
  cases result with
  | error => rfl
  | ok r => contradiction


end Tir.Optimize
