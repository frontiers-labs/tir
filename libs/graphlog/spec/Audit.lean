import Lean
import Graphlog

open Lean

/-- Adding a dependency to the spec requires an explicit change to this boundary. -/
def specImports : List (Name × List Name) := [
  (`Graphlog.Elaboration, [`Std]),
  (`Graphlog.Lowering, [`Graphlog.Closure]),
  (`Graphlog.Parallel, [`Graphlog.Closure]),
  (`Graphlog.Frontier, [`Graphlog.Saturation]),
  (`Graphlog.Patterns, [`Graphlog.Lowering, `Graphlog.Frontier]),
  (`Graphlog.Kernel, [`Graphlog.Plan, `Graphlog.Elaboration, `Graphlog.Lowering, `Graphlog.Frontier, `Graphlog.Parallel]),
  (`Graphlog.Closure, [`Std]),
  (`Graphlog.Relation, [`Std]),
  (`Graphlog.Plan, [`Graphlog.Closure]),
  (`Graphlog.Observe, [`Graphlog.Closure]),
  (`Graphlog.Congruence, [`Graphlog.Closure]),
  (`Graphlog.Classes, [`Graphlog.Congruence, `Graphlog.Relation]),
  (`Graphlog.Reach, [`Graphlog.Plan, `Graphlog.Relation]),
  (`Graphlog.Database, [`Graphlog.Relation]),
  (`Graphlog.Program, [`Std]),
  (`Graphlog.Fixpoint, [`Std]),
  (`Graphlog.Merge, [`Graphlog.Fixpoint, `Graphlog.Relation]),
  (`Graphlog.Rules, [`Graphlog.Fixpoint, `Graphlog.Closure]),
  (`Graphlog.Saturation, [`Graphlog.Congruence]),
  (`Graphlog.Selection, [`Std]),
  (`Graphlog.Extraction, [`Graphlog.Database, `Graphlog.Selection]),
  (`Graphlog.SSA, [`Graphlog.Reach]),
  (`Graphlog.Behavior, [`Std]),
  (`Graphlog.Schema, [`Graphlog.Database, `Graphlog.Behavior, `Graphlog.SSA]),
  (`Graphlog.Reflection, [`Graphlog.Schema, `Graphlog.Semantics]),
  (`Graphlog.Synthesis, [`Graphlog.Reflection, `Graphlog.Extraction]),
  (`Graphlog.Semantics, [`Graphlog.Program]),
  (`Graphlog.Optimize, [`Graphlog.Patterns, `Graphlog.Extraction, `Graphlog.Program, `Graphlog.Schema, `Graphlog.Reach]),
  (`Graphlog.Materialize, [`Graphlog.Optimize]),
  (`Graphlog.Publication, [`Graphlog.Materialize]),
  (`Graphlog.Contract, [`Graphlog.Publication]),
  (`Graphlog, [`Graphlog.Kernel, `Graphlog.Classes, `Graphlog.Merge, `Graphlog.Observe, `Graphlog.Contract,
    `Graphlog.Rules, `Graphlog.Synthesis])]

/-- Compiler schemas and external proofs live downstream of the generic engine. -/
def clients : List Name := [
  `Graphlog.SSA, `Graphlog.Schema, `Graphlog.Reflection, `Graphlog.Synthesis,
  `Graphlog.Semantics, `Graphlog.Optimize, `Graphlog.Materialize,
  `Graphlog.Publication, `Graphlog.Contract]

run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if `Graphlog |>.isPrefixOf m then
      unless (specImports.map Prod.fst).contains m do throwError "Unclassified module {m}"
  for (m, deps) in specImports do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let imports := env.header.moduleData[idx.toNat]!.imports
    for dep in imports.map (·.module) do
      if m != `Graphlog && !clients.contains m && clients.contains dep then
        throwError "Engine imports client module {m} → {dep}"
      unless dep == `Init || deps.contains dep do throwError "Unexpected import {m} → {dep}"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless `Graphlog |>.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    if (`Tir).isPrefixOf name && !clients.contains env.header.moduleNames[idx.toNat]! then
      throwError "TIR declaration {name} in generic engine"
    if info.isUnsafe then continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} uses {ax}"
  logInfo "Checked Graphlog imports and axiom dependencies."
