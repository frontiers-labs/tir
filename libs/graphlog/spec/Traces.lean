import Audit

open Graphlog Lean

def verdict {p : Prop} : Answer p → String
  | .yes _ => "yes"
  | .no _ => "no"
  | .unknown => "unknown"

def lookupText : Lookup String → String
  | .unique v => v
  | .conflict => "conflict"
  | .absent => "absent"

def edges : List (Nat × Nat) := [(0,1), (0,2), (1,3), (2,3), (3,4), (4,1)]

def reachTrace (mask : Nat) : Json :=
  let active := (edges.zipIdx.filter fun (_, i) => mask.testBit i).map Prod.fst
  let rules := reachRules active
  let plan := joinPlan active
  let rounds := (List.range (active.length + 1)).map fun fuel =>
    let facts := run rules [0] fuel
    let joined := Nat.repeat plan.advance fuel [0]
    Json.mkObj [
      ("facts", toJson facts), ("join", toJson joined),
      ("closed", toJson (step rules facts == facts)),
      ("answer", toJson (verdict (ask rules [0] fuel 4)))]
  Json.mkObj [("edges", toJson active), ("rounds", toJson rounds)]

inductive Symbol where
  | wrap (width : Nat)
  | hash
  deriving DecidableEq

def equalityTrace (merge : Bool) (width : Nat) : Json :=
  let apps : List (App (Fin 6) Symbol) := [
    ⟨.wrap 32, [0], 2⟩, ⟨.wrap width, [1], 3⟩,
    ⟨.hash, [2], 4⟩, ⟨.hash, [3], 5⟩]
  let seeds : List (Fin 6 × Fin 6) := if merge then [(0,1)] else []
  let rules := eqRules apps
  let labels : List (Fin 6 × String) := [(4,"red"), (5,"blue")]
  let rounds := (List.range 4).map fun fuel =>
    let facts := run rules seeds fuel
    Json.mkObj [
      ("pairs", toJson (facts.map fun (x,y) => (x.val, y.val))),
      ("closed", toJson (step rules facts == facts)),
      ("answer", toJson (verdict (ask rules seeds fuel (4,5))))]
  Json.mkObj [
    ("merge", toJson merge), ("width", toJson width), ("rounds", toJson rounds),
    ("raw", toJson (lookupText (resolve (image labels [4])))),
    ("class", toJson (lookupText (resolve (byClass apps seeds labels 4))))]

namespace Demo
open Tir.Optimize

def costs (add mul : Nat) : Costs := [
  (.arg 0,0), (.arg 1,0), (.arg 2,0), (.constant 0,1), (.constant 2,1),
  (.addi,add), (.muli,mul), (.store 0,1)]

def ssaName (v : Tir.Value) : String :=
  match v.source with
  | .param n => ["%x","%p","%s"][n]?.getD "?"
  | .result n _ => s!"%{n}"

def args (op : Tir.Op) : String :=
  ", ".intercalate (op.operands.map fun (v,_) => ssaName v)

def listing (db : Tables) : List String :=
  let code : List (Instr × Tir.Op) := db .instructions
  let lines := code.zipIdx.map fun ((i, op), n) =>
    let sym := (signature i).symbol
    let body := match i with
      | .constant k => toString k
      | _ => args op
    s!"%{n} = {sym.dialect}.{sym.name} {body}"
  lines ++ (db .returns : List Tir.Op).map fun op => "return " ++ args op

def diagnostic : Failure → String
  | .openSnapshot => "Closure budget exhausted"
  | .cost (.missing _) => "Missing cost"
  | .cost (.conflict _) => "Conflicting costs"
  | .invalidSSA => "Invalid SSA"
  | .invalidRegion => "Invalid state chain or region"
  | .infeasible => "No feasible selection"
  | .unproved => "No proof of optimality"

def trace (db : Tables) (label : String) (rows : Costs) (budget : Nat) : IO Json := do
  let db := bindTable db .prices rows
  let (after, result) := runProgram db budget
  let total := result.toOption
  let status := match result with
    | .error e => diagnostic e
    | .ok _ => "Optimal"
  return Json.mkObj [
    ("label", toJson label), ("before", toJson (listing db)), ("after", toJson (listing after)),
    ("uses", toJson (α := List (Nat × Nat × Nat)) (after .uses)), ("total", toJson total),
    ("status", toJson status), ("budget", toJson budget),
    ("add", toJson (image rows [.addi])), ("mul", toJson (image rows [.muli]))]

def pipeline : IO (List Json) := do
  let .ok old := validate source | throw (IO.userError "Invalid source region")
  let base := costs 1 4
  let db := install (initial (costs 4 1)) old
  let (next, .ok _) := runProgram db 6 | throw (IO.userError "First compilation failed")
  let extra := { source with nodes := source.nodes ++ [⟨.constant 99, [], 8⟩] }
  let .ok dead := validate extra | throw (IO.userError "Invalid extra constant")
  return [← trace db "Cheap add" base 6, ← trace db "Cheap multiply" (costs 4 1) 6,
    ← trace next "Reprice" base 6, ← trace (install db dead) "Dead row" base 6,
    ← trace db "No price" (base.filter fun r => r.1 != .addi) 6,
    ← trace db "Conflicting prices" ((.addi,9) :: base) 6, ← trace db "Cutoff" base 1]

def diamonds : List Json :=
  [Tir.Case.good, .wrongType, .bypass, .wrongScope].map fun c =>
    let g := Tir.diamond c
    Json.mkObj [("valid", toJson g.check), ("dom", toJson ((List.range 4).map fun b =>
      (List.range 4).filter fun d => g.dominates d b))]

open Graphlog.Fixpoint in
def schedules : List (List (List (Option Nat))) :=
  let seed := group [(0, some 0), (2, some 9)]
  let ab := relax 0 1 2
  let bc := relax 1 2 3
  let schedules := [[[ab, bc], [ab, bc]], [[ab], [bc]], [[bc], [ab], [bc]]]
  schedules.map fun batches => (List.range (batches.length+1)).map fun k =>
    [0,1,2].map (execute (batches.take k) seed)
end Demo

namespace Engine
open Graphlog.Elaboration Graphlog.Lowering Graphlog.Frontier Graphlog.Parallel

abbrev SortId := Ground Nat Nat

structure Graph where
  vertex : SortId
  edges : Nat
  seen : Nat

def bindings (g : Graph) : List (Kernel.Binding Nat Nat) :=
  [⟨g.edges, ⟨[.var 0], [.var 0, .var 0]⟩, [g.vertex]⟩,
   ⟨g.seen, ⟨[.var 0], [.var 0]⟩, [g.vertex]⟩]

def clauses (g : Graph) : List (Clause SortId) :=
  let u := Term.var 0 g.vertex
  let v := Term.var 1 g.vertex
  [⟨[⟨g.seen, [u]⟩, ⟨g.edges, [u,v]⟩], ⟨g.seen, [v]⟩⟩]

def members (g : Graph) (facts : List Row) : List Nat :=
  ((facts.filter (·.table == g.seen)).flatMap Row.values).mergeSort

def record (g : Graph) (rules : List (Rule Row)) (c : Cursor Row) (v : Nat) : Json :=
  let base : Snapshot Row := ⟨v,c.facts⟩
  let jobs := pending c rules
  let split := (jobs.length + 1) / 2
  let additions := fun part => (members g (work base part).facts).filter fun x =>
    !(members g base.facts).contains x
  let done := Kernel.batch c rules v split
  let observe := fun (current : Snapshot Row) (r : Round base jobs) =>
    let out := Parallel.publish current r
    Json.mkObj [("version", toJson out.version), ("seen", toJson (members g out.facts))]
  Json.mkObj [("before", toJson (members g base.facts)), ("version", toJson v),
    ("left", toJson (additions (jobs.take split))), ("right", toJson (additions (jobs.drop split))),
    ("closed", toJson (decide (step rules c.facts ⊆ c.facts))),
    ("complete", observe base done), ("pending", observe base .pending),
    ("failed", observe base .failed), ("stale", observe {base with version := v+1} done)]

def execution (g : Graph) : IO Json := do
  let seed : List Row := ⟨g.seen, [0]⟩ :: edges.map fun (a,b) => ⟨g.edges,[a,b]⟩
  let some rules := Kernel.prepare (bindings g) (clauses g) seed
    | throw (IO.userError "Graph declaration did not elaborate")
  let bad := {g with vertex := .con 101 [99]}
  let mismatch := (Kernel.prepare (bindings g) (clauses bad) seed).isNone
  let mut cursor := start seed
  let mut rounds := #[]
  for v in [:rules.length+1] do
    rounds := rounds.push (record g rules cursor v)
    let jobs := pending cursor rules
    if jobs.isEmpty then break
    cursor := ((Kernel.plan rules).advance (v, cursor)).2
  return Json.mkObj [("rounds", toJson rounds), ("instances", toJson rules.length),
    ("ids", toJson [g.edges,g.seen]), ("rejectsMismatch", toJson mismatch)]

def traces : IO Json := do
  let graphs : List Graph := [⟨.con 101 [0], 7, 11⟩, ⟨.con 205 [3], 61, 43⟩]
  return toJson (← graphs.mapM execution)
end Engine

namespace Isel
open Tir.Reflection

deriving instance ToJson, FromJson for Extension
deriving instance ToJson, FromJson for Recipe

def sources : List Decl := [
  operation ⟨"builtin", "addi", []⟩ .add,
  operation ⟨"demo", "sum", []⟩ .add,
  operation ⟨"demo", "xor", []⟩ .xor,
  operation ⟨"builtin", "muli", []⟩ .mul]

def isa : List Decl := [
  instruction ⟨"riscv", "ADDI", []⟩ .add .signed,
  instruction ⟨"riscv", "XORI", []⟩ .xor .signed]

def display : Tir.Reflection.Term → String
  | .x => "x"
  | .rhs => "k"
  | .extended .signed => "sext₃₂(i₁₂)"
  | .extended .unsigned => "zext₃₂(i₁₂)"
  | .binary op a b =>
    let name := match op with | .add => "add" | .xor => "xor" | .mul => "mul"
    s!"{name}({display a}, {display b})"

def catalog (project : Decl → Option Tir.Reflection.Term) (decls : List Decl) : Json :=
  toJson (decls.map fun d => Json.mkObj [
    ("symbol", toJson (d.sig.symbol.dialect ++ "." ++ d.sig.symbol.name)),
    ("term", toJson ((project d).map display))])

/-- Recompute only in the spec audit. The consuming query takes a loaded rule table. -/
def loadRules (update : Bool) : IO (Json × List Recipe) := do
  let path := "isel-rules.json"
  let expected := synthesize sources isa
  let bundle := Json.mkObj [
    ("profile", toJson "rv32i-unflagged-i32-imm12-v1"),
    ("sources", catalog source? sources), ("targets", catalog target? isa),
    ("rules", toJson expected)]
  if update then IO.FS.writeFile path (bundle.pretty ++ "\n")
  let actual ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let rules ← IO.ofExcept (actual.getObjValAs? (List Recipe) "rules")
  unless actual == bundle && decide (rules = expected) do
    throw (IO.userError "Invalid or stale isel-rules.json")
  return (actual, rules)

def constants : List Int := [-2049, -2048, -1, 0, 7, 2047, 2048]

def run (rules : List Recipe) (src : Nat) (k : Int) (enabled : Bool) : Json :=
  let word := BitVec.ofInt 32 k
  let lhs := some (7 : BitVec 32)
  let result := do
    let s ← source? (← sources[src]?)
    s.eval lhs (some word) none
  let selection := cover rules src word enabled (fun _ => 1)
  let choices : List Json := match selection.exact with
    | .optimal rows _ _ => rows.filterMap fun (row : Candidate Slot Machine) => do
      let .instruction dst i := row.node | none
      let t ← target? (← isa[dst]?)
      return Json.mkObj [("id", toJson dst), ("bits", toJson i.toNat),
        ("result", toJson ((t.eval lhs none (some i)).map BitVec.toInt))]
    | .infeasible _ => []
    | .unknown | .feasible .. => []
  Json.mkObj [("source", toJson src), ("k", toJson k), ("enabled", toJson enabled),
    ("result", toJson (result.map BitVec.toInt)), ("choices", toJson choices)]

def traces (update : Bool) : IO Json := do
  let (bundle, rules) ← loadRules update
  let runs := (List.range sources.length).flatMap fun id =>
    constants.flatMap fun k => [false, true].map (run rules id k)
  return Json.mkObj [("bundle", bundle), ("constants", toJson constants), ("runs", toJson runs)]
end Isel

def examples (update : Bool) : IO Json := do
  let variants := [false, true].flatMap fun merge => [32, 64].map (equalityTrace merge)
  return Json.mkObj [
    ("engine", ← Engine.traces), ("isel", ← Isel.traces update), ("pipeline", toJson (← Demo.pipeline)), ("diamonds", toJson Demo.diamonds),
    ("schedules", toJson Demo.schedules), ("edges", toJson edges), ("graphs", toJson ((List.range (2 ^ edges.length)).map reachTrace)),
    ("variants", toJson variants)]

def main (args : List String) : IO Unit := do
  let mut sources := [("Traces", toJson (← IO.FS.readFile "Traces.lean")),
    ("Audit", toJson (← IO.FS.readFile "Audit.lean"))]
  for (m, _) in specImports do
    let path := (m.toString.replace "." "/") ++ ".lean"
    let label := m.toString.replace "Graphlog." ""
    sources := (label, toJson (← IO.FS.readFile path)) :: sources
  let json := ((← examples (args == ["--update"])).setObjVal! "source" (Json.mkObj sources)).compress
  let page ← IO.FS.readFile "index.html"
  let marker := "<script type=\"application/json\" id=\"lean\">"
  let [before, rest] := page.splitOn marker | throw (IO.userError "Missing Lean data block")
  let old :: tail := rest.splitOn "</script>" | throw (IO.userError "Malformed data block")
  let data := json.replace "<" "\\u003c"
  if old != data then
    unless args == ["--update"] do
      throw (IO.userError "Stale page. Run lake env lean --run Traces.lean --update")
    IO.FS.writeFile "index.html" (before ++ marker ++ data ++ "</script>" ++
      "</script>".intercalate tail)
  IO.println "Selection rules, Lean traces and embedded sources match."
