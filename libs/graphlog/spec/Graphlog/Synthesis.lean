import Graphlog.Reflection
import Graphlog.Extraction

namespace Tir.Reflection

open Graphlog Semantics

/-- Replace a source constant with a target immediate decoder. Fail closed on
a target-only leaf in a source term. -/
def Term.bindImm (m : Extension) : Term → Option Term
  | .x => some .x
  | .rhs => some (.extended m)
  | .extended _ => none
  | .binary op a b => return .binary op (← a.bindImm m) (← b.bindImm m)

theorem bindImm_sound (m : Extension) (x : Word 32) (i : BitVec 12) (s t : Term)
    (h : s.bindImm m = some t) :
    s.eval x (some (m.expand i)) none = t.eval x none (some i) := by
  induction s generalizing t with
  | binary op a b ia ib =>
    simp [Term.bindImm, Option.bind_eq_some_iff] at h
    obtain ⟨l, hl, r, hr, rfl⟩ := h
    simp [Term.eval, ia l hl, ib r hr]
  | _ => simp [Term.bindImm] at h <;> subst t <;> rfl

/-- IDs index the two immutable declaration lists bound to this artifact. -/
structure Recipe where
  source : Nat
  target : Nat
  decoder : Extension
  deriving DecidableEq, Repr

private def offers (sources : List Decl) : List (Term × Nat × Extension) :=
  (List.range sources.length).flatMap fun id =>
    [Extension.signed, .unsigned].filterMap fun m => do
      let s ← source? (← sources[id]?)
      return (← s.bindImm m, id, m)

private def targets (isa : List Decl) : List (Term × Nat) :=
  (List.range isa.length).filterMap fun id => do
    return (← target? (← isa[id]?), id)

/-- Offline equijoin on complete symbolic results. Names never enter the join key. -/
def synthesize (sources isa : List Decl) : List Recipe :=
  (matchRows (offers sources) (targets isa)).map fun (_, (src, m), dst) => ⟨src, dst, m⟩

/-- Runtime applicability. Truncation alone does not establish encodability. -/
def Recipe.encode (r : Recipe) (rv32i : Bool) (k : BitVec 32) : Option (BitVec 12) :=
  if rv32i ∧ r.decoder.expand (k.setWidth 12) = k then some (k.setWidth 12) else none

/-- Every structural match in this profile appears, even with arbitrary client symbols. -/
theorem synthesize_complete {sources isa : List Decl} {a b : Nat} {op instr : Decl}
    {s t : Term} {m : Extension} (src : sources[a]? = some op) (dst : isa[b]? = some instr)
    (hs : source? op = some s) (ht : target? instr = some t) (matchKey : s.bindImm m = some t) :
    ⟨a, b, m⟩ ∈ synthesize sources isa := by
  refine List.mem_map.mpr ⟨(t, (a, m), b), mem_matchRows.mpr ⟨?_, ?_⟩, rfl⟩
  · refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (List.getElem?_eq_some_iff.mp src).choose,
      List.mem_filterMap.mpr ⟨m, ?_, ?_⟩⟩
    · cases m <;> simp
    · simp [src, hs, matchKey]
  · refine List.mem_filterMap.mpr ⟨b, List.mem_range.mpr (List.getElem?_eq_some_iff.mp dst).choose, ?_⟩
    simp [dst, ht]

theorem synthesize_sound {sources isa : List Decl} {r : Recipe} {enabled : Bool}
    {k : BitVec 32} {i : BitVec 12} (x : Word 32)
    (member : r ∈ synthesize sources isa) (used : r.encode enabled k = some i) :
    enabled = true ∧ ∃ s t,
      (sources[r.source]?.bind source?) = some s ∧
      (isa[r.target]?.bind target?) = some t ∧
      Refines (s.eval x (some k) none) (t.eval x none (some i)) := by
  rcases List.mem_map.mp member with ⟨⟨key, ⟨src, m⟩, dst⟩, joined, rfl⟩
  obtain ⟨left, right⟩ := mem_matchRows.mp joined
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp left
  obtain ⟨mode, _, eq⟩ := List.mem_filterMap.mp hj
  simp [Option.bind_eq_some_iff] at eq
  obtain ⟨op, hop, s, hs, u, hu, rfl, rfl, rfl⟩ := eq
  simp [targets, Option.bind_eq_some_iff] at right
  simp [Recipe.encode] at used
  obtain ⟨_, _, instr, hi, t, ht, rfl, rfl⟩ := right
  obtain ⟨⟨enabled, fits⟩, rfl⟩ := used
  refine ⟨enabled, s, t, ?_, ?_, ?_⟩
  · simp [hop, hs]
  · simp [hi, ht]
  · intro _
    simpa only [fits] using bindImm_sound mode x (k.setWidth 12) s _ hu

/-- A directed offer belongs to the source root. Its child is an external input.
There is no equality edge between the source and the offered instruction. -/
inductive Slot where
  | root | input
  deriving DecidableEq

inductive Machine where
  | argument
  | instruction (target : Nat) (bits : BitVec 12)
  deriving DecidableEq

def cover (rules : List Recipe) (src : Nat) (k : BitVec 32) (enabled : Bool)
    (cost : Nat → Nat) : Problem Slot Machine :=
  let offers := rules.filterMap fun r => do
    guard (r.source == src)
    let i ← r.encode enabled k
    return Candidate.mk Slot.root (Machine.instruction r.target i) [.input]
  ⟨⟨.input, .argument, []⟩ :: offers, [.root],
    fun | .argument => 0 | .instruction dst _ => cost dst, fun _ => true⟩

/-- This is the engine obligation even for a rule bundle obtained outside Lean. -/
theorem selected_rule {rules : List Recipe} {src : Nat} {k : BitVec 32} {enabled : Bool}
    {cost : Nat → Nat} {rows : List (Candidate Slot Machine)}
    (valid : (cover rules src k enabled cost).valid rows) :
    ∃ r ∈ rules, ∃ i, r.source = src ∧ r.encode enabled k = some i ∧
      ⟨.root, .instruction r.target i, [.input]⟩ ∈ rows := by
  obtain ⟨row, mem, owner⟩ := List.mem_map.mp (valid.2.2.2.1 (by simp [cover] : Slot.root ∈ _))
  have offer := valid.1 mem
  simp [cover, Option.bind_eq_some_iff] at offer
  rcases offer with rfl | ⟨r, hr, h⟩
  · contradiction
  obtain ⟨guarded, i, encoded, rfl⟩ := h
  exact ⟨r, hr, i, by simpa [guard] using guarded, encoded, mem⟩

end Tir.Reflection
