import Solver.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels graphlog_core.ops.smt

namespace Solver

abbrev Batch := Slice (Array U64 8#usize)

def Holds (v : Batch) (lane : Usize) (id : U32) : Prop :=
  ∃ a, v.val[id.val]? = some a ∧ ∃ x, a.val[lane.val]? = some x ∧ x ≠ 0#u64

def Valid (v : Batch) (ids : Slice U32) : Prop :=
  ∀ i (hi : i < ids.val.length), ids.val[i].val < v.val.length

theorem lane_lookup (v : Batch) (lane : Usize) (hlane : lane.val < 8)
    (id : U32) (hi : id.val < v.val.length) :
    ∃ a x, Slice.index_usize v (UScalar.cast .Usize id) = ok a ∧
      Array.index_usize a lane = ok x ∧ (Holds v lane id ↔ x ≠ 0#u64) := by
  let a := v.val[id.val]
  have ha : lane.val < a.val.length := by rw [a.property]; exact hlane
  refine ⟨a, a.val[lane.val], ?_, ?_, ?_⟩
  · simp [Slice.index_usize, hi, a]
  · simp [Array.index_usize, List.getElem?_eq_getElem ha]
  · simp [Holds, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem ha, a]

theorem all_asserted_suffix (v : Batch) (ids : Slice U32) (hv : Valid v ids)
    (lane : Usize) (hlane : lane.val < 8) (k : Usize) :
    ∃ b, eval.all_asserted_loop v ids lane k = ok b ∧
      (b = true ↔ ∀ i (hi : i < ids.val.length), k.val ≤ i → Holds v lane ids.val[i]) := by
  let len := Usize.ofNatCore ids.val.length (by have := ids.property; scalar_tac)
  have hl : core.slice.Slice.len ids = ok len := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len, len]
  have hlen : len.val = ids.val.length := by simp [len]
  generalize hrem : ids.val.length - k.val = rem
  induction rem generalizing k with
  | zero =>
    have hge : ¬ k < len := by scalar_tac
    refine ⟨true, ?_, ⟨by intros; omega, by intros; rfl⟩⟩
    unfold eval.all_asserted_loop
    rw [loop]
    simp only [eval.all_asserted_loop.body, hl, bind_tc_ok, if_neg hge]
  | succ n ih =>
    have hlt : k.val < ids.val.length := by omega
    have hlt' : k < len := by scalar_tac
    have hi : Slice.index_usize ids k = ok ids.val[k.val] := by
      simp [Slice.index_usize, hlt]; rfl
    obtain ⟨a,x,ha,hx,hh⟩ := lane_lookup v lane hlane _ (hv _ hlt)
    unfold eval.all_asserted_loop
    rw [loop]
    simp only [eval.all_asserted_loop.body, hl, bind_tc_ok, if_pos hlt', hi, lift]
    erw [ha]
    simp only [bind_tc_ok, hx]
    by_cases hz : x = 0#u64
    · exact ⟨false, by simp [hz], ⟨by simp, fun h => (hh.mp (h _ hlt le_rfl) hz).elim⟩⟩
    have hadd := UScalar.add_equiv k 1#usize
    split at hadd
    · rename_i next he
      have hn : next.val = k.val + 1 := by scalar_tac
      obtain ⟨b,hb,hiff⟩ := ih next (by omega)
      refine ⟨b, ?_, ?_⟩
      · simp only [if_neg hz, he, bind_tc_ok]
        exact hb
      · rw [hiff]
        constructor
        · intro h i hi hk
          by_cases eq : i = k.val
          · subst i; exact hh.mpr hz
          · exact h i hi (by omega)
        · intro h i hi hk; exact h i hi (by omega)
    · have := ids.property; scalar_tac
    · contradiction

theorem satisfies_lane_spec (v : Batch) (query : U32) (axs asm : Slice U32)
    (lane : Usize) (hl : lane.val < 8) (hq : query.val < v.val.length)
    (ha : Valid v axs) (hs : Valid v asm) :
    ∃ b, eval.satisfies_lane v query axs asm lane = ok b ∧
      (b = true ↔ Holds v lane query ∧
        (∀ i (hi : i < axs.val.length), Holds v lane axs.val[i]) ∧
        (∀ i (hi : i < asm.val.length), Holds v lane asm.val[i])) := by
  obtain ⟨a,x,hi,hx,hh⟩ := lane_lookup v lane hl query hq
  obtain ⟨b,hb,ib⟩ := all_asserted_suffix v axs ha lane hl 0#usize
  obtain ⟨c,hc,ic⟩ := all_asserted_suffix v asm hs lane hl 0#usize
  simp at ib ic
  simp only [eval.satisfies_lane, lift, bind_tc_ok, eval.all_asserted]
  erw [hi]
  simp only [bind_tc_ok, hx, hb, hc, hh, ← ib, ← ic]
  by_cases he : x = 0#u64 <;> cases b <;> cases c <;> simp [he]

def value (m : BitVec 32 → Bool) (l : cdcl.Lit) : Bool :=
  m (l.bv >>> 1) ^^ l.bv.getLsbD 0

theorem negate_value (m : BitVec 32 → Bool) (l : U32) :
    value m (l ^^^ 1#u32) = !value m l := by
  change (m ((l.bv ^^^ 1#32) >>> 1) ^^ (l.bv ^^^ 1#32).getLsbD 0) =
    !(m (l.bv >>> 1) ^^ l.bv.getLsbD 0)
  have h : (l.bv ^^^ 1#32) >>> 1 = l.bv >>> 1 := by
    ext i hi
    simp [BitVec.getElem_ushiftRight]
  rw [h]
  simp

theorem and_clauses_spec (m : BitVec 32 → Bool) (y l r : cdcl.Lit) :
    ∃ a b c d e f g, aig.and_clauses y l r = ok ((a,b),(c,d),(e,f,g)) ∧
      (((value m a || value m b) && (value m c || value m d) &&
        (value m e || value m f || value m g)) = true ↔
        value m y = (value m l && value m r)) := by
  simp only [aig.and_clauses, cdcl.Lit.negate, lift, bind_tc_ok]
  refine ⟨_, _, _, _, _, _, _, rfl, ?_⟩
  simp only [negate_value]
  cases value m y <;> cases value m l <;> cases value m r <;> decide

theorem matches_spec (e : SmtExpect) (v : SatResult) :
    SmtExpect.matches e v = ok true ↔
      (e = .Sat ∧ v = .Sat) ∨ ((e = .Unsat ∨ e = .Valid) ∧ v = .Unsat) := by
  cases e <;> cases v <;> simp [SmtExpect.matches]

end Solver

/-- info: 'Solver.lane_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solver.lane_lookup

/-- info: 'Solver.all_asserted_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solver.all_asserted_suffix

/-- info: 'Solver.satisfies_lane_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solver.satisfies_lane_spec

/-- info: 'Solver.negate_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solver.negate_value

/-- info: 'Solver.and_clauses_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Solver.and_clauses_spec

/-- info: 'Solver.matches_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solver.matches_spec
