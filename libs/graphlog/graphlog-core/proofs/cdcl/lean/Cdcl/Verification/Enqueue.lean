import Cdcl.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels graphlog_core.ops.smt.cdcl

namespace Cdcl

private theorem vec_index_usize {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i = ok v.val[i.val] := by
  simp [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
    rust_primitives.slice.slice_index, rust_primitives.slice.slice_length,
    Slice.len, Slice.index_usize, hi]

private theorem vec_index_mut_usize {T : Type} (v : alloc.vec.Vec T) (i : Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT T) v i =
      ok (v.val[i.val], fun val => Slice.set v i val) := by
  simp [alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut,
    rust_primitives.sequence.seq_to_slice_mut,
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_unchecked_mut,
    rust_primitives.slice.slice_index_mut, Slice.index_mut_usize, Slice.index_usize, hi]
  rfl

private def variableOf (l : Lit) : Var := ⟨l.bv >>> 1⟩

private theorem var_eq (l : Lit) : Lit.var l = ok (variableOf l) := by rfl

private theorem index_eq (l : Lit) :
    (UScalar.cast .Usize (variableOf l)).val = l.val / 2 := by
  rw [U32.cast_Usize_val_eq]
  change (l.bv >>> 1).toNat = l.bv.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem lit_value_spec (s : CdclSolver) (l : Lit) (h : l.val / 2 < s.assign.val.length) :
    CdclSolver.lit_value s l =
      ok (decide (s.assign.val[l.val / 2] > 0#i8) ^^ ((l &&& 1#u32) != 0#u32)) := by
  simp only [CdclSolver.lit_value, var_eq, bind_tc_ok, CdclSolver.value, Var.index]
  rw [vec_index_usize _ _ (by rw [index_eq]; exact h)]
  simp only [Lit.is_negated, lift, index_eq, bind_tc_ok]

theorem value_lit_spec (s : CdclSolver) (l : Lit) (h : l.val / 2 < s.assign.val.length) :
    CdclSolver.value_lit s l =
      ok (if s.assign.val[l.val / 2] = 0#i8 then core.option.Option.None
          else core.option.Option.Some
            (decide (s.assign.val[l.val / 2] > 0#i8) ^^ ((l &&& 1#u32) != 0#u32))) := by
  simp only [CdclSolver.value_lit, var_eq, bind_tc_ok, Var.index]
  rw [vec_index_usize _ _ (by rw [index_eq]; exact h)]
  simp only [Lit.is_negated, lift, index_eq, bind_tc_ok]
  split <;> rfl

theorem enqueue_assigned (s : CdclSolver) (l : Lit) (r : Reason)
    (h : l.val / 2 < s.assign.val.length) (ha : s.assign.val[l.val / 2] ≠ 0#i8) :
    CdclSolver.enqueue s l r =
      ok (decide (s.assign.val[l.val / 2] > 0#i8) ^^ ((l &&& 1#u32) != 0#u32), s) := by
  simp only [CdclSolver.enqueue, value_lit_spec s l h, if_neg ha, bind_tc_ok]
  split <;> simp_all

theorem enqueue_unassigned (s : CdclSolver) (l : Lit) (r : Reason)
    (h : l.val / 2 < s.assign.val.length) (ha : s.assign.val[l.val / 2] = 0#i8)
    (hl : l.val / 2 < s.level.val.length) (hr : l.val / 2 < s.reason.val.length)
    (ht : s.trail.val.length < Usize.max) (hd : s.trail_lim.val.length < 2 ^ 32) :
    CdclSolver.enqueue s l r = ok (true, { s with
      assign := ⟨s.assign.val.set (l.val / 2) (if (l &&& 1#u32) != 0#u32 then (-1)#i8 else 1#i8),
        by simpa using s.assign.property⟩
      level := ⟨s.level.val.set (l.val / 2) (U32.ofNatCore s.trail_lim.val.length hd),
        by simpa using s.level.property⟩
      reason := ⟨s.reason.val.set (l.val / 2) r, by simpa using s.reason.property⟩
      trail := ⟨s.trail.val ++ [l], by simp; omega⟩ }) := by
  let d := Usize.ofNatCore s.trail_lim.val.length (by have := s.trail_lim.property; scalar_tac)
  have len : alloc.vec.Vec.len s.trail_lim = ok d := by
    simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, Slice.len, d]
  have cast : UScalar.cast .U32 d = U32.ofNatCore s.trail_lim.val.length hd := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    simpa [d] using hd
  have push : alloc.vec.Vec.push s.trail l = ok ⟨s.trail.val ++ [l], by simp; omega⟩ := by
    simp [alloc.vec.Vec.push, rust_primitives.sequence.seq_push, ht]
  simp only [CdclSolver.enqueue, value_lit_spec s l h, if_pos ha, bind_tc_ok, var_eq,
    Var.index, Lit.is_negated, lift, CdclSolver.decision_level, len, cast, push]
  rw [vec_index_mut_usize s.assign _ (by rw [index_eq]; exact h),
      vec_index_mut_usize s.level _ (by rw [index_eq]; exact hl),
      vec_index_mut_usize s.reason _ (by rw [index_eq]; exact hr)]
  split <;> simp only [bind_tc_ok, Slice.set, index_eq] <;> rfl

/-- info: 'Cdcl.lit_value_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cdcl.lit_value_spec

/-- info: 'Cdcl.value_lit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cdcl.value_lit_spec

/-- info: 'Cdcl.enqueue_assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cdcl.enqueue_assigned

/-- info: 'Cdcl.enqueue_unassigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cdcl.enqueue_unassigned

end Cdcl
