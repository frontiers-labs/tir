import Execution.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels graphlog_core

namespace Execution

private theorem clone_words (xs : List U32) :
    xs.mapM core.U32.Insts.CoreCloneClone.clone = ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons, ih]; rfl

private theorem zero_regs (n : Usize) :
    ∃ regs : alloc.vec.Vec U32, alloc.vec.from_elem core.U32.Insts.CoreCloneClone 0#u32 n =
      ok regs ∧ regs.val = List.replicate n.val 0#u32 := by
  unfold alloc.vec.from_elem rust_primitives.sequence.seq_create
  split
  · exact ⟨_, rfl, by simp_all [Slice.new]⟩
  · rw [clone_words]
    have hn : n.val ≤ Usize.max := by scalar_tac
    simp [hn, ← List.replicate_succ', Nat.sub_add_cancel (show 1 ≤ n.val by omega)]

private theorem copy_words (dest src : Slice U32) (h : dest.length = src.length) :
    core.slice.Slice.copy_from_slice core.U32.Insts.CoreMarkerCopy dest src = ok src := by
  unfold core.slice.Slice.copy_from_slice rust_primitives.slice.slice_clone_from_slice
  rw [if_pos h]
  simp only [core.U32.Insts.CoreMarkerCopy]
  split <;> rename_i he <;> rw [clone_words] at he <;> cases he
  rfl

theorem schedule_registers_spec (count : U32) (args : Slice U32)
    (fits : args.val.length ≤ count.val) :
    ∃ regs : alloc.vec.Vec U32, vm.schedule_registers count args = ok regs ∧
      regs.val = args.val ++ List.replicate (count.val - args.val.length) 0#u32 := by
  obtain ⟨regs, init, zeros⟩ := zero_regs (UScalar.cast .Usize count)
  rw [U32.cast_Usize_val_eq] at zeros
  simp only [vm.schedule_registers, lift, init, core.slice.Slice.len,
    rust_primitives.slice.slice_length, bind_tc_ok]
  simp [alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut,
    rust_primitives.sequence.seq_to_slice_mut, core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_slice_mut, Slice.subslice, bind_tc_ok]
  have bound : args.val.length ≤ regs.val.length := by simpa [zeros] using fits
  rw [if_pos bound, bind_tc_ok, copy_words, bind_tc_ok]
  · refine ⟨_, rfl, ?_⟩
    simp [List.setSlice!, zeros, min_eq_left fits, List.drop_replicate]
  · simp [min_eq_left bound]

end Execution

/-- info: 'Execution.schedule_registers_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Execution.schedule_registers_spec
