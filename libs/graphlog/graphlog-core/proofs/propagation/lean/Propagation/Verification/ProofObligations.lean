import Propagation.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels graphlog_core.ops.smt.cdcl

namespace Propagation

abbrev Watches := alloc.vec.Vec (alloc.vec.Vec Watch)

def WatchesAt (ws : Watches) (a b : Lit) : Prop :=
  ∃ h : a.val < ws.val.length, Watch.mk b core.num.U32.MAX ∈ ws.val[a.val].val

def Holds (m : Nat → Bool) (l : Lit) : Prop :=
  (m (l.val / 2) ^^ ((l &&& 1#u32) != 0#u32)) = true

def BinaryModel (m : Nat → Bool) (ws : Watches) : Prop :=
  ∀ a b, WatchesAt ws a b → Holds m a ∨ Holds m b

private theorem watch_set (ws : Watches) (a b x y : Lit)
    (ha : a.val < ws.val.length) (hc : ws.val[a.val].val.length < Usize.max) :
    WatchesAt ⟨ws.val.set a.val ⟨ws.val[a.val].val ++ [Watch.mk b core.num.U32.MAX],
      by simp; omega⟩, by simpa using ws.property⟩ x y ↔
      WatchesAt ws x y ∨ (x = a ∧ y = b) := by
  by_cases hx : x = a
  · subst x
    simp [WatchesAt, ha]
  · have hn : x.val ≠ a.val := fun he => hx (UScalar.eq_of_val_eq he)
    simp [WatchesAt, hx, List.getElem_set_ne (Ne.symm hn)]

private theorem models_iff (before after : Watches) (a b : Lit)
    (he : ∀ x y, WatchesAt after x y ↔ WatchesAt before x y ∨
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)) (m : Nat → Bool) :
    BinaryModel m after ↔ BinaryModel m before ∧ (Holds m a ∨ Holds m b) := by
  constructor
  · intro h
    exact ⟨fun x y hp => h x y ((he x y).mpr (.inl hp)),
      h a b ((he a b).mpr (.inr (.inl ⟨rfl, rfl⟩)))⟩
  · rintro ⟨h, hab⟩ x y hxy
    rcases (he x y).mp hxy with hp | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h x y hp
    · exact hab
    · exact hab.symm

private theorem watch_index (v : Watches) (l : Lit)
    (hi : l.val < v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT (alloc.vec.Vec Watch)) v (UScalar.cast .Usize l) =
      ok (v.val[l.val], fun val => Slice.set v (UScalar.cast .Usize l) val) := by
  simp [alloc.vec.Vec.Insts.CoreOpsIndexIndexMut.index_mut,
    rust_primitives.sequence.seq_to_slice_mut,
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_unchecked_mut,
    rust_primitives.slice.slice_index_mut, Slice.index_mut_usize, Slice.index_usize, hi]
  rfl

private theorem watch_push (ws : Watches) (a b : Lit)
    (ha : a.val < ws.val.length) (hc : ws.val[a.val].val.length < Usize.max) :
    ∃ row,
      alloc.vec.Vec.push ws.val[a.val] (Watch.mk b INLINE_BIN) = ok row ∧
      ∀ x y, WatchesAt (Slice.set ws (UScalar.cast .Usize a) row) x y ↔
        WatchesAt ws x y ∨ (x = a ∧ y = b) := by
  refine ⟨⟨ws.val[a.val].val ++ [Watch.mk b core.num.U32.MAX], by simp; omega⟩, ?_, ?_⟩
  · simp [alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hc, INLINE_BIN]
  · intro x y
    simpa only [Slice.set, Slice.setAtNat, U32.cast_Usize_val_eq] using watch_set ws a b x y ha hc

private theorem bind_pair {A B C : Type} (a : A) (b : B) (k : A → B → RustM C) :
    (do let (v, w) ← ok (a, b); k v w) = k a b := by rfl

theorem add_binary_clause_spec (s : CdclSolver) (a b : Lit) (hne : a ≠ b)
    (ha : a.val < s.watches.val.length) (hb : b.val < s.watches.val.length)
    (hca : s.watches.val[a.val].val.length < Usize.max)
    (hcb : s.watches.val[b.val].val.length < Usize.max) :
    ∃ ws, CdclSolver.add_binary_clause s a b = ok { s with watches := ws } ∧
      (∀ x y, WatchesAt ws x y ↔ WatchesAt s.watches x y ∨
        (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
      (∀ m, BinaryModel m ws ↔ BinaryModel m s.watches ∧ (Holds m a ∨ Holds m b)) := by
  obtain ⟨row, push, first⟩ := watch_push s.watches a b ha hca
  let ws : Watches := Slice.set s.watches (UScalar.cast .Usize a) row
  have hb' : b.val < ws.val.length := by simpa [ws, Slice.set] using hb
  have hn : a.val ≠ b.val := fun he => hne (UScalar.eq_of_val_eq he)
  have hc : ws.val[b.val].val.length < Usize.max := by
    simpa [ws, Slice.set, Slice.setAtNat, U32.cast_Usize_val_eq, List.getElem_set_ne hn] using hcb
  obtain ⟨row', push', second⟩ := watch_push ws b a hb' hc
  let final : Watches := Slice.set ws (UScalar.cast .Usize b) row'
  have he : ∀ x y, WatchesAt final x y ↔ WatchesAt s.watches x y ∨
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x y
    rw [second, first, or_assoc]
  refine ⟨final, ?_, he, models_iff _ _ a b he⟩
  simp only [CdclSolver.add_binary_clause, Lit.index, bind_tc_ok]
  rw [watch_index s.watches a ha]
  erw [bind_pair]
  erw [push, bind_tc_ok]
  rw [watch_index ws b hb']
  erw [bind_pair]
  erw [push', bind_tc_ok]

/-- info: 'Propagation.add_binary_clause_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Propagation.add_binary_clause_spec
end Propagation
