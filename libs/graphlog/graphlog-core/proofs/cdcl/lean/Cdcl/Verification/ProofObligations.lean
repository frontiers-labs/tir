import Cdcl.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels graphlog_core.ops.smt.cdcl

namespace Cdcl

/-- Even literals are positive. An unassigned variable falsifies neither sign. -/
def Falsified (a : Slice I8) (l : U32) : Prop :=
  ∃ h : l.val / 2 < a.val.length,
    a.val[l.val / 2] = if l.val % 2 = 0 then (-1)#i8 else 1#i8

private theorem watch_value (a : Slice I8) (l : U32) (h : l.val / 2 < a.val.length) :
    ∃ b, simd_lit.lit_is_false l a = ok b ∧ (b = true ↔ Falsified a l) := by
  let v : U32 := ⟨l.bv >>> 1⟩
  have hs : (l >>> 1#i32) = ok v := rfl
  have hv : v.val = l.val / 2 := by
    change (l.bv >>> 1).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hi : (UScalar.cast .Usize v).val = l.val / 2 := (U32.cast_Usize_val_eq v).trans hv
  have hp : (l &&& 1#u32).val = l.val % 2 := by
    change (l.bv &&& 1#32).toNat = _
    rw [BitVec.toNat_and]
    exact Nat.and_one_is_mod _
  simp only [simd_lit.lit_is_false, hs, lift, Bind.bind, Aeneas.Std.bind_ok]
  have hzero : (l &&& 1#u32) = 0#u32 ↔ l.val % 2 = 0 :=
    ⟨fun e => hp.symm.trans (congrArg UScalar.val e),
     fun e => UScalar.eq_of_val_eq (hp.trans e)⟩
  by_cases he : l.val % 2 = 0 <;>
    simp [Slice.index_usize, hi, h, bne_iff_ne, hzero, he, Falsified]

/-- A scalar replacement scan stops at the first literal not falsified by the
    assignment. The end index certifies that the whole suffix is false. -/
theorem scalar_watch_spec (ls : Slice U32) (a : Slice I8)
    (valid : ∀ i (hi : i < ls.val.length), ls.val[i].val / 2 < a.val.length)
    (k : Usize) (hk : k.val ≤ ls.val.length) :
    ∃ j, simd_lit.scalar_find_non_false ls a k = ok j ∧
      k.val ≤ j.val ∧ j.val ≤ ls.val.length ∧
      (∀ i (hi : i < ls.val.length), k.val ≤ i → i < j.val → Falsified a ls.val[i]) ∧
      (∀ hj : j.val < ls.val.length, ¬ Falsified a ls.val[j.val]) := by
  let len := Usize.ofNatCore ls.val.length (by have := ls.property; scalar_tac)
  have hl : core.slice.Slice.len ls = ok len := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len, len]
  have hlen : len.val = ls.val.length := by simp [len]
  generalize hrem : ls.val.length - k.val = rem
  induction rem generalizing k with
  | zero =>
    have hge : ¬ k < len := by scalar_tac
    refine ⟨len, ?_, by omega, by omega, by intros; omega, by intros; omega⟩
    unfold simd_lit.scalar_find_non_false simd_lit.scalar_find_non_false_loop
    rw [loop]
    simp only [simd_lit.scalar_find_non_false_loop.body, hl, Bind.bind, Aeneas.Std.bind_ok, if_neg hge]
  | succ n ih =>
    have hlt : k.val < ls.val.length := by omega
    have hlt' : k < len := by scalar_tac
    have hi : Slice.index_usize ls k = ok ls.val[k.val] := by
      simp [Slice.index_usize, hlt]; rfl
    obtain ⟨b, hb, hf⟩ := watch_value a ls.val[k.val] (valid _ hlt)
    cases b with
    | false =>
      refine ⟨k, ?_, le_rfl, hk, by intros; omega, fun _ h => Bool.false_ne_true (hf.mpr h)⟩
      unfold simd_lit.scalar_find_non_false simd_lit.scalar_find_non_false_loop
      rw [loop]
      simp only [simd_lit.scalar_find_non_false_loop.body, hl, Bind.bind, Aeneas.Std.bind_ok,
        if_pos hlt', hi, hb, Bool.false_eq_true, ↓reduceIte]
    | true =>
      have hadd := UScalar.add_equiv k 1#usize
      split at hadd
      · rename_i next he
        have hn : next.val = k.val + 1 := by scalar_tac
        obtain ⟨j, hj, h1, h2, h3, h4⟩ := ih next (by omega) hl hlen (by omega)
        refine ⟨j, ?_, by omega, h2, ?_, h4⟩
        · unfold simd_lit.scalar_find_non_false simd_lit.scalar_find_non_false_loop at hj ⊢
          rw [loop]
          simp only [simd_lit.scalar_find_non_false_loop.body, hl, Bind.bind, Aeneas.Std.bind_ok,
            if_pos hlt', hi, hb, ↓reduceIte, he]
          exact hj
        · intro i hidx hlow hhigh
          by_cases eq : i = k.val
          · subst i; exact hf.mp rfl
          · exact h3 i hidx (by omega) hhigh
      · have := ls.property; scalar_tac
      · contradiction

end Cdcl
/-- info: 'Cdcl.scalar_watch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Cdcl.scalar_watch_spec
