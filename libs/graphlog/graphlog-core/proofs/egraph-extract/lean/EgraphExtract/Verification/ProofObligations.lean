import EgraphExtract.Extraction.Types
import EgraphExtract.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels

namespace EgraphExtract

open graphlog_core

private theorem u32_sub_one_max :
    (core.num.U32.MAX - 1#u32) = ok (U32.ofNatCore (U32.max - 1) (by scalar_tac)) := by
  have hmax : core.num.U32.MAX.val = U32.max := by
    simp [core.num.U32.MAX, U32.rMax, U32.max]
    scalar_tac
  have h1 : (1#u32).val = 1 := by scalar_tac
  have hpos : 1 ≤ U32.max := by scalar_tac
  have h := UScalar.sub_equiv (ty := .U32) core.num.U32.MAX 1#u32
  cases heq : core.num.U32.MAX - 1#u32 with
  | ok out =>
    simp only [heq] at h
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    have hval : (U32.ofNatCore (U32.max - 1) (by scalar_tac)).val = U32.max - 1 := by simp
    rw [hval]
    omega
  | fail e =>
    simp only [heq] at h
    omega
  | div => simp [heq] at h

theorem max_finite_cost_eq :
    ops.egraph.MAX_FINITE_COST = ok (U32.ofNatCore (U32.max - 1) (by scalar_tac)) := by
  unfold ops.egraph.MAX_FINITE_COST
  exact u32_sub_one_max

/-- `cap_cost` never panics, always produces a value strictly below the `u32::MAX`
    infinity sentinel, and acts as the identity on all finite costs `≤ u32::MAX - 1`. -/
theorem cap_cost_spec (c : U32) :
    ∃ r, ops.egraph.cap_cost c = ok r ∧
      r.val = min c.val (U32.max - 1) ∧
      r.val < U32.max := by
  unfold ops.egraph.cap_cost
  rw [max_finite_cost_eq]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  let cap : U32 := U32.ofNatCore (U32.max - 1) (by scalar_tac)
  have hcap : cap.val = U32.max - 1 := by simp [cap]
  have hc : c.val ≤ U32.max := by scalar_tac
  have hpos : 0 < U32.max := by scalar_tac
  by_cases hgt : c > cap
  · refine ⟨cap, by simp [cap, hgt], ?_, ?_⟩
    · have : c.val > cap.val := hgt
      omega
    · omega
  · refine ⟨c, by simp [cap, hgt], ?_, ?_⟩
    · have : ¬ (c.val > cap.val) := hgt
      omega
    · have : ¬ (c.val > cap.val) := hgt
      omega

/-- `sat_add_cost` saturates at `MAX_FINITE_COST = u32::MAX - 1`, never wrapping
    and never colliding with the `u32::MAX` unreachable sentinel. -/
theorem sat_add_cost_spec (a b : U32) :
    ∃ r, ops.egraph.sat_add_cost a b = ok r ∧
      r.val = min (a.val + b.val) (U32.max - 1) ∧
      r.val < U32.max := by
  unfold ops.egraph.sat_add_cost
  have hbound : min (a.val + b.val) U32.max < 2 ^ UScalarTy.U32.numBits := by scalar_tac
  have hs : core.num.U32.saturating_add a b =
      ok (U32.ofNatCore (min (a.val + b.val) U32.max) hbound) := by
    simp only [core.num.U32.saturating_add, rust_primitives.arithmetic.saturating_add_u32,
      UScalar.saturating_add]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    have hlt : min (UScalar.max UScalarTy.U32) (a.val + b.val) < 2 ^ UScalarTy.U32.numBits := by
      scalar_tac
    have h1 : (UScalar.mk (BitVec.ofNat UScalarTy.U32.numBits (min (UScalar.max UScalarTy.U32) (a.val + b.val))) : U32).val =
        min (UScalar.max UScalarTy.U32) (a.val + b.val) := by
      change (BitVec.ofNat UScalarTy.U32.numBits (min (UScalar.max UScalarTy.U32) (a.val + b.val))).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have h2 : (U32.ofNatCore (min (a.val + b.val) U32.max) hbound).val =
        min (a.val + b.val) U32.max := by simp
    rw [h1, h2]
    have hmeq : UScalar.max UScalarTy.U32 = U32.max := by scalar_tac
    rw [hmeq, Nat.min_comm]
  rw [hs]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨r, hr, hval, hlt⟩ :=
    cap_cost_spec (U32.ofNatCore (min (a.val + b.val) U32.max) hbound)
  refine ⟨r, hr, ?_, hlt⟩
  have h2 : (U32.ofNatCore (min (a.val + b.val) U32.max) hbound).val =
      min (a.val + b.val) U32.max := by simp
  rw [h2] at hval
  omega

theorem sat_add_cost_comm (a b : U32) :
    ops.egraph.sat_add_cost a b = ops.egraph.sat_add_cost b a := by
  obtain ⟨r1, h1, hv1, _⟩ := sat_add_cost_spec a b
  obtain ⟨r2, h2, hv2, _⟩ := sat_add_cost_spec b a
  rw [h1, h2]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  omega

theorem sat_add_cost_mono {a₁ a₂ b₁ b₂ : U32} (ha : a₁.val ≤ a₂.val) (hb : b₁.val ≤ b₂.val) :
    ∃ r₁ r₂, ops.egraph.sat_add_cost a₁ b₁ = ok r₁ ∧
      ops.egraph.sat_add_cost a₂ b₂ = ok r₂ ∧
      r₁.val ≤ r₂.val := by
  obtain ⟨r₁, h₁, hv₁, _⟩ := sat_add_cost_spec a₁ b₁
  obtain ⟨r₂, h₂, hv₂, _⟩ := sat_add_cost_spec a₂ b₂
  refine ⟨r₁, r₂, h₁, h₂, by omega⟩

/-- A constructor contributes its base cost and each argument's cost, with
    saturation at the largest finite value. -/
private def total (base : U32) (args : List U32) : RustM U32 :=
  args.foldlM ops.egraph.sat_add_cost base

private theorem total_spec (base : U32) (args : List U32) (hb : base.val < U32.max) :
    ∃ r, total base args = ok r ∧ r.val = min (base.val + (args.map UScalar.val).sum) (U32.max - 1) := by
  induction args generalizing base with
  | nil => exact ⟨base, rfl, by simp; omega⟩
  | cons c cs ih =>
    obtain ⟨v, hv, hv', hlt⟩ := sat_add_cost_spec base c
    obtain ⟨r, hr, hr'⟩ := ih v hlt
    refine ⟨r, ?_, ?_⟩
    · simp only [total, List.foldlM_cons, hv, bind_tc_ok]
      exact hr
    · simp only [List.map_cons, List.sum_cons]
      omega

/-- A child edge decreases cost, or at equal cost decreases the assignment
    order. This rules out cycles even through equal-cost refinements. -/
def Earlier (x y : Nat × Nat) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

/-- A minimum-cost constructor can skip readiness only when every argument
    is strictly cheaper. Saturation and zero cost both require a prior winner. -/
theorem winner_descent (cost target : U32) (args : List U32)
    (hrow : (do let b ← ops.egraph.cap_cost cost; total b args) = ok target) :
    ∃ ready, ops.egraph.requires_ready_children cost target = ok ready ∧
      ∀ arg ∈ args, ∀ child : U32, child.val ≤ arg.val → child.val < U32.max →
        ∀ index parent : Nat, (ready = true → index < parent) →
          Earlier (child.val, index) (target.val, parent) := by
  obtain ⟨b, hb, hb', hlt⟩ := cap_cost_spec cost
  obtain ⟨t, ht, ht'⟩ := total_spec b args hlt
  simp only [hb, bind_tc_ok, ht, ok.injEq] at hrow
  subst t
  unfold ops.egraph.requires_ready_children
  rw [max_finite_cost_eq]
  simp only [bind_tc_ok]
  have hc : (U32.ofNatCore (U32.max - 1) (by scalar_tac)).val = U32.max - 1 := by simp
  split
  · refine ⟨true, rfl, ?_⟩
    intro arg hin child harg hfinite
    have bound := List.single_le_sum (fun x _ => Nat.zero_le _) arg.val (List.mem_map_of_mem (f := UScalar.val) hin)
    intro index parent h
    have := h rfl
    simp only [Earlier]; omega
  · rename_i hn
    refine ⟨_, rfl, ?_⟩
    intro arg hin child harg hfinite
    have bound := List.single_le_sum (fun x _ => Nat.zero_le _) arg.val (List.mem_map_of_mem (f := UScalar.val) hin)
    have hpos : cost.val ≠ 0 := fun h => hn (UScalar.eq_of_val_eq h)
    intro index parent h
    simp only [Earlier]
    by_cases he : child.val = target.val
    · exact Or.inr ⟨he, h (decide_eq_true (UScalar.eq_of_val_eq (by omega)))⟩
    · omega

theorem no_winner_cycle (x : Nat × Nat) : ¬ Relation.TransGen Earlier x x := by
  have strict (y : Nat × Nat) (h : Relation.TransGen Earlier x y) : Earlier x y := by
    induction h with
    | single e => exact e
    | tail _ e ih => unfold Earlier at *; omega
  intro h
  have := strict x h
  unfold Earlier at this
  omega

private def sliceSeg {T : Type} (v : alloc.vec.Vec T) (lo hi : Nat) : Slice T :=
  ⟨v.val.slice lo hi, by
    have := v.val.slice_length_le lo hi
    have := v.property
    omega⟩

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

private theorem vec_index_range {T : Type} (v : alloc.vec.Vec T) (lo hi : Usize)
    (hord : lo.val ≤ hi.val) (hb : hi.val ≤ v.val.length) :
    alloc.vec.Vec.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T)
      v { start := lo, «end» := hi } = ok (sliceSeg v lo.val hi.val) := by
  simp [alloc.vec.Vec.Insts.CoreOpsIndexIndex.index,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice,
    Slice.subslice, Slice.len, hord, hb, sliceSeg]

private theorem usize_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    a + b = ok (Usize.ofNatCore (a.val + b.val) (by scalar_tac)) := by
  have hs := UScalar.add_equiv a b
  cases heq : a + b with
  | ok out =>
    simp only [heq] at hs
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    simpa using hs.2.1
  | fail e =>
    simp only [heq] at hs
    exact False.elim (hs.2 (by scalar_tac))
  | div => simp [heq] at hs

theorem leaf_rows_spec (t : trie.ColumnarTrie) (leaf_idx : Usize)
    (hidx : leaf_idx.val + 1 < t.leaf_offsets.val.length)
    (hord : t.leaf_offsets.val[leaf_idx.val].val ≤ t.leaf_offsets.val[leaf_idx.val + 1].val)
    (hbound : t.leaf_offsets.val[leaf_idx.val + 1].val ≤ t.leaf_rows.val.length) :
    ∃ rows, trie.ColumnarTrie.impl.leaf_rows t leaf_idx = ok rows ∧
      rows.val = t.leaf_rows.val.slice
        t.leaf_offsets.val[leaf_idx.val].val
        t.leaf_offsets.val[leaf_idx.val + 1].val := by
  have h1 : leaf_idx.val < t.leaf_offsets.val.length := by omega
  have hmax : leaf_idx.val + 1 ≤ Usize.max := by
    have := t.leaf_offsets.property
    omega
  unfold trie.ColumnarTrie.impl.leaf_rows
  rw [vec_index_usize t.leaf_offsets leaf_idx h1]
  simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
  have h1v : (1#usize).val = 1 := by scalar_tac
  let nextIdx : Usize := Usize.ofNatCore (leaf_idx.val + 1) (by scalar_tac)
  have hnext : nextIdx.val = leaf_idx.val + 1 := by simp [nextIdx]
  have hadd : leaf_idx + 1#usize = ok nextIdx := by
    simpa [h1v, nextIdx] using usize_add_ok leaf_idx 1#usize (by omega)
  rw [hadd]
  simp only [Aeneas.Std.bind_ok]
  rw [vec_index_usize t.leaf_offsets nextIdx (by rw [hnext]; exact hidx)]
  simp only [Aeneas.Std.bind_ok]
  have hget : t.leaf_offsets.val[nextIdx.val]'(by rw [hnext]; exact hidx) =
      t.leaf_offsets.val[leaf_idx.val + 1] := by
    congr 1
  have hc1 : (UScalar.cast .Usize t.leaf_offsets.val[leaf_idx.val]).val =
      t.leaf_offsets.val[leaf_idx.val].val :=
    U32.cast_Usize_val_eq _
  have hc2 : (UScalar.cast .Usize (t.leaf_offsets.val[nextIdx.val]'(by rw [hnext]; exact hidx))).val =
      t.leaf_offsets.val[leaf_idx.val + 1].val := by
    rw [U32.cast_Usize_val_eq, hget]
  rw [vec_index_range t.leaf_rows _ _ (by omega) (by omega)]
  refine ⟨_, rfl, ?_⟩
  simp [sliceSeg, hc1, hc2]

/-- A lookup with a tuple whose arity disagrees with the trie depth never panics
    and returns an empty slice. -/
theorem lookup_wrong_arity_empty (t : trie.ColumnarTrie) (tup : Slice U32)
    (hne : tup.val.length ≠ t.levels.val.length) :
    ∃ rows, trie.ColumnarTrie.lookup t tup = ok rows ∧ rows.val = [] := by
  unfold trie.ColumnarTrie.lookup
  have hlen1 : core.slice.Slice.len tup =
      ok (Usize.ofNatCore tup.val.length (by have := tup.property; scalar_tac)) := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
  have hlen2 : alloc.vec.Vec.len t.levels =
      ok (Usize.ofNatCore t.levels.val.length (by have := t.levels.property; scalar_tac)) := by
    simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, Slice.len]
  rw [hlen1, hlen2]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  have hneq : (Usize.ofNatCore tup.val.length (by have := tup.property; scalar_tac) !=
      Usize.ofNatCore t.levels.val.length (by have := t.levels.property; scalar_tac)) = true := by
    simp only [bne_iff_ne]
    intro heq
    have := congrArg UScalar.val heq
    simp at this
    exact hne this
  rw [if_pos hneq]
  rw [vec_index_range t.leaf_rows 0#usize 0#usize (by scalar_tac) (by scalar_tac)]
  exact ⟨_, rfl, by simp [sliceSeg, List.slice]⟩

/-- A lookup on an empty trie (`leaf_offsets.len() < 2`) never panics and returns empty. -/
theorem lookup_empty_offsets_empty (t : trie.ColumnarTrie) (tup : Slice U32)
    (hempty : t.leaf_offsets.val.length < 2) :
    ∃ rows, trie.ColumnarTrie.lookup t tup = ok rows ∧ rows.val = [] := by
  by_cases hne : tup.val.length ≠ t.levels.val.length
  · exact lookup_wrong_arity_empty t tup hne
  · push Not at hne
    unfold trie.ColumnarTrie.lookup
    have hlen1 : core.slice.Slice.len tup =
        ok (Usize.ofNatCore tup.val.length (by have := tup.property; scalar_tac)) := by
      simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
    have hlen2 : alloc.vec.Vec.len t.levels =
        ok (Usize.ofNatCore t.levels.val.length (by have := t.levels.property; scalar_tac)) := by
      simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, Slice.len]
    have hlen3 : alloc.vec.Vec.len t.leaf_offsets =
        ok (Usize.ofNatCore t.leaf_offsets.val.length (by have := t.leaf_offsets.property; scalar_tac)) := by
      simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, Slice.len]
    rw [hlen1, hlen2]
    simp only [Bind.bind, Aeneas.Std.bind_ok]
    have heq_len : (Usize.ofNatCore tup.val.length (by have := tup.property; scalar_tac) !=
        Usize.ofNatCore t.levels.val.length (by have := t.levels.property; scalar_tac)) = false := by
      simp only [bne_eq_false_iff_eq]
      exact UScalar.eq_of_val_eq (by simpa using hne)
    rw [if_neg (by simp [heq_len]), hlen3]
    simp only [Aeneas.Std.bind_ok]
    have hlt2 : Usize.ofNatCore t.leaf_offsets.val.length (by have := t.leaf_offsets.property; scalar_tac) < 2#usize := by
      scalar_tac
    rw [if_pos hlt2]
    rw [vec_index_range t.leaf_rows 0#usize 0#usize (by scalar_tac) (by scalar_tac)]
    exact ⟨_, rfl, by simp [sliceSeg, List.slice]⟩

/-- For any valid 0-arity trie (`levels = []`, `leaf_offsets.len() ≥ 2`), looking up
    the empty tuple `[]` returns `leaf_rows[leaf_offsets[0]..leaf_offsets[1]]`. -/
theorem lookup_zero_arity_correct (t : trie.ColumnarTrie) (tup : Slice U32)
    (hlevels : t.levels.val = [])
    (htup : tup.val = [])
    (hoffs : 2 ≤ t.leaf_offsets.val.length)
    (hord : t.leaf_offsets.val[0].val ≤ t.leaf_offsets.val[1].val)
    (hbound : t.leaf_offsets.val[1].val ≤ t.leaf_rows.val.length) :
    ∃ rows, trie.ColumnarTrie.lookup t tup = ok rows ∧
      rows.val = t.leaf_rows.val.slice t.leaf_offsets.val[0].val t.leaf_offsets.val[1].val := by
  unfold trie.ColumnarTrie.lookup
  have hlen1 : core.slice.Slice.len tup = ok 0#usize := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len, htup]
    rfl
  have hlen2 : alloc.vec.Vec.len t.levels = ok 0#usize := by
    simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, Slice.len, hlevels]
    rfl
  have hlen3 : alloc.vec.Vec.len t.leaf_offsets =
      ok (Usize.ofNatCore t.leaf_offsets.val.length (by have := t.leaf_offsets.property; scalar_tac)) := by
    simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, Slice.len]
  have hempty : alloc.vec.Vec.is_empty t.levels = ok true := by
    simp only [alloc.vec.Vec.is_empty, rust_primitives.sequence.seq_len, Slice.len, hlevels,
      List.length_nil, Bind.bind, Aeneas.Std.bind_ok]
    have h0 : Usize.ofNatCore 0 (by scalar_tac) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
    simp [h0]
  rw [hlen1, hlen2]
  simp only [Bind.bind, Aeneas.Std.bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hlen3]
  simp only [Aeneas.Std.bind_ok]
  have hge2 : ¬ (Usize.ofNatCore t.leaf_offsets.val.length (by have := t.leaf_offsets.property; scalar_tac) < 2#usize) := by
    scalar_tac
  rw [if_neg hge2, hempty]
  simp only [Aeneas.Std.bind_ok, ↓reduceIte]
  have h0 : (0#usize).val = 0 := by scalar_tac
  have hspec := leaf_rows_spec t 0#usize (by rw [h0]; omega)
    (by simp only [h0, Nat.zero_add]; exact hord)
    (by simp only [h0, Nat.zero_add]; exact hbound)
  obtain ⟨rows, hrows, hval⟩ := hspec
  refine ⟨rows, hrows, ?_⟩
  simp only [h0, Nat.zero_add] at hval
  exact hval

/-- For a singleton `SetRepr::Inline`, `position` returns `Some(0)` iff `vals[0] == v`. -/
theorem set_repr_position_inline_singleton (vals : Array U32 12#usize) (v : U32) :
    trie.SetRepr.position (trie.SetRepr.Inline 1#u8 vals) v =
      ok (if vals.val[0] = v then core.option.Option.Some 0#usize else core.option.Option.None) := by
  have hfrom : core.Usize.Insts.CoreConvertFromU8.from 1#u8 = ok 1#usize := by
    simp only [core.Usize.Insts.CoreConvertFromU8.from]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    scalar_tac
  have hvl : vals.val.length = 12 := vals.property
  let seg : Slice U32 := ⟨vals.val.slice 0 1, by
    have := vals.val.slice_length_le 0 1
    scalar_tac⟩
  have hslice : core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U32))
      vals { «end» := 1#usize } = ok seg := by
    simp only [core.Array.Insts.CoreOpsIndexIndex.index,
      core.Slice.Insts.CoreOpsIndexIndex.index,
      core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice,
      rust_primitives.slice.array_as_slice, core.array.Array.as_slice,
      Slice.subslice, Slice.len, Array.to_slice, hvl, Bind.bind, Aeneas.Std.bind_ok]
    have h1v : (1#usize).val = 1 := by scalar_tac
    simp [h1v, seg]
  have hlen : core.slice.Slice.len seg = ok 1#usize := by
    simp only [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len,
      seg, List.slice]
    apply congrArg ok
    apply UScalar.eq_of_val_eq
    simp [hvl]
  have h0 : Slice.index_usize seg 0#usize = ok vals.val[0] := by
    simp [Slice.index_usize, seg, List.slice, hvl]
  dsimp only [trie.SetRepr.position]
  rw [hfrom]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  rw [hslice]
  simp only [Aeneas.Std.bind_ok]
  rw [hlen]
  simp only [Aeneas.Std.bind_ok, ↓reduceIte]
  rw [h0]
  simp only [Aeneas.Std.bind_ok]
  by_cases heq : vals.val[0] = v <;> simp [heq]

/-- For `SetRepr::Dense`, an out-of-range element (word index `< base_word`)
    returns `false` from `contains` and `None` from `position`. -/
theorem set_repr_dense_below_base (base_word : U32)
    (words : alloc.vec.Vec U64) (prefix_pop : alloc.vec.Vec U32) (count : U32) (v : U32)
    (hbelow : v.val / 64 < base_word.val) :
    trie.SetRepr.contains (trie.SetRepr.Dense base_word words prefix_pop count) v = ok false ∧
    trie.SetRepr.position (trie.SetRepr.Dense base_word words prefix_pop count) v =
      ok core.option.Option.None := by
  have hnz : (64#u32).val ≠ 0 := by scalar_tac
  obtain ⟨w, hdiv, hwval⟩ := UScalar.div_spec v hnz
  have h64 : (64#u32).val = 64 := by scalar_tac
  have hlt : w < base_word := by
    change w.val < base_word.val
    rw [hwval, h64]
    exact hbelow
  constructor
  · unfold trie.SetRepr.contains
    rw [hdiv]
    simp only [Bind.bind, Aeneas.Std.bind_ok, if_pos hlt]
  · unfold trie.SetRepr.position
    rw [hdiv]
    simp only [Bind.bind, Aeneas.Std.bind_ok, if_pos hlt]

end EgraphExtract

set_option pp.fullNames true

/-- info: 'EgraphExtract.cap_cost_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.cap_cost_spec

/-- info: 'EgraphExtract.sat_add_cost_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.sat_add_cost_spec

/-- info: 'EgraphExtract.sat_add_cost_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.sat_add_cost_comm

/-- info: 'EgraphExtract.lookup_wrong_arity_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.lookup_wrong_arity_empty

/-- info: 'EgraphExtract.lookup_empty_offsets_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.lookup_empty_offsets_empty

/-- info: 'EgraphExtract.lookup_zero_arity_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.lookup_zero_arity_correct

/-- info: 'EgraphExtract.set_repr_position_inline_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.set_repr_position_inline_singleton

/-- info: 'EgraphExtract.set_repr_dense_below_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.set_repr_dense_below_base

/-- info: 'EgraphExtract.max_finite_cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.max_finite_cost_eq

/-- info: 'EgraphExtract.sat_add_cost_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.sat_add_cost_mono

/-- info: 'EgraphExtract.leaf_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.leaf_rows_spec

/-- info: 'EgraphExtract.winner_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.winner_descent

/-- info: 'EgraphExtract.no_winner_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EgraphExtract.no_winner_cycle
