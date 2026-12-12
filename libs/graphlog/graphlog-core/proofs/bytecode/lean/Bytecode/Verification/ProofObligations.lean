import Bytecode.Extraction.Types
import Bytecode.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels

namespace Bytecode

open graphlog_core

/-- With one assumption vector per declared table, reading a table returns exactly
    its own vector, regardless of IDs or assumptions in all other tables. -/
theorem table_assumptions_spec (scopes : Slice (alloc.vec.Vec U32)) (t : types.TableId)
    (ht : t.val < scopes.val.length) :
    ∃ a, vm.table_assumptions scopes t = ok a ∧ a.val = scopes.val[t.val].val := by
  have h : (UScalar.cast .Usize t).val = t.val := U32.cast_Usize_val_eq t
  simp [vm.table_assumptions, lift, Slice.index_usize, h, ht,
    alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
    alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice]

private theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → RustM γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := rfl

private theorem option_try_some {T : Type} (x : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (core.option.Option.Some x) =
      ok (core.ops.control_flow.ControlFlow.Continue x) := rfl

private theorem option_try_some_infallible {T : Type} (x : T) :
    core.option.Option.Insts.CoreOpsTry_traitTryTOptionInfallible.branch (core.option.Option.Some x) =
      ok (core.ops.control_flow.ControlFlow.Continue x) := rfl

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

private theorem loop_step_cont {α β : Type} (body : α → RustM (ControlFlow α β))
    (x x' : α) (h : body x = ok (ControlFlow.cont x')) :
    loop body x = loop body x' := by
  conv_lhs => rw [loop]
  rw [h]

private theorem loop_step_done {α β : Type} (body : α → RustM (ControlFlow α β))
    (x : α) (y : β) (h : body x = ok (ControlFlow.done y)) :
    loop body x = ok y := by
  conv_lhs => rw [loop]
  rw [h]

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

private theorem u8_mapM_clone (l : List U8) :
    l.mapM core.U8.Insts.CoreCloneClone.clone = ok l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have hcl : core.U8.Insts.CoreCloneClone.clone a = ok a := rfl
    simp [List.mapM_cons, hcl, ih]
    rfl

/-! ## Multi-table isolation & single-table check -/

/-- `check_single_table` accepts `tid` iff `tid = expected` and reports
    `Error::UnknownTable tid` otherwise. -/
theorem check_single_table_spec (tid expected : types.TableId) :
    vm.check_single_table tid expected =
      ok (if tid = expected then core.result.Result.Ok ()
          else core.result.Result.Err (types.Error.UnknownTable tid)) := by
  unfold vm.check_single_table
  simp only [core.cmp.PartialEq.ne.default, types.TableId.Insts.CoreCmpPartialEqTableId.eq,
    Bind.bind, Aeneas.Std.bind_ok]
  by_cases h : tid = expected <;> simp [h]

/-- `mark_ctor_used` never panics; for in-bounds `c`, sets `used[c] = true` while
    leaving every other slot unchanged; for out-of-bounds `c`, leaves `used` unchanged. -/
theorem mark_ctor_used_spec (used : Slice Bool) (c : types.CtorId) :
    ∃ used', bytecode.mark_ctor_used used c = ok used' ∧
      ∃ hlen : used'.val.length = used.val.length,
        ∀ (j : Nat) (hj : j < used'.val.length),
          used'.val[j] = if j = c.val then true else used.val[j]'(by omega) := by
  unfold bytecode.mark_ctor_used
  have hc : (UScalar.cast .Usize c).val = c.val := U32.cast_Usize_val_eq c
  simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
  by_cases hlt : c.val < used.val.length
  · have hget : core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT Bool)
        used (UScalar.cast .Usize c) =
        ok (core.option.Option.Some used.val[c.val], fun o =>
          match o with
          | core.option.Option.Some b => Slice.set used (UScalar.cast .Usize c) b
          | core.option.Option.None => used) := by
      simp [core.slice.Slice.get_mut, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
        rust_primitives.slice.slice_length, rust_primitives.slice.slice_index_mut,
        Slice.len, Slice.index_mut_usize, Slice.index_usize, hc, hlt]
      funext o
      cases o with
      | some b => rfl
      | none =>
        apply Subtype.ext
        simp [Slice.set, Slice.setAtNat, hc, List.set_getElem_self]
    refine ⟨Slice.set used (UScalar.cast .Usize c) true, ?_, by simp [Slice.set, Slice.setAtNat], ?_⟩
    · rw [hget]; rfl
    · intro j hj
      simp only [Slice.set, Slice.setAtNat, hc] at hj ⊢
      by_cases hjc : j = c.val
      · subst hjc; simp [List.getElem_set_self]
      · simp [List.getElem_set_ne (Ne.symm hjc), hjc]
  · have hget : core.slice.Slice.get_mut (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT Bool)
        used (UScalar.cast .Usize c) =
        ok (core.option.Option.None, fun _ => used) := by
      simp [core.slice.Slice.get_mut, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get_mut,
        rust_primitives.slice.slice_length, Slice.len, hc, hlt]
    refine ⟨used, ?_, rfl, ?_⟩
    · rw [hget]; rfl
    · intro j hj
      have hne : j ≠ c.val := by omega
      simp [hne]

/-- Multi-table isolation for read-ctor marking: operations targeting `table ≠ target`
    leave `target`'s bitmask completely unchanged; operations targeting `table = target`
    mark `c`. -/
theorem mark_ctor_for_table_spec (table target : types.TableId) (used : Slice Bool)
    (c : types.CtorId) :
    (table ≠ target → bytecode.mark_ctor_for_table table target used c = ok used) ∧
    (table = target → bytecode.mark_ctor_for_table table target used c =
      bytecode.mark_ctor_used used c) := by
  constructor
  · intro hne
    unfold bytecode.mark_ctor_for_table
    rw [if_neg hne]
  · intro heq
    unfold bytecode.mark_ctor_for_table
    rw [if_pos heq]

theorem mark_opt_ctor_for_table_isolated (table target : types.TableId) (used : Slice Bool)
    (c : core.option.Option types.CtorId) (hne : table ≠ target) :
    bytecode.mark_opt_ctor_for_table table target used c = ok used := by
  unfold bytecode.mark_opt_ctor_for_table
  rw [if_neg hne]

/-- `remap_ctor_id` maps in-bounds constructors via `map` and leaves out-of-bounds
    constructors unchanged without panicking. -/
theorem remap_ctor_id_spec (map : Slice types.CtorId) (c : types.CtorId) :
    bytecode.remap_ctor_id map c =
      ok (if h : c.val < map.val.length then map.val[c.val] else c) := by
  unfold bytecode.remap_ctor_id
  have hc : (UScalar.cast .Usize c).val = c.val := U32.cast_Usize_val_eq c
  simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
  by_cases hlt : c.val < map.val.length
  · have hget : core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT types.CtorId)
        map (UScalar.cast .Usize c) = ok (core.option.Option.Some map.val[c.val]) := by
      simp [core.slice.Slice.get, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
        rust_primitives.slice.slice_length, rust_primitives.slice.slice_index,
        Slice.len, Slice.index_usize, hc, hlt]
    rw [hget]
    simp [hlt]
  · have hget : core.slice.Slice.get (core.Usize.Insts.CoreSliceIndexSliceIndexSliceT types.CtorId)
        map (UScalar.cast .Usize c) = ok core.option.Option.None := by
      simp [core.slice.Slice.get, core.Usize.Insts.CoreSliceIndexSliceIndexSliceT.get,
        rust_primitives.slice.slice_length, Slice.len, hc, hlt]
    rw [hget]
    simp [hlt]

/-- Multi-table isolation for ctor remapping: remapping `target` never alters constructors
    belonging to `table ≠ target`. -/
theorem remap_ctor_for_table_spec (table target : types.TableId) (map : Slice types.CtorId)
    (c : types.CtorId) :
    (table ≠ target → bytecode.remap_ctor_for_table table target map c = ok c) ∧
    (table = target → bytecode.remap_ctor_for_table table target map c =
      bytecode.remap_ctor_id map c) := by
  constructor
  · intro hne
    unfold bytecode.remap_ctor_for_table
    rw [if_neg hne]
  · intro heq
    unfold bytecode.remap_ctor_for_table
    rw [if_pos heq]

theorem remap_opt_ctor_for_table_isolated (table target : types.TableId)
    (map : Slice types.CtorId) (c : core.option.Option types.CtorId) (hne : table ≠ target) :
    bytecode.remap_opt_ctor_for_table table target map c = ok c := by
  unfold bytecode.remap_opt_ctor_for_table
  rw [if_neg hne]

/-! ## Tag decoding & bytecode codec roundtrip -/

theorem scalar_cmp_op_from_u8_spec (tag : U8) :
    (tag.val = 0 → bytecode.ScalarCmpOp.from_u8 tag = ok (core.option.Option.Some bytecode.ScalarCmpOp.Lt)) ∧
    (tag.val = 1 → bytecode.ScalarCmpOp.from_u8 tag = ok (core.option.Option.Some bytecode.ScalarCmpOp.Le)) ∧
    (tag.val = 2 → bytecode.ScalarCmpOp.from_u8 tag = ok (core.option.Option.Some bytecode.ScalarCmpOp.Gt)) ∧
    (tag.val = 3 → bytecode.ScalarCmpOp.from_u8 tag = ok (core.option.Option.Some bytecode.ScalarCmpOp.Ge)) ∧
    (4 ≤ tag.val → bytecode.ScalarCmpOp.from_u8 tag = ok core.option.Option.None) := by
  have heq_u8 : ∀ (n : Nat) (h : n < 256), tag.val = n → tag = U8.ofNatCore n (by scalar_tac) := by
    intro n h hn
    apply UScalar.eq_of_val_eq
    simpa using hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [heq_u8 0 (by omega) h]; rfl
  · intro h; rw [heq_u8 1 (by omega) h]; rfl
  · intro h; rw [heq_u8 2 (by omega) h]; rfl
  · intro h; rw [heq_u8 3 (by omega) h]; rfl
  · intro h
    unfold bytecode.ScalarCmpOp.from_u8
    have h0 : tag ≠ 0#u8 := fun he => by have := congrArg UScalar.val he; scalar_tac
    have h1 : tag ≠ 1#u8 := fun he => by have := congrArg UScalar.val he; scalar_tac
    have h2 : tag ≠ 2#u8 := fun he => by have := congrArg UScalar.val he; scalar_tac
    have h3 : tag ≠ 3#u8 := fun he => by have := congrArg UScalar.val he; scalar_tac
    split <;> first | exact False.elim (h0 rfl) | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | exact False.elim (h3 rfl) | rfl

/-- Every arithmetic tag selects the specified operation, including conversions. -/
theorem scalar_arith_tag_spec (op : bytecode.ScalarArithOp) :
    bytecode.ScalarArithOp.from_u8 (match op with
      | .Add => 0#u8 | .Sub => 1#u8 | .Mul => 2#u8 | .Div => 3#u8 | .Rem => 4#u8
      | .Neg => 5#u8 | .Min => 6#u8 | .Max => 7#u8 | .NatToInt => 8#u8 | .IntToNat => 9#u8
      | .IntToBits => 10#u8 | .BitsToInt => 11#u8 | .BitsAdd => 12#u8
      | .BitsSub => 13#u8 | .BitsMul => 14#u8 | .BitsAnd => 15#u8
      | .BitsOr => 16#u8 | .BitsXor => 17#u8 | .BitsShl => 18#u8) =
      ok (core.option.Option.Some op) := by
  cases op <;> simp [bytecode.ScalarArithOp.from_u8, lift, Array.to_slice,
    core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len,
    bytecode.ScalarArithOp.from_u8.TABLE, Array.make, Array.index_usize]

theorem scalar_arith_op_from_u8_total (tag : U8) :
    ∃ o, bytecode.ScalarArithOp.from_u8 tag = ok o ∧ (o.isSome ↔ tag.val < 19) := by
  unfold bytecode.ScalarArithOp.from_u8
  simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
  have hcast : (UScalar.cast .Usize tag).val = tag.val := U8.cast_Usize_val_eq tag
  have hlen : core.slice.Slice.len (Array.to_slice bytecode.ScalarArithOp.from_u8.TABLE) =
      ok 19#usize := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len,
      Array.to_slice, bytecode.ScalarArithOp.from_u8.TABLE]
    rfl
  rw [hlen]
  simp only [Aeneas.Std.bind_ok]
  by_cases hlt : tag.val < 19
  · have hc : UScalar.cast .Usize tag < 19#usize := by
      show (UScalar.cast .Usize tag).val < (19#usize).val
      have : (19#usize).val = 19 := by scalar_tac
      omega
    rw [if_pos hc]
    have htb : tag.val < bytecode.ScalarArithOp.from_u8.TABLE.val.length := by
      simp [bytecode.ScalarArithOp.from_u8.TABLE, hlt]
    have hidx : Array.index_usize bytecode.ScalarArithOp.from_u8.TABLE (UScalar.cast .Usize tag) =
        ok bytecode.ScalarArithOp.from_u8.TABLE.val[tag.val] := by
      have hget? : bytecode.ScalarArithOp.from_u8.TABLE.val[tag.val]? =
          some bytecode.ScalarArithOp.from_u8.TABLE.val[tag.val] := List.getElem?_eq_getElem htb
      simp [Array.index_usize, hcast, hget?]
    rw [hidx]
    simp only [Aeneas.Std.bind_ok]
    exact ⟨core.option.Option.Some _, rfl, by simp [hlt]⟩
  · have hc : ¬ (UScalar.cast .Usize tag < 19#usize) := by
      intro h
      have hv : (UScalar.cast .Usize tag).val < (19#usize).val := h
      have : (19#usize).val = 19 := by scalar_tac
      omega
    rw [if_neg hc]
    exact ⟨core.option.Option.None, rfl, by simp [hlt]⟩

private theorem usize_checked_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    core.num.Usize.checked_add a b =
      ok (core.option.Option.Some (Usize.ofNatCore (a.val + b.val) (by scalar_tac))) := by
  have hovf : core.num.Usize.overflowing_add a b =
      ok (Usize.ofNatCore (a.val + b.val) (by scalar_tac), false) := by
    simp only [core.num.Usize.overflowing_add]
    have hlt_pow : a.val + b.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    apply congrArg ok
    apply Prod.ext
    · apply UScalar.eq_of_val_eq
      change (BitVec.ofNat UScalarTy.Usize.numBits (a.val + b.val)).toNat = a.val + b.val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow]
    · change BitVec.uaddOverflow a.bv b.bv = false
      rw [BitVec.uaddOverflow]
      simp only [decide_eq_false_iff_not, not_le]
      exact hlt_pow
  simp only [core.num.Usize.checked_add, hovf, Bind.bind, Aeneas.Std.bind_ok]
  rfl

private theorem reader_take_opt_ok (buf : Slice U8) (pos n : Usize)
    (hsum : pos.val + n.val ≤ buf.val.length) :
    let endPos : Usize := Usize.ofNatCore (pos.val + n.val) (by have := buf.property; scalar_tac)
    bytecode.Reader.take_opt { buf, pos } n =
      ok (core.option.Option.Some ⟨buf.val.slice pos.val endPos.val, by
            have := buf.val.slice_length_le pos.val endPos.val; have := buf.property; omega⟩,
          { buf, pos := endPos }) := by
  intro endPos
  have hmax : pos.val + n.val ≤ Usize.max := by have := buf.property; omega
  unfold bytecode.Reader.take_opt
  rw [usize_checked_add_ok pos n hmax]
  simp only [Bind.bind, Aeneas.Std.bind_ok, option_try_some_infallible]
  have hlen : core.slice.Slice.len buf =
      ok (Usize.ofNatCore buf.val.length (by have := buf.property; scalar_tac)) := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
  rw [hlen]
  simp only [Aeneas.Std.bind_ok]
  have hnot_gt : ¬ (endPos > Usize.ofNatCore buf.val.length (by have := buf.property; scalar_tac)) := by
    intro hgt
    have : buf.val.length < endPos.val := hgt
    have : endPos.val = pos.val + n.val := by simp [endPos]
    omega
  rw [if_neg hnot_gt]
  have hslice : core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)
      buf { start := pos, «end» := endPos } =
      ok ⟨buf.val.slice pos.val endPos.val, by
        have := buf.val.slice_length_le pos.val endPos.val; have := buf.property; omega⟩ := by
    have hord : pos.val ≤ endPos.val := by simp [endPos]
    have hb : endPos.val ≤ buf.val.length := by simp [endPos]; exact hsum
    simp [core.Slice.Insts.CoreOpsIndexIndex.index,
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
      rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice,
      Slice.subslice, Slice.len, hord, hb]
  rw [hslice]
  rfl

private theorem reader_fixed_opt_ok (N : Usize) (buf : Slice U8) (pos : Usize)
    (hsum : pos.val + N.val ≤ buf.val.length) :
    let endPos : Usize := Usize.ofNatCore (pos.val + N.val) (by have := buf.property; scalar_tac)
    let arr : Array U8 N := ⟨buf.val.slice pos.val endPos.val, by
      have : endPos.val = pos.val + N.val := by simp [endPos]
      simp [List.slice, this, Nat.min_eq_left (by omega : N.val ≤ buf.val.length - pos.val)]⟩
    bytecode.Reader.fixed_opt N { buf, pos } =
      ok (core.option.Option.Some arr, { buf, pos := endPos }) := by
  intro endPos arr
  have htake := reader_take_opt_ok buf pos N hsum
  let seg : Slice U8 := ⟨buf.val.slice pos.val endPos.val, by
    have := buf.val.slice_length_le pos.val endPos.val; have := buf.property; omega⟩
  have hseg_len : seg.val.length = N.val := arr.property
  unfold bytecode.Reader.fixed_opt
  rw [htake, bind_ok_pair]
  simp only [lift, Bind.bind, Aeneas.Std.bind_ok, option_try_some_infallible]
  have hcopy : core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy
      (Array.to_slice (Array.repeat N 0#u8)) seg = ok seg := by
    simp only [core.slice.Slice.copy_from_slice, rust_primitives.slice.slice_clone_from_slice,
      core.U8.Insts.CoreMarkerCopy]
    have heq_l : (Array.to_slice (Array.repeat N 0#u8)).length = seg.length := by
      simp [Slice.length, Array.to_slice, Array.repeat, hseg_len]
    rw [if_pos heq_l]
    have hmap := u8_mapM_clone seg.val
    split
    · rename_i cloned hcl; rw [hmap] at hcl; cases hcl; rfl
    · rename_i e he; rw [hmap] at he; cases he
    · rename_i hd; rw [hmap] at hd; cases hd
  change (do
    let s1 ← core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy
      (Array.to_slice (Array.repeat N 0#u8)) seg
    ok (core.option.Option.Some ((Array.repeat N 0#u8).from_slice s1),
      ({ buf := buf, pos := endPos } : bytecode.Reader))) = _
  rw [hcopy]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  apply congrArg ok
  apply Prod.ext
  · apply congrArg core.option.Option.Some
    apply Subtype.ext
    simp [Array.from_slice, hseg_len, seg, arr]
  · rfl

private theorem reader_u8_opt_at (buf : Slice U8) (pos : Usize) (b : U8)
    (hlt : pos.val < buf.val.length) (hget : buf.val[pos.val] = b) :
    let nextPos : Usize := Usize.ofNatCore (pos.val + 1) (by have := buf.property; scalar_tac)
    bytecode.Reader.u8_opt { buf, pos } =
      ok (core.option.Option.Some b, { buf, pos := nextPos }) := by
  intro nextPos
  have h1 : (1#usize).val = 1 := by scalar_tac
  have hsum : pos.val + (1#usize).val ≤ buf.val.length := by omega
  have hfixed := reader_fixed_opt_ok 1#usize buf pos hsum
  let endPos : Usize := Usize.ofNatCore (pos.val + (1#usize).val) (by have := buf.property; scalar_tac)
  have hend : endPos = nextPos := UScalar.eq_of_val_eq (by simp [endPos, nextPos, h1])
  let arr : Array U8 1#usize := ⟨buf.val.slice pos.val endPos.val, by
    have : endPos.val = pos.val + (1#usize).val := by simp [endPos]
    simp [List.slice, this]; omega⟩
  have harr0 : arr.val[0]'(by simp [arr.property, h1]) = b := by
    have := List.getElem_slice pos.val endPos.val 0 buf.val (by simp [endPos, h1]; omega)
    simpa [arr, hget] using this
  unfold bytecode.Reader.u8_opt
  rw [hfixed, bind_ok_pair]
  simp only [Bind.bind, Aeneas.Std.bind_ok, option_try_some_infallible]
  have hidx : Array.index_usize arr 0#usize = ok b := by
    have h0v : (0#usize).val = 0 := by scalar_tac
    simp only [Array.index_usize]
    simpa [h0v] using congrArg ok harr0
  change (do let i ← Array.index_usize arr 0#usize; ok (core.option.Option.Some i, ({ buf := buf, pos := endPos } : bytecode.Reader))) = _
  rw [hidx]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  rw [hend]

private theorem uscalar_eq_of_bv {ty : UScalarTy} {a b : UScalar ty} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; congr

private theorem reader_u32_opt_at (buf : Slice U8) (pos : Usize) (v : U32)
    (hsum : pos.val + 4 ≤ buf.val.length)
    (hslice : buf.val.slice pos.val (pos.val + 4) = v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) :
    let nextPos : Usize := Usize.ofNatCore (pos.val + 4) (by have := buf.property; scalar_tac)
    bytecode.Reader.u32_opt { buf, pos } =
      ok (core.option.Option.Some v, { buf, pos := nextPos }) := by
  intro nextPos
  have h4 : (4#usize).val = 4 := by scalar_tac
  have hfixed := reader_fixed_opt_ok 4#usize buf pos (by omega)
  let endPos : Usize := Usize.ofNatCore (pos.val + (4#usize).val) (by have := buf.property; scalar_tac)
  have hend : endPos = nextPos := UScalar.eq_of_val_eq (by simp [endPos, nextPos, h4])
  let arr : Array U8 4#usize := ⟨buf.val.slice pos.val endPos.val, by
    have : endPos.val = pos.val + (4#usize).val := by simp [endPos]
    simp [List.slice, this]; omega⟩
  have harr_val : arr.val = v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
    have : endPos.val = pos.val + 4 := by simp [endPos, h4]
    simpa [arr, this] using hslice
  unfold bytecode.Reader.u32_opt
  rw [hfixed, bind_ok_pair]
  simp only [Bind.bind, Aeneas.Std.bind_ok, option_try_some_infallible]
  have hle : core.num.U32.from_le_bytes arr = ok v := by
    simp only [core.num.U32.from_le_bytes, rust_primitives.arithmetic.from_le_bytes_u32]
    apply congrArg ok
    apply uscalar_eq_of_bv
    simp only [Aeneas.Std.core.num.U32.from_le_bytes]
    have hmap_bv : List.map U8.bv arr.val = v.bv.toLEBytes := by
      rw [harr_val, List.map_map]
      have hcomp : (U8.bv ∘ @UScalar.mk UScalarTy.U8) = id := by funext b; rfl
      rw [hcomp, List.map_id]
    change BitVec.cast _ (BitVec.fromLEBytes (List.map U8.bv arr.val)) = v.bv
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_cast, hmap_bv]
    have hrt := BitVec.fromLEBytes_toLEBytes (w := UScalarTy.U32.numBits) (by decide) v.bv
    simp [hrt]
  change (do let i ← core.num.U32.from_le_bytes arr; ok (core.option.Option.Some i, ({ buf := buf, pos := endPos } : bytecode.Reader))) = _
  rw [hle]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  rw [hend]

private theorem u32_to_le_bytes_eq (v : U32) :
    core.num.U32.to_le_bytes v = ok (Aeneas.Std.core.num.U32.to_le_bytes v) := by
  have hstep : ∀ (k : Usize) (hk : k.val < 4),
      core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut v k =
        ok (@UScalar.mk UScalarTy.U8 ((v.bv >>> (8 * k.val)).setWidth 8), v) := by
    intro k hk
    unfold core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut
    have hck : (UScalar.cast .U32 k).val = k.val := by
      rw [UScalar.cast_val_eq]
      have hlt : k.val < 2 ^ UScalarTy.U32.numBits := by scalar_tac
      exact Nat.mod_eq_of_lt hlt
    obtain ⟨sh, hmul, hsh_val⟩ := WP.spec_imp_exists
      (UScalar.mul_spec (x := 8#u32) (y := UScalar.cast .U32 k) (by scalar_tac))
    rw [hck] at hsh_val
    change sh.val = 8 * k.val at hsh_val
    have hrem : sh % 32#u32 = ok sh := by
      obtain ⟨r, hr, hv⟩ := WP.spec_imp_exists
        (UScalar.rem_spec sh (y := 32#u32) (by decide))
      rw [hr]
      apply congrArg ok
      apply UScalar.eq_of_val_eq
      exact hv.trans (Nat.mod_eq_of_lt (by scalar_tac))
    have hshr : v >>> sh = ok (@UScalar.mk UScalarTy.U32 (v.bv >>> (8 * k.val))) := by
      have hlt32 : 8 * k.val < UScalarTy.U32.numBits := by scalar_tac
      simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight,
        hsh_val, hlt32, ↓reduceIte]
    simp only [lift, Bind.bind, Aeneas.Std.bind_ok, hmul, hrem, hshr]
    apply congrArg ok
    apply Prod.ext _ rfl
    apply uscalar_eq_of_bv
    simp [UScalar.cast]
  unfold core.num.U32.to_le_bytes
  simp only [rust_primitives.slice.array_from_fn, core.num.U32.to_le_bytes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8]
  have h4v : (4#usize).val = 4 := by scalar_tac
  rw (occs := .pos [1]) [h4v]
  have hk (n : Nat) (hn : n < 4) : (⟨BitVec.ofNat _ n⟩ : Usize).val = n := by
    change (BitVec.ofNat UScalarTy.Usize.numBits n).toNat = n
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
  have hk0 := hk 0 (by decide)
  have hk1 := hk 1 (by decide)
  have hk2 := hk 2 (by decide)
  have hk3 := hk 3 (by decide)
  have h0 := hstep ⟨BitVec.ofNat _ 0⟩ (by omega)
  have h1 := hstep ⟨BitVec.ofNat _ 1⟩ (by omega)
  have h2 := hstep ⟨BitVec.ofNat _ 2⟩ (by omega)
  have h3 := hstep ⟨BitVec.ofNat _ 3⟩ (by omega)
  simp only [rust_primitives.slice.array_from_fn_go, Bind.bind, Aeneas.Std.bind_ok, h0, h1, h2, h3,
    hk0, hk1, hk2, hk3, List.nil_append, List.cons_append]
  split
  case isFalse h => simp [h4v] at h
  apply congrArg ok
  apply Subtype.ext
  simp only [Aeneas.Std.core.num.U32.to_le_bytes]
  change _ = List.map (@UScalar.mk UScalarTy.U8) (BitVec.toLEBytes (w := 32) v.bv)
  simp only [BitVec.toLEBytes, Nat.reduceSub, Nat.reduceGT, ↓reduceIte, List.map_cons, List.map_nil]
  simp only [List.cons.injEq, UScalar.mk.injEq, Nat.reduceMul, and_true]
  generalize (v.bv : BitVec 32) = x
  repeat' constructor
  all_goals
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp [BitVec.getElem_setWidth, Nat.add_comm, Nat.add_left_comm,
      show i + 8 < 24 by omega, show i + 8 < 16 by omega, show i + 16 < 24 by omega]

private theorem writer_u8_ok (w : bytecode.Writer) (b : U8) (hcap : w.buf.val.length < Usize.max) :
    bytecode.Writer.u8 w b = ok { buf := ⟨w.buf.val ++ [b], by simp; omega⟩ } := by
  unfold bytecode.Writer.u8
  have hpush : alloc.vec.Vec.push w.buf b = ok ⟨w.buf.val ++ [b], by simp; omega⟩ := by
    simp [alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hcap]
  rw [hpush]
  rfl

private theorem writer_u32_ok (w : bytecode.Writer) (v : U32)
    (hcap : w.buf.val.length + 4 ≤ Usize.max) :
    bytecode.Writer.u32 w v =
      ok { buf := ⟨w.buf.val ++ v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8), by
            have hbl : v.bv.toLEBytes.length = 4 := by
              rw [BitVec.toLEBytes_length]
            simp [hbl]; omega⟩ } := by
  have hbl : v.bv.toLEBytes.length = 4 := by rw [BitVec.toLEBytes_length]
  unfold bytecode.Writer.u32
  rw [u32_to_le_bytes_eq v]
  simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
  have hext : alloc.vec.Vec.extend_from_slice core.U8.Insts.CoreCloneClone w.buf
      (Array.to_slice (Aeneas.Std.core.num.U32.to_le_bytes v)) =
      ok ⟨w.buf.val ++ v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8), by simp [hbl]; omega⟩ := by
    simp only [alloc.vec.Vec.extend_from_slice, rust_primitives.sequence.seq_extend,
      Array.to_slice, Aeneas.Std.core.num.U32.to_le_bytes]
    have hmap := u8_mapM_clone (v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))
    rw [hmap]
    dsimp only
    have hlen_le : (w.buf.val ++ v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).length ≤ Usize.max := by
      simp [hbl]; omega
    rw [dif_pos hlen_le]
    rfl
  rw [hext]
  rfl

private def typeTag : types.Type → U8
  | .Node => 0#u8 | .Nat => 1#u8 | .Int => 2#u8 | .Bool => 3#u8 | .String => 4#u8
  | .NodeList => 5#u8 | .ScalarOption => 6#u8 | .NodeOption => 7#u8 | .Bits => 8#u8 | .Model => 9#u8

private def varianceTag : types.Variance → U8
  | .Covariant => 0#u8 | .Contravariant => 1#u8 | .Invariant => 2#u8

private def constTag : bytecode.ConstVal → U8
  | .Raw _ => 0#u8 | .IntPool _ => 1#u8 | .StrPool _ => 2#u8 | .ScalarOptionNone => 3#u8
  | .ScalarOptionSome _ => 4#u8 | .NodeOptionNone => 5#u8 | .EmptyNodeList => 6#u8 | .ExternSlot _ => 7#u8

/-- `encode_type` followed by `decode_type_opt` is an exact roundtrip for all 10 `Type` variants. -/
theorem type_codec_roundtrip (w : bytecode.Writer) (ty : types.Type)
    (hcap : w.buf.val.length < Usize.max) :
    ∃ w' r', bytecode.encode_type w ty = ok w' ∧
      bytecode.decode_type_opt
        { buf := (w'.buf : Slice U8),
          pos := Usize.ofNatCore w.buf.val.length (by have := w.buf.property; scalar_tac) } =
        ok (core.option.Option.Some ty, r') ∧
      r'.pos.val = w.buf.val.length + 1 := by
  let pos : Usize := Usize.ofNatCore w.buf.val.length (by have := w.buf.property; scalar_tac)
  have hpos : pos.val = w.buf.val.length := by simp [pos]
  let b := typeTag ty
  let w' : bytecode.Writer := { buf := ⟨w.buf.val ++ [b], by simp; omega⟩ }
  let buf' : Slice U8 := w'.buf
  let nextPos : Usize := Usize.ofNatCore (pos.val + 1) (by have := buf'.property; scalar_tac)
  refine ⟨w', { buf := buf', pos := nextPos }, ?_, ?_, by simp [nextPos, hpos]⟩
  · cases ty <;>
    · unfold bytecode.encode_type
      simp only [Bind.bind, Aeneas.Std.bind_ok]
      exact writer_u8_ok w b hcap
  · cases ty <;>
    · unfold bytecode.decode_type_opt
      have hlt : pos.val < buf'.val.length := by simp [buf', w', hpos]
      have hget : buf'.val[pos.val]'hlt = b := by simp [buf', w', hpos]
      rw [reader_u8_opt_at buf' pos b hlt hget, bind_ok_pair]
      rfl

/-- `encode_variance` followed by `decode_variance_opt` is an exact roundtrip for all 3 `Variance` variants. -/
theorem variance_codec_roundtrip (w : bytecode.Writer) (v : types.Variance)
    (hcap : w.buf.val.length < Usize.max) :
    ∃ w' r', bytecode.encode_variance w v = ok w' ∧
      bytecode.decode_variance_opt
        { buf := (w'.buf : Slice U8),
          pos := Usize.ofNatCore w.buf.val.length (by have := w.buf.property; scalar_tac) } =
        ok (core.option.Option.Some v, r') ∧
      r'.pos.val = w.buf.val.length + 1 := by
  let pos : Usize := Usize.ofNatCore w.buf.val.length (by have := w.buf.property; scalar_tac)
  have hpos : pos.val = w.buf.val.length := by simp [pos]
  let b := varianceTag v
  let w' : bytecode.Writer := { buf := ⟨w.buf.val ++ [b], by simp; omega⟩ }
  let buf' : Slice U8 := w'.buf
  let nextPos : Usize := Usize.ofNatCore (pos.val + 1) (by have := buf'.property; scalar_tac)
  refine ⟨w', { buf := buf', pos := nextPos }, ?_, ?_, by simp [nextPos, hpos]⟩
  · cases v <;>
    · unfold bytecode.encode_variance
      simp only [Bind.bind, Aeneas.Std.bind_ok]
      exact writer_u8_ok w b hcap
  · cases v <;>
    · unfold bytecode.decode_variance_opt
      have hlt : pos.val < buf'.val.length := by simp [buf', w', hpos]
      have hget : buf'.val[pos.val]'hlt = b := by simp [buf', w', hpos]
      rw [reader_u8_opt_at buf' pos b hlt hget, bind_ok_pair]
      rfl

private theorem list_slice_append_exact {α : Type} (p l : List α) :
    (p ++ l).slice p.length (p.length + l.length) = l := by
  simp [List.slice]

/-- `encode_const` followed by `decode_const_opt` is an exact roundtrip for all 8
    `ConstVal` variants (including `ExternSlot` and 32-bit little-endian payloads). -/
theorem const_codec_roundtrip (w : bytecode.Writer) (cv : bytecode.ConstVal)
    (hcap : w.buf.val.length + 5 ≤ Usize.max) :
    ∃ w' r', bytecode.encode_const w cv = ok w' ∧
      bytecode.decode_const_opt
        { buf := (w'.buf : Slice U8),
          pos := Usize.ofNatCore w.buf.val.length (by have := w.buf.property; scalar_tac) } =
        ok (core.option.Option.Some cv, r') := by
  let pos : Usize := Usize.ofNatCore w.buf.val.length (by have := w.buf.property; scalar_tac)
  have hpos : pos.val = w.buf.val.length := by simp [pos]
  let b := constTag cv
  cases cv with
  | ScalarOptionNone | NodeOptionNone | EmptyNodeList =>
    let w' : bytecode.Writer := { buf := ⟨w.buf.val ++ [b], by simp; omega⟩ }
    let buf' : Slice U8 := w'.buf
    let nextPos : Usize := Usize.ofNatCore (pos.val + 1) (by have := buf'.property; scalar_tac)
    refine ⟨w', { buf := buf', pos := nextPos }, ?_, ?_⟩
    · unfold bytecode.encode_const
      exact writer_u8_ok w b (by omega)
    · unfold bytecode.decode_const_opt
      have hlt : pos.val < buf'.val.length := by simp [buf', w', hpos]
      have hget : buf'.val[pos.val]'hlt = b := by simp [buf', w', hpos]
      rw [reader_u8_opt_at buf' pos b hlt hget, bind_ok_pair]
      rfl
  | Raw v | IntPool v | StrPool v | ScalarOptionSome v | ExternSlot v =>
    have hbl : v.bv.toLEBytes.length = 4 := by rw [BitVec.toLEBytes_length]
    let w1 : bytecode.Writer := { buf := ⟨w.buf.val ++ [b], by simp; omega⟩ }
    let full : List U8 := w1.buf.val ++ v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)
    let w' : bytecode.Writer := { buf := ⟨full, by simp [full, w1, hbl]; omega⟩ }
    let fullSlice : Slice U8 := w'.buf
    let pos1 : Usize := Usize.ofNatCore (pos.val + 1) (by have := fullSlice.property; scalar_tac)
    let pos2 : Usize := Usize.ofNatCore (pos1.val + 4) (by have := fullSlice.property; scalar_tac)
    refine ⟨w', { buf := fullSlice, pos := pos2 }, ?_, ?_⟩
    · unfold bytecode.encode_const
      dsimp only
      have hw1 : bytecode.Writer.u8 w b = ok w1 := writer_u8_ok w b (by omega)
      simp only [b, constTag] at hw1
      rw [hw1]
      simp only [Bind.bind, Aeneas.Std.bind_ok]
      exact writer_u32_ok w1 v (by simp [w1]; omega)
    · unfold bytecode.decode_const_opt
      have hlt : pos.val < fullSlice.val.length := by simp [fullSlice, w', full, w1, hpos, hbl]
      have hget : fullSlice.val[pos.val]'hlt = b := by
        simp only [fullSlice, w', full, w1]
        rw [List.getElem_append_left (by simp [hpos])]
        simp [hpos]
      rw [reader_u8_opt_at fullSlice pos b hlt hget, bind_ok_pair]
      simp only [Bind.bind, Aeneas.Std.bind_ok, option_try_some_infallible]
      have hpos1 : pos1.val = w.buf.val.length + 1 := by simp [pos1, hpos]
      have hsum4 : pos1.val + 4 ≤ fullSlice.val.length := by simp [fullSlice, w', full, w1, hpos1, hbl]
      have hsl4 : fullSlice.val.slice pos1.val (pos1.val + 4) =
          v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
        have hlen_p : w1.buf.val.length = pos1.val := by simp [w1, hpos1]
        have hlen_l : (v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).length = 4 := by simp [hbl]
        simpa [fullSlice, w', full, hlen_p, hlen_l] using
          list_slice_append_exact w1.buf.val (v.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))
      have hu32 := reader_u32_opt_at fullSlice pos1 v hsum4 hsl4
      simp only [b, constTag]
      rw [hu32]
      rfl

/-! ## VM scalar comparison & constant equality -/

theorem eval_u32_cmp_spec (op : bytecode.ScalarCmpOp) (a b : U32) :
    vm.eval_u32_cmp op a b =
      ok (match op with
          | .Lt => decide (a.val < b.val)
          | .Le => decide (a.val ≤ b.val)
          | .Gt => decide (a.val > b.val)
          | .Ge => decide (a.val ≥ b.val)) := by
  cases op <;> simp [vm.eval_u32_cmp]

theorem eval_i64_cmp_spec (op : bytecode.ScalarCmpOp) (a b : I64) :
    vm.eval_i64_cmp op a b =
      ok (match op with
          | .Lt => decide (a.val < b.val)
          | .Le => decide (a.val ≤ b.val)
          | .Gt => decide (a.val > b.val)
          | .Ge => decide (a.val ≥ b.val)) := by
  cases op <;> simp [vm.eval_i64_cmp]

/-- `consts_equal` compares `ExternSlot` by its resolved runtime value in
    `consts.extern_slots`, not by its slot index, and is symmetric with `Raw`. -/
theorem consts_equal_extern_slot_spec (consts : vm.ConstCache) (i j : U32) (x : U32)
    (hi : i.val < consts.extern_slots.val.length)
    (hj : j.val < consts.extern_slots.val.length) :
    vm.consts_equal consts (.ExternSlot i) (.ExternSlot j) =
      ok (core.option.Option.Some (decide (consts.extern_slots.val[i.val] = consts.extern_slots.val[j.val]))) ∧
    vm.consts_equal consts (.Raw x) (.ExternSlot j) =
      ok (core.option.Option.Some (decide (x = consts.extern_slots.val[j.val]))) ∧
    vm.consts_equal consts (.ExternSlot j) (.Raw x) =
      vm.consts_equal consts (.Raw x) (.ExternSlot j) := by
  have hci : (UScalar.cast .Usize i).val = i.val := U32.cast_Usize_val_eq i
  have hcj : (UScalar.cast .Usize j).val = j.val := U32.cast_Usize_val_eq j
  have hgi : consts.extern_slots.val[(UScalar.cast .Usize i).val]'(by rw [hci]; exact hi) =
      consts.extern_slots.val[i.val] := by congr 1
  have hgj : consts.extern_slots.val[(UScalar.cast .Usize j).val]'(by rw [hcj]; exact hj) =
      consts.extern_slots.val[j.val] := by congr 1
  refine ⟨?_, ?_, ?_⟩
  · unfold vm.consts_equal
    simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
    rw [vec_index_usize consts.extern_slots _ (by rw [hci]; exact hi), hgi]
    simp only [Aeneas.Std.bind_ok]
    rw [vec_index_usize consts.extern_slots _ (by rw [hcj]; exact hj), hgj]
    rfl
  · unfold vm.consts_equal
    simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
    rw [vec_index_usize consts.extern_slots _ (by rw [hcj]; exact hj), hgj]
    rfl
  · unfold vm.consts_equal
    simp only [lift, Bind.bind, Aeneas.Std.bind_ok]

private theorem bytes_eq_loop_spec (a b : Slice U8) (hlen : a.val.length = b.val.length) :
    ∀ (rem : Nat) (i : Usize),
      i.val + rem = a.val.length →
      vm.bytes_eq_loop a b i =
        ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    unfold vm.bytes_eq_loop
    have hdone : vm.bytes_eq_loop.body a b i = ok (ControlFlow.done true) := by
      unfold vm.bytes_eq_loop.body
      have hlen_a : core.slice.Slice.len a =
          ok (Usize.ofNatCore a.val.length (by have := a.property; scalar_tac)) := by
        simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
      rw [hlen_a]
      simp only [Bind.bind, Aeneas.Std.bind_ok]
      have hge : ¬(i < Usize.ofNatCore a.val.length (by have := a.property; scalar_tac)) := by
        scalar_tac
      rw [if_neg hge]
    rw [loop_step_done _ _ _ hdone]
    have hda : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    have hdb : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [hda, hdb]
  | succ r ih =>
    intro i hi
    have hlt_a : i.val < a.val.length := by omega
    have hlt_b : i.val < b.val.length := by omega
    have hlen_a : core.slice.Slice.len a =
        ok (Usize.ofNatCore a.val.length (by have := a.property; scalar_tac)) := by
      simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
    have hlt_u : i < Usize.ofNatCore a.val.length (by have := a.property; scalar_tac) := by
      scalar_tac
    have hia : Slice.index_usize a i = ok a.val[i.val] := by
      simp [Slice.index_usize, hlt_a]; rfl
    have hib : Slice.index_usize b i = ok b.val[i.val] := by
      simp [Slice.index_usize, hlt_b]
    have hcons_a : a.val.drop i.val = a.val[i.val] :: a.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt_a
    have hcons_b : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hlt_b
    by_cases heq : a.val[i.val] = b.val[i.val]
    · have hadd : i + 1#usize = ok (Usize.ofNatCore (i.val + 1) (by have := a.property; scalar_tac)) := by
        have h := UScalar.add_equiv i 1#usize
        split at h
        · rename_i z hz; rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq; scalar_tac
        · scalar_tac
        · contradiction
      let i1 : Usize := Usize.ofNatCore (i.val + 1) (by have := a.property; scalar_tac)
      have hcont : vm.bytes_eq_loop.body a b i = ok (ControlFlow.cont i1) := by
        unfold vm.bytes_eq_loop.body
        rw [hlen_a]; simp only [Bind.bind, Aeneas.Std.bind_ok, if_pos hlt_u]
        rw [hia, hib]; simp only [Aeneas.Std.bind_ok, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hadd]; rfl
      unfold vm.bytes_eq_loop
      rw [loop_step_cont _ _ _ hcont]
      have hrec := ih i1 (by simp [i1]; omega)
      unfold vm.bytes_eq_loop at hrec
      rw [hrec]
      apply congrArg ok
      rw [hcons_a, hcons_b]
      simp only [List.cons.injEq, heq, true_and, i1, Usize.ofNatCore_val_eq]
    · have hdone : vm.bytes_eq_loop.body a b i = ok (ControlFlow.done false) := by
        unfold vm.bytes_eq_loop.body
        rw [hlen_a]; simp only [Bind.bind, Aeneas.Std.bind_ok, if_pos hlt_u]
        rw [hia, hib]; simp only [Aeneas.Std.bind_ok]
        have hbne : (a.val[i.val] != b.val[i.val]) = true := by simp [bne_iff_ne, heq]
        rw [if_pos hbne]
      unfold vm.bytes_eq_loop
      rw [loop_step_done _ _ _ hdone]
      apply congrArg ok
      rw [hcons_a, hcons_b]
      simp only [List.cons.injEq, heq, false_and, decide_false]

/-- `vm.bytes_eq` computes exact byte-slice equality `a.val = b.val`. -/
theorem bytes_eq_spec (a b : Slice U8) :
    vm.bytes_eq a b = ok (decide (a.val = b.val)) := by
  unfold vm.bytes_eq
  have hlen_a : core.slice.Slice.len a =
      ok (Usize.ofNatCore a.val.length (by have := a.property; scalar_tac)) := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
  have hlen_b : core.slice.Slice.len b =
      ok (Usize.ofNatCore b.val.length (by have := b.property; scalar_tac)) := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
  rw [hlen_a, hlen_b]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  by_cases hlen : a.val.length = b.val.length
  · have heq_u : Usize.ofNatCore a.val.length (by have := a.property; scalar_tac) =
        Usize.ofNatCore b.val.length (by have := b.property; scalar_tac) :=
      UScalar.eq_of_val_eq (by simp [hlen])
    rw [heq_u]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have h0v : (0#usize).val = 0 := by scalar_tac
    have h0 : (0#usize).val + a.val.length = a.val.length := by omega
    rw [bytes_eq_loop_spec a b hlen a.val.length 0#usize h0, h0v]
    simp
  · have hne_u : (Usize.ofNatCore a.val.length (by have := a.property; scalar_tac) !=
        Usize.ofNatCore b.val.length (by have := b.property; scalar_tac)) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have hv := congrArg UScalar.val h
      simp at hv
      exact hlen hv
    rw [if_pos hne_u]
    apply congrArg ok
    symm
    rw [decide_eq_false_iff_not]
    intro hab
    exact hlen (congrArg List.length hab)

/-- `consts_equal` compares `StrPool` entries by their byte contents in `consts.str_vals`,
    not by their pool index. -/
theorem consts_equal_str_pool_spec (consts : vm.ConstCache) (i j : U32)
    (hi : i.val < consts.str_vals.val.length)
    (hj : j.val < consts.str_vals.val.length) :
    vm.consts_equal consts (.StrPool i) (.StrPool j) =
      ok (core.option.Option.Some
        (decide ((consts.str_vals.val[i.val]).val = (consts.str_vals.val[j.val]).val))) := by
  have hci : (UScalar.cast .Usize i).val = i.val := U32.cast_Usize_val_eq i
  have hcj : (UScalar.cast .Usize j).val = j.val := U32.cast_Usize_val_eq j
  have hgi : consts.str_vals.val[(UScalar.cast .Usize i).val]'(by rw [hci]; exact hi) =
      consts.str_vals.val[i.val] := by congr 1
  have hgj : consts.str_vals.val[(UScalar.cast .Usize j).val]'(by rw [hcj]; exact hj) =
      consts.str_vals.val[j.val] := by congr 1
  let s1 : Slice U8 := consts.str_vals.val[i.val]
  let s2 : Slice U8 := consts.str_vals.val[j.val]
  have hd1 : alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref consts.str_vals.val[i.val] = ok s1 := rfl
  have hd2 : alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref consts.str_vals.val[j.val] = ok s2 := rfl
  unfold vm.consts_equal
  simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
  rw [vec_index_usize consts.str_vals _ (by rw [hci]; exact hi), hgi]
  simp only [Aeneas.Std.bind_ok]
  rw [hd1]
  simp only [Aeneas.Std.bind_ok]
  rw [vec_index_usize consts.str_vals _ (by rw [hcj]; exact hj), hgj]
  simp only [Aeneas.Std.bind_ok]
  rw [hd2]
  simp only [Aeneas.Std.bind_ok]
  rw [bytes_eq_spec s1 s2]
  rfl

/-! ## QueryTrie DAG acyclicity validator (`flat_dag_is_acyclic`) -/

/-- Graphs with `< 2` offset entries (0 nodes) are trivially acyclic. -/
theorem flat_dag_is_acyclic_empty (offsets : Slice Usize) (targets : Slice bytecode.PlanNodeId)
    (hempty : offsets.val.length < 2) :
    bytecode.flat_dag_is_acyclic offsets targets = ok true := by
  unfold bytecode.flat_dag_is_acyclic
  have hlen : core.slice.Slice.len offsets =
      ok (Usize.ofNatCore offsets.val.length (by have := offsets.property; scalar_tac)) := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
  rw [hlen]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  have hlt : Usize.ofNatCore offsets.val.length (by have := offsets.property; scalar_tac) < 2#usize := by
    scalar_tac
  rw [if_pos hlt]

/-- `flat_dag_is_acyclic` rejects any graph whose node `0` has a self-edge `0 -> 0`
    as its first outgoing edge. -/
theorem flat_dag_is_acyclic_rejects_self_loop (offsets : Slice Usize)
    (targets : Slice bytecode.PlanNodeId)
    (hlen : 2 ≤ offsets.val.length)
    (he0 : (offsets.val[0]'(by omega)).val < (offsets.val[1]'(by omega)).val)
    (ht : (offsets.val[0]'(by omega)).val < targets.val.length)
    (hself : targets.val[(offsets.val[0]'(by omega)).val]'ht = 0#u32) :
    bytecode.flat_dag_is_acyclic offsets targets = ok false := by
  have hlen_off : core.slice.Slice.len offsets =
      ok (Usize.ofNatCore offsets.val.length (by have := offsets.property; scalar_tac)) := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
  have hlen_tgt : core.slice.Slice.len targets =
      ok (Usize.ofNatCore targets.val.length (by have := targets.property; scalar_tac)) := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
  let offLen : Usize := Usize.ofNatCore offsets.val.length (by have := offsets.property; scalar_tac)
  let n : Usize := Usize.ofNatCore (offsets.val.length - 1) (by have := offsets.property; scalar_tac)
  have hnotlt2 : ¬(offLen < 2#usize) := by simp [offLen]; scalar_tac
  have hsub1 : offLen - 1#usize = ok n := by
    have h := UScalar.sub_equiv offLen 1#usize
    split at h
    · rename_i z hz; rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq; scalar_tac
    · scalar_tac
    · contradiction
  have hn_pos : 0 < n.val := by simp [n]; omega
  have hn_le : n.val ≤ Usize.max := by scalar_tac
  have hfrom : alloc.vec.from_elem core.U8.Insts.CoreCloneClone 0#u8 n =
      ok ⟨List.replicate n.val 0#u8, by simp; exact hn_le⟩ := by
    simp only [alloc.vec.from_elem, rust_primitives.sequence.seq_create,
      show n.val ≠ 0 by omega, ↓reduceIte]
    have hmap := u8_mapM_clone (List.replicate (n.val - 1) 0#u8)
    rw [hmap]
    dsimp only
    have hrep : List.replicate (n.val - 1) 0#u8 ++ [0#u8] = List.replicate n.val 0#u8 := by
      have : n.val = (n.val - 1) + 1 := by omega
      conv_rhs => rw [this, List.replicate_succ']
    have hle : (List.replicate (n.val - 1) 0#u8 ++ [0#u8]).length ≤ Usize.max := by
      rw [hrep]; simp; exact hn_le
    rw [dif_pos hle]
    apply congrArg ok; apply Subtype.ext; exact hrep
  let color0 : alloc.vec.Vec U8 := ⟨List.replicate n.val 0#u8, by simp; exact hn_le⟩
  let emptyVec : alloc.vec.Vec Usize := Slice.new Usize
  have hnew : alloc.vec.Vec.new Usize = ok emptyVec := rfl
  have h0lt_n : 0#usize < n := by
    have h0 : (0#usize).val = 0 := by scalar_tac
    scalar_tac
  have h0v : (0#usize).val = 0 := by scalar_tac
  have h1v : (1#usize).val = 1 := by scalar_tac
  have hcol0_0 : color0.val[(0#usize).val]'(by simp [color0, h0v, hn_pos]) = 0#u8 := by
    simp [color0, h0v]
  let color1 : alloc.vec.Vec U8 := Slice.set color0 0#usize 1#u8
  let sn1 : alloc.vec.Vec Usize := ⟨[0#usize], by scalar_tac⟩
  let e0 : Usize := offsets.val[0]'(by omega)
  let snext1 : alloc.vec.Vec Usize := ⟨[e0], by scalar_tac⟩
  have hpush_sn : alloc.vec.Vec.push emptyVec 0#usize = ok sn1 := by
    simp only [alloc.vec.Vec.push, rust_primitives.sequence.seq_push]
    have hle : (emptyVec.val ++ [0#usize]).length ≤ Usize.max := by simp [emptyVec, Slice.new]; scalar_tac
    rw [dif_pos hle]
    rfl
  have hpush_snext : alloc.vec.Vec.push emptyVec e0 = ok snext1 := by
    simp only [alloc.vec.Vec.push, rust_primitives.sequence.seq_push]
    have hle : (emptyVec.val ++ [e0]).length ≤ Usize.max := by simp [emptyVec, Slice.new]; scalar_tac
    rw [dif_pos hle]
    rfl
  have hoff0 : Slice.index_usize offsets 0#usize = ok e0 := by
    simp [Slice.index_usize, e0, h0v, show 0 < offsets.val.length by omega]
  have hoff1 : Slice.index_usize offsets 1#usize = ok (offsets.val[1]'(by omega)) := by
    simp [Slice.index_usize, h1v, show 1 < offsets.val.length by omega]
  have h01 : 0#usize + 1#usize = ok 1#usize := by
    have h := UScalar.add_equiv 0#usize 1#usize
    split at h
    · rename_i z hz; rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq; scalar_tac
    · scalar_tac
    · contradiction
  have h1sub1 : 1#usize - 1#usize = ok 0#usize := by
    have h := UScalar.sub_equiv 1#usize 1#usize
    split at h
    · rename_i z hz; rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq; scalar_tac
    · scalar_tac
    · contradiction
  -- Step 1 of inner DFS loop: sees edge 0 -> 0 where color1[0] == 1#u8, sets acyclic := false.
  let snext2 : alloc.vec.Vec Usize := Slice.set snext1 0#usize (UScalar.saturating_add e0 1#usize)
  have hinner_step1 :
      bytecode.flat_dag_is_acyclic_loop0_loop0.body offsets targets n color1 sn1 snext1 true =
        ok (ControlFlow.cont (color1, sn1, snext2, false)) := by
    unfold bytecode.flat_dag_is_acyclic_loop0_loop0.body
    simp only [↓reduceIte]
    have hne : alloc.vec.Vec.is_empty sn1 = ok false := by
      simp [alloc.vec.Vec.is_empty, rust_primitives.sequence.seq_len, sn1]
    have hlsn : alloc.vec.Vec.len sn1 = ok 1#usize := by
      simp only [alloc.vec.Vec.len, rust_primitives.sequence.seq_len]
      apply congrArg ok; apply UScalar.eq_of_val_eq; simp [Slice.len, sn1, h1v]
    rw [hne]; simp only [Bind.bind, Aeneas.Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [hlsn]; simp only [Aeneas.Std.bind_ok]
    rw [h1sub1]; simp only [Aeneas.Std.bind_ok]
    rw [vec_index_usize sn1 0#usize (by simp [sn1, h0v])]
    simp only [Aeneas.Std.bind_ok]
    have hsn1_0 : sn1.val[(0#usize).val]'(by simp [sn1, h0v]) = 0#usize := by simp [sn1, h0v]
    rw [hsn1_0]
    rw [vec_index_usize snext1 0#usize (by simp [snext1, h0v])]
    simp only [Aeneas.Std.bind_ok]
    have hsnext1_0 : snext1.val[(0#usize).val]'(by simp [snext1, h0v]) = e0 := by simp [snext1, h0v]
    rw [hsnext1_0]
    rw [h01]; simp only [Aeneas.Std.bind_ok]
    rw [hoff1]; simp only [Aeneas.Std.bind_ok]
    have he0_lt : e0 < offsets.val[1]'(by omega) := by scalar_tac
    rw [if_pos he0_lt]
    rw [hlen_tgt]; simp only [Aeneas.Std.bind_ok]
    have he0_lt_t : e0 < Usize.ofNatCore targets.val.length (by have := targets.property; scalar_tac) := by
      scalar_tac
    rw [if_pos he0_lt_t]
    have htgt : Slice.index_usize targets e0 = ok 0#u32 := by
      simp [Slice.index_usize, e0, ht, hself]
    rw [htgt]; simp only [Aeneas.Std.bind_ok, lift]
    have hcast0 : UScalar.cast .Usize 0#u32 = 0#usize := by
      apply UScalar.eq_of_val_eq; rw [U32.cast_Usize_val_eq]; scalar_tac
    rw [hcast0]
    have hsat : core.num.Usize.saturating_add e0 1#usize = ok (UScalar.saturating_add e0 1#usize) := rfl
    rw [hsat]; simp only [Aeneas.Std.bind_ok]
    rw [vec_index_mut_usize snext1 0#usize (by simp [snext1, h0v])]
    erw [Aeneas.Std.bind_ok]
    dsimp only [uncurry]
    have hnotge : ¬(0#usize ≥ n) := by scalar_tac
    rw [if_neg hnotge]
    rw [vec_index_usize color1 0#usize (by simp [color1, color0, Slice.set, h0v, hn_pos])]
    simp only [Aeneas.Std.bind_ok]
    have hcol1_0 : color1.val[(0#usize).val]'(by simp [color1, color0, Slice.set, h0v, hn_pos]) = 1#u8 := by
      simp [color1, color0, Slice.set, h0v, hn_pos]
    rw [hcol1_0]
    rfl
  have hinner_step2 :
      bytecode.flat_dag_is_acyclic_loop0_loop0.body offsets targets n color1 sn1 snext2 false =
        ok (ControlFlow.done (color1, sn1, snext2, false)) := by
    rfl
  have hinner :
      bytecode.flat_dag_is_acyclic_loop0_loop0 offsets targets n color1 sn1 snext1 true =
        ok (color1, sn1, snext2, false) := by
    unfold bytecode.flat_dag_is_acyclic_loop0_loop0
    rw [loop_step_cont _ _ _ hinner_step1]
    exact loop_step_done _ _ _ hinner_step2
  -- Outer loop step 0 runs inner DFS -> acyclic = false; next outer iteration immediately returns false.
  have houter_step1 :
      bytecode.flat_dag_is_acyclic_loop0.body offsets targets n color0 emptyVec emptyVec true 0#usize =
        ok (ControlFlow.cont (color1, sn1, snext2, false, 1#usize)) := by
    unfold bytecode.flat_dag_is_acyclic_loop0.body
    rw [if_pos h0lt_n, if_pos rfl]
    rw [vec_index_usize color0 0#usize (by simp [color0, h0v, hn_pos]), hcol0_0]
    simp only [Bind.bind, Aeneas.Std.bind_ok, ↓reduceIte]
    rw [vec_index_mut_usize color0 0#usize (by simp [color0, h0v, hn_pos])]
    erw [Aeneas.Std.bind_ok]
    dsimp only [uncurry]
    rw [hpush_sn]; simp only [Aeneas.Std.bind_ok]
    rw [hoff0]; simp only [Aeneas.Std.bind_ok]
    rw [hpush_snext]; simp only [Aeneas.Std.bind_ok]
    rw [hinner]
    erw [Aeneas.Std.bind_ok]
    dsimp only [uncurry]
    rw [h01]; rfl
  have houter_step2 :
      bytecode.flat_dag_is_acyclic_loop0.body offsets targets n color1 sn1 snext2 false 1#usize =
        ok (ControlFlow.done false) := by
    unfold bytecode.flat_dag_is_acyclic_loop0.body
    by_cases h1lt : 1#usize < n
    · rw [if_pos h1lt]; rfl
    · rw [if_neg h1lt]
  unfold bytecode.flat_dag_is_acyclic
  rw [hlen_off]; simp only [Bind.bind, Aeneas.Std.bind_ok]
  rw [if_neg hnotlt2]
  rw [hsub1]; simp only [Aeneas.Std.bind_ok]
  rw [hfrom]; simp only [Aeneas.Std.bind_ok]
  rw [hnew]; simp only [Aeneas.Std.bind_ok]
  unfold bytecode.flat_dag_is_acyclic_loop0
  rw [loop_step_cont _ _ _ houter_step1]
  exact loop_step_done _ _ _ houter_step2

end Bytecode

set_option pp.fullNames true

/-- info: 'Bytecode.check_single_table_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Bytecode.check_single_table_spec

/-- info: 'Bytecode.mark_ctor_used_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.mark_ctor_used_spec

/-- info: 'Bytecode.mark_ctor_for_table_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.mark_ctor_for_table_spec

/-- info: 'Bytecode.mark_opt_ctor_for_table_isolated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.mark_opt_ctor_for_table_isolated

/-- info: 'Bytecode.remap_ctor_id_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.remap_ctor_id_spec

/-- info: 'Bytecode.remap_ctor_for_table_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.remap_ctor_for_table_spec

/-- info: 'Bytecode.remap_opt_ctor_for_table_isolated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.remap_opt_ctor_for_table_isolated

/-- info: 'Bytecode.scalar_cmp_op_from_u8_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.scalar_cmp_op_from_u8_spec

/-- info: 'Bytecode.scalar_arith_op_from_u8_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.scalar_arith_op_from_u8_total

/-- info: 'Bytecode.type_codec_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.type_codec_roundtrip

/-- info: 'Bytecode.variance_codec_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.variance_codec_roundtrip

/-- info: 'Bytecode.const_codec_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.const_codec_roundtrip

/-- info: 'Bytecode.eval_u32_cmp_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Bytecode.eval_u32_cmp_spec

/-- info: 'Bytecode.eval_i64_cmp_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Bytecode.eval_i64_cmp_spec

/-- info: 'Bytecode.consts_equal_extern_slot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.consts_equal_extern_slot_spec

/-- info: 'Bytecode.bytes_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.bytes_eq_spec

/-- info: 'Bytecode.consts_equal_str_pool_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.consts_equal_str_pool_spec

/-- info: 'Bytecode.flat_dag_is_acyclic_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.flat_dag_is_acyclic_empty

/-- info: 'Bytecode.flat_dag_is_acyclic_rejects_self_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.flat_dag_is_acyclic_rejects_self_loop

/-- info: 'Bytecode.table_assumptions_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.table_assumptions_spec

/-- info: 'Bytecode.scalar_arith_tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Bytecode.scalar_arith_tag_spec
