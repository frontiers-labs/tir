import UnionFind.Extraction.Types
import UnionFind.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels

namespace UnionFind

open graphlog_core

/-- Min-root parent forest invariant: every node points to itself or a strictly smaller node. -/
def ValidParent (parent : List U32) : Prop :=
  ∀ (i : Nat) (hi : i < parent.length), parent[i].val ≤ i

/-- Pure mathematical canonical root of `x` in `parent`. -/
def rootOf (parent : List U32) (x : Nat) : Nat :=
  if hx : x < parent.length then
    if hlt : parent[x].val < x then
      rootOf parent parent[x].val
    else
      x
  else
    x
termination_by x

/-- Full representation invariant of `UnionFind`, including `prev_flat` synchronization. -/
structure ValidUF (uf : uf.UnionFind) : Prop where
  parent_valid : ValidParent uf.parent.val
  prev_flat_le : uf.prev_flat.val.length ≤ uf.parent.val.length
  clean_flat : uf.dirty = false →
    ∀ (i : Nat) (hi : i < uf.parent.val.length), uf.parent.val[i].val = rootOf uf.parent.val i
  clean_prev_prefix : uf.dirty = false →
    ∀ (i : Nat) (hi1 : i < uf.prev_flat.val.length) (hi2 : i < uf.parent.val.length),
      uf.prev_flat.val[i] = uf.parent.val[i]
  clean_prev_tail : uf.dirty = false → uf.prev_flat.val ≠ [] →
    ∀ (i : Nat) (hi : i < uf.parent.val.length), uf.prev_flat.val.length ≤ i →
      uf.parent.val[i].val = i

theorem rootOf_le (parent : List U32) (x : Nat) : rootOf parent x ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [rootOf]
    split_ifs with hx hlt
    · have := ih parent[x].val hlt
      omega
    · omega
    · omega

theorem rootOf_of_ge (parent : List U32) {x : Nat} (hx : parent.length ≤ x) :
    rootOf parent x = x := by
  rw [rootOf]
  have hnot : ¬ (x < parent.length) := by omega
  simp [hnot]

theorem rootOf_of_fixed (parent : List U32) {x : Nat} (hx : x < parent.length)
    (hfix : parent[x].val = x) : rootOf parent x = x := by
  rw [rootOf]
  simp [hx, hfix]

theorem rootOf_step (parent : List U32) (hvp : ValidParent parent) {x : Nat}
    (hx : x < parent.length) :
    rootOf parent x = rootOf parent parent[x].val := by
  have hle := hvp x hx
  by_cases heq : parent[x].val = x
  · rw [heq]
  · have hlt : parent[x].val < x := by omega
    conv_lhs => rw [rootOf]
    simp [hx, hlt]

theorem rootOf_is_fixed (parent : List U32) (hvp : ValidParent parent) {x : Nat}
    (hx : x < parent.length) :
    let r := rootOf parent x
    ∃ hr : r < parent.length, parent[r].val = r := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hle := hvp x hx
    by_cases heq : parent[x].val = x
    · refine ⟨by rw [rootOf_of_fixed parent hx heq]; exact hx, ?_⟩
      simpa [rootOf_of_fixed parent hx heq] using heq
    · have hlt : parent[x].val < x := by omega
      have hstep : rootOf parent x = rootOf parent parent[x].val := rootOf_step parent hvp hx
      have hpx : parent[x].val < parent.length := by omega
      obtain ⟨hr, hfix⟩ := ih parent[x].val hlt hpx
      exact ⟨by rw [hstep]; exact hr, by simpa [hstep] using hfix⟩

theorem rootOf_idempotent (parent : List U32) (hvp : ValidParent parent) (x : Nat) :
    rootOf parent (rootOf parent x) = rootOf parent x := by
  by_cases hx : x < parent.length
  · obtain ⟨hr, hfix⟩ := rootOf_is_fixed parent hvp hx
    exact rootOf_of_fixed parent hr hfix
  · have hge : parent.length ≤ x := by omega
    rw [rootOf_of_ge parent hge, rootOf_of_ge parent hge]

private theorem loop_step_cont {α β : Type} (body : α → RustM (ControlFlow α β))
    {x x' : α} (h : body x = ok (ControlFlow.cont x')) :
    loop body x = loop body x' := by
  conv_lhs => rw [loop]
  rw [h]

private theorem loop_step_done {α β : Type} (body : α → RustM (ControlFlow α β))
    {x : α} {y : β} (h : body x = ok (ControlFlow.done y)) :
    loop body x = ok y := by
  conv_lhs => rw [loop]
  rw [h]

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

private theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → RustM γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := rfl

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

theorem new_valid :
    ∃ u, uf.UnionFind.new = ok u ∧ ValidUF u ∧ u.parent.val = [] ∧ u.dirty = false := by
  let emptyVec : alloc.vec.Vec U32 := Slice.new U32
  let u : uf.UnionFind :=
    { parent := emptyVec, prev_flat := emptyVec, displaced := emptyVec, dirty := false }
  refine ⟨u, ?_, ?_, rfl, rfl⟩
  · simp [uf.UnionFind.new, uf.UnionFind.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.new, core.Bool.Insts.CoreDefaultDefault.default,
      rust_primitives.sequence.seq_empty, u, emptyVec]
  · exact
      { parent_valid := fun i hi => by simp [u, emptyVec, Slice.new] at hi
        prev_flat_le := by simp [u, emptyVec, Slice.new]
        clean_flat := fun _ i hi => by simp [u, emptyVec, Slice.new] at hi
        clean_prev_prefix := fun _ i hi1 _ => by simp [u, emptyVec, Slice.new] at hi1
        clean_prev_tail := fun _ hne => False.elim (hne rfl) }

private theorem rootOf_append_self (parent : List U32) (hvp : ValidParent parent)
    (id : U32) (hid : id.val = parent.length) :
    ValidParent (parent ++ [id]) ∧
    rootOf (parent ++ [id]) parent.length = parent.length ∧
    ∀ x, x < parent.length → rootOf (parent ++ [id]) x = rootOf parent x := by
  have hvp' : ValidParent (parent ++ [id]) := by
    intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < parent.length
    · rw [List.getElem_append_left hlt]
      exact hvp i hlt
    · have hieq : i = parent.length := by omega
      subst hieq
      simp [hid]
  refine ⟨hvp', ?_, ?_⟩
  · apply rootOf_of_fixed (parent ++ [id]) (by simp)
    simpa using hid
  · intro x hx
    induction x using Nat.strong_induction_on with
    | h x ih =>
      have hle := hvp x hx
      by_cases heq : parent[x].val = x
      · rw [rootOf_of_fixed parent hx heq]
        apply rootOf_of_fixed (parent ++ [id]) (by simp; omega)
        rw [List.getElem_append_left hx]
        exact heq
      · have hlt : parent[x].val < x := by omega
        rw [rootOf_step (parent ++ [id]) hvp' (by simp; omega), rootOf_step parent hvp hx]
        rw [List.getElem_append_left hx]
        exact ih parent[x].val hlt (by omega)

/-- `make_set` allocates fresh root `id = len`, preserves `ValidUF`, and leaves all
    existing equivalence classes untouched. -/
theorem make_set_correct (u : uf.UnionFind) (hv : ValidUF u)
    (hcap : u.parent.val.length < U32.max) :
    ∃ id u', uf.UnionFind.make_set u = ok (id, u') ∧
      id.val = u.parent.val.length ∧
      ValidUF u' ∧
      u'.parent.val.length = u.parent.val.length + 1 ∧
      rootOf u'.parent.val id.val = id.val ∧
      ∀ x, x < u.parent.val.length → rootOf u'.parent.val x = rootOf u.parent.val x := by
  have hlen : alloc.vec.Vec.len u.parent =
      ok (Usize.ofNatCore u.parent.val.length (by have := u.parent.property; scalar_tac)) := by
    simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, Slice.len]
  let lenU : Usize := Usize.ofNatCore u.parent.val.length (by have := u.parent.property; scalar_tac)
  let id : U32 := UScalar.cast .U32 lenU
  have hid : id.val = u.parent.val.length := by
    simp only [id]
    rw [UScalar.cast_val_eq]
    have hval : lenU.val = u.parent.val.length := by simp [lenU]
    rw [hval]
    have hlt : u.parent.val.length < 2 ^ UScalarTy.U32.numBits := by scalar_tac
    exact Nat.mod_eq_of_lt hlt
  have hne : id ≠ types.TOMBSTONE := by
    intro heq
    have h1 := congrArg UScalar.val heq
    have h2 : types.TOMBSTONE.val = U32.max := by
      simp [types.TOMBSTONE, core.num.U32.MAX, U32.rMax, U32.max]
      scalar_tac
    omega
  have hassert : massert ((id != types.TOMBSTONE) = true) = ok () := by
    simp [massert, hne]
  have hpush_lt : u.parent.val.length < Usize.max := by
    have : U32.max ≤ Usize.max := by scalar_tac
    omega
  let newParent : alloc.vec.Vec U32 := ⟨u.parent.val ++ [id], by simp; omega⟩
  have hpush : alloc.vec.Vec.push u.parent id = ok newParent := by
    simp [alloc.vec.Vec.push, rust_primitives.sequence.seq_push, hpush_lt, newParent]
  obtain ⟨hvp', hnew_root, hold_roots⟩ := rootOf_append_self u.parent.val hv.parent_valid id hid
  refine ⟨id, { u with parent := newParent }, ?_, hid, ?_, by simp [newParent], ?_, hold_roots⟩
  · unfold uf.UnionFind.make_set
    rw [hlen]
    simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
    change (do let _ ← massert ((id != types.TOMBSTONE) = true); let v ← u.parent.push id; ok (id, { u with parent := v })) = _
    rw [hassert]
    simp only [Bind.bind, Aeneas.Std.bind_ok]
    rw [hpush]
    simp only [Aeneas.Std.bind_ok]
  · exact
      { parent_valid := hvp'
        prev_flat_le := by simp [newParent]; have := hv.prev_flat_le; omega
        clean_flat := fun hclean i hi => by
          simp only [newParent, List.length_append, List.length_singleton] at hi
          by_cases hlt : i < u.parent.val.length
          · simp only [newParent, List.getElem_append_left hlt]
            rw [hold_roots i hlt]
            exact hv.clean_flat hclean i hlt
          · have hieq : i = u.parent.val.length := by omega
            subst hieq
            simp [newParent, hid, hnew_root]
        clean_prev_prefix := fun hclean i hi1 _ => by
          have hlt : i < u.parent.val.length := by have := hv.prev_flat_le; simp at hi1; omega
          simp only [newParent, List.getElem_append_left hlt]
          exact hv.clean_prev_prefix hclean i hi1 hlt
        clean_prev_tail := fun hclean hne_pf i hi hge => by
          simp only [newParent, List.length_append, List.length_singleton] at hi
          by_cases hlt : i < u.parent.val.length
          · simp only [newParent, List.getElem_append_left hlt]
            exact hv.clean_prev_tail hclean hne_pf i hlt hge
          · have hieq : i = u.parent.val.length := by omega
            subst hieq
            simp [newParent, hid] }
  · simp only [newParent, hid]
    exact hnew_root

/-- `find` terminates and returns the exact canonical root `rootOf parent x`. -/
theorem find_correct (u : uf.UnionFind) (hvp : ValidParent u.parent.val) (x : U32)
    (hx : x.val < u.parent.val.length) :
    ∃ r, uf.UnionFind.find u x = ok r ∧
      r.val = rootOf u.parent.val x.val ∧
      r.val ≤ x.val ∧
      ∃ hr : r.val < u.parent.val.length, u.parent.val[r.val] = r := by
  suffices h : ∀ (n : Nat) (x : U32), x.val = n → x.val < u.parent.val.length →
      ∃ r, uf.UnionFind.find_loop u x = ok r ∧
        r.val = rootOf u.parent.val x.val ∧
        r.val ≤ x.val ∧
        ∃ hr : r.val < u.parent.val.length, u.parent.val[r.val] = r from
    h x.val x rfl hx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hxn hx
    have hcx : (UScalar.cast .Usize x).val = x.val := U32.cast_Usize_val_eq x
    have hbody_base : uf.UnionFind.find_loop.body u x =
        if u.parent.val[x.val] = x then ok (ControlFlow.done x)
        else ok (ControlFlow.cont u.parent.val[x.val]) := by
      unfold uf.UnionFind.find_loop.body
      simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
      rw [vec_index_usize u.parent (UScalar.cast .Usize x) (by rw [hcx]; exact hx)]
      simp only [Aeneas.Std.bind_ok]
      have hpget : u.parent.val[(UScalar.cast .Usize x).val]'(by rw [hcx]; exact hx) =
          u.parent.val[x.val] := by congr 1
      rw [hpget]
    by_cases heq : u.parent.val[x.val] = x
    · have hdone : uf.UnionFind.find_loop.body u x = ok (ControlFlow.done x) := by
        rw [hbody_base, if_pos heq]
      refine ⟨x, ?_, (rootOf_of_fixed u.parent.val hx (by rw [heq])).symm, Nat.le_refl _, hx, heq⟩
      unfold uf.UnionFind.find_loop
      exact loop_step_done _ hdone
    · have hcont : uf.UnionFind.find_loop.body u x = ok (ControlFlow.cont u.parent.val[x.val]) := by
        rw [hbody_base, if_neg heq]
      have hle := hvp x.val hx
      have hne_val : u.parent.val[x.val].val ≠ x.val := fun hv => heq (UScalar.eq_of_val_eq hv)
      have hlt : u.parent.val[x.val].val < n := by omega
      have hpx : u.parent.val[x.val].val < u.parent.val.length := by omega
      obtain ⟨r, hfind, hroot, hrle, hr, hrfix⟩ :=
        ih u.parent.val[x.val].val hlt u.parent.val[x.val] rfl hpx
      refine ⟨r, ?_, ?_, by omega, hr, hrfix⟩
      · unfold uf.UnionFind.find_loop
        rw [loop_step_cont _ hcont]
        exact hfind
      · rw [rootOf_step u.parent.val hvp hx]
        exact hroot

/-- `find_one` handles both in-bounds and out-of-bounds IDs and returns `rootOf parent x`. -/
theorem find_one_correct (parent : Slice U32) (hvp : ValidParent parent.val) (x : U32) :
    ∃ r, uf.find_one parent x = ok r ∧ r.val = rootOf parent.val x.val := by
  unfold uf.find_one
  have hcast : (UScalar.cast .Usize x).val = x.val := U32.cast_Usize_val_eq x
  have hlen : core.slice.Slice.len parent =
      ok (Usize.ofNatCore parent.val.length (by have := parent.property; scalar_tac)) := by
    simp [core.slice.Slice.len, rust_primitives.slice.slice_length, Slice.len]
  simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
  rw [hlen]
  simp only [Aeneas.Std.bind_ok]
  by_cases hge : parent.val.length ≤ x.val
  · have hcond : UScalar.cast .Usize x >=
        Usize.ofNatCore parent.val.length (by have := parent.property; scalar_tac) := by
      show parent.val.length ≤ (UScalar.cast .Usize x).val
      rw [hcast]; exact hge
    rw [if_pos hcond]
    exact ⟨x, rfl, (rootOf_of_ge parent.val hge).symm⟩
  · have hnot : ¬ (UScalar.cast .Usize x >=
        Usize.ofNatCore parent.val.length (by have := parent.property; scalar_tac)) := by
      intro hc
      have : parent.val.length ≤ (UScalar.cast .Usize x).val := hc
      omega
    rw [if_neg hnot]
    suffices h : ∀ (n : Nat) (y : U32), y.val = n → y.val < parent.val.length →
        ∃ r, uf.find_one_loop parent y = ok r ∧ r.val = rootOf parent.val y.val from
      h x.val x rfl (by omega)
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hyn hy
      have hcy : (UScalar.cast .Usize y).val = y.val := U32.cast_Usize_val_eq y
      have hbody_base : uf.find_one_loop.body parent y =
          if parent.val[y.val] = y then ok (ControlFlow.done y)
          else ok (ControlFlow.cont parent.val[y.val]) := by
        unfold uf.find_one_loop.body
        simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
        have hidx : Slice.index_usize parent (UScalar.cast .Usize y) = ok parent.val[y.val] := by
          simp [Slice.index_usize, hcy, hy]
        rw [hidx]
        simp only [Aeneas.Std.bind_ok]
      by_cases heq : parent.val[y.val] = y
      · have hdone : uf.find_one_loop.body parent y = ok (ControlFlow.done y) := by
          rw [hbody_base, if_pos heq]
        refine ⟨y, ?_, (rootOf_of_fixed parent.val hy (by rw [heq])).symm⟩
        unfold uf.find_one_loop
        exact loop_step_done _ hdone
      · have hcont : uf.find_one_loop.body parent y = ok (ControlFlow.cont parent.val[y.val]) := by
          rw [hbody_base, if_neg heq]
        have hle := hvp y.val hy
        have hne_val : parent.val[y.val].val ≠ y.val := fun hv => heq (UScalar.eq_of_val_eq hv)
        have hlt : parent.val[y.val].val < n := by omega
        obtain ⟨r, hloop, hroot⟩ := ih parent.val[y.val].val hlt parent.val[y.val] rfl (by omega)
        refine ⟨r, ?_, ?_⟩
        · unfold uf.find_one_loop
          rw [loop_step_cont _ hcont]
          exact hloop
        · rw [rootOf_step parent.val hvp hy]
          exact hroot

private theorem path_halve_preserves (parent : List U32) (hvp : ValidParent parent)
    {x : Nat} (hx : x < parent.length) :
    let gp := parent[parent[x].val]'(by have := hvp x hx; omega)
    let parent' := parent.set x gp
    ValidParent parent' ∧
    ∀ y, y < parent.length → rootOf parent' y = rootOf parent y := by
  intro gp parent'
  have hpx : parent[x].val ≤ x := hvp x hx
  have hplen : parent[x].val < parent.length := by omega
  have hgpp : gp.val ≤ parent[x].val := hvp parent[x].val hplen
  have hvp' : ValidParent parent' := by
    intro i hi
    simp only [parent', List.length_set] at hi
    by_cases hix : i = x
    · subst hix
      simp only [parent', List.getElem_set_self]
      omega
    · simp only [parent', List.getElem_set_ne (Ne.symm hix)]
      exact hvp i hi
  refine ⟨hvp', ?_⟩
  intro y hy
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hyx : y = x
    · subst hyx
      by_cases hgp_eq : gp.val = y
      · have hp_eq : parent[y].val = y := by omega
        have hfix' : (parent'[y]'(by simp [parent', hx])).val = y := by
          simp [parent', hgp_eq]
        rw [rootOf_of_fixed parent' (by simp [parent', hx]) hfix',
            rootOf_of_fixed parent hx hp_eq]
      · have hgp_lt : gp.val < y := by omega
        rw [rootOf_step parent' hvp' (by simp [parent', hx])]
        have hset : (parent'[y]'(by simp [parent', hx])).val = gp.val := by
          simp [parent']
        rw [hset, ih gp.val hgp_lt (by omega)]
        rw [rootOf_step parent hvp hx, rootOf_step parent hvp hplen]
    · have hget : parent'[y]'(by simp [parent', hy]) = parent[y] := by
        simp [parent', List.getElem_set_ne (Ne.symm hyx)]
      by_cases hfix : parent[y].val = y
      · rw [rootOf_of_fixed parent' (by simp [parent', hy]) (by rw [hget]; exact hfix),
            rootOf_of_fixed parent hy hfix]
      · have hlt : parent[y].val < y := by have := hvp y hy; omega
        rw [rootOf_step parent' hvp' (by simp [parent', hy]), rootOf_step parent hvp hy, hget]
        exact ih parent[y].val hlt (by omega)

/-- `find_mut` returns the exact canonical root, preserves `ValidUF` and every
    equivalence class in the forest (path halving never changes any root). -/
theorem find_mut_correct (u : uf.UnionFind) (hv : ValidUF u) (x : U32)
    (hx : x.val < u.parent.val.length) :
    ∃ r u', uf.UnionFind.find_mut u x = ok (r, u') ∧
      r.val = rootOf u.parent.val x.val ∧
      ValidUF u' ∧
      u'.parent.val.length = u.parent.val.length ∧
      u'.prev_flat = u.prev_flat ∧
      u'.dirty = u.dirty ∧
      ∀ y, y < u.parent.val.length → rootOf u'.parent.val y = rootOf u.parent.val y := by
  suffices h : ∀ (n : Nat) (u : uf.UnionFind) (x : U32),
      x.val = n → ValidUF u → x.val < u.parent.val.length →
      ∃ r u', uf.UnionFind.find_mut_loop u x =
          ok (u'.parent, u'.prev_flat, u'.displaced, u'.dirty, r) ∧
        r.val = rootOf u.parent.val x.val ∧
        ValidUF u' ∧
        u'.parent.val.length = u.parent.val.length ∧
        u'.prev_flat = u.prev_flat ∧
        u'.dirty = u.dirty ∧
        ∀ y, y < u.parent.val.length → rootOf u'.parent.val y = rootOf u.parent.val y by
    obtain ⟨r, u', hloop, hroot, hv', hlen, hpf, hdirty, hroots⟩ := h x.val u x rfl hv hx
    refine ⟨r, u', ?_, hroot, hv', hlen, hpf, hdirty, hroots⟩
    unfold uf.UnionFind.find_mut
    rw [hloop]
    simp only [Bind.bind, Aeneas.Std.bind_ok]
    rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u x hxn hv hx
    have hcx : (UScalar.cast .Usize x).val = x.val := U32.cast_Usize_val_eq x
    by_cases heq : u.parent.val[x.val] = x
    · have hdone : uf.UnionFind.find_mut_loop.body u x =
          ok (ControlFlow.done (u.parent, u.prev_flat, u.displaced, u.dirty, x)) := by
        unfold uf.UnionFind.find_mut_loop.body
        simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
        rw [vec_index_usize u.parent (UScalar.cast .Usize x) (by rw [hcx]; exact hx)]
        simp only [Aeneas.Std.bind_ok]
        have hpget : u.parent.val[(UScalar.cast .Usize x).val]'(by rw [hcx]; exact hx) =
            u.parent.val[x.val] := by congr 1
        rw [hpget, if_pos heq]
      refine ⟨x, u, ?_, (rootOf_of_fixed u.parent.val hx (by rw [heq])).symm,
        hv, rfl, rfl, rfl, fun _ _ => rfl⟩
      unfold uf.UnionFind.find_mut_loop
      exact loop_step_done _ hdone
    · have hle := hv.parent_valid x.val hx
      have hne_val : u.parent.val[x.val].val ≠ x.val := fun h => heq (UScalar.eq_of_val_eq h)
      have hplt : u.parent.val[x.val].val < x.val := by omega
      have hpx : u.parent.val[x.val].val < u.parent.val.length := by omega
      have hcp : (UScalar.cast .Usize u.parent.val[x.val]).val = u.parent.val[x.val].val :=
        U32.cast_Usize_val_eq _
      let gp := u.parent.val[u.parent.val[x.val].val]
      let v' : alloc.vec.Vec U32 := Slice.set u.parent (UScalar.cast .Usize x) gp
      let u1 : uf.UnionFind := { u with parent := v' }
      have hcont : uf.UnionFind.find_mut_loop.body u x = ok (ControlFlow.cont (u1, gp)) := by
        unfold uf.UnionFind.find_mut_loop.body
        simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
        rw [vec_index_usize u.parent (UScalar.cast .Usize x) (by rw [hcx]; exact hx)]
        simp only [Aeneas.Std.bind_ok]
        have hpget : u.parent.val[(UScalar.cast .Usize x).val]'(by rw [hcx]; exact hx) =
            u.parent.val[x.val] := by congr 1
        rw [hpget, if_neg heq]
        rw [vec_index_usize u.parent (UScalar.cast .Usize u.parent.val[x.val]) (by rw [hcp]; exact hpx)]
        simp only [Aeneas.Std.bind_ok]
        have hgpget : u.parent.val[(UScalar.cast .Usize u.parent.val[x.val]).val]'(by rw [hcp]; exact hpx) =
            gp := by congr 1
        rw [hgpget]
        rw [vec_index_mut_usize u.parent (UScalar.cast .Usize x) (by rw [hcx]; exact hx)]
        rfl
      have hv'_val : v'.val = u.parent.val.set x.val gp := by
        show (Slice.set u.parent (UScalar.cast .Usize x) gp).val = _
        simp [Slice.set, Slice.setAtNat, hcx]
      obtain ⟨hvp1, hroots1⟩ := path_halve_preserves u.parent.val hv.parent_valid hx
      have hgp_le : gp.val ≤ u.parent.val[x.val].val := hv.parent_valid _ hpx
      have hclean_eq : u.dirty = false → v'.val = u.parent.val := by
        intro hclean
        have hflat_p : u.parent.val[u.parent.val[x.val].val].val =
            rootOf u.parent.val u.parent.val[x.val].val := hv.clean_flat hclean _ hpx
        have hflat_x : u.parent.val[x.val].val = rootOf u.parent.val x.val :=
          hv.clean_flat hclean _ hx
        have hgp_eq_p : gp = u.parent.val[x.val] := by
          apply UScalar.eq_of_val_eq
          rw [hflat_p, ← rootOf_step u.parent.val hv.parent_valid hx, ← hflat_x]
        rw [hv'_val, hgp_eq_p, List.set_getElem_self]
      have hv1 : ValidUF u1 :=
        { parent_valid := by simpa [u1, hv'_val] using hvp1
          prev_flat_le := by simp [u1, hv'_val]; exact hv.prev_flat_le
          clean_flat := fun hclean i hi => by
            have heqv := hclean_eq hclean
            simp only [u1, heqv] at hi ⊢
            exact hv.clean_flat hclean i hi
          clean_prev_prefix := fun hclean i hi1 hi2 => by
            have heqv := hclean_eq hclean
            simp only [u1, heqv] at hi2 ⊢
            exact hv.clean_prev_prefix hclean i hi1 hi2
          clean_prev_tail := fun hclean hne_pf i hi hge => by
            have heqv := hclean_eq hclean
            simp only [u1, heqv] at hi ⊢
            exact hv.clean_prev_tail hclean hne_pf i hi hge }
      have hgp_lt_n : gp.val < n := by omega
      have hgp_len : gp.val < u1.parent.val.length := by simp [u1, hv'_val]; omega
      obtain ⟨r, u', hloop', hroot', hv', hlen', hpf', hdirty', hroots'⟩ :=
        ih gp.val hgp_lt_n u1 gp rfl hv1 hgp_len
      refine ⟨r, u', ?_, ?_, hv', ?_, hpf', hdirty', ?_⟩
      · unfold uf.UnionFind.find_mut_loop
        rw [loop_step_cont _ hcont]
        exact hloop'
      · rw [hroot']
        have h1 : rootOf u1.parent.val gp.val = rootOf u.parent.val gp.val := by
          simpa [u1, hv'_val] using hroots1 gp.val (by omega)
        rw [h1]
        rw [rootOf_step u.parent.val hv.parent_valid hx,
            rootOf_step u.parent.val hv.parent_valid hpx]
      · simpa [u1, hv'_val] using hlen'
      · intro y hy
        have hy1 : y < u1.parent.val.length := by simp [u1, hv'_val]; exact hy
        rw [hroots' y hy1]
        simpa [u1, hv'_val] using hroots1 y hy

private theorem union_set_roots (parent : List U32) (hvp : ValidParent parent)
    {lo hi : U32} (hlo_lt : lo.val < hi.val) (hhi_len : hi.val < parent.length)
    (hlo_fix : (parent[lo.val]'(by omega)).val = lo.val)
    (hhi_fix : (parent[hi.val]'hhi_len).val = hi.val) :
    let parent' := parent.set hi.val lo
    ValidParent parent' ∧
    ∀ y, y < parent.length →
      rootOf parent' y = if rootOf parent y = hi.val then lo.val else rootOf parent y := by
  intro parent'
  have hvp' : ValidParent parent' := by
    intro i hilen
    simp only [parent', List.length_set] at hilen
    by_cases hihi : i = hi.val
    · subst hihi
      simp only [parent', List.getElem_set_self]
      omega
    · simp only [parent', List.getElem_set_ne (Ne.symm hihi)]
      exact hvp i hilen
  have hlo_root' : rootOf parent' lo.val = lo.val := by
    apply rootOf_of_fixed parent' (by simp [parent']; omega)
    simp [parent', List.getElem_set_ne (by omega : hi.val ≠ lo.val), hlo_fix]
  refine ⟨hvp', ?_⟩
  intro y hy
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hyhi : y = hi.val
    · subst hyhi
      rw [rootOf_of_fixed parent hy hhi_fix, if_pos rfl]
      rw [rootOf_step parent' hvp' (by simp [parent', hy])]
      have hset : (parent'[hi.val]'(by simp [parent', hy])).val = lo.val := by simp [parent']
      rw [hset, hlo_root']
    · have hget : parent'[y]'(by simp [parent', hy]) = parent[y] := by
        simp [parent', List.getElem_set_ne (Ne.symm hyhi)]
      by_cases hfix : parent[y].val = y
      · rw [rootOf_of_fixed parent' (by simp [parent', hy]) (by rw [hget]; exact hfix),
            rootOf_of_fixed parent hy hfix, if_neg hyhi]
      · have hlt : parent[y].val < y := by have := hvp y hy; omega
        rw [rootOf_step parent' hvp' (by simp [parent', hy]), rootOf_step parent hvp hy, hget]
        exact ih parent[y].val hlt (by omega)

/-- `union` preserves `ValidUF`, returns `min(root a, root b)`, and merges the
    equivalence classes of `a` and `b` without affecting any other equivalence class. -/
theorem union_correct (u : uf.UnionFind) (hv : ValidUF u) (a b : U32)
    (ha : a.val < u.parent.val.length) (hb : b.val < u.parent.val.length) :
    ∃ r u', uf.UnionFind.union u a b = ok (r, u') ∧
      ValidUF u' ∧
      u'.parent.val.length = u.parent.val.length ∧
      r.val = min (rootOf u.parent.val a.val) (rootOf u.parent.val b.val) ∧
      ∀ y, y < u.parent.val.length →
        rootOf u'.parent.val y =
          if rootOf u.parent.val y = max (rootOf u.parent.val a.val) (rootOf u.parent.val b.val)
          then r.val
          else rootOf u.parent.val y := by
  unfold uf.UnionFind.union
  obtain ⟨ra, u1, hfa, hra, hv1, hlen1, _, _, hroots1⟩ := find_mut_correct u hv a ha
  rw [hfa, bind_ok_pair]
  obtain ⟨rb, u2, hfb, hrb, hv2, hlen2, _, _, hroots2⟩ := find_mut_correct u1 hv1 b (by omega)
  rw [hfb, bind_ok_pair]
  have hrb_orig : rb.val = rootOf u.parent.val b.val := by
    rw [hrb, hroots1 b.val hb]
  have hroots12 : ∀ y, y < u.parent.val.length → rootOf u2.parent.val y = rootOf u.parent.val y := by
    intro y hy
    rw [hroots2 y (by omega), hroots1 y hy]
  by_cases heq : ra = rb
  · rw [if_pos heq]
    have hval_eq : ra.val = rb.val := congrArg UScalar.val heq
    refine ⟨ra, u2, rfl, hv2, by omega, by omega, ?_⟩
    intro y hy
    rw [hroots12 y hy]
    split_ifs with h <;> omega
  · rw [if_neg heq]
    have hne_val : ra.val ≠ rb.val := fun h => heq (UScalar.eq_of_val_eq h)
    have hra_len : ra.val < u2.parent.val.length := by
      have := rootOf_le u.parent.val a.val; omega
    have hrb_len : rb.val < u2.parent.val.length := by
      have := rootOf_le u.parent.val b.val; omega
    have hra_fix : (u2.parent.val[ra.val]'hra_len).val = ra.val := by
      have h1 := rootOf_is_fixed u2.parent.val hv2.parent_valid (by omega : a.val < u2.parent.val.length)
      have hr_eq : rootOf u2.parent.val a.val = ra.val := by rw [hroots12 a.val ha, hra]
      simpa [hr_eq] using h1.2
    have hrb_fix : (u2.parent.val[rb.val]'hrb_len).val = rb.val := by
      have h1 := rootOf_is_fixed u2.parent.val hv2.parent_valid (by omega : b.val < u2.parent.val.length)
      have hr_eq : rootOf u2.parent.val b.val = rb.val := by rw [hroots12 b.val hb, hrb_orig]
      simpa [hr_eq] using h1.2
    let lo : U32 := if ra < rb then ra else rb
    let hi : U32 := if ra < rb then rb else ra
    have hbranch : (if ra < rb then ok (ra, rb) else ok (rb, ra)) = ok (lo, hi) := by
      by_cases hlt : ra < rb <;> simp [lo, hi, hlt]
    rw [hbranch, bind_ok_pair]
    simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
    have hlo_lt_hi : lo.val < hi.val := by
      by_cases hlt : ra < rb
      · have : ra.val < rb.val := hlt; simp [lo, hi, hlt]; omega
      · have : ¬ (ra.val < rb.val) := hlt; simp [lo, hi, hlt]; omega
    have hhi_len : hi.val < u2.parent.val.length := by
      by_cases hlt : ra < rb <;> simp [hi, hlt, hra_len, hrb_len]
    have hlo_fix : (u2.parent.val[lo.val]'(by omega)).val = lo.val := by
      by_cases hlt : ra < rb <;> simp [lo, hlt, hra_fix, hrb_fix]
    have hhi_fix : (u2.parent.val[hi.val]'hhi_len).val = hi.val := by
      by_cases hlt : ra < rb <;> simp [hi, hlt, hra_fix, hrb_fix]
    have hchi : (UScalar.cast .Usize hi).val = hi.val := U32.cast_Usize_val_eq hi
    rw [vec_index_mut_usize u2.parent (UScalar.cast .Usize hi) (by rw [hchi]; exact hhi_len)]
    let v' : alloc.vec.Vec U32 := Slice.set u2.parent (UScalar.cast .Usize hi) lo
    have hv'_val : v'.val = u2.parent.val.set hi.val lo := by
      show (Slice.set u2.parent (UScalar.cast .Usize hi) lo).val = _
      simp [Slice.set, Slice.setAtNat, hchi]
    obtain ⟨hvp', hroots'⟩ :=
      union_set_roots u2.parent.val hv2.parent_valid hlo_lt_hi hhi_len hlo_fix hhi_fix
    have hlo_min : lo.val = min (rootOf u.parent.val a.val) (rootOf u.parent.val b.val) := by
      by_cases hlt : ra < rb
      · have : ra.val < rb.val := hlt; simp [lo, hlt]; omega
      · have : ¬ (ra.val < rb.val) := hlt; simp [lo, hlt]; omega
    have hhi_max : hi.val = max (rootOf u.parent.val a.val) (rootOf u.parent.val b.val) := by
      by_cases hlt : ra < rb
      · have : ra.val < rb.val := hlt; simp [hi, hlt]; omega
      · have : ¬ (ra.val < rb.val) := hlt; simp [hi, hlt]; omega
    refine ⟨lo, { u2 with parent := v', dirty := true }, rfl, ?_, by simp [hv'_val]; omega, hlo_min, ?_⟩
    · exact
        { parent_valid := by simpa [hv'_val] using hvp'
          prev_flat_le := by simp [hv'_val]; exact hv2.prev_flat_le
          clean_flat := fun hfalse => by cases hfalse
          clean_prev_prefix := fun hfalse => by cases hfalse
          clean_prev_tail := fun hfalse => by cases hfalse }
    · intro y hy
      have h1 := hroots' y (by omega)
      rw [hroots12 y hy] at h1
      simpa [hv'_val, hhi_max] using h1

private theorem flatten_fast_step_preserves (orig : List U32) (hvp0 : ValidParent orig)
    (v : List U32) (k : Nat) (hvp : ValidParent v) (hlen : v.length = orig.length)
    (hk : k < v.length)
    (hflat : ∀ (j : Nat) (hj : j < k), (v[j]'(by omega)).val = rootOf orig j)
    (hroots : ∀ j, j < v.length → rootOf v j = rootOf orig j) :
    let p := v[k].val
    let root := v[p]'(by have := hvp k hk; omega)
    let v' := v.set k root
    ValidParent v' ∧
    v'.length = orig.length ∧
    (∀ (j : Nat) (hj : j < k + 1), (v'[j]'(by simp [v']; omega)).val = rootOf orig j) ∧
    (∀ j, j < v'.length → rootOf v' j = rootOf orig j) := by
  intro p root v'
  have hpk : p ≤ k := hvp k hk
  have hroot_eq : root.val = rootOf orig k := by
    by_cases hpeq : p = k
    · have h1 : root = v[k] := by simp [root, hpeq]
      have hfix : v[k].val = k := hpeq
      have hr := hroots k hk
      rw [rootOf_of_fixed v hk hfix] at hr
      rw [h1, hfix, hr]
      exact (rootOf_idempotent orig hvp0 k).symm
    · have hplt : p < k := by omega
      have h1 : root.val = rootOf orig p := hflat p hplt
      have h2 := hroots k hk
      rw [rootOf_step v hvp hk] at h2
      have h3 := hroots p (by omega)
      change rootOf v p = rootOf orig k at h2
      omega
  obtain ⟨hvp', hroots'⟩ := path_halve_preserves v hvp hk
  refine ⟨hvp', by simp [v', hlen], ?_, ?_⟩
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      simp only [v', List.getElem_set_self]
      exact hroot_eq
    · simp only [v', List.getElem_set_ne (Ne.symm hjk)]
      exact hflat j (by omega)
  · intro j hj
    simp only [v', List.length_set] at hj
    rw [hroots' j hj, hroots j hj]

private theorem flatten_fast_loop_correct (orig : List U32) (hvp0 : ValidParent orig)
    (len : Usize) (hlen_eq : len.val = orig.length) :
    ∀ (rem : Nat) (k : Usize) (v : alloc.vec.Vec U32),
      rem = len.val - k.val →
      (hkle : k.val ≤ len.val) →
      ValidParent v.val →
      (hvlen : v.val.length = orig.length) →
      (∀ (j : Nat) (hj : j < k.val), (v.val[j]'(by omega)).val = rootOf orig j) →
      (∀ j, j < v.val.length → rootOf v.val j = rootOf orig j) →
      ∃ v', uf.UnionFind.flatten_fast_loop { start := k, «end» := len } v = ok v' ∧
        ValidParent v'.val ∧
        v'.val.length = orig.length ∧
        (∀ (j : Nat) (hj : j < v'.val.length), v'.val[j].val = rootOf orig j) ∧
        (∀ j, j < v'.val.length → rootOf v'.val j = rootOf orig j) := by
  intro rem
  induction rem with
  | zero =>
    intro k v hrem hkle hvp hvlen hflat hroots
    have hkeq : k.val = len.val := by omega
    have hnext : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep { start := k, «end» := len } =
        ok (core.option.Option.None, { start := k, «end» := len }) := by
      simp [core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
        core.IteratorRange.next,
        core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, hkeq]
    have hdone : uf.UnionFind.flatten_fast_loop.body { start := k, «end» := len } v =
        ok (ControlFlow.done v) := by
      unfold uf.UnionFind.flatten_fast_loop.body
      rw [hnext]
      rfl
    refine ⟨v, ?_, hvp, hvlen, fun j hj => hflat j (by omega), hroots⟩
    unfold uf.UnionFind.flatten_fast_loop
    exact loop_step_done _ hdone
  | succ rem ih =>
    intro k v hrem hkle hvp hvlen hflat hroots
    have hklt : k.val < len.val := by omega
    have hk_max : k.val + 1 ≤ Usize.max := by have := len.hBounds; scalar_tac
    let k1 : Usize := Usize.ofNatCore (k.val + 1) (by scalar_tac)
    have hk1_val : k1.val = k.val + 1 := by simp [k1]
    have hcmp : compare k.val len.val = Ordering.lt := by
      simp [compare, compareOfLessAndEq, hklt]
    have hovf : core.num.Usize.overflowing_add k 1#usize = ok (k1, false) := by
      simp only [core.num.Usize.overflowing_add]
      have h1v : (1#usize).val = 1 := by scalar_tac
      have hlt_pow : k.val + (1#usize).val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      apply congrArg ok
      apply Prod.ext
      · apply UScalar.eq_of_val_eq
        change (BitVec.ofNat UScalarTy.Usize.numBits (k.val + (1#usize).val)).toNat = k1.val
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow, h1v, hk1_val]
      · change BitVec.uaddOverflow k.bv (1#usize).bv = false
        rw [BitVec.uaddOverflow]
        simp only [decide_eq_false_iff_not, not_le]
        exact hlt_pow
    have hfwd : core.Usize.Insts.CoreIterRangeStep.forward_checked k 1#usize =
        ok (core.option.Option.Some k1) := by
      simp only [core.Usize.Insts.CoreIterRangeStep.forward_checked,
        core.num.Usize.checked_add,
        core.convert.TryFromUTInfallible.Blanket.try_from,
        core.convert.From.Blanket.from,
        Bind.bind, Aeneas.Std.bind_ok]
      rw [hovf]
      rfl
    have hnext : core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
        core.Usize.Insts.CoreIterRangeStep { start := k, «end» := len } =
        ok (core.option.Option.Some k, { start := k1, «end» := len }) := by
      have hcl : core.Usize.Insts.CoreCloneClone.clone k = ok k := rfl
      simp only [core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
        core.IteratorRange.next,
        core.Usize.Insts.CoreCmpPartialOrdUsize, core.mkUPartialOrd, hcmp,
        Bind.bind, Aeneas.Std.bind_ok, ↓reduceIte, hcl, hfwd]
    have hkv : k.val < v.val.length := by omega
    have hcp : (UScalar.cast .Usize v.val[k.val]).val = v.val[k.val].val := U32.cast_Usize_val_eq _
    have hpv : v.val[k.val].val < v.val.length := by have := hvp k.val hkv; omega
    let v1 : alloc.vec.Vec U32 := Slice.set v k v.val[v.val[k.val].val]
    have hcont : uf.UnionFind.flatten_fast_loop.body { start := k, «end» := len } v =
        ok (ControlFlow.cont ({ start := k1, «end» := len }, v1)) := by
      unfold uf.UnionFind.flatten_fast_loop.body
      rw [hnext, bind_ok_pair]
      dsimp only
      rw [vec_index_usize v k hkv]
      simp only [lift, Bind.bind, Aeneas.Std.bind_ok]
      rw [vec_index_usize v (UScalar.cast .Usize v.val[k.val]) (by rw [hcp]; exact hpv)]
      simp only [Aeneas.Std.bind_ok]
      have hrootget : v.val[(UScalar.cast .Usize v.val[k.val]).val]'(by rw [hcp]; exact hpv) =
          v.val[v.val[k.val].val] := by congr 1
      rw [hrootget]
      rw [vec_index_mut_usize v k hkv]
      rfl
    have hv1_val : v1.val = v.val.set k.val v.val[v.val[k.val].val] := by
      show (Slice.set v k v.val[v.val[k.val].val]).val = _
      simp [Slice.set, Slice.setAtNat]
    obtain ⟨hvp1, hvlen1, hflat1, hroots1⟩ :=
      flatten_fast_step_preserves orig hvp0 v.val k.val hvp hvlen hkv hflat hroots
    obtain ⟨v', hloop', hvp', hvlen', hflat', hroots'⟩ :=
      ih k1 v1 (by omega) (by omega) (by simpa [hv1_val] using hvp1)
        (by simpa [hv1_val] using hvlen1)
        (by intro j hj; simpa [hv1_val] using hflat1 j (by omega))
        (by intro j hj; simpa [hv1_val] using hroots1 j (by simpa [hv1_val] using hj))
    refine ⟨v', ?_, hvp', hvlen', hflat', hroots'⟩
    unfold uf.UnionFind.flatten_fast_loop
    rw [loop_step_cont _ hcont]
    exact hloop'

private theorem u32_mapM_clone (l : List U32) :
    l.mapM core.U32.Insts.CoreCloneClone.clone = ok l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have hcl : core.U32.Insts.CoreCloneClone.clone a = ok a := rfl
    simp [List.mapM_cons, hcl, ih]
    rfl

private theorem vec_resize_u32_len (v : alloc.vec.Vec U32) (n : Usize) (x : U32)
    (hle : v.val.length ≤ n.val) :
    ∃ v', alloc.vec.Vec.resize core.U32.Insts.CoreCloneClone v n x = ok v' ∧
      v'.val.length = n.val := by
  unfold alloc.vec.Vec.resize
  have hlen : rust_primitives.sequence.seq_len v =
      ok (Usize.ofNatCore v.val.length (by have := v.property; scalar_tac)) := by
    simp [rust_primitives.sequence.seq_len, Slice.len]
  rw [hlen]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  let l : Usize := Usize.ofNatCore v.val.length (by have := v.property; scalar_tac)
  have hl : l.val = v.val.length := by simp [l]
  by_cases hgt : n > l
  · rw [if_pos hgt]
    have hgtv : v.val.length < n.val := by have : l.val < n.val := hgt; omega
    let diff : Usize := Usize.ofNatCore (n.val - v.val.length) (by have := n.hBounds; scalar_tac)
    have hsub : n - l = ok diff := by
      have hs := UScalar.sub_equiv n l
      cases heq : n - l with
      | ok out =>
        simp only [heq] at hs
        apply congrArg ok
        apply UScalar.eq_of_val_eq
        have : diff.val = n.val - v.val.length := by simp [diff]
        omega
      | fail e => simp only [heq] at hs; omega
      | div => simp [heq] at hs
    rw [hsub]
    simp only [Aeneas.Std.bind_ok]
    have hdiff_val : diff.val = n.val - v.val.length := by simp [diff]
    have hdiff_pos : diff.val ≠ 0 := by omega
    let extra : alloc.vec.Vec U32 :=
      ⟨List.replicate (diff.val - 1) x ++ [x], by simp; have := n.hBounds; scalar_tac⟩
    have hcreate : rust_primitives.sequence.seq_create core.U32.Insts.CoreCloneClone x diff =
        ok extra := by
      unfold rust_primitives.sequence.seq_create
      rw [if_neg hdiff_pos, u32_mapM_clone]
      simp [extra]
      split_ifs with h
      · rfl
      · have := n.hBounds; scalar_tac
    rw [hcreate]
    simp only [Aeneas.Std.bind_ok]
    have hcomb_len : (v.val ++ extra.val).length = n.val := by
      simp [extra, hdiff_val]; omega
    have hcomb_le : (v.val ++ extra.val).length ≤ Usize.max := by
      rw [hcomb_len]; have := n.hBounds; scalar_tac
    have hconcat : rust_primitives.sequence.seq_concat v extra =
        ok (⟨v.val ++ extra.val, hcomb_le⟩, Slice.new U32) := by
      unfold rust_primitives.sequence.seq_concat
      rw [dif_pos hcomb_le]
      rfl
    refine ⟨⟨v.val ++ extra.val, hcomb_le⟩, ?_, hcomb_len⟩
    rw [hconcat]
    rfl
  · rw [if_neg hgt]
    have heqv : n.val = v.val.length := by
      have : ¬ (l.val < n.val) := hgt; omega
    have hdrain : rust_primitives.sequence.seq_drain v n l =
        ok (⟨(v.val.drop n.val).take (l.val - n.val), by simp; have := v.property; omega⟩,
            ⟨v.val.take n.val ++ v.val.drop l.val, by simp; have := v.property; omega⟩) := by
      unfold rust_primitives.sequence.seq_drain
      have hcond : n.val ≤ l.val ∧ l.val ≤ v.length := by
        simp [Slice.length]; omega
      simp [hcond]
    rw [hdrain]
    simp only [Aeneas.Std.bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp [hl, heqv]

/-- `flatten_fast` flattens every node to depth ≤ 1 while preserving all roots,
    clears `dirty`, preserves `ValidUF`, and when dirty keeps `prev_flat`
    synchronized with `parent` whenever `prev_flat` was populated. -/
theorem flatten_fast_correct (u : uf.UnionFind) (hv : ValidUF u) :
    ∃ changed u', uf.UnionFind.flatten_fast u = ok (changed, u') ∧
      changed = u.dirty ∧
      ValidUF u' ∧
      u'.dirty = false ∧
      u'.parent.val.length = u.parent.val.length ∧
      (∀ (i : Nat) (hi : i < u'.parent.val.length), u'.parent.val[i].val = rootOf u.parent.val i) ∧
      (u.dirty = true → u.prev_flat.val ≠ [] → u'.prev_flat.val = u'.parent.val) := by
  unfold uf.UnionFind.flatten_fast
  cases hd : u.dirty with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨false, u, rfl, rfl, hv, hd, rfl, hv.clean_flat hd, fun h => by cases h⟩
  | true =>
    simp only [↓reduceIte]
    let len : Usize := Usize.ofNatCore u.parent.val.length (by have := u.parent.property; scalar_tac)
    have hlen : alloc.vec.Vec.len u.parent = ok len := by
      simp [alloc.vec.Vec.len, rust_primitives.sequence.seq_len, Slice.len, len]
    rw [hlen]
    simp only [Bind.bind, Aeneas.Std.bind_ok]
    have hlen_val : len.val = u.parent.val.length := by simp [len]
    have h0 : (0#usize).val = 0 := by scalar_tac
    obtain ⟨v', hloop, hvp', hvlen', hflat', hroots'⟩ :=
      flatten_fast_loop_correct u.parent.val hv.parent_valid len hlen_val
        len.val 0#usize u.parent (by omega) (by omega) hv.parent_valid rfl
        (fun j hj => by omega) (fun _ _ => rfl)
    rw [hloop]
    simp only [Aeneas.Std.bind_ok]
    by_cases hpf_empty : u.prev_flat.val = []
    · have hempty : alloc.vec.Vec.is_empty u.prev_flat = ok true := by
        simp only [alloc.vec.Vec.is_empty, rust_primitives.sequence.seq_len, Slice.len,
          hpf_empty, List.length_nil, Bind.bind, Aeneas.Std.bind_ok]
        have hz : Usize.ofNatCore 0 (by scalar_tac) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
        simp [hz]
      rw [hempty]
      simp only [Aeneas.Std.bind_ok, ↓reduceIte]
      refine ⟨true, { u with parent := v', dirty := false }, rfl, rfl, ?_, rfl, hvlen', hflat',
        fun _ h => False.elim (h hpf_empty)⟩
      exact
        { parent_valid := hvp'
          prev_flat_le := by simp [hpf_empty]
          clean_flat := fun _ i hi => by rw [hflat' i hi, hroots' i hi]
          clean_prev_prefix := fun _ i hi1 _ => by simp [hpf_empty] at hi1
          clean_prev_tail := fun _ h => False.elim (h hpf_empty) }
    · have hne_empty : alloc.vec.Vec.is_empty u.prev_flat = ok false := by
        simp only [alloc.vec.Vec.is_empty, rust_primitives.sequence.seq_len, Slice.len,
          Bind.bind, Aeneas.Std.bind_ok]
        have hpos : 0 < u.prev_flat.val.length := List.length_pos_of_ne_nil hpf_empty
        have hne0 : Usize.ofNatCore u.prev_flat.val.length (by have := u.prev_flat.property; scalar_tac) ≠ 0#usize := by
          intro heq
          have := congrArg UScalar.val heq
          scalar_tac
        simp [hne0]
      rw [hne_empty]
      simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨v1, hres, hv1_len⟩ := vec_resize_u32_len u.prev_flat len 0#u32 (by rw [hlen_val]; exact hv.prev_flat_le)
      rw [hres]
      simp only [Aeneas.Std.bind_ok]
      let v1s : Slice U32 := v1
      let v's : Slice U32 := v'
      let idBack : Slice U32 → alloc.vec.Vec U32 := fun s => s
      have hderef_mut : alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut v1 =
          ok (v1s, idBack) := by
        simp [alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut,
          alloc.vec.Vec.as_mut_slice, rust_primitives.sequence.seq_to_slice_mut, v1s, idBack]
      have hderef : alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v' = ok v's := by
        simp [alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref,
          alloc.vec.Vec.as_slice, rust_primitives.sequence.seq_to_slice, v's]
      have hstep1 : (do
          let (s, deref_mut_back) ← alloc.vec.Vec.Insts.CoreOpsDerefDerefMutSlice.deref_mut v1
          let s1 ← alloc.vec.Vec.Insts.CoreOpsDerefDerefSlice.deref v'
          let s2 ← core.slice.Slice.copy_from_slice core.U32.Insts.CoreMarkerCopy s s1
          let v2 ← alloc.vec.Vec.clear u.displaced
          let v3 := deref_mut_back s2
          ok (true, ({ parent := v', prev_flat := v3, displaced := v2, dirty := false } : uf.UnionFind))) =
          ok (true, ({ parent := v', prev_flat := v', displaced := Slice.new U32, dirty := false } : uf.UnionFind)) := by
        have hbind1 : ∀ {α β : Type} (a : α) (f : α → RustM β), Bind.bind (ok a) f = f a := fun _ _ => rfl
        rw [hderef_mut, bind_ok_pair, hderef, hbind1]
        have hcopy : core.slice.Slice.copy_from_slice core.U32.Insts.CoreMarkerCopy v1s v's = ok v's := by
          simp only [core.slice.Slice.copy_from_slice, rust_primitives.slice.slice_clone_from_slice,
            core.U32.Insts.CoreMarkerCopy]
          have heq_len : v1s.length = v's.length := by simp [v1s, v's, Slice.length, hv1_len, hlen_val, hvlen']
          rw [if_pos heq_len]
          have hmap : v's.val.mapM core.U32.Insts.CoreCloneClone.clone = ok v's.val := u32_mapM_clone v's.val
          split
          · rename_i cloned hcl; rw [hmap] at hcl; cases hcl; rfl
          · rename_i e he; rw [hmap] at he; cases he
          · rename_i hd; rw [hmap] at hd; cases hd
        rw [hcopy, hbind1]
        have hclear : alloc.vec.Vec.clear u.displaced = ok (Slice.new U32) := by
          simp [alloc.vec.Vec.clear, rust_primitives.sequence.seq_empty]
          rfl
        rw [hclear]
        rfl
      refine ⟨true, { parent := v', prev_flat := v', displaced := Slice.new U32, dirty := false },
        hstep1, rfl, ?_, rfl, hvlen', hflat', fun _ _ => rfl⟩
      exact
        { parent_valid := hvp'
          prev_flat_le := Nat.le_refl _
          clean_flat := fun _ i hi => by rw [hflat' i hi, hroots' i hi]
          clean_prev_prefix := fun _ i _ _ => rfl
          clean_prev_tail := fun _ _ i hi hge => by simp at hi hge; omega }

private theorem truncate_vec (v : alloc.vec.Vec U32) (n : Usize) :
    alloc.vec.Vec.truncate v n =
      ok ⟨v.val.take n.val, by simp; have := v.property; omega⟩ := by
  simp only [alloc.vec.Vec.truncate, rust_primitives.sequence.seq_len, Slice.len,
    Bind.bind, Aeneas.Std.bind_ok]
  split_ifs with h
  · have hle : n.val ≤ v.val.length := by scalar_tac
    simp [rust_primitives.sequence.seq_drain, Slice.length, hle]
  · have hle : v.val.length ≤ n.val := by scalar_tac
    simp [List.take_of_length_le hle]

private theorem rootOf_take (p : List U32) (n i : Nat) (hi : i < (p.take n).length) :
    rootOf (p.take n) i = rootOf p i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hip : i < p.length := by simp at hi; omega
    conv_lhs => rw [rootOf]
    conv_rhs => rw [rootOf]
    simp only [hi, hip, ↓reduceDIte, List.getElem_take]
    split_ifs with hlt
    · exact ih p[i].val hlt (lt_trans hlt hi)
    · rfl

/-- Truncation preserves the forest and roots of all retained IDs, including pending merges. -/
theorem truncate_correct (u : uf.UnionFind) (hv : ValidUF u) (n : Usize) :
    ∃ u', uf.UnionFind.truncate u n = ok u' ∧ ValidUF u' ∧
      u'.parent.val = u.parent.val.take n.val ∧
      u'.prev_flat.val = u.prev_flat.val.take n.val ∧
      u'.displaced.val = [] ∧ u'.dirty = u.dirty ∧
      ∀ i, i < u'.parent.val.length → rootOf u'.parent.val i = rootOf u.parent.val i := by
  have hclear : alloc.vec.Vec.clear u.displaced = ok (Slice.new U32) := by
    simp [alloc.vec.Vec.clear, rust_primitives.sequence.seq_empty]
    rfl
  simp only [uf.UnionFind.truncate, truncate_vec, hclear, Bind.bind, Aeneas.Std.bind_ok]
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rootOf_take _ _⟩
  constructor
  · intro i hi
    simp only [List.getElem_take]
    exact hv.parent_valid i (by simp at hi; omega)
  · simp only [List.length_take]
    have := hv.prev_flat_le
    omega
  · intro hd i hi
    rw [rootOf_take _ _ i hi, List.getElem_take]
    exact hv.clean_flat hd i (by simp at hi; omega)
  · intro hd i hp hi
    simp only [List.getElem_take]
    exact hv.clean_prev_prefix hd i (by simp at hp; omega) (by simp at hi; omega)
  · intro hd hn i hi hge
    rw [List.getElem_take]
    simp only [List.length_take] at hi hge
    exact hv.clean_prev_tail hd (fun h => hn (by simp [h])) i (by omega) (by omega)

end UnionFind

set_option pp.fullNames true

/-- info: 'UnionFind.new_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.new_valid

/-- info: 'UnionFind.make_set_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.make_set_correct

/-- info: 'UnionFind.find_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.find_correct

/-- info: 'UnionFind.find_one_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.find_one_correct

/-- info: 'UnionFind.find_mut_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.find_mut_correct

/-- info: 'UnionFind.union_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.union_correct

/-- info: 'UnionFind.flatten_fast_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.flatten_fast_correct

/-- info: 'UnionFind.truncate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.truncate_correct

/-- info: 'UnionFind.rootOf_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.rootOf_le

/-- info: 'UnionFind.rootOf_of_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.rootOf_of_ge

/-- info: 'UnionFind.rootOf_of_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.rootOf_of_fixed

/-- info: 'UnionFind.rootOf_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.rootOf_step

/-- info: 'UnionFind.rootOf_is_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.rootOf_is_fixed

/-- info: 'UnionFind.rootOf_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms UnionFind.rootOf_idempotent
