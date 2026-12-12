import RuleRewrites.Extraction.Types
import RuleRewrites.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels graphlog_lang.optimize graphlog_core.bytecode

namespace RuleRewrites

/-- All rows at one key. An omitted output asks only whether the key exists. -/
def atom {T V : Type} (rows : V → Prop) (eval : T → V) : core.option.Option T → Prop
  | .None => ∃ v, rows v
  | .Some x => rows (eval x)

/-- Effect on the retained atom and its new guard. -/
def applyMerge {T V : Type} (eval : T → V) (old : core.option.Option T) :
    FdMerge T → core.option.Option T × Prop
  | .Keep => (old, True)
  | .Attach x => (.Some x, True)
  | .Equate x y => (old, eval x = eval y)

/-- The cache tracks the surviving column. Every valuation matches the original
    pair iff it matches the surviving atom and the generated equality guard. -/
theorem merge_fd_outputs_preserves_matches {T V : Type}
    (cmp : core.cmp.PartialEq T T) (cl : core.clone.Clone T)
    (hclone : ∀ x, cl.clone x = ok x)
    (hne : ∀ x y, ∃ b, cmp.ne x y = ok b ∧ (b = false → x = y))
    (a b : core.option.Option T) (rows : V → Prop)
    (fd : ∀ x y, rows x → rows y → x = y) :
    ∃ edit cache, merge_fd_outputs cmp cl a b = ok (edit, cache) ∧
      ∀ eval : T → V, (applyMerge eval a edit).1 = cache ∧
        (atom rows eval a ∧ atom rows eval b ↔ atom rows eval cache ∧ (applyMerge eval a edit).2) := by
  cases a <;> cases b
  · exact ⟨.Keep, .None, rfl, fun _ => ⟨rfl, by simp [applyMerge]⟩⟩
  · rename_i y
    refine ⟨.Attach y, .Some y, ?_, fun eval => ⟨rfl, ?_⟩⟩
    · simp [merge_fd_outputs, hclone]
    · simp [atom, applyMerge]
      exact fun h => ⟨_, h⟩
  · rename_i x
    refine ⟨.Keep, .Some x, rfl, fun eval => ⟨rfl, ?_⟩⟩
    simp [atom, applyMerge]
    exact fun h => ⟨_, h⟩
  · rename_i x y
    obtain ⟨flag, hc, he⟩ := hne x y
    cases flag
    · cases he rfl
      exact ⟨.Keep, .Some x, by simp [merge_fd_outputs, hc], fun _ => ⟨rfl, by simp [applyMerge]⟩⟩
    · refine ⟨.Equate x y, .Some x, ?_, fun eval => ⟨rfl, ?_⟩⟩
      · simp [merge_fd_outputs, hc, hclone]
      · simp only [atom, applyMerge]
        exact ⟨fun ⟨hx, hy⟩ => ⟨hx, fd _ _ hx hy⟩,
          fun ⟨hx, hxy⟩ => ⟨hx, hxy ▸ hx⟩⟩

/-- info: 'RuleRewrites.merge_fd_outputs_preserves_matches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RuleRewrites.merge_fd_outputs_preserves_matches

/-- Trace of extracted calls for one key, with possibly many intervening atoms
    at other keys. Each call starts with the preceding call's cached column. -/
inductive MergeTrace {T : Type} (cmp : core.cmp.PartialEq T T) (cl : core.clone.Clone T) :
    core.option.Option T → List (core.option.Option T) →
    core.option.Option T → List (core.option.Option T × FdMerge T) → Prop where
  | done (x) : MergeTrace cmp cl x [] x []
  | step {x y z rest final edits edit}
      (run : merge_fd_outputs cmp cl x y = ok (edit, z))
      (tail : MergeTrace cmp cl z rest final edits) :
      MergeTrace cmp cl x (y :: rest) final ((x, edit) :: edits)

/-- Every finite group of same-key atoms reduces to a single match plus guards. -/
theorem merge_fd_group_preserves_matches {T V : Type}
    (cmp : core.cmp.PartialEq T T) (cl : core.clone.Clone T)
    (hclone : ∀ x, cl.clone x = ok x)
    (hne : ∀ x y, ∃ b, cmp.ne x y = ok b ∧ (b = false → x = y))
    (first : core.option.Option T) (rest : List (core.option.Option T))
    (rows : V → Prop) (fd : ∀ x y, rows x → rows y → x = y) :
    ∃ final edits, MergeTrace cmp cl first rest final edits ∧
      ∀ eval : T → V, (∀ x ∈ first :: rest, atom rows eval x) ↔
        atom rows eval final ∧ (∀ e ∈ edits, (applyMerge eval e.1 e.2).2) := by
  induction rest generalizing first with
  | nil => exact ⟨first, [], .done first, by simp⟩
  | cons y rest ih =>
    obtain ⟨edit, cache, run, pair⟩ :=
      merge_fd_outputs_preserves_matches cmp cl hclone hne first y rows fd
    obtain ⟨final, edits, trace, tail⟩ := ih cache
    refine ⟨final, (first, edit) :: edits, .step run trace, fun eval => ?_⟩
    specialize tail eval
    simp only [List.forall_mem_cons] at tail ⊢
    rw [← and_assoc, (pair eval).2]
    exact ⟨fun ⟨⟨h, g⟩, r⟩ => let t := tail.mp ⟨h, r⟩; ⟨t.1, g, t.2⟩,
      fun ⟨f, g, e⟩ => let t := tail.mpr ⟨f, e⟩; ⟨⟨t.1, g⟩, t.2⟩⟩

/-- info: 'RuleRewrites.merge_fd_group_preserves_matches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RuleRewrites.merge_fd_group_preserves_matches

/-- Values after resolution by the VM. Pool entries are interned, whereas
    different external slots may refer to the same scalar. -/
inductive Value where
  | scalar (n : UInt32)
  | integer (n : Int)
  | string (s : String)
  | scalarOption (v : Option UInt32)
  | noNode
  | emptyList

def resolve (ints : UInt32 → Int) (strings : UInt32 → String)
    (external : UInt32 → UInt32) : ConstVal → Value
  | .Raw x => .scalar x
  | .IntPool i => .integer (ints i)
  | .StrPool i => .string (strings i)
  | .ScalarOptionSome x => .scalarOption (some x)
  | .ScalarOptionNone => .scalarOption none
  | .NodeOptionNone => .noNode
  | .EmptyNodeList => .emptyList
  | .ExternSlot i => .scalar (external i)

/-- A reported contradiction makes an equality impossible and a disequality
    redundant, even for runtime bindings that alias other constants. -/
theorem consts_known_distinct_sound (a b : ConstVal)
    (ints : UInt32 → Int) (strings : UInt32 → String) (external : UInt32 → UInt32)
    (hi : Function.Injective ints) (hs : Function.Injective strings) :
    ∃ flag, consts_known_distinct a b = ok flag ∧
      (flag = true → resolve ints strings external a ≠ resolve ints strings external b) := by
  cases a <;> cases b <;> simp [consts_known_distinct, resolve, hi.eq_iff, hs.eq_iff]

/-- info: 'RuleRewrites.consts_known_distinct_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms RuleRewrites.consts_known_distinct_sound

/-- At a fixed key, observe the row and the binding introduced by an insert
    without explicit output or payload. A miss obtains a fresh value. -/
def insertEffect {V : Type} (row : Option V) (fresh : V) (dst : core.option.Option U32) :
    Option V × Option (U32 × V) :=
  let v := row.getD fresh
  (some v, match dst with
    | .None => none
    | .Some reg => some (reg, v))

def reuseEffect {T V : Type} (eval : T → V) (row : Option V) (fresh : V)
    (dst : core.option.Option U32) : InsertReuse T → Option V × Option (U32 × V)
  | .Insert => insertEffect row fresh dst
  | .Drop => (row, none)
  | .Bind reg out => (row, some (reg, eval out))

/-- For a stable partition the cache witnesses a live row, possibly without
    its output. For a mutable partition the row may have changed or disappeared. -/
theorem reuse_insert_preserves_effect {T V : Type}
    (cl : core.clone.Clone T) (hclone : ∀ x, cl.clone x = ok x)
    (unstable : Bool) (previous : core.option.Option T) (dst : core.option.Option U32) :
    ∃ edit, reuse_insert cl unstable previous dst = ok edit ∧
      ∀ (eval : T → V) (row : Option V) (fresh : V),
        (unstable = false → atom (fun v => row = some v) eval previous) →
        reuseEffect eval row fresh dst edit = insertEffect row fresh dst := by
  cases unstable
  · cases dst
    · refine ⟨.Drop, rfl, ?_⟩
      intro eval row fresh stable
      have h := stable rfl
      cases previous with
      | none => obtain ⟨_, rfl⟩ := h; rfl
      | some x => change row = some (eval x) at h; subst row; rfl
    · rename_i reg
      cases previous
      · exact ⟨.Insert, rfl, fun _ _ _ _ => rfl⟩
      · rename_i x
        refine ⟨.Bind reg x, by simp [reuse_insert, hclone], ?_⟩
        intro eval row fresh stable
        have h : row = some (eval x) := stable rfl
        subst row
        rfl
  · exact ⟨.Insert, rfl, fun _ _ _ _ => rfl⟩

/-- info: 'RuleRewrites.reuse_insert_preserves_effect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms RuleRewrites.reuse_insert_preserves_effect


private theorem diff_ok (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c, a - b = ok c ∧ c.val = a.val - b.val := by
  have hs := UScalar.sub_equiv a b
  cases heq : a - b with
  | ok c => simp only [heq] at hs; exact ⟨c, rfl, by omega⟩
  | fail e => simp only [heq] at hs; omega
  | div => simp [heq] at hs

/-- Each column selects the corresponding operand or index, within the call. -/
theorem key_position (n k col : Usize) (hk : k.val ≤ n.val) (hc : col.val < n.val) :
    ∃ j, graphlog_lang.lower.key_source n k col = ok j ∧ j.val < n.val ∧
      (col.val < n.val - k.val → j.val = k.val + col.val) ∧
      (n.val - k.val ≤ col.val → j.val = col.val - (n.val - k.val)) := by
  obtain ⟨p,hp,hpv⟩ := diff_ok n k hk
  unfold graphlog_lang.lower.key_source
  rw [hp]
  simp only [Bind.bind, Aeneas.Std.bind_ok]
  by_cases h : col < p
  · rw [if_pos h]
    have hlt : col.val < p.val := h
    have hs := UScalar.add_equiv k col
    cases heq : k + col with
    | ok c => simp only [heq] at hs; exact ⟨c,rfl,by omega⟩
    | fail e =>
      simp only [heq] at hs
      have := n.hBounds
      exact False.elim (hs.2 (by scalar_tac))
    | div => simp [heq] at hs
  · rw [if_neg h]
    have hle : p.val ≤ col.val := Nat.le_of_not_gt h
    obtain ⟨c, he, hv⟩ := diff_ok col p hle
    exact ⟨c,he,by omega⟩

/-- After evaluating binders and canonicalizing the payload, two keys with
    the same payload agree exactly when all their index values agree. -/
theorem key_isolation {V : Type} (n k : Usize) (hk : k.val ≤ n.val)
    (build pattern : Nat → V)
    (payload : ∀ i, k.val ≤ i → i < n.val → build i = pattern i) :
    (∀ col : Usize, col.val < n.val →
      ∃ j, graphlog_lang.lower.key_source n k col = ok j ∧ build j.val = pattern j.val) ↔
      ∀ i, i < k.val → build i = pattern i := by
  constructor
  · intro matched i hi
    have bound := n.hBounds
    let col := Usize.ofNatCore (n.val - k.val + i) (by scalar_tac)
    have hcol : col.val = n.val - k.val + i := by simp [col]
    obtain ⟨j,hj,_,_,hp⟩ := key_position n k col hk (by omega)
    obtain ⟨m,hm,eq⟩ := matched col (by omega)
    rw [hj] at hm
    cases hm
    have : j.val = i := by omega
    rwa [this] at eq
  · intro indices col hc
    obtain ⟨j,hj,lt,_⟩ := key_position n k col hk hc
    exact ⟨j,hj,if h : j.val < k.val then indices _ h else payload _ (by omega) lt⟩

/-- info: 'RuleRewrites.key_isolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RuleRewrites.key_isolation
end RuleRewrites
