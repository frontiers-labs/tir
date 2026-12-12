import SmtAbstract.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels graphlog_core.ops.smt
open graphlog_core.ops.smt.abstract_dom

namespace SmtAbstract

/-- A concrete value must satisfy the bit constraints and both interval views. -/
def Represents (d : BvDomain) (bits : U64) (signed : I64) : Prop :=
  (bits &&& d.zeros) = 0#u64 ∧ (bits &&& d.ones) = d.ones ∧
  d.umin ≤ bits ∧ bits ≤ d.umax ∧ d.smin ≤ signed ∧ signed ≤ d.smax

theorem bottom_sound (d : BvDomain) (x : U64) (s : I64) (hx : Represents d x s) :
    d.is_bottom = ok false := by
  obtain ⟨hz, ho, hu, hv, hs, ht⟩ := hx
  have disjoint : (d.zeros &&& d.ones) = 0#u64 := by
    apply UScalar.eq_of_val_eq
    change (_ : BitVec 64).toNat = (0#64).toNat
    congr 1
    have hz' : x.bv &&& d.zeros.bv = 0#64 := congrArg UScalar.bv hz
    rw [← ho, UScalar.bv_and, UScalar.bv_and, ← BitVec.and_assoc, BitVec.and_comm d.zeros.bv, hz', BitVec.zero_and]
  simp [BvDomain.is_bottom, lift, disjoint, not_lt_of_ge (le_trans hu hv),
    not_lt_of_ge (le_trans hs ht)]

private def width (n : Fin 65) := U32.ofNatCore n.val (by have := n.isLt; scalar_tac)

private def bounds (n : Nat) : Int × Int :=
  if n = 0 then (0, 0) else (-(2 ^ (n - 1)), 2 ^ (n - 1) - 1)

private def readTop (r : RustM BvDomain) : Option (Nat × Nat × Nat × Nat × Nat × Nat × Int × Int) :=
  match r with
  | .ok d => some (d.width.val, d.mask.val, d.zeros.val, d.ones.val,
      d.umin.val, d.umax.val, d.smin.val, d.smax.val)
  | _ => none

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem all_widths (n : Fin 65) :
    readTop (BvDomain.top (width n)) =
      some (n.val, 2 ^ n.val - 1, 0, 0, 0, 2 ^ n.val - 1, bounds n.val) := by
  fin_cases n <;> rfl

/-- The initial domain admits the entire signed and unsigned range. -/
theorem top_spec (w : U32) (hw : w.val ≤ 64) :
    ∃ d, BvDomain.top w = ok d ∧ d.width.val = w.val ∧ d.mask.val = 2 ^ w.val - 1 ∧
      d.zeros.val = 0 ∧ d.ones.val = 0 ∧ d.umin.val = 0 ∧ d.umax.val = 2 ^ w.val - 1 ∧
      (d.smin.val, d.smax.val) = bounds w.val := by
  let n : Fin 65 := ⟨w.val, by omega⟩
  have heq : width n = w := by
    apply UScalar.eq_of_val_eq
    simp [width, n]
  have h := all_widths n
  rw [heq] at h
  cases htop : BvDomain.top w <;> simp [htop, readTop, n] at h
  exact ⟨_, rfl, h⟩

/-- info: 'SmtAbstract.bottom_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmtAbstract.bottom_sound
/-- info: 'SmtAbstract.top_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmtAbstract.top_spec

private def mask (n : Nat) : U64 := ⟨BitVec.ofNat 64 (2 ^ n - 1)⟩

private def signedValue (n : Nat) (x : U64) : I64 :=
  if n = 0 ∨ n ≥ 64 then UScalar.hcast .I64 x
  else ⟨(x.bv <<< (64 - n)).sshiftRight (64 - n)⟩

private theorem sign_spec (w : U32) (x : U64) :
    eval.sign_extend_u64 x w = ok (signedValue w.val x) := by
  unfold eval.sign_extend_u64 signedValue
  by_cases hz : w = 0#u32
  · subst w; rfl
  by_cases h64 : w ≥ 64#u32
  · have h : w.val ≥ 64 := h64
    simp [hz, h64, h]
  have hl : w.val < 64 := lt_of_not_ge h64
  have hn : w.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
  have hs := UScalar.sub_equiv 64#u32 w
  have hk : (64#u32).val = 64 := rfl
  cases he : 64#u32 - w with
  | fail e => simp [he, hk] at hs; omega
  | div => simp [he] at hs
  | ok s =>
    simp only [he, hk] at hs
    have hv : s.val = 64 - w.val := by omega
    have hshift : s.val < 64 := by omega
    have hx : (x <<< s) = ok (⟨x.bv <<< s.val⟩ : U64) := by
      change UScalar.shiftLeft x s.val = _
      exact if_pos hshift
    simp only [hz, h64, hx, Bind.bind, Aeneas.Std.bind_ok, lift, ↓reduceIte, hn, not_le.mpr hl, or_self]
    change IScalar.shiftRight (UScalar.hcast .I64 (⟨x.bv <<< s.val⟩ : U64)) s.val = _
    rw [IScalar.shiftRight, if_pos (show s.val < IScalarTy.I64.numBits from hshift), ← hv]
    rw [UScalar.hcast_bv_eq]
    change ok (⟨((x.bv <<< s.val : BitVec 64).setWidth 64).sshiftRight s.val⟩ : I64) = _
    rw [BitVec.setWidth_eq]

private theorem mask_spec (w : U32) (hw : w.val ≤ 64) :
    eval.width_mask w = ok (mask w.val) := by
  let n : Fin 65 := ⟨w.val, by omega⟩
  have heq : width n = w := by
    apply UScalar.eq_of_val_eq
    simp [width, n]
  have h : ∀ k : Fin 65, eval.width_mask (width k) = ok (mask k.val) := by
    intro k
    fin_cases k <;> rfl
  simpa only [heq] using h n

theorem constant_spec (w : U32) (v : U64) (hw : w.val ≤ 64) :
    let x := v &&& mask w.val
    ∃ d, BvDomain.constant w v = ok d ∧
      ∀ y s, Represents d y s ↔ y = x ∧ s = signedValue w.val x := by
  simp only [BvDomain.constant, mask_spec w hw, Bind.bind, Aeneas.Std.bind_ok, lift, sign_spec]
  refine ⟨_, rfl, ?_⟩
  intro y s
  constructor
  · rintro ⟨_, _, a, b, c, e⟩
    exact ⟨le_antisymm b a, le_antisymm e c⟩
  · rintro ⟨rfl, rfl⟩
    simp [Represents]
    generalize v &&& mask w.val = z
    constructor <;> apply UScalar.eq_of_val_eq
    · change (z.bv &&& ((~~~ z.bv) &&& (mask w.val).bv)).toNat = (0#64).toNat
      rw [← BitVec.and_assoc, BitVec.and_not_self]
      exact congrArg BitVec.toNat BitVec.zero_and
    · change (z.bv &&& z.bv).toNat = z.bv.toNat
      rw [BitVec.and_self]

/-- info: 'SmtAbstract.constant_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmtAbstract.constant_spec

private def intersection (a b : BvDomain) : BvDomain :=
  { a with zeros := a.zeros ||| b.zeros, ones := a.ones ||| b.ones,
           umin := max a.umin b.umin, umax := min a.umax b.umax,
           smin := max a.smin b.smin, smax := min a.smax b.smax }

private theorem bits_union (x a b : U64) :
    ((x &&& (a ||| b)) = 0#u64 ↔ x &&& a = 0#u64 ∧ x &&& b = 0#u64) ∧
    ((x &&& (a ||| b)) = a ||| b ↔ x &&& a = a ∧ x &&& b = b) := by
  have eq (v w : U64) : v = w ↔ (v.bv : BitVec 64) = w.bv :=
    ⟨fun e => congrArg UScalar.bv e, fun e => UScalar.eq_of_val_eq (congrArg BitVec.toNat e)⟩
  simp only [eq, UScalar.bv_and, UScalar.bv_or]
  have bits (X A B : BitVec 64) :
      (X &&& (A ||| B) = 0#64 ↔ X &&& A = 0#64 ∧ X &&& B = 0#64) ∧
      (X &&& (A ||| B) = A ||| B ↔ X &&& A = A ∧ X &&& B = B) := by
    constructor
    · rw [BitVec.and_or_distrib_left, BitVec.or_eq_zero_iff]
    · constructor
      · intro h
        constructor <;> ext i <;> have hi := congrArg (fun v : BitVec 64 => v[i]) h <;> simp at hi ⊢ <;> grind
      · rintro ⟨ha, hb⟩
        rw [BitVec.and_or_distrib_left, ha, hb]
  exact bits x.bv a.bv b.bv

theorem meet_spec (a b : BvDomain) :
    ∃ d, a.meet_with b = d.normalize ∧
      ∀ x s, Represents d x s ↔ Represents a x s ∧ Represents b x s := by
  refine ⟨intersection a b, ?_, ?_⟩
  · have h₁ : max_u64 a.umin b.umin = ok (max a.umin b.umin) := by
      unfold max_u64
      split <;> simp_all [max_def]
    have h₂ : min_u64 a.umax b.umax = ok (min a.umax b.umax) := by
      unfold min_u64
      split <;> simp_all [min_def]
      scalar_tac
    have h₃ : max_i64 a.smin b.smin = ok (max a.smin b.smin) := by
      unfold max_i64
      split <;> simp_all [max_def]
    have h₄ : min_i64 a.smax b.smax = ok (min a.smax b.smax) := by
      unfold min_i64
      split <;> simp_all [min_def]
      scalar_tac
    simp only [BvDomain.meet_with, lift, Bind.bind, Aeneas.Std.bind_ok, h₁, h₂, h₃, h₄, intersection]
  · intro x s
    simp only [Represents, intersection, (bits_union x a.zeros b.zeros).1,
      (bits_union x a.ones b.ones).2, max_le_iff, le_min_iff]
    tauto
end SmtAbstract
/-- info: 'SmtAbstract.meet_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SmtAbstract.meet_spec
