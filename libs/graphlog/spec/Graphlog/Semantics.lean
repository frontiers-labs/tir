import Graphlog.Program

namespace Tir.Semantics

/- Integer operations from `examples/tir.glog` propagate poison here.
The client must match equal widths and wrapping operations with no flags.
The proofs exclude signed overflow assumptions such as `nsw`. -/

/-- A fixed-width SSA value. Poison is `none`. -/
abbrev Word (w : Nat) := Option (BitVec w)

variable {w : Nat}

def defined (x : Word w) : Prop := x ≠ none

theorem const_defined (k : BitVec w) : defined (some k) := by
  simp [defined]

def addi (x y : Word w) : Word w := do return (← x) + (← y)

def muli (x y : Word w) : Word w := do return (← x) * (← y)

theorem add_zero (x : Word w) : addi x (some 0) = x := by
  cases x <;> simp [addi]

/-- Derived strength reduction. Both uses of `x` denote the same SSA value. -/
theorem mul_two (x : Word w) : muli x (some 2) = addi x x := by
  cases x <;> simp [muli, addi, BitVec.mul_two]

theorem mul_zero (x : Word w) (h : defined x) : muli x (some 0) = some 0 := by
  cases x <;> simp [defined, muli] at *

theorem mul_zero_poison (w : Nat) : muli (none : Word w) (some 0) ≠ some 0 := by
  simp [muli]

/-- A directed replacement must preserve every defined source result. -/
def Refines (source target : Word w) : Prop := defined source → source = target

theorem mul_zero_refines (x : Word w) : Refines (muli x (some 0)) (some 0) := by
  cases x with
  | none => exact fun h => (h rfl).elim
  | some k => exact fun _ => mul_zero _ (const_defined k)

/-- The solver must exclude counterexamples under the same guard as the rule. -/
def guardedMulZero (w : Nat) :
    Graphlog.Decision (Word w) (fun x => defined x ∧ muli x (some 0) ≠ some 0) :=
  .proven fun x h => h.2 (mul_zero x h.1)

def unguardedMulZero (w : Nat) :
    Graphlog.Decision (Word w) (fun x => muli x (some 0) ≠ some 0) :=
  .refuted none (mul_zero_poison w)

variable {Ptr Cell : Type}

/-- Total memory of uniform cells. The client must establish a valid, nonvolatile
access to the same cell and pass the store's exact output state to the load.
This model provides no alias analysis or semantics for partial overlaps. -/
abbrev Memory (Ptr Cell : Type) := Ptr → Cell

def store [DecidableEq Ptr] (v : Cell) (p : Ptr) (m : Memory Ptr Cell) : Memory Ptr Cell :=
  fun q => if q = p then v else m q

def load (p : Ptr) (m : Memory Ptr Cell) : Cell × Memory Ptr Cell := (m p, m)

/-- Forwarding the value must retain the post-store state for other users. -/
theorem store_load [DecidableEq Ptr] (v : Cell) (p : Ptr) (m : Memory Ptr Cell) :
    load p (store v p m) = (v, store v p m) := by
  simp [load, store]

end Tir.Semantics
