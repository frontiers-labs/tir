import Saturation.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels graphlog_core

namespace Saturation

theorem scan_spec (since : U32) (missing deleted refined : Bool) :
    vm.full_scan since missing deleted refined =
      ok (decide (since.val = 0) || missing || deleted || refined) := by
  have h : since = 0#u32 ↔ since.val = 0 :=
    ⟨fun e => congrArg UScalar.val e, fun e => UScalar.eq_of_val_eq e⟩
  by_cases hz : since.val = 0 <;> cases missing <;> cases deleted <;>
    simp [vm.full_scan, h, hz]

abbrev Step (S : Type) := core.ops.function.FnMut S Unit (core.result.Result Bool types.Error)
abbrev Result := core.result.Result types.SaturateReport types.Error

variable {S : Type} (step : Step S)

/-- A trace consumes one unit per successful change. A stable step counts as
    a round, while any error is returned immediately. -/
inductive Trace (step : Step S) (limit : Nat) : S → Nat → Result → S → Prop where
  | exhausted (s : S) (i : Usize) (h : i.val = limit) :
      Trace step limit s i.val (.Ok ⟨i, false⟩) s
  | stable (s t : S) (i : Nat) (n : Usize) (hn : n.val = i + 1) (h : i < limit)
      (call : step.call_mut s () = ok (.Ok false, t)) :
      Trace step limit s i (.Ok ⟨n, true⟩) t
  | failed (s t : S) (i : Nat) (err : types.Error) (h : i < limit)
      (call : step.call_mut s () = ok (.Err err, t)) :
      Trace step limit s i (.Err err) t
  | advance (s t u : S) (i : Nat) (out : Result) (h : i < limit)
      (call : step.call_mut s () = ok (.Ok true, t))
      (rest : Trace step limit t (i + 1) out u) :
      Trace step limit s i out u

private theorem run_aux (safe : ∀ s, ∃ v, step.call_mut s () = ok v) (cap : Usize)
    (s : S) (i : Usize) (hi : i.val ≤ cap.val) :
    ∃ out final, ops.egraph.run_rounds_loop step cap s i = ok (out, final) ∧ Trace step cap.val s i.val out final := by
  generalize hrem : cap.val - i.val = rem
  induction rem generalizing s i with
  | zero =>
    have h : ¬ i < cap := by scalar_tac
    refine ⟨_, _, ?_, .exhausted s i (by omega)⟩
    unfold ops.egraph.run_rounds_loop
    rw [loop]
    simp only [ops.egraph.run_rounds_loop.body, if_neg h]
  | succ n ih =>
    have h : i < cap := by scalar_tac
    let j := Usize.ofNatCore (i.val + 1) (by scalar_tac)
    have hj : j.val = i.val + 1 := by simp [j]
    have hadd : i + 1#usize = ok j := by
      have he := UScalar.add_equiv i 1#usize
      split at he
      · rename_i z hz; rw [hz]; apply congrArg ok; apply UScalar.eq_of_val_eq; scalar_tac
      · scalar_tac
      · contradiction
    obtain ⟨⟨v,t⟩, call⟩ := safe s
    unfold ops.egraph.run_rounds_loop
    rw [loop]
    simp only [ops.egraph.run_rounds_loop.body, if_pos h, hadd, call, bind_tc_ok]
    cases v with
    | Err e => exact ⟨_, _, rfl, .failed s t i.val e h call⟩
    | Ok b =>
      cases b with
      | false => exact ⟨_, _, rfl, .stable s t i.val j hj h call⟩
      | true =>
        obtain ⟨out, u, hout, ht⟩ := ih t j (by omega) (by omega)
        rw [hj] at ht
        exact ⟨out, u, hout, .advance s t u i.val out h call ht⟩

theorem run_spec (safe : ∀ s, ∃ v, step.call_mut s () = ok v) (cap : Usize) (s : S) :
    ∃ out final, ops.egraph.run_rounds step cap s = ok (out, final) ∧ Trace step cap.val s 0 out final :=
  run_aux step safe cap s 0#usize (Nat.zero_le _)


/-- For monotone rules, a successful round implements one application of the
    consequence operator. Errors leave the driver through a separate result. -/
def Implements {α : Type} (facts : S → Set α) (next : Set α → Set α) : Prop :=
  ∀ s changed t, step.call_mut s () = ok (.Ok changed, t) →
    facts t = next (facts s) ∧ facts s ⊆ facts t ∧ (changed = false ↔ facts t = facts s)

private theorem trace_closed {α : Type} (facts : S → Set α) (next : Set α → Set α)
    (mono : Monotone next) (sem : Implements step facts next)
    {limit i : Nat} {s final : S} {out : Result} (tr : Trace step limit s i out final) :
    ∀ r, out = .Ok r →
      i ≤ r.iterations.val ∧ r.iterations.val ≤ limit ∧
      (r.saturated = false → r.iterations.val = limit) ∧
      (r.saturated = true →
        facts s ⊆ facts final ∧ next (facts final) = facts final ∧
          ∀ m, facts s ⊆ m → next m ⊆ m → facts final ⊆ m) := by
  induction tr with
  | exhausted s j he =>
    rintro r hr
    cases hr
    simp [he]
  | failed => intro r hr; cases hr
  | stable s t i j hj hi call =>
    rintro r hr
    cases hr
    obtain ⟨hn, hs, he⟩ := sem s false t call
    exact ⟨by simp; omega, by simp; omega, by simp,
      fun _ => ⟨hs, by rw [he.mp rfl, ← hn, he.mp rfl], fun _ h _ => by rw [he.mp rfl]; exact h⟩⟩
  | advance s t u i out hi call _ ih =>
    intro r hr
    obtain ⟨hle, hub, endCap, done⟩ := ih r hr
    obtain ⟨hn, hs, _⟩ := sem s true t call
    refine ⟨by omega, hub, endCap, fun hd => ?_⟩
    obtain ⟨hu, hf, least⟩ := done hd
    refine ⟨hs.trans hu, hf, fun m hm closed => least m ?_ closed⟩
    rw [hn]
    exact (mono hm).trans closed

theorem least_fixpoint {α : Type} (facts : S → Set α) (next : Set α → Set α)
    (mono : Monotone next) (sem : Implements step facts next)
    (safe : ∀ s, ∃ v, step.call_mut s () = ok v) (cap : Usize) (s : S)
    (r : types.SaturateReport) (final : S) (okRun : ops.egraph.run_rounds step cap s = ok (.Ok r, final)) :
    r.iterations.val ≤ cap.val ∧ (r.saturated = false → r.iterations = cap) ∧
      (r.saturated = true →
        facts s ⊆ facts final ∧ next (facts final) = facts final ∧
          ∀ m, facts s ⊆ m → next m ⊆ m → facts final ⊆ m) := by
  obtain ⟨out, u, h, tr⟩ := run_spec step safe cap s
  rw [okRun] at h
  cases h
  obtain ⟨_, bound, exhaust, done⟩ := trace_closed step facts next mono sem tr r rfl
  exact ⟨bound, fun he => UScalar.eq_of_val_eq (exhaust he), done⟩
end Saturation
/-- info: 'Saturation.run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saturation.run_spec
/-- info: 'Saturation.scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saturation.scan_spec
/-- info: 'Saturation.least_fixpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Saturation.least_fixpoint
