import Graphlog.Publication

open Graphlog
namespace Tir.Optimize
theorem chosen_optimal {g : Frozen} {costs : Costs} {c : Chosen}
    (h : choose g costs = .ok c) :
    ∃ p, problem g costs = .ok p ∧ p.valid c.rows ∧ c.roots = p.roots ∧
      c.total = dagCost p.cost c.rows ∧
      ∀ alt, p.valid alt → c.total ≤ dagCost p.cost alt := by
  unfold choose at h
  cases e : problem g costs with
  | error err => rw [e] at h; contradiction
  | ok p =>
    rw [e] at h
    refine ⟨p, rfl, ?_⟩
    simp only [Bind.bind, Except.bind] at h
    cases ex : p.exact with
    | optimal rs valid minimum =>
      rw [ex] at h
      cases h
      exact ⟨valid, rfl, rfl, minimum⟩
    | _ => rw [ex] at h; contradiction

theorem compiled {i : Input} {out : Checked} {cost : Nat}
    (h : Program.eval meaning compile i = .ok (out,cost)) :
    ∃ old f c, validate i.region = .ok old ∧ explore i.region i.budget = .ok f ∧
      choose f i.costs = .ok c ∧ validate (selected c) = .ok out ∧ cost = c.total := by
  simp only [compile, selection, Program.eval, meaning, Bind.bind, Except.bind] at h
  cases src : validate i.region with
  | error e => rw [src] at h; contradiction
  | ok old =>
    rw [src] at h
    cases sat : explore i.region i.budget with
    | error e => simp [sat] at h
    | ok f =>
      simp only [sat, pure, Pure.pure, Except.pure] at h
      cases sol : choose f i.costs with
      | error e => rw [sol] at h; contradiction
      | ok c =>
        simp only [sol] at h
        cases em : validate (selected c) with
        | error e => rw [em] at h; contradiction
        | ok g =>
          rw [em] at h
          cases h
          exact ⟨old, f, c, rfl, rfl, sol, em, rfl⟩

/-- The selected graph, the charged cost and the installed tables share one derivation. -/
theorem successful_run (db : Tables) (fuel cost : Nat)
    (h : (runProgram db fuel).2 = .ok cost) :
    ∃ frozen p rows out,
      explore (readRegion db) fuel = .ok frozen ∧ problem frozen (db .prices) = .ok p ∧
      p.valid rows ∧ cost = dagCost p.cost rows ∧
      (∀ alt, p.valid alt → cost ≤ dagCost p.cost alt) ∧
      validate (selected ⟨rows, p.roots, cost⟩) = .ok out ∧
      (runProgram db fuel).1 = install db out := by
  unfold runProgram at *
  cases result : Program.eval meaning compile ⟨readRegion db, db .prices, fuel⟩ with
  | error e => rw [result] at h; contradiction
  | ok pair =>
    obtain ⟨out,amount⟩ := pair
    rw [result] at h
    cases h
    obtain ⟨_, f, c, _, sat, sol, emitted, total⟩ := compiled result
    obtain ⟨p, priced, valid, roots, charge, minimum⟩ := chosen_optimal sol
    refine ⟨f, p, c.rows, out, sat, priced, valid, total.trans charge, ?_, ?_, rfl⟩
    · rw [total]; exact minimum
    · rw [← roots, total]; exact emitted
end Tir.Optimize
