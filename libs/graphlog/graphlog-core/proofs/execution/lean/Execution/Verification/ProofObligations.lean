import Execution.Extraction.Funs

open Aeneas.Std hiding namespace core alloc
open RustM CoreModels graphlog_core

namespace Execution

abbrev Status := core.result.Result Unit types.Error
variable {Op S : Type} (step : core.ops.function.FnMut S Op Status)

/-- Instructions run left to right. On failure, the caller observes the
    failing instruction's state and no instruction in the suffix runs. -/
inductive Executes (step : core.ops.function.FnMut S Op Status) :
    S → List Op → Status → S → Prop where
  | empty (s : S) : Executes step s [] (.Ok ()) s
  | stop {s t : S} {op : Op} {err : types.Error} (tail : List Op)
      (h : step.call_mut s op = ok (.Err err, t)) :
      Executes step s (op :: tail) (.Err err) t
  | next {s t u : S} {op : Op} {tail : List Op} {result : Status}
      (h : step.call_mut s op = ok (.Ok (), t))
      (rest : Executes step t tail result u) :
      Executes step s (op :: tail) result u

private theorem next_nil (xs : core.slice.iter.Iter Op) (h : xs.val = []) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next xs =
      ok (core.option.Option.None, xs) := by
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, Slice.len, h]

private theorem next_cons (xs : core.slice.iter.Iter Op) (x : Op) (tail : List Op) (h : xs.val = x :: tail) :
    ∃ ys : core.slice.iter.Iter Op, ys.val = tail ∧
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next xs =
        ok (core.option.Option.Some x, ys) := by
  have hn : Slice.len xs ≠ 0#usize := by
    intro he
    have hv := congrArg UScalar.val he
    simp [Slice.len, h] at hv
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len, hn, rust_primitives.sequence.seq_remove, h]

private theorem bind_ok_pair {α β γ : Type} (a : α) (b : β) (f : α → β → RustM γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := rfl

private theorem schedule_loop_spec (ops : List Op) (xs : core.slice.iter.Iter Op) (h : xs.val = ops)
    (s : S) (status : Status) (t : S) :
    vm.run_schedule_loop step xs s = ok (status, t) ↔ Executes step s ops status t := by
  induction ops generalizing xs s with
  | nil =>
    unfold vm.run_schedule_loop
    rw [loop]
    simp only [vm.run_schedule_loop.body, next_nil xs h, Bind.bind, Aeneas.Std.bind_ok]
    constructor
    · intro e
      cases e
      exact .empty _
    · intro e
      cases e
      rfl
  | cons op rest ih =>
    obtain ⟨ys, hy, hnext⟩ := next_cons xs op rest h
    unfold vm.run_schedule_loop
    rw [loop]
    have body : vm.run_schedule_loop.body step xs s =
        (do
          let (r, u) ← step.call_mut s op
          match r with
          | .Err err => ok (ControlFlow.done (core.result.Result.Err err, u))
          | .Ok _ => ok (ControlFlow.cont (ys, u))) := by
      unfold vm.run_schedule_loop.body
      rw [hnext, bind_ok_pair]
      dsimp only
      cases c : step.call_mut s op with
      | fail e => rfl
      | div => rfl
      | ok pair => obtain ⟨r, u⟩ := pair; cases r <;> rfl
    dsimp only
    rw [body]
    constructor
    · cases call : step.call_mut s op with
      | fail e => intro he; cases he
      | div => intro he; cases he
      | ok p =>
        obtain ⟨r, u⟩ := p
        cases r with
        | Err e =>
          intro he
          cases he
          exact .stop rest call
        | Ok v =>
          cases v
          intro he
          exact .next call ((ih ys hy u).mp he)
    · intro e
      cases e with
      | stop _ call => rw [call]; rfl
      | next call run =>
        rw [call]
        exact (ih ys hy _).mpr run

theorem schedule_spec (xs : Slice Op) (s : S) (status : Status) (t : S) :
    vm.run_schedule step xs s = ok (status, t) ↔ Executes step s xs.val status t := by
  exact schedule_loop_spec step xs.val xs rfl s status t

/-- A terminating instruction implementation terminates on every finite schedule. -/
theorem schedule_total (safe : ∀ s op, ∃ v, step.call_mut s op = ok v)
    (xs : Slice Op) (s : S) :
    ∃ r t, vm.run_schedule step xs s = ok (r, t) := by
  suffices h : ∀ (ops : List Op) (start : S), ∃ r t, Executes step start ops r t by
    obtain ⟨r, t, hr⟩ := h xs.val s
    exact ⟨r, t, (schedule_spec step xs s r t).mpr hr⟩
  intro ops
  induction ops with
  | nil => intro start; exact ⟨_, _, .empty start⟩
  | cons op rest ih =>
    intro start
    obtain ⟨⟨result, next⟩, call⟩ := safe start op
    cases result with
    | Err e => exact ⟨_, _, .stop rest call⟩
    | Ok u =>
      cases u
      obtain ⟨r, t, tr⟩ := ih next
      exact ⟨r, t, .next call tr⟩

/-- A per-instruction simulation lifts to the full schedule, including the
    observable state on the first failing instruction. -/
theorem schedule_refines {Model : Type} (rel : S → Model → Prop)
    (spec : Model → Op → Status × Model)
    (refines : ∀ s m op, rel s m → ∃ t,
      step.call_mut s op = ok ((spec m op).1, t) ∧ rel t (spec m op).2)
    (xs : Slice Op) (s : S) (m : Model) (h : rel s m) :
    let run := xs.val.foldl (fun acc op => match acc.1 with
      | core.result.Result.Ok () => spec acc.2 op
      | .Err _ => acc) (core.result.Result.Ok (), m)
    ∃ t, vm.run_schedule step xs s = ok (run.1, t) ∧ rel t run.2 := by
  let applyOp := fun (acc : Status × Model) (op : Op) =>
    match acc.1 with
    | core.result.Result.Ok () => spec acc.2 op
    | .Err _ => acc
  have err (ops : List Op) (e : types.Error) (m : Model) :
      ops.foldl applyOp (.Err e, m) = (.Err e, m) := by
    induction ops with
    | nil => rfl
    | cons op rest ih => exact ih
  have sim (ops : List Op) (s : S) (m : Model) (h : rel s m) :
      let run := ops.foldl applyOp (.Ok (), m)
      ∃ t, Executes step s ops run.1 t ∧ rel t run.2 := by
    induction ops generalizing s m with
    | nil => exact ⟨s, .empty s, h⟩
    | cons op rest ih =>
      obtain ⟨next, call, hr⟩ := refines s m op h
      change ∃ t, Executes step s (op :: rest) (rest.foldl applyOp (spec m op)).1 t ∧
        rel t (rest.foldl applyOp (spec m op)).2
      cases he : spec m op with
      | mk status m' =>
        rw [he] at call hr
        cases status with
        | Err e => rw [err]; exact ⟨next, .stop rest call, hr⟩
        | Ok u =>
          cases u
          obtain ⟨t, tr, final⟩ := ih next m' hr
          exact ⟨t, .next call tr, final⟩
  obtain ⟨t, tr, final⟩ := sim xs.val s m h
  exact ⟨t, (schedule_spec step xs s _ t).mpr tr, final⟩

end Execution
/-- info: 'Execution.schedule_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Execution.schedule_spec
/-- info: 'Execution.schedule_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Execution.schedule_total
/-- info: 'Execution.schedule_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Execution.schedule_refines
