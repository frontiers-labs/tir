import Graphlog.Relation

namespace Graphlog

/-- A declaration supplies table names and each table's row type. -/
abbrev Database {Name : Type} (Row : Name → Type) := (t : Name) → List (Row t)

variable {Name : Type} {Row : Name → Type} [DecidableEq Name]

/-- Lexical shadowing replaces a complete binding, including the empty table. -/
def bindTable (db : Database Row) (t : Name) (rows : List (Row t)) : Database Row :=
  fun i => if h : t = i then h ▸ rows else db i

@[simp] theorem read_bound (db : Database Row) (t : Name) (rows : List (Row t)) :
    bindTable db t rows t = rows := by simp [bindTable]

@[simp] theorem read_other (db : Database Row) {t i : Name} (h : t ≠ i) (rows : List (Row t)) :
    bindTable db t rows i = db i := by simp [bindTable, h]

theorem independent_bindings (db : Database Row) {a b : Name} (h : a ≠ b)
    (xs : List (Row a)) (ys : List (Row b)) :
    bindTable (bindTable db a xs) b ys = bindTable (bindTable db b ys) a xs := by
  funext t
  by_cases ha : a = t
  · subst t; simp [h.symm]
  by_cases hb : b = t
  · subst t; simp [h]
  simp [ha, hb]

variable {K V W : Type} [DecidableEq K]

/-- A typed equijoin. Keys may be products of any arity. -/
def matchRows (left : List (K × V)) (right : List (K × W)) : List (K × V × W) :=
  left.flatMap fun (k, v) => (image right [k]).map fun w => (k, v, w)

theorem mem_matchRows {left : List (K × V)} {right : List (K × W)} {k : K} {v : V} {w : W} :
    (k, v, w) ∈ matchRows left right ↔ (k, v) ∈ left ∧ (k, w) ∈ right := by
  simp [matchRows, mem_image]
  grind

/-- A function table can be partial. Conflicting rows reject the entire binding. -/
def Functional (rows : List (K × V)) : Prop :=
  ∀ a ∈ rows, ∀ b ∈ rows, a.1 = b.1 → a.2 = b.2

instance [DecidableEq V] (rows : List (K × V)) : Decidable (Functional rows) := by
  unfold Functional
  infer_instance

abbrev TableFn (K V : Type) := { rows : List (K × V) // Functional rows }

def TableFn.read (f : TableFn K V) (key : K) : Option V :=
  (image f.val [key]).head?

theorem TableFn.read_iff (f : TableFn K V) (k : K) (v : V) :
    f.read k = some v ↔ (k, v) ∈ f.val := by
  have hit (x : V) : x ∈ image f.val [k] ↔ (k, x) ∈ f.val := by simp [mem_image]
  unfold read
  cases h : image f.val [k] with
  | nil => simp [← hit, h]
  | cons x xs =>
    have hx : (k,x) ∈ f.val := (hit x).mp (by simp [h])
    exact ⟨fun h => by simpa [← Option.some.inj h] using hx,
      fun hv => congrArg some (f.property _ hx _ hv rfl)⟩

end Graphlog
