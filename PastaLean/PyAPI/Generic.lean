import PastaLean.PyAPI.PyPrint
import PastaLean.PyAPI.CommonProtocols.Truthy

/-!
# Values of a generic type parameter

A Python generic (`T = TypeVar("T")`) is translated with a Lean type parameter `{T : Type} [PyVal T]`.
`PyVal` bundles the protocols generated code may use on such a value. Every type with those instances
is one (the low-priority instance below), so `Int`, `String`, `Bool`, `ℚ`, `Float`, tuples and lists
need nothing extra. The provable twin also asks for `[DecidableEq T]`, which `Float` (runnable twin
only) does not have.

Tuples compare as in Python, lexicographically: the scoped order below, active wherever generated code
opens `PastaLean`, takes precedence over Mathlib's componentwise order on products.
-/

namespace PastaLean

class PyVal (α : Type) extends Inhabited α, BEq α, Hashable α, LT α, LE α, PyPrintable α, PyTruthy α where
  [decLt : DecidableRel (α := α) (· < ·)]
  [decLe : DecidableRel (α := α) (· ≤ ·)]

attribute [instance, instance_reducible] PyVal.decLt PyVal.decLe

instance (priority := low) {α : Type} [Inhabited α] [BEq α] [Hashable α] [LT α] [LE α]
    [DecidableRel (α := α) (· < ·)] [DecidableRel (α := α) (· ≤ ·)] [PyPrintable α] [PyTruthy α] :
    PyVal α := {}

/-- Python's tuple order: lexicographic. -/
scoped instance (priority := high) instLTProdPy {α β : Type} [LT α] [LT β] : LT (α × β) :=
  ⟨fun s t => s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2 < t.2)⟩

scoped instance (priority := high) instLEProdPy {α β : Type} [LT α] [LE β] : LE (α × β) :=
  ⟨fun s t => s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2 ≤ t.2)⟩

scoped instance {α β : Type} [LT α] [LT β] [DecidableEq α] [DecidableRel (α := α) (· < ·)]
    [DecidableRel (α := β) (· < ·)] : DecidableRel (α := α × β) (instLTProdPy.lt · ·) :=
  fun s t => inferInstanceAs (Decidable (s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2 < t.2)))

scoped instance {α β : Type} [LT α] [LE β] [DecidableEq α] [DecidableRel (α := α) (· < ·)]
    [DecidableRel (α := β) (· ≤ ·)] : DecidableRel (α := α × β) (instLEProdPy.le · ·) :=
  fun s t => inferInstanceAs (Decidable (s.1 < t.1 ∨ (s.1 = t.1 ∧ s.2 ≤ t.2)))

/-- A tuple is truthy unless empty, and a pair never is. -/
instance {α β : Type} : PyTruthy (α × β) := ⟨fun _ => true⟩

instance : Hashable Float := ⟨fun f => hash f.toBits⟩

end PastaLean
