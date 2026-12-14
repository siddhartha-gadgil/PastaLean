import PastaLean.PyAPI.PyPanic
import PastaLean.PyAPI.Core
import PastaLean.Imports

namespace PastaLean

/--
Typeclass for Python-style iteration.

Use this when codegen should normalize different iterable runtime values into one
public Lean operation, `pyIter`, without caring which concrete type supplied the
elements.
-/
class PyIterable (α : Type) (β : outParam Type) where
  toPyList : α → List β

/-- Dispatch Python-style iteration through the `PyIterable` protocol. -/
def pyIter {α β : Type} [inst : PyIterable α β] (value : α) : List β :=
  inst.toPyList value

/-- A list of subclass instances where a list of the base class is expected (`Coe Sub Base`, emitted
for each class base). -/
instance (priority := low) {α β : Type} [Coe α β] : CoeTail (List α) (List β) := ⟨List.map (fun a => ↑a)⟩

-- No product-to-`List` coercion: `(1, 2) == [1, 2]` would hold. `markTupleArgs` converts at calls.

/-- `next(iter(xs))`: the first element, `StopIteration` when there is none. -/
def pyFirst {α β : Type} [PyIterable α β] [Inhabited β] (value : α) : β :=
  match pyIter value with
  | x :: _ => x
  | [] => pyPanic "StopIteration"

/-- `next(iter(xs))`, raising `StopIteration` through the surrounding exception monad when `xs` is
empty. Codegen emits it only where the program can observe the exception. -/
def pyFirstE {α β : Type} {m : Type → Type} [PyIterable α β] [Monad m]
    [MonadExcept PyException m] (value : α) : m β :=
  match pyIter value with
  | x :: _ => pure x
  | [] => throw (PyException.Raise "StopIteration" "")

/-- `next(iter(xs), default)`. -/
def pyFirstOr {α β : Type} [PyIterable α β] (value : α) (default : β) : β :=
  (pyIter value).headD default

/--
Unpack exactly one element from a Python-style iterable: the target `(a,) = value` / `[a] = value`.
Raises a runtime-style error when the length is not exactly one.
-/
def pyUnpack1 {α β : Type} [inst : PyIterable α β] [Inhabited β] (value : α) : β :=
  match pyIter value with
  | [only] => only
  | [] => PastaLean.pyPanic "ValueError: not enough values to unpack (expected 1, got 0)"
  | _ => PastaLean.pyPanic "ValueError: too many values to unpack (expected 1)"

/--
Unpack exactly two elements from a Python-style iterable.

This matches the common tuple-assignment shape `a, b = value` and raises a runtime-style
error when the iterable length is not exactly two.
-/
def pyUnpack2 {α β : Type} [inst : PyIterable α β] [Inhabited β] (value : α) : β × β :=
  match pyIter value with
  | [first, second] => (first, second)
  | [] => PastaLean.pyPanic "ValueError: not enough values to unpack (expected 2, got 0)"
  | [_] => PastaLean.pyPanic "ValueError: not enough values to unpack (expected 2, got 1)"
  | _ => PastaLean.pyPanic "ValueError: too many values to unpack (expected 2)"


/-- Lists are already Python-style iterables. -/
instance : PyIterable (List α) α where
  toPyList := id

/-- Arrays iterate by converting to lists. -/
instance : PyIterable (Array α) α where
  toPyList := Array.toList

/-- Strings iterate over their characters as one-character strings, since Python has no separate
character type — iterating a `str` yields length-1 `str`s. This keeps loop variables, `pyList`
casts, and comprehensions over strings interoperable with string literals and methods. -/
instance : PyIterable String String where
  toPyList s := s.toList.map (·.toString)

/-- Dictionaries iterate over keys, matching Python's default dictionary iteration. -/
instance [BEq α] [Hashable α] : PyIterable (Std.HashMap α β) α where
  toPyList m := m.toList.map Prod.fst

/--
Homogeneous 2-tuples can participate in Python-style iterable builtins by exposing
their elements as a two-element list.
-/
instance : PyIterable (α × α) α where
  toPyList p := [p.1, p.2]

/-- A homogeneous n-tuple `(a, b, c, …)` is the nested product `α × (α × …)`; iterate it by prepending
the head to the iterated tail. The recursion descends only through products, with the 2-tuple above as
its base, so a `str` tail is a member of the tuple and never the characters of its own. This flattens
any all-`α` tuple to a `List α`, so `for x in (1, 2, 3)`, `pairwise((-1, 0, 1, 0, -1))`, etc. work
without turning the tuple into a list. A heterogeneous tuple (`(int, str)`) has no `PyIterable`, so it
is left un-iterable, matching that Python only iterates a tuple element-by-element when the caller
expects one type. -/
instance [inst : PyIterable (β × γ) α] : PyIterable (α × β × γ) α where
  toPyList p := p.1 :: inst.toPyList p.2

end PastaLean
