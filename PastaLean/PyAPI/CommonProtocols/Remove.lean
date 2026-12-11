import PastaLean.Imports
import PastaLean.PyAPI.Lists

namespace PastaLean

/--
Protocol for Python-style `remove(x)`: drop the first occurrence of `x`, returning a container of
the same type. `list`, `set` and `deque` all spell this `remove`, so codegen emits one name and the
receiver's type picks the implementation.

`β` is the element to drop — an input, since the result type is the container itself. A boxed
receiver reaches the boxed instance through the generic `PyToValue` instance in `PyAny.lean`.
-/
class PyRemove (α β : Type) where
  pyRemove : α → β → α

/-- Public runtime surface for Python `remove()`. -/
def pyRemove {α β : Type} [PyRemove α β] (container : α) (value : β) : α :=
  PyRemove.pyRemove container value

/-- Lists remove the first equal element; an absent element is a Python `ValueError`. -/
instance [DecidableEq α] : PyRemove (List α) α where
  pyRemove := pyListRemove

end PastaLean
