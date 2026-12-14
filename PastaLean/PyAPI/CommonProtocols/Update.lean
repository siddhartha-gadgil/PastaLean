import PastaLean.Imports
import PastaLean.PyAPI.Dicts

namespace PastaLean

/--
Protocol for Python-style `update(other)`: fold `other` into the receiver in place, returning a
container of the same type. `dict.update` and `set.update` share the name, so codegen emits one
name and the receiver's type picks the implementation.

`β` is what is absorbed — an input, since the result type is the container itself: a dict absorbs
a dict, a set absorbs a set.
-/
class PyUpdate (α β : Type) where
  pyUpdate : α → β → α

/-- Public runtime surface for Python `update()`. -/
def pyUpdate {α β : Type} [PyUpdate α β] (container : α) (other : β) : α :=
  PyUpdate.pyUpdate container other

/-- `d.update(e)`: `e`'s pairs overwrite `d`'s. -/
instance [BEq α] [Hashable α] : PyUpdate (Std.HashMap α β) (Std.HashMap α β) where
  pyUpdate m other := pyDictUpdate m other.toList

/-- `d.update([(k, v), …])`: Python also accepts any iterable of pairs. -/
instance [BEq α] [Hashable α] : PyUpdate (Std.HashMap α β) (List (α × β)) where
  pyUpdate m pairs := pyDictUpdate m pairs

/-- `d.update(src)` for any other mapping or iterable of pairs (a `Counter`, a `defaultdict`,
`zip(keys, values)`): its pairs are inserted in order, later keys winning. -/
instance (priority := low) {γ α β : Type} [BEq α] [Hashable α] [PyDictSource γ α β] :
    PyUpdate (Std.HashMap α β) γ where
  pyUpdate m src := pyDictUpdate m (PyDictSource.toPairs src)

end PastaLean
