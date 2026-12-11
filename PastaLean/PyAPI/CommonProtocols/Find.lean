import PastaLean.Imports
import PastaLean.PyAPI.Strings
import PastaLean.PyAPI.Lists

namespace PastaLean

class PyFind (α β : Type) where
  /-- For `find()`, return the index of the first occurrence at or after `start`, or `-1`. -/
  pyFind : α → β → Int → Int

/- Public runtime for `find()`; Python's optional `start` (`s.find(sub, i)`) defaults to 0. -/
def pyFind {α β} [PyFind α β] (a : α) (b : β) (start : Int := 0) : Int :=
  PyFind.pyFind a b start

instance [DecidableEq α] : PyFind (List α) α where
  pyFind xs elem start :=
    if start ≤ 0 then pyListFind xs elem
    else match pyListFind (xs.drop start.toNat) elem with
      | -1 => -1
      | i => i + start

instance : PyFind String String where
  pyFind s sub start := pyStringFind s sub start

end PastaLean
