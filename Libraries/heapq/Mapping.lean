import Libraries.Mutator
import Libraries.Behaviour

namespace Libraries.heapq
open Libraries TypeInfer

-- TEMPORARY STUB: the hand-written shim was deleted and `Converted.lean` is being regenerated from
-- `cpython/heapq_core.py`. Restored to real dispatch once that generated module exists.
def pythonHeapqMemberMap? (_member : String) : Option Lean.Name := none

def heapqBehaviour? (_member : String) : Option Behaviour := none

end Libraries.heapq
