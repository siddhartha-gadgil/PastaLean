import Libraries.heapq.Converted
import Libraries.Mutator
import Libraries.Behaviour

namespace Libraries.heapq
open Libraries TypeInfer

/-- `heapq` has no pure (non-mutating) member in the converted surface: every supported member
rebuilds the heap, so each declares its behaviour in `heapqBehaviour?` below. -/
def pythonHeapqMemberMap? (_member : String) : Option Lean.Name := none

/-- The full behaviour of each `heapq` member in one record: what it returns (`heappop`/`heapreplace`
→ the heap's element type, so `w, a = heappop(pq)` is typed), whether it `teaches?` the heap a new
element type (`heappush`/`heappushpop` widen a heap of `(int, int)` pushed a `(ℚ, int)`), and how it
mutates the heap in place at runtime (`mutator`, read by the code generator).

Every runtime function named here is `Converted.*` — PastaLean's own translation of CPython's
`heapq`, whose generated contracts are proved in `ConvertedSpec.lean`. The value-returning members
are `paired`: the translation threads the heap through the return, so one function gives both the
popped item and the rebuilt heap. -/
def heapqBehaviour? (member : String) : Option Behaviour :=
  open Behaviour in
  match member with
  | "heapify"     => some { mutator := some { stmtFn := ``Converted.heapify } }
  | "heappush"    => some { push 0 1 with mutator := some { stmtFn := ``Converted.heappush } }
  | "heappop"     => some { elementOf 0 with
                            mutator := some { stmtFn := ``Converted.heappop, paired := true } }
  | "heapreplace" => some { elementOf 0 with
                            mutator := some { stmtFn := ``Converted.heapreplace, paired := true } }
  | "heappushpop" => some { elementOf 0 with
                            teaches? := (push 0 1).teaches?,
                            mutator := some { stmtFn := ``Converted.heappushpop, paired := true } }
  -- CPython's max-heap half: private by name, but module attributes all the same, so the converted
  -- translation is reachable rather than dead. Unproved — `heapq_core.py` states no contract here.
  | "_heapify_max"     => some { mutator := some { stmtFn := ``Converted._heapify_max } }
  | "_siftdown_max"    => some { mutator := some { stmtFn := ``Converted._siftdown_max } }
  | "_siftup_max"      => some { mutator := some { stmtFn := ``Converted._siftup_max } }
  | "_heappop_max"     => some { elementOf 0 with
                            mutator := some { stmtFn := ``Converted._heappop_max, paired := true } }
  | "_heapreplace_max" => some { elementOf 0 with
                            mutator := some { stmtFn := ``Converted._heapreplace_max,
                                              paired := true } }
  | _ => none

end Libraries.heapq
