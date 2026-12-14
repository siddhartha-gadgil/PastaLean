import Libraries.heapq.Converted
import Libraries.heapq.HeapqDef
import Libraries.Mutator
import Libraries.Behaviour

namespace Libraries.heapq
open Libraries TypeInfer

/-- The pure (non-mutating) `heapq` members: `nsmallest` and `nlargest`, which CPython writes outside
the heap core that `Converted.lean` translates, so they map to the helpers in `HeapqDef.lean`. Every
member that rebuilds the heap declares its behaviour in `heapqBehaviours` below. -/
def heapqMembers : List (String × Lean.Name) :=
  [ ("nsmallest", ``Libraries.heapq.pyNsmallest),
    ("nlargest",  ``Libraries.heapq.pyNlargest) ]

/-- Lookup over `heapqMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonHeapqMemberMap? (member : String) : Option Lean.Name := heapqMembers.lookup member

/-- The full behaviour of each `heapq` member in one record: what it returns (`heappop`/`heapreplace`
→ the heap's element type, so `w, a = heappop(pq)` is typed), whether it `teaches?` the heap a new
element type (`heappush`/`heappushpop` widen a heap of `(int, int)` pushed a `(ℚ, int)`), and how it
mutates the heap in place at runtime (`mutator`, read by the code generator).

Every mutating runtime function named here is `Converted.*` — PastaLean's own translation of
CPython's `heapq`, whose generated contracts are proved in `ConvertedSpec.lean`. The value-returning
members are `paired`: the translation threads the heap through the return, so one function gives
both the popped item and the rebuilt heap. `nsmallest`/`nlargest` mutate nothing; their `key=` form
lowers to the keyed helper in `HeapqDef.lean`. -/
def heapqBehaviours : List (String × Behaviour) :=
  open Behaviour in
  [ ("heapify",     { mutator := some { stmtFn := ``Converted.heapify } }),
    ("heappush",    { push 0 1 with mutator := some { stmtFn := ``Converted.heappush } }),
    ("heappop",     { elementOf 0 with
                      mutator := some { stmtFn := ``Converted.heappop, paired := true } }),
    ("heapreplace", { elementOf 0 with
                      mutator := some { stmtFn := ``Converted.heapreplace, paired := true } }),
    ("heappushpop", { elementOf 0 with
                      teaches? := (push 0 1).teaches?,
                      mutator := some { stmtFn := ``Converted.heappushpop, paired := true } }),
    -- CPython's max-heap half: private by name, but module attributes all the same, so the converted
    -- translation is reachable rather than dead. Unproved — `heapq_core.py` states no contract here.
    ("_heapify_max",     { mutator := some { stmtFn := ``Converted._heapify_max } }),
    ("_siftdown_max",    { mutator := some { stmtFn := ``Converted._siftdown_max } }),
    ("_siftup_max",      { mutator := some { stmtFn := ``Converted._siftup_max } }),
    ("_heappop_max",     { elementOf 0 with
                           mutator := some { stmtFn := ``Converted._heappop_max, paired := true } }),
    ("_heapreplace_max", { elementOf 0 with
                           mutator := some { stmtFn := ``Converted._heapreplace_max,
                                             paired := true } }),
    -- Both return a list, so `x, y = nlargest(2, nums)` unpacks by index, not as a `Prod`.
    ("nlargest",  { listOf 1 with keyedVariant := some ``Libraries.heapq.pyNlargestKey }),
    ("nsmallest", { listOf 1 with keyedVariant := some ``Libraries.heapq.pyNsmallestKey })
  ]

/-- Lookup over `heapqBehaviours`, the enumerable source of truth. -/
def heapqBehaviour? (member : String) : Option Behaviour := heapqBehaviours.lookup member

end Libraries.heapq
