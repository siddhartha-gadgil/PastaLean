import Libraries.collections.CollectionsDef
import Libraries.Behaviour

namespace Libraries.collections
open Libraries TypeInfer

/-- Map supported `collections` members to the Lean runtime helpers they lower to.

`Counter`/`defaultdict`/`deque` are normally claimed earlier by their special-call lowerer, which
picks the right constant from the call's arity and factory argument. These entries cover a member
used as a *value* — a `Counter(xs)`/`deque(xs)` constructor reference, or a factory passed to
`defaultdict(deque)` (whose codegen'd arg is discarded, so any resolving name suffices). -/
def collectionsMembers : List (String × Lean.Name) :=
  [ ("Counter", ``Libraries.collections.pyCounter),
    ("deque", ``Libraries.collections.pyDeque),
    ("defaultdict", ``Libraries.collections.pyDefaultDictList)
  ]

/-- Lookup over `collectionsMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonCollectionsMemberMap? (member : String) : Option Lean.Name := collectionsMembers.lookup member

-- `collectionsBehaviour?` (type-inference return shapes) moved to `Libraries/TypeBehaviour.lean`.

end Libraries.collections
