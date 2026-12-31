import Libraries.bisect.BisectDef
import Libraries.Mutator
import Libraries.Behaviour

namespace Libraries.bisect
open Libraries

/-- Map supported `bisect` members to the Lean runtime helpers they lower to. -/
def bisectMembers : List (String × Lean.Name) :=
  [ ("bisect_left", ``Libraries.bisect.pyBisectLeft),
    ("bisect_right", ``Libraries.bisect.pyBisectRight),
    -- CPython exports `bisect` as an alias of `bisect_right`.
    ("bisect", ``Libraries.bisect.pyBisectRight)
  ]

/-- Lookup over `bisectMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonBisectMemberMap? (member : String) : Option Lean.Name := bisectMembers.lookup member

/-- Behaviour of `bisect` members: `insort`/`insort_left`/`insort_right` insert into their list
argument in place (`mutator`, read by the code generator). CPython exports `insort` as an alias of
`insort_right`. -/
def bisectBehaviours : List (String × Behaviour) :=
  [ ("insort",       { mutator := some { stmtFn := ``pyInsortRight, grows := true } }),
    ("insort_right", { mutator := some { stmtFn := ``pyInsortRight, grows := true } }),
    ("insort_left",  { mutator := some { stmtFn := ``pyInsortLeft, grows := true } }),
    -- With a `key=` callback, route to the keyed shim variant (binary-search-on-answer).
    ("bisect_left",  { keyedVariant := some ``pyBisectLeftKey }),
    ("bisect",       { keyedVariant := some ``pyBisectRightKey }),
    ("bisect_right", { keyedVariant := some ``pyBisectRightKey })
  ]

/-- Lookup over `bisectBehaviours`, the enumerable source of truth. -/
def bisectBehaviour? (member : String) : Option Behaviour := bisectBehaviours.lookup member

end Libraries.bisect
