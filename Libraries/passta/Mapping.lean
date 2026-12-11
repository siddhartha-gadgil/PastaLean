import PastaLean.Imports
import Libraries.passta.PasstaDef

namespace Libraries.passta

/-- Library-local registry for contract helper members. -/
def passtaMembers : List (String × Lean.Name) :=
  [ ("Requires", ``pyPassRequires),
    ("Ensures", ``pyPassEnsures),
    ("Invariant", ``pyPassInvariant),
    ("Assume", ``pyPassAssume),
    ("Assert", ``pyPassAssert),
    ("Decreases", ``pyPassDecreases),
    ("Implies", ``pyImplies),
    ("Old", ``pyOld)
  ]

/-- Lookup over `passtaMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonPasstaMemberMap? (member : String) : Option Lean.Name := passtaMembers.lookup member

end Libraries.passta
