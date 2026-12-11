import Libraries.hashlib.HashlibDef
import Libraries.Behaviour

namespace Libraries.hashlib
open Libraries

/-- Map supported `hashlib` members. `md5` is REAL; `sha256` is a stand-in (`*Dummy`, flagged by
`linter.dummyImplementation` at each use site). -/
def hashlibMembers : List (String × Lean.Name) :=
  [ ("md5", ``Libraries.hashlib.pyMd5),
    ("sha256", ``Libraries.hashlib.pySha256HexdigestDummy)
  ]

/-- Lookup over `hashlibMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonHashlibMemberMap? (member : String) : Option Lean.Name := hashlibMembers.lookup member

-- `hashlibBehaviour?` (type-inference return shapes) moved to `Libraries/TypeBehaviour.lean`.

/-- Methods on a hashlib object (a value produced by `md5`/`sha256`). -/
def hashlibMethod? (member : String) : Option Lean.Name :=
  match member with
  | "update"              => some ``Libraries.hashlib.pyHashUpdate
  | "hexdigest" | "digest" => some ``Libraries.hashlib.pyMd5Hexdigest
  | _ => none

end Libraries.hashlib
