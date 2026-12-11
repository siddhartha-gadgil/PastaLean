import Libraries.re.Api
import Libraries.Behaviour

namespace Libraries.re
open Libraries

/-- Map supported `re` members to their definitions in `Libraries/re/*.lean`. Methods of a compiled pattern or a
match (`p.fullmatch(s)`, `m.group(1)`) resolve by dot notation on `Pattern`/`Match`. -/
def reMembers : List (String × Lean.Name) :=
  [ ("compile", ``Libraries.re.compile),
    ("match", ``Libraries.re.match),
    ("fullmatch", ``Libraries.re.fullmatch),
    ("search", ``Libraries.re.search),
    ("findall", ``Libraries.re.findall),
    ("sub", ``Libraries.re.sub),
    ("split", ``Libraries.re.split),
    ("escape", ``Libraries.re.escape),
    ("IGNORECASE", ``Libraries.re.IGNORECASE),
    ("I", ``Libraries.re.I),
    ("MULTILINE", ``Libraries.re.MULTILINE),
    ("M", ``Libraries.re.M),
    ("DOTALL", ``Libraries.re.DOTALL),
    ("S", ``Libraries.re.S),
    ("VERBOSE", ``Libraries.re.VERBOSE),
    ("X", ``Libraries.re.X),
    ("ASCII", ``Libraries.re.ASCII),
    ("A", ``Libraries.re.A)
  ]

/-- Lookup over `reMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonReMemberMap? (member : String) : Option Lean.Name := reMembers.lookup member

end Libraries.re
