import Libraries.json.Decoder
import Libraries.json.Encoder
import Libraries.Behaviour

namespace Libraries.json
open Libraries

/-- Map supported `json` members to their definitions in `Decoder.lean`/`Encoder.lean`. -/
def jsonMembers : List (String × Lean.Name) :=
  [ ("loads", ``Libraries.json.loads),
    ("dumps", ``Libraries.json.dumps)
  ]

/-- Lookup over `jsonMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonJsonMemberMap? (member : String) : Option Lean.Name := jsonMembers.lookup member

/-- Members that raise (`JSONDecodeError` is a `ValueError`, unserializable values a `TypeError`). -/
def jsonRaisingMembers : List String := ["loads", "dumps"]

end Libraries.json
