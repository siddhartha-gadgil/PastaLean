import Libraries.operator.OperatorDef

namespace Libraries.operator

/-- Map supported `operator` members to the Lean runtime functions they lower to, so a bare
`operator.xor` / `xor` (from `from operator import *`) passed as a value resolves to the Python
semantics rather than falling through to Lean's `Bool`-only `xor`. -/
def operatorMembers : List (String × Lean.Name) :=
  [ ("xor", ``PastaLean.pyBitXor),
    ("or_", ``PastaLean.pyBitOr),
    ("and_", ``PastaLean.pyBitAnd),
    ("add", ``pyOperatorAdd),
    ("sub", ``pyOperatorSub),
    ("mul", ``pyOperatorMul),
    ("mod", ``pyOperatorMod),
    ("floordiv", ``pyOperatorFloorDiv),
    ("truediv", ``pyOperatorTrueDiv),
    ("pow", ``pyOperatorPow)
  ]

/-- Lookup over `operatorMembers` — the list is the source of truth, so the members stay
enumerable (`Registry.libraryMembers`). -/
def pythonOperatorMemberMap? (member : String) : Option Lean.Name := operatorMembers.lookup member

end Libraries.operator
