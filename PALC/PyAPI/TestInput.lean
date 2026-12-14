import PastaLean.PyAPI.ProofMode.IOStream
import PastaLean.PyAPI.ProofMode.InputM
import PastaLean.PyAPI.Operators
import PastaLean.PyAPI.Input

open PastaLean

/-- info: 42 -/
#guard_msgs in
#eval pyInt "42"

/-- info: -7 -/
#guard_msgs in
#eval pyInt "  -7  "

/-- info: 5 -/
#guard_msgs in
#eval pyInt (5 : Int)

/-- info: 1 -/
#guard_msgs in
#eval pyInt true

-- `int(s)` accepts Python's literal syntax; anything else is a ValueError (`pyPanic`).
#guard pyParseIntLiteral? "  -1_000 " == some (-1000)
#guard pyParseIntLiteral? "+7" == some 7
#guard pyParseIntLiteral? "oops" == none
#guard pyParseIntLiteral? "1__0" == none
#guard pyParseIntLiteral? "_1" == none
#guard pyParseIntLiteral? "" == none

-- `IOStream.ofText` (the stdin of a proof-mode `main`): EOF past the last line; a final newline ends it.
#guard (PastaLean.ProofMode.IOStream.ofText "a\nb\n").str 1 == .success "b"
#guard (PastaLean.ProofMode.IOStream.ofText "a\nb\n").str 2 == .error .EndOfFile
#guard (PastaLean.ProofMode.IOStream.ofText "a\nb").str 2 == .error .EndOfFile
#guard (PastaLean.ProofMode.IOStream.ofText "a\n\nb\n").str 1 == .success ""
#guard (PastaLean.ProofMode.IOStream.ofText "").str 0 == .error .EndOfFile
#guard PastaLean.pyFloatDiv 6.0 4.0 == 1.5

-- A pure exception action (`ExceptT PyException Id`) awaited inside `PyProofM` returns its value and
-- leaves the state alone; a `throw` in it comes out as the same exception.
#guard
  let act : ProofMode.PyProofM Int := do
    let v ← (pure 3 : ExceptT PyException Id Int)
    return v + 1
  match (act.run).run default with
  | (.ok n, s) => n == 4 && s.output.isEmpty
  | (.error _, _) => false

#guard
  let act : ProofMode.PyProofM Int := do
    let v ← (throw (PyException.Raise "ValueError" "bad") : ExceptT PyException Id Int)
    return v + 1
  match (act.run).run default with
  | (.error e, _) => e.kind == "ValueError" && e.msg == "bad"
  | (.ok _, _) => false
