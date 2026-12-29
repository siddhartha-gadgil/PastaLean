import PastaFFI.Marshal
open PastaLean PastaLean.FFI PastaLean.Refute

/-- `ofLit ∘ toLit` must be the identity, or the boundary silently corrupts values. -/
def check {α : Type} [ToPyLit α] [OfPyLit α] [BEq α] [Repr α] (label : String) (v : α) : IO Unit := do
  match (ofLit (ToPyLit.toLit v) : Except String α) with
  | .ok w => IO.println s!"{if w == v then "ok  " else "FAIL"} {label}: {repr w}"
  | .error e => IO.println s!"FAIL {label}: {e}"

def main : IO Unit := do
  check "Int" (-42 : Int)
  check "Nat" (7 : Nat)
  check "Bool" true
  check "String" "héllo \"q\""
  check "Float" (3.25 : Float)
  check "Rat" (mkRat 3 4)
  check "List Int" ([1, 2, 3] : List Int)
  check "Array Int" (#[1, 2, 3] : Array Int)
  check "Option Int" (some (5 : Int))
  check "Option Int/none" (Option.none : Option Int)
  check "pair" ((1 : Int), (2 : Int))
  check "triple" ((1 : Int), ((2 : Int), (3 : Int)))
  check "nested list" ([[1, 2], [3]] : List (List Int))
  -- The shapes a typed C boundary could not carry at all.
  let m : Std.HashMap Int Int := Std.HashMap.ofList [(1, 10), (2, 20)]
  match (ofLit (ToPyLit.toLit m) : Except String (Std.HashMap Int Int)) with
  | .ok w => IO.println s!"{if w.toList.length == 2 && w.get? (1 : Int) == some 10 then "ok  " else "FAIL"} HashMap"
  | .error e => IO.println s!"FAIL HashMap: {e}"
  check "PyAny" (PyAny.list [.int 1, .str "a", .none])

#eval main
