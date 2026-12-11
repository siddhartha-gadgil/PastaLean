import PastaLean.PyGens.Basic

open Lean

namespace PastaLean


/-- info: 3 -/
#guard_msgs in
#eval 1 +ₚ 2

/-- info: "Hello, World!" -/
#guard_msgs in
#eval "Hello, " +ₚ "World!"


/--
info: Try this:
  [apply] (1 : Int) +ₚ (2 : Int)
---
info: 3
-/
#guard_msgs in
#eval py_term% onePlusTwoNode



/--
info: "{\"left\":{\"node_type\":\"Constant\",\"value\":1},\"node_type\":\"BinOp\",\"op\":\"add\",\"right\":{\"node_type\":\"Constant\",\"value\":2}}"
-/
#guard_msgs in
#eval onePlusTwoNode.compress

def stringNatBinOpNode := json% {
    "node_type": "BinOp",
    "op": "add",
    "left": {
      "node_type": "Constant",
      "value": "Hello"
    },
    "right": {
      "node_type": "Constant",
      "value": 2
    }
  }

/--
info: "Error generating code: Error in code generation function PastaLean.binOpSyntax for key 'BinOp' and syntax category 'term': Error elaborating code: failed to synthesize instance of type class\n  PastaLean.PyHAdd String ℤ ?m.4\n\nHint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. for \"Hello\" +ₚ (2 : Int)"
-/
#guard_msgs in
#eval show CoreM String from do
  match ← getCodeCore stringNatBinOpNode `term with
  | .ok fmt => return s!"unexpected success: {fmt}"
  | .error err => return err

/--
info: Try this:
  [apply] (1 : Int)
---
info: 1
-/
#guard_msgs in
#eval py_term% js₀

/--
info: Try this:
  [apply] "Hello, World!"
---
info: "Hello, World!"
-/
#guard_msgs in
#eval py_term% {
  "node_type": "Constant",
  "value": "Hello, World!"
}

/--
info: Try this:
  [apply] (-15 : Rat) / 10
---
info: -3 / 2
-/
#guard_msgs in
#eval py_term% {
  "node_type": "Constant",
  "value": -1.5
}

/--
info: Try this:
  [apply] (1 : Int) +ₚ (2 : Int)
---
info: 3
-/
#guard_msgs in
#eval py_term% json% {
    "node_type": "BinOp",
    "op": "add",
    "left": {
      "node_type": "Constant",
      "value": 1
    },
    "right": {
      "node_type": "Constant",
      "value": 2
    }
  }

/--
info: Try this:
  [apply] "three" *ₚ (4 : Int)
---
info: "threethreethreethree"
-/
#guard_msgs in
#eval py_term% json% {
    "node_type": "BinOp",
    "op": "mul",
    "left": {
      "node_type": "Constant",
      "value": "three"
    },
    "right": {
      "node_type": "Constant",
      "value": 4
    }
  }

end PastaLean
