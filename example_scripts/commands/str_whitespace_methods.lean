import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

/-
String methods whose answer depends on the whitespace set, the line boundaries, or escaping.

`strip` with no argument removes whitespace, while `strip(" ")` removes spaces and nothing else.
`splitlines` breaks at a wider set than `
`, and `repr` escapes the ASCII control characters.
-/
def whitespace_set : PastaLean.ProofMode.PyProofM Unit := do
  let mut wide : String := PastaLean.pyChr (12288 : Int) +ₚ "ref" +ₚ PastaLean.pyChr (12288 : Int)
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip wide))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip (PastaLean.pyChr (5760 : Int) +ₚ "ref")))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip (PastaLean.pyChr (8201 : Int) +ₚ "ref")))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip (PastaLean.pyChr (8287 : Int) +ₚ "ref")))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip (PastaLean.pyChr (8203 : Int) +ₚ "ref")))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsWhitespace (PastaLean.pyChr (12288 : Int))),
          pyPrintArg (PastaLean.pyIsWhitespace (PastaLean.pyChr (8203 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplit ("a" +ₚ PastaLean.pyChr (12288 : Int) +ₚ "b")))]

attribute [simp] whitespace_set

def whitespace_set'rn : IO Unit := do
  let mut wide : String := PastaLean.pyChr (12288 : Int) +ₚ "ref" +ₚ PastaLean.pyChr (12288 : Int)
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip wide))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip (PastaLean.pyChr (5760 : Int) +ₚ "ref")))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip (PastaLean.pyChr (8201 : Int) +ₚ "ref")))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip (PastaLean.pyChr (8287 : Int) +ₚ "ref")))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip (PastaLean.pyChr (8203 : Int) +ₚ "ref")))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsWhitespace (PastaLean.pyChr (12288 : Int))),
          pyPrintArg (PastaLean.pyIsWhitespace (PastaLean.pyChr (8203 : Int)))]
  let _ ←
    pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplit ("a" +ₚ PastaLean.pyChr (12288 : Int) +ₚ "b")))]

def explicit_space : PastaLean.ProofMode.PyProofM Unit := do
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip "\ta\t" " "))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip " \ta\t " " "))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringLstrip "  a " " "))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringRstrip " a  " " "))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringLstrip "\ta" " "))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringStrip "xyxhelloxy" "xy")]

attribute [simp] explicit_space

def explicit_space'rn : IO Unit := do
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip "\ta\t" " "))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringStrip " \ta\t " " "))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringLstrip "  a " " "))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringRstrip " a  " " "))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringLstrip "\ta" " "))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringStrip "xyxhelloxy" "xy")]

def line_boundaries : PastaLean.ProofMode.PyProofM Unit := do
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines ("a" +ₚ PastaLean.pyChr (11 : Int) +ₚ "b")))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines ("a" +ₚ PastaLean.pyChr (12 : Int) +ₚ "b")))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines ("a" +ₚ PastaLean.pyChr (133 : Int) +ₚ "b")))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines ("a" +ₚ PastaLean.pyChr (8232 : Int) +ₚ "b")))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines ("a" +ₚ PastaLean.pyChr (31 : Int) +ₚ "b")))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines "a\x0d\nb"))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringSplitlines "a\x0d\nb\n" (keepends := Bool.true))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringSplitlines "a\nb" Bool.true)]

attribute [simp] line_boundaries

def line_boundaries'rn : IO Unit := do
  let _ ←
    pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines ("a" +ₚ PastaLean.pyChr (11 : Int) +ₚ "b")))]
  let _ ←
    pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines ("a" +ₚ PastaLean.pyChr (12 : Int) +ₚ "b")))]
  let _ ←
    pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines ("a" +ₚ PastaLean.pyChr (133 : Int) +ₚ "b")))]
  let _ ←
    pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines ("a" +ₚ PastaLean.pyChr (8232 : Int) +ₚ "b")))]
  let _ ←
    pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines ("a" +ₚ PastaLean.pyChr (31 : Int) +ₚ "b")))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringSplitlines "a\x0d\nb"))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringSplitlines "a\x0d\nb\n" (keepends := Bool.true))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringSplitlines "a\nb" Bool.true)]

def tabs_and_ascii : PastaLean.ProofMode.PyProofM Unit := do
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringExpandtabs "a\tb" (4 : Int))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringExpandtabs "a\tb")]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringExpandtabs "ab\tc" (3 : Int))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringExpandtabs "abc\td" (3 : Int))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsAscii "abc"), pyPrintArg (PastaLean.pyIsAscii ""),
          pyPrintArg (PastaLean.pyIsAscii (PastaLean.pyChr (233 : Int)))]

attribute [simp] tabs_and_ascii

def tabs_and_ascii'rn : IO Unit := do
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringExpandtabs "a\tb" (4 : Int))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringExpandtabs "a\tb")]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringExpandtabs "ab\tc" (3 : Int))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringExpandtabs "abc\td" (3 : Int))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsAscii "abc"), pyPrintArg (PastaLean.pyIsAscii ""),
          pyPrintArg (PastaLean.pyIsAscii (PastaLean.pyChr (233 : Int)))]

def control_repr : PastaLean.ProofMode.PyProofM Unit := do
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (7 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.PyPrintable.pyReprify ("a" +ₚ PastaLean.pyChr (0 : Int) +ₚ "b"))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (27 : Int)))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (127 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.PyPrintable.pyReprify ("'" +ₚ PastaLean.pyChr (7 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.PyPrintable.pyReprify "\t"), pyPrintArg (PastaLean.PyPrintable.pyReprify "\\"),
          pyPrintArg (PastaLean.PyPrintable.pyReprify "'")]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (7 : Int))))]

attribute [simp] control_repr

def control_repr'rn : IO Unit := do
  let _ ← pyPrintIO [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (7 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.PyPrintable.pyReprify ("a" +ₚ PastaLean.pyChr (0 : Int) +ₚ "b"))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (27 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (127 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.PyPrintable.pyReprify ("'" +ₚ PastaLean.pyChr (7 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.PyPrintable.pyReprify "\t"), pyPrintArg (PastaLean.PyPrintable.pyReprify "\\"),
          pyPrintArg (PastaLean.PyPrintable.pyReprify "'")]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (7 : Int))))]

def main' :=
  (show Unit from
    Id.run do
      let _ := whitespace_set
      let _ := explicit_space
      let _ := line_boundaries
      let _ := tabs_and_ascii
      let _ := control_repr)

attribute [simp, taste_ingr] main'

def main''rn :=
  (show Unit from
    Id.run do
      let _ := whitespace_set'rn
      let _ := explicit_space'rn
      let _ := line_boundaries'rn
      let _ := tabs_and_ascii'rn
      let _ := control_repr'rn)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
