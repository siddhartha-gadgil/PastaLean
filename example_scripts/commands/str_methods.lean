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
String behaviour against CPython: format specs, whitespace, and Unicode.

Python's `str` is Unicode, so case mapping, classification and `int()` have to answer for every
script rather than for ASCII alone. A character can map to more than one under `upper()`, a capital
sigma lowercases differently depending on what surrounds it, and the whitespace set `strip()` uses
is wider than the four ASCII blanks. Formatting has its own rule that is easy to get wrong: a bare
`0` in a format spec is Python's `=` alignment, so the fill goes between the sign and the digits.
-/
def zero_padding : PastaLean.ProofMode.PyProofM Unit := do
  let mut n : Int := -(5 : Int)
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "INV-{PastaLean.pyFormatSpec n "05d"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec (0 : Int) "05d"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec (7 : Int) "05d"}"]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyStrFormat "{:05d}" [PastaLean.PyPrintable.pyStringify (-(5 : Int))])]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec (-(42 : Int)) "06x"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec (-(42 : Int)) "06X"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec (-(5 : Int)) "08b"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec (-(1.5 : Rat)) "07.2f"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec (2.5 : Rat) "07.2f"}"]

attribute [simp] zero_padding

def zero_padding'rn : IO Unit := do
  let mut n : Int := -(5 : Int)
  let _ ← pyPrintIO [pyPrintArg s! "INV-{PastaLean.pyFormatSpec n "05d"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec (0 : Int) "05d"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec (7 : Int) "05d"}"]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStrFormat "{:05d}" [PastaLean.PyPrintable.pyStringify (-(5 : Int))])]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec (-(42 : Int)) "06x"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec (-(42 : Int)) "06X"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec (-(5 : Int)) "08b"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec (-(1.5 : Float)) "07.2f"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec (2.5 : Float) "07.2f"}"]

def explicit_alignment : PastaLean.ProofMode.PyProofM Unit := do
  let mut n : Int := -(42 : Int)
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec n ">05d"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec n "<05d"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec n "^06d"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec n "=5d"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec n "*=6d"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec n "5d"}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{PastaLean.pyFormatSpec n "<6d"}|"]

attribute [simp] explicit_alignment

def explicit_alignment'rn : IO Unit := do
  let mut n : Int := -(42 : Int)
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec n ">05d"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec n "<05d"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec n "^06d"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec n "=5d"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec n "*=6d"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec n "5d"}"]
  let _ ← pyPrintIO [pyPrintArg s! "{PastaLean.pyFormatSpec n "<6d"}|"]

def braces : PastaLean.ProofMode.PyProofM Unit := do
  let mut x : String := "a"
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "{x}-$\{NAME}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "$\{{x}}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg s! "\{{x }}-\{{x}}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg "{literal}"]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStrFormat "{{kept}}" [])]

attribute [simp] braces

def braces'rn : IO Unit := do
  let mut x : String := "a"
  let _ ← pyPrintIO [pyPrintArg s! "{x}-$\{NAME}"]
  let _ ← pyPrintIO [pyPrintArg s! "$\{{x}}"]
  let _ ← pyPrintIO [pyPrintArg s! "\{{x }}-\{{x}}"]
  let _ ← pyPrintIO [pyPrintArg "{literal}"]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStrFormat "{{kept}}" [])]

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

def encoding : PastaLean.ProofMode.PyProofM Unit := do
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringEncode (PastaLean.pyChr (8364 : Int)) "utf-8"))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringEncode (PastaLean.pyChr (223 : Int)) "utf-8"))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringEncode (PastaLean.pyChr (223 : Int)) "latin-1"))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringEncode "abc"))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringEncode (PastaLean.pyChr (8364 : Int)) "utf-8")]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringEncode "abc" "ascii")]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyBytesDecode (PastaLean.pyStringEncode (PastaLean.pyChr (8364 : Int)) "utf-8") "utf-8")]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyBytesDecode (PastaLean.pyStringEncode "abc"))]

attribute [simp] encoding

def encoding'rn : IO Unit := do
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringEncode (PastaLean.pyChr (8364 : Int)) "utf-8"))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringEncode (PastaLean.pyChr (223 : Int)) "utf-8"))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringEncode (PastaLean.pyChr (223 : Int)) "latin-1"))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringEncode "abc"))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringEncode (PastaLean.pyChr (8364 : Int)) "utf-8")]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringEncode "abc" "ascii")]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyBytesDecode (PastaLean.pyStringEncode (PastaLean.pyChr (8364 : Int)) "utf-8") "utf-8")]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyBytesDecode (PastaLean.pyStringEncode "abc"))]

def case_mapping : PastaLean.ProofMode.PyProofM Unit := do
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringUpper (PastaLean.pyChr (223 : Int))))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringUpper (PastaLean.pyChr (223 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyStringUpper (PastaLean.pyChr (233 : Int)) == PastaLean.pyChr (201 : Int))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyStringLower (PastaLean.pyChr (913 : Int))),
          pyPrintArg (PastaLean.pyStringLower (PastaLean.pyChr (931 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg
            (PastaLean.pyOrd
              (PastaLean.pyStringLower (PastaLean.pyChr (913 : Int) +ₚ PastaLean.pyChr (931 : Int)))⦋(1 : Int)⦌)]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg
            (PastaLean.pyOrd
              (PastaLean.pyStringLower
                  (PastaLean.pyChr (913 : Int) +ₚ PastaLean.pyChr (931 : Int) +ₚ
                    PastaLean.pyChr (913 : Int)))⦋(1 : Int)⦌)]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringLower (PastaLean.pyChr (304 : Int))))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringUpper (PastaLean.pyChr (64256 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyStringLower "STRASSE"), pyPrintArg (PastaLean.pyStringUpper "Grusse")]

attribute [simp] case_mapping

def case_mapping'rn : IO Unit := do
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringUpper (PastaLean.pyChr (223 : Int))))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringUpper (PastaLean.pyChr (223 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringUpper (PastaLean.pyChr (233 : Int)) == PastaLean.pyChr (201 : Int))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyStringLower (PastaLean.pyChr (913 : Int))),
          pyPrintArg (PastaLean.pyStringLower (PastaLean.pyChr (931 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg
            (PastaLean.pyOrd
              (PastaLean.pyStringLower (PastaLean.pyChr (913 : Int) +ₚ PastaLean.pyChr (931 : Int)))⦋(1 : Int)⦌)]
  let _ ←
    pyPrintIO
        [pyPrintArg
            (PastaLean.pyOrd
              (PastaLean.pyStringLower
                  (PastaLean.pyChr (913 : Int) +ₚ PastaLean.pyChr (931 : Int) +ₚ
                    PastaLean.pyChr (913 : Int)))⦋(1 : Int)⦌)]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyLen (PastaLean.pyStringLower (PastaLean.pyChr (304 : Int))))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringUpper (PastaLean.pyChr (64256 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringLower "STRASSE"), pyPrintArg (PastaLean.pyStringUpper "Grusse")]

def folding_and_title : PastaLean.ProofMode.PyProofM Unit := do
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringCasefold (PastaLean.pyChr (223 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyStringCasefold (PastaLean.pyChr (931 : Int))),
          pyPrintArg (PastaLean.pyStringCasefold (PastaLean.pyChr (962 : Int)))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringTitle "ab c'd")]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyChr (453 : Int)), pyPrintArg (PastaLean.pyStringTitle (PastaLean.pyChr (453 : Int))),
          pyPrintArg (PastaLean.pyStringUpper (PastaLean.pyChr (453 : Int))),
          pyPrintArg (PastaLean.pyStringLower (PastaLean.pyChr (453 : Int)))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringSwapcase (PastaLean.pyChr (453 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyStringCapitalize "hello world"),
          pyPrintArg (PastaLean.pyStringCapitalize (PastaLean.pyChr (223 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyStringTitle ("gree" +ₚ PastaLean.pyChr (931 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyStringSwapcase "aBc"),
          pyPrintArg (PastaLean.pyStringSwapcase (PastaLean.pyChr (233 : Int)))]

attribute [simp] folding_and_title

def folding_and_title'rn : IO Unit := do
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringCasefold (PastaLean.pyChr (223 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyStringCasefold (PastaLean.pyChr (931 : Int))),
          pyPrintArg (PastaLean.pyStringCasefold (PastaLean.pyChr (962 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringTitle "ab c'd")]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyChr (453 : Int)), pyPrintArg (PastaLean.pyStringTitle (PastaLean.pyChr (453 : Int))),
          pyPrintArg (PastaLean.pyStringUpper (PastaLean.pyChr (453 : Int))),
          pyPrintArg (PastaLean.pyStringLower (PastaLean.pyChr (453 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringSwapcase (PastaLean.pyChr (453 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyStringCapitalize "hello world"),
          pyPrintArg (PastaLean.pyStringCapitalize (PastaLean.pyChr (223 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyStringTitle ("gree" +ₚ PastaLean.pyChr (931 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyStringSwapcase "aBc"),
          pyPrintArg (PastaLean.pyStringSwapcase (PastaLean.pyChr (233 : Int)))]

def classification : PastaLean.ProofMode.PyProofM Unit := do
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsAlpha (PastaLean.pyChr (233 : Int))),
          pyPrintArg (PastaLean.pyIsDigit (PastaLean.pyChr (1635 : Int))),
          pyPrintArg (PastaLean.pyIsAlpha (PastaLean.pyChr (913 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsDigit (PastaLean.pyChr (178 : Int))),
          pyPrintArg (PastaLean.pyIsDecimal (PastaLean.pyChr (178 : Int))),
          pyPrintArg (PastaLean.pyIsNumeric (PastaLean.pyChr (178 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsDigit (PastaLean.pyChr (189 : Int))),
          pyPrintArg (PastaLean.pyIsNumeric (PastaLean.pyChr (189 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsDecimal (PastaLean.pyChr (1635 : Int))),
          pyPrintArg (PastaLean.pyIsNumeric (PastaLean.pyChr (1635 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsAlphanum (PastaLean.pyChr (233 : Int))),
          pyPrintArg (PastaLean.pyIsAlphanum (PastaLean.pyChr (1635 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsLower (PastaLean.pyChr (233 : Int))),
          pyPrintArg (PastaLean.pyIsUpper (PastaLean.pyChr (201 : Int))),
          pyPrintArg (PastaLean.pyIsLower (PastaLean.pyChr (453 : Int))),
          pyPrintArg (PastaLean.pyIsUpper (PastaLean.pyChr (453 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsLower "abc"), pyPrintArg (PastaLean.pyIsUpper "ABC"),
          pyPrintArg (PastaLean.pyIsLower ""), pyPrintArg (PastaLean.pyIsLower "123")]

attribute [simp] classification

def classification'rn : IO Unit := do
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsAlpha (PastaLean.pyChr (233 : Int))),
          pyPrintArg (PastaLean.pyIsDigit (PastaLean.pyChr (1635 : Int))),
          pyPrintArg (PastaLean.pyIsAlpha (PastaLean.pyChr (913 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsDigit (PastaLean.pyChr (178 : Int))),
          pyPrintArg (PastaLean.pyIsDecimal (PastaLean.pyChr (178 : Int))),
          pyPrintArg (PastaLean.pyIsNumeric (PastaLean.pyChr (178 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsDigit (PastaLean.pyChr (189 : Int))),
          pyPrintArg (PastaLean.pyIsNumeric (PastaLean.pyChr (189 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsDecimal (PastaLean.pyChr (1635 : Int))),
          pyPrintArg (PastaLean.pyIsNumeric (PastaLean.pyChr (1635 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsAlphanum (PastaLean.pyChr (233 : Int))),
          pyPrintArg (PastaLean.pyIsAlphanum (PastaLean.pyChr (1635 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsLower (PastaLean.pyChr (233 : Int))),
          pyPrintArg (PastaLean.pyIsUpper (PastaLean.pyChr (201 : Int))),
          pyPrintArg (PastaLean.pyIsLower (PastaLean.pyChr (453 : Int))),
          pyPrintArg (PastaLean.pyIsUpper (PastaLean.pyChr (453 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsLower "abc"), pyPrintArg (PastaLean.pyIsUpper "ABC"),
          pyPrintArg (PastaLean.pyIsLower ""), pyPrintArg (PastaLean.pyIsLower "123")]

def integers : PastaLean.ProofMode.PyProofM Unit := do
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyInt (PastaLean.pyChr (1635 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyInt (PastaLean.pyChr (1635 : Int) +ₚ PastaLean.pyChr (1636 : Int)))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyInt "  42  ")]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyInt "\x0b42\x0c")]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyInt (PastaLean.pyChr (160 : Int) +ₚ "42" +ₚ PastaLean.pyChr (12288 : Int)))]
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.pyInt "-1_000")]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIntBase "ff" (16 : Int)), pyPrintArg (PastaLean.pyIntBase "z" (36 : Int))]

attribute [simp] integers

def integers'rn : IO Unit := do
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyInt (PastaLean.pyChr (1635 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyInt (PastaLean.pyChr (1635 : Int) +ₚ PastaLean.pyChr (1636 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyInt "  42  ")]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyInt "\x0b42\x0c")]
  let _ ←
    pyPrintIO [pyPrintArg (PastaLean.pyInt (PastaLean.pyChr (160 : Int) +ₚ "42" +ₚ PastaLean.pyChr (12288 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyInt "-1_000")]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.pyIntBase "ff" (16 : Int)), pyPrintArg (PastaLean.pyIntBase "z" (36 : Int))]

def identifiers_and_printing : PastaLean.ProofMode.PyProofM Unit := do
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsIdentifier "x1"), pyPrintArg (PastaLean.pyIsIdentifier "1x"),
          pyPrintArg (PastaLean.pyIsIdentifier ""), pyPrintArg (PastaLean.pyIsIdentifier "_")]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsIdentifier (PastaLean.pyChr (233 : Int) +ₚ "x")),
          pyPrintArg (PastaLean.pyIsIdentifier ("x" +ₚ PastaLean.pyChr (233 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsPrintable "ab c"), pyPrintArg (PastaLean.pyIsPrintable ""),
          pyPrintArg (PastaLean.pyIsPrintable "a\tb")]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pyIsPrintable (PastaLean.pyChr (173 : Int))),
          pyPrintArg (PastaLean.pyIsPrintable (PastaLean.pyChr (233 : Int))),
          pyPrintArg (PastaLean.pyIsPrintable (PastaLean.pyChr (8232 : Int)))]

attribute [simp] identifiers_and_printing

def identifiers_and_printing'rn : IO Unit := do
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsIdentifier "x1"), pyPrintArg (PastaLean.pyIsIdentifier "1x"),
          pyPrintArg (PastaLean.pyIsIdentifier ""), pyPrintArg (PastaLean.pyIsIdentifier "_")]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsIdentifier (PastaLean.pyChr (233 : Int) +ₚ "x")),
          pyPrintArg (PastaLean.pyIsIdentifier ("x" +ₚ PastaLean.pyChr (233 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsPrintable "ab c"), pyPrintArg (PastaLean.pyIsPrintable ""),
          pyPrintArg (PastaLean.pyIsPrintable "a\tb")]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.pyIsPrintable (PastaLean.pyChr (173 : Int))),
          pyPrintArg (PastaLean.pyIsPrintable (PastaLean.pyChr (233 : Int))),
          pyPrintArg (PastaLean.pyIsPrintable (PastaLean.pyChr (8232 : Int)))]

def representation : PastaLean.ProofMode.PyProofM Unit := do
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (7 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (127 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.PyPrintable.pyReprify ("a" +ₚ PastaLean.pyChr (0 : Int) +ₚ "b")),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (27 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (128 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (160 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (173 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (8232 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (65279 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (65535 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (233 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (913 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (917505 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof [pyPrintArg (PastaLean.PyPrintable.pyReprify ("'" +ₚ PastaLean.pyChr (7 : Int)))]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.PyPrintable.pyReprify "\t"), pyPrintArg (PastaLean.PyPrintable.pyReprify "\\"),
          pyPrintArg (PastaLean.PyPrintable.pyReprify "'")]
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.PyPrintable.pyReprify [PastaLean.pyChr (7 : Int), PastaLean.pyChr (233 : Int)])]

attribute [simp] representation

def representation'rn : IO Unit := do
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (7 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (127 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.PyPrintable.pyReprify ("a" +ₚ PastaLean.pyChr (0 : Int) +ₚ "b")),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (27 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (128 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (160 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (173 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (8232 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (65279 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (65535 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (233 : Int))),
          pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (913 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.PyPrintable.pyReprify (PastaLean.pyChr (917505 : Int)))]
  let _ ← pyPrintIO [pyPrintArg (PastaLean.PyPrintable.pyReprify ("'" +ₚ PastaLean.pyChr (7 : Int)))]
  let _ ←
    pyPrintIO
        [pyPrintArg (PastaLean.PyPrintable.pyReprify "\t"), pyPrintArg (PastaLean.PyPrintable.pyReprify "\\"),
          pyPrintArg (PastaLean.PyPrintable.pyReprify "'")]
  let _ ←
    pyPrintIO [pyPrintArg (PastaLean.PyPrintable.pyReprify [PastaLean.pyChr (7 : Int), PastaLean.pyChr (233 : Int)])]

def main' :=
  (show Unit from
    Id.run do
      let _ := zero_padding
      let _ := explicit_alignment
      let _ := braces
      let _ := whitespace_set
      let _ := explicit_space
      let _ := line_boundaries
      let _ := tabs_and_ascii
      let _ := encoding
      let _ := case_mapping
      let _ := folding_and_title
      let _ := classification
      let _ := integers
      let _ := identifiers_and_printing
      let _ := representation)

attribute [simp, taste_ingr] main'

def main''rn :=
  (show Unit from
    Id.run do
      let _ := zero_padding'rn
      let _ := explicit_alignment'rn
      let _ := braces'rn
      let _ := whitespace_set'rn
      let _ := explicit_space'rn
      let _ := line_boundaries'rn
      let _ := tabs_and_ascii'rn
      let _ := encoding'rn
      let _ := case_mapping'rn
      let _ := folding_and_title'rn
      let _ := classification'rn
      let _ := integers'rn
      let _ := identifiers_and_printing'rn
      let _ := representation'rn)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
