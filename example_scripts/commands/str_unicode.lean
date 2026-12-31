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
String behaviour outside ASCII, against CPython.

Python's `str` is Unicode, so case mapping, classification and `int()` have to answer for every
script, not only for ASCII. A character can map to more than one under `upper()`, and a capital
sigma lowercases differently depending on what surrounds it.
-/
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
  let _ ←
    pyPrintIO [pyPrintArg (PastaLean.PyPrintable.pyReprify [PastaLean.pyChr (7 : Int), PastaLean.pyChr (233 : Int)])]

def main' :=
  (show Unit from
    Id.run do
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
