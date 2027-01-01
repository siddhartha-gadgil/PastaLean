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
Format specs and f-string braces, against CPython.

A bare `0` in a format spec is Python's `=` alignment: the fill goes between the sign and the
digits. The same rule has to hold for the integer, radix and float conversions, because they share
one padding routine.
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

def main' :=
  (show Unit from
    Id.run do
      let _ := zero_padding
      let _ := explicit_alignment
      let _ := braces)

attribute [simp, taste_ingr] main'

def main''rn :=
  (show Unit from
    Id.run do
      let _ := zero_padding'rn
      let _ := explicit_alignment'rn
      let _ := braces'rn)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
