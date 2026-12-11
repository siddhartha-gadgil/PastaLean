import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- A LOCAL initialised only from an empty container literal, whose element type inference never
-- pins, boxes to PyAny — the same graceful degradation an un-inferrable PARAMETER already gets.
-- Without it `let mut out := []` reaches Lean with nothing to pin the element type and instance
-- search goes stuck on `PyLen ?a` / `PyIterable ?a`.
-- `out` is only ever `[]`; `len`/`print` are the only uses, so nothing determines the element.
def empty_list_len :=
  let out := ([] : List PyAny)
  PastaLean.pyLen out

attribute [simp, taste_ingr] empty_list_len

def empty_list_len'rn :=
  let out := ([] : List PyAny)
  PastaLean.pyLen out

-- An empty dict iterated and indexed: both key and value box.
def empty_dict_walk :=
  Id.run
    (do
      let mut out := []
      let mut data : Std.HashMap PyAny PyAny := Std.HashMap.ofList []
      for k in (PastaLean.pyIter data) do
        out := PastaLean.pyAppend out data⦋k⦌
      return out)

attribute [simp, taste_ingr] empty_dict_walk

def empty_dict_walk'rn :=
  Id.run
    (do
      let mut out := []
      let mut data : Std.HashMap PyAny PyAny := Std.HashMap.ofList []
      for k in (PastaLean.pyIter data) do
        out := PastaLean.pyAppend out data⦋k⦌
      return out)

-- Two empty lists, one feeding the other.
def copy_empty :=
  Id.run
    (do
      let mut src : List PyAny := []
      let mut dst := []
      for v in (PastaLean.pyIter src) do
        dst := PastaLean.pyAppend dst v
      return dst)

attribute [simp, taste_ingr] copy_empty

def copy_empty'rn :=
  Id.run
    (do
      let mut src : List PyAny := []
      let mut dst := []
      for v in (PastaLean.pyIter src) do
        dst := PastaLean.pyAppend dst v
      return dst)

-- A local whose element IS determined by its uses must keep its concrete type, not be boxed.
def concrete_still_concrete :=
  Id.run
    (do
      let mut out : List Int := []
      for i in (PastaLean.pyRange (3 : Int)) do
        out := PastaLean.pyAppend out (i *ₚ (2 : Int))
      return out)

attribute [simp, taste_ingr] concrete_still_concrete

def concrete_still_concrete'rn :=
  Id.run
    (do
      let mut out : List Int := []
      for i in (PastaLean.pyRange (3 : Int)) do
        out := PastaLean.pyAppend out (i *ₚ (2 : Int))
      return out)

def main : IO Unit := do
  let inputText ← IO.getStdin >>= fun h => h.readToEnd
  let inputStream : PastaLean.ProofMode.IOStream := PastaLean.ProofMode.IOStream.ofText inputText
  let initState : PastaLean.ProofMode.IOState := { input := inputStream, output := [] }
  let (result, finalState) :=
    (((do
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg empty_list_len]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg empty_dict_walk]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg copy_empty]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg concrete_still_concrete]
          pure ()) :
        PastaLean.ProofMode.PyProofM Unit))
      initState
  let outputLines := finalState.output
  for line in outputLines do
    IO.print line
  match result with
  | .ok _ =>
    pure ()
  | .error err =>
    throw (IO.userError (toString err))

def main'rn : IO Unit := do
  let _ ← pyPrintIO [pyPrintArg empty_list_len'rn]
  let _ ← pyPrintIO [pyPrintArg empty_dict_walk'rn]
  let _ ← pyPrintIO [pyPrintArg copy_empty'rn]
  let _ ← pyPrintIO [pyPrintArg concrete_still_concrete'rn]
  pure ()

end PastaLean.User.Root
