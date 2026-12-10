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
`iter(xs)` is a CURSOR: every consumer resumes where the last one stopped.

Each function pairs a partial consumer with a later one, which is the shape that distinguishes a
cursor from PastaLean's older whole-list model (where the second consumer restarted).
-/
def break_then_resume := fun (xs : List Int) ↦
  Id.run
    (do
      let mut it : List Int := PastaLean.pyList xs
      let mut first : List Int := []
      for e in (PastaLean.pyIter it) do
        it := PastaLean.pySlice it (some (1 : Int)) none none
        first := PastaLean.pyAppend first e
        if h_1 : e > (3 : Int) then 
          break
      let mut rest : List Int := []
      for e in (PastaLean.pyIter it) do
        it := PastaLean.pySlice it (some (1 : Int)) none none
        rest := PastaLean.pyAppend rest e
      let p'_ret_1 := (first, rest)
      return p'_ret_1)

attribute [simp, taste_ingr] break_then_resume

def break_then_resume'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut it : List Int := PastaLean.pyList xs
      let mut first : List Int := []
      for e in (PastaLean.pyIter it) do
        it := PastaLean.pySlice it (some (1 : Int)) none none
        first := PastaLean.pyAppend first e
        if h_1 : e > (3 : Int) then 
          break
      let mut rest : List Int := []
      for e in (PastaLean.pyIter it) do
        it := PastaLean.pySlice it (some (1 : Int)) none none
        rest := PastaLean.pyAppend rest e
      let p'_ret_1 := (first, rest)
      return p'_ret_1)

def step_then_rest := fun (xs : List Int) ↦
  Id.run
    (do
      let mut it : List Int := PastaLean.pyList xs
      let mut __pl_it_1 : Int := if PastaLean.pyTruthy it then it⦋(0 : Int)⦌ else -(1 : Int)
      it := PastaLean.pySlice it (some (1 : Int)) none none
      let mut a : Int := __pl_it_1
      let mut __pl_it_2 : Int := if PastaLean.pyTruthy it then it⦋(0 : Int)⦌ else -(1 : Int)
      it := PastaLean.pySlice it (some (1 : Int)) none none
      let mut b : Int := __pl_it_2
      let mut rest : List Int := []
      for e in (PastaLean.pyIter it) do
        it := PastaLean.pySlice it (some (1 : Int)) none none
        rest := PastaLean.pyAppend rest e
      let p'_ret_1 := (a, (b, rest))
      return p'_ret_1)

attribute [simp, taste_ingr] step_then_rest

def step_then_rest'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut it : List Int := PastaLean.pyList xs
      let mut __pl_it_1 : Int := if PastaLean.pyTruthy it then it⦋(0 : Int)⦌ else -(1 : Int)
      it := PastaLean.pySlice it (some (1 : Int)) none none
      let mut a : Int := __pl_it_1
      let mut __pl_it_2 : Int := if PastaLean.pyTruthy it then it⦋(0 : Int)⦌ else -(1 : Int)
      it := PastaLean.pySlice it (some (1 : Int)) none none
      let mut b : Int := __pl_it_2
      let mut rest : List Int := []
      for e in (PastaLean.pyIter it) do
        it := PastaLean.pySlice it (some (1 : Int)) none none
        rest := PastaLean.pyAppend rest e
      let p'_ret_1 := (a, (b, rest))
      return p'_ret_1)

def drain_then_resume := fun (xs : List Int) ↦
  Id.run
    (do
      /-
      A draining consumer leaves nothing: the second loop runs zero times.
      -/
      let mut it : List Int := PastaLean.pyList xs
      let mut __pl_it_3 : List Int := PastaLean.pyList it
      it := []
      let mut seen : List Int := PastaLean.pySort __pl_it_3
      let mut again : List Int := []
      for e in (PastaLean.pyIter it) do
        it := PastaLean.pySlice it (some (1 : Int)) none none
        again := PastaLean.pyAppend again e
      let p'_ret_1 := (seen, again)
      return p'_ret_1)

attribute [simp, taste_ingr] drain_then_resume

def drain_then_resume'rn := fun (xs : List Int) ↦
  Id.run
    (do
      /-
      A draining consumer leaves nothing: the second loop runs zero times.
      -/
      let mut it : List Int := PastaLean.pyList xs
      let mut __pl_it_3 : List Int := PastaLean.pyList it
      it := []
      let mut seen : List Int := PastaLean.pySort __pl_it_3
      let mut again : List Int := []
      for e in (PastaLean.pyIter it) do
        it := PastaLean.pySlice it (some (1 : Int)) none none
        again := PastaLean.pyAppend again e
      let p'_ret_1 := (seen, again)
      return p'_ret_1)

def zip_prefix := fun (xs : List Int) ↦ fun (n : Int) ↦
  Id.run
    (do
      /-
      `zip(range(n), it)` takes exactly `n` elements — `range` is first so the zip stops before
          pulling one too many.
      -/
      let mut it : List Int := PastaLean.pyList xs
      let mut __pl_it_4 : List (Int × Int) := PastaLean.pyList (PastaLean.pyZip (PastaLean.pyRange n) it)
      it := PastaLean.pySlice it (some (PastaLean.pyLen __pl_it_4)) none none
      let mut pairs : List (Int × Int) := PastaLean.pyList __pl_it_4
      let mut tail : List Int := []
      for e in (PastaLean.pyIter it) do
        it := PastaLean.pySlice it (some (1 : Int)) none none
        tail := PastaLean.pyAppend tail e
      let p'_ret_1 := (pairs, tail)
      return p'_ret_1)

attribute [simp, taste_ingr] zip_prefix

def zip_prefix'rn := fun (xs : List Int) ↦ fun (n : Int) ↦
  Id.run
    (do
      /-
      `zip(range(n), it)` takes exactly `n` elements — `range` is first so the zip stops before
          pulling one too many.
      -/
      let mut it : List Int := PastaLean.pyList xs
      let mut __pl_it_4 : List (Int × Int) := PastaLean.pyList (PastaLean.pyZip (PastaLean.pyRange n) it)
      it := PastaLean.pySlice it (some (PastaLean.pyLen __pl_it_4)) none none
      let mut pairs : List (Int × Int) := PastaLean.pyList __pl_it_4
      let mut tail : List Int := []
      for e in (PastaLean.pyIter it) do
        it := PastaLean.pySlice it (some (1 : Int)) none none
        tail := PastaLean.pyAppend tail e
      let p'_ret_1 := (pairs, tail)
      return p'_ret_1)

def main : IO Unit := do
  let inputText ← IO.getStdin >>= fun h => h.readToEnd
  let inputStream : PastaLean.ProofMode.IOStream := PastaLean.ProofMode.IOStream.ofText inputText
  let initState : PastaLean.ProofMode.IOState := { input := inputStream, output := [] }
  let (result, finalState) :=
    (((do
          let _ ←
            PastaLean.ProofMode.pyPrintProof
                [pyPrintArg (break_then_resume [(1 : Int), (2 : Int), (5 : Int), (7 : Int), (9 : Int)])]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (break_then_resume [(1 : Int), (2 : Int)])]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (step_then_rest [(8 : Int), (6 : Int), (7 : Int)])]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (step_then_rest [])]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (drain_then_resume [(3 : Int), (1 : Int), (2 : Int)])]
          let _ ←
            PastaLean.ProofMode.pyPrintProof
                [pyPrintArg (zip_prefix [(5 : Int), (1 : Int), (4 : Int), (2 : Int), (3 : Int)] (2 : Int))]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (zip_prefix [(5 : Int)] (3 : Int))]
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
  let _ ← pyPrintIO [pyPrintArg (break_then_resume'rn [(1 : Int), (2 : Int), (5 : Int), (7 : Int), (9 : Int)])]
  let _ ← pyPrintIO [pyPrintArg (break_then_resume'rn [(1 : Int), (2 : Int)])]
  let _ ← pyPrintIO [pyPrintArg (step_then_rest'rn [(8 : Int), (6 : Int), (7 : Int)])]
  let _ ← pyPrintIO [pyPrintArg (step_then_rest'rn [])]
  let _ ← pyPrintIO [pyPrintArg (drain_then_resume'rn [(3 : Int), (1 : Int), (2 : Int)])]
  let _ ← pyPrintIO [pyPrintArg (zip_prefix'rn [(5 : Int), (1 : Int), (4 : Int), (2 : Int), (3 : Int)] (2 : Int))]
  let _ ← pyPrintIO [pyPrintArg (zip_prefix'rn [(5 : Int)] (3 : Int))]
  pure ()

end PastaLean.User.Root
