import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- A container whose elements disagree in type widens to `list[Any]` and each element boxes into
-- PyAny at the write site — literal, append, and loop alike. The boxed list is then read back
-- through the PyAny protocol twins: index, iterate, `len`, print.
--
-- PyAny represents int / bool / str / float / list / dict / None. A tuple, a set or a class
-- instance has no constructor of its own, and a bare `None` written into an already-boxed container
-- is emitted as `Option.none`; both are still rejected. See TODO.md.
def mixed_literal :=
  Id.run
    (do
      let mut xs : List PyAny :=
        [((1 : Int) : PastaLean.PyAny), ("a" : PastaLean.PyAny), (Bool.true : PastaLean.PyAny),
          (PastaLean.PyAny.none : PastaLean.PyAny), ([(2 : Int), (3 : Int)] : PastaLean.PyAny),
          (Std.HashMap.ofList [("k", (4 : Int))] : PastaLean.PyAny)]
      let mut total : Int := (0 : Int)
      for _ in (PastaLean.pyIter xs) do
        total := total +ₚ (1 : Int)
      let p'_ret_1 := (xs, (total, (xs⦋(1 : Int)⦌, PastaLean.pyLen xs)))
      return p'_ret_1)

attribute [simp, taste_ingr] mixed_literal

def mixed_literal'rn :=
  Id.run
    (do
      let mut xs : List PyAny :=
        [((1 : Int) : PastaLean.PyAny), ("a" : PastaLean.PyAny), (Bool.true : PastaLean.PyAny),
          (PastaLean.PyAny.none : PastaLean.PyAny), ([(2 : Int), (3 : Int)] : PastaLean.PyAny),
          (Std.HashMap.ofList [("k", (4 : Int))] : PastaLean.PyAny)]
      let mut total : Int := (0 : Int)
      for _ in (PastaLean.pyIter xs) do
        total := total +ₚ (1 : Int)
      let p'_ret_1 := (xs, (total, (xs⦋(1 : Int)⦌, PastaLean.pyLen xs)))
      return p'_ret_1)

-- Built branch-by-branch: `int` on one path, `str` on the other.
def mixed_appends := fun (flag : Bool) ↦
  Id.run
    (do
      let mut h : List PyAny := []
      if h_1 : PastaLean.pyTruthy flag then 
        h := PastaLean.pyAppend h (7 : Int)
      else
        h := PastaLean.pyAppend h "seven"
      h := PastaLean.pyAppend h [(1 : Int), (2 : Int)]
      return h)

attribute [simp, taste_ingr] mixed_appends

def mixed_appends'rn := fun (flag : Bool) ↦
  Id.run
    (do
      let mut h : List PyAny := []
      if h_1 : PastaLean.pyTruthy flag then 
        h := PastaLean.pyAppend h (7 : Int)
      else
        h := PastaLean.pyAppend h "seven"
      h := PastaLean.pyAppend h [(1 : Int), (2 : Int)]
      return h)

-- Built in a loop, alternating element types.
def mixed_loop := fun (n : Int) ↦
  Id.run
    (do
      let mut out : List PyAny := []
      for i in (PastaLean.pyRange n) do
        if h_1 : i %ₚ (2 : Int) = (0 : Int) then 
          out := PastaLean.pyAppend out i
        else
          out := PastaLean.pyAppend out (PastaLean.pyStr i)
      return out)

attribute [simp, taste_ingr] mixed_loop

def mixed_loop'rn := fun (n : Int) ↦
  Id.run
    (do
      let mut out : List PyAny := []
      for i in (PastaLean.pyRange n) do
        if h_1 : i %ₚ (2 : Int) == (0 : Int) then 
          out := PastaLean.pyAppend out i
        else
          out := PastaLean.pyAppend out (PastaLean.pyStr i)
      return out)

def main : IO Unit := do
  let inputText ← IO.getStdin >>= fun h => h.readToEnd
  let inputStream : PastaLean.ProofMode.IOStream := PastaLean.ProofMode.IOStream.ofText inputText
  let initState : PastaLean.ProofMode.IOState := { input := inputStream, output := [] }
  let (result, finalState) :=
    (((do
          let p'_unpack_value_1 := mixed_literal
          let p'_unpack_pair_1 := p'_unpack_value_1
          let mut xs : List PyAny := Prod.fst p'_unpack_pair_1
          let mut total : Int := Prod.fst (Prod.snd p'_unpack_pair_1)
          let mut second : PyAny := Prod.fst (Prod.snd (Prod.snd p'_unpack_pair_1))
          let mut size : Int := Prod.snd (Prod.snd (Prod.snd p'_unpack_pair_1))
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg xs]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg total, pyPrintArg second, pyPrintArg size]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (mixed_appends Bool.true)]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (mixed_appends Bool.false)]
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (mixed_loop (5 : Int))]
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
  let p'_unpack_value_1 := mixed_literal'rn
  let p'_unpack_pair_1 := p'_unpack_value_1
  let mut xs : List PyAny := Prod.fst p'_unpack_pair_1
  let mut total : Int := Prod.fst (Prod.snd p'_unpack_pair_1)
  let mut second : PyAny := Prod.fst (Prod.snd (Prod.snd p'_unpack_pair_1))
  let mut size : Int := Prod.snd (Prod.snd (Prod.snd p'_unpack_pair_1))
  let _ ← pyPrintIO [pyPrintArg xs]
  let _ ← pyPrintIO [pyPrintArg total, pyPrintArg second, pyPrintArg size]
  let _ ← pyPrintIO [pyPrintArg (mixed_appends'rn Bool.true)]
  let _ ← pyPrintIO [pyPrintArg (mixed_appends'rn Bool.false)]
  let _ ← pyPrintIO [pyPrintArg (mixed_loop'rn (5 : Int))]
  pure ()

end PastaLean.User.Root
