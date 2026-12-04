import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false
set_option mvcgen.warning false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- TOP-LEVEL mutated-parameter threading. Python passes containers by reference, so a function that
-- mutates a parameter in place is visible to its caller; Lean's value semantics are not, so the
-- mutated parameter is handed back on the return and every call site rebinds it
-- (`annotate_threaded_params` in the driver + `threadTopLevelParams` in ClosureConvert). Before this
-- existed a top-level mutator compiled to a silent no-op: `let _ := bump xs v`, mutation discarded.
-- The nested-helper case already worked (closure_threading.py); this covers the top-level one.
-- The base case: a void mutator. `out` must come back [0, 1, 2], not [].
def bump := fun (xs : List Int) ↦ fun (v : Int) ↦
  Id.run
    (do
      let mut xs := xs
      xs := PastaLean.pyAppend xs v
      return xs)

attribute [simp, taste_ingr] bump

def bump'rn := fun (xs : List Int) ↦ fun (v : Int) ↦
  Id.run
    (do
      let mut xs := xs
      xs := PastaLean.pyAppend xs v
      return xs)

def bump_driver := fun (n : Int) ↦
  Id.run
    (do
      let mut out : List Int := []
      for i in (PastaLean.pyRange n)do
        out := bump out i
      return out)

attribute [simp, taste_ingr] bump_driver

def bump_driver'rn := fun (n : Int) ↦
  Id.run
    (do
      let mut out : List Int := []
      for i in (PastaLean.pyRange n)do
        out := bump'rn out i
      return out)

-- TRANSITIVE: `outer` never writes `xs` itself — it only passes it to `bump`, so the mutation
-- reaches the caller only if threading propagates through the call graph (the driver's fixpoint).
def outer := fun (xs : List Int) ↦ fun (v : Int) ↦
  let xs := bump xs (v *ₚ (10 : Int))
  xs

attribute [simp, taste_ingr] outer

def outer'rn := fun (xs : List Int) ↦ fun (v : Int) ↦
  let xs := bump'rn xs (v *ₚ (10 : Int))
  xs

def transitive_driver :=
  let acc := ([] : List Int)
  let acc := outer acc (1 : Int)
  let acc := outer acc (2 : Int)
  acc

attribute [simp, taste_ingr] transitive_driver

def transitive_driver'rn :=
  let acc := ([] : List Int)
  let acc := outer'rn acc (1 : Int)
  let acc := outer'rn acc (2 : Int)
  acc

-- VALUE + MUTATE: `take` both returns a value and mutates its parameter, so it hands back
-- `(value, xs)` and the call site unpacks both — the shape `heappop` needs.
def take := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let mut first : Int := xs⦋(0 : Int)⦌
      xs := PastaLean.pySetItem xs (0 : Int) (-(1 : Int))
      let p'_ret_1 := (first, xs)
      return p'_ret_1)

attribute [simp, taste_ingr] take

def take'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      let mut first : Int := xs⦋(0 : Int)⦌
      xs := PastaLean.pySetItem xs (0 : Int) (-(1 : Int))
      let p'_ret_1 := (first, xs)
      return p'_ret_1)

def value_mutate_driver :=
  Id.run
    (do
      let mut xs : List Int := [(7 : Int), (8 : Int), (9 : Int)]
      let p'_unpack_value_1 := take xs
      let p'_unpack_pair_1 := p'_unpack_value_1
      xs := Prod.snd p'_unpack_pair_1
      let mut got : Int := Prod.fst p'_unpack_pair_1
      xs := PastaLean.pyAppend xs got
      return xs)

attribute [simp, taste_ingr] value_mutate_driver

def value_mutate_driver'rn :=
  Id.run
    (do
      let mut xs : List Int := [(7 : Int), (8 : Int), (9 : Int)]
      let p'_unpack_value_1 := take'rn xs
      let p'_unpack_pair_1 := p'_unpack_value_1
      xs := Prod.snd p'_unpack_pair_1
      let mut got : Int := Prod.fst p'_unpack_pair_1
      xs := PastaLean.pyAppend xs got
      return xs)

-- An INDEXED write through a parameter (not a method call), inside a loop.
def double_all := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      for i in (PastaLean.pyRange (PastaLean.pyLen xs))do
        xs := PastaLean.pySetItem xs i (xs⦋i⦌ *ₚ (2 : Int))
      return xs)

attribute [simp, taste_ingr] double_all

def double_all'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      for i in (PastaLean.pyRange (PastaLean.pyLen xs))do
        xs := PastaLean.pySetItem xs i (xs⦋i⦌ *ₚ (2 : Int))
      return xs)

def indexed_driver :=
  let xs := ([(1 : Int), (2 : Int), (3 : Int)] : List Int)
  let xs := double_all xs
  xs

attribute [simp, taste_ingr] indexed_driver

def indexed_driver'rn :=
  let xs := ([(1 : Int), (2 : Int), (3 : Int)] : List Int)
  let xs := double_all'rn xs
  xs

-- A parameter that is only READ must NOT be threaded: `total` stays a plain Int-returning call.
def readonly_sum := fun (xs : List Int) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      for x in (PastaLean.pyIter xs)do
        total := total +ₚ x
      return total)

attribute [simp, taste_ingr] readonly_sum

def readonly_sum'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      for x in (PastaLean.pyIter xs)do
        total := total +ₚ x
      return total)

-- A void mutator that SHRINKS its parameter. Driving a `while` with one is the case that fails
-- loudest: an unthreaded call leaves the loop test unchanged, so the program does not print a wrong
-- answer, it never terminates.
def drop_first := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      xs := PastaLean.pyDelItem xs (0 : Int)
      return xs)

attribute [simp, taste_ingr] drop_first

def drop_first'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut xs := xs
      xs := PastaLean.pyDelItem xs (0 : Int)
      return xs)

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (bump_driver (3 : Int))]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (transitive_driver)]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (value_mutate_driver)]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (indexed_driver)]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (readonly_sum [(1 : Int), (2 : Int), (3 : Int)])]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg (bump_driver'rn (3 : Int))]
      let _ ← pyPrintIO [pyPrintArg (transitive_driver'rn)]
      let _ ← pyPrintIO [pyPrintArg (value_mutate_driver'rn)]
      let _ ← pyPrintIO [pyPrintArg (indexed_driver'rn)]
      let _ ← pyPrintIO [pyPrintArg (readonly_sum'rn [(1 : Int), (2 : Int), (3 : Int)])]) :
    IO _)

-- The `__main__` guard body is a statement list too, and is lowered by a DIFFERENT generator than a
-- function body (`ControlFlow.lean`'s guard branch, not `FuncDef.lean`). So the threaded calls below
-- are deliberately written here, at guard level, rather than inside `main`.
def main : IO Unit := do
  let inputText ← IO.getStdin >>= fun h => h.readToEnd
  let inputLines := String.splitOn inputText "\n"
  let inputStream : PastaLean.ProofMode.IOStream :=
    ⟨0, fun i => PastaLean.ProofMode.IOResult.success (List.getD inputLines i "")⟩
  let initState : PastaLean.ProofMode.IOState := { input := inputStream, output := [] }
  let (result, finalState) :=
    (((do
          let _ := main'
          let mut pending := [(1 : Int), (2 : Int), (3 : Int)]
          pending := bump pending (4 : Int)
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg pending]
          let mut seen := (0 : Int)
          while (PastaLean.pyTruthy pending) do
            seen := seen +ₚ (1 : Int)
            pending := drop_first pending
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg seen]
          let mut held := [(5 : Int), (6 : Int), (7 : Int)]
          let p'_unpack_value_1 := take held
          let p'_unpack_pair_1 := p'_unpack_value_1
          held := Prod.snd p'_unpack_pair_1
          let mut taken := Prod.fst p'_unpack_pair_1
          let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg taken, pyPrintArg held]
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
  let _ := main''rn
  let mut pending := [(1 : Int), (2 : Int), (3 : Int)]
  pending := bump'rn pending (4 : Int)
  let _ ← pyPrintIO [pyPrintArg pending]
  let mut seen := (0 : Int)
  while (PastaLean.pyTruthy pending) do
    seen := seen +ₚ (1 : Int)
    pending := drop_first'rn pending
  let _ ← pyPrintIO [pyPrintArg seen]
  let mut held := [(5 : Int), (6 : Int), (7 : Int)]
  let p'_unpack_value_1 := take'rn held
  let p'_unpack_pair_1 := p'_unpack_value_1
  held := Prod.snd p'_unpack_pair_1
  let mut taken := Prod.fst p'_unpack_pair_1
  let _ ← pyPrintIO [pyPrintArg taken, pyPrintArg held]
  pure ()

end PastaLean.User.Root
