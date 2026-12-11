import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- A receiver type inference cannot pin stays boxed, so every container protocol also needs its
-- boxed instance. The needle (`2`, `"ll"`) keeps its concrete type at the call site, so the boxed
-- instance has to accept it rather than rely on a coercion.
def box := fun (flag : Bool) ↦
  (show PastaLean.PyAny from if PastaLean.pyTruthy flag then [(1 : Int), (2 : Int), (3 : Int), (2 : Int)] else "hello")

attribute [simp] box

def box'rn := fun (flag : Bool) ↦
  (show PastaLean.PyAny from if PastaLean.pyTruthy flag then [(1 : Int), (2 : Int), (3 : Int), (2 : Int)] else "hello")

def boxed_list :=
  Id.run
    (do
      let mut xs : PyAny := box Bool.true
      let mut hits : Int := PastaLean.pyCount xs (2 : Int)
      let mut «at» : Int := PastaLean.pyIndex xs (3 : Int)
      xs := PastaLean.pyRemove xs (2 : Int)
      let mut seen : Int := PastaLean.pyLen xs
      xs := PastaLean.pyClear xs
      let p'_ret_1 := hits +ₚ «at» +ₚ seen +ₚ PastaLean.pyLen xs
      return p'_ret_1)

attribute [simp, taste_ingr] boxed_list

def boxed_list'rn :=
  Id.run
    (do
      let mut xs : PyAny := box'rn Bool.true
      let mut hits : Int := PastaLean.pyCount xs (2 : Int)
      let mut «at» : Int := PastaLean.pyIndex xs (3 : Int)
      xs := PastaLean.pyRemove xs (2 : Int)
      let mut seen : Int := PastaLean.pyLen xs
      xs := PastaLean.pyClear xs
      let p'_ret_1 := hits +ₚ «at» +ₚ seen +ₚ PastaLean.pyLen xs
      return p'_ret_1)

def boxed_str :=
  let s := box Bool.false
  PastaLean.pyCount s "l" +ₚ PastaLean.pyFind s "ll" +ₚ PastaLean.pyFind s "z"

attribute [simp, taste_ingr] boxed_str

def boxed_str'rn :=
  let s := box'rn Bool.false
  PastaLean.pyCount s "l" +ₚ PastaLean.pyFind s "ll" +ₚ PastaLean.pyFind s "z"

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg boxed_list]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg boxed_str]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg boxed_list'rn]
      let _ ← pyPrintIO [pyPrintArg boxed_str'rn]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
