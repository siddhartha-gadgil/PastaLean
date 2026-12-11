import PastaLean
import Libraries
import Std.Tactic.Do

open PastaLean
open Libraries
open Std.Do

set_option linter.all false

set_option maxHeartbeats 200000

namespace PastaLean.User.Root

-- `remove`, `update` and `clear` are shared method names: the receiver's type, not the name,
-- must pick the runtime function. List `remove` and set `update`/`clear` used to lower to the
-- set/dict function and fail to elaborate.
def list_remove :=
  Id.run
    (do
      let mut xs : List Int := [(1 : Int), (2 : Int), (3 : Int), (2 : Int)]
      xs := PastaLean.pyRemove xs (2 : Int)
      let mut ys : List String := ["a", "b", "a"]
      ys := PastaLean.pyRemove ys "a"
      xs := PastaLean.pyClear xs
      let p'_ret_1 := PastaLean.pyLen xs +ₚ PastaLean.pyLen ys
      return p'_ret_1)

attribute [simp, taste_ingr] list_remove

def list_remove'rn :=
  Id.run
    (do
      let mut xs : List Int := [(1 : Int), (2 : Int), (3 : Int), (2 : Int)]
      xs := PastaLean.pyRemove xs (2 : Int)
      let mut ys : List String := ["a", "b", "a"]
      ys := PastaLean.pyRemove ys "a"
      xs := PastaLean.pyClear xs
      let p'_ret_1 := PastaLean.pyLen xs +ₚ PastaLean.pyLen ys
      return p'_ret_1)

def set_remove_update_clear :=
  Id.run
    (do
      let mut s : PastaLean.PySet Int := PastaLean.pySetFromList [(1 : Int), (2 : Int), (3 : Int)]
      s := PastaLean.pyRemove s (2 : Int)
      s := PastaLean.pyUpdate s (PastaLean.pySetFromList [(4 : Int), (5 : Int)])
      let mut total : Int := PastaLean.pyLen s
      s := PastaLean.pyClear s
      let p'_ret_1 := total +ₚ PastaLean.pyLen s
      return p'_ret_1)

attribute [simp, taste_ingr] set_remove_update_clear

def set_remove_update_clear'rn :=
  Id.run
    (do
      let mut s : PastaLean.PySet Int := PastaLean.pySetFromList [(1 : Int), (2 : Int), (3 : Int)]
      s := PastaLean.pyRemove s (2 : Int)
      s := PastaLean.pyUpdate s (PastaLean.pySetFromList [(4 : Int), (5 : Int)])
      let mut total : Int := PastaLean.pyLen s
      s := PastaLean.pyClear s
      let p'_ret_1 := total +ₚ PastaLean.pyLen s
      return p'_ret_1)

def dict_update_clear :=
  Id.run
    (do
      let mut d : Std.HashMap String Int := Std.HashMap.ofList [("a", (1 : Int))]
      d := PastaLean.pyUpdate d (Std.HashMap.ofList [("b", (2 : Int)), ("a", (9 : Int))])
      let mut total : Int := d⦋"a"⦌ +ₚ d⦋"b"⦌ +ₚ PastaLean.pyLen d
      d := PastaLean.pyClear d
      let p'_ret_1 := total +ₚ PastaLean.pyLen d
      return p'_ret_1)

attribute [simp, taste_ingr] dict_update_clear

def dict_update_clear'rn :=
  Id.run
    (do
      let mut d : Std.HashMap String Int := Std.HashMap.ofList [("a", (1 : Int))]
      d := PastaLean.pyUpdate d (Std.HashMap.ofList [("b", (2 : Int)), ("a", (9 : Int))])
      let mut total : Int := d⦋"a"⦌ +ₚ d⦋"b"⦌ +ₚ PastaLean.pyLen d
      d := PastaLean.pyClear d
      let p'_ret_1 := total +ₚ PastaLean.pyLen d
      return p'_ret_1)

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg list_remove]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg set_remove_update_clear]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg dict_update_clear]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg list_remove'rn]
      let _ ← pyPrintIO [pyPrintArg set_remove_update_clear'rn]
      let _ ← pyPrintIO [pyPrintArg dict_update_clear'rn]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
