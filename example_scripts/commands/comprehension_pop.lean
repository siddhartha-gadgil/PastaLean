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

-- A value-and-mutate call (`pop`) as a comprehension element: it mutates per iteration, so it can't be
-- hoisted out — the comprehension is unfolded to an explicit `acc = []; for …: acc.append(x.pop())`
-- loop, and the `pop` is then split inside the loop body.
def drain_last := fun (buckets : Std.HashMap Int (List Int)) ↦
  Id.run
    (do
      let mut buckets := buckets
      let mut p'_comp_1 : List Int := []
      for k in (PastaLean.pyIter [(1 : Int), (2 : Int), (1 : Int)])do
        let mut p'_popv_4 := PastaLean.pyPopValue (PastaLean.pyGetItem buckets k)
        buckets := PastaLean.pySetItem buckets k (PastaLean.pyPopRest (PastaLean.pyGetItem buckets k))
        p'_comp_1 := PastaLean.pyAppend p'_comp_1 p'_popv_4
      let p'_ret_1 := (p'_comp_1, buckets)
      return p'_ret_1)

attribute [simp, taste_ingr] drain_last

def drain_last'rn := fun (buckets : Std.HashMap Int (List Int)) ↦
  Id.run
    (do
      let mut buckets := buckets
      let mut p'_comp_1 : List Int := []
      for k in (PastaLean.pyIter [(1 : Int), (2 : Int), (1 : Int)])do
        let mut p'_popv_4 := PastaLean.pyPopValue (PastaLean.pyGetItem buckets k)
        buckets := PastaLean.pySetItem buckets k (PastaLean.pyPopRest (PastaLean.pyGetItem buckets k))
        p'_comp_1 := PastaLean.pyAppend p'_comp_1 p'_popv_4
      let p'_ret_1 := (p'_comp_1, buckets)
      return p'_ret_1)

-- An `if` clause inside the comprehension must guard the (mutating) append.
def drain_if := fun (buckets : Std.HashMap Int (List Int)) ↦ fun (ks : List Int) ↦
  Id.run
    (do
      let mut buckets := buckets
      let mut p'_comp_2 : List Int := []
      for k in (PastaLean.pyIter ks)do
        if h_1 : PastaLean.pyTruthy buckets⦋k⦌ then 
          let mut p'_popv_5 := PastaLean.pyPopValue (PastaLean.pyGetItem buckets k)
          buckets := PastaLean.pySetItem buckets k (PastaLean.pyPopRest (PastaLean.pyGetItem buckets k))
          p'_comp_2 := PastaLean.pyAppend p'_comp_2 p'_popv_5
      let p'_ret_1 := (p'_comp_2, buckets)
      return p'_ret_1)

attribute [simp, taste_ingr] drain_if

def drain_if'rn := fun (buckets : Std.HashMap Int (List Int)) ↦ fun (ks : List Int) ↦
  Id.run
    (do
      let mut buckets := buckets
      let mut p'_comp_2 : List Int := []
      for k in (PastaLean.pyIter ks)do
        if h_1 : PastaLean.pyTruthy buckets⦋k⦌ then 
          let mut p'_popv_5 := PastaLean.pyPopValue (PastaLean.pyGetItem buckets k)
          buckets := PastaLean.pySetItem buckets k (PastaLean.pyPopRest (PastaLean.pyGetItem buckets k))
          p'_comp_2 := PastaLean.pyAppend p'_comp_2 p'_popv_5
      let p'_ret_1 := (p'_comp_2, buckets)
      return p'_ret_1)

def join_pops := fun (groups : Std.HashMap Int (List String)) ↦
  Id.run
    (do
      let mut groups := groups
      let mut p'_comp_3 : List String := []
      for i in (PastaLean.pyRange (3 : Int))do
        let mut p'_popv_6 := PastaLean.pyPopValue (PastaLean.pyGetItem groups i)
        groups := PastaLean.pySetItem groups i (PastaLean.pyPopRest (PastaLean.pyGetItem groups i))
        p'_comp_3 := PastaLean.pyAppend p'_comp_3 p'_popv_6
      let p'_ret_1 := (PastaLean.pyStringJoin "" p'_comp_3, groups)
      return p'_ret_1)

attribute [simp, taste_ingr] join_pops

def join_pops'rn := fun (groups : Std.HashMap Int (List String)) ↦
  Id.run
    (do
      let mut groups := groups
      let mut p'_comp_3 : List String := []
      for i in (PastaLean.pyRange (3 : Int))do
        let mut p'_popv_6 := PastaLean.pyPopValue (PastaLean.pyGetItem groups i)
        groups := PastaLean.pySetItem groups i (PastaLean.pyPopRest (PastaLean.pyGetItem groups i))
        p'_comp_3 := PastaLean.pyAppend p'_comp_3 p'_popv_6
      let p'_ret_1 := (PastaLean.pyStringJoin "" p'_comp_3, groups)
      return p'_ret_1)

def main' :=
  ((do
      let mut b : Std.HashMap Int (List Int) :=
        Std.HashMap.ofList [((1 : Int), [(10 : Int), (11 : Int)]), ((2 : Int), [(20 : Int)])]
      let p'_unpack_value_1 := drain_last b
      let p'_unpack_pair_1 := p'_unpack_value_1
      let mut p'_thread_t1 := Prod.fst p'_unpack_pair_1
      b := Prod.snd p'_unpack_pair_1
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg p'_thread_t1]
      let p'_unpack_value_2 :=
        drain_if (Std.HashMap.ofList [((1 : Int), [(7 : Int)]), ((2 : Int), [])]) [(1 : Int), (2 : Int), (1 : Int)]
      let p'_unpack_pair_2 := p'_unpack_value_2
      let mut p'_thread_t2 := Prod.fst p'_unpack_pair_2
      let mut _ := Prod.snd p'_unpack_pair_2
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg p'_thread_t2]
      let mut g : Std.HashMap Int (List String) :=
        Std.HashMap.ofList [((0 : Int), ["a", "b"]), ((1 : Int), ["c"]), ((2 : Int), ["d", "e"])]
      let p'_unpack_value_3 := join_pops g
      let p'_unpack_pair_3 := p'_unpack_value_3
      let mut p'_thread_t3 := Prod.fst p'_unpack_pair_3
      g := Prod.snd p'_unpack_pair_3
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg p'_thread_t3]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let mut b : Std.HashMap Int (List Int) :=
        Std.HashMap.ofList [((1 : Int), [(10 : Int), (11 : Int)]), ((2 : Int), [(20 : Int)])]
      let p'_unpack_value_1 := drain_last'rn b
      let p'_unpack_pair_1 := p'_unpack_value_1
      let mut p'_thread_t1 := Prod.fst p'_unpack_pair_1
      b := Prod.snd p'_unpack_pair_1
      let _ ← pyPrintIO [pyPrintArg p'_thread_t1]
      let p'_unpack_value_2 :=
        drain_if'rn (Std.HashMap.ofList [((1 : Int), [(7 : Int)]), ((2 : Int), [])]) [(1 : Int), (2 : Int), (1 : Int)]
      let p'_unpack_pair_2 := p'_unpack_value_2
      let mut p'_thread_t2 := Prod.fst p'_unpack_pair_2
      let mut _ := Prod.snd p'_unpack_pair_2
      let _ ← pyPrintIO [pyPrintArg p'_thread_t2]
      let mut g : Std.HashMap Int (List String) :=
        Std.HashMap.ofList [((0 : Int), ["a", "b"]), ((1 : Int), ["c"]), ((2 : Int), ["d", "e"])]
      let p'_unpack_value_3 := join_pops'rn g
      let p'_unpack_pair_3 := p'_unpack_value_3
      let mut p'_thread_t3 := Prod.fst p'_unpack_pair_3
      g := Prod.snd p'_unpack_pair_3
      let _ ← pyPrintIO [pyPrintArg p'_thread_t3]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
