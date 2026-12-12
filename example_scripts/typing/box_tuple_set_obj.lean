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
Every element kind that a dynamic (`PyAny`) container must be able to hold.

`PyAny` originally had arms only for the scalars plus `list` and `dict`, so a container that
widened to `list[any]` rejected a tuple, a set, a class instance or a bare `None` with a raw Lean
type mismatch. Each branch below forces the widening by writing two different element types.
-/
structure Point where
  x : Int
  y : Int
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy Point where truthy _ := true

instance : PastaLean.PyBool Point where pyBool _ := true

instance : PastaLean.PyTyped Point where pyTypeOf _ := TypeInfer.PyType.cls "Point"

instance : PastaLean.PyToValue Point where
  toValue x := PastaLean.PyAny.obj "Point" [("x", PastaLean.toValue x.x), ("y", PastaLean.toValue x.y)]

instance : CoeHead Point PastaLean.PyAny :=
  ⟨PastaLean.toValue⟩

instance : Coe Point (Option Point) :=
  ⟨some⟩

def Point.new : Int → Int → Point := fun (x : Int) ↦ fun (y : Int) ↦ ({ x := x, y := y } : Point)

structure Point'rn where
  x : Int
  y : Int
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy Point'rn where truthy _ := true

instance : PastaLean.PyBool Point'rn where pyBool _ := true

instance : PastaLean.PyTyped Point'rn where pyTypeOf _ := TypeInfer.PyType.cls "Point"

instance : PastaLean.PyToValue Point'rn where
  toValue x := PastaLean.PyAny.obj "Point" [("x", PastaLean.toValue x.x), ("y", PastaLean.toValue x.y)]

instance : CoeHead Point'rn PastaLean.PyAny :=
  ⟨PastaLean.toValue⟩

instance : Coe Point'rn (Option Point'rn) :=
  ⟨some⟩

def Point'rn.new : Int → Int → Point'rn := fun (x : Int) ↦ fun (y : Int) ↦ ({ x := x, y := y } : Point'rn)

def tuples := fun (flag : Bool) ↦
  Id.run
    (do
      let mut h : List PyAny := []
      if h_1 : PastaLean.pyTruthy flag then 
        h := PastaLean.pyAppend h ((1 : Int), (2 : Int))
      else
        h := PastaLean.pyAppend h "pair"
      return h)

attribute [simp, taste_ingr] tuples

def tuples'rn := fun (flag : Bool) ↦
  Id.run
    (do
      let mut h : List PyAny := []
      if h_1 : PastaLean.pyTruthy flag then 
        h := PastaLean.pyAppend h ((1 : Int), (2 : Int))
      else
        h := PastaLean.pyAppend h "pair"
      return h)

def sets := fun (flag : Bool) ↦
  Id.run
    (do
      let mut h : List PyAny := []
      if h_1 : PastaLean.pyTruthy flag then 
        h := PastaLean.pyAppend h (PastaLean.pySetFromList [(1 : Int), (2 : Int)])
      else
        h := PastaLean.pyAppend h "set"
      return h)

attribute [simp, taste_ingr] sets

def sets'rn := fun (flag : Bool) ↦
  Id.run
    (do
      let mut h : List PyAny := []
      if h_1 : PastaLean.pyTruthy flag then 
        h := PastaLean.pyAppend h (PastaLean.pySetFromList [(1 : Int), (2 : Int)])
      else
        h := PastaLean.pyAppend h "set"
      return h)

def objects := fun (flag : Bool) ↦
  Id.run
    (do
      let mut h : List PyAny := []
      if h_1 : PastaLean.pyTruthy flag then 
        h := PastaLean.pyAppend h (Point.new (1 : Int) (2 : Int))
      else
        h := PastaLean.pyAppend h "point"
      let p'_ret_1 := PastaLean.pyLen h
      return p'_ret_1)

attribute [simp, taste_ingr] objects

def objects'rn := fun (flag : Bool) ↦
  Id.run
    (do
      let mut h : List PyAny := []
      if h_1 : PastaLean.pyTruthy flag then 
        h := PastaLean.pyAppend h (Point'rn.new (1 : Int) (2 : Int))
      else
        h := PastaLean.pyAppend h "point"
      let p'_ret_1 := PastaLean.pyLen h
      return p'_ret_1)

def nones :=
  Id.run
    (do
      let mut xs : List PyAny :=
        [((1 : Int) : PastaLean.PyAny), ("a" : PastaLean.PyAny), ((2.5 : Rat) : PastaLean.PyAny),
          (Bool.true : PastaLean.PyAny)]
      xs := PastaLean.pyAppend xs PastaLean.PyAny.none
      return xs)

attribute [simp, taste_ingr] nones

def nones'rn :=
  Id.run
    (do
      let mut xs : List PyAny :=
        [((1 : Int) : PastaLean.PyAny), ("a" : PastaLean.PyAny), ((2.5 : Float) : PastaLean.PyAny),
          (Bool.true : PastaLean.PyAny)]
      xs := PastaLean.pyAppend xs PastaLean.PyAny.none
      return xs)

def tuple_ops :=
  let t := (((3 : Int), ((1 : Int), (2 : Int))) : Int × Int × Int)
  let mixed := ([t, "t"] : List PyAny)
  let first := mixed⦋(0 : Int)⦌
  -- `1 in first` is NOT here: a boxed receiver with a concrete needle has no instance, because
  -- `PyContains`'s needle is an `outParam`. Tracked in TODO.md.
  (PastaLean.pyLen first, (first⦋((0 : Int) : PastaLean.PyAny)⦌, PastaLean.pySort first))

attribute [simp, taste_ingr] tuple_ops

def tuple_ops'rn :=
  let t := (((3 : Int), ((1 : Int), (2 : Int))) : Int × Int × Int)
  let mixed := ([t, "t"] : List PyAny)
  let first := mixed⦋(0 : Int)⦌
  -- `1 in first` is NOT here: a boxed receiver with a concrete needle has no instance, because
  -- `PyContains`'s needle is an `outParam`. Tracked in TODO.md.
  (PastaLean.pyLen first, (first⦋((0 : Int) : PastaLean.PyAny)⦌, PastaLean.pySort first))

def main' :=
  ((do
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (tuples Bool.true)]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (tuples Bool.false)]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (sets Bool.true)]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (objects Bool.true)]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg nones]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg tuple_ops]
      let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg [((1 : Int), (2 : Int)), ((3 : Int), (4 : Int))]]
      let _ ←
        PastaLean.ProofMode.pyPrintProof
            [pyPrintArg [(((1 : Int), ((2 : Int), (3 : Int))) : PastaLean.PyAny), ("x" : PastaLean.PyAny)]]) :
    PastaLean.ProofMode.PyProofM _)

attribute [simp] main'

def main''rn :=
  ((do
      let _ ← pyPrintIO [pyPrintArg (tuples'rn Bool.true)]
      let _ ← pyPrintIO [pyPrintArg (tuples'rn Bool.false)]
      let _ ← pyPrintIO [pyPrintArg (sets'rn Bool.true)]
      let _ ← pyPrintIO [pyPrintArg (objects'rn Bool.true)]
      let _ ← pyPrintIO [pyPrintArg nones'rn]
      let _ ← pyPrintIO [pyPrintArg tuple_ops'rn]
      let _ ← pyPrintIO [pyPrintArg [((1 : Int), (2 : Int)), ((3 : Int), (4 : Int))]]
      let _ ←
        pyPrintIO [pyPrintArg [(((1 : Int), ((2 : Int), (3 : Int))) : PastaLean.PyAny), ("x" : PastaLean.PyAny)]]) :
    IO _)

def main : IO Unit := do
  let _ := main'
  pure ()

def main'rn : IO Unit := do
  let _ := main''rn
  pure ()

end PastaLean.User.Root
