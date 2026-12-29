import PastaLean

/-!
# Reading a Python value into Lean

`ToPyLit` (`PyVerify/Refute/Arb.lean`) sends a Lean value out as a `PyLit`. Nothing went the
other way: the refutation search samples its inputs inside Lean, so it never had to decode one.
An FFI caller does, and `OfPyLit` is that direction.

Every instance here mirrors the `ToPyLit` instance of the same type, so a value that makes the
round trip comes back unchanged. The encoding is `PyLit`'s, not a new one.
-/

open Lean PastaLean.Refute

namespace PastaLean.FFI

/-- How a Python-visible value is read into Lean; the inverse of `ToPyLit`. -/
class OfPyLit (α : Type) where
  ofLit : PyLit → Except String α

export OfPyLit (ofLit)

private def wrongShape {α : Type} (what : String) (l : PyLit) : Except String α :=
  throw s!"expected {what}, got {(PyLit.toJson l).compress}"

instance : OfPyLit Int where
  ofLit
    | .int n => pure n
    -- Python's bool is an int, and `True + 1 == 2`.
    | .bool b => pure (if b then 1 else 0)
    | l => wrongShape "an int" l

instance : OfPyLit Nat where
  ofLit
    | .int n => if n ≥ 0 then pure n.toNat else throw s!"expected a non-negative int, got {n}"
    | l => wrongShape "a non-negative int" l

instance : OfPyLit Bool where
  ofLit
    | .bool b => pure b
    | l => wrongShape "a bool" l

instance : OfPyLit Unit where
  ofLit _ := pure ()

instance : OfPyLit String where
  ofLit
    | .str s => pure s
    | l => wrongShape "a str" l

instance : OfPyLit Float where
  ofLit
    | .float k e => pure (floatOfDyadic (k, e))
    | .double b => pure (Float.ofBits b)
    | .int n => pure (Float.ofInt n)
    | .rat n d => pure (Float.ofInt n / Float.ofNat d)
    | l => wrongShape "a float" l

instance : OfPyLit Rat where
  ofLit
    | .int n => pure (n : Rat)
    | .rat n d => pure (mkRat n d)
    | .float k e => pure (mkRat k (2 ^ e))
    | l => wrongShape "a number" l

instance [OfPyLit α] : OfPyLit (List α) where
  ofLit
    | .list xs | .tuple xs | .set xs => xs.mapM ofLit
    | l => wrongShape "a list" l

instance [OfPyLit α] : OfPyLit (Array α) where
  ofLit
    | .list xs | .tuple xs | .set xs => return (← xs.mapM ofLit).toArray
    | l => wrongShape "a list" l

instance [OfPyLit α] : OfPyLit (Option α) where
  ofLit
    | .none => pure Option.none
    | l => some <$> ofLit l

/-- `ToPyLit (α × β)` flattens a right-nested pair into one `.tuple`, so this re-nests it. -/
instance [OfPyLit α] [OfPyLit β] : OfPyLit (α × β) where
  ofLit
    | .tuple (x :: rest) => do
        let a ← ofLit x
        let b ← match rest with
          | [y] => ofLit y
          | ys => ofLit (.tuple ys)
        pure (a, b)
    | l => wrongShape "a tuple" l

instance [OfPyLit α] [BEq α] [Hashable α] : OfPyLit (PySet α) where
  ofLit
    | .set xs | .list xs => return pySetFromList (← xs.mapM ofLit)
    | l => wrongShape "a set" l

instance [OfPyLit κ] [OfPyLit ν] [BEq κ] [Hashable κ] : OfPyLit (Std.HashMap κ ν) where
  ofLit
    | .dict kvs => do
        return Std.HashMap.ofList (← kvs.mapM fun (k, v) => return ((← ofLit k), (← ofLit v)))
    | l => wrongShape "a dict" l

/-- `PyAny.float` holds a `Rat`, so an inexact `double` has no faithful boxing. -/
partial def pyAnyOfLit : PyLit → Except String PyAny
  | .int n => pure (.int n)
  | .bool b => pure (.bool b)
  | .str s => pure (.str s)
  | .none => pure .none
  | .float k e => pure (.float (mkRat k (2 ^ e)))
  | .rat n d => pure (.float (mkRat n d))
  | .list xs => return .list (← xs.mapM pyAnyOfLit)
  | .tuple xs => return .tuple (← xs.mapM pyAnyOfLit)
  | .set xs => return .set (← xs.mapM pyAnyOfLit)
  | .dict kvs => return .dict (← kvs.mapM fun (k, v) => return ((← pyAnyOfLit k), (← pyAnyOfLit v)))
  | .obj cls fs => return .obj cls (← fs.mapM fun (n, v) => return (n, ← pyAnyOfLit v))
  | l => wrongShape "a Python value" l

instance : OfPyLit PyAny := ⟨pyAnyOfLit⟩

end PastaLean.FFI
