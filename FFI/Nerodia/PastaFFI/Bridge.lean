import Nerodia
import PastaLean

/-!
# Crossing the boundary

Nerodia marshals a fixed set of Lean types. A translated PastaLean program uses a few more, and
reports failure in two ways Nerodia knows nothing about: a `PyExcept` result, and a `pyPanic`
recorded in `pyErrorLog`. This module supplies the missing instances and turns both failures into
the Python exception the original program would have raised.
-/

open Nerodia Nerodia.Internal

namespace PastaFFI

/-! ## Raising a Python exception by class name -/

/-- Raises `kind` from `builtins` — `IndexError`, `KeyError`, `StopIteration`, whatever the
translated program named. A class `builtins` does not have becomes a `RuntimeError` carrying the
original name, so no error is silently dropped. -/
def raiseKind (kind : String) (msg : String) : PyIO α := do
  let text := if msg.isEmpty then kind else s!"{kind}: {msg}"
  let some builtins ← (Nerodia.import "builtins").toM? | raisePyRuntimeError text
  let some cls ← (builtins.getAttrByString kind).toM? | raisePyRuntimeError text
  let some m ← (mkPyStr msg).toM? | raisePyRuntimeError text
  let some exc ← (cls.call1 m.toPyObject).toM? | raisePyRuntimeError text
  if h : exc ⦂ baseException then
    PyIO.raise (exc.attachType h)
  else
    raisePyRuntimeError text

/-! ## Forcing a value so a `pyPanic` inside it has run -/

initialize forceSink : IO.Ref Nat ← IO.mkRef 0

/-- Consumes `n`, so evaluating it cannot be dropped as dead code. -/
@[inline] def sink (n : Nat) : BaseIO Unit := forceSink.set n

/-- Evaluates a value deeply. A compiled `pyPanic` returns `default` and records its error kind as
a side effect of *evaluation*, so the kind only appears once the value is forced; Nerodia forces it
after the exported function has returned, which is too late to raise from. -/
class Force (α : Type) where
  force : α → BaseIO Unit

export Force (force)

instance : Force Int := ⟨fun x => sink x.natAbs⟩
instance : Force Nat := ⟨fun x => sink x⟩
instance : Force Bool := ⟨fun x => sink (cond x 1 0)⟩
instance : Force String := ⟨fun x => sink x.length⟩
instance : Force Unit := ⟨fun _ => pure ()⟩
instance : Force Float := ⟨fun x => sink (cond (x == x) 1 0)⟩
instance : Force ByteArray := ⟨fun x => sink x.size⟩
instance [Force α] : Force (List α) := ⟨fun xs => xs.forM force⟩
instance [Force α] : Force (Array α) := ⟨fun xs => xs.forM force⟩
instance [Force α] : Force (Option α) := ⟨fun x => match x with | none => pure () | some a => force a⟩
instance [Force α] [Force β] : Force (α × β) := ⟨fun p => do force p.1; force p.2⟩
instance [BEq α] [Hashable α] [Force α] [Force β] : Force (Std.HashMap α β) :=
  ⟨fun m => m.toList.forM fun (k, v) => do force k; force v⟩

/-! ## The extra marshalling instances -/

instance [MkCPyResult α T] [MkCPyResult β U] : MkCPyResult (α × β) tuple where
  mkCPyResult p := PyIO.toCPyIO do
    let a ← mkCPyResult p.1
    let b ← mkCPyResult p.2
    mkPyTuple #[a, b]

instance [OfPyArg α T] [OfPyArg β U] [BEq α] [Hashable α] : OfPyArg (Std.HashMap α β) dict where
  ofPyArg what arg := do
    if h : arg ⦂ dict then
      let d := arg.attachType h
      let keys ← (← d.getKeys).getArray
      let mut out : Std.HashMap α β := {}
      for k in keys do
        let some v ← d.getDictItem? k | continue
        out := out.insert (← OfPyArg.ofPyArg what k) (← OfPyArg.ofPyArg what v)
      return out
    else
      raisePyTypeError s!"{what} must be a dict"

instance [MkCPyResult α T] [MkCPyResult β U] [BEq α] [Hashable α] :
    MkCPyResult (Std.HashMap α β) dict where
  mkCPyResult m := PyIO.toCPyIO do
    let d ← PyDict.new
    for (k, v) in m.toList do
      (d.setDictItem (← mkCPyResult k) (← mkCPyResult v)).toPyIO
    return d

end PastaFFI
