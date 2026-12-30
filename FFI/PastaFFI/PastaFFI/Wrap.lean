import PastaFFI.Marshal

/-!
# Calling a Lean declaration with Python arguments

A generated `'rn` declaration has an ordinary Lean type: `Int → Int`, `List Int → Int × List Int`,
`List Int → PyExcept Int`. The FFI boundary carries `PyLit`s, so each declaration has to be seen as
`List PyLit → BaseIO (Except String PyLit)`. `PyFunction` is that view, built by structural
recursion on the arrow type: `OfPyLit` reads each argument, `PyResult` writes the result.

A `pyPanic` is the reason the result is monadic even for a pure declaration. A compiled panic does
not stop the program; it returns `default` and records the error kind in `pyErrorLog`. Reading that
log around the call is the only way to tell a genuine `0` from an `IndexError`.
-/

open Lean PastaLean.Refute

namespace PastaLean.FFI

/-- How a declaration's result type is turned into a Python-visible value. -/
class PyResult (α : Type) where
  toResult : α → BaseIO (Except String PyLit)

instance (priority := low) [ToPyLit α] : PyResult α where
  toResult v := return .ok (ToPyLit.toLit v)

instance [ToPyLit α] : PyResult (IO α) where
  toResult act := do
    match ← act.toBaseIO with
    | .ok v => return .ok (ToPyLit.toLit v)
    | .error e => return .error (toString e)

/-- A raised Python exception is a result, not a failure: it crosses as `.exc` and the Python side
re-raises it. A failure is reserved for the boundary itself going wrong. -/
instance [ToPyLit α] : PyResult (ExceptT PyException IO α) where
  toResult act := do
    match ← act.run.toBaseIO with
    | .ok (.ok v) => return .ok (ToPyLit.toLit v)
    | .ok (.error e) => return .ok (.exc (toString e))
    | .error e => return .error (toString e)

instance [ToPyLit α] : PyResult (ExceptT PyException Id α) where
  toResult act := return match act.run with
    | .ok v => .ok (ToPyLit.toLit v)
    | .error e => .ok (.exc (toString e))

/-- How a declaration is applied to Python arguments. `arity` is how many it takes. -/
class PyFunction (α : Type) where
  arity : Nat
  /-- `apply f i args` supplies `args` from argument position `i` on. -/
  apply : α → Nat → List PyLit → BaseIO (Except String PyLit)

instance (priority := low) [PyResult α] : PyFunction α where
  arity := 0
  apply v i
    | [] => PyResult.toResult v
    | extra => return .error s!"expected {i} arguments, got {i + extra.length}"

instance (priority := high) [OfPyLit α] [PyFunction β] : PyFunction (α → β) where
  arity := PyFunction.arity β + 1
  apply f i
    | a :: rest =>
      match ofLit (α := α) a with
      | .ok v => PyFunction.apply (f v) (i + 1) rest
      | .error e => return .error s!"argument {i}: {e}"
    | [] => return .error s!"expected {i + PyFunction.arity β + 1} arguments, got {i}"

/-- Runs one call and renders its JSON envelope, `{"ok": true, "value": …}` or
`{"ok": false, "error": …}`. Lean evaluates strictly, so the result is fully built before the error
log is read back, and a `pyPanic` anywhere inside becomes the raised exception it stands for. -/
def runCall (k : BaseIO (Except String PyLit)) : BaseIO String := do
  let saved ← pyErrorLog.swap none
  let envelope ← do
    match ← k with
    | .ok l => pure (Json.mkObj [("ok", true), ("value", PyLit.toJson l)]).compress
    | .error e => pure (Json.mkObj [("ok", false), ("error", e)]).compress
  match ← pyErrorLog.swap saved with
  | some kind => return (Json.mkObj [("ok", true), ("value", PyLit.toJson (.exc kind))]).compress
  | none => return envelope

/-- The uniform shape every exported declaration is seen through. -/
abbrev PyCall := List PyLit → BaseIO (Except String PyLit)

/-- Views a declaration of any supported arity as a `PyCall`. This is the `wrapN` of the design:
one definition covers every arity, because `PyFunction` recurses on the arrow type. -/
def wrap {α : Type} [PyFunction α] (f : α) : PyCall := PyFunction.apply f 0

/-- How many arguments `f` takes, read off its type. Takes the value rather than the type so a
caller that has the declaration does not have to spell out its signature. -/
def arityOf {α : Type} [PyFunction α] (_ : α) : Nat := PyFunction.arity α

end PastaLean.FFI
