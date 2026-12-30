import PastaFFI.Bridge

/-!
# Publishing a translated program to Python

Nerodia's `@[py_module_fn]` cannot be applied to an imported declaration, so a translated program
cannot be exported where it is defined. `#py_export_rn` closes the gap: it sweeps the runnable
(`'rn`) declarations under a namespace and writes one attributed wrapper per declaration into the
file that carries `py_module`.

A declaration whose type cannot cross is skipped by the sweep and is an error when named
explicitly with `#py_export_lean`, because naming a declaration says you meant it.
-/

open Lean Nerodia Nerodia.Internal PastaLean

namespace PastaFFI

/-! ## Rewriting a declaration into an exportable function -/

/-- Restores the error log and raises whatever a `pyPanic` recorded while `v` was forced. -/
private def finish [Force α] (saved : Option String) (v : α) : PyIO α := do
  force v
  match ← pyErrorLog.swap saved with
  | some kind => raiseKind kind ""
  | none => return v

/-- Each adapter takes its result unevaluated. Lean is strict, so a `pyPanic` in an argument
position would otherwise fire — and record its kind — before the adapter had cleared the log;
`IO.lazyPure` moves that evaluation inside the boundary. -/
private abbrev Thunk' (α : Type) := Unit → α

/-- A pure result: force it inside the boundary, so a `pyPanic` becomes an exception. -/
def guardPanic [Force α] (x : Thunk' α) : PyIO α := do
  let saved ← pyErrorLog.swap none
  finish saved (← IO.lazyPure x)

/-- A raising result. A `PyException` becomes the Python exception of the same class; an `IO`
error below the `ExceptT` layer becomes a `RuntimeError`. -/
def ofPyExcept [Force α] (x : Thunk' (PyExcept α)) : PyIO α := do
  let saved ← pyErrorLog.swap none
  let act ← IO.lazyPure x
  match ← (act.run.toBaseIO : BaseIO _) with
  | .error e => raiseKind "RuntimeError" (toString e)
  | .ok (.error exc) => raiseKind exc.kind exc.msg
  | .ok (.ok v) => finish saved v

/-- A raising result that does no IO. -/
def ofPyExceptId [Force α] (x : Thunk' (PyExceptId α)) : PyIO α := do
  let saved ← pyErrorLog.swap none
  match (← IO.lazyPure x).run with
  | .error exc => raiseKind exc.kind exc.msg
  | .ok v => finish saved v

/-- An effectful result: `print`, `input`, anything the program does to the world. -/
def ofIO [Force α] (x : Thunk' (IO α)) : PyIO α := do
  let saved ← pyErrorLog.swap none
  let act ← IO.lazyPure x
  match ← (act.toBaseIO : BaseIO _) with
  | .error e => raiseKind "RuntimeError" (toString e)
  | .ok v => finish saved v

/-- `exportFn f` is `f` with its result in `PyIO`, which is what `@[py_module_fn]` wants. The
instance search is also the eligibility test: a declaration crosses exactly when this synthesises. -/
class PyExport (α : Type) (β : outParam Type) where
  exportFn : Thunk' α → β

/-- Rewrites `f` into the function Nerodia exports. -/
def exportFn [PyExport α β] (f : α) : β := PyExport.exportFn (fun _ => f)

instance (priority := high) [OfPyArg α T] [PyExport β γ] : PyExport (α → β) (α → γ) where
  exportFn f a := PyExport.exportFn (fun _ => f () a)

instance [Force α] [MkCPyResult α T] : PyExport (PyExcept α) (PyIO α) := ⟨ofPyExcept⟩
instance [Force α] [MkCPyResult α T] : PyExport (PyExceptId α) (PyIO α) := ⟨ofPyExceptId⟩
instance [Force α] [MkCPyResult α T] : PyExport (IO α) (PyIO α) := ⟨ofIO⟩

instance (priority := low) [Force α] [MkCPyResult α T] : PyExport α (PyIO α) := ⟨guardPanic⟩

/-! ## The commands -/

/-- Python names already published in this file. A short name taken twice keeps its first claimant;
the newcomer is published under its full Lean path with `_` for `.`, so both stay callable. -/
initialize takenNames : IO.Ref (Array String) ← IO.mkRef #[]

open Elab Command Meta in
/-- The wrapper command for one declaration, or none when its type cannot cross. -/
private def wrapperFor (n : Name) : CommandElabM (Option (TSyntax `command)) := do
  let crosses ← liftTermElabM do
    let info ← getConstInfo n
    if !info.levelParams.isEmpty then return false
    try
      let β ← mkFreshExprMVar (mkSort Level.one)
      return (← synthInstance? (← mkAppM ``PyExport #[info.type, β])).isSome
    catch _ => return false
  if !crosses then return none
  let base := n.getString!
  -- `'rn` marks the runnable twin; `'usr` is the driver's rename of a Python name that shadows a
  -- Lean global (`insert`, `max`, …). Neither belongs in the Python-facing name.
  let unRn := if base.endsWith "'rn" then (base.dropEnd 3).toString else base
  let short := if unRn.endsWith "'usr" then (unRn.dropEnd 4).toString else unRn
  -- Nerodia rejects a dotted Python name, so a disambiguated one joins the Lean path with `_`.
  let qualified := ((n.getPrefix ++ Name.mkSimple short).toString.replace "." "_")
  let taken ← takenNames.get
  let pyName := if taken.contains short then qualified else short
  if taken.contains pyName then return none
  if pyName != short then
    logWarning s!"'{short}' is already published, so {n} crosses as '{pyName}'"
  takenNames.modify (·.push pyName)
  let leanName := mkIdent (Name.mkSimple s!"pyexport_{taken.size}")
  let body := mkCIdent n
  let cmd ← `(@[py_module_fn $(quote pyName)] def $leanName := exportFn $body)
  -- Nerodia reads the declaration's docstring, so carrying it over gives the Python `__doc__`.
  match ← liftTermElabM (findDocString? (← getEnv) n) with
  | none => return some cmd
  | some doc =>
    let bodyStx := mkNode ``Lean.Parser.Command.commentBody
      #[mkAtom doc.trimAscii.copy, mkAtom "-/"]
    let docStx := mkNode ``Lean.Parser.Command.docComment #[mkAtom "/--", bodyStx]
    let mods := (cmd.raw.getArg 0).setArg 0 (mkNullNode #[docStx])
    return some ⟨cmd.raw.setArg 0 mods⟩

/-- Publishes the runnable (`'rn`) declarations under the given namespaces: what a PastaLean
program's translation produces. A declaration whose type cannot cross is skipped silently, because
a generated module routinely holds declarations never meant to cross. -/
syntax (name := pyExportRnCmd) "#py_export_rn " ident+ : command

open Elab Command in
@[command_elab pyExportRnCmd]
def elabPyExportRn : CommandElab := fun stx => do
  let prefixes := stx[1].getArgs.map (·.getId)
  let names := (← getEnv).constants.fold (init := #[]) fun acc n _ =>
    if n.isInternal || !n.getString!.endsWith "'rn" then acc
    else if prefixes.any fun p => p == n || p.isPrefixOf n then acc.push n else acc
  let mut any := false
  for n in names.qsort (·.toString < ·.toString) do
    if let some cmd ← wrapperFor n then
      elabCommand cmd
      any := true
  unless any do
    logWarning s!"#py_export_rn: nothing exportable under {prefixes}"

/-- Publishes the declarations named, whatever they are called. Nothing about this is specific to
PastaLean: any Lean definition works, as long as Nerodia can marshal every argument type and the
result. -/
syntax (name := pyExportLeanCmd) "#py_export_lean " ident+ : command

open Elab Command Meta in
@[command_elab pyExportLeanCmd]
def elabPyExportLean : CommandElab := fun stx => do
  for i in stx[1].getArgs do
    let n ← liftCoreM <| realizeGlobalConstNoOverload i
    match ← wrapperFor n with
    | some cmd => elabCommand cmd
    | none =>
      let ty ← liftTermElabM do ppExpr (← getConstInfo n).type
      throwErrorAt i "#py_export_lean: {n} cannot cross the Python boundary.\n        Its type is {ty}; Nerodia must be able to marshal every argument and the result."

end PastaFFI
