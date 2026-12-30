import PastaFFI.Wrap

/-!
# Publishing a translated module to Python

`#export_rn Some.Namespace` enumerates the runnable (`'rn`) declarations under that namespace,
synthesises a `PyFunction` instance for each, and registers the survivors in a process-wide table.
A declaration whose type has no instance — a polymorphic library definition, a function over a type
with no `OfPyLit` — is skipped rather than reported, because a generated module routinely contains
declarations that were never meant to cross.

`pasta_call` and `pasta_names` are the two C symbols the Python side binds. Everything else about a
user's module is discovered, so adding a function to the Python source changes no Lean by hand.
-/

open Lean PastaLean.Refute

namespace PastaLean.FFI

/-- One declaration as Python sees it. `name` is the Python-facing name, `qualified` the full Lean
path with `'rn` removed; both resolve, which is how a short-name collision stays callable. -/
structure Export where
  name : String
  qualified : String
  arity : Nat
  doc : String
  call : PyCall

initialize exportTable : IO.Ref (Array Export) ← IO.mkRef #[]

/-- Adds declarations to the table, in order. A short name already taken stays with its first
claimant; the newcomer is still reachable under `qualified`. -/
def registerExports (es : Array Export) : IO Unit :=
  exportTable.modify fun cur =>
    es.foldl (init := cur) fun acc e =>
      acc.push (if acc.any (·.name == e.name) then { e with name := e.qualified } else e)

private def envelope (ok : Bool) (key : String) (v : Json) : String :=
  (Json.mkObj [("ok", ok), (key, v)]).compress

@[export pasta_call]
def callExport (fn : String) (argsJson : String) : IO String := do
  let entries ← exportTable.get
  let some e := entries.find? (fun e => e.name == fn || e.qualified == fn)
    | return envelope false "error" s!"no exported function named '{fn}'"
  match Json.parse argsJson >>= fun j => fromJson? (α := Array PyLit) j with
  | .error err => return envelope false "error" s!"could not read arguments: {err}"
  | .ok args => runCall (e.call args.toList)

@[export pasta_names]
def namesExport : IO String := do
  let entries ← exportTable.get
  return (Json.arr (entries.map fun e => Json.mkObj
    [("name", e.name), ("qualified", e.qualified),
     ("arity", toJson e.arity), ("doc", e.doc)])).compress

open Elab Command Meta in
/-- The registration entry for one declaration, or none when its type cannot cross. -/
private def entryFor (n : Name) : CommandElabM (Option (TSyntax `term)) := do
  let env ← getEnv
  let ok ← liftTermElabM do
    let info ← getConstInfo n
    if !info.levelParams.isEmpty then return false
    try return (← synthInstance? (← mkAppM ``PyFunction #[info.type])).isSome
    catch _ => return false
  if !ok then return none
  let base := n.getString!
  -- `'rn` marks the runnable twin; `'usr` is the driver's rename of a Python name that shadows a
  -- Lean global (`insert`, `max`, …). Neither belongs in the Python-facing name.
  let unRn := if base.endsWith "'rn" then (base.dropEnd 3).toString else base
  let short := if unRn.endsWith "'usr" then (unRn.dropEnd 4).toString else unRn
  let doc := (← liftTermElabM (findDocString? env n)).getD ""
  let c := mkCIdent n
  -- A declaration in no namespace has nothing to fall back on, so it carries Lean's own spelling
  -- for the root; without it a collision would register two entries under one name.
  let pre := n.getPrefix
  let qualified := if pre.isAnonymous then "_root_." ++ short
                   else (pre ++ Name.mkSimple short).toString
  return some (← `(Export.mk $(quote short) $(quote qualified)
                     (arityOf $c) $(quote doc) (wrap $c)))

open Elab Command in
private def registerAll (entries : Array (TSyntax `term)) : CommandElabM Unit := do
  elabCommand (← `(initialize registerExports #[$entries,*]))

/-- Publishes the runnable (`'rn`) declarations under the given namespaces: what a PastaLean
program's translation produces. A declaration whose type cannot cross is skipped silently, because
a generated module routinely holds declarations never meant to cross. -/
syntax (name := exportRnCmd) "#export_rn " ident+ : command

open Elab Command Meta in
@[command_elab exportRnCmd]
def elabExportRn : CommandElab := fun stx => do
  let prefixes := stx[1].getArgs.map (·.getId)
  let names := (← getEnv).constants.fold (init := #[]) fun acc n _ =>
    if n.isInternal || !n.getString!.endsWith "'rn" then acc
    else if prefixes.any fun p => p == n || p.isPrefixOf n then acc.push n else acc
  let mut entries := #[]
  for n in names.qsort (·.toString < ·.toString) do
    match ← entryFor n with
    | some e => entries := entries.push e
    | none => pure ()
  if entries.isEmpty then
    logWarning s!"#export_rn: nothing exportable under {prefixes}"
  else
    registerAll entries

/-- Publishes the declarations named, whatever they are called. Nothing about this is specific to
PastaLean: any Lean definition works, as long as every argument type has an `OfPyLit` instance and
the result has a `ToPyLit` one. A name whose type cannot cross is an error here, unlike the sweep,
because naming a declaration says you meant it. -/
syntax (name := exportLeanCmd) "#export_lean " ident+ : command

open Elab Command Meta in
@[command_elab exportLeanCmd]
def elabExportLean : CommandElab := fun stx => do
  let mut entries := #[]
  for i in stx[1].getArgs do
    let n ← liftCoreM <| realizeGlobalConstNoOverload i
    match ← entryFor n with
    | some e => entries := entries.push e
    | none =>
      let ty ← liftTermElabM do ppExpr (← getConstInfo n).type
      throwErrorAt i "#export_lean: {n} cannot cross the Python boundary.\n        Its type is {ty}; every argument needs an `OfPyLit` instance and the result a `ToPyLit` one."
  registerAll entries

end PastaLean.FFI
