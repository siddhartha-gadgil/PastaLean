import PastaLean.PyGens.Transform.Desugar
import PastaLean.PyGens.Transform.GeneratorLower
import TypeInfer

open Lean

namespace PastaLean.PyIR

/-!
# A named-pass view of the Lean-side IR pipeline

The passes `py2lean`'s `inferTypes` task runs, given names so the IR can be observed at every
boundary (`pastalean ir`). This module is the single definition of the stage order; the backend
task calls into it rather than listing the stages again.
-/

/-- A coarse stage over the whole module. -/
structure Pass where
  name  : String
  descr : String
  run   : Json → Except String Json

/-- A desugaring step; these share one gensym counter, so they stay in `DesugarM`. -/
structure DesugarPass where
  name  : String
  descr : String
  run   : Array Json → DesugarM (Array Json)

/-- The one-line description of a desugar sub-pass, taken from its docstring in `Desugar.lean`. -/
private def desugarDescr : String → String
  | "fullSliceAssign" =>
      "`c[i][:] = V` (a full-slice assign whose container is not a plain `Name`) → `c[i] = V`."
  | "chainedAssign" =>
      "`a = b = expr` → evaluate `expr` once into a temporary, then assign it to each target in turn."
  | "independentTupleAssign" =>
      "SAFE SPLIT: flat `a, b = e1, e2` whose literal-tuple RHS references no target → `a = e1; b = e2`."
  | "forTargets" =>
      "`for i, (a, b) in xs:` → `for i, t in xs:` with `a, b = t` prepended to the body."
  | "infiniteIter" =>
      "`for x in <unbounded iterator>:` → `while True:` with `x` advanced at the TOP of the body."
  | "walrusAnd" =>
      "Unfold `if`/`while` whose test is an `and` containing a conditionally-evaluated walrus."
  | "walrus" =>
      "Hoist every walrus out of a statement list."
  | "mutatingComprehension" =>
      "Unfold a mutating comprehension in a statement's once-evaluated field into a preceding loop."
  | "shortCircuitMutator" =>
      "`if A and M:` / `if A or M:` with a value+mutate last operand → an explicit short-circuit."
  | "conditionalMutator" =>
      "Hoist ternary value+mutate calls out of each statement's hoistable field."
  | "mutatingCalls" =>
      "Hoist value-and-mutate calls out of the sub-expressions of a statement list."
  | _ => ""

/-- The eleven desugar sub-passes, in the order `desugarAst` runs them. -/
def desugarPasses : Array DesugarPass :=
  PastaLean.desugarRewrites.map fun (name, run) =>
    ({ name := name, descr := desugarDescr name, run := run } : DesugarPass)

/-- The coarse stages, in the order the `inferTypes` task runs them. Materialise generators (`yield`)
to list-builders AND run syntactic desugaring (chained assign, walrus, nested for-targets) BEFORE
inferring — otherwise inference sees the un-split `a = b = expr` (a multi-`targets` node it can't
learn per-target from) and later desugaring strips the stamps it would have produced. -/
def pipeline : Array Pass := #[
  { name  := "generators"
    descr := "Rewrite each generator `FunctionDef` into a list-building function."
    run   := PastaLean.lowerGenerators },
  { name  := "desugar"
    descr := "Run every desugaring over one translation request's AST."
    run   := PastaLean.desugarAst },
  { name  := "ssa"
    descr := "Apply SSA renaming to every function in a module (or a bare top-level body)."
    run   := fun j => .ok (TypeInfer.ssaModule j) },
  { name  := "infer"
    descr := "Co-evolve return and parameter types to a fixpoint, then stamp each top-level node."
    run   := fun j => .ok (TypeInfer.inferModule j) }]

/-- Every observable stage, flat and in order: the desugar stage contributes one `desugar.<sub>`
name per sub-pass followed by `desugar` itself, whose IR repeats the last sub-pass's. -/
def stageNames : Array String :=
  pipeline.foldl (init := (#[] : Array String)) fun acc p =>
    if p.name == "desugar" then
      (desugarPasses.foldl (init := acc) fun a d => a.push s!"desugar.{d.name}").push p.name
    else acc.push p.name

/-- Run the desugar sub-passes over `json`, recording the IR after each, stopping once `stop` names
one of them. One `DesugarM` for the whole list, exactly as `desugarAst` does, so the gensym counter
is shared. -/
private def desugarSteps (stop : Option String) (ast : Json) :
    DesugarM (Json × Array (String × Json)) := do
  let mut json := ast
  let mut acc : Array (String × Json) := #[]
  for p in desugarPasses do
    json := ← PastaLean.rewriteStatementLists p.run json
    let label := s!"desugar.{p.name}"
    acc := acc.push (label, json)
    if stop == some label then break
  return (json, acc)

private def runDesugarStage (stop : Option String) (ast : Json) :
    Except String (Json × Array (String × Json)) := do
  let (res, _) ← (desugarSteps stop (PastaLean.desugarPrologue ast)).run 0
  return res

/-- Run the pipeline over `ast`, stopping after stage `stop` (`none` runs everything), and return
the resulting IR together with the IR after every stage that ran. -/
def runPipeline (stop : Option String) (ast : Json) :
    Except String (Json × Array (String × Json)) := do
  if let some n := stop then
    unless stageNames.contains n do
      let valid := String.intercalate ", " stageNames.toList
      throw s!"unknown IR stage '{n}'; valid stages: {valid}"
  let stoppedInDesugar := match stop with
    | some n => n.startsWith "desugar."
    | none => false
  let mut json := ast
  let mut trace : Array (String × Json) := #[]
  for p in pipeline do
    if p.name == "desugar" then
      let (json', sub) ← runDesugarStage stop json
      json := json'
      trace := trace ++ sub
      if stoppedInDesugar then break
      trace := trace.push (p.name, json)
    else
      json := ← p.run json
      trace := trace.push (p.name, json)
    if stop == some p.name then break
  return (json, trace)

/-- The IR after stage `stage`; `none` runs the whole pipeline. -/
def runUpTo (stage : Option String) (ast : Json) : Except String Json :=
  (·.1) <$> runPipeline stage ast

/-- The IR after every stage, sub-passes included. -/
def runTraced (ast : Json) : Except String (Array (String × Json)) :=
  (·.2) <$> runPipeline none ast

end PastaLean.PyIR
