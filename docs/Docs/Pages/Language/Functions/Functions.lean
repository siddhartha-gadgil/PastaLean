import VersoManual
import PastaLean
import Libraries
import Docs.Shared

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PastaLean
open Site
open Std.Do

set_option linter.unusedVariables false
set_option verso.code.warnLineLength 500
-- The namespace has to match the module name for `{include}` to resolve the doc object,
-- and this module is Functions/Functions.lean.
set_option linter.dupNamespace false

namespace Docs.Pages.Language.Functions.Functions

#doc (Manual) "Functions and parameters" =>
%%%
tag := "functions-functions"
%%%

A Python `def` becomes a Lean `def` whose parameters are curried and whose types come from
inference, and it is emitted twice: once for proving and once for running.

# Example

```python
def area(width: int, height: int) -> int:
    return width * height


def describe(label: str, size: int) -> str:
    return label + ": " + str(size)


print(area(3, 4))
print(describe("room", area(3, 4)))
```

```leanRaw
def area := fun (width : Int) ↦ fun (height : Int) ↦ width *ₚ height

attribute [simp, taste_ingr] area

def area'rn := fun (width : Int) ↦ fun (height : Int) ↦ width *ₚ height

def describe := fun (label : String) ↦ fun (size : Int) ↦ label +ₚ ": " +ₚ PastaLean.pyStr size

attribute [simp, taste_ingr] describe

def pyStmt_57771 : IO Unit := do
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (area (3 : Int) (4 : Int))]
  pure ()
```

# What happens

Each top-level `def` produces a Lean definition bound to a nested `fun`, which is how Lean writes
every multi-argument definition: a function of two parameters returns a function of one. A call
site therefore applies the arguments one after another, and partial application is available for
free even though Python has no syntax for it. The generator is
`PastaLean/PyGens/UseCases/FuncDef.lean`, which also owns `Module` and the body-threading that
turns a statement list into a `do` block.

Parameter types are stamped on by `TypeInfer` before code generation. An annotation in the
Python source is used when present, and otherwise the type is recovered from the body and from
the call sites. A parameter whose type cannot be pinned down becomes `PyAny`, the tagged union
that models a Python object of unknown shape. Arithmetic uses the Python operators of the
runtime — `*ₚ` rather than `*` — so that mixed numeric operands and string concatenation behave
as they do in CPython rather than as Lean's own `HMul` would.

Every function is emitted as a pair of definitions, called twins. The bare name is the provable
twin, a pure Lean definition that proofs are stated about. The name suffixed with `'rn` is the
runnable twin, which carries any performance or effect machinery the provable form must not. For
a function with no such machinery the twins are textually identical.

A Lean module has no top-level execution and no top-level mutation, so a statement written at
module level in Python cannot stay a statement. Each one becomes a small definition of its own,
typed `IO Unit` and named `pyStmt_` followed by a digit string. Printing is routed through
{name}`PastaLean.ProofMode.pyPrintProof`, which records the printed value for the proof-side
tooling as well as emitting it.

## Which attribute the provable twin receives

The attribute line is emitted only in exact numeric mode and only for a non-recursive definition,
since Lean rejects `@[simp]` on a `partial def`, which has no unfolding equation. Within that, the
tag is `[simp, taste_ingr]` when the body needs neither the exception nor the `IO` monad, contains
no `assert`, is computable, and does not widen its return to `PyAny`; otherwise it is `[simp]`
alone. The narrower `taste_ingr` set is what `taste?` unfolds with `simp only`, so it is kept to
simple arithmetic functions, and a `noncomputable` definition whose `whnf` would stall the
simplifier stays out of it.

A leading underscore on a Python name carries no visibility in the generated Lean. The name is
kept verbatim, because `m._foo` is legal Python and a `private def` would put a converted
library's helpers out of reach of theorems in other modules.

## Names Lean already uses

A top-level `def` whose name collides with a Lean or Mathlib global is renamed with a `'usr`
suffix, and every reference to it in the module is renamed with it. The set is `max`, `min`,
`insert`, `id`, `pred` and `succ`, and the pass, `rename_reserved_shadows` in
`src/transpile/driver.py`, fires only when the module actually defines such a function:

```python
def max(values: list[int]) -> int:
    best = values[0]
    for value in values:
        if value > best:
            best = value
    return best
```

```lean
def max'usr := fun (values : List Int) ↦
  Id.run
    (do
      let mut best : Int := values⦋(0 : Int)⦌
      for value in (PastaLean.pyIter values) do
        if h_1 : value > best then
          best := value
      return best)

attribute [simp, taste_ingr] max'usr
```

Renaming stops at a scope that rebinds the name locally. A function whose own parameter or local
is called `max` keeps referring to that local, which matches Python resolving the name at call
time.

# Why it is this way

Lean's function space is built from single-argument arrows, and a definition written with several
binders is sugar for nested `fun`. Emitting the nested form directly keeps the generator's handling of partial application, closures and decorators
uniform: all of them produce or consume a function value, and in the curried world a function
value is what a partly applied name already is.

The twin split exists because the two audiences want different code. A proof wants a definition
that reduces, with no state monad, no hash map and no `partial` marker, since `partial` erases
the defining equation a proof would rewrite with. Execution wants memoisation, mutable
accumulators and real input and output. Rather than compromise, both are emitted from the same
inferred IR, so a divergence between them is a translation bug rather than drift between
hand-maintained variants.

Routing module-level statements into separate `IO Unit` definitions follows from Lean having no
top-level execution. A Lean module is a list of declarations; nothing runs when it is
elaborated. Naming each statement preserves source order while leaving every statement
independently referable, which matters when later passes thread top-level state from one
statement into the next.
