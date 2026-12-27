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

namespace Docs.Pages.Language.Functions.Lambdas

#doc (Manual) "Lambdas" =>
%%%
tag := "functions-lambdas"
%%%

A `lambda` becomes a Lean `fun`, usually with its parameters left unannotated so the elaborator
infers them from the position the function is used in.

# Example

```python
def apply_twice(transform, value: int) -> int:
    return transform(transform(value))


increment = lambda value: value + 1

print(apply_twice(increment, 5))
print(sorted(["pear", "fig", "banana"], key=lambda word: len(word)))
```

```leanRaw
def apply_twice := fun transform ↦ fun (value : Int) ↦ transform (transform value)

attribute [simp, taste_ingr] apply_twice

def increment := fun value ↦ value +ₚ (1 : Int)

def pyStmt_462089 : IO Unit := do
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (apply_twice increment (5 : Int))]
  pure ()

def pyStmt_361891 : IO Unit := do
  let _ ←
    PastaLean.ProofMode.pyPrintProof
        [pyPrintArg (PastaLean.pySortBy (fun word ↦ PastaLean.pyLen word) false ["pear", "fig", "banana"])]
  pure ()
```

# What happens

Python's `lambda` is an expression denoting a function, and Lean's `fun` is the same thing, so
the lowering is direct. A lambda bound to a name becomes a definition whose body is a `fun`; a
lambda passed as an argument becomes a `fun` in argument position. Parameters are emitted
without type ascriptions in both cases, because a lambda is nearly always written where its type
is already determined — by the function receiving it, or by the way the bound name is later
applied — and Lean's elaborator recovers it from there. Writing the type out would mean
committing inference to an answer before the use site is seen.

The same reticence applies to a parameter that is itself a function. In `apply_twice`,
`transform` is annotated in neither the Python nor the Lean; it is applied to an `Int` and its
result applied again, so the elaborator settles its type when `apply_twice increment` is
elaborated. Such a parameter is left to inference rather than widened to `PyAny`, since `PyAny`
has no application.

A lambda that reads a variable from its enclosing function is a closure, and is lifted in the
same way an inner `def` would be. A lambda passed to a builtin that expects one — the `key` of
`sorted`, the first argument of `map` or `filter` — is passed straight through to the runtime
function that implements the builtin. `sorted(..., key=f)` becomes
{name}`PastaLean.pySortBy` applied to `f`, a boolean carrying `reverse`, and the sequence.

Lambdas are emitted without the `simp` and `taste_ingr` tags that a `def` receives. Nothing is
asserted about an anonymous function on its own; the claims a proof makes are about the function
that consumes it.

## Parameter shapes

`PastaLean/PyGens/UseCases/LambdaExpr.lean` chooses the binder shape from what the body does with
the parameters:

* No parameters at all gives `fun () ↦ body`. A Python `lambda: 7` bound to a name is still
  called with parentheses, and the `Unit` binder keeps that call site an application.
* A single parameter the body never mentions is typed `Unit` for the same reason, so the lambda
  is still a function.
* A parameter used only through `p[0]` and `p[1]` is typed as a product and the subscripts become
  `Prod.fst` and `Prod.snd`. There is no `PyGetItem` instance for `_ × _`, and keeping the
  concrete product type is what stops an expression such as `-p[1]` getting stuck on `Neg β`.
  TypeInfer marks the lambda `_pair_param` where it can give the product a concrete type;
  otherwise the generator emits the lambda polymorphic in the two components.
* Every parameter carrying a default, as in `lambda i=i: i * i`, is Python's early-binding capture
  idiom. Such a lambda is called with no arguments, so it lowers to a zero-argument thunk whose
  body binds each parameter to its default with a `let`, which captures the default at creation
  time and keeps a list of such closures homogeneous at `Unit → _`.

```python
def thunk_for(i: int):
    return lambda i=i: i * i


def by_second(pairs: list[tuple[int, int]]) -> list[tuple[int, int]]:
    return sorted(pairs, key=lambda p: p[1])
```

```lean
def thunk_for := fun (i : Int) ↦ fun () ↦
  let i := i
  i *ₚ i

def by_second := fun (pairs : List (Int × Int)) ↦ PastaLean.pySortBy (fun (p : Int × Int) ↦ Prod.snd p) false pairs
```

# Why it is this way

Leaving lambda parameters unannotated is a deliberate transfer of work to Lean's elaborator, and
it buys generality. A lambda whose parameter was fixed to `Int` at generation time would be
usable at `Int` and nowhere else; left open, `increment` elaborates at whatever type the call
site demands, and the same emitted definition serves a caller passing an integer and a caller
passing a boxed `PyAny` that coerces. Inference inside Lean sees the whole elaboration problem
at once, where the Python-side analysis sees one expression.

Little else needs deciding, because `lambda` and `fun` already agree. Python separates a
`lambda`, restricted to a single expression, from a `def`, which may contain statements; Lean
draws no such line, since a `fun` body is an arbitrary term and a statement-shaped body becomes
a `do` block inside one. The restriction belongs to Python's syntax, not to its meaning, and it
disappears in translation.

Routing a `key` lambda into `pySortBy` rather than into a Lean sort with a comparison derived
from it keeps Python's definition of the operation in the runtime, where it can be stated and
proved about once, instead of regenerating an equivalent at each call site.
