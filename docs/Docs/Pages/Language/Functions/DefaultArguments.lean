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

namespace Docs.Pages.Language.Functions.DefaultArguments

#doc (Manual) "Default arguments" =>
%%%
tag := "functions-default-arguments"
%%%

A parameter with a default becomes a Lean optional parameter, written `(name : T := value)`, so
calls that omit it elaborate to the same definition.

# Example

```python
def greet(name: str, greeting: str = "Hello") -> str:
    return greeting + ", " + name


def shift(value: int, by: int = 1) -> int:
    return value + by


print(greet("Ada"))
print(greet("Ada", "Hi"))
print(shift(10))
```

```leanRaw
def greet (name : String) (greeting : String := "Hello") :=
  greeting +ₚ ", " +ₚ name

attribute [simp, taste_ingr] greet

def shift (value : Int) («by» : Int := (1 : Int)) :=
  value +ₚ «by»

def pyStmt_715709 : IO Unit := do
  let _ ← PastaLean.ProofMode.pyPrintProof [pyPrintArg (greet "Ada")]
  pure ()
```

Note the call in `pyStmt_715709`: `greet "Ada"` supplies one argument, and Lean inserts the
default for the second.

# What happens

A Lean binder written `(greeting : String := "Hello")` may be left out at the call site, and the
elaborator fills in the stored expression. Python's defaults map onto this directly: the default
expression is emitted as a Lean term of the parameter's inferred type and attached to the binder.

A defaulted function is emitted in binder form rather than the nested `fun` form used elsewhere,
because an optional parameter can only be declared on a binder of a `def`. Functions without
defaults keep the `fun` form described under [functions and
parameters](REL/language/functions/functions/).

## How the binders are built

`functionParamBinders?`, in `PastaLean/PyGens/UseCases/FuncDef.lean`, produces the binder list.
Python's `args.defaults` aligns to the trailing parameters, so the first defaulted position is
the parameter count minus the default count, and every parameter from there on carries a `:=`.
Each binder is given the parameter's inferred type, or `_` where inference supplied none, which
leaves the elaborator to recover it from the body and the call sites. The binder list is returned
only when the function has at least one default; otherwise the generator keeps the lambda form
and the whole signature is an arrow type.

Parameter names are passed through to Lean verbatim, and Lean has keywords Python does not. A
parameter called `by` produces an identifier whose name is `by`, which Lean's pretty-printer
prints inside French quotation marks, as `«by»`. The guillemets are Lean's spelling for an
arbitrary identifier; the parameter is used as `«by»` throughout the body.

## Mutable defaults

The default expression is elaborated at the call site, each time the parameter is omitted, since
that is what a Lean optional argument does. Python evaluates a default once, when the `def`
executes, and shares the resulting object across calls. For an immutable default — a number, a
string, `None` — the two behaviours agree. For a mutable default such as `[]`, Python's shared
object is the mutable-default trap, and the translation does not reproduce it: each call that
omits the parameter gets a fresh empty list.

```python
def collect(value: int, bucket: list[int] = []) -> list[int]:
    return bucket + [value]
```

```lean
def collect (value : Int) (bucket : List Int := []) :=
  bucket +ₚ [value]
```

The `[]` in the binder is elaborated afresh at every call that omits `bucket`, so nothing is
shared between calls. A program that appends to such a default and relies on seeing the earlier
appends behaves differently under translation.

# Why it is this way

Reusing Lean's optional parameters rather than desugaring defaults by hand keeps the call sites
readable and keeps the arity honest. The alternative is to emit one definition per admissible
argument count, or to emit a wrapper that forwards to a fully applied worker. Both multiply the
number of constants a proof must reason about, and both break the property that the Lean
definition looks like the Python it came from. With optional binders there is a single constant,
and a theorem proved about `greet` covers the one-argument and two-argument call alike.

The divergence on mutable defaults is a real difference in semantics rather than an oversight.
Carrying Python's behaviour over would require the default to be a reference cell allocated once
at definition time and shared, which is precisely the mutable state the provable twin is
designed not to contain. Since a shared mutable default is a bug in nearly every Python program
that has one, the per-call reading is taken, and a program that depends on the sharing will not
behave the same way.

Lean reserves words Python does not, so any scheme that passes parameter names through must
handle the overlap. Escaping with guillemets preserves the original spelling and keeps the
generated code traceable back to the source, where renaming to `by_` would not.
