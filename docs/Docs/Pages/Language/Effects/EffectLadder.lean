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

namespace Docs.Pages.Language.Effects.EffectLadder

#doc (Manual) "The effect ladder" =>
%%%
tag := "effects-effect-ladder"
%%%

Each function is lowered to the least powerful shape that can express it: a pure term, then an
`Id.run do` block, then an exception monad, then `IO`.

# Example

```python
def doubled(value: int) -> int:
    return value * 2


def total(values: list[int]) -> int:
    running = 0
    for value in values:
        running = running + doubled(value)
    return running


def checked_total(values: list[int]) -> int:
    if len(values) == 0:
        raise ValueError("no values")
    return total(values)


if __name__ == "__main__":
    print(checked_total([1, 2, 3]))
```

```leanRaw
def doubled := fun (value : Int) ↦ value *ₚ (2 : Int)

def total := fun (values : List Int) ↦
  Id.run
    (do
      let mut running : Int := (0 : Int)
      for value in (PastaLean.pyIter values) do
        running := running +ₚ doubled value
      return running)

def checked_total : List Int → PastaLean.ProofMode.PyProofM Int := fun (values : List Int) ↦ do
  if h_1 : PastaLean.pyLen values = (0 : Int) then
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString "no values"))
  let p'_ret_1 := total values
  return p'_ret_1

-- inside `def main : IO Unit`, the body run against the initial `IOState`:
          let _ ←
            ((do
                  let p'_arg0 ← checked_total [(1 : Int), (2 : Int), (3 : Int)]
                  let __py_result ← PastaLean.ProofMode.pyPrintProof [pyPrintArg p'_arg0]
                  return __py_result) :
                PastaLean.ProofMode.PyProofM _)
```

`total` calls `doubled` with no binding arrow, because `doubled` is a term. `checked_total`
calls `total` the same way, since `Id.run` has already discharged the identity monad. The `print`
fragment must write `← checked_total ...`, because that function can throw.

Where the monad is written depends on how much of the signature is known.
`functionCommandWithEffectSignature?` in `PastaLean/PyGens/UseCases/FuncDef.lean` puts it in the
declaration's signature once every parameter carries an annotation and the return type resolves,
which is the `checked_total` form above. A function with an unannotated parameter keeps the plain
lambda shape, and the monad becomes a trailing type ascription on the `do` block, as in the
`print` fragment. Within the signature form, parameters with Python defaults become `optParam`
binders written after the name, while the rest become one arrow type `A → B → M R` whose
parameters a `fun` in the body binds.

# What happens

A function whose body is a single expression over its parameters becomes a bare Lean term, so a
theorem about it can be stated by writing its name.

A function that mutates a local variable or runs a loop becomes `Id.run do`. `Id` is the
identity monad, so such a body is still a pure value; the `do` notation only lets the generated
Lean keep the statement order and the rebinding that the Python had. The variable becomes
`let mut` and the loop becomes a Lean `for` over {name}`PastaLean.pyIter`.

A function that can raise, or that contains `try`, moves to an exception monad written into its
return type: `PastaLean.ProofMode.PyProofM α` on the provable twin, which is
`ExceptT PyException (StateM IOState)`, and `PastaLean.PyExcept α` on the runnable `'rn`
twin, which is `ExceptT PyException IO`. A third form, `PastaLean.PyExceptId α`, which is
`ExceptT PyException Id`, serves a `try` that does no IO when proof mode is off and the numeric
mode is exact; it is the exception rung with no state and no world underneath it. Calls to
such a function must be bound with `←`, which is how the effect propagates: a caller of a raising
function is in the monad whether or not it handles the exception.

`IO` belongs to the runnable twin. A function that prints or reads is emitted on the `'rn` side
as `IO α`, whether or not it is an entry point: `pyprint_basic'rn`, an ordinary helper that
prints and returns an integer, has type `IO Int`. Its provable counterpart stays `PyProofM Int`
and acts on a pure `IOState` instead (see [print and input](REL/language/effects/io/)). The
exception rung composes with this one on the runnable side, since `PyExcept` is already
`ExceptT PyException IO`: a function that both prints and raises is `PyExcept α` there and
`PyProofM α` on the provable side. The one place `IO` is unavoidable on both sides is the entry
point, `def main : IO Unit`, which reads standard input once, runs the provable body against the
initial state, and writes the collected output lines.

## How the rung is chosen

`annotate_exception_effects` and `annotate_io_effects` in `src/transpile/driver.py` stamp an
`effect_mode` field onto each `FunctionDef` and onto each call node in the JSON IR. Each pass
starts from the functions whose own body contains the effect directly, then closes that set under
the call graph: a function calling a member of the set joins it, repeated until a pass adds
nothing. The scan stops at a nested `def`, whose body belongs to the inner scope, so a `raise`
inside an inner function lifts the inner function alone.

The exception pass runs first and the IO pass skips every function it already marked `"except"`.
`PyExcept` is `ExceptT PyException IO` and `PyProofM` carries the `IOState`, so each of those
monads already covers reading and printing.

Library calls seed the same two sets. `Libraries.raisingLibraryMembers` makes `json.loads` an
exception seed, and `Libraries.ioEffectfulLibraries` makes every member of `random` an IO seed
because that module reads and advances a generator. Both lists live in `Libraries/Registry.lean`
and reach the driver over the backend's `libraryInfo` task, so each library declares its own
effects in one place.

Codegen reads the stamp back through `basicJsonUsesExceptionEffect` and `basicJsonUsesIOEffect`
in `PastaLean/PyGens/Calls/CallEffects.lean`. Their disjunction,
`basicJsonUsesMonadicEffect`, is what decides whether a subexpression has to be awaited. The
decision is per function and comes from these predicates alone, so a program mixes the rungs
freely and a pure helper called from an `IO` entry point stays pure.

# Why it is this way

Proof power decreases at every step up. A bare term can be attacked with `grind` or `ring` and
rewritten by `simp`. An `Id.run do` block is still a pure value, so it can be proved about
through the Hoare-triple machinery of `mvcgen`, at the cost of supplying a loop invariant. An
exception monad adds a failing branch that every statement about the function must now account
for. An `IO` action admits no statement at all. Climbing a rung that the code did not force
would discard provability for nothing.

The monad is written down rather than inferred because Lean resolves `do` notation against an
expected type. Inside a `do` block, `pure x`, `throw e` and a bare `x` are all polymorphic in
the monad, and without an ascription the elaborator has nothing to fix it with. That is why the
parameterised form ascribes the `do` block directly: the binder carries no return type for the
elaborator to read.

Effects spreading up the call chain is a property of the program rather than an artifact of the
translation. When a function can fail, so can everything that depends on it, and the type
records that. The `--redesign` pre-pass exists to push such effects toward the edges of a
program so that the provable interior stays as large as the logic permits.
