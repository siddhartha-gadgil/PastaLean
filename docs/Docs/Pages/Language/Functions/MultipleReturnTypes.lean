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

namespace Docs.Pages.Language.Functions.MultipleReturnTypes

#doc (Manual) "Multiple return types" =>
%%%
tag := "functions-multiple-return-types"
%%%

A function whose branches return values of different Python types is given the result type
`PyAny`, and each branch is boxed into that tagged union.

# Example

```python
def lookup(entries: list[int], index: int):
    if index < len(entries):
        return entries[index]
    return "missing"
```

```lean
def lookup := fun (entries : List Int) ↦ fun (index : Int) ↦
  (show PastaLean.PyAny from if index < PastaLean.pyLen entries then entries⦋index⦌ else "missing")

attribute [simp] lookup
```

# What happens

A Lean definition has one result type, and a Python function may return an integer on one path
and a string on another. The result type is the join of the types of the individual `return`
expressions, taken in the lattice `TypeInfer/PyType.lean` defines. The join reaches
{lean}`PastaLean.PyAny` only for a genuine conflict; several disagreements have a narrower upper
bound, listed below. Where the join is `PyAny`, `TypeInfer/Solve/Stamp.lean` marks the
`FunctionDef` with `_box_return`, and `PastaLean/PyGens/UseCases/FuncDef.lean` reads that stamp to
ascribe the codomain and coerce each branch into the union. The page on
[PyAny](REL/language/types/pyany/) describes the boxing and the dispatch on tags.

## The join lattice

`PyType.join` is the least upper bound on a lattice whose bottom is `unknown` and whose top is
`any`. The rungs below the top are:

```text
bool ⊔ int            = int          (Python's bool is a subclass of int)
int ⊔ float           = float
None ⊔ T              = Optional[T]
Optional[T] ⊔ None    = Optional[T]
Optional[any]         = any          (a nullable dynamic value is a dynamic value)
list[A] ⊔ list[B]     = list[A ⊔ B]  (likewise set, dict, and same-length tuple)
tuple of unequal length = any
```

A function returning an `int` on one path and `None` on another therefore comes out `Option Int`,
and one whose branches both reduce to `int` stays `Int`:

```python
def first_even(values: list[int]):
    for value in values:
        if value % 2 == 0:
            return value
    return None


def pick(flag: bool, values: list[int]):
    if flag:
        return values[0]
    return len(values)
```

```lean
def first_even := fun (values : List Int) ↦
  (show Option Int from
    Id.run
      (do
        for value in (PastaLean.pyIter values) do
          if h_1 : value %ₚ (2 : Int) = (0 : Int) then
            return value
        return Option.none))

attribute [simp, taste_ingr] first_even

def pick := fun (flag : Bool) ↦ fun (values : List Int) ↦
  if PastaLean.pyTruthy flag then values⦋(0 : Int)⦌ else PastaLean.pyLen values
```

Note that the `Optional[any] = any` absorption is what makes the join associative: without it,
joining `None`, `int` and `str` would give `Optional[Any]` in one order and `Any` in another, and
the inference fixpoint would depend on the order in which the returns were visited.

## What a widened function loses

A definition stamped `_box_return` receives `attribute [simp]` alone; an unwidened one receives
`attribute [simp, taste_ingr]`, as the two blocks on this page show. The `taste_ingr` set is the
one `taste?` unfolds with `simp only`, so an assertion about a widened function is left for the
proof to unfold explicitly.

Threading a mutated parameter clears the stamp. A function that hands a parameter back returns a
tuple, and a `PyAny` codomain would reject it, so
`PastaLean/PyGens/Transform/ClosureConvert.lean` sets `_box_return` to false when it rewrites such
a function.

# Why it is this way

The alternative to one union fixed in advance is a sum type synthesised per function: `lookup`
would return `Int ⊕ String`, and every caller would pattern-match. That reflects the Python more
precisely, and it does not compose. A caller might store the result in a list beside values from
a function whose sum has different summands, and the element type of that list would then be a
sum of sums computed across the whole program. Each new function returning two types changes the
types of everything downstream of it, so inference over such types is fragile, and the resulting
Lean no longer resembles the source.

With a single union every widened value has the same type. Containers, parameters and returns
compose without further analysis, and the runtime needs one set of operator instances rather
than one per synthesised sum. The price is that type information is lost at the boundary, which
is why inference narrows wherever it can: a program that returns a consistent type never pays
for `PyAny` at all.
