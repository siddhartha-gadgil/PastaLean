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

namespace Docs.Pages.Language.Data.Comprehensions

#doc (Manual) "Comprehensions" =>
%%%
tag := "data-comprehensions"
%%%

A comprehension becomes a pipeline of `pyIter`, `List.filter` and `List.map`, built eagerly,
with the container at the end deciding whether the result is a list, a dictionary or a set.

# Example

```python
def positives(values: list[int]) -> list[int]:
    return [value for value in values if value > 0]


def lengths(words: list[str]) -> dict[str, int]:
    return {word: len(word) for word in words}


def pairs(rows: list[int], cols: list[int]) -> list[int]:
    return [row * col for row in rows for col in cols]
```

```lean
def positives := fun (values : List Int) ↦
  List.filter (fun (value : Int) => value > (0 : Int)) (PastaLean.pyIter values)

def lengths := fun (words : List String) ↦
  Std.HashMap.ofList ((PastaLean.pyIter words).map fun (word : String) => (word, PastaLean.pyLen word))

def pairs := fun (rows : List Int) ↦ fun (cols : List Int) ↦
  (PastaLean.pyIter rows).flatMap fun (row : Int) => (PastaLean.pyIter cols).map fun (col : Int) => row *ₚ col
```

`positives` has no `map`, because its element expression is the loop variable itself and the
filtered list is already the answer. The explicit parameter type on each lambda comes from
elsewhere: type inference stamps the iterable's element type on the comprehension target, and
the generator ascribes the binder with it. The dot form is the fallback for the cases where
inference left the target unstamped and the body would otherwise choose the type itself.

# What happens

The iterable is first normalised by {name}`PastaLean.pyIter`, which the
{lean}`PastaLean.PyIterable` protocol defines to return a `List` of elements whatever the source
container was. A condition clause becomes `List.filter` applied to that list, and the element
expression becomes `List.map`. A comprehension with several `for` clauses nests: the outer
clause emits `List.flatMap` whose body is the pipeline for the inner one, which is the order
Python iterates them. `range(...)` is passed through without a `pyIter`, since it already lowers
to a `List Int`.

## The surrounding container

The container is applied last, and each kind has its own `@[pygen]` generator in
`PastaLean/PyGens/UseCases/ListComp.lean`. A dict comprehension maps to a list of key-value
pairs and hands it to `Std.HashMap.ofList`, so a repeated key keeps the later value as Python
does. A set comprehension hands the mapped list to {name}`PastaLean.pySetFromList`, which
deduplicates. A generator expression lowers exactly like a list comprehension, which is to say
eagerly; there is no lazy stream in the output, and a consumer such as `sum` receives the whole
list.

```python
def initials(words: list[str]) -> set[str]:
    return {word[0] for word in words}


def nonzero(counts: dict[str, int]) -> list[str]:
    return [word for word in counts if counts[word]]


def total(values: list[int]) -> int:
    return sum(value * value for value in values)
```

```lean
def initials := fun (words : List String) ↦
  PastaLean.pySetFromList ((PastaLean.pyIter words).map fun (word : String) => word⦋(0 : Int)⦌)

def nonzero := fun (counts : Std.HashMap String Int) ↦
  List.filter (fun (word : String) => PastaLean.pyTruthy counts⦋word⦌) (PastaLean.pyIter counts)

def total := fun (values : List Int) ↦
  PastaLean.pySum ((PastaLean.pyIter values).map fun (value : Int) => value *ₚ value)
```

`nonzero` shows what an `if` clause does with a non-boolean condition. Each clause is a
truthiness context, so a bare value is wrapped in {name}`PastaLean.pyTruthy` rather than compared
against zero, and iterating `counts` ranges over its keys through the `PyIterable` instance for
`Std.HashMap`.

## Targets that are tuples

A comprehension over `d.items()` binds a pair. The generator binds the lambda parameter as the
pair itself and projects each position, so a flat tuple target needs no intermediate `let`;
nested tuple targets recurse. The pair parameter is ascribed with the element type inference
stamped on the iterable, which is what keeps a body such as `c *ₚ v` over `sorted(cnt.items())`
from defaulting its operands to `Rat`.

## Why dot form, and when it is not used

The `map` and the `flatMap` are written in dot form, `(xs).map (fun x => …)`, rather than as
`List.map (fun x => …) xs`. The two mean the same thing and elaborate in different orders. In
the dot form the iterable elaborates first, so its element type is known before the lambda body
is seen; in the prefix form the body would elaborate against an unconstrained parameter, where
an operator's default instance — the rational default on `*ₚ` — would pin it to `Rat` before the
list had a say. The filter is emitted prefix, `List.filter p xs`, because a filter's lambda body
is the `if` clause: a test, with no numeric default instance waiting to fire in it.

## The cases that leave the pipeline

A comprehension whose element expression awaits an effect cannot sit in a `.map` lambda, since
`fun w => (← search w)` has nowhere to lift the arrow to. Those lower with `mapM` over
`do return <element>`, and the whole list is awaited at once. The same path serves a memoised
recursive call inside a `@cache` body, so a dynamic program written as
`max([… + dfs(j) for j in …])` still translates. A comprehension whose iterable is itself an IO
value, as in `[f(x) for x in input().split()]`, binds that value with an inline arrow in the
enclosing `do` block, so the pipeline runs over an ordinary list.

A comprehension whose element expression changes state has no functional form. The driver's
desugaring pass opens such a comprehension into a loop wherever it sits in a position that can
be evaluated once. Reaching codegen means no such position existed, and the generator rejects
the program rather than emitting something that would quietly reorder the effects.

# Why it is this way

A comprehension is the one Python construct that is already functional: it has no mutable
accumulator, no early exit and no statement in it. The pipeline is a direct transcription, so
the Lean is as short as the Python and the standard lemmas about `map`, `filter` and `length`
apply to it without an intervening loop invariant.

Eagerness is forced by the decision that iteration yields a `List`. A list is a finite inductive
value, which is what makes induction over a loop's elements available; a lazy stream would be
coinductive and every proof would need its own termination argument. The cost is paid by a
generator expression over something unbounded, which has no list to be and therefore no
translation.

Emitting the dot form is a smaller point with the same character. Nothing about the meaning of
the program depends on it. The elaborator resolves types in the order the syntax presents them,
so the syntax is chosen to present the iterable first, and the type that Python would have
inferred from the data is the one Lean infers too.
