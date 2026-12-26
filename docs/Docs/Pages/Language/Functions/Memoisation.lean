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

namespace Docs.Pages.Language.Functions.Memoisation

#doc (Manual) "Memoisation" =>
%%%
tag := "functions-memoisation"
%%%

`@cache` and `@lru_cache` leave the provable twin as plain recursion and give the runnable twin
a worker threading a hash map through a `StateM`.

# Example

```python
from functools import cache


@cache
def fib(n: int) -> int:
    if n < 2:
        return n
    return fib(n - 1) + fib(n - 2)
```

```lean
partial def fib : Int → Int := fun (n : Int) ↦ if n < (2 : Int) then n else fib (n -ₚ (1 : Int)) +ₚ fib (n -ₚ (2 : Int))

partial def fib'memo'rn : Int → StateM (Std.HashMap Int Int) Int := fun (n : Int) ↦ do
  match (← get)[n]? with
  | some v =>
    return v
  | none =>
    let v ←
      ((do
            if h_1 : n < (2 : Int) then
              return n
            let p'_ret_1 := (← fib'memo'rn (n -ₚ (1 : Int))) +ₚ (← fib'memo'rn (n -ₚ (2 : Int)))
            return p'_ret_1) :
          StateM (Std.HashMap Int Int) Int)
    modify (·.insert n v)
    return v

def fib'rn : Int → Int := fun (n : Int) ↦ (fib'memo'rn n).run' ∅
```

The fallback, with an unhashable parameter:

```python
@cache
def total_from(values: list[int], start: int) -> int:
    if start >= len(values):
        return 0
    return values[start] + total_from(values, start + 1)
```

```lean
partial def total_from : List Int → Int → Int := fun (values : List Int) ↦ fun (start : Int) ↦
  if start ≥ PastaLean.pyLen values then (0 : Int) else values⦋start⦌ +ₚ total_from values (start +ₚ (1 : Int))

partial def total_from'rn : List Int → Int → Int := fun (values : List Int) ↦ fun (start : Int) ↦
  if start ≥ PastaLean.pyLen values then (0 : Int) else values⦋start⦌ +ₚ total_from'rn values (start +ₚ (1 : Int))
```

# What happens

Memoisation does not change what a function computes, only how long it takes, and the two twins
want different things from that. A proof about `fib` wants the defining equation —
`fib n = fib (n-1) + fib (n-2)` — with nothing between it and the recursion. Execution wants the
exponential tree collapsed to linear work. The provable twin is therefore the recursion with the
decorator ignored, and the runnable twin a memoising worker plus a wrapper.

The worker is suffixed `'memo'rn` and has type `T → StateM (Std.HashMap K V) V`, the state being
the cache. Each call looks its argument up and returns the stored value if it is there;
otherwise it runs the original body, with every recursive call replaced by a monadic call to the
worker, inserts the result with `modify`, and returns it. The `'rn` wrapper seeds an empty cache
per top-level call with `.run' ∅`, so no state leaks between invocations.

The cache key is the argument, or the tuple of them when there are several. Each keyed parameter
must therefore have a type the hash map can hold, one with `Hashable` and `BEq`: `int`, `bool`,
`str`. Captured variables lifted in by closure conversion are threaded through the worker but
kept out of the key, since a capture is constant across the recursion and may be a container
that cannot be hashed.

Where a key is not available, the runnable twin falls back to the plain recursive definition. It
is correct and it is slow. The second example has a `list[int]` parameter, which is not hashable,
and the two twins come out textually identical apart from the name. The fallback is silent: the
only evidence is that the `'rn` definition has no `'memo'rn` worker beside it.

Both twins of a memoised recursion are marked `partial`, because the recursion is not structural
and no termination measure is supplied.

## When the worker is emitted

`memoizedRunCommand?`, in `PastaLean/PyGens/UseCases/FuncDef.lean`, returns the worker-and-wrapper
pair, or `none` to fall back. It falls back when the return type is unknown, when any original
parameter is something other than `int`, `bool` or `str`, when there are no original parameters at
all, and when a recursive self-call sits where a monadic `(← …)` cannot go.

That last condition is `selfCallUnderExpr`. Do-notation hoists an `(← …)` only from statement
position, and hoisting one out of a conditional would change when it runs, so a self-call reached
through a `lambda`, a set comprehension, a dict comprehension, a short-circuited later operand of
`and` or `or`, or a comprehension with more than one generator forces the plain definition. A
self-call in a conditional expression, in the first operand of `and` or `or`, or in the element of
a single-generator list or generator comprehension is fine, since codegen lowers each of those to
an awaited monadic form that keeps the evaluation order.

`@cache` and `@lru_cache` are classified in `PastaLean/PyGens/Transform/Decorators.lean`. They are
*transparent*, meaning they do not change the transpiled value, so the provable twin is emitted as
if the decorator were absent. `isMemoizing` identifies them among the transparent decorators,
which is what makes the runnable twin memoise. The transparent set is extensible by library:
functools declares `cache` and `lru_cache` through `Libraries.libraryTransparentDecorator?`, so
the decorator file names no library of its own. A decorator outside that set is applied for real,
as [decorators](REL/language/oop/decorators/) describes: the raw function is emitted and the
decorated name bound to the application. One whose name cannot be resolved surfaces as an unknown
identifier rather than being dropped, since dropping it would run the function undecorated and
give a wrong answer with no warning.

## A memoised nested function

A nested `@cache` function is lifted to a sibling first, so its captures are already extra
parameters by the time the worker is built. The key covers the original parameters alone:

```python
from functools import cache


def best(grid: list[int]) -> int:
    @cache
    def dfs(index: int) -> int:
        if index >= len(grid):
            return 0
        return grid[index] + dfs(index + 1)

    return dfs(0)
```

```lean
partial def _best'dfs'memo'rn : Int → List Int → StateM (Std.HashMap Int Int) Int := fun (index : Int) ↦
  fun (grid : List Int) ↦ do
  match (← get)[index]? with
  | some v =>
    return v
  | none =>
    let v ←
      ((do
            if h_1 : index ≥ PastaLean.pyLen grid then
              return (0 : Int)
            let p'_ret_1 := grid⦋index⦌ +ₚ (← _best'dfs'memo'rn (index +ₚ (1 : Int)) grid)
            return p'_ret_1) :
          StateM (Std.HashMap Int Int) Int)
    modify (·.insert index v)
    return v

def _best'dfs'rn : Int → List Int → Int := fun (index : Int) ↦ fun (grid : List Int) ↦
  ((_best'dfs'memo'rn index) grid).run' ∅
```

The state is `Std.HashMap Int Int` rather than one keyed on the pair, and `grid` rides along as an
ordinary parameter. Keying on it would hash the whole list at every lookup and separate nothing,
since it does not change across the recursion.

# Why it is this way

A memoised definition cannot be the provable one. The worker lives in `StateM`, so its result
depends on a cache argument absent from the Python, and a theorem about it would quantify over
cache states and carry an invariant saying the cache agrees with the function. That invariant is
provable, but it is an obligation imposed on every proof about every memoised function, in
exchange for a speed-up that does not affect the mathematics.

Seeding a fresh cache per top-level call rather than keeping one across calls follows from the
same discipline. A persistent cache is observable state at module level, which Lean has no place
to put, and it would make the order of calls matter where Python says it does not.

Keying on the parameters and not the captures is sound only because a capture is constant across
the recursion: including it would cost a hash of a large structure per lookup and distinguish
nothing. A parameter that genuinely varies has no such excuse, so if it cannot be hashed the
memoisation is abandoned rather than weakened.
