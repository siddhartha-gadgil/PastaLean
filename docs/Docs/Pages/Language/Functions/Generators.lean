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

namespace Docs.Pages.Language.Functions.Generators

#doc (Manual) "Generators and yield" =>
%%%
tag := "functions-generators"
%%%

A generator function is rewritten into one that builds a list: `yield` becomes an append to an
accumulator, and the accumulator is returned.

# Example

```python
def squares(limit: int):
    for i in range(limit):
        yield i * i


def leaves(tree: list[int], index: int):
    if index >= len(tree):
        return
    yield tree[index]
    yield from leaves(tree, 2 * index + 1)
```

```lean
def squares := fun (limit : Int) ↦
  Id.run
    (do
      let mut __gen'acc : List Int := []
      for i in (PastaLean.pyRange limit) do
        __gen'acc := PastaLean.pyAppend __gen'acc (i *ₚ i)
      return __gen'acc)

attribute [simp, taste_ingr] squares

partial def leaves : List Int → Int → List Int := fun (tree : List Int) ↦ fun (index : Int) ↦
  Id.run
    (do
      let mut __gen'acc : List Int := []
      if h_1 : index ≥ PastaLean.pyLen tree then
        return __gen'acc
      __gen'acc := PastaLean.pyAppend __gen'acc tree⦋index⦌
      __gen'acc := PastaLean.pyExtend __gen'acc (leaves tree ((2 : Int) *ₚ index +ₚ (1 : Int)))
      return __gen'acc)
```

The bare `return` in `leaves` has become `return __gen'acc`, which is the empty list at that
point: in a generator, `return` stops the stream rather than supplying a value.

# What happens

A Python generator produces values lazily, one per `yield`, and a consumer draws them on demand.
The runtime has no coroutine of that kind, so the laziness is removed rather than modelled.
`lowerGenerators`, in `PastaLean/PyGens/Transform/GeneratorLower.lean`, rewrites the body of any
function containing `yield`:

```text
yield e           →  __gen'acc.append(e)
yield from it     →  __gen'acc.extend(it)
return / return v →  return __gen'acc
```

with `__gen'acc = []` prepended and `return __gen'acc` appended. The result is an ordinary
function returning a `List`. The accumulator name contains an apostrophe, which is invalid in
Python source, so it can never collide with a user variable, and the synthesised `append` and
`extend` calls are ordinary IR that the rest of the pipeline handles unchanged.

The pass runs before the other desugar passes and before type inference. It visits children
first, so a nested generator is materialised before the generator enclosing it is examined, and
`hasOwnYield` stops at a nested `def` or `lambda`, which is a generator of its own rather than
part of this one. Lowering recurses into `for`, `while`, `if`, `with`, `try` and `match` bodies,
including `try` handlers and `match` cases.

Consumers then need no new machinery. `for x in squares(5)`, `list(evens(data))`,
`sum(squares(5))` and a comprehension over a generator all see a list, which the existing
iteration protocol handles. Because the rewrite runs before inference, the accumulator gets a
real element type rather than `PyAny`, which is what lets recursive generators and pipelines of
them typecheck: `leaves` is inferred to return `List Int`, so the `yield from` extending it by a
recursive call extends by a list of the same element type.

## The infinite-loop test

The price is that materialisation is eager. A generator runs to completion the moment it is
called, so a consumer that would have stopped early still pays for the whole sequence. The
unbounded case does not terminate at all, and the lowering pass tests for it before the rewrite.
`hasInfiniteLoop` flags a `while` whose test is a constant-truthy literal — `while True` or
`while 1` — and whose body contains no `break` and no `return`, descending into nested loops but
stopping at nested functions. Any `break` or `return` anywhere in the body means the loop is not
flagged, even when it in fact never exits, because a false positive would reject a translatable
program.

A generator that does meet the test is refused, and the backend names it in the refusal:

```text
generator 'counting' has an infinite loop (`while True` with no `break`/`return`);
PastaLean materialises generators to a list eagerly, so an endless generator cannot be
produced. Give the loop a terminating condition.
```

Under `--strict` that is what the translation returns. In the default best-effort mode the
driver catches the refusal, keeps the rest of the file, and substitutes the generic placeholder:

```lean
def counting := pyUnsupported "unsupported FunctionDef (backend could not translate)"
```

Anything that consumes `counting` is then consuming a placeholder, so the failure propagates,
which is the reason for the warning on standard error. The specific diagnostic is the one to
read; the placeholder only records that something was dropped. Generator expressions and
infinite streams taken with `itertools.islice` or an early `break` are the shapes this affects.

## Iterators drained in more than one place

Materialising to a list also removes the cursor an iterator carries. A name bound to `iter(xs)`
and drained twice would restart on the second read, so `nsmallest(2, [5, 1, 4, 2, 3])` would give
`[1, 1]` where CPython gives `[1, 2]`. The source rewrite in `src/transpile/stateful_iter.py`
restores the cursor meaning for such a name: it holds the elements not yet produced, and every
consumer is rewritten to advance it, including the body of a `for` that reads it. Advancing
inside that `for` is sound because the loop's collection is evaluated once on entry, and it makes
`break` faithful, since the element already pulled stays consumed. The pass is all-or-nothing per
name. A name is rewritten only when every one of its uses is a consumer the pass knows;
otherwise it is left exactly as written, `iter(` and all, so the translation fails rather than
quietly answering from a restarted iterator.

# Why it is this way

Modelling laziness properly means a coinductive stream or a thunked list, and either changes the
type every consumer sees. A `for` loop over a stream is not a `for` loop over a list, `sum` of a
stream is not `sum` of a list, and the runtime would need a second instance of every container
protocol. The generated Lean would also be harder to prove about, since a statement over a lazy
stream carries productivity obligations.

Materialising to a list keeps one protocol and one set of lemmas, and it is faithful for the
programs the translation targets, where a generator is a way of writing a loop that builds a
sequence rather than a way of handling an unbounded one. There the list the generator would have
produced is finite and is produced anyway; only the order of the work changes.

For the unbounded case no approximation would be honest, so none is offered. An infinite
generator has no list, and emitting one that runs forever would turn a translation-time limit
into a run-time hang. The placeholder reports the limit where it can still be acted on.
