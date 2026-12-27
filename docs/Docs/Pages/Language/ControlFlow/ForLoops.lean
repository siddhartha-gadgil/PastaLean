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

namespace Docs.Pages.Language.ControlFlow.ForLoops

#doc (Manual) "for loops" =>
%%%
tag := "control-flow-for-loops"
%%%

A Python `for` becomes a Lean `for … in … do` over {name}`PastaLean.pyIter`, which turns the
iterable into a finite `List` before the first element is handled.

# Example

```python
def total(prices: list[int]) -> int:
    running = 0
    for price in prices:
        running = running + price
    return running
```

```lean
def total := fun (prices : List Int) ↦
  Id.run
    (do
      let mut running : Int := (0 : Int)
      for price in (PastaLean.pyIter prices) do
        running := running +ₚ price
      return running)
```

A `range` header differs only in the iterable:

```python
def triangle(height: int) -> int:
    area = 0
    for row in range(height):
        area = area + row
    return area
```

```lean
def triangle := fun (height : Int) ↦
  Id.run
    (do
      let mut area : Int := (0 : Int)
      for row in (PastaLean.pyRange height) do
        area := area +ₚ row
      return area)
```

A three-argument `range` reaches the same call with its arguments reordered:

```python
def countdown_sum(stop: int) -> int:
    total = 0
    for value in range(10, stop, -2):
        total = total + value
    return total
```

```lean
def countdown_sum := fun (stop : Int) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      for value in (PastaLean.pyRange stop (10 : Int) (-(2 : Int))) do
        total := total +ₚ value
      return total)
```

# What happens

The loop header is translated to a call to `pyIter`, the method of the `PyIterable` protocol in
`PastaLean/PyAPI/CommonProtocols/Iterable.lean`. That protocol answers one question, what the
elements are, and answers it with a `List`. A list argument therefore iterates over itself, a
string over one-character strings, a `Std.HashMap` over its keys, an `Array` through
`Array.toList`, and each of those is one instance of the protocol rather than a special case in
the generator. A homogeneous tuple iterates through a base instance for `α × α` together with
an inductive instance for `α × (β × γ)`, so an all-`Int` tuple of any width flattens to a
`List Int`. A
heterogeneous tuple has no instance for its tail and stays un-iterable.

## range

A `range` call in the header is not treated as a function call. A pre-pass rewrites it to a
`Range` node, whose generator in `PastaLean/PyGens/UseCases/ListComp.lean` emits
{name}`PastaLean.pyRange` directly. The runtime signature is
`pyRange (stop) (start := 0) (step := 1)`, with `stop` first, so `range(a, b)` emits
`pyRange b a` and `range(a, b, c)` emits `pyRange b a c`. A step of `0` yields the empty list
where Python raises `ValueError`. Negative steps are supported, and the element count is the
ceiling of `(stop - start) / step`, computed in `Int` so an empty range comes out empty rather
than negative.

## Loop-carried names

Any variable the body accumulates into is hoisted to a `let mut` declared before the loop,
because a binding introduced inside the body would not survive to the `return`. The names to
hoist arrive on the IR node as `for_assigned_names`, computed in `src/transpile/toplevel_state.py`
as the intersection of the names assigned anywhere inside the loop, collected recursively, with
the names referenced by a later statement of the same block. Collecting recursively is what places
a name first bound in an inner loop at the outer loop's scope rather than the inner one's.

The loop variable itself is bound by the `for` and scoped to the body, matching Lean. Python
leaks it past the loop, and a program that reads the loop variable afterwards relies on a
behaviour the translation does not reproduce.

## Headers that do not become a for

A Lean `for` snapshots its iterable, so a Python idiom that re-reads the container during
iteration is lowered to an index-counting `while` instead. The recognisers live in
`PastaLean/PyGens/UseCases/ControlFlow.lean`. A body that appends to the container it iterates,
the breadth-first idiom, is recognised by `bodyGrowsListVar` and becomes a loop whose condition
re-reads {name}`PastaLean.pyLen`. A body that mutates the loop variable in place is recognised by
`forElemWriteback?` and gains a {name}`PastaLean.pySetItem` writeback at the end of each
iteration, since the loop variable is a value copy. A body under `enumerate` that writes to
another index of the same container is recognised by `forEnumerateContainerMut?` and re-reads the
element each iteration. The index counter starts at `-1` and is advanced at the top of the body,
so a `continue` re-checks the length rather than skipping the bump.

When `TypeInfer` has proved every subscript in the body in range it stamps `_inbounds_h`, and the
loop binds that membership hypothesis as `for h : x in …`, which is what lets `pyRange_len_bound`
discharge the index obligations.

## Strictness

`pyIter` materialises every element before the body runs, so Python's lazy, single-pass iterator
protocol is not modelled. Re-iterating a consumed generator succeeds here where Python would
yield nothing, and an unbounded iterator such as `itertools.count()` has no list at all. An
unbounded iterator in a `for` header is rewritten into a `while` with an explicit counter, and
one used as a value is rejected rather than approximated.

# Why it is this way

A `List` is a finite inductive value. It carries induction principles, it is decidable, it
evaluates under `#eval`, and Mathlib already proves a large stock of lemmas about it. A lazy
stream carries none of that, and every proof about a loop over one would have to supply its own
termination argument before it could say anything about the result. Since the loops in the
Python this translation targets are over finite data, modelling the iterator protocol faithfully
would spend provability to buy laziness that the programs do not use.

Routing the header through `pyIter` rather than matching on the container's type in the
generator keeps the decision where it can be extended. Supporting iteration over a new container
is an instance of `PyIterable`, written in the runtime, with no change to the code generator.
The same discipline applies to `pyLen`, `pyGetItem` and the other protocols, and it is why
`PyIterable` carries its element type as an `outParam` rather than as an associated type: an
associated-type projection stays stuck during instance resolution and breaks the lowering of
everything downstream of the loop.
