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

namespace Docs.Pages.Language.ControlFlow.WhileLoops

#doc (Manual) "while loops" =>
%%%
tag := "control-flow-while-loops"
%%%

A Python `while` becomes a Lean `while` inside the enclosing `Id.run do` block, with every
loop-carried variable declared `let mut` before the loop opens.

# Example

```python
def digit_count(number: int) -> int:
    count = 0
    remaining = number
    while remaining > 0:
        remaining = remaining // 10
        count = count + 1
    return count
```

```lean
def digit_count := fun (number : Int) ↦
  Id.run
    (do
      let mut count : Int := (0 : Int)
      let mut remaining : Int := number
      while (remaining > (0 : Int)) do
        remaining := PastaLean.pyFloorDiv remaining (10 : Int)
        count := count +ₚ (1 : Int)
      return count)
```

Adding contract markers keeps the same loop and attaches an obligation to it:

```python
from pastalean.contracts import *


def countdown(start: int) -> int:
    steps = 0
    remaining = start
    while remaining > 0:
        Invariant(remaining >= 0)
        Decreases(remaining)
        remaining = remaining - 1
        steps = steps + 1
    return steps
```

```lean
def countdown := fun (start : Int) ↦
  (do
    let mut steps : Int := (0 : Int)
    let mut remaining : Int := start
    while (remaining > (0 : Int)) do
      let _ := Libraries.passta.pyPassInvariant (decide (remaining ≥ (0 : Int)))
      let _ := Libraries.passta.pyPassDecreases remaining
      remaining := remaining -ₚ (1 : Int)
      steps := steps +ₚ (1 : Int)
    return steps : Id _)

theorem countdown_spec : ⦃⌜True⌝⦄ countdown start ⦃⇓_ => ⌜True⌝⦄ :=
  by
  try (apply Std.Do.Triple.of_entails_wp; intro _; exact True.intro)
  all_goals sorry
```

The postcondition is `True` because this function states no `Ensures`. With a real postcondition
the theorem is the obligation a proof must discharge.

`while True` and a `break` keep the same shape:

```python
def read_until(values: list[int]) -> int:
    index = 0
    while True:
        if values[index] == 0:
            break
        index = index + 1
    return index
```

```lean
def read_until := fun (values : List Int) ↦
  Id.run
    (do
      let mut index : Int := (0 : Int)
      while (Bool.true) do
        if h_1 : values⦋index⦌ = (0 : Int) then
          break
        index := index +ₚ (1 : Int)
      return index)
```

# What happens

A `while` always mutates something, or it would not terminate, so the function containing it is
lifted to the `Id.run do` rung of the effect ladder. `Id` is the identity monad, so the result
is still a pure value; the `do` notation buys the imperative syntax without buying an effect.
Every name the loop body writes and the loop condition reads is declared `let mut` ahead of the
loop, with the type `TypeInfer` assigned it. The condition is emitted as written, and the body
becomes the loop body statement for statement.

## The condition

The condition is lowered in condition position, so a comparison stays a `Prop` in the provable
twin and an `and` becomes `∧` rather than the operand-returning form described under
[short-circuit operators](REL/language/control-flow/short-circuit/). A condition that is not
already a boolean is wrapped in {name}`PastaLean.pyTruthy`, so `while queue:` tests emptiness. The
emitted condition is always parenthesised, which keeps its last token from gluing onto the `do`
keyword.

A condition containing `input()` or another effectful call is lowered through the effect-inlining
path, which emits the awaits inline inside the loop. Python re-evaluates the test on every pass,
and so does the generated loop.

## Names the loop body leaks

A name first bound inside the body and read after the loop is hoisted to one `let mut … := default`
ahead of it, from the `while_assigned_names` annotation computed in
`src/transpile/toplevel_state.py`. Names used only inside the body stay scoped to the body.
Note that once the body is a `do` block, every binding in it is emitted as `let mut`, whether or
not anything writes to it twice.

## Operators

Operators inside the body go through the Python operator classes rather than Lean's native ones.
Addition is `+ₚ`, resolved by `PyHAdd`; integer division is {name}`PastaLean.pyFloorDiv`, which
rounds toward negative infinity as Python's `//` does and not toward zero as Lean's `Int`
division does. The loop structure is native; only the arithmetic is redirected.

## Contracts

A plain `while` runs but is hard to reason about. Lean elaborates `while` through `Loop.forIn`,
which bottoms out in a `partial` fixpoint, and a `partial` definition has no equational lemma,
so nothing unfolds. For verification the loop therefore carries contract markers. Writing
`Invariant(...)` and `Decreases(...)` as the first statements of the body keeps the native
`while` in place, leaves the markers in the body as calls to `Libraries.passta.pyPassInvariant`
and `pyPassDecreases`, and additionally emits a Hoare-triple theorem, `<name>_spec`, stated with
the `⦃…⦄ … ⦃…⦄` notation and left open for a proof. The body ascription also changes from
`Id.run (do …)` to `(do … : Id _)`.

# Why it is this way

The alternative was to rewrite the loop as a fold or as an explicit recursion. Both are pure and
both terminate, and both destroy the correspondence with the source: the loop-carried variables
become accumulator arguments with names the Python never used, and a reader checking the
translation has to simulate the rewrite in their head. An `Id.run do` loop reads like the Python
and is also the exact shape `mvcgen` consumes, so the readable choice and the provable choice
coincide.

Keeping the loop native and attaching the contract as a separate theorem, rather than replacing
the loop with a total combinator, means the definition a proof reasons about is the definition
that runs. The cost is that the obligation must be discharged through the `do`-block
weakest-precondition machinery rather than by unfolding, and that an unannotated `while` remains
opaque. That is stated plainly rather than papered over: a loop with no invariant is runnable
and not provable.
