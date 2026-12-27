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

namespace Docs.Pages.Language.ControlFlow.BreakContinueReturn

#doc (Manual) "break, continue and early return" =>
%%%
tag := "control-flow-break-continue-return"
%%%

`break` and `continue` map onto Lean's `do`-block statements of the same name, and an early
`return` stays a pure expression when the generator can fold it into the tail and forces the
body into `Id.run do` when it cannot.

# Example

Guards in tail position stay pure, and the intermediate assignment becomes a `let`:

```python
def shipping(weight: int) -> int:
    if weight <= 0:
        return 0
    base = 5
    if weight > 100:
        return base + 50
    return base + weight
```

```lean
def shipping := fun (weight : Int) ↦
  if weight ≤ (0 : Int) then (0 : Int)
  else
    let base := (5 : Int)
    if weight > (100 : Int) then base +ₚ (50 : Int) else base +ₚ weight
```

Returning out of a loop does not:

```python
def first_negative(values: list[int]) -> int:
    for value in values:
        if value < 0:
            return value
    return 0
```

```lean
def first_negative := fun (values : List Int) ↦
  Id.run
    (do
      for value in (PastaLean.pyIter values) do
        if h_1 : value < (0 : Int) then
          return value
      return (0 : Int))
```

`break` and `continue` appear in that same block form:

```python
def sum_until_zero(values: list[int]) -> int:
    running = 0
    for value in values:
        if value < 0:
            continue
        if value == 0:
            break
        running = running + value
    return running
```

```lean
def sum_until_zero := fun (values : List Int) ↦
  Id.run
    (do
      let mut running : Int := (0 : Int)
      for value in (PastaLean.pyIter values) do
        if h_1 : value < (0 : Int) then
          continue
        if h_2 : value == (0 : Int) then
          break
        running := running +ₚ value
      return running)
```

Python's `for…else` is synthesised from a flag:

```python
def find_divisor(number: int) -> int:
    for candidate in range(2, number):
        if number % candidate == 0:
            return candidate
    else:
        return 1
```

```lean
def find_divisor := fun (number : Int) ↦
  Id.run
    (do
      let mut p'_broke_1 := false
      for candidate in (PastaLean.pyRange number (2 : Int)) do
        if h_1 : number %ₚ candidate = (0 : Int) then
          return candidate
      if (!p'_broke_1) then
        return (1 : Int)
      else
        let _ := ()
      return default)
```

# What happens

## break and continue

Lean's `do` notation has `break` and `continue`, and they mean what Python means, so the
translation is direct. The `Break` and `Continue` generators in
`PastaLean/PyGens/UseCases/ControlFlow.lean` emit the corresponding `doElem` and nothing else.
Both statements only exist inside a `do` block, and a loop already supplies one. In `command`
position — a `break` outside any loop, which Python rejects as well — both generators emit an
empty node.

## for…else and while…else

Python's loop `else` clause, which runs only if the loop finished without breaking, has no Lean
counterpart. `loopWithElseDoElem` builds it from a flag: a `let mut p'_broke_1 := false` ahead of
the loop, an assignment `p'_broke_1 := true` emitted immediately before each `break` inside it,
and an `if (!p'_broke_1) then … else …` carrying the `else` body afterwards. The flag name is
allocated by `freshName`, and `withBreakFlag` scopes it to one loop, so a `break` belonging to an
inner loop sets the inner loop's flag. A loop with an empty `orelse` gets no flag at all and its
statements are emitted unchanged. `example_scripts/general/error_for_else.py` is the regression
case.

## A return the generator folds

A `return` in a tail position — a guard clause, or the last statement of a branch whose siblings
also end in `return` — is not a jump. The generator reads it as the value of that branch, and the
function stays a bare expression. Assignments between the guards become `let` bindings, since
nothing reassigns them. The function remains an equation: it unfolds, and a proof about it splits
on the conditions and then reasons arithmetically.

## A return the generator cannot fold

A `return` from inside a loop body is a genuine non-local exit. The loop has to stop early and
the value has to escape past it, and no expression form says that, so the body becomes
`Id.run do` and the `return` becomes the `do`-block `return`, which exits the whole block rather
than just the loop. The function is still pure, since `Id` is the identity monad. Note that it is
now a computation rather than an equation, so a proof about it goes through `mvcgen` with a loop
invariant instead of through unfolding.

The trailing `return default` in `find_divisor` is the fallthrough value of the `do` block, used
when control reaches the end without having returned. It is reachable only when the flag shape
makes the `else` arm a no-op, and the element type's `Inhabited` instance supplies the value.

# Why it is this way

Lean offers no way to leave a function from the middle of an expression. Folding a tail `return`
into the branch value covers the case where the `return` already is that value, so nothing needs
to be added. For every other case a construct that can express early exit has to be introduced,
and `Id.run do` is the weakest one available: it gives `return`, `break` and `continue` their
ordinary meanings while leaving the function a pure value that still evaluates.

The alternative was an exception monad, raising a sentinel at the `return` and catching it at
the function boundary. That is correct, and it would put every function with a guard clause into
`Except`, forfeiting equational reasoning for a uniformity nothing needs. Folding where folding
applies keeps the largest share of a program at the bottom of the ladder.
