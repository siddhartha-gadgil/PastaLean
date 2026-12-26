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

namespace Docs.Pages.Language.ControlFlow.ConditionalExpressions

#doc (Manual) "Conditional expressions" =>
%%%
tag := "control-flow-conditional-expressions"
%%%

Python's `a if cond else b` becomes Lean's `if cond then a else b`, which is the same construct
the statement form reaches when its branches only return.

# Example

```python
def clamp(value: int, limit: int) -> int:
    return value if value < limit else limit
```

```lean
def clamp := fun (value : Int) ↦ fun (limit : Int) ↦ if value < limit then value else limit
```

A `None` arm turns the whole conditional into an `Option`:

```python
def maybe_head(values: list[int]):
    return values[0] if len(values) > 0 else None
```

```lean
def maybe_head := fun (values : List Int) ↦
  (show Option Int from if PastaLean.pyLen values > (0 : Int) then some values⦋(0 : Int)⦌ else none)
```

# What happens

The `IfExp` generator in `PastaLean/PyGens/Basic.lean` emits the non-dependent `if`: the
condition is lowered as a test, the two arms are the two results, and no hypothesis is bound.
Statement position binds one, `h_1`, so that a proof about a branch holding many statements has
the condition as a fact. In term position the branch is a single expression and `split` recovers
the condition anyway, so the binder would buy nothing.

The test is lowered with the condition flag set, which is the same flag the `If` statement uses.
An `and` or `or` in the test therefore stays a boolean connective instead of taking the
operand-returning form described under
[short-circuit operators](REL/language/control-flow/short-circuit/).

## Arm types

Lean's arms must agree on a type and Python's need not. Type inference gives the conditional the
join of the two arm types; when the arms have no common type that join is
{lean}`PastaLean.PyAny`, the dynamic fallback, and the conditional still elaborates instead of
being refused.

An arm that is the literal `None` is handled by its own path. One `None` arm makes the result an
`Option`, and the other arm is wrapped in `some` unless type inference has already stamped it
`Option`-typed, which it marks with `_branch_opt`. Two `None` arms collapse to the bare `none`.

## Shapes the generator recognises

The generator rewrites `X if v is None else v`, and its mirror `v if v is not None else X`, into
`v.getD X` when `v` holds an `Option`. Writing the raw conditional would put a bare `T` against an
`Option T`, which does not elaborate.

A branch carrying an `←` — a heap read, or a self-call in a memoised function — cannot sit in an
`if` term, so each arm is wrapped in `do return …` and the whole conditional is awaited. That
keeps the arm lazy, which matters for a recursive branch whose base case must not run.

A guard clause, an `if` that returns early followed by the real result, converges on the plain
output above when the function mutates nothing and loops nowhere. The page on `break`, `continue`
and early [return](REL/language/control-flow/break-continue-return/) gives the rule for when a
`return` can be folded.

# Why it is this way

Both Python forms mean the same thing, so they receive one lowering, and a reader auditing the
Lean against the Python has one correspondence to learn.

Keeping the conditional out of a monad matters for the reason the page on the effect ladder
gives. A function that is a bare conditional is an equation: `clamp value limit` unfolds to an
`if`, and a proof about it proceeds by `split` and then by arithmetic. Routed through
`Id.run do` for uniformity, the same proof would run through the weakest-precondition machinery
of `mvcgen`, for a function with no state to reason about.
