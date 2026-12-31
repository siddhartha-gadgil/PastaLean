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

namespace Docs.Pages.Language.ControlFlow.IfElse

#doc (Manual) "if, elif and else" =>
%%%
tag := "control-flow-if-else"
%%%

A Python `if` becomes a Lean `if`, but which of the two Lean forms it becomes depends on whether
the branches produce a value or write to a variable.

# Example

```python
def grade(score: int) -> str:
    if score >= 90:
        return "A"
    elif score >= 80:
        return "B"
    else:
        return "C"
```

```lean
def grade := fun (score : Int) ↦ if score ≥ (90 : Int) then "A" else if score ≥ (80 : Int) then "B" else "C"
```

Assigning instead of returning changes the shape:

```python
def fare(distance: int) -> int:
    price = 0
    if distance > 10:
        price = 20
    else:
        price = 5
    return price
```

```lean
def fare := fun (distance : Int) ↦
  Id.run
    (do
      let mut price : Int := (0 : Int)
      if h_1 : distance > (10 : Int) then
        price := (20 : Int)
      else
        price := (5 : Int)
      return price)
```

A name first bound inside a branch is declared with `default` instead:

```python
def tax(amount: int) -> int:
    if amount > 100:
        rate = 20
    else:
        rate = 5
    return rate
```

```lean
def tax := fun (amount : Int) ↦
  Id.run
    (do
      let mut rate : Int := default
      if h_1 : amount > (100 : Int) then
        rate := (20 : Int)
      else
        rate := (5 : Int)
      return rate)
```

# What happens

When every branch of the `if` ends in a `return`, and nothing in the function mutates a local,
the chain collapses into a single Lean conditional expression. An `elif` is not a distinct
construct in Python's grammar — it is an `if` nested in the `else` of the one above it — so it
lowers to a nested `else if`. The function stays a plain `def` bound to a lambda, with no monad
anywhere. This is the bottom rung of the effect ladder, the shape about which an equation can be
stated and proved directly.

When a branch instead assigns to a variable that outlives the branch, the function body becomes
an `Id.run do` block. `Id` is the identity monad, so the block is still a pure value; the `do`
notation only lets the generator write the assignments in the order Python wrote them. The
assigned name is hoisted: a single `let mut` is declared before the `if`, because a Lean `let`
introduced inside a branch dies at the end of that branch and could not be read afterwards. Each
branch then reassigns that one binding.

Note that once a body is a `do` block, every local binding in it is emitted as `let mut`, whether
or not anything writes to it a second time.

## Which names are hoisted

The hoist list arrives on the IR node as `if_assigned_names`, computed in
`src/transpile/toplevel_state.py` as the intersection of the names assigned anywhere inside the
statement, collected recursively through nested blocks, with the names referenced by a later
statement of the same block. `Try`, `For` and `While` carry the same annotation under their own
keys, and `hoistEscapingDecls` in `PastaLean/PyGens/UseCases/ControlFlow.lean` consumes all four.

A name that both branches assign and nothing afterwards reads is left out of the list on purpose,
so it keeps per-branch scope and per-branch type inference. The declared type is the one
`TypeInfer` stamped; a name typed {lean}`PastaLean.PyAny` additionally marks its slot so that a
later cross-type assignment coerces into the box rather than binding a fresh inner name. The
initialiser is `default`, which is why a name first bound inside a branch reads as a zero or an
empty container where Python would raise `UnboundLocalError`.

## The bound hypothesis

In statement position the generator emits the *dependent* form, `if h_1 : cond then …`. The name
`h_1` binds a proof of the condition inside the then-branch, and a proof of its negation inside
the else-branch. Nothing at runtime depends on it. It exists so that a later proof about the
function has the branch condition available as a hypothesis instead of having to recover it from
the control flow. The names are allocated with `freshName`, and the allocation happens before the
branch bodies are lowered, so a nested `if` receives `h_2` and the outer hypothesis stays visible
inside it.

An `if` with no `else` omits the else arm entirely. Lean's `do` supplies an implicit `else pure ()`
there, and emitting a placeholder statement instead would leave an invalid sequence terminator.

## Optional unwrapping

When `TypeInfer` sees `if x is not None:` on an `Option`-typed `x` it stamps `_unwrap_some`, and
the branch is emitted as `if let some x := x then …` so the body reads the payload as Python
does. A `let mut` cannot be shadowed inside a `do` block, so a mutable `x` has its payload bound
under a fresh name and the branch body is rewritten to read that name.

# Why it is this way

Lean's `if` is an expression and always needs both arms, whereas Python's `if` is a statement
whose else-branch may be absent. A branch that returns a value is already an expression and needs
no scaffolding. A branch that assigns is a side effect on a binding that Lean would scope to the
branch, so the binding has to be lifted out before the branch opens, and the branch has to be
allowed to write to it.

Staying in `Id.run do` rather than rewriting the assignment into a conditional expression is
deliberate. Reconstructing `price := if distance > 10 then 20 else 5` works here and fails as
soon as the branches assign to different sets of names, or assign more than once, or contain a
loop. The `do` block handles all of those with one lowering and keeps the generated Lean lined
up with the Python it came from.

The dependent `if` costs nothing at runtime and is awkward to add afterwards. Once the branch is
lowered to the plain form, the condition is gone from the context and a proof must reintroduce
it by case split.
