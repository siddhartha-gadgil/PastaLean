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

namespace Docs.Pages.Language.ControlFlow.ShortCircuit

#doc (Manual) "Short-circuit and and or" =>
%%%
tag := "control-flow-short-circuit"
%%%

Python's `and` and `or` return one of their operands rather than a boolean, so in a value
position they lower to a Lean `if` over {name}`PastaLean.pyTruthy`. In a condition, where only
the truth value is consumed, they lower to a boolean or propositional connective.

# Example

```python
def safe_head_is_zero(values: list[int]) -> bool:
    return len(values) > 0 and values[0] == 0
```

```lean
def safe_head_is_zero := fun (values : List Int) ↦
  if PastaLean.pyTruthy (decide (PastaLean.pyLen values > (0 : Int))) then values⦋(0 : Int)⦌ == (0 : Int)
  else decide (PastaLean.pyLen values > (0 : Int))
```

The value-returning character of `or` is plainer when the operands are not comparisons:

```python
def display_name(given: str, fallback: str) -> str:
    return given or fallback
```

```lean
def display_name := fun (given : String) ↦ fun (fallback : String) ↦
  if PastaLean.pyTruthy given then given else fallback
```

Here the result type is `String`. Translating this operator to `||` would not have type-checked.

In a condition the same operator becomes a connective:

```python
def bounded(value: int) -> int:
    if value > 0 and value < 10:
        return value
    return 0
```

```lean
def bounded := fun (value : Int) ↦ if value > (0 : Int) ∧ value < (10 : Int) then value else (0 : Int)
```

The runnable twin of that function is `if decide (value > 0) && decide (value < 10) then …`,
since the runnable side works in `Bool` throughout.

# What happens

`x and y` in Python evaluates `x`, and if `x` is falsy it returns `x` itself without ever
evaluating `y`; otherwise it returns `y`. `x or y` is the mirror image. The result is an
operand, not a truth value, which is why `"" or "anonymous"` is a string and `0 and 1/0` is `0`
rather than an error. Lean's `&&` and `||` are operations on `Bool`: they short-circuit, but
they discard the operands and hand back a boolean.

The generator therefore emits the conditional that reproduces Python's behaviour exactly.
`x and y` becomes `if pyTruthy x then y else x`, and `x or y` becomes
`if pyTruthy x then x else y`. Several operands are folded from the right, so `a or b or c`
nests. The laziness comes for free, because Lean's `if` evaluates only the selected arm.
{name}`PastaLean.pyTruthy` is the method of the `PyTruthy` protocol in
`PastaLean/PyAPI/CommonProtocols/Truthy.lean`, which encodes Python's falsy values: `False`, a
zero of any numeric type including `0.0`, the empty string, the empty list, the empty dictionary
and `None`. A `Char` is always truthy there, since Python has no character type for it to model.

## Value position and condition position

The `BoolOp` generator in `PastaLean/PyGens/Basic.lean` consults the condition flag and the
truthiness flag. A condition position, which is the test of an `if`, `while` or `assert`, and a
truthiness context, which is the predicate inside `any(…)` or `all(…)`, both select the
connective form. A condition position in exact numeric mode emits `∧` and `∨`, which is how the
provable twin gets a `Prop` the dependent `if h : …` can bind. A truthiness context stays in
`Bool` and emits `&&` and `||`, so that `any(a == b for …)` is a `List Bool`. Every other
position is a value position and takes the conditional above.

A nested operand is lowered with the truthiness context still set, so `a or (b and c)` keeps the
inner `and` in connective form. Leaving it in value form would hand the enclosing connective a
non-`Bool` operand to coerce.

## decide and repeated operands

When the left operand is a comparison rather than a value, the comparison first has to become
something `pyTruthy` can accept, so it is wrapped in `decide`. That turns the decidable
proposition into a `Bool`. The consequence is visible in `safe_head_is_zero`: the else-arm repeats
the whole `decide (pyLen values > 0)` expression, because the else-arm's value *is* the left
operand, and the left operand is that comparison.

Whether an operand needs the wrapper is decided syntactically by `conditionIsBoolean`, which
answers yes for a `Compare` node, a `BoolOp` node, a `not`, and a boolean literal, and no for
everything else including a variable annotated `bool`. That is why `flag and x > 0` wraps `flag`
in {name}`PastaLean.pyTruthy` rather than leaving it bare.

The operands of a value-position `BoolOp` lower in boolean mode throughout, which is why
`values[0] == 0` in `safe_head_is_zero` is Lean's `Bool` equality rather than the propositional
`=` the provable twin uses elsewhere. A comparison becomes a `Prop` only in a condition position,
where exact mode wants a decidable proposition; here the whole `and` is a returned value, so every
operand has to be a term the `if` can both test and hand back.

## Nullable left operands and effects

When `TypeInfer` finds `a or b` with an `Option`-typed `a` and a plain `b` — the `items or []`
idiom — it stamps `_or_else`, and the generator emits {name}`PastaLean.pyOrElse`, which returns
the payload when it is truthy and `b` otherwise. Emitting the plain conditional there would put an
`Option T` against a `T`.

When an operand carries an `←`, from a heap dereference or from `IO`, the conditional is emitted
as a `do`-`if` with the guard bound once to a local, since an `if` term forbids `←` in its arms.
Binding the guard once preserves the single evaluation Python performs.

A `BoolOp` in statement position is read as a short-circuited side effect: the last operand is
lowered as a statement and the earlier ones as its guard, so `u != v and uf.union(u, v)` runs the
call only when the comparison holds.

# Why it is this way

The translation is required to agree with Python on every input, and `and` and `or` are places
where a plausible-looking shortcut disagrees. Emitting `&&` would be correct for the common case
where both operands are already booleans and wrong wherever a Python programmer uses the idiom
that these operators exist for: supplying a default with `or`, or guarding an expression with
`and` so that the right operand is never reached on the failing path. Those idioms are frequent
enough that a translation which broke them would be unusable.

Short-circuiting is the other half of the obligation. `values[0]` on an empty list raises
`IndexError` in Python, and in the exact Lean model it is {name}`PastaLean.pyPanic`, a recorded
default. In both languages the guard in front of it has to actually prevent it from being
evaluated, and the `if` does, because Lean does not evaluate the branch it did not take.

Routing truthiness through a protocol instead of inlining the test per type keeps the notion of
falsy in the runtime, where a new container declares its own answer as an instance, and out of
the generator, which should be deciding what syntax to emit and not what counts as empty.
