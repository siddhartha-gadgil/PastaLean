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

namespace Docs.Pages.Language.Data.Numbers

#doc (Manual) "Numbers and coercion" =>
%%%
tag := "data-numbers"
%%%

Python's `int` becomes Lean's `Int`, and Python's `float` becomes exact rational arithmetic in
the twin you prove about and IEEE `Float` in the twin you run.

# Example

```python
def average_price(total: int, count: int) -> float:
    share = total / count
    return share + 0.5


def total_cost(units: int, rate: float) -> float:
    return units * rate


def unit_cost(total: int, count: int) -> int:
    return total // count
```

```lean
def average_price := fun (total : Int) ↦ fun (count : Int) ↦
  (show Rat from
    let share := total /ₚ count
    share +ₚ (0.5 : Rat))

def average_price'rn := fun (total : Int) ↦ fun (count : Int) ↦
  (show Float from
    let share := PastaLean.pyTrueDiv total count
    share +ₚ (0.5 : Float))

def total_cost := fun (units : Int) ↦ fun (rate : Rat) ↦ (show Rat from units *ₚ rate)

def total_cost'rn := fun (units : Int) ↦ fun (rate : Float) ↦ (show Float from units *ₚ rate)

def unit_cost := fun (total : Int) ↦ fun (count : Int) ↦ PastaLean.pyFloorDiv total count
```

`share` is never annotated in the Python, and it is never annotated in the Lean either.

# What happens

Python's `int` is unbounded, and so is Lean's `Int`, so the two agree and an integer is translated
as itself. Python's `float` is the type that has to be chosen, and the choice is made twice, once
per twin.

## Coercion is bottom up

Nothing in the Python says `share` is a float, and nothing in the Lean says so either. The type
comes from the operator: `total /ₚ count` resolves the instance `PyHDiv Int Int Rat`, because
Python's `/` yields a float even for two integers, and the literal `0.5` then elaborates at the
type that instance produced. Mixing a wider type into an expression widens the whole expression
the same way, `bool` into `int` and `int` into `float`, and every widening is an instance rather
than a rule in the code generator. The operator family and the full instance table are on
[Operators](REL/language/operators/).

Two consequences are worth knowing. An integer-only operation stays integral: `//` emits
{name}`PastaLean.pyFloorDiv`, so `unit_cost` above returns an `Int`. And an exponent can leave the
rationals altogether, since `n ** 0.5` is a root; that case becomes `Real`.

## Literals

An integer literal elaborates at `Int`. A float literal elaborates at whichever of `Rat` or
`Float` the twin being generated uses, which is why the same source line produces `(0.5 : Rat)` in
one declaration and `(0.5 : Float)` in the other. A literal in a position whose type is not yet
known is resolved by Lean's default instances, which are tuned for exactly this case and described
with the operators.

## The two twins

In the provable twin a float is `Rat`, Lean's exact rationals: computable, so the program still
runs, and an ordered field, so `ring`, `linarith` and the rest of Mathlib apply to it. In the
runnable twin, named with the suffix `'rn`, the same float is `Float`. A function that reaches a
transcendental such as `math.sqrt` moves to `Real` in the provable twin instead, and becomes
`noncomputable` there.

# Why it is this way

IEEE floating point is not a ring. Addition is not associative, `0.1 + 0.2` is not `0.3`, and
every algebraic tactic that makes a proof short depends on exactly the laws floats break. A
proof obligation stated over `Float` is therefore not merely hard, it is usually false. `Rat`
keeps the arithmetic exact and the tactics applicable while staying executable, which is why it
is the default rather than `Real`.

Keeping the runnable twin is the other half of the bargain. Exact rationals grow their
denominators, and a numerical loop over them is slow; a program meant to be run on real data
wants hardware floats. Emitting both from one source means the choice is not made when the
Python is written.
