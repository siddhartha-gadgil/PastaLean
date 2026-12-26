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

namespace Docs.Pages.Language.Statements.Assignment

#doc (Manual) "Assignment" =>
%%%
tag := "statements-assignment"
%%%

A Python assignment becomes a Lean `let` binding whose name, order and value match the source.

# Example

```python
def invoice_total(unit_price: int, quantity: int) -> int:
    subtotal = unit_price * quantity
    tax = subtotal // 10
    return subtotal + tax
```

```lean
def invoice_total := fun (unit_price : Int) ↦ fun (quantity : Int) ↦
  let subtotal := (unit_price *ₚ quantity : Int)
  let tax := (PastaLean.pyFloorDiv subtotal (10 : Int) : Int)
  subtotal +ₚ tax

attribute [simp, taste_ingr] invoice_total
```

The default `--mode both` also emits a runnable twin, `invoice_total'rn`, which differs only
where exact and floating-point arithmetic differ. For this function the two bodies are
identical, and later pages show only the provable half.

Assigning again to a name already bound does not need mutation. The second `let` shadows the
first, and here the twin shows where the numeric modes part:

```python
def discounted(price: int) -> float:
    amount = price
    amount = amount / 4
    return amount
```

```lean
def discounted := fun (price : Int) ↦
  (show Rat from
    let amount := price
    let amount := amount /ₚ (4 : Int)
    amount)

def discounted'rn := fun (price : Int) ↦
  (show Float from
    let amount := price
    let amount := PastaLean.pyTrueDiv amount (4 : Int)
    amount)
```

# What happens

The target name is bound to the translated right-hand side, and the statements that follow it
are translated in the scope of that binding. A function body made only of assignments and a
`return` stays a pure Lean term: no monad, no `do` block, nothing but nested `let`s ending in
the returned expression. That is the shape `ring`, `grind` and the `taste?` proof search reason
about directly.

The type of the binding is not guessed while the syntax is produced. The PastaLean's [TypeInfer](REL/typeinfer/)
library types every binder before code generation runs, taking the type of a name to be the
least type that holds every value written to it. That inferred type decides whether an integer
literal is emitted as {lean}`(0 : Int)` or coerced to a rational.

Python's operators are not Lean's. Arithmetic is emitted through the Python-flavoured operators
of `PastaLean.Operators` — `*ₚ`, `+ₚ`, `/ₚ` — which are typeclass-dispatched so that
mixed-numeric operands follow CPython's coercion rules. Floor division has no Lean notation and
becomes the named call {name}`PastaLean.pyFloorDiv`, whose rounding towards negative infinity
matches Python's `//` rather than Lean's `Int.div`.

## Immutability is the default

A straight-line reassignment needs no mutability. The second `let` shadows the first, and the name
goes on meaning whatever the most recent binding gave it:

```lean
def twice := fun (n : Int) ↦
  let v := (n : Int)
  let v := (v +ₚ v : Int)
  v
```

A write that lands inside a loop or a branch cannot be bound this way, and the body becomes an
`Id.run do` block with `let mut` instead. That shape, and the rule that chooses it, is the subject
of [Rebinding a variable](REL/language/statements/mutation/).

## A type change is not a data change

When a reassignment changes a name's type, the name does not have to become `PyAny`. Inference
gives each version of the name its own binder and its own concrete type, the original keeping the
plain name and later versions taking `'v1`, `'v2` and so on. The apostrophe is not valid in a
Python identifier, so a version can never collide with a name from the source:

```lean
def describe := fun (n : Int) ↦
  let x := (n : Int)
  let x'v1 := ("value" : String)
  x'v1
```

`x` is an `Int` and `x'v1` is a `String`, both exactly typed, and the body stays a pure term. This
is the shadowing answer, made explicit: nothing is mutable, so nothing has to hold two types at
once, and neither binder is widened. Versioning is reserved for a genuine change of type. A
numeric widening along `bool <: int <: float` is not one, so an accumulator that starts as an
integer and becomes a quotient keeps its name, as `discounted` does.

`PyAny` enters only where concrete versions cannot be kept apart, which is a branch join whose
arms disagree:

```lean
def label := fun (n : Int) ↦
  Id.run
    (do
      let mut r : Int := n
      let mut r'v2 : PyAny := default
      if h_1 : n > (10 : Int) then
        let mut r'v1 : String := "big"
        r'v2 := r'v1
      else
        r'v2 := r
      let p'_ret_1 := PastaLean.pyStr r'v2
      return p'_ret_1)
```

Both arms are still concrete, `r : Int` and `r'v1 : String`. Only the merged slot `r'v2` is boxed,
because one binder has to hold whichever arm ran, and there is no type below `PyAny` that admits
both.

## Chained targets are split before inference

A chained assignment is split into one binding per target by `splitChainedAssign` in
`PastaLean/PyGens/Transform/Desugar.lean`, which runs before inference sees the statement. A
literal right-hand side is assigned directly to each target; any other right-hand side is bound
to a generated `__chain_` temporary first, so the expression is evaluated once however many
targets read it:

```python
def chained(a: int, b: int) -> float:
    ans = pre = 0
    pre = a / b
    return pre + ans
```

```lean
def chained := fun (a : Int) ↦ fun (b : Int) ↦
  (show Rat from
    let ans := (0 : Int)
    let pre := (0 : Rat)
    let pre := a /ₚ b
    pre +ₚ ans)
```

`ans` keeps the `Int` its only write gives it, while `pre` is a `Rat` from its first binding,
because each target is typed on its own. Binding both targets from one shared temporary would
pin both to the temporary's `Int` and make the later division ill-typed.

## Annotations and the walrus

An initialized annotated assignment `x: T = v` is collapsed to a plain assignment by
`visit_AnnAssign` in `src/transpile/node_visitor.py`, which keeps the annotation in a `_decl_ty`
field that only [TypeInfer](REL/typeinfer/) reads. The declared type therefore constrains the
binder without appearing in the emitted Lean, which is what makes `result: list[int] = []` type
as a list of integers where the empty literal fixes no element type on its own. Note that a
declaration carrying no value, `x: T`, stays a distinct `AnnAssign` node for the backend to
decide about.

The walrus `x := e` is hoisted into an assignment preceding the statement that contains it, by
`hoistWalrus` in the same desugaring module. Note that the hoist is refused, with an error naming
the construct, when the walrus sits under something that evaluates its operands conditionally or
repeatedly: the short-circuited operands of a `BoolOp`, an `IfExp`, a lambda, or any
comprehension. Moving the binding out of those would change when it runs. A walrus in a
`BoolOp`'s first operand is hoisted, since that operand always runs.

# Why it is this way

An assignment in straight-line Python introduces a name and gives it a value, and that is what
`let` does. Nothing stronger is needed, and anything stronger would cost something. A `let mut`
inside `Id.run do` is still pure, but reasoning about it goes through the Hoare-triple machinery
of `mvcgen` rather than through rewriting; an `Except` or `IO` return type would make the
function's value depend on a monad it does not use. The generator therefore climbs to a `do`
block only when the body contains a construct that forces it, such as a loop or a branch that
writes to a name read afterwards.

Typing the binder before emitting it, rather than during, matters because Python widens silently
along `bool <: int <: float` while Lean does not. A `let` whose type Lean infers from the first
write would be committed to the narrow type, and a later write of a wider value would be
rejected. Deciding the type from the whole function first, then ascribing or coercing at the
binder, is what lets `amount` in `discounted` hold an integer and then a quotient.
