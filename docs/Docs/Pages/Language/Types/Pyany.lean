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

namespace Docs.Pages.Language.Types.Pyany

#doc (Manual) "PyAny, the dynamic fallback" =>
%%%
tag := "types-pyany"
%%%

When inference cannot give a value one static type, the value is boxed as
{lean}`PastaLean.PyAny`, a tagged union that every Python value maps into.

# Example

```python
def label(count: int):
    if count == 0:
        return "empty"
    return count


def combine(left, right):
    return left + right
```

```lean
def label := fun (count : Int) ↦ (show PastaLean.PyAny from if count = (0 : Int) then "empty" else count)

attribute [simp] label

def combine := fun (left : PastaLean.PyAny) ↦ fun (right : PastaLean.PyAny) ↦
  (show PastaLean.PyAny from left +ₚ right)

attribute [simp] combine
```

`label` has one typed parameter and a boxed result, because its branches disagree. `combine` is
boxed on both sides, because nothing in its body constrains either parameter. Neither definition
carries `taste_ingr`, so neither is available to the automation that discharges contracts.

Properties of boxed values are proved by case analysis. `PALC/PyAPI/TestPyAnyProof.lean` states
associativity over boxed addition and proves it in one line:

```lean
example (a b : PyAny) : (a +ₚ b) +ₚ b = a +ₚ (b +ₚ b) := by
  pyany_cases a b <;> grind
```

The same file proves commutativity for `*ₚ`, since every type the boxed multiplication supports
commutes. The corresponding statement for `+ₚ` is false: string and list concatenation do not
commute, so the `str` and `list` leaves `pyany_cases` produces are unclosable. A comment beside
the multiplication proof records that, and no worked example of the failing case is kept.

# What happens

`PyAny`, in `PastaLean/PyAPI/PyAny.lean`, is an inductive type whose constructors name the
runtime shapes a Python value can take:

```leanRaw
inductive PyAny where
  | int   (n : Int)
  | bool  (b : Bool)
  | str   (s : String)
  | float (q : Rat)
  | list  (xs : List PyAny)
  /-- A Python `dict`: key/value pairs in insertion order, keys distinct. -/
  | dict  (kvs : List (PyAny × PyAny))
  /-- A Python `tuple`. Structurally a list, but a separate arm because it prints `(1, 2)`, not
  `[1, 2]`, and is never equal to the list with the same elements. -/
  | tuple (xs : List PyAny)
  /-- A Python `set`: distinct elements in insertion order, matching `PySet`'s representation. -/
  | set   (xs : List PyAny)
  /-- A user class instance: the class name and its fields in declaration order. -/
  | obj   (cls : String) (fields : List (String × PyAny))
  | none
  deriving Repr
```

A slot typed `PyAny` therefore accepts anything, which is what makes the fallback total — a
program that defeats inference still compiles and still runs. The `float` payload is `Rat`
because the exact twin models Python's `float` as a rational; see
[the twins](REL/implementation/twins/).

The `Inhabited` instance is {name}`PastaLean.emptyPyAny`, which is `PyAny.none` rather than the
derived first constructor `int 0`. A hoisted `let mut` binding initialised to `default`
therefore starts at Python's `None`.

## Boxing at the boundary

A `CoeTail` instance lifts a concrete value into the box, so a function whose branches return an
`Int` on one path and a `String` on another needs no explicit wrapper in the emitted Lean: each
branch coerces, and the function's result type is `PyAny`.

## Dispatch on the tag

The operator classes have instances at `PyAny` whose implementations match on the pair of runtime
tags:

```leanRaw
def add : PyAny → PyAny → PyAny
  | .str a, .str b => .str (a ++ b)
  | .list a, .list b => .list (a ++ b)
  | .tuple a, .tuple b => .tuple (a ++ b)
  | a, b => (numBinop (· + ·) (· + ·) a b).getD .none
```

`numBinop` promotes across the numeric tower, so an `int` added to a `float` yields `float`, and
a pair of tags the operation does not support folds to `none`. The arithmetic follows Python
rather than Lean throughout: `div` is true division and always produces `float`; `floordiv` and
`mod` stay `int` for two `int` operands and go floored-`float` otherwise; `pow` with a fractional
exponent is computed through `Float.pow` and boxed, so `int(4 ** 0.5)` is `2`.

Comparison is equally type-directed. `beq` compares numerically across the tower, making
`5 == 5.0` true and `5 == "5"` false, and compares dictionaries and sets ignoring insertion
order. `cmp` returns `Option Ordering` and has no `set` arm, since Python orders sets by subset
and that order is partial.

Mixing a boxed operand with an unboxed one needs no coercion at the call site. Low-priority
instances such as `PyHAdd PyAny α PyAny` and `PyHAdd α PyAny PyAny` convert the plain operand
through `PyToValue` inside the instance, so `boxed + 1` elaborates with the literal left as an
`Int` in the source.

## The cost

`PyAny` is not a commutative ring and carries no order, so `ring`, `linarith`, and the project's
`taste?` automation have nothing to apply to a boxed expression. The code generator records
this: a boxed definition is tagged `@[simp]` alone, while one with concrete parameter types is
tagged `@[simp, taste_ingr]` and so participates in automatic contract discharge.

## Reasoning through the box

A boxed value is reached by case analysis. The `pyany_cases` tactic, defined in
`PastaLean/PyAPI/PyAnyProof.lean`, runs `rcases` on each named `PyAny` value with the pattern
`int | bool | str | float | list | _`, so the five constructors the operators support become
named goals and the remaining four — `dict`, `tuple`, `set`, `obj` — plus `none` collapse into
one wildcard arm. Each field reuses the original variable name, so in the `int` leaf the
hypothesis reads `a : ℤ` and in the `float` leaf `a : ℚ`.

The tactic then runs a `simp` set that unfolds `+ₚ`, `-ₚ` and `*ₚ` into `PyAny.add`, `PyAny.sub`
and `PyAny.mul` and reduces the dispatch. The tag-mismatch leaves fold to `.none` on both sides
of the goal and close by reduction; what survives is each supported leaf reduced to its
underlying operation on `Int`, `Rat`, `String` or `List`. The unfolding lemmas are deliberately
not marked `@[simp]`, so no other proof rewrites `+ₚ` by accident.

Closing the surviving leaves takes Mathlib automation. `grind` handles them, and the explicit
spelling the tactic's own documentation gives is
`first | rfl | (push_cast; ring) | simp [String.append_assoc, List.append_assoc]`, where
`push_cast` reconciles the `Int → Rat` promotion in the mixed numeric cases and the two `_assoc`
lemmas close the `str` and `list` leaves. `pyany_cases` with no arguments splits every `PyAny`
value in the local context.

# Why it is this way

Lean demands a type for every binder, and some Python functions genuinely have no single one.
Refusing to translate them would make the tool useless on ordinary code; inventing a type would
make the translation unfaithful. Boxing is the remaining choice, kept deliberately narrow:
inference runs first and resolves what it can, so the box holds only the residue, and a linter
warns at each boxed binder in prove mode.

Two narrower fallbacks take precedence wherever they apply. A slot that is a value or `None`
becomes [`Option T`](REL/language/types/optional/), which keeps the payload's type visible. A
name rebound at a new type in straight-line code is
[versioned instead of boxed](REL/language/types/type-mutation/), giving each version a concrete
type. A boxed binder is what remains after both, and the usual way to remove one is to add the
annotation that tells inference which type was meant.
