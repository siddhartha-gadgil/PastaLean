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

namespace Docs.Pages.Language.Operators

#doc (Manual) "Operators" =>
%%%
tag := "operators"
%%%

Every Python operator lowers to one fixed Lean name, and a typeclass instance decides what that
name means for the pair of operand types it was handed. `a + b` is integer addition, string
concatenation, list concatenation and list-with-float widening in Python; in the generated Lean it
is `a +ₚ b` in all four cases, and instance resolution picks the behaviour.

# Example

```python
def score(hits: int, passed: bool) -> int:
    return hits + passed


def summary(name: str, hits: int, total: int) -> str:
    rate = hits / total
    return name + ": " + str(rate)


def merged(left: list[int], right: list[int]) -> list[int]:
    return left + right
```

```lean
def score := fun (hits : Int) ↦ fun (passed : Bool) ↦ hits +ₚ passed

def summary := fun (name : String) ↦ fun (hits : Int) ↦ fun (total : Int) ↦
  let rate := hits /ₚ total
  name +ₚ ": " +ₚ PastaLean.pyStr rate

def merged := fun (left : List Int) ↦ fun (right : List Int) ↦ left +ₚ right
```

Three unrelated meanings of `+`, one operator in the output. `hits +ₚ passed` adds an `Int` to a
`Bool` and gives an `Int`, because Python's `bool` is an `int`. `name +ₚ ": "` concatenates
strings. `left +ₚ right` concatenates lists, and would be pointwise addition if the instance below
did not override it. The result type of each is fixed by the operands, which is why the function
bodies carry no type annotation at all.

# What happens

## One name per operator

The whole operator table is a line apiece, in `binOpApplyTerm` in
`PastaLean/PyGens/Basic.lean`:

```leanRaw
  | "add" => `($leftCode +ₚ $rightCode)
  | "sub" => `($leftCode -ₚ $rightCode)
  | "mul" => `($leftCode *ₚ $rightCode)
  | "div" =>
      match ← getNumericMode with
      | .approx => `(PastaLean.pyTrueDiv $leftCode $rightCode)
      | .exact => `($leftCode /ₚ $rightCode)
  | "floordiv" => `(PastaLean.pyFloorDiv $leftCode $rightCode)
  | "pow" => `($leftCode ^ₚ $rightCode)
  | "mod" => `($leftCode %ₚ $rightCode)
  | "bitand" => `(PastaLean.pyBitAnd $leftCode $rightCode)
  | "bitor" => `(PastaLean.pyBitOr $leftCode $rightCode)
  | "bitxor" => `(PastaLean.pyBitXor $leftCode $rightCode)
  | "lshift" => `(PastaLean.pyShiftLeft $leftCode $rightCode)
  | "rshift" => `(PastaLean.pyShiftRight $leftCode $rightCode)
```

The code generator never looks at the operand types. It cannot: types are inferred on the Lean
side, and the same Python expression may be reached with different ones. Pushing the whole decision
into instance resolution means a new operand type is a new instance in `PyAPI/Operators.lean` and
nothing in `PyGens/` changes. The one operator missing from the table is `@`, matrix
multiplication, which has no instance and no case; see [Known gaps](REL/known-gaps/).

## The operator classes

Each operator in the first group is notation for a class that takes both operand types and carries
the result type as an `outParam`.

```leanRaw
@[grind]
class PyHAdd (α β : Type) (γ : outParam Type) where
  hAdd : α → β → γ

infixl:65 " +ₚ " => PyHAdd.hAdd
```

The `outParam` is the load-bearing part. It makes elaboration bottom up: Lean resolves the
instance from the two operands it already knows and reads the result type off the instance it
found. Without it the result type would be an ordinary parameter, and Lean would need the
surrounding context to tell it what `a +ₚ b` should produce — which is exactly the information
generated code does not have.

The classes are `PyHAdd`, `PyHSub`, `PyHMul`, `PyHDiv`, `PyModulo` and `PyHPow` for the
arithmetic operators, `PyFloorDiv` for `//`, and `PyBitAnd`, `PyBitOr`, `PyBitXor`, `PyShiftLeft`
and `PyShiftRight` for the bit operations. They all have this shape.

## Where Lean already agrees

Most of Python's arithmetic is Lean's arithmetic. A single generic instance per operator says so.

```leanRaw
@[default_instance]
instance {α β γ} [HAdd α β γ] : PyHAdd α β γ where
  hAdd := HAdd.hAdd
```

Everything else in the file is an instance written because Lean disagrees with Python, or because
Lean has no heterogeneous instance for that pair at all. The generic fallback is the reason the
file is a few hundred lines rather than a few thousand.

It is also a hazard, because Lean sometimes has an instance that is not the one Python means.
Mathlib defines a pointwise `Add (List α)`, under which `[1, 2] + [3, 4]` is `[4, 6]`. The
fallback would find it, and the answer would be silently wrong while elaborating cleanly.

```leanRaw
/-- Python list `+` CONCATENATES. Without this, the generic `[HAdd α β γ]` instance resolves to
Mathlib's *pointwise* `Add (List α)` (`[1,2]+[3,4] = [4,6]`) — silently wrong; hence high priority. -/
instance (priority := high) {α : Type} : PyHAdd (List α) (List α) (List α) where
  hAdd := (· ++ ·)
```

## The numeric hierarchy

Python stacks its numeric types: a `bool` is an `int`, and an `int` widens to a `float` the moment
one appears. The transpiler models the hierarchy as instances for each mixed pair, each one
coercing up to the wider type.

```leanRaw
/-- Python's `bool` is an `int`: `True + 1 = 2`. Lets the common `cnt += a > b` idiom lower. -/
def pyBoolToInt (b : Bool) : Int := if b then 1 else 0

instance (priority := high) : PyHAdd Int Bool Int where hAdd a b := a + pyBoolToInt b
instance (priority := high) : PyHAdd Bool Int Int where hAdd a b := pyBoolToInt a + b
instance (priority := high) : PyHAdd Bool Bool Int where hAdd a b := pyBoolToInt a + pyBoolToInt b
```

`True + True` is `2` in Python and `2` in the Lean, and the common counting idiom `cnt += a > b`
lowers without a cast. The same three instances exist for `*ₚ`, and the bitwise classes carry
their own, since on two `bool`s Python's `&` and `|` are the boolean connectives and return a
`bool`, while a mixed `bool`/`int` pair coerces and returns an `int`.

Widening to a float is the next step up, and it is the one place the two twins differ. In the twin
you prove about a Python `float` is Lean's `Rat`; in the twin you run it is `Float`. Division is
always widening, since Python's `/` yields a float even for two integers:

```leanRaw
@[default_instance 10001]
instance (priority := high) : PyHDiv Int Int Rat where
  hDiv := fun a b => (a : Rat) / (b : Rat)

instance (priority := high) : PyHDiv Rat Int Rat where hDiv := fun a b => a / (b : Rat)
instance (priority := high) : PyHDiv Int Rat Rat where hDiv := fun a b => (a : Rat) / b
```

This is why `rate` in the example above is a `Rat` and not an `Int`, with nothing in the Python
saying so. The number types themselves, and the reason exact rationals are the provable choice,
are on [Numbers and coercion](REL/language/data/numbers/).

## Concatenation and repetition

`+` is also Python's sequence concatenation and `*` its sequence repetition, so the same two
classes carry the non-numeric cases. String indexing can yield a `Char`, so the `Char` mixes are
there to keep `word[i] + rest` a `String`.

```leanRaw
instance : PyHAdd String String String where
  hAdd := String.append

instance : PyHAdd String Char String where
  hAdd := fun s c => s ++ c.toString

instance : PyHAdd Char Char String where hAdd := fun a b => a.toString ++ b.toString
instance : PyHAdd Char String String where hAdd := fun c s => c.toString ++ s
```

Repetition accepts the count on either side, and a non-positive count gives an empty result, as in
Python.

```leanRaw
instance : PyHMul String Int String where
  hMul := fun s n =>
    if n < 0 then
      ""
    else
      String.intercalate "" (List.replicate n.toNat s)

instance {α : Type} : PyHMul (List α) Int (List α) where
  hMul := fun xs n => pyListRepeat xs n

instance {α : Type} : PyHMul Int (List α) (List α) where
  hMul := fun n xs => pyListRepeat xs n
```

{name}`PastaLean.pyListRepeat` exists as a plain function and not only as an instance because of
the `[0] * n` idiom. For a list *literal* operand the generator targets the function directly, so
the result is concretely `List α` even while `α` is still unresolved; going through the
`outParam` operator would leave the whole list type postponed, which then stalls the `pyIter` or
`pySetItem` that follows on a placeholder whose element type is only pinned by a later assignment.

## When the operand type is not known yet

The instances carry two different priorities, and they order two different searches.
`priority := high` orders resolution for operands whose types are already known. `@[default_instance]`
orders the fallback Lean applies when an operand type is still a metavariable, which happens
whenever a lambda binder has not been constrained yet — a comprehension body being the common case.

```leanRaw
@[default_instance]
instance (priority := high) : PyHAdd Rat Rat Rat where
  hAdd := fun a b => (a : Rat) + (b : Rat)

-- Keep `Int + Int = Int` (Python semantics) even when the operands are still metavariables at
-- elaboration (e.g. `[x + y for x in xs for y in ys]` over `List Int`). Without this, the
-- `Rat` defaulting above coerces both operands to `ℚ`, which then forces the iterable's element
-- type to `ℚ` and fails (the rat-default-instance hazard).
@[default_instance 10001]
instance (priority := high) : PyHAdd Int Int Int where
  hAdd := fun a b => a + b
```

The `Rat` default is what lets `0.5` elaborate against an unconstrained operand. The `Int` default
at the higher number 10001 overrides it for a genuinely integral sum. The mixed `Rat`/`Int`
instances are deliberately left plain: defaulting them would pin an unconstrained left operand to
`Rat` and break an integer-only follow-up such as `pyFloorDiv (ok +ₚ ng)`.

## Floor division and modulo

Two operators do not go through notation at all, because the name must be stable for the type
checker and the proof layer to talk about. `//` emits {name}`PastaLean.pyFloorDiv`, since Python's
`//` rounds toward negative infinity while Lean's `Int` division truncates toward zero, and the two
disagree on every negative operand.

```leanRaw
class PyFloorDiv (α β : Type) (γ : outParam Type) where floorDiv : α → β → γ

instance : PyFloorDiv Int Int Int where
  floorDiv a b := if b == 0 then PastaLean.pyPanic "ZeroDivisionError: integer division or modulo by zero" else Int.fdiv a b

instance : PyFloorDiv Float Float Float where floorDiv := pyFloatFloorDivPy
instance : PyFloorDiv Rat Rat Rat where floorDiv a b := if b == 0 then a else ((⌊a / b⌋ : Int) : Rat)
```

`Int.fdiv` is Lean's flooring division, so `(-7) // 2` is `-4` as in CPython. Python applies `//`
to floats as well as integers, so each pair is spelled out.

`%` floors the same way, and its sign follows the divisor rather than the dividend.

```leanRaw
def pyMod (a b : Int) : Int :=
  if b == 0 then
    pyRaiseOr "ZeroDivisionError: integer modulo by zero" a
  else
    let r := a % b
    if (r < 0 && b > 0) || (r > 0 && b < 0) then
      r + b
    else
      r

/-- Python `%` on rationals: the result takes the *divisor's* sign (`a - b·⌊a/b⌋`), unlike Lean's
truncating `%`. So `(-5.5 : ℚ) % 2 = 0.5`. -/
def pyRatMod (a b : Rat) : Rat := if b == 0 then a else a - b * ((⌊a / b⌋ : Int) : Rat)
```

A zero divisor is an exception in Python and {name}`PastaLean.pyPanic` in the runtime, which
evaluates to the result type's default while recording the error kind so that
[refute](REL/refute/) can see it. Float division carries the same rule even though IEEE would
produce an infinity: {name}`PastaLean.pyFloatDiv` panics with a `ZeroDivisionError` of its own.

## Exponentiation

`**` is the operator whose result type varies most, because a fractional exponent is a root.

```leanRaw
/-- Python `a ** b` on integers, e.g. `2 ** n`. Lean has no `HPow Int Int Int` (a negative
exponent would be a rational), so we raise to `b.toNat`. -/
@[default_instance]
instance (priority := high) : PyHPow Int Int Int where
  hPow := fun a b => a ^ b.toNat

instance (priority := high) : PyHPow Int Float Float where
  hPow := fun a b => pyFloatPow (pyIntToFloat a) b

-- In exact mode a literal like `0.5` is a `Rat`, so `n ** 0.5` is `Int ^ Rat` — a root, which is
-- irrational, so the provable type is noncomputable `ℝ` (via `rpow`), NOT `Float`.
noncomputable instance (priority := high) : PyHPow Int Rat Real where
  hPow := fun a b => Real.rpow (a : ℝ) (b : ℝ)
```

`n ** 0.5` is therefore `Real` in the provable twin and `Float` in the runnable one, and the
provable declaration becomes `noncomputable`. A negative integer exponent is taken as `b.toNat`,
which is zero; that is a divergence from CPython rather than a modelled behaviour.

## Bitwise operators and set operations

`&`, `|` and `^` are integer bit operations and also Python's binary set operations, so the
operand type selects the meaning. The `Int` instances model Python's unbounded two's complement,
under which `-1 & 15` is `15`.

```leanRaw
/-- Apply a `Nat` bitwise op with Python's arbitrary-precision two's-complement semantics. Python
integers are unbounded, so a FIXED width is wrong: a non-negative result ≥ 2^63 would be re-signed to a
negative (`reduce(or_, big)` → `-1`) and anything wider than the width truncates. Instead pick a width
`w` STRICTLY larger than either operand's magnitude. -/
private def pyTwosComp (f : Nat → Nat → Nat) (a b : Int) : Int :=
  let w := (max a.natAbs b.natAbs).log2 + 2      -- 2^(w-1) > max magnitude
  let width : Int := 2 ^ w
  let r := f (a % width).toNat (b % width).toNat
  if r ≥ 2 ^ (w - 1) then (r : Int) - width else (r : Int)

instance : PyBitAnd Int Int Int where bitAnd := pyTwosComp Nat.land
instance : PyBitOr Int Int Int where bitOr := pyTwosComp Nat.lor
instance : PyBitXor Int Int Int where bitXor := pyTwosComp Nat.xor
```

A fixed 64-bit width would be wrong twice over: a non-negative result of `2 ^ 63` or more would be
re-signed to a negative, and an operand wider than the width would be truncated. The set-valued
instances for the same three classes are in `PyAPI/Sets.lean`, where `&` is intersection, `|` is
union and `^` is symmetric difference; see [Sets](REL/language/data/sets/).

## Mixed pairs through PyNumJoin

Writing out every mixed numeric pair once per operator is what `PyNumJoin` removes. It names the
common result type of mixing two numeric types, together with the two coercions into it, and one
generic instance per operator derives the rest.

```leanRaw
class PyNumJoin (α β : Type) (γ : outParam Type) where
  coeL : α → γ
  coeR : β → γ

instance (priority := low) {α β γ} [j : PyNumJoin α β γ] [Add γ] : PyHAdd α β γ where
  hAdd a b := j.coeL a + j.coeR b
instance (priority := low) {α β γ} [j : PyNumJoin α β γ] [Div γ] : PyHDiv α β γ where
  hDiv a b := j.coeL a / j.coeR b
```

These are low priority and never defaults, so the tuned homogeneous cases still win and
`PyNumJoin` fires only for a genuinely mixed concrete pair that nothing above covers. Note that it
derives `+ - * /` alone, which is why every `//` pair is written out by hand.

## Comparisons and unary operators

Comparisons do not go through this machinery. Python's `==`, `<` and `<=` agree with Lean's on the
types the transpiler models, so they lower to Lean's own operators, with `decide` turning the
resulting `Prop` into the `Bool` that Python code expects. A chained comparison expands into the
short-circuiting form, so each operand is still compared once:

```python
def in_range(lo: int, x: int, hi: int) -> bool:
    return lo < x < hi
```

```lean
def in_range := fun (lo : Int) ↦ fun (x : Int) ↦ fun (hi : Int) ↦
  if PastaLean.pyTruthy (decide (lo < x)) then decide (x < hi) else decide (lo < x)
```

`in` and `not in` lower to {name}`PastaLean.pyContains`, which is a protocol over containers
rather than an operator class. The unary operators are a four-line table of their own: `not x` is
`! x`, `-x` is `- x`, `+x` is `x`, and `~x` is `- x - 1`, Python's bitwise complement on an
unbounded integer.

Augmented assignment reuses all of the above. `x += y` is lowered to an assignment of `x +ₚ y`, so
`+=` on a list concatenates and `+=` on a counter adds, for the same reason the plain operators do;
see [Augmented assignment](REL/language/statements/augmented-assignment/).

# Why it is this way

The alternative is a single Python value type — one Lean inductive with a constructor per Python
type, and operators defined by matching on the constructors. That design makes `+` a total
function with no instance resolution at all, and it is what most Python semantics in a proof
assistant look like.

It is rejected here because of what it does to proofs. Under a universal value type every number
in every goal is wrapped, every lemma needs an unwrapping side condition, and no Mathlib lemma
about `Int` or `Rat` applies without a bridge. Keeping `Int` as `Int` means `omega`, `ring` and
`linarith` work on arithmetic goals directly, and the cost is moved to elaboration time, where a
missing instance is an error the transpiler reports rather than a proof obligation the user
inherits.

The cost is real. Instance resolution can fail on a program CPython runs happily, usually a
genuinely heterogeneous container that the type inference could not pin to one element type; the
answer there is the boxed [PyAny](REL/language/types/pyany/), which is the universal value type,
used only where it is needed. Note also that a wrong instance is worse than a missing one, since
it elaborates: the pointwise `Add (List α)` above is the reason several instances carry
`priority := high` with a comment explaining what they are displacing.
