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

namespace Docs.Pages.Language.Data.Slicing

#doc (Manual) "Slicing" =>
%%%
tag := "data-slicing"
%%%

Every slice emits one call, {name}`PastaLean.pySlice`, with its three bounds wrapped in
`Option`; the container's instance decides what the slice of that container is.

# Example

```python
def tail(values: list[int]) -> list[int]:
    return values[1:]


def opening(name: str, width: int) -> str:
    return name[:width]


def backwards(name: str) -> str:
    return name[::-1]


def last(values: list[int]) -> int:
    return values[-1]
```

```lean
def tail := fun (values : List Int) ↦ PastaLean.pySlice values (some (1 : Int)) none none

def opening := fun (name : String) ↦ fun (width : Int) ↦ PastaLean.pySlice name none (some width) none

def backwards := fun (name : String) ↦ PastaLean.pySlice name none none (some (-(1 : Int)))

def last := fun (values : List Int) ↦ values⦋(-1 : Int)⦌
```

The four emitted calls differ only in which arguments are `some`. `tail` slices a list and
`opening` slices a string, and the two lines are the same shape, because the type of the first
argument is the only thing that distinguishes them.

# What happens

## One class, one instance per container

```leanRaw
/-- Python slicing `c[lo:hi:step]` over the types that support it. Both lists and strings slice,
and codegen cannot tell which a value is (e.g. `a[1:]` where `a` is a parameter), so it targets
the single name `pySlice` and the instance is chosen by the value's type — a `String` slices to a
`String`, a `List` to a `List`. The `step` is carried so `a[::-1]`/`a[::2]` work. -/
class PySlice (α : Type) where
  slice : α → Option Int → Option Int → Option Int → α

def pySlice {α : Type} [PySlice α] (c : α) (lo hi step : Option Int) : α :=
  PySlice.slice c lo hi step

instance {β : Type} : PySlice (List β) where
  slice xs lo hi step := pyListSliceStep xs lo hi step

instance : PySlice String where
  slice s lo hi step := pyStringSliceStep s lo hi step
```

`PySlice`, declared in `PastaLean/PyAPI/Core.lean`, has no `outParam` result type, because a
slice of a container is a container of the same type. The `Array` instance in
`PastaLean/PyAPI/Arrays.lean` converts through `List`, so slicing is the one operation an
array-backed variable does not accelerate.

The generator emits the same call whatever is being sliced, and this matters more than it first
appears. At the point the syntax is produced, the generator often cannot tell what `values[1:]`
is slicing — `values` may be a bare parameter whose type the Lean elaborator has not yet
settled. Committing to `pyListSlice` or `pyStringSlice` would require knowing. Emitting
`pySlice` defers the question to instance resolution, which happens after the types are known.

## What the bounds do

{name}`PastaLean.pyListSliceStep` implements CPython's clamping, and
{name}`PastaLean.pyStringSliceStep` is that function applied to `s.toList`.

```leanRaw
def pyListSliceStep {α : Type} (xs : List α) (start stop step : Option Int) : List α :=
  let len : Int := xs.length
  let s : Int := step.getD 1
  if s == 0 then pyPanic "ValueError: slice step cannot be zero"
  else
    let arr := xs.toArray
    let clampPos (i : Int) : Int := if i < 0 then max 0 (len + i) else min i len
    let clampNeg (i : Int) : Int := if i < 0 then max (-1) (len + i) else min i (len - 1)
    let lo : Int := if s > 0 then (match start with | none => 0 | some i => clampPos i)
                    else (match start with | none => len - 1 | some i => clampNeg i)
    let hi : Int := if s > 0 then (match stop with | none => len | some i => clampPos i)
                    else (match stop with | none => -1 | some i => clampNeg i)
    let rec go (idx : Int) (fuel : Nat) (acc : List α) : List α :=
      match fuel with
      | 0 => acc.reverse
      | fuel + 1 =>
        let onSide := if s > 0 then idx < hi else idx > hi
        if onSide && idx ≥ 0 && idx < len then
          match arr[idx.toNat]? with
          | some x => go (idx + s) fuel (x :: acc)
          | none => acc.reverse
        else acc.reverse
    go lo (xs.length + 1) []
```

The two clamping functions are where the sign of the step is paid for: a forward slice clamps
its bounds into the interval from zero to the length, and a backward slice clamps into the
interval from minus one to the length minus one, so `xs[::-1]` starts at the last position and
stops one before the first. A step of zero is a `ValueError` in Python and a
{name}`PastaLean.pyPanic` here. The `fuel` argument makes the walk structurally recursive, with
one more unit than the length, which is enough for any slice of the list.

A single negative index is not a slice at all. `values[-1]` emits `values⦋(-1 : Int)⦌`, the
ordinary `pyGetItem`, and that path does raise on a list that is too short.

## Slice assignment

`xs[start:stop] = repl` is {name}`PastaLean.pySliceSet`, which splices a replacement of any
length into the clamped segment, and an extended form handles a step.

```leanRaw
def pySliceSet {α : Type} (xs : List α) (start stop : Option Int) (repl : List α) : List α :=
  let len := xs.length
  let s : Nat := match start with
    | some i => if i < 0 then (max 0 (len + i)).toNat else min len i.toNat
    | none => 0
  let e : Nat := match stop with
    | some i => if i < 0 then (max 0 (len + i)).toNat else min len i.toNat
    | none => len
  let e := max s e
  xs.take s ++ repl ++ xs.drop e
```

{name}`PastaLean.pySliceSetStep` covers `xs[::2] = …` and `xs[1::2] = …` by writing successive
elements of the replacement at `start`, `start + step`, and so on. It is defined for a positive
step; a non-positive step returns the list unchanged, which is a gap rather than Python's
behaviour.

# Why it is this way

Python's slice is total where its index is partial: `values[5:9]` on a list of three elements is
the empty list, while `values[5]` is an `IndexError`. The runtime keeps that asymmetry, so a
clamping slice is not a convenience added to the model but the behaviour being modelled.

Carrying the bounds as `Option Int` rather than filling in defaults preserves the distinction
Python itself draws. The default start depends on the sign of the step — zero when stepping
forward, the last position when stepping backward — so a generator that substituted a concrete
`0` for an omitted start would have to know the step's sign, and would be wrong whenever the
step is a variable. `none` says what the source said, and the runtime resolves it with the step
in hand.

Dispatching through a typeclass instead of selecting a function in the generator is the division
of labour the whole translation follows: the generator decides syntax, and the instances hold
the type knowledge. A slice is the clearest case, since the same three bracketed bounds mean one
thing over text and another over a sequence.
