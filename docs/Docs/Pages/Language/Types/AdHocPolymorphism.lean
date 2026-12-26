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

namespace Docs.Pages.Language.Types.AdHocPolymorphism

#doc (Manual) "One syntax, several semantics" =>
%%%
tag := "types-ad-hoc-polymorphism"
%%%

Python spells several unrelated operations with one name. The translation recovers the difference
through Lean typeclasses: one class per Python surface operation, one instance per runtime type
that supports it.

# Example

```python
def join(left: str, right: str) -> str:
    return left + right


def add(left: int, right: int) -> int:
    return left + right


def sizes(words: list[str], counts: dict[str, int]) -> int:
    return len(words) + len(counts)
```

```lean
def join := fun (left : String) ↦ fun (right : String) ↦ left +ₚ right

def add := fun (left : Int) ↦ fun (right : Int) ↦ left +ₚ right

def sizes := fun (words : List String) ↦ fun (counts : Std.HashMap String Int) ↦
  PastaLean.pyLen words +ₚ PastaLean.pyLen counts
```

The bodies of `join` and `add` are textually identical. `join` elaborates through the `String`
instance to `String.append`; `add` elaborates through the `Int` instance to integer addition. In
`sizes`, {name}`PastaLean.pyLen` is applied to a `List String` and to a
`Std.HashMap String Int`, resolving to a different instance each time, and the two results —
both `Int` — are added by the numeric instance.

Five protocols dispatch inside one small function:

```python
def report(words: list[str], table: dict[str, int], text: str) -> int:
    total = 0
    if "a" in text:
        total = total + 1
    if words:
        total = total + len(words)
    for key in sorted(table):
        total = total + table[key]
    return total
```

```lean
def report := fun (words : List String) ↦ fun (table : Std.HashMap String Int) ↦ fun (text : String) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      if h_1 : PastaLean.pyContains text "a" then
        total := total +ₚ (1 : Int)
      if h_2 : PastaLean.pyTruthy words then
        total := total +ₚ PastaLean.pyLen words
      for key in (PastaLean.pyIter (PastaLean.pySort table)) do
        total := total +ₚ table⦋key⦌
      return total)
```

`in` on a string is a substring test, `if words:` is emptiness, `len` is an element count,
`sorted` on a dictionary yields its sorted keys, and `table[key]` is a hash lookup that raises
`KeyError` when the key is absent. The code generator emitted {name}`PastaLean.pyContains`,
{name}`PastaLean.pyTruthy`, {name}`PastaLean.pyLen`, {name}`PastaLean.pySort` and
{name}`PastaLean.pyGetItem` without consulting any of those types; instance search picked the
five behaviours from the binder types.

# What happens

CPython chooses between the behaviours of an overloaded name at runtime, by asking the operand
for the corresponding dunder method: `__add__`, `__len__`, `__contains__`, `__bool__`. Lean
resolves the same choice statically, during elaboration, by typeclass instance search. Each
dunder protocol PastaLean supports becomes one Lean class in
`PastaLean/PyAPI/CommonProtocols/`, with one file per protocol.

## The shape of a protocol

{name}`PastaLean.pyLen` is the smallest complete example. `PastaLean/PyAPI/CommonProtocols/Length.lean`
declares the class, the public function the code generator targets, and one instance per runtime
type:

```leanRaw
class PyLen (α : Type) where
  pyLen : α → Int

/-- Dispatch `len`-style queries through the `PyLen` typeclass. -/
def pyLen {α : Type} [PyLen α] (x : α) : Int :=
  PyLen.pyLen x

/-- Lists use their element count as Python length. -/
instance : PyLen (List α) where
  pyLen xs := xs.length

/-- Strings use their Lean string length as Python length. -/
instance : PyLen String where
  pyLen s := s.length

/-- Hash maps use their number of stored key-value pairs as Python length. -/
instance [BEq α] [Hashable α] : PyLen (Std.HashMap α β) where
  pyLen m := m.size
```

The result type is `Int`, matching Python's `len`, whose value is compared against and subtracted
from other `int`s without underflowing. Adding a container to the language means
adding an instance to this file; the code generator is not touched, since it already emits the
one name `pyLen`.

Instances also compose over type constructors. A nullable value measures its payload, and the
empty case reproduces the CPython error:

```leanRaw
instance {α : Type} [PyLen α] : PyLen (Option α) where
  pyLen
    | some x => pyLen x
    | none   => PastaLean.pyPanic "TypeError: object of type 'NoneType' has no len()"
```

{name}`PastaLean.pyPanic` is the runtime's error form for a Python exception raised from pure
code. It evaluates to the type's `default`, and it records the message in the error log that
[refute](REL/refute/) reads, so the `TypeError` is observable rather than silent.

Tuples need a second class, because the length of a tuple does not depend on what the slots
hold. A Python n-tuple is a right-nested Lean product, and the arity is read off that structure:

```leanRaw
class PyTupleArity (α : Type) where
  arity : Nat

/-- The recursive case must out-prioritise the pair base and must require a PRODUCT tail, or
`(a, (b, c))` would match the base and measure 2. -/
instance (priority := 1100) {α β γ : Type} [t : PyTupleArity (β × γ)] :
    PyTupleArity (α × (β × γ)) where
  arity := 1 + t.arity

instance {α β : Type} : PyTupleArity (α × β) where
  arity := 2

instance {α β : Type} [t : PyTupleArity (α × β)] : PyLen (α × β) where
  pyLen _ := t.arity
```

Counting structurally makes a heterogeneous tuple measurable. `len((1, "a"))` is `2` even though
`(1, "a")` has no `PyIterable` instance, since iteration would have to produce one element type
and these two slots disagree.

## Result types are output parameters

A protocol whose result type varies per instance carries that type as an `outParam` class
parameter. `PyGetItem` carries the index type and the element type that way:

```leanRaw
class PyGetItem (α : Type) (ι : outParam Type) (β : outParam Type) where
  getItem : α → ι → β

def pyGetItem {α ι β : Type} [PyGetItem α ι β] (c : α) (i : ι) : β :=
  PyGetItem.getItem c i

notation:max c "⦋" i "⦌" => pyGetItem c i
```

An `outParam` is solved by instance search from the container type, so `pyGetItem table key`
reduces to a term of type `Int` as soon as `table : Std.HashMap String Int` is known. The
alternative encoding, an associated-type field such as `inst.Value`, leaves the result as a
projection that never reduces. Every later instance search on that result — `PyPrintable` to
print it, `PyHAdd` to add it — then becomes stuck, and elaboration fails with
`typeclass instance problem is stuck`. `PySort`, `PyPop`, `PyContains` and `PyIterable` carry
their element types for the same reason, each with a comment in its file recording it.

`PyContains` shows what the choice also costs. Writing the element type as an `outParam` pins
the second argument from the first, which is what makes `x in xs` type-check when `x` is an
otherwise unconstrained lambda parameter that would default to `ℚ`. The consequence is that each
container has exactly one element type for membership purposes.

## The family

Each file under `PastaLean/PyAPI/CommonProtocols/` holds one class, the public function, and its
instances.

* `PyLen` gives {name}`PastaLean.pyLen` for `len(x)`.
* `PyIterable` gives {name}`PastaLean.pyIter` for `for x in xs` and for comprehensions.
* `PyGetItem` gives {name}`PastaLean.pyGetItem` for `x[i]`, and `PySetItem` gives
  {name}`PastaLean.pySetItem` for `x[i] = v`.
* `PyContains` gives {name}`PastaLean.pyContains` for `v in x`.
* `PyTruthy` gives {name}`PastaLean.pyTruthy` for `if x:`, `while x:` and `not x`.
* `PySort` gives {name}`PastaLean.pySort` for `sorted(x)`.
* `PyPop` gives {name}`PastaLean.pyPop` for `x.pop(k)`.
* `PyIsNone` gives {name}`PastaLean.pyIsNone` for `x is None`.

`PyCount`, `PyFind`, `PyIndex`, `PyReversible`, `PyClear`, `PyRemove`, `PyUpdate`, `PyBool`,
`PyDelItem`, `PyModifyItem`, `PyItems`, `PyKeys`, and the `PyStdAny`/`PyAll` pair behind `any`
and `all` complete the directory.

Two of them say something about Python that is easy to miss. `PyIterable String String` makes
iterating a string yield one-character strings, because Python has no character type, which keeps
a loop variable usable with string literals and string methods. `PyTruthy Bool` is the identity,
so wrapping an already-boolean comparison in `pyTruthy` changes nothing and the code generator
can wrap every condition unconditionally.

## From a Python name to a runtime function

Two tables connect Python's spelling to these functions. Builtins go through
`pythonBuiltinMap?` in `PastaLean/PyAPI/BuiltinRegistry.lean`:

```leanRaw
def pythonBuiltinMap? (name : String) : Option Lean.Name :=
  match name with
  | "len" => some ``pyLen
  | "sorted" => some ``pySort
  | "zip" => some ``pyZip
  | "enumerate" => some ``pyEnumerate
  | "sum" => some ``pySum
  | "min" => some ``pyMin
  | "max" => some ``pyMax
  ...
```

Methods go through `pythonMethodMap?` in `PastaLean/Attributes.lean`, which maps
`"split"` to `pyStringSplit`, `"append"` to `pyAppend`, `"items"` to `pyItems`, and so on for
around sixty names. Both tables are dispatch glue and hold no implementations; a method that
lowers to a protocol function such as `pyLen` or `pyContains` is wired through builtin or
operator lowering instead.

A builtin stays out of `pythonBuiltinMap?` when it affects evaluation order, effects, or how its
arguments are read. `print` and `input` have their own lowering under `PyGens/Calls/` for that
reason. A handful of names appear in both places: `int`, `str`, `map`, `filter` and `list` have
dedicated lowering for a direct call, and their registry entries are what makes them usable as
first-class callables, as in `map(int, xs)`.

Operators resolve through a parallel family of classes, {lean}`PastaLean.PyHAdd` and its
siblings, described under [numbers](REL/language/data/numbers/).

# Why it is this way

Dispatching at runtime would mean boxing every operand so that a tag was available to inspect,
which is the [PyAny](REL/language/types/pyany/) fallback and which costs provability. Resolving
the same dispatch statically keeps `add` a function on `Int` that `ring` and `omega` reason
about, and keeps `join` a function on `String` that the string lemmas apply to. In `report` the
`+ₚ` chain reduces to `Int` addition, so a contract about `total` is an ordinary arithmetic goal.

Keeping each protocol in its own file with its own class fixes where a question is answered. A
new Python behaviour is a new instance in `PyAPI/`; a new decision about which syntax to emit is
a change in `PyGens/`. The code generator emits one name per Python operation and never learns
the type it is applied to, which is why adding `collections.deque` or a user container to the
language does not require touching code generation at all.
