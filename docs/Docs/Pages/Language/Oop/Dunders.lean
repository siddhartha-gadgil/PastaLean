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

namespace Docs.Pages.Language.Oop.Dunders

#doc (Manual) "Operators and dunder methods" =>
%%%
tag := "oop-dunders"
%%%

A dunder method becomes an instance of the typeclass that Lean's notation for that operation
resolves through, so `a + b` on your class elaborates to your `__add__` and `print(v)` reaches
your `__str__`.

# Example

```python
class Vec:
    def __init__(self, x: int, y: int):
        self.x = x
        self.y = y

    def __add__(self, other: "Vec") -> "Vec":
        return Vec(self.x + other.x, self.y + other.y)

    def __eq__(self, other: "Vec") -> bool:
        return self.x == other.x and self.y == other.y

    def __lt__(self, other: "Vec") -> bool:
        return self.x < other.x

    def __str__(self) -> str:
        return "Vec"
```

```leanRaw
structure Vec where
  x : Int
  y : Int
  deriving Inhabited, Repr

def Vec.__add__ := fun (self : Vec) ↦ fun (other : Vec) ↦
  Vec.new (self.x +ₚ other.x) (self.y +ₚ other.y)

instance : PastaLean.PyHAdd Vec Vec Vec where hAdd := Vec.__add__

def Vec.__eq__ := fun (self : Vec) ↦ fun (other : Vec) ↦
  if PastaLean.pyTruthy (self.x == other.x) then self.y == other.y else self.x == other.x

instance : BEq Vec where beq := Vec.__eq__

def Vec.__lt__ := fun (self : Vec) ↦ fun (other : Vec) ↦ decide (self.x < other.x)

instance : LT Vec :=
  ⟨fun a b => Vec.__lt__ a b = true⟩

instance : DecidableRel (α := Vec) (· < ·) := fun a b => inferInstanceAs (Decidable (Vec.__lt__ a b = true))

instance : Ord Vec :=
  ⟨fun a b => if Vec.__lt__ a b then .lt else if Vec.__lt__ b a then .gt else .eq⟩

instance : PastaLean.PyPrintable Vec where pyStringify := fun (self : Vec) ↦ "Vec"
```

The `deriving` clause lists `Inhabited, Repr` and stops there: `BEq` is absent because `__eq__`
provided it. The `and` in `__eq__` has become the short-circuiting `if`, as it does anywhere
else.

# What happens

Each recognised dunder is emitted twice: as an ordinary function in the class namespace, under
its Python name, and as the instance that makes the operator notation find it. The set is
`isInstanceDunder` in `PastaLean/PyGens/UseCases/ClassDef.lean`, and the instances themselves come
from `classDunderInstances` in the same file.

## The instances a dunder produces

- `__add__`, `__sub__`, `__mul__`, `__truediv__`, `__floordiv__` and `__mod__` become `PyHAdd`,
  `PyHSub`, `PyHMul`, `PyHDiv`, `PyFloorDiv` and `PyModulo`, the classes behind `+ₚ -ₚ *ₚ /ₚ %ₚ`
  described on the page about [numbers](REL/language/data/numbers/).
- `__eq__` becomes `BEq`. The structure then does *not* derive `BEq`, since the class supplies its
  own equality.
- `__lt__` becomes `LT`, a `DecidableRel` for it, and `Ord`, which is what `sorted` and `min` go
  through. `Ord` decides a tie by running `__lt__` both ways, as Python's sort does. `__le__`
  becomes `LE` and its `DecidableRel`.
- `__neg__` becomes `Neg`, `__abs__` becomes `PyAbs`, `__hash__` becomes `Hashable`, and
  `__bool__` becomes `PyTruthy` together with `PyBool`.
- `__str__` becomes {lean}`PastaLean.PyPrintable`, which is what `print` and `str` go through.
  A class defining `__str__` and `__repr__` gets one instance, taking `pyStringify` from `__str__`
  and `pyReprify` from `__repr__`, so `str(obj)` uses the first and a container's rendering uses
  the second. A class defining `__repr__` alone has it fill both fields.

## Operand and result types

A binary dunder's operand and result types are read off its annotations, defaulting to the class
itself, so `date.__add__(self, other: timedelta) -> date` yields `PyHAdd date timedelta date`
rather than a homogeneous instance. A dunder that can raise has its effect monad in the result,
`PyHAdd date timedelta (PyExcept date)`, and `TypeInfer` stamps the `BinOp` that uses it so the
expression is awaited. A raising `__neg__` or `__abs__` gets no instance at all, and the call site
invokes the method directly as `(← C.__neg__ x)`.

`@overload` stubs give an operator one signature per operand type. The implementation written
after the stubs becomes one method per stub, named `__sub__'date` after the operand and with its
`isinstance` tests on that operand folded away. Each such method keeps a `_dunder` field naming the
dunder it implements, and the instance is generated from that.

## Dunders with no instance

`__len__`, `__getitem__`, `__setitem__`, `__contains__`, `__iter__` and `__call__` are outside
`isInstanceDunder`, so they are emitted as plain methods and the notation does not reach them. A
class defining `__len__` and `__getitem__` translates, and so does a caller writing `len(b)` and
`b[0]`:

```python
class Bag:
    def __init__(self, items: list[int]):
        self.items = items

    def __len__(self) -> int:
        return len(self.items)

    def __getitem__(self, i: int) -> int:
        return self.items[i]


def first_of(b: Bag) -> int:
    n = len(b)
    if n == 0:
        return 0
    return b[0]
```

The uses in `first_of` lower to `PastaLean.pyLen b` and `b⦋0⦌`, the same notation a list would go
through:

```leanRaw
def Bag.__len__ := fun (self : Bag) ↦ PastaLean.pyLen self.items

def Bag.__getitem__ := fun (self : Bag) ↦ fun (i : Int) ↦ self.items⦋i⦌

def first_of := fun (b : Bag) ↦
  let n := (PastaLean.pyLen b : Int)
  if n = (0 : Int) then (0 : Int) else b⦋(0 : Int)⦌
```

Note that the emitted Lean does not elaborate: there is no `PyLen Bag` or `PyGetItem Bag Int Int`
instance for the uses in `first_of` to resolve against, and the compile check reports a failure to
synthesize `PyLen Bag`. The protocols these dunders would instantiate are the ones in
`PastaLean/PyAPI/CommonProtocols/`, among them {name}`PastaLean.pyLen`'s `PyLen` and the subscript
class `PyGetItem`, so closing the gap is a matter of extending `isInstanceDunder`. A dunder
PastaLean does not recognise at all is likewise emitted as a function with no instance.

# Why it is this way

The operators in generated code are the `ₚ` family, and they resolve through classes such as
{lean}`PastaLean.PyHAdd` whose result type is an `outParam`. A user class can therefore join that
resolution by supplying one instance, and nothing in the code generator needs to special-case it:
`self.x + other.x` inside the method and `a + b` outside it lower through the same notation.

Note that the instance fixes the operand types at the annotation's types. `__add__` annotated to
take a `Vec` gives `PyHAdd Vec Vec Vec`, so adding a `Vec` to an `int` finds no instance and
fails to elaborate rather than falling back to Python's `NotImplemented` and the reflected
`__radd__`, which has no counterpart here.
