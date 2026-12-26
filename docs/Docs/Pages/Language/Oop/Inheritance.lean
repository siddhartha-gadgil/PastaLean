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

namespace Docs.Pages.Language.Oop.Inheritance

#doc (Manual) "Inheritance" =>
%%%
tag := "oop-inheritance"
%%%

A subclass becomes a Lean `structure` that `extends` its base, so the base's fields are present
on the subclass and a subclass value coerces to a base value. Several bases become several
parents, `structure C extends B1, B2`.

# Example

```python
class Shape:
    def __init__(self, name: str):
        self.name = name

    def area(self) -> int:
        return 0


class Square(Shape):
    def __init__(self, name: str, side: int):
        self.name = name
        self.side = side

    def area(self) -> int:
        return self.side * self.side
```

```leanRaw
structure Shape where
  name : String
  deriving Inhabited, Repr, BEq

def Shape.new : String → Shape := fun (name : String) ↦ ({ name := name } : Shape)

def Shape.area := fun (self : Shape) ↦ (0 : Int)

structure Square extends Shape where
  side : Int
  deriving Inhabited, Repr, BEq

instance : Coe Square Shape :=
  ⟨fun x => x.toShape⟩

def Square.new : String → Int → Square := fun (name : String) ↦ fun (side : Int) ↦
  ({ name := name, side := side } : Square)

def Square.area := fun (self : Square) ↦ self.side *ₚ self.side
```

`Square.new` takes both `name` and `side` and builds the flattened structure in one literal, even
though `name` was declared on `Shape`. `Square.area` shadows nothing: it is a new function, and
`Shape.area` remains callable on the coerced value.

# What happens

The base's fields come first and the subclass's own fields follow. Lean resolves an inherited
field through the parent projection, so `self.name` on a subclass reads the field the base
declared.

## Which fields the subclass declares

`Square.__init__` assigns `self.name`, so the IR for `Square` starts with `name` among its fields.
`_prune_inherited_fields` in `src/transpile/driver.py` then drops every field that a base declares,
transitively, because Lean rejects redeclaring an inherited field. The structure that reaches Lean
therefore declares `side` alone, while `Square.new` still takes `name` and writes it into the
flattened record literal.

## Dispatch

A method the subclass redefines becomes a separate function in the subclass namespace. Dispatch
is therefore static: `Square.area` and `Shape.area` are two functions, and which one a call
reaches is fixed by the type of the receiver at that point rather than by the value's runtime
class. A method the subclass does not redefine is reached through the coercion to the base;
`_collect_class_table` in `src/transpile/driver.py` folds each base's methods, mutators and fields
into the subclass's entry so the call resolves to the inherited function.

Alongside the structure, the generator emits a `Coe` instance from the subclass to each base, so
a `Square` can be passed where a `Shape` is expected. With several bases, Lean resolves a
conflicting inherited field or method by parent order, first base winning, which matches the order
Python's method resolution order would consult.

The runnable twin is built from the suffixed names throughout, so `Square'rn extends Shape'rn` and
its coercion projects `toShape'rn`. The two [twins](REL/implementation/twins/) therefore have
parallel, non-interfering class hierarchies.

## Boxing drops inherited fields

`PyToValue` is generated from the pruned field list, so it carries the subclass's own fields only.
The instance emitted for `Square` is:

```leanRaw
instance : PastaLean.PyToValue Square where
  toValue x := PastaLean.PyAny.obj "Square" [("side", PastaLean.toValue x.side)]
```

Converting a `Square` into a {lean}`PastaLean.PyAny` therefore loses `name`. That is a known gap
rather than an intended simplification; a program that keeps subclass instances in their own type
never reaches it.

# Why it is this way

Lean's `extends` already gives field inheritance and the parent projection, so a Python subclass
maps onto it directly and a proof about a subclass value can use the base's fields without a
conversion step.

What it does not give is dynamic dispatch. Python resolves a method at call time by walking the
instance's method resolution order, and reproducing that would mean emitting a tag field and a
dispatch function for every overridden method, which turns each method body into a case analysis
and makes proofs about any one of them reason about all of them. The same effect is available
already by boxing each instance into [PyAny](REL/language/types/pyany/) and dispatching on the
tag, at the provability cost that boxing carries. The translation instead fixes dispatch at the
receiver's static type. Note that a program relying on a base-typed variable holding subclass
instances and calling an overridden method through it does not translate faithfully;
[heap mode](REL/implementation/heap-mode/) is where object identity and reference semantics are
modelled.
