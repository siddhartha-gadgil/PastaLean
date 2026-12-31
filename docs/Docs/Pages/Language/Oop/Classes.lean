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

namespace Docs.Pages.Language.Oop.Classes

#doc (Manual) "Classes and objects" =>
%%%
tag := "oop-classes"
%%%

A class becomes a Lean `structure` holding the attributes, plus plain functions in a namespace
named after the class, and an instance has value semantics rather than identity.

# Example

```python
class Counter:
    def __init__(self, start: int):
        self.value = start

    def advance(self, step: int) -> None:
        self.value = self.value + step

    def doubled(self) -> int:
        return self.value * 2


def advanced_twice(start: int) -> int:
    counter = Counter(start)
    counter.advance(3)
    counter.advance(4)
    return counter.doubled()
```

```lean
structure Counter where
  value : Int
  deriving Inhabited, Repr, BEq

instance : PastaLean.PyTruthy Counter where truthy _ := true

instance : PastaLean.PyBool Counter where pyBool _ := true

instance : PastaLean.PyTyped Counter where pyTypeOf _ := TypeInfer.PyType.cls "Counter"

instance : PastaLean.PyToValue Counter where
  toValue x := PastaLean.PyAny.obj "Counter" [("value", PastaLean.toValue x.value)]

instance : CoeHead Counter PastaLean.PyAny :=
  ⟨PastaLean.toValue⟩

instance : Coe Counter (Option Counter) :=
  ⟨some⟩

def Counter.new : Int → Counter := fun (start : Int) ↦ ({ value := start } : Counter)

def Counter.advance := fun (self : Counter) ↦ fun (step : Int) ↦
  Id.run
    (do
      let mut self := self
      self := { self with value := self.value +ₚ step }
      return self)

def Counter.doubled := fun (self : Counter) ↦ self.value *ₚ (2 : Int)

def advanced_twice := fun (start : Int) ↦
  Id.run
    (do
      let mut counter := Counter.new start
      counter := Counter.advance counter (3 : Int)
      counter := Counter.advance counter (4 : Int)
      let p'_ret_1 := counter.doubled
      return p'_ret_1)
```

The Python `advance` returns `None`; the Lean `Counter.advance` returns a `Counter`. The two
statements agree because the caller discards nothing: it rebinds `counter`.

# What happens

The whole class is lowered by `classDefSyntax` in `PastaLean/PyGens/UseCases/ClassDef.lean`, from a
`ClassDef` IR node built by `visit_ClassDef` in `src/transpile/node_visitor.py`.

## Fields

Fields are harvested from the raw Python AST rather than from the typed IR: each assignment to a
`self` attribute, in any method body, declares one, and so does each class-level assignment
(`_collect_self_fields`). A field assigned straight from an annotated parameter takes that
parameter's type; otherwise inference supplies it. The storage dunders `__slots__`, `__qualname__`, `__module__`, `__dict__`
and `__weakref__` are dropped instead of becoming fields. A field that a base class already
declares is removed from the subclass by `_prune_inherited_fields` in `src/transpile/driver.py`,
since Lean rejects redeclaring an inherited field.

The `deriving` clause is `Inhabited, Repr, BEq`. `BEq` is dropped when the class defines `__eq__`,
and both `Repr` and `BEq` are dropped when a field is an exact-mode real, which has no computable
equality or rendering.

## The constructor

`__init__` becomes `Counter.new`, a function from the constructor's arguments to the structure.
A parameter with a Python default becomes an `optParam` binder. A class with no `__init__` gets
`def C.new : C := default`, which fills every field with its declared default.

## The instances emitted beside the structure

- `PyTruthy` and `PyBool`, both constantly `true`, so `if obj:` and `while obj:` succeed on an
  instance. A nullable cursor is `Option C`, whose own instance handles the `none` case.
- `PyTyped`, reporting `TypeInfer.PyType.cls "Counter"`, which is what `type()` and `isinstance()`
  read.
- `PyToValue` and `CoeHead C PyAny`, which box an instance as `PyAny.obj "Counter" [("value", …)]`.
  These are emitted only when every field is itself boxable (`classFieldBoxable`): scalars, `None`,
  an already-dynamic value, and containers of those. A field typed by another class or by a
  function has no boxing of its own, so such a class gets neither instance, and storing one of its
  instances in a dynamic container stays a compile error rather than a silently wrong value.
- `Coe C (Option C)`, so a variable ascribed `Option C` accepts a bare instance, which is what
  `curr = head` followed by `curr = curr.next` needs.

## Methods

Methods become functions in the class namespace, taking `self` as the first argument, so Lean's
dot notation recovers the Python call syntax: `counter.doubled` elaborates to
`Counter.doubled counter`. `@staticmethod` drops the `self` binder and `@classmethod` drops the
`cls` binder; both are listed on the IR node so a call site can resolve `C.m(...)` without a
receiver.

## Mutation

A Lean structure is a value, and no field of it can be assigned. A method that writes to `self` is
therefore lowered as a function that returns a rebuilt object, using Lean's record update
`{ self with value := ... }`, and the body climbs to `Id.run do` to keep the sequence of writes in
order. At the call site, the result is bound back to the variable that held the receiver, which is
why a method call appears as an assignment and why the enclosing function becomes `Id.run do` as
well.

Which methods get that shape is decided in Python, on the raw AST: a method mutates `self` when it
assigns `self.x`, writes through a subscript chain `self.x[i] = v`, augments `self.x`, calls an
in-place method such as `self.x.append(v)`, or runs `del self.x[i]`. The IR records it under
`mutators` when it returns no value and under `value_mutators` when it also returns one
(`_method_mutates_self` and `_method_is_value_mutator`).

A value mutator returns a pair of the Python value and the updated receiver, since one return slot
cannot carry both and Python lets a mutator report a result freely. In statement position the call
reassigns the receiver and drops the value, `uf := (DSU.union uf a b).2`; in value position both
halves are projected out. The `find` of a disjoint-set structure, which compresses the path it
walks and also returns the root it found, is translated as:

```leanRaw
let _popval'rb0 := DSU.find self self.parent⦋x⦌ |>.1
self := DSU.find self self.parent⦋x⦌ |>.2
...
let p'_ret_1 := (self.parent⦋x⦌, self)
```

The two projections repeat the call, so the work is done twice, exactly as a library function that
both mutates and returns does. A method that returns `None` has nothing to put in the first slot
and keeps the single-value shape.

Note that the receiver of a mutating call must be a plain variable, because the lowering is an
assignment to that variable. `objs[i].advance(1)` and `self.child.advance(1)` are rejected at
codegen with the error
`Mutating method 'advance' on a non-variable receiver is not supported under value semantics`.

## Inheritance

A base class maps to `structure Square extends Shape`, so a subclass carries the parent's fields,
and the generator adds a `Coe` from the subclass to each base. Which method a call reaches is
fixed by the receiver's static type rather than by the instance's class, which is a real divergence
from Python; see [inheritance](REL/language/oop/inheritance/) for what it costs. Passing `--heap`
selects reference semantics, where instances alias as Python objects do; see
[heap mode](REL/implementation/heap-mode/) for what else changes with it.

# Why it is this way

Lean has no object identity and no mutable field. A structure is a value, equal to another
exactly when its fields are, and that equality is what proofs about a class are stated in terms
of. Giving instances reference semantics by default would require modelling a heap, and every
claim about an attribute would then have to be relative to a heap state and to the absence of
aliases pointing at the same object.

Rebuilding and rebinding reproduces Python's observable behaviour whenever the program holds one
name for an object, which covers the counters, accumulators and records that most analytical
code uses. It fails exactly when a program relies on two names seeing the same mutation, as a
tree or a linked list does, and `--heap` exists for that case.

Putting methods in a namespace rather than in the structure keeps them ordinary functions. A
function can be tagged `@[simp]`, unfolded, and proved about with the same tactics as any other
definition, which a bundled field holding a closure would not allow.
