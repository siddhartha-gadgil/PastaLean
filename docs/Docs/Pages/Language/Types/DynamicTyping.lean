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

namespace Docs.Pages.Language.Types.DynamicTyping

#doc (Manual) "Dynamic typing" =>
%%%
tag := "types-dynamic-typing"
%%%

Python attaches types to values at runtime, Lean attaches them to binders at elaboration time,
and the gap is closed by a static analysis that works out a Lean type for every name the program
binds.

# Example

```python
def total(scores: list[int]) -> int:
    running = 0
    for score in scores:
        running = running + score
    return running


def shout(message):
    return message + "!"
```

```lean
def total := fun (scores : List Int) ↦
  Id.run
    (do
      let mut running : Int := (0 : Int)
      for score in (PastaLean.pyIter scores) do
        running := running +ₚ score
      return running)

def shout := fun (message : String) ↦ message +ₚ "!"
```

The annotation on `scores` becomes `List Int`. The accumulator `running` was never annotated;
its type is read off the literal `0`. The parameter `message` carries no annotation and no
literal assignment, and is still given `String`, inferred from the operand it meets.

# What happens

A Lean `def` fixes the type of each parameter before Lean ever looks at the body. It will not
work backwards from how a parameter is used. A translation that emitted
`def total := fun scores ↦ …` with no type on `scores` would therefore not elaborate: the
instance search for `+` or for indexing has nothing to search on, and the error reads
`typeclass instance problem is stuck`. Every binder the translator emits must carry a type, or
be in a position where Lean's own unifier can settle it from the immediate context.

Supplying those types is the job of the `TypeInfer` library, which runs inside the Lean backend
over the JSON intermediate representation and stamps an inferred type on each node.

## The lattice

`TypeInfer/PyType.lean` defines what the analysis can know about a value:

```leanRaw
inductive PyType where
  /-- Nothing known yet — the lattice bottom. -/
  | unknown
  /-- Conflicting types — the lattice top. Boxed as `PyAny`. -/
  | any
  | int
  | bool
  | str
  /-- Python `float`. Lowers to `ℚ`, `ℝ` or `Float` depending on the numeric mode. -/
  | float
  /-- The type of `None`. -/
  | none
  | list  (elem : PyType)
  | set   (elem : PyType)
  | tuple (elems : List PyType)
  | dict  (key val : PyType)
  /-- `Optional[T]` — `T` or `None`. -/
  | opt   (inner : PyType)
  /-- A user class, `TreeNode`, `ListNode`, … -/
  | cls   (name : String)
  | fn    (args : List PyType) (ret : PyType)
```

`unknown` is the bottom element and means nothing has been learned yet; `any` is the top and
means conflicting things have been learned.

## Two directions of combination

Facts about a slot combine by `join`, the least upper bound, which widens:

* `join unknown int` is `int`, since `unknown` is the identity.
* `join int bool` is `int` and `join int float` is `float`, following Python's numeric tower
  `bool <: int <: float`. A list written with both `int` and `float` elements therefore stays
  `list[float]` instead of degenerating to `list[Any]`.
* `join none int` is `opt int`, so a slot assigned `None` on one path and an integer on another
  becomes `Optional[int]`.
* `join int str` is `any`.
* On containers the join is elementwise: `join (list a) (list b)` is `list (join a b)`. Tuples
  of different lengths join to `any`.

`join (opt a) b` collapses to `any` whenever `join a b` is `any`. Without that absorption the
join is non-associative — `join (join none int) str` would give `opt any` while
`join none (join int str)` gives `any` — and the fixpoint would then depend on the order the
facts arrived in.

A second operation, `meet`, runs in the opposite direction. `join` merges the types that *flow
into* a slot, so it widens. `meet` merges the requirements a slot's *uses* impose, so it narrows:
a parameter used once as an `int` and once as a `float` must be `int`, since an `int` satisfies
both uses. Requirements that cannot be satisfied together bottom out at `unknown`, which the
checker reports rather than boxes.

Because `join` never moves back down the lattice, iterating the analysis over a function body
until nothing changes terminates. This is the reflow-to-fixpoint design of PyPy's RPython
annotator and of Shed Skin, and it lives in `TypeInfer/Solve/Fixpoint.lean`.

## Where the facts come from

The facts come from annotations the programmer wrote, from the shape of literals, and from the
operations a name takes part in. An annotated `scores: list[int]` becomes `List Int` directly. An
unannotated name assigned `0` becomes `int`. An unannotated parameter concatenated with a string
literal becomes `str`, because the string instance of the addition class is the only one that
fits. Calls propagate across function boundaries through `TypeInfer/Solve/Interproc.lean`, so a
parameter can be typed by the argument its only caller passes.

When these sources disagree, or when none of them says anything, the type is `any` and the value
is boxed as {lean}`PastaLean.PyAny`. Inference reports what it concluded: `pastalean translate -v`
dumps the stamped intermediate representation, and
[the inference chapter](REL/typeinfer/) describes the solver's stages.

# Why it is this way

The alternative to inferring types is to box everything: give every binder the type
{lean}`PastaLean.PyAny` and dispatch each operation on a runtime tag, which is close to what
CPython does. That translation would always compile. It would also be unprovable. `PyAny` is not
a commutative ring, so `ring`, `linarith`, and the automation PastaLean relies on have nothing
to work with over a boxed value. A proof about a boxed integer addition must first case on every
constructor the box could hold.

The point of translating Python into Lean is to reason about the result, and reasoning requires
concrete types. Boxing applies only where a single type genuinely does not exist, and in prove
mode a linter warns at each boxed binder so the programmer knows which annotation would recover
provability.

Inference also decides more than which binder gets which Lean type. A `PyType.float` lowers to
`ℚ`, `ℝ` or `Float` depending on the numeric mode, and `PyType.opt` is what makes a slot an
`Option` rather than a box, so the same lattice element settles both the representation and
whether the result stays provable.
