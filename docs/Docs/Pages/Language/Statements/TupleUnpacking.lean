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

namespace Docs.Pages.Language.Statements.TupleUnpacking

#doc (Manual) "Tuple unpacking" =>
%%%
tag := "statements-tuple-unpacking"
%%%

Unpacking binds the right-hand side to a temporary name once and then gives each target its own
binding, taken by projection from a tuple or by index from a list.

# Example

```python
def ordered_pair(bounds: tuple[int, int]) -> tuple[int, int]:
    low, high = bounds
    if low > high:
        low, high = high, low
    return (low, high)
```

```lean
def ordered_pair := fun (bounds : Int × Int) ↦
  Id.run
    (do
      let p'_unpack_value_1 := bounds
      let p'_unpack_pair_1 := p'_unpack_value_1
      let mut low : Int := Prod.fst p'_unpack_pair_1
      let mut high : Int := Prod.snd p'_unpack_pair_1
      if h_1 : low > high then
        let p'_unpack_value_2 := (high, low)
        let p'_unpack_pair_2 := p'_unpack_value_2
        low := Prod.fst p'_unpack_pair_2
        high := Prod.snd p'_unpack_pair_2
      let p'_ret_1 := (low, high)
      return p'_ret_1)
```

Unpacking a list instead of a tuple keeps the same shape but reads by index. Here nothing forces
a `do` block, so the targets stay immutable:

```python
def summary(scores: list[int]) -> int:
    first, second, third = scores
    return first + second + third
```

```lean
def summary := fun (scores : List Int) ↦
  let p'_unpack_pair_1 := scores
  let first := PastaLean.pyListGetItem p'_unpack_pair_1 (0 : Int)
  let second := PastaLean.pyListGetItem p'_unpack_pair_1 (1 : Int)
  let third := PastaLean.pyListGetItem p'_unpack_pair_1 (2 : Int)
  first +ₚ second +ₚ third
```

# What happens

The right-hand side is evaluated into a generated temporary whose name begins with `p'_unpack_`,
and each target is bound from that temporary rather than from the original expression. For a
tuple the projections are `Prod.fst` and `Prod.snd`, since a Lean product of more than two
components nests to the right and every position is reachable by a chain of the two. For a list
the targets are taken by position with {name}`PastaLean.pyListGetItem`, which carries Python's
index semantics.

Binding the right-hand side first is what makes the simultaneous assignment
`low, high = high, low` behave. Python builds the tuple `(high, low)` before rebinding anything,
and the translation does the same, so the write to `low` cannot disturb the value `high` is
about to receive.

Whether the targets become `let` or `let mut` follows the enclosing body. In a function that
stays a pure term they are immutable; in a body lifted into an `Id.run do` block they are
declared `let mut`, whether or not they are written again. A starred target works in trailing
position: `first, *rest = values` takes `first` by index and `rest` by
{name}`PastaLean.pyListSlice` from the next position to the end.

## Independent targets are split instead

A flat assignment whose right-hand side is itself a tuple literal of matching arity, and whose
elements mention none of the targets, is split into separate assignments by
`splitIndependentTupleAssign` in `PastaLean/PyGens/Transform/Desugar.lean`. No temporary and no
projection remain:

```python
def independent(n: int) -> str:
    count, label = 1, "start"
    return label * (count + n)
```

```lean
def independent := fun (n : Int) ↦
  let count := (1 : Int)
  let label := ("start" : String)
  label *ₚ (count +ₚ n)
```

The split is what keeps the two names concretely typed. Built as a product, `(1, "start")` would
have to hold an `Int` and a `String` in one Lean tuple, which makes it a product over
[PyAny](REL/language/types/pyany/) and leaves both targets boxed. The exclusion of
target-mentioning elements is what keeps `low, high = high, low` out of this pass: a swap has to
stay simultaneous and goes through the temporary.

## Nested targets

A target containing a further tuple, as in `i, (a, b) = pair`, is flattened by `flattenAssign` in
the same module: the inner tuple is replaced by a generated `__for_unpack_` name and unpacked by
an assignment of its own, recursively. A nested target is stamped `_tuple_unpack`, so codegen
reads it by `Prod.fst` and `Prod.snd`, unless inference has already marked it `_list_unpack`
because the component is a list row. A loop header is handled by `flattenForTargets`, which
rewrites `for i, (a, b) in pairs:` to a loop over `i, t` with `a, b = t` prepended to the body.
Note that a starred element in the outermost target, `for a, *b in xs:`, is left to the `for`
lowering, since unpacking a star would have to happen in the loop header itself.

The arity of a list unpack is not checked. CPython raises `ValueError` when the list is longer
or shorter than the target list; the translation emits one indexed read per target, and an
out-of-range read evaluates to `PastaLean.pyPanic "IndexError: list index out of range"` — a
default value that records the error kind for `pastalean refute`, not a raised exception.

# Why it is this way

Lean has no pattern-matching assignment statement. A `let (a, b) := p` exists for terms, but
inside a `do` block the targets may need to be mutable, and may be names already in scope rather
than fresh ones. Destructuring binders offer neither: `let mut (a, b) := p` is not available,
and a pattern cannot assign to an existing binding. A temporary plus one binding per target
expresses all of those cases with the mechanisms `do` notation has.

Naming the right-hand side once is not only about the swap. It also evaluates the expression
once when several targets read from it: `low, high = measure(sample)` must call `measure` once,
as Python does.

The difference between tuples and lists is forced by the Lean types. A Python tuple is a Lean
product, whose arity is fixed by its type, so projection is total and the arity is checked by
the elaborator. A Python list is a Lean `List` of one element type and unknown length, so
position is all there is and no check is available at elaboration time.
