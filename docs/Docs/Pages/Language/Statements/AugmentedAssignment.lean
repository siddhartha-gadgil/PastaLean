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

namespace Docs.Pages.Language.Statements.AugmentedAssignment

#doc (Manual) "Augmented assignment" =>
%%%
tag := "statements-augmented-assignment"
%%%

`x += e` is translated as the assignment `x = x + e`, with the target evaluated as an ordinary
read on the right and as an ordinary write on the left.

# Example

```python
def running_total(values: list[int]) -> int:
    total = 0
    for value in values:
        total += value
    return total
```

```lean
def running_total := fun (values : List Int) ↦
  Id.run
    (do
      let mut total : Int := (0 : Int)
      for value in (PastaLean.pyIter values) do
        total := total +ₚ value
      return total)
```

A dictionary counter shows the subscript form. The read and the write are both explicit, and the
container is threaded through the loop as a value:

```python
def tally(words: list[str]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for word in words:
        counts[word] = 0
    for word in words:
        counts[word] += 1
    return counts
```

```lean
def tally := fun (words : List String) ↦
  Id.run
    (do
      let mut counts : Std.HashMap String Int := Std.HashMap.ofList []
      for word in (PastaLean.pyIter words) do
        counts := PastaLean.pySetItem counts word (0 : Int)
      for word in (PastaLean.pyIter words) do
        counts := PastaLean.pySetItem counts word (counts⦋word⦌ +ₚ (1 : Int))
      return counts)
```

The second loop is where `+=` expanded.

# What happens

Each augmented operator expands to its binary operator applied to the current value of the
target, and the result is written back to the same target. The operator is the
typeclass-dispatched one an explicit `x = x + e` would produce, so `+=` on integers, on rationals
and on strings all go through `+ₚ` and reduce by the instance that fits the operands.

## The operator table

`AUGASSIGN_MAP` in `src/transpile/node_visitor.py` records the operator as a short tag on the
`AugAssign` IR node, and `augAssignSyntax` in `PastaLean/PyGens/UseCases/ControlFlow.lean` turns
that tag into the combining expression. The arithmetic operators `+= -= *= /= %= **=` use the
notations `+ₚ -ₚ *ₚ /ₚ %ₚ ^ₚ`. The remaining operators have no Lean notation and become named
runtime calls:

```python
def bit_ops(flags: int, mask: int) -> int:
    flags &= mask
    flags |= 1
    flags ^= 2
    flags <<= 3
    flags >>= 1
    flags //= 5
    return flags
```

```lean
def bit_ops := fun (flags : Int) ↦ fun (mask : Int) ↦
  let flags := (PastaLean.pyBitAnd flags mask : Int)
  let flags := (PastaLean.pyBitOr flags (1 : Int) : Int)
  let flags := (PastaLean.pyBitXor flags (2 : Int) : Int)
  let flags := (PastaLean.pyShiftLeft flags (3 : Int) : Int)
  let flags := (PastaLean.pyShiftRight flags (1 : Int) : Int)
  let flags := (PastaLean.pyFloorDiv flags (5 : Int) : Int)
  flags
```

Note that `@=` is the one tag the Python side produces for which the generator has no case, so a
matrix in-place product fails with `Unsupported augmented assignment operator: matmul`.

## Where the result is written back

The write-back varies with the shape of the target, since a Python target is a place and a Lean
expression is a value. For a plain name the write is an assignment to a `let mut` binding, which
forces the enclosing body into an `Id.run do` block. For a subscript, including a nested one such
as `g[i][j] += v`, the element is read with the subscript notation `c⦋i⦌`, combined with the
right-hand side, and the whole container reassigned through {name}`PastaLean.pySetItem`. An
attribute target is rebuilt by record update: `self.n += k` inside a method rebuilds `self` with
the updated field, and `obj.n += k` on any other receiver emits `obj := { obj with n := updated }`,
because a direct field write is unavailable for an immutable structure. Under
[heap mode](REL/implementation/heap-mode/) a field reached through a reference is written back
through the pointer, and a closure-promoted scalar cell through {name}`PastaLean.writeRefM`.

A right-hand side that both yields a value and mutates its receiver, as `total += heapq.heappop(pq)`
does, lowers to two statements: the combining assignment reads the receiver's entry value, and the
receiver's own update follows it as a sibling statement, so neither effect is lost.

## In-place container operators

Python's `__iadd__` protocol does not survive, because the runtime containers are immutable Lean
values. `result += tail` on lists emits `result +ₚ tail`, so `result` holds the concatenation as
Python would. Note that a name CPython aliases to the same list object keeps its old value here.
This limit follows from the translation's value semantics generally.

# Why it is this way

Expanding to the binary operator keeps the runtime small. Were `+=` an operation of its own,
every container and every numeric type would need an in-place instance beside its ordinary one,
and the two could drift: a bug fixed in `+ₚ` would not reach `+=`. One operator, one meaning,
one place to fix it.

The reason the write-back differs by target is that Lean has no lvalues. A Python target is a
place that can be written; a Lean expression denotes a value and nothing more. The translation
therefore has to say, for each kind of target, how to reconstruct the whole value from the
modified part. The `tally` example makes the cost visible: the dictionary is rebuilt on each
iteration rather than mutated in place, which is slower than CPython but leaves the value at
every step an ordinary mathematical object with no sharing to reason about.
