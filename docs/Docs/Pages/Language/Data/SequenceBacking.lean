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

namespace Docs.Pages.Language.Data.SequenceBacking

#doc (Manual) "List to prove, Array to run" =>
%%%
tag := "data-sequence-backing"
%%%

One Python list can be backed by two different Lean types: `List` in the twin you prove about,
and `Array` in the twin you run, when every use of that list is one `Array` supports
identically.

# Example

```python
def highest_total(values: list[int]) -> int:
    totals = []
    running = 0
    for value in values:
        running = running + value
        totals.append(running)
    best = 0
    for i in range(len(totals)):
        if totals[i] > best:
            best = totals[i]
    return best
```

```lean
def highest_total := fun (values : List Int) ↦
  Id.run
    (do
      let mut totals : List Int := []
      let mut running : Int := (0 : Int)
      for value in (PastaLean.pyIter values) do
        running := running +ₚ value
        totals := PastaLean.pyAppend totals running
      let mut best : Int := (0 : Int)
      for i in (PastaLean.pyRange (PastaLean.pyLen totals)) do
        if h_1 : totals⦋i⦌ > best then
          best := totals⦋i⦌
      return best)

def highest_total'rn := fun (values : List Int) ↦
  Id.run
    (do
      let mut totals : Array Int := #[]
      let mut running : Int := (0 : Int)
      for value in (PastaLean.pyIter values) do
        running := running +ₚ value
        totals := PastaLean.pyArrayAppend totals running
      let mut best : Int := (0 : Int)
      for i in (PastaLean.pyRange (PastaLean.pyLen totals)) do
        if h_1 : totals⦋i⦌ > best then
          best := totals⦋i⦌
      return best)
```

Three lines differ: the binder's type, the empty literal, and the append. The indexing lines are
character-for-character the same. The parameter `values` stays `List Int` in both twins, since a
parameter's type is fixed by the caller rather than by this function's uses.

# What happens

Each translated function is emitted twice. The first declaration keeps the function's own name
and is the provable twin; the second carries the suffix `'rn` and is the runnable twin. They
differ in the types chosen for floats, as the page on numbers describes, and in the backing
chosen for lists.

## When the mark is granted

The provable twin always uses `List`. The runnable twin uses `Array` for a local list the
inference pass has marked `_seq: "array"`. The mark is granted only when every use of that
variable is one of a fixed set: integer indexing for read or write, `len`, iteration, rebinding,
slicing, and a bare `append`. Any other use withdraws it. Returning the list withdraws it,
passing it to a function withdraws it, calling `sort` or `pop` on it withdraws it, and so does
mentioning it inside a nested `def`, since closure conversion threads a captured list as a
`List` parameter. The restriction is deliberate: an unrecognised use falls through to `List`,
which is always correct.

Where the mark is granted, `[]` becomes `#[]` and {name}`PastaLean.pyAppend` becomes
{name}`PastaLean.pyArrayAppend`. Indexing and `len` keep the same surface, because `pyGetItem`
and `pyLen` are protocols with an `Array` instance; that identity is what makes the stamp safe
to apply one variable at a time.

## The Array side of the runtime

`PastaLean/PyAPI/Arrays.lean` carries the array counterpart of each list operation, and its
instances are what let the shared surface stay shared.

```leanRaw
instance {β : Type} [Inhabited β] : PyGetItem (Array β) Int β where
  getItem xs i := pyArrayGetItem xs i

instance {β : Type} : PySetItem (Array β) Int β where
  setItem xs i v := pyArraySetItem xs i v

instance {α : Type} : PyLen (Array α) where
  pyLen xs := xs.size

/-- Slicing (`a[lo:hi:step]`) via `List` — inherently O(n), so an `Array`-backed sieve var may still
be sliced without dropping its O(1) index/write. -/
instance {β : Type} : PySlice (Array β) where
  slice xs lo hi step := (pyListSliceStep xs.toList lo hi step).toArray
```

{name}`PastaLean.pyArrayGetItem` and {name}`PastaLean.pyArraySetItem` reproduce Python's
negative-index and `IndexError` behaviour exactly as the list versions do, so the mark changes
the cost of an operation and not its result. Slicing is the exception to the speedup rather than
to the semantics: it converts through `List`, so an array-backed variable may still be sliced
without losing constant-time indexing elsewhere.

Two operations exist because an array makes them cheap in a way a list cannot be.

```leanRaw
/-- O(1) in-place nested update — `a[i] = f(a[i])`. `Array.modify` takes the element out (dropping its
refcount to 1), applies `f`, and puts it back, so `a[i][j] = v` is O(1), not an O(n) row copy. -/
instance {β : Type} [Inhabited β] : PyModifyItem (Array β) Int β where
  modifyItem xs idx g :=
    let sz : Int := xs.size
    let t := if idx < 0 then sz + idx else idx
    if t < 0 || t >= sz then PastaLean.pyPanic "IndexError: list assignment index out of range"
    else xs.modify t.toNat g

/-- Array concatenation, so an array-backed `[base] + [x]*n` DP-init (`f = [1] + [0]*n`) stays an
`Array` — keeping the loop's `f[i] = v` O(1) instead of the `List` O(n) that turns the DP O(n²). -/
instance (priority := high) {α : Type} : PyHAdd (Array α) (Array α) (Array α) where
  hAdd := (· ++ ·)
```

The first is what makes a two-dimensional dynamic program viable: `a[i][j] = v` lowers to a
modify on the outer level, and `Array.modify` updates in place when the array is uniquely owned.
The second keeps the common initialisation `f = [1] + [0] * n` an array, since a concatenation
that fell back to `List` would make every later write linear.

# Why it is this way

A Python list is a dynamic array: appending is amortised constant time and indexing is constant
time. A Lean `List` gives neither. Appending is `xs ++ [v]`, which is linear in the length, and
`xs[i]` walks `i` cells, so a loop that builds by appending and then reads by index is
quadratic. For a program meant to be run on real data that is the difference between finishing
and not.

`List` is kept for the provable twin because it is an inductive type. Induction over it needs no
construction, `omega` and the loop machinery understand its length, and Mathlib has already
proved the lemmas a proof about `append` or `length` reaches for. The `Array` version of that
library is thinner, and the proof obligations would be stated in terms of `Array.push` rather
than of the cons that induction follows.

Keeping both costs nothing in fidelity, because `Array α` is defined in Lean as a structure
wrapping a `List α`. The two twins are the same value in two representations, not two
implementations that might drift, and the bridge lemmas in `PastaLean/PyVerify/Twin/` state
exactly that for each operation: appending to the array is the array of the appended list.

The choice is made per value and fixed when the Lean is generated, because `List.toArray` and
`Array.toList` are each linear. Switching representation per operation would reintroduce, as
conversions, the quadratic behaviour the `Array` backing was chosen to remove.

A few array helpers borrow their list counterparts outright. `pyArrayInsert` and a mid-list
`pyArrayPopRest` shift elements, which is linear either way, and `pyArrayPopLeftRest` drops a
head, which an array does badly. Those keep correctness and give up the speed.
