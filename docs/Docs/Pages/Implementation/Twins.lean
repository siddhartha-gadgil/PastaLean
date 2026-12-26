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

namespace Docs.Pages.Implementation.Twins

#doc (Manual) "Provable and runnable twins" =>
%%%
tag := "implementation-twins"
%%%

Every translated function is emitted twice: once under its own name, in a form chosen so that
proofs about it are possible, and once under the same name with the suffix `'rn`, in a form
chosen so that the program runs.

The pair is called a twin. The first member is the *provable twin*, the second the *runnable
twin*. Two passes of the same code generator produce them from the same intermediate
representation, differing only in the semantics each pass is given.

# What happens

The driver's `--mode` option selects which members are emitted. Under `prove` only the provable
twin appears, under `run` only the runnable one, and under `both`, which is the default, each
function definition, each class and the entry point are emitted adjacently in both forms. A
top-level constant is emitted once, since an unsuffixed twin of a global would only redeclare
it.

The provable pass uses exact arithmetic. Python's `/` is always float division, so it becomes
division in `ℚ`, the rationals. A transcendental function forces the surrounding computation into
`ℝ`, the reals, and the declarations that result are `noncomputable`: they denote a value Lean
cannot execute. Nothing in this twin is meant to be executed.

The runnable pass uses `Float`, Lean's IEEE-754 double, so the same division becomes a float
division and the declaration computes. The two passes also differ in how a Python list is backed:
`List` in the provable twin, and `Array` in the runnable one wherever every use of that list
permits it, which the page on sequence backing sets out.

# Example

One example runs through the rest of this page. It has no floats, which is what makes its twins
relatable by an equation later on; it does have a local list, which is what makes them differ.

```python
def larger(a: int, b: int) -> int:
    if a > b:
        return a
    return b


def highest_total(values: list[int]) -> int:
    totals = []
    running = 0
    for value in values:
        running = running + value
        totals.append(running)
    best = 0
    for i in range(len(totals)):
        best = larger(best, totals[i])
    return best
```

```lean
def larger := fun (a : Int) ↦ fun (b : Int) ↦ if a > b then a else b

def larger'rn := fun (a : Int) ↦ fun (b : Int) ↦ if a > b then a else b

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
        best := larger best totals⦋i⦌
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
        best := larger'rn best totals⦋i⦌
      return best)
```

Three lines of `highest_total` differ: the binder's type, the empty literal, and the append.
`larger` is identical in both, because nothing in it touches a list or a float. The indexing line
is character-for-character the same, because {name}`PastaLean.pyGetItem` is a protocol with an
`Array` instance. The parameter `values` stays `List Int` in both, since a caller fixes a
parameter's type.

The generated file also carries `attribute [simp, taste_ingr] highest_total` after each provable
twin, which registers the definition with the tactics that will later unfold it.

# Why it is this way

A single definition cannot serve both purposes, and the obstruction is IEEE rounding.

Proof is the reason the project exists, and proof about numbers in Lean means Mathlib. Mathlib's
library is stated about `ℚ`, `ℝ` and the ordered fields and rings above them. Addition in `ℚ` is
associative, and `ring` and `linarith` know it. Addition in `Float` is not associative, so the
lemmas do not hold and a proof about a float program would have to be rebuilt from the
floating-point axioms at every step. A sum of three measurements reassociated is a
counterexample, not a technicality.

Execution is the reason the output is a program rather than a specification. `ℝ` is
noncomputable in Lean: a real number is a Cauchy sequence, and no amount of care makes
`Real.sqrt 2` produce bits. `ℚ` computes, and it computes by carrying a numerator and a
denominator that grow without bound as a loop iterates, which turns an arithmetic loop into
something unusable on real data.

Emitting both leaves the gap between them to be discharged rather than assumed. The cost is that
a proof about `highest_total` says nothing about `highest_total'rn` until that gap is closed.

# Proving Equivalence of both Twins

Closing the gap means proving a refinement equation: running the runnable twin on an embedded
input gives the embedding of what the provable twin returns. `twin% f` elaborates to exactly that
statement for `f` and its `f'rn`, so the equation is never written by hand.

```lean
#check (twin% highest_total)
-- ∀ (values : List ℤ), highest_total'rn values = highest_total values
```

The embedding is `Twin.up`, carried by {lean}`PastaLean.Twin.TwinRel`, which pairs a runnable
type with its provable counterpart and a bijection between them. At `List`/`Array` it is
`List.toArray`. It is built structurally through products, options, `Except` and nesting, so a
list of lists relates to an array of arrays with no further work. Here `up` is the identity,
since `highest_total` takes a list and returns an integer; the arrays appear only inside the
body.

## The substitution table

The two passes differ in a fixed, enumerable set of ways, and the substitution table lists them.
`#twin_table` prints it, abridged here to the rows this example uses:

```text
✓ prim  PastaLean.pyAppend ↦ PastaLean.pyArrayAppend  xs.append(v)
✓ prim  PastaLean.pyListRepeat ↦ PastaLean.pyArrayRepeat  [x] * n
  type  List ↦ Array  an array-backed list (literals `#[…]`, comprehensions `.toArray`)
  type  Rat ↦ Float  float (an enclosure, not an equation)
  erase  a property function or contract (`_correct` / `_spec` theorems)
  transform  @cache / @lru_cache (memoised only in the runnable twin)
```

Each `prim` row names one primitive pair and is backed by a bridge lemma, `Twin.<run>_twin`,
proved once and registered in the `@[twin]` simp set. The row `highest_total` needs is this one:

```lean
#check @PastaLean.Twin.pyArrayAppend_twin
-- ∀ {α : Type} (l : List α) (v : α),
--     pyArrayAppend l.toArray v = (pyAppend l v).toArray
```

A tick marks a row whose bridge lemma exists, sits in the `@[twin]` set, is an equation of the
right shape, and rests on no `sorry`. `#twin_table` warns about every row that fails one of those
checks.

## The goals you are left with

`twin_table` proves a refinement goal by normalising both sides with the `@[twin]` set, pushing
`up` through the structure until the two loops become the same loop. It then turns what the
normalisation rested on into goals rather than assuming it. A callee whose own twin equation is
unproved is one such goal, and `highest_total` has one:

```lean
theorem larger_twin : twin% larger := by twin_table

theorem highest_total_twin : twin% highest_total := by
  twin_table
  -- one goal remains here:
  --   case callee.larger
  --   ⊢ ∀ (a b : ℤ), larger'rn a b = larger a b
  case callee.larger => exact larger_twin
```

Hover any tactic above to see the state Lean is in at that point. The array reasoning is gone by
the time `twin_table` returns: both appends, the empty literal and the `Array` binder have been
normalised away against the table, and what survives is the one comparison the table cannot
make, whether `larger` and `larger'rn` agree. That goal is itself a refinement statement, so
`twin_table` proves it in turn, and the chain bottoms out at the primitives.

```lean
#print axioms highest_total_twin
-- 'highest_total_twin' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Both theorems elaborate when this page is built, so the equivalence shown here is checked on
every build.

## What is still open

The equation holds only where a bijection exists. The `Rat ↦ Float` row is marked as an
enclosure rather than an equation for that reason: there is deliberately no
{lean}`PastaLean.Twin.TwinRel` instance between `Float` and `ℚ`, because no bijection between
them exists. Had `highest_total` returned an average instead of a maximum, `twin% highest_total`
would not have been a statement at all. Such a pair is classified as float-differing and handled
by a proved error enclosure, which bounds the distance between the two answers rather than
equating them. The page on twins and trust gives that account in full.

That leaves the general case open. `twin_table` discharges the list-versus-array refinement and
the callee chain above it. A pair that differs by an effect row, by memoisation, or by float is
not yet closed by a single tactic. We are working on it, and suggestions are welcome.
