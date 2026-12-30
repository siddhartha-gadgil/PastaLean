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

namespace Docs.Pages.Proving.Verifying

#doc (Manual) "How to verify" =>
%%%
tag := "proving-verifying"
%%%

Verification runs in order: annotate the Python with contracts, translate it, search for a
counterexample, and then prove what survived the search.

# Annotate

Contracts come from `pastalean.contracts`, imported as `from pastalean.contracts import *`; it
ships with the `pastalean` package. `Requires(p)` and `Ensures(q)` go at the top of the function
body; `Invariant(p)` must be the first statement inside a loop; `Decreases(e)` gives a `while`
loop its termination measure. `Result()` is the return value and is meaningful only inside an
`Ensures`.

An annotated file still runs under CPython, but not unchanged. `Requires`, `Ensures`,
`Invariant`, `Assert`, `Assume` and `Exsures` pass their boolean through a helper that `assert`s
it, so a violated contract raises `AssertionError` where the bare program would have carried on.
That makes a precondition genuinely checkable at run time, since its argument is in scope and
already computed. Each of them hands the boolean back except `Assume`, which returns `None`. A
postcondition stated with `Result()` is not: the shim's `Result()` returns `None`, so
`Ensures(2 * Result() == n * (n + 1))` raises `TypeError` the moment CPython evaluates it, and
the clause carries its meaning only in Lean. `Old(p)` is the identity, because the entry value
is gone by the time an `Ensures` runs, and `Forall(...)` returns `True` whatever it is given;
clauses built from either are inert under CPython too.

Quantify with the Python builtins. `all(p(x) for x in xs)` lowers to `∀ x ∈ xs, p x` and
`any(...)` to `∃`, provided the comprehension has a single generator; a multi-clause
comprehension falls back to an inert boolean fold, so nest the single-generator form instead.
Write implication as `Implies(q, p)` or as `not q or p`. The markers that the Lean side maps are
`Requires`, `Ensures`, `Assume`, `Assert`, `Invariant`, `Decreases`, `Result`/`ResultT`,
`Implies` and `Old`; `Forall`, `Refute`, `Exsures`, `Unfold`, `Reveal` and `isNaN` have no
mapping and several of them simply return their argument, so a contract built from one is
vacuous rather than wrong.

Two placement rules follow from the fact that a contract's argument is an ordinary Python
expression, evaluated eagerly where it is written. A contract must not mention a name bound
below it, or every call raises `NameError`. A postcondition must not mention a variable the body
mutates: Python captures the entry value at the top of the body while Lean's postcondition reads
the final value, which makes the two disagree silently. Take a snapshot assignment above the
contracts and state the property about that.

# Translate

```bash
uv run pastalean translate sum_to_n.py -o sum_to_n.lean
```

For each contracted function the output holds the two twins and the theorem that carries the
contract. `f` is the *provable twin*: exact `Int`, `ℚ` and `ℝ`, `List`, and Python's operators
written `+ₚ -ₚ *ₚ /ₚ %ₚ`. `f'rn` is the *runnable twin*, backed by `Float` and `Array`, which is
what executes. A straight-line body states its contract as `theorem f_correct`, a plain `∀` over
the parameters. A monadic body states it as `@[spec] theorem f_spec`, the Hoare triple, and adds
`theorem f_correct`, the same property with the monad and the braces stripped, which closes from
the spec automatically. Only the proofs are yours to edit.

If the translation reports that it degraded, some statement became `pyUnsupported` and nothing
about it can be verified; restructure the Python and translate again.

# Example

A loop with an invariant:

```python
from pastalean.contracts import *


def sum_to_n(n: int) -> int:
    Requires(n >= 0)
    Ensures(2 * Result() == n * (n + 1))
    total = 0
    for i in range(n + 1):
        Invariant(2 * total == i * (i - 1))
        total = total + i
    return total
```

The provable twin and the obligation left open:

```leanRaw
def sum_to_n := fun (n : Int) ↦
  (do
    let mut total : Int := (0 : Int)
    for i in (PastaLean.pyRange (n +ₚ (1 : Int))) do
      let _ := Libraries.passta.pyPassInvariant ((2 : Int) *ₚ total == i *ₚ (i -ₚ (1 : Int)))
      total := total +ₚ i
    return total : Id _)

@[spec]
theorem sum_to_n_spec :
    ⦃⌜n ≥ (0 : Int)⌝⦄ sum_to_n n ⦃⇓total => ⌜(2 : Int) *ₚ total = n *ₚ (n +ₚ (1 : Int))⌝⦄ := by
  try
    mvcgen [sum_to_n, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start] invariants
    · ⇓⟨cur, total⟩ =>
      ⌜let i := (cur.prefix.length : Int);
        (2 : Int) *ₚ total = i *ₚ (i -ₚ (1 : Int))⌝
  try taste?
  all_goals sorry
```

The skeleton is already there: `mvcgen` unfolds the function and rewrites the `pyRange` loop
into one over `List.range`, and there is one `invariants` bullet per loop, carrying the Python
invariant restated over the loop cursor. The Python loop variable does not exist in Lean's goal;
the number of finished iterations is `cur.prefix.length`, a `Nat`, so it is cast. `taste?` is a
proof-search tactic, and `all_goals sorry` is what remains when it does not succeed. Replacing
those two lines closes the obligation:

```leanRaw
  mvcgen [sum_to_n, PastaLean.pyRange_forIn, PastaLean.pyRange_forIn_start] invariants
  · ⇓⟨cur, total⟩ => ⌜(2:Int) * total = (cur.prefix.length : Int) * ((cur.prefix.length : Int) - 1)⌝
  all_goals simp_all [taste_ingr]
  all_goals (first | omega | nlinarith | (ring_nf; omega) | grind)
```

`taste_ingr` is the simp set that unfolds the Python operators to Lean's own, after which an
arithmetic closer finishes each verification condition.

A body with no loop and no early return is not a Hoare triple at all. It lowers to an equation,
and the obligation is a plain `∀`:

```lean
def area := fun (width : Int) ↦ fun (height : Int) ↦ width *ₚ height

theorem area_correct :
    ∀ (width : Int), ∀ (height : Int),
      width ≥ (0 : Int) → height ≥ (0 : Int) → area width height ≥ (0 : Int) := by
  intro width height hw hh
  show (0 : Int) ≤ width * height
  positivity
```

# Refute before you prove

A postcondition that will not close is more often false than hard.
`pastalean refute sum_to_n.py` searches for an input that breaks each obligation before any
proof effort goes into it, and `taste?` runs the same check first for the goal in front of it.
The *Refute* page describes the search and its verdicts.

# The verdict

A file that compiles is not a proof: `sorry` elaborates. What settles it is the axiom footprint
of `#print axioms f_correct`, described on *Twins and trust*. The MCP tool `verify_theorems`
performs that audit over every theorem in the file, and additionally checks fidelity: every
`def` and every theorem statement must be character-for-character what the transpiler emitted,
so a proof cannot be made to succeed by weakening the program or the specification.
