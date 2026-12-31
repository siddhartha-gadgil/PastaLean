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

namespace Docs.Pages.Refute

#doc (Manual) "Refute" =>
%%%
tag := "refute"
%%%

Refute searches for an input that breaks a claim before any effort goes into proving it. A claim
is a contract, a property function, or a Lean goal; the search runs in Lean over the translated
program, and CPython only replays the witnesses Lean finds.

# Where it is called from

Inside a proof, `refute?` decides the goal in front of it. A false goal becomes an error
carrying the witness and, where the kernel can check it, a `refute_at` proof of the negation. A
true goal is closed by whatever proof settled it. Otherwise the tactic reports how many inputs
it tried and leaves the goal untouched. `#refute` does the same for a named declaration, and
`taste?` runs a quick refute pre-check before it searches, so proof search never spends its
budget on a false goal.

From the shell, `pastalean refute file.py` checks every obligation in a Python file and prints a
verdict, a witness, and which of the three worlds the witness violates. `--json` makes the
report machine-readable; `--time`, `--tests` and `--seed` control the budget and
reproducibility. From Python, `pastalean.refute.refute_file(path, session=…)` takes a `Session`
so that many files share one warm backend.

The first shell call starts a background daemon, one per backend binary, which exits after ten
idle minutes and which later calls reuse. That turns roughly 3.6 seconds of backend boot into
roughly 0.3 seconds. `PASTALEAN_NO_DAEMON=1` runs cold.

# How it searches

Plausible is the primary engine. The obligation is stated as
`∀ x : Lit τ, guard = true → body = true` and sampled through typed generators (`PyArb`) over a
literal pool mined from the program itself and from the libraries it calls: its strings and
integers, members of the languages its `re` patterns describe, and the constructor literals of
library types. Sampling runs in chunks until the deadline. A contract's `raises:` kinds count as
passes.

A coverage-guided search runs over an instrumented copy of the program. Each decision logs which
branch it took, how far it was from flipping — the numeric gap, or an edit distance for strings
— and the values it compared. The search begins with a deterministic small-scope exhaustive
phase, which finds the smallest counterexample that exists up to its depth and which a sparse
precondition cannot starve the way it starves random draws. It then mutates inputs: one that
reaches a new branch is kept, the input closest to an unreached branch is climbed toward it, and
compared operands are spliced back into inputs, so a string `"0e0"` compared against `"-"` at
`s[2]` becomes `"0e-0"`.

Both engines evaluate each case under a deadline, and an input the program loops on is reported
rather than allowed to hang the run. A stuck evaluation cannot be cancelled, so the backend is
restarted after one.

What no input breaks is handed to `grind`, which either proves the obligation or returns a model
from its integer-arithmetic solver to try as one more witness. `--smt`, off by default, sends
the same query to z3 or cvc5; its model is judged like any other witness and its `unsat` proves
nothing.

# Examples

A postcondition that is simply false. Integer division rounds toward negative infinity, so
nothing stops the average of a list of integers from being negative.

```python
from pastalean.contracts import *


def average(values: list[int]) -> int:
    Requires(len(values) >= 1)
    Ensures(Result() >= 0)
    return sum(values) // len(values)
```

```bash
pastalean refute average.py
```

The first line of the report is the verdict, the name of the claim and the witness.

```text
average_correct              REFUTED                  values = [-1]
```

The lines under it say what broke and attach the proof. Excerpted from the same run, whose
report is quoted in full on *When a proof fails*:

```text
                             average([-1]) returned -1, breaking: Result() >= 0
                             provable: violates · runnable: violates · CPython: violates · found by prov
                             kernel-checked: theorem average_correct_counterexample : ¬ type_of% @average_correct := by refute_at ([-1] : List ℤ)
```

The omitted lines restate the verdict in words and record a second witness, `values = []`, under
a weaker verdict.

A verdict other than `REFUTED` is the more interesting case. Here the claim is true of the exact
model and the program still crashes.

```python
def mean_floor(xs: list[int]) -> int:
    return sum(xs) // len(xs)


def mean_bound(xs: list[int]):
    assert mean_floor(xs) * len(xs) <= sum(xs)
```

```text
mean_bound                   PARTIALITY_GAP           xs = []
provable: holds · runnable: violates · CPython: violates (ZeroDivisionError)
```

The provable twin's total model has `x // 0 = 0`, so the assertion holds there and the theorem
is provable; CPython raises. Proving this one would have been true and useless, which is what
the three-world verdict is for.

# The verdicts

A verdict is a judgement across three worlds: the provable twin, the runnable twin, and CPython.
Which of them the witness breaks is what distinguishes the cases. The full set is
`VERDICT_ORDER` in `src/refute/__init__.py`, and that order is also the ranking: when several
witnesses are found for one obligation, the most telling verdict is the one reported.

* `REFUTED` — the claim fails in all three. The function or its specification is wrong, and
  the `refute_at` term is a kernel-checked proof of the negation.
* `PROVED` — no counterexample exists; `grind` or `taste?` proved the property for every
  input satisfying the precondition.
* `NO_COUNTEREXAMPLE` — the search found nothing and the solver proved nothing. The
  obligation is still open, and the budget is the only reason the search stopped.
* `PARTIALITY_GAP` — Python raises on the witness while the provable twin's total model
  returns a default, as `x // 0 = 0` does. The theorem can be proved and the program still
  crashes there.
* `FLOAT_ONLY` — true over exact ℚ, false in IEEE floats and in CPython. A proof over ℚ
  would hide a real float bug.
* `ROUNDING_SENSITIVE` — the same, except that the proved rounding enclosure cannot decide
  it, so the flip is a rounding effect and a ℚ proof says nothing about the float program.
* `ENCLOSURE_VIOLATION` — CPython's float result fell outside the proved IEEE enclosure.
  CPython is IEEE and the enclosure holds for every rounding, so the defect is in the
  enclosure model, usually an operation it does not yet cover, rather than in the program.
* `TWIN_DIVERGENCE_PROVABLE` — fails only in the provable twin, whose exact model is
  stricter than Python's.
* `PROVABLE_TWIN_DIVERGENCE` — the provable twin disagrees with the runnable twin and with
  CPython on a float witness the enclosure does decide, and the enclosure sides against it.
* `FIDELITY_BUG` — the two Lean twins agree with each other and disagree with CPython.
  PastaLean translates this program unfaithfully; that is a bug to report.
* `RUN_TWIN_BUG` — the runnable twin alone disagrees with the provable twin and CPython, so
  the fault is in the `Float`-and-`Array` translation rather than in the program.
* `PROGRAM_DIFF` — in stdin mode with a reference implementation, the program and the
  reference print differently on this input.
* `PRECONDITION_MISMATCH`, `NONTERMINATION`, `INCONCLUSIVE` — the worlds disagree about
  whether the input satisfies the precondition; some world ran past its deadline; some
  world could not evaluate the input at all.

`NONTERMINATION` includes the merely slow, so a loop counting to a large `n` reports it. The
verdict is a statement about the deadline, not about the program.

# Floats

`pastalean refute --float-report` samples dyadic inputs to every function annotated `-> float`
and compares CPython, the runnable twin and the provable twin against the proved IEEE enclosure
of the exact result, reporting the enclosure's width in ulps. CPython must always lie inside it,
since CPython is IEEE; a miss is a flaw in the enclosure model itself. The report is the
companion to the `FLOAT_ONLY` and `ROUNDING_SENSITIVE` verdicts: the verdict says a ℚ proof does
not carry over, and the width says how far the exact value is allowed to drift from the float
one.
