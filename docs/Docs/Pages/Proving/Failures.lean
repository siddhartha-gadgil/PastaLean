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

namespace Docs.Pages.Proving.Failures

#doc (Manual) "When a proof fails" =>
%%%
tag := "proving-failures"
%%%

An obligation that will not close is either hard or false, and the two want opposite responses.
Decide which before spending effort on the proof.

# Ask whether the claim is true

The most common reason a postcondition resists every tactic is that it does not hold.
`pastalean refute` settles the question by searching for an input that breaks it, in the
provable twin and the runnable twin, and replaying any witness it finds through CPython.

```bash
uv run pastalean refute average.py
```

```text
average_correct              REFUTED                  values = [-1]
                             fails in the provable twin, the runnable twin and CPython: the function or its spec is wrong
                             average([-1]) returned -1, breaking: Result() >= 0
                             so either the code is wrong on this input or that Ensures is too strong
                             provable: violates · runnable: violates · CPython: violates · found by prov
                             kernel-checked: theorem average_correct_counterexample : ¬ type_of% @average_correct := by refute_at ([-1] : List ℤ)
                             also PARTIALITY_GAP: values = [] (Python raises here, but the provable twin's total model returns a default value instead)
```

`REFUTED` is final. The accompanying `refute_at` term is a kernel-checked proof of the negation,
so no amount of tactic work will close the original. Either the function is wrong on that input
or the contract claims more than the function delivers; both are findings worth reporting. Fix
the Python or the contract and translate again.

Inside a proof the same search is available on the goal in front of you. `refute?` reports a
false goal as an error carrying the witness, closes a true goal with the proof that showed it,
and otherwise says how many inputs it tried and leaves the goal alone. `#refute` does the same
for a named declaration, and `taste?` runs a refute pre-check before it searches, so proof
search never burns its budget on a false goal.

# Verdicts that are neither true nor false

Some obligations are provable and still describe a program that misbehaves, or are false for a
reason a proof could not have caught.

`PARTIALITY_GAP` means CPython raises on the witness while the exact model returns a default —
`x // 0` is `0` in the provable twin. The theorem can be proved and the program still crashes
there. The gap is visible at all because the runtime does not fall silent: `pyPanic` is
logically the same `default` as `panic!`, but it also records the error kind in `pyErrorLog`, so
refute reads back which Python exception the input provoked and reports the verdict instead of
proving a theorem about a crashing program. The repair is a `Requires` excluding the input, not
a stronger proof.

`FLOAT_ONLY` and `ROUNDING_SENSITIVE` mean the property holds over exact ℚ but fails in IEEE
floats. Proving it would be honest about the provable twin and misleading about the program; say
so rather than reporting the function as verified.

`FIDELITY_BUG` means the two Lean twins agree with each other and disagree with CPython. That is
a translation bug in PastaLean, not a problem with the contract.

`NONTERMINATION` means some world ran past its deadline on the witness, which includes the
merely slow: a loop counting to a large `n` reports it too. Read the witness before treating it
as a hang.

# When the claim is true and the proof is stuck

A loop invariant has to be inductive: strong enough to imply itself after one more iteration and
strong enough to imply the postcondition at the end. A stuck `step` goal almost always means a
fact is missing from it — a bound, a length, a relation to the loop index. Add the missing
conjunct rather than attacking the goal.

If the property only holds for some inputs, the Python needs a `Requires`. That changes the
specification, so it is an edit to the Python followed by a fresh translation, never an edit to
the Lean statement.

When the goals themselves are unclear, replace the closing tactic battery with
`all_goals sorry`, read the remaining goals, and discharge them one at a time with
`case … => …`. When a goal mentions a runtime function, find out what it computes before proving
anything about it: `#print PastaLean.pyAppend` shows the definition, the definitions live under
`PastaLean/PyAPI/`, and the loop and contract lemmas under `PastaLean/PyVerify/`. A fact that is
missing becomes a helper lemma in your own file.

# What you may not do to make it close

The rules are enforced, not advisory. Only the text after `:= by` may change. Helper theorems
and lemmas may be added; `def`, `instance`, `notation`, `macro` and `axiom` may not. `sorry`,
`admit` and `native_decide` are not proofs, and `verify_theorems` rejects a file whose
definitions or theorem statements differ from the ones the transpiler emitted. A proof obtained
by weakening the specification proves nothing about the Python.
