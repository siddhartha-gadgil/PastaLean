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

namespace Docs.Pages.Proving

#doc (Manual) "Contracts" =>
%%%
tag := "proving"
%%%

Contracts are ordinary Python. They are stripped before code generation and re-emitted as Lean
specifications.

# The vocabulary

* `Requires(p)` — precondition. The caller must establish it.
* `Ensures(q)` — postcondition. `Result()` names the return value.
* `Invariant(p)` — loop invariant. Must be the loop's first statement.
* `Decreases(e)` — a `while` loop's termination measure. A `for` loop terminates by
  construction and needs none.
* `Old(p)` — a mutated parameter's value on entry, so a postcondition can relate it to the
  exit value; the bare name is always the exit value. It carries meaning only where the
  parameter really is mutated and threaded through the call, which is why it appears in
  the converted `heapq` contracts and rarely elsewhere.

# State the purpose, not the bookkeeping

A contract that says `Result() == n!` is worth proving. A contract that restates the last line
of the function body is not. Quantify with `all()` and `any()` rather than naming indices where
you can.

# From a stripped contract to a Lean theorem

The contract calls are removed from the body that is emitted and rebuilt as a theorem about the
function that was emitted. Which theorem depends on the shape of the body
(`PastaLean/PyVerify/Contracts.lean`).

A *straight-line* body — assignments to fresh names, contract calls, and a `return`, with no
loop, no `raise` and no IO — is read by `contractShape?`. `Requires(p)` and `Assume(p)` become
hypotheses, `Ensures(q)` and a `Result()`-bearing `Assert(q)` become the conclusion with
`Result()` replaced by a call to the function itself, each intermediate assignment becomes a
`let` binder, and the parameters become `∀` binders. Several `Ensures` conjoin into one
conclusion. The obligation is then an ordinary universally quantified proposition about the
equation the function defines:

```leanRaw
@[taste_ingr]
theorem sqrt_floor_plus_one_correct : ∀ (n : Int), sqrt_floor_plus_one n ≥ (1 : Int) := by taste?
```

A helper whose Python name is private keeps the same statement under the name `f_spec`; the
readable `f_correct` is reserved for the function the reader asked about.

A body with a loop, an early return, a `raise` or IO cannot take that form. Its value is not a
term built from its parameters: it is produced by a `do` block whose mutable state evolves
statement by statement, and until the loop has been discharged there is nothing to write on the
right of an equation. Such a body is emitted into the `Id` monad, or a pure exception monad
where it raises, and `monadicContractInfo?` states the contract as a Hoare triple instead — the
form a weakest-precondition calculus can consume. `Requires` and `Assume` become the
precondition, `Ensures` and `Result()`-bearing `Assert` the postcondition over a binder for the
returned value, and each loop's `Invariant`, together with a `while` loop's `Decreases`, is
recorded as the invariant and the termination variant that `mvcgen` needs in order to generate
the verification conditions.

```leanRaw
@[spec]
theorem classify_spec : ⦃⌜True⌝⦄ classify a b ⦃⇓result => ⌜result ≥ (0 : Int)⌝⦄
```

The triple is tagged `@[spec]`, so a caller's proof reuses it rather than unfolding the callee.
Where the body runs in `Id` a corollary `f_correct` restates the same fact without the braces,
since for `Id` the triple `⦃⌜P⌝⦄ x ⦃⇓r => ⌜Q r⌝⦄` is definitionally `P → Q x.run`; it is proved
by applying the spec to the precondition.

The markers that survive into the emitted body are no-ops at run time. `Invariant(p)` lowers to
`Libraries.passta.pyPassInvariant p`, which is `pure ()`, and exists only for its `@[spec]`
lemma `⦃⌜p⌝⦄ pyPassInvariant p ⦃⇓ _ => ⌜p⌝⦄`: that lemma makes the checkpoint visible to
`mvcgen` and names its role in the proof. `Assert` and `Ensures` have markers of the same shape.
`Requires`, `Assume` and `Decreases` lower to markers whose spec is trivial, because assuming a
proposition at a checkpoint would prove it from nothing; a `Requires` belongs in the
precondition, where the caller has to establish it.

# Where the rest is

Worked examples end to end, and the `taste?` and `mvcgen` workflow, are on *How to verify*. What
to do when the postcondition turns out to be false is on *When a proof fails*.
