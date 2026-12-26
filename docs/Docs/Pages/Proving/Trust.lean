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

namespace Docs.Pages.Proving.Trust

#doc (Manual) "Twins and trust" =>
%%%
tag := "proving-trust"
%%%

A PastaLean proof is a proof about the provable twin. The program that runs is the runnable
twin. Everything that can be claimed for the Python depends on how those two are related.

# Two translations of one function

Every Python function is emitted twice from the same IR. The provable twin `f` uses exact
numbers, `List`, and pure monads: `Id` for ordinary code, `PyExceptId` where exceptions are
raised, and `PyProofM`, a state model of IO. Its `assert` statements become proof obligations.
The runnable twin `f'rn` uses `Float`, `Array` and real `IO`, drops the asserts, and is what
`pastalean run` executes.

The difference is not cosmetic. `List` gives induction and a theory the tactics know; `Array`
gives the amortised O(1) append that Python's `list` has, and a `List`-backed append loop is
quadratic. Exact rationals make arithmetic provable; `Float` makes it fast and makes it agree
with CPython. Neither choice can be dropped, so both are made, once each.

The trust argument therefore has three links:

```text
CPython  ≈ (tested)  f'rn  ⊒ (proved, per program)  f  ⊢ (proved)  the contract
```

# The middle link is proved, per program

The refinement between the twins is not assumed. `PastaLean/PyVerify/Twin/Relation.lean` defines
a bijection `TwinRel` between a runnable type and its provable counterpart — identity where the
two agree, `Array β ↔ List α`, elementwise on lists, and through `Prod`, `MProd`, `Option` and
`Except`. For a user class the checker generates the field-wise instance. `#twin_check` then
pairs each `X'rn` in a file with its `X`, states

```leanRaw
theorem f._twin    : ∀ a₁ … aₙ, f'rn (up a₁) … (up aₙ) = up (f a₁ … aₙ)
theorem f._twin_eq : ∀ b₁ … bₙ, f'rn b₁ … bₙ = up (f (down b₁) … (down bₙ))
```

and proves it by rewriting the runnable program into the provable one with the `@[twin]` simp
set: array operations to list operations, boolean tests to the decided propositions the provable
twin branches on, loops over runnable state to loops over the canonical state, and every
already-proved callee equation. The check runs in memory only. PALC appends it to each program
it elaborates, and the generated `.lean` files never contain twin theorems.

Coverage is measured rather than asserted. Over the 186 value-semantics programs PALC elaborates
there are 613 pairs; 364 of them have types related by `TwinRel`, and of those 321 are proved
outright, 342 including the ones proved modulo the twin equation of a `partial` callee. A
`partial def` is an opaque constant in Lean's logic, so no equation about it is provable at all;
for those the checker proves that the two defining functionals are conjugate, which gives equal
fixpoints under any fixpoint semantics, and callers are proved modulo that hypothesis.

# The axiom footprint

Lean will happily elaborate an unfinished proof. `#print axioms f_correct` is what distinguishes
one. A theorem counts as proved when its axioms lie within `propext`, `Classical.choice` and
`Quot.sound`, the three Mathlib itself rests on. `sorryAx` means a `sorry` somewhere in the
dependency chain. `Lean.ofReduceBool` means `native_decide`, which asks the compiler to evaluate
a decision procedure and trusts the result; it is not a kernel proof. A user `axiom` shows up
the same way. Nothing in `PastaLean/PyVerify/Twin/` is axiomatised and none of it rests on
`sorry`.

# Exact arithmetic and floats

There is deliberately no `TwinRel` instance between `Float` and `ℚ`. IEEE rounding makes that
link a refinement up to an error enclosure, not an equation, so a float-valued pair is
classified rather than proved. What exists instead is a proved enclosure specification
(`PastaLean/PyAPI/FloatInterval.lean`) bounding the rounding error of the arithmetic, and the
refute verdicts that use it: `FLOAT_ONLY` says a property true over exact ℚ is false in IEEE
floats, and `ROUNDING_SENSITIVE` says the proved enclosure cannot decide the difference, so the
flip is a rounding effect. Either verdict means a proof over ℚ says nothing about the program
that runs. `pastalean refute --float-report` measures how wide each float function's enclosure
is.

# What remains trusted

Naming the gaps is part of the claim.

* Lean's kernel, and the axioms above.
* The Lean compiler, including the `implemented_by` and `extern` runtime pieces the
  runnable twin uses.
* The IO model: `PyProofM` is assumed to agree with real `IO` on `input` and `print`.
  Pairs that differ only in their monad are reported as `monad` or `io_main`, not proved.
* `partial def` and `while` over array-backed state, where an opaque loop cannot be
  conjugated.
* The float link, as above.
* The link from CPython to the runnable twin, which is tested — by `pastalean run`,
  differential runs against CPython, the competitive-programming harness, and refute's
  replay of every witness it finds — and not proved.

Per-program validation is what exists today. One theorem covering every program would require
either formalising the code generator or emitting a single definition generic over the sequence
type, the number type and the effect monad, with the twins as two instantiations. The bridge
lemmas the checker already uses are exactly the instance-level lemmas that second route would
need.
