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

namespace Docs.Pages.Language.ControlFlow.Match

#doc (Manual) "match statements" =>
%%%
tag := "control-flow-match"
%%%

A `match` whose cases are all plain structural patterns becomes a Lean `match`; anything
carrying a guard is rewritten into nested conditionals instead.

# Example

```python
def describe(command: str) -> str:
    match command:
        case "start":
            return "beginning"
        case "stop":
            return "halting"
        case _:
            return "unknown"
```

```lean
def describe := fun (command : String) ↦
  match command with
  | "start" => "beginning"
  | "stop" => "halting"
  | _ => "unknown"
```

A guard changes the lowering completely:

```python
def toll(axles: int) -> int:
    match axles:
        case n if n > 4:
            return 50
        case 2:
            return 10
        case _:
            return 20
```

```lean
def toll := fun (axles : Int) ↦
  if Bool.true then
    let n := axles
    if decide (n > (4 : Int)) then (50 : Int)
    else
      match axles with
      | (2 : Int) => (10 : Int)
      | _ => (20 : Int)
  else
    match axles with
    | (2 : Int) => (10 : Int)
    | _ => (20 : Int)
```

A two-element sequence pattern matches a pair, since it lowers to a Lean tuple pattern:

```python
def corner(point: tuple[int, int]) -> str:
    match point:
        case [0, 0]:
            return "origin"
        case _:
            return "other"
```

```lean
def corner := fun (point : Int × Int) ↦
  match point with
  | ((0 : Int), (0 : Int)) => "origin"
  | _ => "other"
```

An unsupported pattern degrades rather than failing:

```python
def label(point: list[int]) -> str:
    match point:
        case [x, y, z]:
            return "space"
        case _:
            return "other"
```

```lean
def label := fun (point : List Int) ↦
  Id.run do
    let _ :=
      PastaLean.pyUnsupported
        "degraded Match: Error in code generation function PastaLean.matchSyntax for key 'Match' and syntax category 'doElem': Only 2-element MatchSequence patterns are currently supported."
```

# What happens

The generator in `PastaLean/PyGens/UseCases/Match.lean` inspects the cases before choosing a
lowering. When every case is a literal, a wildcard, or a short sequence pattern, it emits a real
Lean `match` with one alternative per case and `_` for the wildcard. The result reads like the
Python and benefits from Lean's exhaustiveness checking.

## Which patterns lower directly

`canUseDirectLeanMatch` requires every case to be unguarded and every pattern to satisfy
`canLowerDirectMatchPattern`, which admits `MatchValue` (a literal), `MatchSingleton`
(`True`, `False`, `None`), `MatchAs` (a capture or a wildcard, recursing into its subpattern),
`MatchOr` when each alternative is itself admissible, and `MatchSequence` of exactly two
admissible subpatterns. A `MatchOr` is expanded into one Lean alternative per branch rather than
one alternative carrying a disjunction.

`MatchSequence` lowers through `Prod.fst` and `Prod.snd`, so `case [x, y]` is a pattern for a
pair. Any other width is refused by both the direct path and the if-chain fallback.

## Guards

A guard — the `if` clause attached to a case — has no Lean counterpart, since a Lean alternative
either matches or does not and cannot decline after binding. So a guarded case is lowered to an
`if`. The pattern's own structural test becomes the outer condition, the capture is bound with a
`let`, and the guard becomes an inner `if`. The remaining cases are then re-emitted as a `match`
in the else position, which is how fall-through is modelled: if the guarded case declines,
control resumes at the next case. Because that continuation has to be available whether the
structural test succeeded or not, the remaining cases are duplicated into both arms of the outer
`if`. For a capture pattern, which always matches, the outer condition is the constant
`Bool.true`, and one of the two copies is dead. `isIrrefutableMatchPattern` is the predicate that
identifies those always-matching patterns.

`MatchOr` on the fallback path is restricted further: the alternatives are combined into one
disjunctive condition, so a `MatchOr` whose branches bind variables is refused, because the
branches would disagree about which names are in scope.

## Gaps

Class patterns and mapping patterns have no translation at all, and `MatchStar` contributes a
binding without a condition, which makes it a capture of the whole subject rather than of a
slice. Where no lowering exists the generated code says so rather than approximating: the whole
statement is replaced by a call to {name}`PastaLean.pyUnsupported` carrying the reason as a
string. The program still elaborates, and the marker makes the gap visible to the tools that
audit a translation, including `pastalean refute` and the fidelity audit in
[verifying a translation](REL/proving/verifying/).

# Why it is this way

The native `match` is preferred wherever it applies because Lean checks it. If the Python cases
do not cover every value, the Lean fails to elaborate and the omission is caught at build time
rather than at run time. Rewriting every `match` into an if-chain for uniformity would silently
discard that check.

The if-chain is nonetheless the honest fallback, because Python's `match` is not Lean's. Lean
matches on the shape of an inductive value and commits once a constructor is identified; Python
tries each case in order, may bind names, may then consult a guard, and on failure continues to
the next case. That ordered, retryable semantics is a chain of conditionals, and writing it as
one is a translation rather than an encoding. The duplicated continuation is the visible cost of
making fall-through explicit without introducing a jump.

Degrading to `pyUnsupported` instead of refusing follows the project's general preference for
failing loudly in a way that still produces an artifact. A program that uses one unsupported
pattern in one function can still be translated, compiled, and reasoned about everywhere else,
and the marker records precisely which part was given up.
