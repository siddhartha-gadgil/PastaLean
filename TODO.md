# TODO

Open work, newest concerns first within each section. Delete an item when it is done; add one when
something is found to be missing.

## Refute (counterexample search)

Roadmap (from the CrossHair / search-based testing / hybrid fuzzing research). Done: coverage-guided
search over an instrumented copy (`Coverage.lean`, `Instrument.lean`, `PyArb.mutate`, branch distance +
operand splicing), `partial def`s instrumented as unsafe copies (one mutual block), distances for floats,
list `==`, set `==` and list membership, plateau solving (`solvePlateau`: the closest inputs to unreached
branches keep their shape, `grind` solves their integer leaves), input-to-state splicing (operands filed
per branch; new-coverage and closest-yet inputs queue splices, `CovState.pending`) and `taste?` proving
obligations no witness violates (`tasteProves`, also in `refute?`/`#refute`). Next:
- **SMT step (`--smt`, `Refute/Smt.lean`, `docs/smt.md`)**: off by default. Keep one solver process
  alive per backend (`push`/`pop`) instead of a spawn per query (~80 ms of the ~90 ms median); translate
  `List Int` binders as SMT sequences (cvc5 `Seq`) so list-shaped obligations get models too; `str(n)` /
  `int(s)` (`str.from_int`/`str.to_int` with Python's sign rules). `unsat` is never used: a proof needs
  lean-smt (prototype `PastaSmt/`, worktree only, not merged).
- **Plateau solving mid-search.** Seeds are solved after the search ends; feeding solved seeds back
  into the running loop (corpus) would let it continue from them. Seeds with no integer leaf (strings,
  booleans) are skipped: solve string leaves too (length constraints first).
- **Aggregate properties beyond loops.** Branches in a loop get "every hit goes this way" goals (summed
  distance), which solved `find_5_times`; a property over a whole collection with no branch per element
  (`sorted(xs) == xs`, a `sum`) still has only the final comparison's distance.
- **Structurally/well-founded recursive definitions** are still called uninstrumented (their compiled
  code is not in the environment); only `partial` ones are copied.
- **Distances must not change the program's observable behaviour.** `a and b` / `a or b` distances now
  short-circuit like the program, and errors a distance records are discarded; a distance over a
  comparison whose operands are expensive (a library call) still re-evaluates them: cache the operands
  the decision computed instead of recomputing them in the thunk.
- **Choice-sequence shrinking and mutation** (Hypothesis/Zest): one representation for generate,
  mutate and shrink.
- **Distances for more operators.** `≠` (`Ne`) had none, so every inequality was a blind search
  (`n * n ≠ 1764`: 70k tests → 78 once added, with distance-scaled `PyArb.climb` moves). Check the other
  decision shapes the same way: `Nat.ble`/`Int.decLe` forms, `%`, membership in a `Std.HashMap`/`PySet`.
- **Mutation benchmark** (`PastaBench/pbt_bench/mutants.py`): the main measure from now on — kill rate
  over mutants whose contract a test input violates (58/58 at 80 problems × 2), and originals refuted
  (5/80, all listed in `contract_gaps.json`: missing `Requires` such as "adjacent elements differ").
  Still open: `ValidDate`'s slicing type errors (translation).
- **Crossover** (`PyArb.crossover`, used by the coverage search) solved a conjunction no single branch
  steers toward (`FileNameCheck`: three digits AND a valid name → `'b207.exe'`); structures other than
  strings, lists and tuples still use the default (keep the first value).
- **Fix the PastaBench contracts refute broke** (`PastaBench/pbt_bench/contract_gaps.py`, report in
  `PastaBench/pbt_bench/results/contract_gaps.json`): 33 of 464 solutions. Most lack a `Requires` the
  problem states (distinct / positive elements, a rotated sorted input, a digit string, untyped parameters
  that admit `None`); some are wrong outright (`MirrorReflection`: "result 2 whenever p != 1";
  `CountTestedDevices`; `MaxSumOfAPairWithEqualSumOfDigits`: "always -1").
- **Held-out evaluation**: `PastaBench/pbt_bench/heldout.py` (CrossHair's own examples). Misses:
  `getattr` with a computed name, contracts on methods (`__eq__` with `self` symbolic) and `abc.ABC`
  bases, aliasing inputs (the same list twice; value semantics cannot express it).
- **Per-type compilation of the search.** `evalExpr` specialises `runSearch`/`checkIO` to each binder
  type, which costs up to seconds per obligation for heavy instances (the `taste?` pre-check now passes
  `plainStrategy` so it compiles only the small loop). Running the precompiled generic code instead
  (`@[nospecialize]`, or the instance behind a `@[noinline]` call) made generators miss the
  per-search pools (`ctorPool`): the unspecialised path apparently reads a different copy of the
  `initialize`d refs. Find out which copy each path reads; with one shared copy the search could skip
  per-type compilation entirely.

- **Relational inputs.** Binders are drawn independently, except that a binder replays the previous
  one's random state a fifth of the time (equal values of one type), dates/timedeltas derive from
  constructor literals, and dict keys from pool strings. Still open: a list and a valid index into it,
  a value derived from another by an operation (`b == a + 1`), relations across different types.
- **Plausible coverage.** Plausible is the primary engine; obligations it cannot take (no runnable
  `Decidable`, no `PyArb` for a binder type) fall back to the enumeration/random search. Give every
  input type a `PyArb` (user classes get generated instances already; check `PyAny`, nested dicts,
  sets, tuples) so the fallback is only for per-case deadlines.
- **Cancelling a stuck evaluation.** Both engines have per-case deadlines (`runPlausible` watches
  Plausible's latest draws, `runSearch` the case in flight) and report the input as non-terminating, but
  the evaluation keeps its thread until the driver restarts the backend (`busy`; ~3 s per restart, and
  a chunk cut off at Plausible's deadline counts too). A fuel-bounded twin would make runs cancellable.
- **Stdin mode input generation** is still Python-side (`src/refute/stdin.py`); move it to Lean.
- **`taste?` pre-check cost**: PALC went ~89 s → ~120 s with the grind pre-check (now ~117 s, with
  Plausible off in the pre-check); tune its budget.
- **Python errors the runtime turns into defaults.** A runtime function that returns a value where
  Python raises hides the error from refute's runnable twin (`xs[::0]` returned `[]` until it became a
  `pyPanic "ValueError: …"`, which is what let `FaultyKeyboard`'s mutant pass). Audit `PyAPI/` for the
  rest (`yields`/`returns default` docstrings).
- **Guard-directed generation** beyond lengths: string/list lengths are drawn from pool integers
  (`len(v) == 3`), but other guard shapes (`sorted`, ranges `a < x < b`, non-empty, membership) are
  still left to chance; read them off the guard and generate inside them.
- **`assert` in the runnable twin**: dropped, so `pastalean run` ignores a failing assert that CPython
  raises on. A pure runtime check is erased as dead code (`let _ := check x`), so it must travel as a
  value (`PyExcept`); refute does this only for the helpers its preconditions call (`_asserts_raise`).

- **Two `tests/test_refute.py` cases fail (17 passed, 2 failed).** Neither is caused by the
  translator: `assert_precondition.py:headline` dies on `ModuleNotFoundError: icontract` — an optional
  dep the suite does not skip the way it skips CrossHair for `sparse_precondition.py`, so either
  install it or guard it. `str_keyed_dict.py:bump` reports `no counterexample: 0 Lean tests`, i.e. the
  obligation never ran; `PyArb (Std.HashMap κ ν)` does exist, so the cause is still open — suspect the
  threaded return (`bump` mutates `d` AND returns it, so it hands back `(d, d)` and `obligations.py`
  renames `__return__` → `pl_result` with no idea the value moved to `.1`). That is the same defect
  `buildMonadicSpec` had on the `Ensures` path, now fixed there and not on this one.

## Libraries

- **`zoneinfo`**: `ZoneInfo("America/New_York")` via `Std.Time`'s tz database. Needs `datetime`'s
  time zone to become "offset at an instant" (a `tzinfo` with rules), `utcoffset(dt)`/`tzname(dt)`
  taking the datetime, `fold` for ambiguous local times, and an opaque rules value in the provable twin.
- **`datetime`**: `strptime`; float arguments to `timedelta` (`timedelta(hours=1.5)`); `isocalendar()`,
  `fromisocalendar`, `fromtimestamp`, `utcfromtimestamp`; `%U %W %G %V %c %x %X %z %Z` in `strftime`.
- **`json`**: `load`/`dump` (file objects), `object_hook`/`object_pairs_hook`/`default`/`cls`,
  `NaN`/`Infinity` (floats are exact rationals; reals with infinities are not modelled), a user `dict`
  passed to `dumps` comes out in `Std.HashMap` order rather than insertion order.
- **`re`**: possessive quantifiers and atomic groups, Unicode classes beyond ASCII, callable `repl` in
  `sub`, `finditer`, `subn`, `Pattern.groups`/`groupindex`, `Match.groupdict`, `re.error` details.
- Class-library declarations (`Libraries/datetime/Mapping.lean`) are JSON written by hand-maintained
  tooling; a checker that they agree with the Lean signatures would catch drift.
- **`heapq.nsmallest` / `nlargest` / `merge`** have no runtime: `Converted.lean` is the translation of
  `cpython/heapq_core.py`, and the rest of `heapq.py` does not convert yet. `merge` is a true
  generator (`yield from`); `nsmallest`/`nlargest` are blocked by `driver.py`'s
  `_name_used_as_value` kill switch — one local alias (`_heapreplace = _heapreplace_max`) stops
  mutated-parameter threading for that function everywhere. Distinguish a local alias that is only
  ever CALLED from a genuine escape (`sorted(xs, key=f)`), and the whole module converts.

## Translator

- **`lake build PastaBench` is red on stale goldens.** PastaBench is not a default lake target, so
  neither `lake build` nor PALC covers it, and its `Generated.lean` files were last regenerated before
  sets became hash-backed (`a3347abc`): they still ascribe `let mut s : List Int := PastaLean.pySet …`
  while `pySet : List α → PySet α`. Known hits: `NumberOfExcellentPairs`,
  `NumberOfDifferentSubsequencesGcds`, `LengthOfTheLongestValidSubstring`,
  `FindAValueOfAMysteriousFunctionClosestToTarget` (the last one in its hand-written `Proofs.lean`
  restatement too), plus a `simp` failure in `CountTestedDevicesAfterTestOperations`. A
  `pastabench.py regen` sweep should fix the generated half; the restatements need updating by hand.
  Then put PastaBench behind something that runs, or it will rot again.

- **`mvcgen` is deprecated syntax** (`use `vcgen` instead`, since 2026-08-21), and the whole
  `Std.Do` proof mode is deprecated in favour of `Std.WP` (2026-09-23). Our loop proofs and the
  generated preamble (`import Std.Tactic.Do` / `open Std.Do`) are on the old one; the deprecation is
  invisible because the proof files `set_option linter.all false`. Not yet worth migrating: in
  v4.37.0-rc2 `vcgen` has no in-tree *users* (the stdlib's own 25 `mvcgen` call sites each carry
  `set_option linter.deprecated.syntax false`), and `Std.WP` ships no replacement for the `⦃⌜P⌝⦄ prog
  ⦃⇓r => ⌜Q⌝⦄` triple our specs are written in — so we would be inventing the encoding ahead of
  upstream. `vcgen` does reuse the same `invariants ·` syntax, so the move should be mostly
  mechanical once the triple lands.

- **Mutating a container's elements through a loop variable** (`for ls in lists: ls.append(42)`) does
  not write back under value semantics (refute reports it as `FIDELITY_BUG`).
- **A list literal for an `Optional[list]` parameter** (`count([])` with `xs: Optional[List[int]]`):
  the `[]` coercion to `Option` gets stuck on the element type.
- **`getattr(obj, computed_name)`** is not translated (dispatch over the class's method names).

- **Callee parameter types do not flow back to callers** in TypeInfer: `def g(d): return f(d)` leaves
  `d` untyped even when `f`'s `d` is inferred `dict[str, int]` (refute works around it for its checkers
  with `refine_params`). Interproc only flows argument types into callee parameters.

- **Lambdas whose body raises** (`lambda: timedelta(days=10**9)`): the lambda is not lowered as an
  action, so calling it neither awaits nor propagates the exception.
- **User exception classes** (`class MyError(ValueError)`): the hierarchy table in `Core.lean`
  (`pyExcParent`) covers builtins and modelled libraries only.
- **Insertion-ordered dicts**: typed `dict[K, V]` is `Std.HashMap`, so iteration order differs from
  CPython; boxed (`PyAny`) dicts already keep insertion order.
- `x is not None` narrowing on attributes (`if self._tz is not None: self._tz.f()`) — only names are
  narrowed; the code has to bind a local first.
