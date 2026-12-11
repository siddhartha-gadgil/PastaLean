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
- **`heapq.nsmallest` / `nlargest` convert but are not dispatched; `merge` is out of scope.** The
  stateful iterator they need — `it = iter(xs)` partly drained by `zip(range(n), it)` and resumed by
  a later `for elem in it` — is now modelled by `src/transpile/stateful_iter.py`, which rewrites such
  a name into a CURSOR holding the elements not yet produced. CPython's `nsmallest` body translates
  and runs correctly (`example_scripts/libraries/heapq_nsmallest.py`). What is still missing is the
  LIBRARY side: `heapq/Mapping.lean` maps no `nsmallest`/`nlargest`, so `heapq.nsmallest(...)` still
  degrades, and `Libraries/TypeBehaviour.lean` deliberately promises no type for it. Two shapes of
  the CPython text also resist: the `object()` sentinel plus `is` test in the `n == 1` short-cut, and
  the empty-heap exit `return result`, which returns a list of PAIRS where every other return gives a
  list of ELEMENTS.
  `merge` needs more than a cursor: bound methods that alias and mutate their receiver (`h.append`,
  `it.__next__`, `next.__self__`) and a heap element holding a callable, which `PyAny` has no arm for
  and cannot grow one (it needs `DecidableEq` and `Repr`, which Lean has for no function type).
  Generators are NOT the obstacle — `PyGens/Transform/GeneratorLower.lean` handles `yield` /
  `yield from` and copes with `merge`'s body shape; `merge` is refused today only by a syntactic
  `while True` guard that cannot see the loop exits by a propagating `StopIteration`.

## Translator

- **`classRegistry` leaks across FILES in a warm backend, so a user function is lowered as a
  constructor.** `PastaLean/Codegen.lean:519` registers every generated class in a process-global
  ref that is never cleared, so once any file in a batch defines `class Counter`, a LATER file's
  plain `def Counter(xs)` lowers its call to `Counter.new` — "Unknown constant
  `PastaLean.User.Root.Counter.new`". Verified: a program with `def Counter` passes
  `lake exe palc libraries` on its own and fails the full `lake exe palc` pass, where
  `example_scripts/general/default_arguments.py` runs first. It affects `pastalean batch` and any
  `Session` reused over several files, not only the test harness. The fix wants a per-file reset at
  the backend's natural file boundary (the `inferTypes` task, which receives the whole module);
  `heapContainerFieldsRegistry`, `noncomputableDefRegistry` and `idDefRegistry` are the same shape
  and want the same reset. Until then `example_scripts/libraries/library_name_shadowing.py` uses
  `OrderedDict` in place of the `Counter` the audit's report named.

- **`s.remove(x)` on a set does not raise `KeyError` when `x` is absent** (`pySetRemove`, a
  documented alias of `discard`). `xs.remove(x)` on a list now raises the Python `ValueError`
  through `pyPanic`, so the two disagree. Changing `pySetRemove` is held back by
  `PastaBench/leetcode/LongestConsecutiveSequence/Proofs.lean`, which reasons about its current
  total definition.

- **A boxed (`PyAny`) receiver with a concrete needle fails for `PyContains` only.** `2 in xs` where
  `xs` is boxed reports "failed to synthesize `PyContains PyAny ℤ`": the needle keeps its ascribed
  type, so no coercion fires, and `PyContains`'s `β` is an `outParam` (deliberately, to pin an
  otherwise-unconstrained argument), which rejects the generic `[PyToValue β]` instance that fixes
  `PyCount`/`PyFind`/`PyIndex`/`PyRemove` — "cannot find synthesization order".

- **`d.update(xs)` with a LIST of pairs no longer compiles.** `PyUpdate` pairs a dict with a dict and
  a set with a set; `pyDictUpdate` still takes the pair list, so only the dispatch entry is missing.

- **`PastaBench/leetcode/LongestConsecutiveSequence` goldens are stale.** `s.remove(y)` now emits
  `pyRemove`, not `pySetRemove`; `Generated.lean` and `Proofs.lean` need regenerating (the instance
  reduces to `pySetRemove`, so the proofs should carry over under the rename).

- **`PyAny` has no `tuple`, `set` or class-instance arm, so those cannot be boxed.** A container
  that widens to `List PyAny` boxes an `int`/`bool`/`str`/`float`/`list`/`dict` element through the
  existing `CoeTail`/`CoeHead`/`PyToValue` instances and compiles; an element of any other kind has
  no coercion and the program is rejected with a raw Lean "Application type mismatch". Confirmed for
  `h.append((1, 2))`, `h.append({1, 2})`, `h.append(P(1))` and for a function whose returns mix a
  tuple with a string (`_box_return`). The fix is new `PyAny` constructors, not a codegen coercion:
  `PyToValue (α × β)` already exists and flattens a pair to `PyAny.list`, which would make
  `print` show `[1, 2]` where CPython shows `(1, 2)` — a wrong answer in place of a compile error.
  A `tuple` arm costs ~48 pattern sites (19 in `PyAPI/PyAny.lean`, the rest in `PyAPI/Types.lean`
  and `PyVerify/Refute/{ArbPy,Solve,Obligation}.lean`), the hand-written mutual `DecidableEq`, and
  the `PALC/PyAPI/` guards.

- **A MODULE-LEVEL empty container whose element stays un-inferred still goes stuck.** `out = []`
  followed only by `len(out)` / `print(out)` at module scope emits a bare `let out := []` and Lean
  reports "Failed to infer type of definition". The same shape inside a function now degrades to
  `List PyAny` (`anyFillLocals`, `TypeInfer/Solve/Stamp.lean`), but `stampNodeWith` deliberately
  writes only `_bench_ty` at module scope and inside the `__main__` guard, to keep value-mode output
  byte-identical, so no `_ty` reaches codegen there.

- **A bare `None` written into an already-boxed container is not boxed.** `h.append(None)` with
  `h : List PyAny` emits `pyAppend h none`, i.e. `Option.none : Option ?α`, and instance search is
  stuck on `PyToValue ?α`. `None` INSIDE a heterogeneous literal is fine — `lowerAgainstType` lowers
  it under `withBoxReturnContext`, which emits `PyAny.none` (`PyGens/Basic.lean`, the `.null` case).
  The write site has no such context: codegen would need to know the receiver's element type, which
  `PyGen.State` records only for scalar slots (`pyAnySlotVars`), not for container elements.

- **A class method that mutates a NON-`self` parameter loses the mutation.** `class S: def fill(self,
  xs): xs.append(1)` emits `let _ := S.fill s a`, so the caller's `a` stays `[]`.
  `annotate_threaded_params` (`driver.py`) builds its function table only from module-level
  `FunctionDef`s, so methods are never entered into it and their parameters are never threaded back.

- **Six libraries declare no `Behaviour` at all.** Every member of `re`, `random`, `operator`,
  `string`, `pandas` and `passta` infers as `.unknown`; `re.findall` → `list[str]` and `re.match` →
  `Optional[Match]` are the ones worth having. They are exempted wholesale in `noBehaviourAllowed`
  (`PALC/Libraries/TestBehaviourSync.lean`), which guards every other mapped member. `scipy.odeint`
  is the one straggler inside a covered library.

- **`random.shuffle` and `numpy.put` declare no `mutator`,** so codegen lowers the call to a
  discarded `let _ := …` and the mutation is lost (differential-verified for `shuffle`: Lean
  `[1,2,3,4,5]` vs CPython `[2,3,1,5,4]`). Listed in `knownMissingMutators`
  (`PALC/Libraries/TestBehaviourSync.lean`), whose guard fires once either is fixed. `random`'s
  members are `IO`, so the mutator has to thread the generator state as well as the list.

- **`popitem` has no rebuild runtime.** It is a declared mutator (`Libraries.builtinMutator?`), so
  every analysis threads it, but `statementMutatorRebuild?` has no `pyDictPopitem*` to rebuild with
  and lists it as an exception; `d.popitem()` fails to elaborate. Python pops the LAST inserted
  item, which `Std.HashMap` does not model, so the runtime needs a decision first.

- **A library mutator cannot declare that it GROWS its argument.** `bodyGrowsListVar`
  (`PyGens/UseCases/ControlFlow.lean`) gives `for x in q` the re-reading index-`while` lowering when
  the body grows `q`, reading `BuiltinMutator.grows`; `LibraryMutator` has no such field, so a BFS
  queue grown by `heapq.heappush` inside the loop still iterates a snapshot.

- **A generically-converted library needs an explicit lawfulness binder to carry a contract, and
  only `PyAny` has one.** `Generic.LawfulPyOrd` (`PyAPI/CommonProtocols/Sorting.lean`) is the three
  order facts a heap proof needs; the instance is proved for `PyAny` in
  `Libraries/heapq/proofs/Basic.lean`. There is deliberately no `[Ord α] → LawfulPyOrd α` default,
  because `Ord` carries no laws and the statement is false at a lawless instance (take `Ord Int`
  with `PyOrd.blt := fun _ _ => false`, or the 3-cycle on `Fin 3`, where `is_heap` is unsatisfiable
  on every permutation). The consequence is that a monomorphic heap (`list[int]`) cannot yet use the
  proved contracts: someone has to supply `LawfulPyOrd Int`, most likely as a low-priority instance
  derived from `Std.TransOrd`.
  TRAP, now guarded in `PALC/PyAPI/TestPyAny.lean`: `Ord PyAny` collapses INCOMPARABLE to `.eq`, so
  a low-priority `[Ord α] → PyLe α` default would make `1 ≤ "a"` true, silently removing the need
  for `Comparable` and making every heap theorem unfaithful to Python while still compiling. That is
  why `driver.py` BINDS `[PyLe αₚ]` in the generic preamble instead of letting it be derived.

- **A contracted function with no proof sidecar can HANG the build.** The generated placeholder is
  `mvcgen [...]` then `try taste?` then `all_goals sorry`, and on a large postcondition `taste?`'s
  `simp_all` does not come back — one `heapq` spec took 53 minutes before it was killed. Worse, the
  generated module is imported by `Libraries`, which `py2lean` needs, so the transpiler cannot be
  rebuilt to regenerate the file that is hanging it. `taste?` needs its own heartbeat budget.

- **`pastalean refute` cannot see a postcondition that does not mention `Result()`.**
  `src/refute/obligations.py:105-107` selects only `Ensures` clauses satisfying `_mentions_result`,
  so a void mutator's entire contract is invisible to counterexample search. That is exactly the
  shape a library like `heapq` needs, and refute would have caught `⦃True⦄ heapify x ⦃is_heap x⦄`
  being false in seconds.

- **`try`/`except`/`else` folds the `else` body into the `try`.** An exception raised by the `else`
  branch is caught by the handler instead of propagating, which CPython would not do.

- **`lake build PastaBench` is red on four goldens, and nothing routine runs it.** PastaBench is not
  a default lake target, so neither `lake build` nor PALC covers it. A full
  `.venv/bin/python PastaBench/pastabench.py regen` now writes 465/465 without degrading, but four
  of the regenerated modules do not elaborate, each from type inference in the working tree rather
  than from the contract pipeline: `ContinuousSubarrays` and
  `LongestContinuousSubarrayWithAbsoluteDiffLessThanOrEqualToLimit` now ascribe
  `sortedcontainers.pySortedListEmpty` as `PySet Int` while indexing it as a list;
  `CircularPermutationInBinaryRepresentation` gets `Array ℤ` where the ascription says `List ℤ`; and
  `MinimumTimeToCompleteTrips` renames a LOCAL named `time` to `time'rn`, which then resolves to
  `Type`. Then put PastaBench behind something that runs, or it will rot again.

- **`mvcgen` is deprecated syntax** (`use `vcgen` instead`, since 2026-08-21), and the whole
  `Std.Do` proof mode is deprecated in favour of `Std.WP` (2026-09-23). Our loop proofs and the
  generated preamble (`import Std.Tactic.Do` / `open Std.Do`) are on the old one; the deprecation is
  invisible because the proof files `set_option linter.all false`. Not yet worth migrating: in
  v4.37.0-rc2 `vcgen` has no in-tree *users* (the stdlib's own 25 `mvcgen` call sites each carry
  `set_option linter.deprecated.syntax false`), and `Std.WP` ships no replacement for the `⦃⌜P⌝⦄ prog
  ⦃⇓r => ⌜Q⌝⦄` triple our specs are written in — so we would be inventing the encoding ahead of
  upstream. `vcgen` does reuse the same `invariants ·` syntax, so the move should be mostly
  mechanical once the triple lands. Migrating may also be the only lever on `heapq`'s build cost:
  `mvcgen` on the generated `heapsort` takes ~22 s before the first case is reached (one internal
  `rfl` accounts for ~18 s of it), and that is independent of the simp set it is given — no
  `[-lemma]` erasure, and no change to the hand-written tactic script, moves it.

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
