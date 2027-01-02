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
- **SMT step (`--smt`, `Refute/Smt.lean`, `docs/resources/smt.md`)**: off by default. Keep one solver process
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
- **`math`**: exact-mode `math.pow` silently truncates a negative exponent (`pyMathPowExact` applies
  `y.toNat`, so `math.pow(2, -1)` is `1` where CPython gives `0.5`). Fixing it is a decision about
  whether exact `math.pow` stays in `ℤ` or widens to `ℚ`, which is what CPython's float result
  models. The real (`ℝ`) map covers only `sqrt exp log log2 log10 sin cos tan pi e`, so in exact
  mode `asin`/`acos`/`atan`/`sinh`/`cosh`/`tanh`/`expm1`/`log1p`/`radians`/`degrees`/`hypot`/`atan2`
  still fall back to `Float` and stay unprovable. `math.log1p` is computed as `log(1 + x)`, which
  loses every significant digit near zero: `math.log1p(1e-20)` is `1e-20` in CPython and `0.0` here.
  `math.prod` takes only a `List Int`.
- **`re`**: possessive quantifiers and atomic groups, Unicode classes beyond ASCII,
  `finditer`, `subn`, `Pattern.groups`/`groupindex`, `Match.groupdict`, `re.error` details.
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

## Strings

- **A `+` or space sign flag in a format spec is ignored.** `f"{42:+06d}"` gives `42` where CPython
  gives `+00042`, because `pyFmtApply` parses a fill, an alignment, a bare `0` and a width, and
  nothing between the alignment and the `0`. The argument reaching `pyFmtApply` is already rendered
  and carries no `+`, so the flag has to be honoured before the number is stringified.
- **`str.format` cannot tell a rendered string from a rendered number under a bare `0`.**
  `"{:05}".format("-42")` pads after the sign and gives `-0042`, and `"{:05}".format("ab")` right-aligns
  to `000ab`; CPython leaves a string left-aligned under a bare `0`, giving `-4200` and `ab000`. An
  f-string cannot reach either case, because `pyFormatSpec` requires a numeric type.
- **`str.rpartition` has no entry in `pythonMethodMap`**, so the call falls through to a Lean field
  access and the program does not translate.
- **`chr` of a lone surrogate records a `ValueError` instead of returning a one-character string.**
  CPython gives `'\ud800'`; a Lean `String` is a sequence of scalar values and cannot hold one, and
  `Char.ofNat` silently turns it into NUL. `pyChr` now reports the error through `pyPanic`, so the
  value is still wrong but `pastalean refute` can see it. An exact answer needs the string runtime
  rebuilt over code points or WTF-8. `Libraries/json/Decoder.lean` calls `pyChr` twice, so decoding
  a `\ud800` escape reports the same error.
- **`str.encode` and `bytes.decode` know three codecs**, UTF-8, ASCII and Latin-1, and take no
  `errors` argument. Any other codec is a runtime error rather than wrong bytes.
- **`PyBytes` has `len`, `decode`, equality and printing, and nothing else.** Iteration, indexing,
  slicing, `in` and hashing are left out on purpose, so a program that needs one fails to elaborate
  instead of quietly answering about code points.
- **`hashlib` holds its message as text**, so a chunk of bytes that is not valid UTF-8 is a runtime
  error where CPython hashes it.
- **`float()` does not read non-ASCII decimal digits**, which CPython accepts, and `str.istitle` has
  no entry in `pythonMethodMap`. Both want the same character tables `int()` and the `isX`
  predicates now use.

## Translator

- **A `finally` clause that assigns a hoisted `let mut` emits Lean that does not elaborate.** The
  block body and handlers are spliced so they can reassign the hoisted variable, but the `finally`
  becomes a nested Lean `finally`, from which Lean forbids mutating an outer `let mut`:
  "A `finally` block cannot reassign the `mut` variable `seen`". Reproduce: a `try`/`finally` whose
  `finally` assigns a name that is also read after the block.

- **An exception- or IO-effectful helper called in a plain assignment is emitted without its `←`.**
  A call to a `PyProofM`-returning helper in `let mut total := announce(...)` binds the monadic
  value rather than awaiting it, so the result does not elaborate. The same call in a `return` or
  an expression statement is awaited correctly.

- **Container dunders on a user class emit no instance, so `len(obj)` / `obj[i]` / `x in obj` do not
  elaborate.** `isInstanceDunder` (`PastaLean/PyGens/UseCases/ClassDef.lean`) covers `__abs__`,
  `__bool__`, `__eq__`, `__hash__`, `__le__`, `__lt__` and `__neg__`; `__len__`, `__getitem__`,
  `__setitem__`, `__contains__` and `__iter__` are absent, so a class defining them gets no `PyLen` /
  `PyGetItem` / `PySetItem` / `PyContains` / `PyIterable` instance and the use site fails with
  "failed to synthesize instance of type class". `binaryDunderClass?` likewise has no `__pow__`, so
  `__pow__` yields no `PyHPow` instance. The method bodies themselves translate; only the instances
  are missing.

- **`--heap` does not allocate a cell for a mutated closure capture, so the emitted Lean does not
  elaborate.** A `nonlocal` counter lowers the sibling correctly — `_make_counter'bump` takes
  `count : PastaLean.Ref Int` and uses `readRefM`/`writeRefM` — but the enclosing function binds
  `let count := (0 : Int)` and passes that `Int` straight in, with no `allocRef`, so both twins fail
  with "Application type mismatch". Reproduce: `nonlocal` counter returned from its enclosing
  function, translated with `--heap`; the value-mode translation of the same program emits
  `pyUnsupported` instead, which is why nothing caught this.

- **A boxed (`PyAny`) receiver with a concrete needle fails for `PyContains` only.** `2 in xs` where
  `xs` is boxed reports "failed to synthesize `PyContains PyAny ℤ`": the needle keeps its ascribed
  type, so no coercion fires, and `PyContains`'s `β` is an `outParam` (deliberately, to pin an
  otherwise-unconstrained argument), which rejects the generic `[PyToValue β]` instance that fixes
  `PyCount`/`PyFind`/`PyIndex`/`PyRemove` — "cannot find synthesization order".

- **`PastaBench/leetcode/LongestConsecutiveSequence` goldens are stale.** `s.remove(y)` now emits
  `pyRemove`, not `pySetRemove`; `Generated.lean` and `Proofs.lean` need regenerating (the instance
  reduces to `pySetRemove`, so the proofs should carry over under the rename).

- **A Python tuple is a Lean product, so three shapes diverge.** `(1,)` has no Lean counterpart
  and lowers to the bare element, so `print((1,))` prints `1`. `(a, b, c)` IS `(a, (b, c))`, so a
  boxed `(1, (2, 3))` is indistinguishable from `(1, 2, 3)` and prints as the latter; flat tuples
  win because they are far more common. `PyToValue`/`CoeHead` cover arities 2, 3 and 4, so a boxed
  5-tuple nests from the fifth element on. Fixing any of these means a real `PyTuple` runtime type
  rather than reusing `×`.

- **A MODULE-LEVEL empty container whose element stays un-inferred still goes stuck.** `out = []`
  followed only by `len(out)` / `print(out)` at module scope emits a bare `let out := []` and Lean
  reports "Failed to infer type of definition". The same shape inside a function now degrades to
  `List PyAny` (`anyFillLocals`, `TypeInfer/Solve/Stamp.lean`), but `stampNodeWith` deliberately
  writes only `_bench_ty` at module scope and inside the `__main__` guard, to keep value-mode output
  byte-identical, so no `_ty` reaches codegen there.

- **A method body never rebinds a threaded top-level FUNCTION's mutated argument.** `def push(xs, v):
  xs.append(v)` called as `push(xs, 4)` inside a method loses the mutation: the backend's
  `threadTopLevelCalls` (`Transform/ClosureConvert.lean`) runs on top-level `FunctionDef` bodies and
  the `__main__` guard, and `classMethodDef` (`UseCases/ClassDef.lean`) never calls it. Rebinding it
  from the Python side instead does not work: the function's own `return xs` is added at CODEGEN,
  after type inference, so inference sees `xs = push(xs, 4)` against a `None`-returning callee and
  types `xs` as `Option (List ℤ)`. For the same reason `_thread_method_params` (`driver.py`)
  deliberately does not count such a call as mutating the method's parameter.

- **A self-mutating method that RETURNS a value is not projected when called from another method.**
  `a = self.tick()` (where `tick` does `self.n = self.n + 1; return self.n`) fails to elaborate with
  "`self.tick` has type `ℤ × Counter` but is expected to have type `ℤ`", while the same method called
  from `main` (`print(c.tick())`) compiles. The callee side is right — it returns `(value, self)` —
  but `userValueMutatorRhsLowering?` (`Calls/CallShared.lean`) bails on `unless (← hasVar receiver)`,
  and `self` is not a registered mutable var in a method that does not itself mutate `self`
  syntactically. Behind that sits a missing fixpoint: `_method_mutates_self_raw`
  (`node_visitor.py`) does not treat `self.m(…)` on a mutator `m` as mutating self, so `twice` is
  classified non-mutating. Fails loudly, so it is not a wrong answer.

- **Six libraries declare no `Behaviour` at all.** Every member of `re`, `random`, `operator`,
  `string`, `pandas` and `passta` infers as `.unknown`; `re.findall` → `list[str]` and `re.match` →
  `Optional[Match]` are the ones worth having. They are exempted wholesale in `noBehaviourAllowed`
  (`PALC/Libraries/TestBehaviourSync.lean`), which guards every other mapped member. `scipy.odeint`
  is the one straggler inside a covered library.

- **`random.shuffle` declares no `mutator`,** so codegen lowers the call to a discarded
  `let _ := …` and the mutation is lost (differential-verified: Lean `[1,2,3,4,5]` vs CPython
  `[2,3,1,5,4]`). Listed in `knownMissingMutators` (`PALC/Libraries/TestBehaviourSync.lean`), whose
  guard fires once it is fixed. `random`'s members are `IO`, so the mutator has to thread the
  generator state as well as the list.

- **An UNANNOTATED function that mutates a list parameter and returns it fails to elaborate.**
  Parameter threading makes the body return `(xs, xs)` while TypeInfer's return-type ascription wraps
  it in `show List Rat from …`, so the pair is checked against the element type. With an explicit
  `-> list[int]` annotation no ascription is emitted and the same body compiles.

- **`popitem` has no rebuild runtime.** It is a declared mutator (`Libraries.builtinMutator?`), so
  every analysis threads it, but `statementMutatorRebuild?` has no `pyDictPopitem*` to rebuild with
  and lists it as an exception; `d.popitem()` fails to elaborate. Python pops the LAST inserted
  item, which `Std.HashMap` does not model, so the runtime needs a decision first.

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

- **Mutating a container's elements through a loop variable writes back only in the addressable
  case.** `forElemWriteback?` (`PyGens/UseCases/ControlFlow.lean`) covers `for ls in lists:
  ls.append(42)` — a `Name` iterable and a `Name` target — by re-assigning `lists[i] := ls` at the
  end of each iteration. It still silently drops the mutation when (a) the iterable is not a bare
  name, so there is no slot to write back to (`for v in d.values(): v.append(7)` needs
  `d.items()` + `d[k] = v`; likewise a slice or a call), or (b) the body contains `break`/`continue`,
  which jumps past the trailing writeback — a correct lowering would have to emit the writeback
  before every such jump, or Python's reference semantics would have to be modelled outright.
- **A list literal for an `Optional[list]` parameter** (`count([])` with `xs: Optional[List[int]]`):
  the `[]` coercion to `Option` gets stuck on the element type.
- **A function-valued PARAMETER has no type, and untyped it can HANG the build.** `def JSONArray(s,
  idx, scan_once)` called from a closure that passes itself (CPython's `json/scanner.py` shape)
  translates cleanly in ~1.3 s — the closure is lifted to a `partial def` and nothing degrades — but
  the emitted `fun scan_once ↦ …` is an untyped higher-order binder, and Lean then elaborates
  unboundedly: killed at 900 s with no output and no error. Annotating it
  (`scan_once: Callable[[str, int], tuple]`) fails FAST instead, with `?m.1` / "Expected a function
  because this term is being applied to", because `TypeInfer.ofAnnotation` does not lower `Callable`
  to a function type. `PyType` already has a `.fn` constructor; it is not wired through inference or
  codegen. The silent-hang half is the dangerous one — it has no diagnostic to act on, and a library
  module that hangs is imported by `Libraries`, so the transpiler cannot be rebuilt to regenerate it.
  The same defect gates `json/decoder.py`, which reaches it by a different route: `def JSONObject(…,
  _w=WHITESPACE.match)` binds a BOUND METHOD as a parameter default, so every `_w(s, end).end()` is a
  call through an untyped function-valued name. 98 of decoder.py's statements degrade, and that one
  cause accounts for the bulk of them; `pairs_append = pairs.append` is the same thing as a local.
  Calling the method directly (`WHITESPACE.match(s, idx).end()`) translates and runs correctly.
- **A `bytes` literal CRASHES the IR serializer** rather than degrading. `HAS_UTF8 =
  re.compile(b'[\x80-\xff]')` (json/encoder.py:20) and `json/__init__.py`'s `detect_encoding` make
  `pastalean translate` die with `TypeError: Object of type bytes is not JSON serializable` at
  `driver.py:1918` `json.dumps(data)` — exit 1, no Lean written, even under best-effort, because the
  crash happens at serialization time AFTER the degradation pass that was meant to catch it. Worth
  fixing for the diagnostic alone: a construct nobody has implemented should degrade to
  `pyUnsupported`, not take the whole translation down with no partial output to inspect.

- **Tuple protocol coverage is uneven past arity 2.** `PySort` has only the `(α × α)` base, so
  `sorted(("a", "b", "c"))` fails to synthesize, and there is no `PyLen` instance for a tuple at all,
  so `len(t)` fails too. Both fail LOUDLY at elaboration, unlike issue #48's silent wrong answers, so
  they are a gap rather than a fidelity bug. Any recursive instance added here must require a PRODUCT
  tail (`α × (β × γ)`), which is what #48 turned on.
- **`getattr(obj, computed_name)`** is not translated (dispatch over the class's method names).

- **Callee parameter types do not flow back to callers** in TypeInfer: `def g(d): return f(d)` leaves
  `d` untyped even when `f`'s `d` is inferred `dict[str, int]` (refute works around it for its checkers
  with `refine_params`). Interproc only flows argument types into callee parameters.

- **A bare top-level `main()` call** (no `if __name__ == "__main__":` guard) emits the twins `main'`
  and `main''rn` but no `def main`, so `pastalean run` fails with `Unknown identifier main`. Affects
  every program written that way, not just a particular library.

- **Lambdas whose body raises** (`lambda: timedelta(days=10**9)`): the lambda is not lowered as an
  action, so calling it neither awaits nor propagates the exception.
- **User exception classes** (`class MyError(ValueError)`): the hierarchy table in `Core.lean`
  (`pyExcParent`) covers builtins and modelled libraries only.
- **Insertion-ordered dicts**: typed `dict[K, V]` is `Std.HashMap`, so iteration order differs from
  CPython; boxed (`PyAny`) dicts already keep insertion order.
- `x is not None` narrowing on attributes (`if self._tz is not None: self._tz.f()`) — only names are
  narrowed; the code has to bind a local first.

- **A local that shadows a module-level function degrades the inferred type.** In `count_char`
  below, the local `total` shadows the module-level `def total`, and TypeInfer gives the function
  result `PyAny`; renaming the local to `hits` infers `Int` for the same body. The shadowed local
  is also renamed to `total'rn`, which is the marker the FFI uses to find runnable twins. Nothing
  is published wrongly, because the mangled name is local to a `def`, but the `PyAny` result is
  what stops Nerodia exporting the function at all.

- **`pyPanic` errors are not catchable.** A runtime error raised from pure runtime code (`list.remove`
  on a missing element → `ValueError`, `set.remove` → `KeyError`, out-of-range indexing) is
  `pyPanic`: it records the kind in `pyErrorLog` so `pastalean refute` sees it, but it evaluates to
  `default`, so a surrounding `try`/`except` in the source does not fire and execution continues with
  a wrong value. Making these catchable means lifting the affected container methods into
  `PyExcept`, which changes the type of every caller.

## FFI (`FFI/PastaFFI/`)

Lean → Python works end to end: `#export_rn` publishes a translated module and CPython calls it.
`demo/run_differential.py` runs 1,273 checks over `demo/cases.py` (integers including big ones,
strings, lists, dicts, sets, tuples, floats, the raising and panicking paths, the functions that
write to a parameter, and the aliasing cases) against CPython and passes. Known gaps:

- Positional arguments only; a Python keyword call is rejected by arity.
- A `pyPanic` carries only its kind (`IndexError`), not the message, because that is all
  `pyErrorLog` records. The raised Python exception therefore has an empty message.
- `str.upper()` and `str.lower()` are ASCII only, because Lean's `Char.toUpper` is: `upper_first`
  of `"αβγ"` gives `"Αβγ"` under CPython and `"αβγ"` here. This is the translation, not the FFI,
  and `demo/run_differential.py` carries it as a known divergence that fails if it ever agrees.
- `PyLit.double` cannot be read into `PyAny`, whose float field is a `Rat`.
- A dyadic literal outside the float range (`{"float": [1, -2000]}`) overflows on the Python side.
- The C shim is built by `src/ffi/build.py`, not by Lake: a Lake `target` would compile it with `leanc`,
  which has no libc headers.
- One process holds one program: a shared object stays mapped for its life. Loading different
  sources a second time raises rather than silently calling the first, and the way to publish more
  than one program is to pass them all to a single `load`.

## FFI (`FFI/Nerodia/`)

The Nerodia package publishes the same programs as `FFI/PastaFFI/`: `#py_export_rn` and
`#py_export_lean` write the `@[py_module_fn]` wrappers, `PastaFFI/Bridge.lean` adds the tuple and
dict marshalling Nerodia does not supply, and both `PyExcept` and `pyPanic` arrive as native
Python exceptions. `demo/run_demo.py` and `demo/run_arrays.py` pass. Known gaps:

- CPython 3.14 or newer, built shared and not free-threaded, and nothing installs it: the package
  is built by hand from its own directory, and the root `lakefile.toml` does not require it.
- A `pyPanic` carries only its kind, as in `FFI/PastaFFI/`, and the Lean runtime still writes the
  panic trace to stderr before the exception is raised.
- Nerodia rejects a dotted Python name, so a name two programs both want is disambiguated with
  `_` (`Plain_gcd`) rather than `.`.
- A declaration whose inferred result is `PyAny` crosses through `FFI/PastaFFI/` and is skipped
  here, since Nerodia has no instance for it. `demo/cases.py`'s `count_char` is one: 32 of its 33
  functions cross here against 33 through PastaFFI.
- `packagesDir` points at the repository root's `.lake/packages`, so building this package clones
  Nerodia into the root's packages directory. Running `lake update` here rewrites
  `FFI/Nerodia/lean-toolchain` to Nerodia's own `v4.37.1`; it has to be put back to the root's
  toolchain or Mathlib's build artifacts stop matching.

## PastaBench

- **Four proofs no longer elaborate**, against the current runtime: `humaneval/XOrY`,
  `humaneval/CountDistinctCharacters` (`PastaLean.PySet.length` is gone, and an instance no longer
  synthesises), `humaneval/EvenOddCount` (`Int.fst`/`Int.snd` projections on what is now an `Int`),
  and `humaneval/SortEven` (unsolved goals). These predate the December 2026 contracts rename and
  the warning cleanup; both were checked against `HEAD` and reproduce there unchanged. The cause is
  that `PastaBench` is not a default Lake target, so nothing builds it and it drifts from `PyAPI`.
  Worth either adding a periodic build or regenerating the affected entries.
