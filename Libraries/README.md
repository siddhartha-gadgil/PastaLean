# Libraries

`Libraries` is the Lean library that models Python's standard library and a few third-party
modules. A generated program `open`s it alongside `PastaLean`, so a Python `import heapq` becomes a
set of calls into `Libraries.heapq`.

A library directory is discovered by name alone: `get_supported_libraries()`
(`src/transpile/driver.py`) scans `Libraries/` and takes every subdirectory name as a supported
import. That is the only auto-derived part. Everything else is a hand-edited `match` arm, and
nothing checks that you wrote all of them, so work through the checklist below rather than
pattern-matching on one existing library.

Shipped today: `bisect`, `collections`, `datetime`, `functools`, `hashlib`, `heapq`, `itertools`,
`json`, `math`, `numpy`, `operator`, `pandas`, `passta`, `random`, `re`, `scipy`,
`sortedcontainers`, `string`. `pastalean libraries` prints the list.

## The layouts

There is no single library shape. Six distinct ones are in the tree; pick the one that matches what
you are modelling before you start.

### 1. Pure function library

The common case: a module of free functions with no in-place mutation. `Libraries/math`,
`Libraries/collections`, `Libraries/json`, `Libraries/functools`.

```
Libraries/<lib>/<Lib>Def.lean    the Lean implementations
Libraries/<lib>/Mapping.lean     <lib>Members : List (String × Lean.Name), plus the derived lookup
```

The mapping returns a Lean name per Python member. Write the LIST; `python<Lib>MemberMap?` is one
line deriving the lookup from it (`<lib>Members.lookup member`). The list is what makes the members
enumerable, which is what `Registry.libraryMembers` serves to the Python driver for `from <lib>
import *` and what the drift guards in `PALC/Libraries/TestBehaviourSync.lean` walk. A `match` with
no list behind it silently opts your library out of both.

Return shapes for type inference live in `Libraries/TypeBehaviour.lean`, not here; see the split
rule below.

### 2. Mutating library

A member that mutates its first argument in place (`heapq.heappush(h, x)`,
`bisect.insort(xs, x)`). Lean has no in-place mutation, so the library declares *how* the call
rebuilds its argument and the core code generator lowers it. The declaration is a
`LibraryMutator` (`Libraries/Mutator.lean`) inside a `Behaviour` record:

```lean
("insort",       { mutator := some { stmtFn := ``pyInsortRight } }),
("insort_right", { mutator := some { stmtFn := ``pyInsortRight } }),
```

`Registry.libraryMutatorMembers` filters the behaviour tables for the records carrying one and
serves the qualified names (`"heapq.heappush"`) to the Python driver over `libraryInfo`, so the
top-level state threading on the Python side mirrors no Lean fact of its own. Declaring the
`mutator` is all that is needed.

A statement call `f(x, …)` lowers to `x := stmtFn x …`. A value call `y = f(x, …)` needs either
`valueRest?` (two functions, one for the value and one for the rebuilt argument) or `paired := true`
(one function returning `(value, newFirstArg)`, which is the shape PastaLean's own mutation
threading produces, so a converted library needs no wrappers).

A member that mutates a slot other than the first declares it: `mutates := [1]` for
`shutil.copyfileobj(src, dst)`. With several indices `stmtFn` returns them as a right-nested tuple,
in that order, and each is stored back.

A mutating METHOD on a library-owned object (`sl.add(x)` where `sl = SortedList()`) is the same
record on the member's own `Behaviour`: once the receiver is tagged with the module (through
`constructsObject`), codegen reads `mutator` for the method name. No library name needs to
be added to the core table — `Libraries.builtinMutator?` is for the BUILTIN containers only.

The inference twin of a mutator is `teaches?`: `heappush(h, x)` makes `h` hold `x`'s type, which
drives the widening chain. Because `mutator` carries a checked Lean name it cannot live in
`TypeBehaviour.lean`, so a member with both ends up declared in two files. See the split rule below.

`Libraries/bisect` is the small example, `Libraries/heapq` the full one.

### 3. Class library

`Libraries/datetime`. The Lean side is ordinary structures and methods across several files
(`Timedelta.lean`, `Date.lean`, `Datetime.lean`, …). What makes it a different layout is that the
Python side needs to see *classes*, not functions: dispatch, effect analysis and type inference all
treat `d.isoformat()` as a method on a user class.

So `Mapping.lean` holds `datetimeClassDecls`, a string of JSON IR declaring each class — fields,
method signatures, `@overload` operands, effect modes, bodies omitted. `Registry.classLibraryDecls?`
returns it and `Registry.classLibraries` lists the libraries that have one. The driver's
`inject_class_libraries` (`src/transpile/driver.py`) injects those declarations into any program that
imports the library, flagged `_library`; codegen then emits nothing for them and resolves names
through `open Libraries.datetime`.

The two lists are hand-duplicated. `py2lean.lean`'s `libraryInfo` task iterates `classLibraries` and
looks up `classLibraryDecls?`, so a library present in the second but absent from the first is
silently invisible to the driver with no error. Add to both.

The JSON IR is also kept in step with the Lean structures by hand. Changing a signature, adding a
raising method or adding an operator means editing both.

### 4. Converted library

`Libraries/heapq`, and only `Libraries/heapq` today. The Lean implementation is not hand-written: it
is PastaLean's own translation of a contract-annotated copy of CPython's source, with the generated
contracts discharged by hand-written proofs.

```
Libraries/heapq/cpython/heapq_core.py            vendored CPython
Libraries/heapq/cpython/heapq_core.contracts.py  the same file plus Requires/Ensures
Libraries/heapq/Converted.lean                   generated, never hand-edited
Libraries/heapq/ConvertedSpec.lean               generated @[spec] contracts
Libraries/heapq/proofs/                           the only hand-written Lean
Libraries/heapq/Mapping.lean                      dispatch only
```

`Libraries/heapq/README.md` gives the regeneration command and what is and is not hand-written. Read
it before adding a second converted library. The ordering constraint in `Libraries.lean` matters:
`Converted` → `proofs.*` → `ConvertedSpec`, because the proofs are stated about the definitions and
must elaborate between the two.

### 5. Structure dot-notation library

`Libraries/pandas`. Methods are resolved by Lean's own namespace lookup on the receiver's type
rather than through a member map: `df.sum()` emits `df.sum`, which resolves to
`Libraries.pandas.DataFrame.sum`. Where a method exists on more than one type with different result
types (`Series.sum : Float` vs `DataFrame.sum : Series`), `Dispatch.lean` declares a one-method
typeclass with the result as an `outParam` and instance resolution picks the implementation.

Be aware that the ~20 method entries in `pythonPandasMemberMap?` do not fire. The driver stamps
`library_module` on an `Attribute` only when the receiver is a *module* name
(`_annotate_library_refs_in_expr` in `src/transpile/driver.py`), and `df` is a variable. Only the
constructor entries (`DataFrame`, `Series`, `read_csv`) are reachable through the map.

### 6. Tracked-variable library

`Libraries/sortedcontainers`. A `SortedList` is a plain sorted Lean `List`, so `len`, `in`,
subscript and iteration use the ordinary list protocols, but `add`/`remove`/`discard` must maintain
sort order instead of set semantics. The code generator tracks which variables hold one in a bespoke
`sortedVars : HashSet Name` field on `PyGen.State` (`PastaLean/Codegen.lean`), with `"SortedList"`
hardcoded as a string there and again in `PyGens/Calls/SpecialCalls/Collections.lean`.

The generic replacement already exists: `Behaviour.constructsObject` plus `libObjVars`, which
`Libraries/hashlib` uses (`m = hashlib.md5()` records `m ↦ "hashlib"` so `m.update(…)` routes
through `Registry.libraryMethod?`). The comment on `sortedVars` says as much. If you need this
shape, prefer `constructsObject`; do not copy `sortedVars`.

## The registration checklist

For a pure function library, seven edit sites across five files.

1. `Libraries/<lib>/<Lib>Def.lean` — the runtime implementations.
2. `Libraries/<lib>/Mapping.lean` — `python<Lib>MemberMap? : String → Option Lean.Name`.
3. `Libraries/Registry.lean` — the `import Libraries.<lib>.Mapping` line.
4. `Libraries/Registry.lean` — an entry in `libraryMemberTable`.
5. `Libraries/TypeBehaviour.lean` — the `<lib>Behaviours` table, in a `namespace Libraries.<lib>`
   block. Note that this is *not* in your library's own directory.
6. `Libraries/TypeBehaviour.lean` — an entry in `typeBehaviourTable`, and in `bareTypeLibraries` if
   the library is star-importable.
7. `Libraries/Registry.lean` — an entry in `behaviourTable`, and in `bareLibraries` if
   star-importable.

Sites 4, 6 and 7 are list entries pointing at your library's tables, not `match` arms — the lookups
(`pythonLibraryMap?`, `memberBehaviour?`, `memberTypeBehaviour?`, `bareBehaviour?`,
`bareTypeBehaviour?`) are derived and never need editing.

Then, conditionally:

- Transcendentals (a member whose result is irrational, so exact mode must lower it to
  noncomputable `ℝ`): `Libraries/<lib>/Mapping.lean` gains `python<Lib>MemberMapReal?` and possibly
  `python<Lib>MemberMapExact?`, `Registry.lean` gains arms in `pythonLibraryMapReal?` /
  `pythonLibraryMapExact?`, and the Python side needs the mirrored entry in
  `REAL_TRANSCENDENTAL_MEMBERS` (`src/transpile/driver.py`). The two tables are not derived from each
  other.
- Raising members (a call that can raise a Python exception, so it makes its enclosing function
  exception-effectful exactly as a `raise` does): a `<lib>RaisingMembers : List String` in your
  `Mapping.lean`, spliced into `Registry.raisingLibraryMembers`. The driver reads that over the
  `libraryInfo` backend task, so it is declared once, in Lean.
- IO members (a call that reads or advances global mutable state, as `random`'s generator does):
  add the module to `Registry.ioEffectfulLibraries`. If the members also need to run under the pure
  proof monad, add a `*Proof` twin per member, a `python<Lib>MemberMapProof?`, and an arm in
  `Registry.pythonLibraryMapProof?`. `Libraries/random` is the worked example.
- Nested namespaces (`scipy.special`): an entry in `LIBRARY_SUBMODULES` (`src/transpile/driver.py`).
- `Libraries.lean` — add your modules. It is the root module of the `lean_lib`, and it is currently
  an incomplete duplicate of what `Registry.lean` imports transitively (`hashlib`, `operator`,
  `string`, `random` and `sortedcontainers` are missing). It matters for modules nothing else
  imports — a `Theorems<Lib>.lean`, say — which would otherwise never be built.

A mutating library adds the `mutator` half of each record in `Mapping.lean` (one or two more sites).
A class library adds the two hand-duplicated lists in `Registry.lean`. A converted library adds the
vendored source, the contracts copy, `Converted.lean`, `ConvertedSpec.lean`, `proofs/`,
`proofs/specs/<theorem>.lean` and the ordered block in `Libraries.lean`.

Two notes on what the checklist does not protect you from. First, `Registry.libraryMemberTable`
covers 17 modules while `behaviourTable` and `typeBehaviourTable` cover 11, so every member of `re`,
`random`, `operator`, `string`, `pandas` and `passta` currently infers as `.unknown`. Those six are
listed wholesale in `noBehaviourAllowed` (`PALC/Libraries/TestBehaviourSync.lean`), which guards that
every *other* mapped member carries a `Behaviour`. Second, listing a member in a `Behaviour` table
does not make it exist: a member with a return shape and no implementation translates to
`pyUnsupported` rather than failing. Check that every member you declare is also mapped.

## TypeBehaviour.lean versus Mapping.lean

A `Behaviour` record (`Libraries/Behaviour.lean`) says everything the transpiler needs about one
callable beyond "it maps to Lean function F". Its fields are tagged `[inference]` (`returns`,
`teaches?`) or `[codegen]` (`mutator`, `infiniteIter`, `keyedVariant`, `cmpKeyWrapper`,
`constructsObject`).

The file a record goes in is decided by one question: **does it carry a checked `Lean.Name`?**

- `mutator` and `keyedVariant` do. Elaborating `` ``Converted.heapify `` or `` ``pyInsortRight ``
  drags the library's runtime shim into the import closure, and through it `PastaLean.PyAPI` and
  Mathlib. A record with either of these must live in the library's own
  `Libraries/<lib>/Mapping.lean`, which `Registry.lean` imports.
- Everything else — including the other three codegen fields, which are a `Bool` or a small
  inductive — carries no name and goes in `Libraries/TypeBehaviour.lean`, which imports only
  `TypeInfer.PyType` and `Libraries.Behaviour`.

The reason to hold that line is the standalone `typeinfer` binary. It runs inference as a pure
`Json → Json` pipeline with no `Environment` at all, so pulling Mathlib in would cost it its whole
reason to exist. The measured difference is real: `.lake/build/bin/typeinfer` is 187 MB against
`py2lean`'s 485 MB. `TypeInfer/Rules.lean` therefore imports `Libraries.TypeBehaviour` and
`Libraries.Behaviour`, and deliberately not `Libraries.Registry`.

In practice:

- Most libraries have no name-carrying field at all, so the whole record lives in
  `TypeBehaviour.lean` and `Mapping.lean` keeps only the member map plus a one-line comment saying
  where the behaviour went. `itertools`, `math`, `collections`, `hashlib`, `functools`, `json`,
  `numpy`, `scipy` and `sortedcontainers` are all this case — note that `itertools`'s
  `infiniteIter` and `hashlib`'s `constructsObject` are codegen fields sitting happily in
  `TypeBehaviour.lean`, because neither names anything.
- A library whose members carry *only* a `mutator` or `keyedVariant` is declared once, in
  `Mapping.lean`. `bisect` is this case, which is why `memberTypeBehaviour?` returns an explicit
  `none` for it.
- A member with a name-carrying field *and* a return shape must be declared **twice**, once per
  file, and the two must agree. `heapq` is the only library in this position today:
  `heapqBehaviour?` in `heapq/Mapping.lean` and `heapqTypeBehaviour?` in `TypeBehaviour.lean`.

`PALC/Libraries/TestBehaviourSync.lean` guards the split. It enumerates every declared member and
checks that where BOTH views declare one they agree — on `returns` over a spread of argument types,
on `teaches?`, and on the three plain codegen fields. It guards non-contradiction rather than
equality, because a one-sided declaration is legitimate: `heapq.heapify` carries a `mutator` and no
type at all, and every `bisect` member carries only codegen fields. It also guards that the two
bare-name chains (`bareLibraries` / `bareTypeLibraries`) differ only by `bisect`, and that no bare
name is claimed by two libraries — the chains resolve first-wins, so a collision would silently hand
one library's member to another.

## Tests

A new library is expected to carry two kinds of test.

An end-to-end Python program in `example_scripts/libraries/`. `tests/test_libraries.py` runs each one
under CPython and under `pastalean run`, and requires identical stdout. A program that reads the
clock or any other ambient state must print only clock-independent facts
(`example_scripts/libraries/datetime_zones.py` shows the pattern). Run it with:

```bash
uv run python tests/test_libraries.py
```

A Lean unit check in `PALC/Libraries/<lib>/`, built by `lake build` and `lake test`. These are
`#eval` / `#guard` / `#guard_msgs` over the runtime functions directly; a failing `#guard` fails the
build. See `PALC/Libraries/collections_test.lean` or `PALC/Libraries/numpy/numpy_test.lean`.

Note what PALC does and does not cover. PALC translates every program under `example_scripts/` and
compile-checks the emitted Lean, so it catches a library that breaks codegen or elaboration. It does
not run anything. No library's runtime *semantics* are regression-tested end-to-end except through
`tests/test_libraries.py`, which is why the `example_scripts/libraries/` file is not optional.

`pandas`, `sortedcontainers`, `hashlib` and `string` have no `.py` anywhere under
`example_scripts/` today, so PALC does not even compile-check a program that imports them. `string`
has no Lean unit check either.

## Where libraries leak into the code generator

The stated invariant is that the code generator names no specific library. It holds for every path
driven by a `Behaviour` record, and it is worth keeping. It does not hold everywhere:

- `PyGens/Calls/SpecialCalls.lean` hardcodes `#["collections", "heapq", "itertools", "functools"]`,
  and `SpecialCalls/{Collections,Itertools,Functools}.lean` each match their module name literally.
  This is the layer a variadic or callback-taking member has to go through, so a new library of that
  kind will need an edit here.
- `sortedVars` and the two `"SortedList"` string literals described above, one of which sits inside
  the `collections` lowerer.

If your member fits a `Behaviour` field, use it. Reach for `SpecialCalls/` only when the call shape
itself — not the function it maps to — is what differs.
