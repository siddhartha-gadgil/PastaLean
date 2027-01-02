# PastaLean — orientation for AI sessions

PastaLean is a **Python → Lean 4 transpiler**. It takes ordinary Python source and emits
Lean 4 code that elaborates against a hand-written runtime (`PastaLean.PyAPI`) modelling
Python's semantics. The motivating use case is the "logic side of data science" /
competitive-programming-style code: ints, strings, lists, dicts, loops, comprehensions,
functions, exceptions.

This file is a map so you don't have to re-derive the architecture. Read it first, then open
only the files you actually need.

## Working rules (read first)

- **`TODO.md`** lists all known incomplete work. Update it as you go: delete what you finish, add what
  you find missing.

- **NEVER `git commit` (or push) until the user explicitly tells you to in that moment.** Permission
  is per-commit and does NOT carry forward — a "commit" earlier in the session does not authorise the
  next one. Make and stage changes freely; leave committing to the user's explicit say-so.
- **Run the full regression gate (`lake exe palc`) only when finishing a feature/amendment, or when
  fixing a regression it would catch — not routinely.** During a batch, verify with a single targeted
  `pastalean translate <the file you're fixing>`, not PALC.
- **Batch builds.** `lake build` is slow (Mathlib); group related edits, build once, test once.
- **Memory cap.** Every process PastaLean spawns (Lean backend, search harnesses, benchmark tools) is
  capped at `PASTALEAN_MEM_GB` (default 64) via `src/refute/limits.py`; cap direct `lake` runs yourself
  (`prlimit --as=$((64<<30)) lake exe palc`). The cap is virtual memory: 32 GB is too low for Lean
  (thread creation fails), so don't go below 64.
- **Comments: minimal and precise** (see Code writing tips below).
- **STOP** only after significant changes are done. Donot stop after any small change. Edit your fix properly, test, edit again. Only stop when it's a good place to stop.

## English to use

- The english you should use should load the humanize skill and make sure it is academic, Full sentences, and DONOT write token optimized english.
- Documentation should be professional, intuition, example, and build up should be there, so that any reader and not only AI, can read it smoothly.
- Your sentences should start from articles instead of verbs, clarity in language is important.

### Writing that does not read as AI

The habits below are what make a page read as machine-written. They apply to the docs, to PR and
commit messages, to issue replies, and to code comments. Each one spends the reader's attention and
returns nothing, so the fix is to remove it rather than to soften it. This list is the short form
of the humanize skill, which is worth loading in full for anything longer than a few paragraphs.

**State the point instead of staging it.**

- Avoid `not X but Y`, and its relatives `not just X, it is Y` and `X rather than Y`. The negative
  half names a claim nobody made, so the positive half only sounds larger than it is. A contrast
  earns its place when the reader genuinely holds the belief being corrected, and not otherwise.
- A closing line that restates the paragraph above it is filler. `That is the real win.` and
  `This is what makes the design work.` carry no fact. The paragraph should end on its last fact.
- A run-up is deletable in full, not merely in tone. `Let us dive in`, `Here is the thing`,
  `It is worth noting that` and `At a high level` are all removable without loss.
- An objection that appears nowhere else on the page should not be answered. `This is not about
  performance` and `One might be tempted to` are usually leftovers from an earlier draft.

**Let the shape follow the meaning.**

- A list has three items because the idea has three parts, never because three sounds complete.
- Em dashes are out. A full stop, a comma, a colon or a bracket states how two clauses relate,
  whereas a dash declines to choose. Hyphens inside code, paths and identifiers are untouched.
- Sentence length should vary. Prose where every sentence runs the same length reads as generated.
- Several consecutive sentences should not open with the same subject.

**Do not inflate.**

- The words `crucial`, `key`, `robust`, `powerful`, `seamless`, `leverage`, `delve`, `landscape`,
  `showcase`, `underscore` and `testament` almost always replace a concrete statement. Write what
  the thing does instead.
- Significance claims such as `marks a turning point`, `plays a key role` and `highlights the
  importance of` dress an ordinary fact as a discovery. Keep the fact and drop the frame.
- The verbs `is`, `are` and `has` are the right ones. `Serves as`, `stands as`, `boasts` and
  `represents` are longer ways of saying them.
- A claim is attributed to the source that makes it, or it is cut. `Experts argue` attributes
  nothing.

**Formatting carries meaning or it goes.**

- Headings are sentence case. No title case, no emoji, no arrows, no horizontal rule between every
  section.
- A bold label on every item of a list is decoration. When the labels hold no information of their
  own, the list should be prose.
- The first sentence under a heading does not restate the heading.

**Write about the subject, not about the page.**

- The text should not describe what it replaced, how it was assembled, or what the table below
  shows. The reader can see the table.
- Context the reader already holds does not need rebuilding. In a reply, the decision comes first
  and the reasoning follows only where it would change the reader's mind.

**Be concrete.** The specific name, file and value does the work that an adjective cannot:

> `math.log2(2**1024)` returned `0.0` where CPython gives `1024.0`, because the argument went
> through `float(n)` first.

says more than:

> The logarithm functions had robustness issues with very large inputs.

---

## The pipeline (Python text → Lean text)

Orchestrated end to end by **`src/transpile/driver.py`**. Don't call the stages by hand — go
through the CLI or the `Session` API below.

```
Python source
  │
  ├─ src/transpile/driver.py           AST pre-passes before codegen: local-import resolution,
  │                                    type-alias/TypeVar erasure, call-only aliases and stateful
  │                                    iterators (src/transpile/stateful_iter.py), contract stripping.
  │
  ├─ src/transpile/node_visitor.py     Python AST → a JSON IR. Each node is {"node_type": "...", ...}.
  │                                    Holds the operator/compare maps (BINOP_MAP, COMPAREOP_MAP, ...).
  │
  ├─ src/transpile/driver.py           IR annotations: library imports, exception/IO effects,
  │                                    real-flow, main guard, class-library injection.
  │
  ├─ src/transpile/toplevel_state.py   further IR annotations for top-level state threading and
  │                                    if/loop scope analysis (Lean has no top-level mutation).
  │
  └─ Lean backend (exe `py2lean`)      type inference (`TypeInfer`, the `inferTypes` task) stamps
                                       types on the IR; then JSON IR → Lean Syntax → Lean text.
```

Type annotation is NOT a Python pre-pass. It was once (`annotate_python.py`, now deleted); the Lean
`TypeInfer` library does the whole job. `src/typeinfer/annotate.py` is unrelated — it writes inferred
types back out as PEP 484 annotations on the Python source, the opposite direction.

The driver boots **one persistent Lean backend process** and streams JSON translation requests to
it (one per top-level statement), so Lean isn't restarted per node.

- `--target term` emits an expression; `--target command` emits top-level declarations
  (this is what you want for whole programs — it produces `def main : IO Unit := ...` when the
  source has a `main`/`__main__`).
- `--verbose` dumps the intermediate JSON IR and Lean syntax — invaluable when debugging.

---

## The Python side: `src/` (the `pastalean` package)

`src/` _is_ the package: `import pastalean` loads `src/__init__.py`. (It cannot sit at the repo
root — `PastaLean/`, the Lean library, is already there, and the two names collide on
case-insensitive filesystems.) Install it with `uv pip install -e '.[server]'`.

- `main.py` — **start here.** The `pastalean` console script / `python -m pastalean`; one thin
  `cmd_*` per subcommand, delegating to `api` and `backend`.
- `api.py` — `Session` (warm backend, many files), `translate`/`translate_file` (one-shot),
  `TranslationResult`.
- `server.py` — `pastalean serve`: a FastAPI app over one `Session`, serving the `static/` web
  playground at `/` and its generated reference at `/api`.
- `pyexec.py` — runs the _original_ Python, so the UI can diff it against the Lean twin.
- `mcp_server.py` — `pastalean mcp`: MCP server for LLM-driven verification (translate, prove,
  `verify_theorems` axiom + fidelity audit, differential run, source browsing). Paired skill:
  `.claude/skills/verify-python/`; proving guide: `docs/resources/proving-with-pastalean.md`.
- `backend/` — everything that talks to Lean: `client.py` (the persistent `py2lean --server`
  process) and `lean.py` (`compile_check` / `run_program` via `lake env lean`).
- `transpile/` — everything that manipulates Python AST/IR (the stages above, plus
  `stateful_iter.py`, `contract_passta.py`, `llm.py`, `contract_qa/`).
- `prepasses.py` — the optional LLM source rewrites (`--contracts`, `--redesign`).
- `refute/` — `pastalean refute` (user guide: `docs/resources/refute.md`): Python supplies the program and contracts only. The search is in Lean
  (`PastaLean/PyVerify/Refute/`): **Plausible is the primary engine** (`Obligation.lean`,
  `runPlausible`: the obligation as `∀ x : Lit τ, guard = true → body = true`, sampled through `PyArb`
  over a literal pool mined from the program and the libraries it calls — strings, integers, members of
  its `re` patterns (`RegexLang.lean`) and library constructor literals (`ctorPool`); run in chunks
  until the deadline; a contract's `raises:` kinds count as passes); then a coverage-guided search over
  an instrumented copy of the program (`Instrument.lean`: probes log each branch, its distance to
  flipping and the compared operands; `Search.lean` mutates inputs toward unreached branches with
  `PyArb.mutate` and splices logged operands into the pool), after an exhaustive small-scope pass
  is the fallback, and `grind` on guards ∧ ¬body (`Solve.lean`) proves or yields a cutsat model. CPython
  only executes the witnesses Lean finds (`harness.py`). The first `pastalean refute` starts a warm daemon
  (`daemon.py`, one per backend binary, idle exit after 10 min) that later calls reuse: ~0.3 s instead of
  ~3.6 s of backend boot. It serves callers in parallel on a pool of warm backends (`PASTALEAN_DAEMON_POOL`,
  long-lived worker threads: a backend dies with the thread that started it); `PASTALEAN_NO_DAEMON=1`
  runs cold. Also IEEE
  enclosures (`fi.py`, `lift.py`, spec in `PastaLean/PyAPI/FloatInterval.lean`), `--float-report`, and
  stdin programs (`stdin.py`; its input generation is still Python-side).
- `paths.py` — every filesystem location, resolved from `__file__`. Never derive paths from the cwd.

```bash
pastalean translate <file.py>                      # Lean on stdout, then compile-check it
pastalean translate <file.py> --no-check           # codegen only (skip `lake env lean`) — faster
pastalean translate <file.py> -v                   # + intermediate stages
pastalean run <file.py> < input.txt                # translate, compile, execute
pastalean json <file.py>                           # dump the JSON IR
pastalean batch example_scripts/commands --check   # many files, one warm backend
pastalean library Libraries/heapq                  # regenerate a library's Converted.lean
pastalean serve                                    # web UI at /, API reference at /api
```

`uv run pastalean ...` works without installing anything. `uv run src/main.py` does not — the
package uses relative imports.

```python
from pastalean import Session
with Session(target="command", mode="run") as s:      # one Lean boot for all of them
    for result in s.translate_files(paths):
        print(result.lean_code if result.ok else result.error)
```

The low-level backend is the Lean executable defined by `py2lean.lean`; it takes a JSON task
string directly (`lake exe py2lean '{"task":"translate","ast":{...}}' term`). You rarely call
this directly — `backend/client.py` drives it.

---

## The Lean side: `PastaLean/`

Two layers, with its own `PastaLean/README.md` giving the detailed "what goes where".

### `PastaLean/PyAPI/` — the runtime

Lean implementations of Python-like behavior. Generated code calls into these. If you are
implementing _what a Python operation does_, it goes here.

- `Core.lean` — shared runtime types (`PyException`, `PyExcept`), `pyRange`, string-index
  helpers (`pyStringGetItem`, `pyStringSlice`), small cross-cutting helpers.
- `Operators.lean` — the operator typeclasses and notation: `+ₚ -ₚ *ₚ /ₚ %ₚ ^ₚ` backed by
  `PyHAdd / PyHSub / PyHMul / PyHDiv / PyModulo / PyHPow` (each with an `outParam` result type
  so mixed-numeric results reduce). Instances cover Int/Nat/Rat/Float/String mixes.
- `Strings.lean`, `Lists.lean`, `Dicts.lean`, `Sets.lean` — per-container helpers
  (`pyStringSplit`, `pyAppend`, `pyItems`, set ops, ...).
- `Unicode/Tables.lean` — **generated data, never hand-edited.** The character classes and the case
  mappings of every scalar value, read off a CPython by `src/gen_unicode_tables.py` and written as
  packed hex strings; `Unicode/Props.lean` decodes them once and answers by binary search, and
  `Unicode.lean` is the import the rest of the runtime uses. The file's header names the interpreter
  and the Unicode version it was read from. Regenerate with
  `python3 src/gen_unicode_tables.py` and verify with `--check`, which compares the tables rather
  than the whole file: the header's interpreter version moves with every CPython patch release
  while the character data follows the Unicode version, which is fixed within a minor series.
  `tests/test_unicode_tables.py` runs that check in CI.
- `Input.lean`, `PyPrint.lean` — `pyInputIO`, `pyPrintIO`, `PyPrintable`/`pyStringify`.
- `Builtins/` — Python builtins: `Casting.lean` (`pyInt`/`pyStr`/`pyFloat`/`pyList` casts),
  `Character.lean` (`chr`/`ord`), `Functional.lean` (`map`/`filter`/`sum`/`min`/`max`/`zip`),
  `Math.lean` (`pow`). Registered for call dispatch in `BuiltinRegistry.lean`
  (`pythonBuiltinMap?` maps a Python builtin name → a Lean runtime name).
- `CommonProtocols/` — intentionally-extensible typeclasses, one file each: `Length` (`pyLen`),
  `Iterable` (`pyIter`), `GetItem`/`SetItem` (`x[i]`, `x[i]=v`), `Membership` (`pyContains`),
  `Sorting` (`pySort`), `Pop`, `Count`, `Find`, `Index`, `Truthy` (`pyTruthy`), `Bool`,
  `Reversed`, `Clear`, `AnyFunc`. **Convention:** a protocol whose result type varies per
  instance carries that type as an `outParam` class parameter, never an associated-type field
  — associated-type projections stay "stuck" and break downstream instance resolution.

### `PastaLean/PyGens/` — the code generator

JSON-IR-node → Lean `Syntax`. If you are deciding _how a Python AST node emits Lean syntax_,
it goes here. Each generator is a function tagged `@[pygen "NodeType"]` returning
`PygenM (TSyntax kind)`; `getCode json kind` dispatches to the registered generator by
`node_type`. The monad `PygenM` (`PastaLean/Codegen.lean`) is `StateT PyGen.State TermElabM` and carries
codegen state — notably `varNames` (which names are in scope / declared `let mut`).

- `PastaLean/Codegen.lean` (one level up, not in `PyGens/`) — the `@[pygen ...]` attribute
  machinery, `getCode`, and state combinators: `withFixedVariables` (scope a block's var
  registrations), `hasVar`/`addVar`. `freshName` is in `PyGens/Core/Utils.lean`.
- `Basic.lean` — leaf/expression nodes: `Constant`, `Name`, `List`, `Tuple`, `BinOp`,
  `UnaryOp`, `BoolOp`, `Compare`, `IfExp`. Operator/compare lowering lives here.
- `Core/` — `Assign.lean` (assignment, return, tuple-unpack), `Subscript.lean` (`x[i]` reads),
  `Utils.lean` (body-flattening `appendDoElems`, `monadicFunctionBodySyntax`, helpers).
- `UseCases/` — `ControlFlow.lean` (`If`/`For`/`While`/`AugAssign` + top-level state
  threading), `FuncDef.lean` (`Module`/`FunctionDef`/body threading), `LambdaExpr.lean`,
  `ListComp.lean`, `Match.lean`, `Exceptions.lean` (`Try`/`Raise`), `Imports.lean`,
  `Comments.lean`.
- `Calls/` — call lowering. `CallExpr.lean` is the main path; `CallEffects.lean` handles
  IO-effectful calls, `inlineEffectfulTerm` (inlining `← input()` awaits into value positions,
  effect-agnostic) and `hoistIOTerm` (binding IO subterms in the surrounding `do` block);
  `SpecialCalls/` for special-cased builtins.
- `Attributes.lean` — a re-export wrapper kept for the older import path. The table itself is
  `PastaLean/Attributes.lean`: **dispatch glue only**, mapping Python method names (`"split"`,
  `"append"`) to runtime functions (`pyStringSplit`, `pyAppend`) via `pythonMethodMap`. No
  implementations.

### Effects / IO model

A Lean program's entry point is `IO Unit`. `input()`/`print()` are `IO`. Pure expressions that
contain an IO sub-term (e.g. `int(input()) + 5`) are handled by hoisting/inlining the `←`
await into the pure position rather than letting a raw `IO _` leak — see `inlineEffectfulTerm`,
`hoistIOTerm` and the `jsonUsesIOEffect` / `basicJsonUsesMonadicEffect` predicates.

---

## Other top-level pieces

- `Libraries/` (lean lib `Libraries`) — a small standard-library surface that generated code
  `open`s alongside `PastaLean` (e.g. numpy-like shims under `PastaLeanTest/Libraries/numpy`).
  - **Python-module libraries** (`json`, `datetime`): `Libraries/<lib>/<Lib>Def.lean` is the
    implementation (both twins: the provable defs and their `'rn` runnable counterparts; first produced by
    translating CPython's pure-Python sources with PastaLean, now maintained as Lean). A function
    library is wired through `Mapping.lean` (raising members listed for the driver). A class library
    (`datetime`) declares its classes as JSON-IR in `Mapping.lean` (`classLibraryDecls?`): the driver
    (`inject_class_libraries`) adds them, flagged `_library`, to an importing program so dispatch,
    effects and TypeInfer treat them as user classes; codegen skips them and resolves names via
    `open Libraries.<lib>`. Keep those declarations in step with the Lean when a signature changes.
  - **Converted libraries** (`heapq`): `Converted.lean` is PastaLean's own translation of
    `Libraries/<lib>/cpython/<lib>_core.contracts.py` (the vendored `<lib>_core.py` with
    `Requires`/`Ensures` added and nothing else changed), regenerated by
    `pastalean library Libraries/<lib>` and never hand-edited. It is generic in the element type
    (`variable {αₚ}`, with `PyOrd αₚ`/`PyLe αₚ` giving Python's `<` and `<=`), so one translation
    serves `PyAny` heaps and monomorphic ones alike. `--specs-out` puts the generated `@[spec]`
    contracts in a module of their own (`ConvertedSpec.lean`), because the proofs that discharge
    them are stated ABOUT the definitions and so must be elaborated between the two; `--proofs
    <dir>` splices one hand-written tactic script per generated theorem from `<dir>/<theorem>.lean`,
    which is the ONLY hand-written part. `Mapping.lean` is dispatch only; the supporting proofs live
    in `proofs/`. Nothing else in a converted library may be hand-written: a property the contract
    vocabulary cannot state is simply not proved, never restated by hand. `Old(p)` names a mutated
    parameter's ENTRY value, so a postcondition can relate it to the exit value (`perm(heap,
    Old(heap) + [item])`); the bare name is always the exit value. A library module also imports
    `Libraries.passta.PasstaDef`, so its own `Invariant(...)` has a marker to lower to.
  - `tests/test_libraries.py` runs `example_scripts/libraries/` through CPython and the Lean.
- `example_scripts/` — sample Python inputs grouped by `--target`: `terms/`, `commands/`,
  `modules/`. Good smoke-test inputs.
- `docs/phases.md` — design notes on the translation phases.

## Tests

- **`PALC/`** (`testDriver = "palc"`, exe `palc = PALC.PastaCheck`) — the test suite, run by
  `lake test`.
  - **PALC (`PALC/PastaCheck.lean`)** translates _every_ Python program under `example_scripts/`
    in one warm pass and **compile-checks the generated Lean in-process** (elaborated in the
    already-booted Mathlib env). Each file gets a verdict — `OK` / `CONVERT_FAIL` (codegen threw)
    / `COMPILE_FAIL` (emitted Lean didn't elaborate) / `UNSUPPORTED` (unexpected `pyUnsupported`) —
    and any non-`OK` **fails the build**. There are **no `# CHECK:` golden directives** (that
    substring-assertion framework was removed); a test is just a `.py` that must translate + compile.
    To add codegen coverage, drop a representative `.py` in the matching `example_scripts/` subdir.
  - `PALC/PyAPI/`, `PALC/Libraries/` — runtime unit checks (`#eval` / `#guard` / `#guard_msgs`),
    built by `lake build` / `lake test`; a failing `#guard` fails the build.
- **`cp_harness/`** — an end-to-end harness over real competitive-programming Python solutions
  (`cp_harness/dataset*/<problem>/solutions/sol_*.py`). `cpasta_eval.py` wraps bare top-level code
  in a `__main__` guard, translates it through one warm `Session`, compile-checks the Lean, and
  tallies `ok | convert_fail | compile_fail` into `<dataset>/convert_summary.json`. The convert
  stage is slow; treat `convert_summary.json` as the source of truth for coverage.
- **`tests/`** — Python-side tests, run as scripts (`python tests/test_libraries.py`), not under
  pytest: `test_libraries.py` (CPython vs Lean over `example_scripts/libraries/`), `test_refute.py`,
  `test_refute_daemon.py`, `test_stdin_shapes.py`, `test_contract_qa.py`. `test.py` is a translation
  fixture, not a test.

### Where a new test belongs

A new check goes into the file that already covers its subject. The Lean unit checks for a runtime
module live in the one `PALC/PyAPI/Test<Module>.lean` that tests it, and a Python program exercising
a feature area joins the `example_scripts/` program that already exercises that area. Write a new
file only when the subject itself is new, meaning there is no existing file whose topic contains it.
Several small files split across one subject cost more to read and to keep in step than one longer
file does, and the build has to elaborate each of them separately.

## Build / run quick reference

```bash
lake build                  # build PastaLean + py2lean (default targets)
lake build py2lean          # just the transpiler backend
lake test                   # translate + compile-check every example_scripts/ program (PALC)
lake exe palc <dir|file>    # run PALC directly on a dir/file
```

- Toolchain pinned by `lean-toolchain`; deps in `lakefile.toml` (Mathlib, lean-regex).
- The Python side uses a uv venv at `.venv/`; `uv pip install -e '.[server]'` puts the `pastalean`
  console script on PATH. The `server` extra (fastapi/uvicorn) is only needed for `pastalean serve`.

## Conventions worth knowing

- **Runtime vs codegen split is load-bearing.** New Python _behavior_ → `PyAPI/`. New decision
  about _which syntax a node emits_ → `PyGens/`. Method-name→function mapping → `PastaLean/Attributes.lean`
  (glue) + the implementation in `PyAPI/`.
- **Extensible protocols use `outParam`, not associated types** (see `CommonProtocols/`).
- **A Python runtime error in pure runtime code is `PastaLean.pyPanic "IndexError: …"`**, not `panic!`:
  logically the same `default`, but it records the error kind (`pyErrorLog`) so `pastalean refute` sees it.
- **`def main` appears only when the source has a `main`/`__main__`.** The general transpiler
  never auto-wraps bare code; only `cp_harness/cpasta_eval.py` adds a `__main__` guard for the
  harness.
- Generated programs start with `import PastaLean` / `import Libraries` and `open` both.

## Code writing tips

- **Comments: minimal and precise.** Most edits need NO comment. Only add one for a genuinely
  non-obvious invariant or gotcha, and keep it to one line. Do NOT narrate what the code plainly
  does, do NOT add a comment on every edit, and never write multi-line rationale/history blocks.
  Also any pre-existing comment, don't remove it either.
- Think about robustness solution for the same, touching a generic problem, then just a temporary solution for the same. This will help in future bugs, to avoid code duplication and will help in maintainability of the code.
- If you find some python code very nice/hard/typical, add it to the pre-existing regression test that covers that area, and write a new file only when no existing one does. Add those examples which really test the boundaries of PastaLean, and which are likely to be bugs if not handled properly.

## Proof writing

- Donot use deprecated tactics like `if_neg`
- Lake build and remove any warnings if you see for your code and proof
- The proof should be short clean, contains very easy to read mathlib style mathematics to it, not just a tactic satisfier
- You may add 1 liner max comments here and there in the proof talking each step, but do not enumerate them, nor fill the proof with too many of them.
