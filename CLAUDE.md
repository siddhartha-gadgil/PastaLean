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
  `.claude/skills/verify-python/`; proving guide: `docs/proving-with-pastalean.md`.
- `backend/` — everything that talks to Lean: `client.py` (the persistent `py2lean --server`
  process) and `lean.py` (`compile_check` / `run_program` via `lake env lean`).
- `transpile/` — everything that manipulates Python AST/IR (the stages above, plus
  `stateful_iter.py`, `contract_passta.py`, `llm.py`, `contract_qa/`).
- `prepasses.py` — the optional LLM source rewrites (`--contracts`, `--redesign`).
- `refute/` — `pastalean refute` (user guide: `docs/refute.md`): Python supplies the program and contracts only. The search is in Lean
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
`node_type`. The monad `PygenM` (`Codegen.lean`) is `StateT PyGen.State TermElabM` and carries
codegen state — notably `varNames` (which names are in scope / declared `let mut`).

- `Codegen.lean` — the `@[pygen ...]` attribute machinery, `getCode`, and state combinators:
  `withFixedVariables` (scope a block's var registrations), `hasVar`/`addVar`, `freshName`.
- `Basic.lean` — leaf/expression nodes: `Constant`, `Name`, `List`, `Tuple`, `BinOp`,
  `UnaryOp`, `BoolOp`, `Compare`, `IfExp`. Operator/compare lowering lives here.
- `Core/` — `Assign.lean` (assignment, return, tuple-unpack), `Subscript.lean` (`x[i]` reads),
  `Utils.lean` (body-flattening `appendDoElems`, `monadicFunctionBodySyntax`, helpers).
- `UseCases/` — `ControlFlow.lean` (`If`/`For`/`While`/`AugAssign` + top-level state
  threading), `FuncDef.lean` (`Module`/`FunctionDef`/body threading), `LambdaExpr.lean`,
  `ListComp.lean`, `Match.lean`, `Exceptions.lean` (`Try`/`Raise`), `Imports.lean`,
  `Comments.lean`.
- `Calls/` — call lowering. `CallExpr.lean` is the main path; `CallEffects.lean` handles
  IO-effectful calls and `inlineIOTerm` (inlining `← input()` awaits into pure positions);
  `SpecialCalls/` for special-cased builtins.
- `Attributes.lean` — **dispatch glue only.** Maps Python method names (`"split"`, `"append"`)
  to runtime functions (`pyStringSplit`, `pyAppend`) via `pythonMethodMap`. No implementations.

### Effects / IO model

A Lean program's entry point is `IO Unit`. `input()`/`print()` are `IO`. Pure expressions that
contain an IO sub-term (e.g. `int(input()) + 5`) are handled by hoisting/inlining the `←`
await into the pure position rather than letting a raw `IO _` leak — see `inlineIOTerm` and the
`jsonUsesIOEffect` / `basicJsonUsesMonadicEffect` predicates.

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
- **`tests/test_fidelity.py`** - differential fidelity: a case is a program with CPython's stdout recorded beside it,
  and `pastalean run` must print the same. Cases are found by layout, not listed:
  `example_scripts/fidelity/**/<name>.py` + `<name>.expected`; `example_scripts/heap/**/<name>.py` +
  `<name>.expected` (run as `pastalean run --heap`; a heap program without an expectation is not a case);
  `tests/fidelity_modules/<name>/` with `main.py`, its sibling modules, and `expected.txt` (CPython runs it there);
  `tests/fidelity_reject/<name>.py` + `<name>.error` (`translate --strict` must fail and print that file's one line
  on stderr); `tests/fidelity_abort/<name>.py` + `<name>.error` (a program that CPython finishes, which the harness
  checks, but the runtime must refuse: `pastalean run` must exit with a positive status and print that file's one
  line on stderr). A half-written or misplaced case fails the run, with or without `--filter`.
  PALC compile-checks the first two kinds
  too, so a `<name>.py` must not be a file name in its `skipNames` or `expectUnsupported`. Under
  `example_scripts/fidelity` no directory on the path may be named `terms`, `imports`, or `heap` (PALC skips those).
  In either tree, a directory named like an entry of `writeInPlaceDirs` makes PALC write the `.lean` output beside the
  `.py`, heap cases included. PALC matches directory names at any depth. A case prints deterministic output only (no
  stdin, clock, randomness, or files). Under CPython `from contracts import *` resolves to a temporary copy of
  `src/transpile/contract_passta.py` (its markers assert, and `Result()` is `None`). Run
  `uv run python tests/test_fidelity.py [--filter TEXT] [--jobs N] [--timeout SECONDS] [--pastalean CMD] [--list]
  [--shard I/N] [--planted] [--warm [--palc CMD] [--warm-jobs N] [--boot-timeout SECONDS] [--warm-restart N]
  [--translate-chunk N] [--warm-rss FILE]]`. CI runs it as `--warm --planted --jobs 2 --warm-jobs 1 --timeout 900`,
  in one job with no shards: `--warm` translates the `example_scripts/fidelity` programs with
  `pastalean batch --mode run --root-main` and runs each in a `lake exe palc eval --framed` process that boots Mathlib
  once (a program that ends that process runs again as its own `pastalean run`), while the other kinds run `--jobs` at
  a time beside it; `--planted` adds `tests/fidelity_planted/`, whose wrong expectations must fail, and a planted case
  that does is reported as `XFAIL`. `--shard I/N` deals every kind out round-robin, for when one job is not enough.
- **`tests/test_fidelity_harness.py`** - self-checks of that harness: planted cases in a scratch root, run against a
  stand-in for pastalean, with no Lean needed; one check runs the repository's own `pastalean batch` with a stand-in
  translation session, so pastalean must be importable (`uv run`). The harness reads the per-program line
  `pastalean batch` prints, so keep that line's form in step with it. Run
  `uv run python tests/test_fidelity_harness.py [--harness PATH]`.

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
  about _which syntax a node emits_ → `PyGens/`. Method-name→function mapping → `Attributes.lean`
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
- If you find some python code very nice/hard/typical, add them within pre-existing regression tests for those files testing them, or make new ones. Add those examples which really test the boundaries of PastaLean, and which are likely to be bugs if not handled properly.

## Proof writing

- Donot use deprecated tactics like `if_neg`
- Lake build and remove any warnings if you see for your code and proof
- The proof should be short clean, contains very easy to read mathlib style mathematics to it, not just a tactic satisfier
- You may add 1 liner max comments here and there in the proof talking each step, but do not enumerate them, nor fill the proof with too many of them.
