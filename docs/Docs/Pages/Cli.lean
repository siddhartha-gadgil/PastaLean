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

namespace Docs.Pages.Cli

#doc (Manual) "The command line" =>
%%%
tag := "cli"
%%%

The `pastalean` console script is the normal way to drive the transpiler. Every subcommand is
one `cmd_*` function in `src/main.py`, and each one delegates to the `Session` API in
`src/api.py`, so the command line and the library do the same work.

The script is installed by `uv pip install -e '.[server]'`. Without installing anything,
`uv run pastalean ...` works from the repository root. Running `uv run src/main.py` does not,
because the package uses relative imports. `--version` prints the version and `-v` turns on
verbose debug logging.

# Flags every translating subcommand shares

`translate`, `run`, `json`, `batch`, `serve` and `library` all accept the same set of
translation options, because they all build a `Session` the same way. `library` is the exception
worth knowing: it defaults `--mode` to `prove` and `--target` to `command`, since a library has
no runnable twin and no `main`, and it forces `--strict` whatever is passed.

`--target` chooses what is emitted. `command`, the default, emits top-level declarations for a
whole program. `term` emits a single expression.

`--mode` chooses the numeric semantics. `prove` emits exact rationals and reals, which is what
proofs need and what makes transcendental functions noncomputable. `run` emits `Float`. `both`,
the default, emits the provable declarations and a runnable twin whose name carries a `'rn`
suffix, so `main` is accompanied by `main'rn`.

`--strict` turns off the best-effort fallback. By default a construct the transpiler cannot
model degrades to a `pyUnsupported` placeholder and the rest of the file still translates; under
`--strict` the translation fails instead.

`--prove-asserts` searches for a proof of each assertion during translation and splices the
winning tactic in place of `:= by taste?`. It is off by default, so the emitted file keeps
`taste?` and the proof search runs interactively in an editor's Lean server.

`--heap` opts into reference semantics, in which class instances and the mutable containers are
heap-allocated references that alias as CPython's do. The default is value semantics.

# translate

`pastalean translate file.py` writes the Lean to stdout and then type-checks it with
`lake env lean`. Diagnostics go to stderr and are printed after the code, so
`pastalean translate prog.py > prog.lean` still produces a clean Lean file. The exit status is
non-zero when the Lean does not compile.

`-o FILE` writes the Lean somewhere other than stdout. `--no-check` skips the compile step and
is much faster when only the generated code is wanted. `--timeout` bounds the compile in
seconds.

When proofs were left as `:= by taste?`, the check does not run them. The command compile-checks
a copy in which each `taste?` is replaced by `sorry`, which is a warning rather than an error,
so real elaboration errors elsewhere in the program are still reported while the proof search is
skipped. A note on stderr says so.

Two flags run a language model over the source before translation. `-c`/`--contracts` inserts
`Requires`, `Ensures`, `Invariant` and `Assert` into the Python, and `-u` gives that pass a
natural-language goal, for example `-u "prove the result equals n!"`. `-r`/`--redesign`
restructures the program to enlarge its provable surface and runs before `--contracts` when both
are given. `--llm-provider` selects among openai, gemini, openrouter and deepinfra, and
`--llm-model` overrides the provider's default.

# run

`pastalean run file.py` translates, compiles and executes the program. It forces `--mode run`
regardless of what is passed, because execution needs only the `Float` twin: the provable twin
adds noncomputable declarations and prove-mode linter warnings that would be mixed into the
program's own output. `-o` also writes the generated Lean, and `--timeout` bounds execution.

Two habits of the command trip people up. A `def main` is emitted only when the source has a
`main` function or an `if __name__ == "__main__":` guard; without one the run fails with
`Unknown identifier main`, which is a property of the general transpiler rather than a bug in
the program. And the command reads the program's standard input whenever stdin is not a
terminal, so a program that expects no input should be given an empty one.

```bash
pastalean run solution.py < input.txt    # a program that reads input()
pastalean run solution.py < /dev/null    # a program that reads nothing
```

# json

`pastalean json file.py` dumps the intermediate JSON representation, one object per AST node,
each carrying a `node_type`. This is the representation the Lean backend consumes, so it is the
place to look when codegen disagrees with the source. The IR never reaches the backend here, so
the command needs no warm Lean process and returns immediately. `-o` redirects it and
`--no-indent` makes it compact.

# batch

`pastalean batch` translates many files through one warm backend, which is the point of the
subcommand: Mathlib is imported once rather than once per file.

```bash
pastalean batch example_scripts/commands --check
pastalean batch src_dir -r --summary out.json --quiet
```

It takes any mix of files and directories, and `-r` recurses into them. `-o DIR` writes one
`.lean` per input. `--check` compiles each result, bounded by `--timeout`. Each file is reported
as `ok`, `degraded`, `convert_fail` or `compile_fail`; `degraded` means a `pyUnsupported`
placeholder reached the output, which is detected both from the driver's own record and by
searching the emitted Lean. `--summary FILE` writes those records as JSON, and `--emit-lean`
includes each file's Lean in them, which is what an external in-process compile-checker
consumes. `--quiet` suppresses the per-file lines. The exit status is non-zero if any file
failed to convert or to compile.

# library and libraries

`pastalean library` translates a vendored Python module into the Lean that the `Libraries`
library serves to importing programs. It always translates strictly, since a placeholder inside
a library is a silent wrong answer at every call site, and it refuses to write a module whose
translation degraded. The emitted module imports the runtime alone, `PastaLean.PyAPI`, because a
module inside `Libraries` cannot import `Libraries` without a cycle.

```bash
pastalean library Libraries/heapq
```

`--namespace` and `-o` override the defaults, which are derived from the directory. `--generic`,
on by default, converts over a bound element type so one translation serves containers of any
element rather than only the dynamic `PyAny`; `--no-generic` pins every position inference
leaves dynamic. `--specs-out` writes the generated `@[spec]` contracts to a separate module,
which is necessary because the proofs discharging them are stated about the definitions and so
must be elaborated between the two; `--specs-namespace`, `--specs-binder` and `--specs-import`
configure that module. `--proofs DIR` supplies one hand-written tactic script per generated
theorem, replacing its `sorry` placeholder. Only the script after `by` comes from there; the
statement is never touched.

`pastalean libraries` prints the Python libraries that have a Lean shim, one per line.

# serve

`pastalean serve` runs an HTTP API over one warm session. The web playground is at `/`, the
generated API reference at `/api`, and the machine-readable schema at `/openapi.json`.

It binds every interface by default and prints the machine's LAN URL. There is no
authentication, and `POST /run` executes the caller's program, so anyone who can reach the port
can run code as the user who started it. `--no-ip` binds localhost only, and an explicit
`--host` overrides both. `--port` sets the port.

# refute

`pastalean refute file.py` searches for inputs that break the program's property functions and
contracts. `--only` restricts the search to one function or theorem, `--seed` fixes the random
seed, `--time` sets the per-obligation budget in milliseconds, and `--tests` sets how many
guard-satisfying inputs each Lean search runs. `--equiv f=g` additionally checks that two
functions agree on the first one's inputs, under its preconditions, and may be repeated.
`--json` prints a machine-readable report, and `--negative` lets generated integers be negative.
`--smt` additionally asks an SMT solver for a model, which Lean then re-checks.

For programs that read standard input rather than carrying contracts, `--stdin` compares CPython
against both twins on generated inputs; this is automatic when the file has no contracts or
properties. `--stdin-examples` supplies inputs to mutate instead of generating them from the
reading code, `--against REF.py` names a reference implementation so the search looks for inputs
on which the two disagree, and `--heap` translates in reference semantics for this mode.
`--float-report` instead measures each float-returning function in both twins against a sound
IEEE enclosure, over `--samples` inputs per function.

The first `refute` call starts a warm daemon that later calls reuse, which replaces about three
and a half seconds of backend boot with roughly a third of a second. `pastalean refute-daemon`
runs that daemon in the foreground.

# mcp

`pastalean mcp` runs the Model Context Protocol server over stdio, which lets a language model
translate, prove and verify Python through the same machinery. It needs the `mcp` extra. The
tools it exposes are described on the MCP server page.

# typeinfer

`pastalean typeinfer` runs the standalone type inference engine without booting Mathlib or
generating code. With no flags it prints the source back with the types it worked out written in
as PEP 484 annotations; the TypeInfer page shows that on a worked example and explains what the
engine is deciding.

`-o FILE` redirects the output; `-i` writes it back over the source. Passing a directory instead
of a file infers the whole tree in one process and writes an annotated copy to `<dir>_typed`, or
to the directory named by `-o`. `-j N` sets the parallelism; the default is one worker per core.

## Output formats

`--format` selects what is printed instead of the annotated source: `annotated` is the default;
`json` is a machine-readable map of functions, their parameters and returns, and every variable
with its scope; `list` is the same information grouped by scope and printed for a human to read;
`stub` is a `.pyi` stub, one signature per function, which `-i` writes to `<file>.pyi` beside
the source.

Bare `Any` annotations are emitted by default, together with the `from typing import Any` they
need; `--no-any` suppresses them, while a parametrised `list[Any]` is always kept. `-r` prints a
summary to standard error: how many annotations were added in each dimension, and the elapsed
time.

## Coverage and checking

`--coverage` reports how much of the file the engine resolved, split by kind of slot.
`--unresolved` prints one diagnostic per slot it could not pin down instead, distinguishing a
slot inferred only as `Any` from one with no type at all.

```text
pick.py:1:10: any-type: parameter 'items' of pick inferred only as Any
pick.py:1:1: no-type: return type of pick has no inferred type
```

`--fail-under PCT` makes either mode exit non-zero when overall coverage falls below that
percentage, which is the form meant for continuous integration. `--format github` and
`--format sarif` render the same diagnostics as a CI annotation or a SARIF report.

`--check` turns the engine into a type checker. It reports every annotation the body contradicts
and every slot whose uses no single type satisfies, prints nothing on success, and exits
non-zero when there is an error; errors are shown Lean-first, with the Python type on the same
line. `--format list` collapses each error to one line, and `github` and `sarif` work here too.
Pointing `--check` at a directory checks every `.py` beneath it. The Type checking page
describes what is judged and what an error means.

## Certificates

Checking always produces a certificate; `--certificate DIR` decides whether that record is kept.
For each source file it writes a readable JSON listing every slot judged, the evidence weighed
and the verdict reached, plus a `.lean` file whose compilation performs the same check in Lean's
kernel, and a run manifest over the whole directory. `--verify-cert DIR` re-checks certificates
against the sources they name and runs no inference at all, printing one line per rejected
certificate and exiting non-zero if any is rejected. `--emit-proof FILE` writes only the Lean
half, for a single source file. What each of them establishes is on the Type checking page.

```bash
pastalean typeinfer evens.py --check --certificate certs/
pastalean typeinfer evens.py --verify-cert certs/
```
