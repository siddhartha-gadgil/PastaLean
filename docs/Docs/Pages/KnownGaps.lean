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

namespace Docs.Pages.KnownGaps

#doc (Manual) "Known gaps" =>
%%%
tag := "known-gaps"
%%%

PastaLean is under active development, and a fair amount of Python is still unmodelled or only
partly right. These are the limits that bite most often.

* *Union types are not expressed.* When two facts about the same slot disagree, inference   joins them to `Any` and the value is boxed as `PyAny` rather than becoming `int | str`.   The program still translates; it just loses the precise type.

* *Differential testing against CPython still finds divergences.* A handful of constructs
  compile, run, and give a different answer: tuples outside the arities the product encoding
  covers, iteration order of an unboxed dictionary, and mutation through a loop variable in
  the shapes the writeback does not reach.

* *Large files are slow.* Every top-level statement makes its own round trip through the
  Lean elaborator, so time grows with the size of the program and a big file takes far longer
  than a conventional type checker would on the same input.

* *The standard library is modelled module by module.* Only what has a shim under
  `Libraries/` is supported; `pastalean libraries` lists them. Anything else degrades to a
  placeholder, as do `async`/`await` and `with`.

* *A module global cannot be written from inside a function.* A read-only `global` declaration is fine and costs nothing: the name already resolves to its top-level Lean
  definition, so the declaration lowers to a no-op. A function that writes one back —
  rebinding it, or mutating it with `g[i] = v` or `g.append(x)` — is refused outright,
  because that write is not threaded through the call sites. `nonlocal` has no such limit:
  closure conversion lifts the inner function and turns each rebound or mutated capture
  into a threaded parameter.

* *A loop invariant has to be restated for the proof.* The emitted obligation closes with
  `taste?`, and `mvcgen` turns each loop into a goal whose binder is the loop cursor rather
  than the Python loop variable, which is not in scope there. The number of finished
  iterations is `cur.prefix.length`, so an invariant written over `i` has to be rewritten
  over that cursor before the goal will close.

Most unsupported constructs degrade rather than mistranslate: the statement becomes a
`pyUnsupported` placeholder, the rest of the file still translates, and the result is reported
as degraded. `--strict` fails instead of degrading.

If you hit something not listed here — a crash, Lean that will not compile, or a program whose
Lean twin disagrees with CPython — please [file an
issue](https://github.com/siddhartha-gadgil/PastaLean/issues), one per bug, with the program and
both outputs. `TODO.md` in the repository is the maintained list of what is already known.
