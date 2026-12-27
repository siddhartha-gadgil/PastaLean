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

namespace Docs.Pages.Libraries

#doc (Manual) "Libraries" =>
%%%
tag := "libraries"
%%%

`Libraries` is a separate Lean library modelling Python's standard library and a few third-party
modules. A generated program opens it alongside `PastaLean`, so a Python `import heapq` becomes
calls into `Libraries.heapq`.

Shipped today: `bisect`, `collections`, `datetime`, `functools`, `hashlib`, `heapq`,
`itertools`, `json`, `math`, `numpy`, `operator`, `pandas`, `passta`, `random`, `re`, `scipy`,
`sortedcontainers`, `string`. `pastalean libraries` prints the list. A directory under
`Libraries/` is discovered by name alone — the driver scans for subdirectories and takes each
name as a supported import — but everything past that point is a hand-written table entry, and
nothing checks that all of them were written.

# Python-module libraries

The common shape is a module of free functions. The Lean implementations go in
`Libraries/<lib>/<Lib>Def.lean` and `Libraries/<lib>/Mapping.lean` holds a list pairing each
Python member name with a Lean name; the lookup function is one line derived from the list.
Writing the list rather than a `match` is what makes the members enumerable, which is what
`from <lib> import *` and the drift guards in PALC need. `math`, `collections` and `functools`
are of this kind; `json` is the same shape with its implementation split over `Encoder.lean`,
`Decoder.lean` and `Errors.lean`. Where a module's member raises, mutates its first argument, or
constructs an object that later carries methods, the library declares that in a `Behaviour`
record, and the code generator reads the declaration instead of naming the library.

`datetime` is the other shape. Its Lean side is ordinary structures and methods spread across
several files, but the Python side has to see *classes*, because dispatch, effect analysis and
type inference all treat `d.isoformat()` as a method on a user class. So `Mapping.lean` carries
the class declarations as JSON IR — fields, method signatures, operand overloads, effect modes,
bodies omitted — and the driver injects them into any program that imports the library, flagged
as library code. Code generation then emits nothing for them and resolves the names through
`open Libraries.datetime`. The JSON IR and the Lean structures are kept in step by hand, so
changing a signature means editing both.

These libraries are maintained as Lean. `json` and `datetime` were first produced by translating
CPython's pure-Python sources with PastaLean, and they carry both twins — the provable
definitions and their `'rn` runnable counterparts — but what is in the tree now is the Lean, and
it is edited directly.

# Converted libraries

`heapq` is different, and is the only library of its kind today. Its Lean implementation is not
written at all. It is PastaLean's translation of a contract-annotated copy of CPython's own
source, with the generated proof obligations discharged by hand-written tactic scripts.

```text
Libraries/heapq/cpython/heapq_core.py             vendored CPython
Libraries/heapq/cpython/heapq_core.contracts.py   the same file plus Requires/Ensures
Libraries/heapq/Converted.lean                    generated, never hand-edited
Libraries/heapq/ConvertedSpec.lean                generated @[spec] contracts
Libraries/heapq/proofs/                           the only hand-written Lean
Libraries/heapq/Mapping.lean                      dispatch only
```

Regeneration is a single command:

```bash
pastalean library Libraries/heapq \
  --specs-out Libraries/heapq/ConvertedSpec.lean \
  --specs-import Libraries.heapq.proofs.Contracts \
  --specs-binder '[PastaLean.Generic.LawfulPyOrd αₚ]' \
  --proofs Libraries/heapq/proofs/specs
```

`--proofs` splices one tactic script per generated theorem out of `proofs/specs/`. Those
scripts, and the supporting lemmas under `proofs/`, are the only hand-written Lean in the
directory. Every definition and every theorem statement comes from the transpiler.

The separation of `ConvertedSpec.lean` from `Converted.lean` exists because the proofs are
stated *about* the definitions and so must elaborate between the two. `Libraries.lean` imports
them in that order: `Converted`, then `proofs.*`, then `ConvertedSpec`.

# Why the generated file is never edited

The point of a converted library is the chain of custody. The vendored file is CPython's own
algorithm; the contracts copy differs from it by added `Requires` and `Ensures` lines and
nothing else; the Lean is what the transpiler makes of that file. Edit `Converted.lean` and the
chain breaks: the theorem would no longer be about the code CPython ships, and the next
regeneration would silently discard the edit. The same reasoning bounds what may be proved. A
property the contract vocabulary cannot state is left unproved rather than restated by hand in
Lean. CPython's private max-heap half is converted and reachable, but `heapq_core.py` states no
contract for it, so it carries no theorems.

One consequence of the generated code being generic: `Converted.lean` is parameterised over the
element type, with `PyOrd` and `PyLe` supplying Python's `<` and `<=`, so one translation serves
both `PyAny` heaps and monomorphic ones.

# Testing a library

Compile-checking is not enough, because PALC translates and elaborates every program under
`example_scripts/` but runs none of them. A library is therefore expected to carry a program in
`example_scripts/libraries/`, which `tests/test_libraries.py` runs under both CPython and
`pastalean run` and requires identical output from, and a Lean unit check under
`PALC/Libraries/` built from `#eval`, `#guard` and `#guard_msgs` over the runtime functions
directly. A failing `#guard` fails the build.
