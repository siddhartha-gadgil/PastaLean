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

namespace Docs.Pages.Language.Effects.Imports

#doc (Manual) "Imports" =>
%%%
tag := "effects-imports"
%%%

An `import` statement produces no Lean import: a local module is inlined into the generated
file, and a modelled library resolves to functions in `Libraries`.

# Example

```python
from geometry import rectangle_area


def total_area(width: int, height: int) -> int:
    return rectangle_area(width, height) + rectangle_area(1, 1)
```

```lean
def m_geometry_rectangle_area := fun (width : Int) ↦ fun (height : Int) ↦ width *ₚ height

def total_area := fun (width : Int) ↦ fun (height : Int) ↦
  m_geometry_rectangle_area width height +ₚ m_geometry_rectangle_area (1 : Int) (1 : Int)
```

A library import instead:

```python
import heapq


def two_smallest(values: list[int]) -> list[int]:
    heap: list[int] = []
    for value in values:
        heapq.heappush(heap, value)
    return [heapq.heappop(heap), heapq.heappop(heap)]
```

```lean
def two_smallest := fun (values : List Int) ↦
  Id.run
    (do
      let mut heap : List Int := []
      for value in (PastaLean.pyIter values) do
        heap := Libraries.heapq.Converted.heappush heap value
      let mut p'_popv_1 := (Libraries.heapq.Converted.heappop heap).1
      heap := (Libraries.heapq.Converted.heappop heap).2
      let mut p'_popv_2 := (Libraries.heapq.Converted.heappop heap).1
      heap := (Libraries.heapq.Converted.heappop heap).2
      let p'_ret_1 := [p'_popv_1, p'_popv_2]
      return p'_ret_1)
```

Each `heappop` is written twice, once for the popped element and once for the updated heap. The
two occurrences compute the same pure value from the same `heap`, so the result is the one
Python gives, but the work is done twice.

# What happens

Every translated file opens with the same preamble, `import PastaLean` and `import Libraries`
together with `open` for both, whatever the Python imported. The import statements themselves
disappear: the `Import` and `ImportFrom` generators in
`PastaLean/PyGens/UseCases/Imports.lean` emit an empty command at top level and `let _ := ()`
inside a `do` block. What those statements named is resolved before codegen runs.

A module that sits beside the file being translated is resolved by the driver before code
generation. The imported module is parsed, and the definitions the importing file uses are
spliced into its IR with a prefix recording where they came from: `rectangle_area` imported from
`geometry.py` becomes `m_geometry_rectangle_area`. Call sites are rewritten to that name. The
result is a single self-contained Lean file, with the imported functions emitted in both twins
exactly as if they had been written locally.

A module that PastaLean models, such as `heapq` or `json`, resolves to Lean definitions that
already exist under `Libraries`. A call to `heapq.heappush` becomes a call to
`Libraries.heapq.Converted.heappush`, which is PastaLean's own translation of CPython's
pure-Python `heapq`, carrying the contracts proved about it. Because such a function is pure, a
library operation that mutates its argument in Python returns the new value instead, and one
that both mutates and returns, as `heappop` does, returns a pair of the popped value and the
updated container. The call site unpacks that pair and rebinds the variable.

## Which modules resolve to a library

The set of modelled modules is the set of subdirectories of `Libraries/`, read at import time by
`get_supported_libraries` in `src/transpile/driver.py`. It currently holds `bisect`,
`collections`, `datetime`, `functools`, `hashlib`, `heapq`, `itertools`, `json`, `math`, `numpy`,
`operator`, `pandas`, `passta`, `random`, `re`, `scipy`, `sortedcontainers` and `string`. Adding a
directory there is what makes a module importable.

Aliases and package roots are handled in front of that lookup. The contract vocabulary is served
under `Libraries/passta`, so `pastalean.contracts` is rewritten to `passta`, as are the older
spellings `contracts` and `contract_passta`. A module whose root is a modelled package resolves
through the root, so
`from scipy import special` binds a module-kind name that resolves `special.factorial` against
`scipy`'s own registry.

`typing`, `typing_extensions` and `__future__` are dropped outright. Their names appear only in
annotations, which the type-alias erasure pass has already normalised to builtin generics by the
time imports are resolved, so there is nothing left for them to contribute.

## What a library declares about itself

A library's effects are declared in `Libraries/Registry.lean` and read by the driver once per
backend process, over the backend's `libraryInfo` task. `Libraries.raisingLibraryMembers` lists
the qualified members that can raise, `Libraries.ioEffectfulLibraries` the modules whose members
live in `IO`, `Libraries.libraryMutatorMembers` the members that mutate an argument in place,
`Libraries.libraryMembers` every name each module declares, which is what `from <lib> import *`
binds, and `Libraries.classLibraries` the libraries implemented as classes.

The consequence is that an import can move the function that uses it up the
[effect ladder](REL/language/effects/effect-ladder/) with no `raise` and no `print` in the Python.

```python
import json


def first_key(text: str) -> str:
    parsed = json.loads(text)
    return str(parsed)
```

```lean
def first_key : String → PastaLean.ProofMode.PyProofM String := fun (text : String) ↦ do
  let mut parsed : PyAny := (← Libraries.json.loads text)
  let p'_ret_1 := PastaLean.pyStr parsed
  return p'_ret_1
```

`json.loads` is in `raisingLibraryMembers`, so the driver stamps the call `effect_mode: "except"`
and `first_key` becomes a `PyProofM` function whose call sites need `←`. An `import random` has
the same effect through `ioEffectfulLibraries`, because `random`'s members read and advance a
generator.

A module PastaLean does not model is not an error at translation time, so long as the default
best-effort mode is in force; under `--strict` the driver reports the failure instead of
emitting anything. In best-effort mode the import vanishes and each statement that uses it
becomes `pyUnsupported` carrying the original source text. The placeholder has a concrete type,
{lean}`PastaLean.PyUnsupportedValue`, which is what lets the binding elaborate and keeps the
variable declared; the statements around it translate as they would have done. A program that
calls `logging.getLogger` gets

```leanRaw
def logger :=
  pyUnsupported "logger = logging.getLogger(__name__)"

def total_score := fun (scores : List Int) ↦
  Id.run
    (do
      let _ := pyUnsupported "logger.info(\"scoring\")"
      let mut blob := pyUnsupported "blob = requests.get(\"http://x\")"
      let mut total : Int := (0 : Int)
      for s in (PastaLean.pyIter scores) do
        total := total +ₚ s
      return total)
```

The arithmetic survives and `total_score` still returns an `Int`. What is lost is whatever the
dropped statements computed, and a linter marks each placeholder so the loss is visible rather
than silent.

# Why it is this way

Lean resolves names at elaboration time against modules that are already compiled, so a Lean
`import` can only refer to something that has been built. A Python file beside the source has
not been built, and translating it separately would leave the two files unable to see each
other's inferred types. Inlining makes type inference run across the whole program at once,
which matters because the types of an imported function's parameters are often determined by how
the importing file calls it. The module prefix keeps names from colliding when two modules
define the same one.

Modelled libraries go the other way because their meaning is fixed and their proofs are worth
keeping. A translation of `heapq` is written once, proved once against the contracts added to
the vendored CPython source, and shared by every program that imports it. Inlining it per
program would repeat the elaboration and discard the proofs.

Leaving an unmodelled import as `pyUnsupported` rather than failing keeps the rest of a program
translatable. A file that calls one unavailable function still yields Lean for everything else
it contains, and the marker says precisely which statement was dropped. That is a default, not a
commitment: a caller who would rather have no output than partial output passes `--strict` and
gets the error.
