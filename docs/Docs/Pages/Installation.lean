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

namespace Docs.Pages.Installation

#doc (Manual) "Installation" =>
%%%
tag := "installation"
%%%

PastaLean is a Lean 4 package with a Python front end. You need both halves: Lean for the
runtime and the proofs, Python for the parser and the CLI.

# Prerequisites

* [elan](https://leanprover-community.github.io/get%5Fstarted.html), the Lean toolchain
  manager. The pinned toolchain is read from `lean-toolchain`; you never install it by hand.
* [uv](https://docs.astral.sh/uv/) for the Python side.
* PastaLean has Mathlib as a dependency. Please use a machine with appropriate good RAM and disk space. An appropriate machine would have atleast 32 GB of RAM, in order to build and observe fast library build speed.


# Building

```bash
git clone https://github.com/siddhartha-gadgil/PastaLean
cd PastaLean
lake exe cache get      # prebuilt Mathlib oleans — do not skip this
lake build
uv sync
```

`lake exe cache get` downloads Mathlib's compiled artefacts. Without it the first build compiles
Mathlib from source, which takes hours.

# Using PastaLean as a dependency

To elaborate generated Lean inside your own package, add PastaLean to its `lakefile.toml`:

```toml
[[require]]
name = "pastalean"
git = "https://github.com/siddhartha-gadgil/PastaLean"
rev = "master"
```

Then `lake update pastalean` to write the revision into `lake-manifest.json`, and `lake build`.
Your package's `lean-toolchain` has to match PastaLean's, since Lean does not load oleans built by
another toolchain. PastaLean is not indexed on Reservoir, so the dependency is given by git URL
rather than by `scope`.

Generated code needs two of the libraries the package declares:

```leanRaw
import PastaLean
import Libraries
open PastaLean Libraries
```

`PastaLean` is the runtime the generated code calls into, and `Libraries` is the standard-library
surface it opens alongside it. Note that this gets you the Lean half only. Producing the Lean in
the first place needs the Python front end, which is the `uv sync` above and is not a Lake
dependency.

# Checking the install

```bash
uv run pastalean translate example_scripts/commands/union_find.py
uv run pastalean run example_scripts/commands/union_find.py
```

The first prints Lean; the second translates, compiles and executes it, and should print exactly
what CPython prints for the same file. That program has an `if __name__ == "__main__":` guard,
which is what makes `run` possible: without one no `main` is emitted.

# Optional dependencies

`uv sync` installs the core dependencies and the dev group, which covers `translate`, `run`,
`json`, `batch` and `refute`. The rest are optional extras declared in `pyproject.toml`, and
they compose: `uv sync --extra server --extra mcp`.

```bash
uv sync --extra server     # pastalean serve: fastapi, pydantic, uvicorn
uv sync --extra mcp        # pastalean mcp: the Model Context Protocol server
uv sync --extra refute     # pastalean refute: hypothesis, crosshair, icontract
```

Install `server` and `mcp` before you use them. `pastalean serve` and `pastalean mcp` import
their dependencies at startup and fail without the matching extra.

`refute` installs Python's Hypothesis and CrossHair as dependencies which PastaLean can use. You
can use these tools to compare PastaLean results with them too. Note that not installing these
tools does not hamper refute capabilities of PastaLean.
