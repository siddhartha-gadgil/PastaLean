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

namespace Docs.Pages.Contact

#doc (Manual) "Contact us" =>
%%%
tag := "contact"
%%%

# Something is wrong

Open an [issue](https://github.com/siddhartha-gadgil/PastaLean/issues) for a bug in PastaLean or in
these pages. A translation bug is quickest to act on as a differential: the Python program, what
CPython prints, and what PastaLean prints. [Contributing](REL/contributing/) gives the full form.

# Something is missing from these pages

Say so in a
[discussion](https://github.com/siddhartha-gadgil/PastaLean/discussions). A construct that has no
page, an explanation that assumes too much, an example that does not cover your case: all of these
are worth raising, and they are the main source of new pages.

# Using PastaLean in your own work

Please cite the paper. The BibTeX entry is below, and
[Installation](REL/installation/#using-pastalean-as-a-dependency) covers adding the package to a
Lake project.

# Integrating PastaLean into a larger system

Open a
[discussion](https://github.com/siddhartha-gadgil/PastaLean/discussions) describing what you are
building, or reach out to the maintainers directly. Questions about where the transpiler sits in a
pipeline, which parts of a codebase are worth translating, and what a proof obligation should look
like for your setting are all welcome.

# Citation

```text
@misc{gupta2026pastalean,
  title  = {PastaLean: Deterministic transpilation from Python to Lean for Verification},
  author = {Anirudh Gupta and Petros Markopoulos and Siddhartha Gadgil},
  year   = {2026},
  eprint = {2610.34205},
  archivePrefix = {arXiv},
  url    = {https://arxiv.org/abs/2610.34205}
}
```
