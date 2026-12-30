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

namespace Docs.Pages.GettingStarted

#doc (Manual) "How to get started" =>
%%%
tag := "getting-started"
%%%

To get started with PastaLean after installation, the simplest way is to take a small Python function, add a contract, and translate it to Lean.

# Translate something

```bash
pastalean translate your_program.py          # Lean on stdout, then compile-check
pastalean translate your_program.py --no-check   # codegen only, faster
pastalean translate your_program.py -v           # show the JSON IR and Lean syntax
```

A `def main` is emitted only when your source has a `main` function or an
`if __name__ == "__main__":` guard; the *CLI* page covers what happens without one.

# Run it against CPython

```bash
python3 your_program.py < input.txt
pastalean run your_program.py < input.txt
```

If the two outputs disagree, that is a bug; *Contributing* says how to report it.

# Add contracts

```python
from pastalean.contracts import *

def clamp(x: int) -> int:
    Requires(True)
    Ensures(Result() >= 0)
    if x < 0:
        return 0
    return x
```

`pastalean.contracts` is the marker module, which is a fancy wrapper over `assert` statements (the
[Contracts](REL/proving/) page covers the full vocabulary). It ships with the `pastalean` package, so an annotated program still runs under CPython. PastaLean recognises the import by name, strips it, and turns each marker into part of the Lean specification, so the module does not have to be installed for translation to work. Note that the older spellings `contracts` and `contract_passta` are still recognised.

Once you convert the above function, you will notice a provable and a runnable twin of the function in the generated Lean file. The provable twin is pure and total, shaped for reasoning. The runnable twin, written `f'rn`, executes and must agree with CPython. You can evaluate the runnable twin in Lean using `#eval` commands.

# Reach the obligation

```bash
pastalean translate clamp.py -o clamp.lean
```

The generated file holds `clamp`, the provable twin over `Int` and the theorem the contracts became. A body that branches lowers to a Hoare triple[^hoare] with a binder for the result:

```leanRaw
⦃⌜True⌝⦄ clamp x ⦃⇓r => ⌜r ≥ 0⌝⦄
```

Its proof is left open as `:= by all_goals sorry`. Before leaving it open as sorry, we add loop invariants using `mvcgen` provided by user in Python contracts, and then try a proof automation tactic to search for simple functional proofs(pure best-effort).

We recommend using your AI agents with the [MCP server](REL/mcp/) to fill in the proof, which will be checked by Lean before you trust the code.

# Search for counterexamples first

```bash
pastalean refute your_program.py
```

Before spending effort on a proof, let refute look for an input on which the claim is simply
false.

# More

- If you would like to get started with the theoretical and design choices behind PastaLean, please read
  [How PastaLean is implemented](REL/implementation/).
- If you would like to convert libraries, refer to [Libraries](REL/libraries/).

[^hoare]: A Hoare triple `⦃P⦄ c ⦃Q⦄` states that if the precondition `P` holds before `c`
runs, the postcondition `Q` holds of its result afterwards.
