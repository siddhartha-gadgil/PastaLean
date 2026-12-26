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

namespace Docs.Pages.Mcp

#doc (Manual) "MCP server" =>
%%%
tag := "mcp"
%%%

`pastalean mcp` runs a Model Context Protocol server over stdio, so an AI agent can drive
PastaLean itself: translate, refute, prove, verify. It holds one warm session, so Mathlib is
imported once per conversation, and writes what it edits under `.pastalean-mcp/`.

# Installation

```bash
uv pip install -e '.[mcp]'
```

Register the server by copying this into your client's MCP configuration, which is `.mcp.json`
in the project root for Claude Code:

```json
{
  "mcpServers": {
    "pastalean": {
      "command": "uv",
      "args": ["run", "--extra", "mcp", "pastalean", "mcp"]
    }
  }
}
```

# The tools

Translating and proving:

- `translate_python` — Python to Lean, returning the generated file, the open obligations, and a
  `degraded` flag meaning some logic became `pyUnsupported` and cannot be verified as written.
- `check_lean` — elaborate Lean against PastaLean and Mathlib, returning diagnostics. The
  iteration tool.
- `typecheck_python` — run TypeInfer over Python and report contradicted annotations.
- `verify_theorems` — the verdict. Compiles, then audits each theorem with `#print axioms` and
  audits the file against the pristine translation, so a proof cannot pass by weakening the
  statement it proves.

Counterexamples and execution:

- `find_counterexample` — search for inputs breaking the contracts and property functions,
  judging every witness in the provable twin, the runnable twin and CPython.
- `float_model_report` — how far CPython and the two twins sit from the sound IEEE enclosure.
- `run_differential` — run a program under CPython and as the runnable twin, comparing stdout.

Reading the repository, so a model need not guess at it:

- `find_definition` — the source of a Lean declaration in the runtime or `Libraries`.
- `search_lemmas` — theorems, `@[spec]` and `@[simp]` facts matching a pattern.
- `grep_source`, `read_source` — regular-expression search and line-range reads.
- `get_guide` — the written guidance on contracts, proving and verifiable design.
- `list_proved_examples`, `get_example` — worked examples proved without `sorry`, as contracted
  Python with the complete Lean proof.

# The skill

`.claude/skills/verify-python/SKILL.md` is the workflow these tools are built for, and it fixes
the order: write contracts for the function's purpose, translate, look for a counterexample
before attempting a proof, prove by editing only what follows `:= by`, then verify. It is worth
reading even when driving the tools by hand.

The skill also fixes what may not be claimed. Nothing counts as verified on the strength of
tests, of a file that compiles, or of a `sorry`. Each function is reported as proved, as false
with its counterexample, or as not proved yet with the obligation that remains.
