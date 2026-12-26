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

namespace Docs.Pages.Typeinfer

#doc (Manual) "TypeInfer" =>
%%%
tag := "typeinfer"
%%%

A standalone type inference engine and type checker for Python, written in Lean 4, that runs
without Mathlib.

# Why it exists

The Lean backend cannot emit well-typed Lean from untyped Python. Something has to decide that
`x` is an `Int` before `x + 1` can become `x +ₚ (1 : Int)`. Off-the-shelf checkers were not
usable for this: they are built to report problems to a human, not to produce a total assignment
that a code generator can rely on, and none of them hands back a machine-checkable account of
why it believes what it believes.

So TypeInfer is a pre-pass of the transpiler first and a type checker second. It infers a type
for every binder it can and stamps it on the IR; it rewrites nothing else.

# What a type is

Everything the engine knows about a value is one `PyType`. The constructors are the ones you
would expect — `int`, `bool`, `str`, `float`, `None`, `list[T]`, `set[T]`, `dict[K, V]`,
`tuple[…]`, `Optional[T]`, `Callable[…]` and a user class by name — plus two that do the real
work. `unknown`, printed `?`, means nothing is known *yet*; `Any` means two facts about the same
slot contradict each other.

Those two are the bottom and top of a lattice, and they are what makes inference terminate.

```figure
pytype-lattice.svg | The PyType lattice: unknown at the bottom, Any at the top, every concrete type between them; the numeric tower bool to int to float, and None joined with T giving Optional of T
caption: `join` is the least upper bound. Every slot starts at `?` and only ever moves up, so the fixpoint cannot cycle.
```

Start every slot at `?` and join in whatever the program says about it. Joining with `?` leaves
a type alone, so the first fact wins; joining two different concrete types gives `Any`, which is
the signal to box the value as `PyAny` rather than guess. Because each pass can only move a slot
up, and the lattice has finite height along any chain, the pass stops when nothing moves.

The lattice is not flat. Python's numeric tower is a real chain — `bool` joins into `int` and
`int` into `float` — so a list written with both `1` and `2.5` stays `list[float]` instead of
degrading to `list[Any]`. `None` joined with `T` gives `Optional[T]`, with `Optional[Any]`
collapsing back to `Any`, because a nullable dynamic value is just a dynamic value. And the
containers recurse into their elements, so `list[?]` sits below `list[int]`, which sits below
`list[Any]`, which is the structure the diagram above draws.

The dual operation, `meet`, runs the other way: it combines the requirements a binder's *uses*
impose and narrows. `Any` is its identity and `?` absorbs. The join and meet rules in full, and
the interprocedural fixpoint, are on the Theory page.

# Running it

`pastalean typeinfer` runs the engine on its own: no code generation, no Mathlib, and a binary
that boots in a fraction of a second. Give it a Python file and it prints that file back with
the types it worked out written in as ordinary PEP 484 annotations.

```python
def evens(n: int):
    out = []
    for i in range(n):
        out.append(i * 2)
    return out


def total():
    data = evens(5)
    s = 0
    for x in data:
        s = s + x
    return s
```

```bash
pastalean typeinfer evens.py
```

```python
def evens(n: int) -> list[int]:
    out: list[int] = []
    for i in range(n):
        out.append(i * 2)
    return out

def total() -> int:
    data: list[int] = evens(5)
    s: int = 0
    for x in data:
        s = s + x
    return s
```

Nobody annotated `out` or `data`. The element type of `out` is the join of what `append` puts
into it; `data`'s type comes from `evens`, whose return was itself inferred. That second step is
the interprocedural half of the fixpoint — `total` cannot be typed until `evens` is.

`--check` turns the same engine into a type checker, reporting every annotation a body
contradicts and every slot no single type satisfies. The rest of the command line — the other
output formats, coverage reporting and the `--fail-under` gate for continuous integration,
directory mode, and the certificate flags — is in the `typeinfer` section of the command-line
page.

# Where it stands against the baselines

On the TypeEvalPy autogen set TypeInfer resolves 72.7% of slots exactly, ahead of HeaderGen at
65.7%; on TypyBench it scores 0.284 TypeSim against pyrefly's 0.243.

```figure
typeevalpy.svg | TypeEvalPy autogen, exact match: TypeInfer 72.7 percent, HeaderGen 65.7, Jedi 37.0, Scalpel 20.2, Type4Py 7.0
typybench.svg | TypyBench, TypeSim: TypeInfer 0.284, pyrefly 0.243, pyre 0.239, pytype 0.158, hityper 0.105
caption: Inference accuracy against the standard baselines.
```

Type checking is measured separately, on 195 seeded errors: how many a checker catches, how many
errors it reports on the unmodified originals, and how long it takes. TypeInfer catches 95.9%
and flags none of the originals, where mypy flags 19.2% of them.

```figure
typecheck.svg | Type checking on 195 seeded errors, by checker: errors caught, false reports on the unmodified originals, and wall-clock time
caption: TypeInfer against pyright, zuban, pyrefly, ty and mypy. A low false-report rate matters more here than raw speed, because the transpiler must accept correct programs.
```

The Type checking page describes how the suite is seeded and what each column means.

# Certificates

Checking produces a certificate alongside its verdict, in a form a separate checker validates
without trusting the engine that produced it. The Type checking page describes what one records
and what an accepted one proves.
