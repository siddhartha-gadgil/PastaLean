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

namespace Docs.Pages.Implementation.Pipeline

#doc (Manual) "The pipeline" =>
%%%
tag := "implementation-pipeline"
%%%

A Python file becomes Lean text by passing through a fixed sequence of stages. The first few run
in Python, over CPython's syntax tree and over a JSON intermediate representation built from it.
The rest run in Lean, over the same JSON, inside the backend process that generates the code.

```figure
pipeline.svg | The PastaLean pipeline: Python source parsed to an AST and a JSON IR, carried through TypeInfer and codegen into Lean 4 as a provable and a runnable twin, with a machine-checked proof when contracts are present
caption: The shape of the whole pipeline. The sections below name the stages that the middle boxes stand for.
```

`src/transpile/driver.py` orchestrates the sequence. The command-line interface and the `Session`
API drive the stages in order, so you never call one by hand. The driver boots one Lean backend
per run and streams every request for the file through it, so a file with forty top-level
statements boots Lean once.

# Rewrites on the Python syntax tree

The first stage rewrites Python into Python, on CPython's own syntax tree, because some rewrites
are far easier to state there than anywhere downstream. It inlines a sibling module imported
from the same directory, so inference later sees the whole reachable program. It erases a
`TypeVar` and substitutes a type alias away, since neither survives into Lean. It replaces an
alias that is only ever called by its callee, and rewrites an iterator held in a variable and
advanced with `next` as an explicit cursor, which is `src/transpile/stateful_iter.py`. It strips
contract decorators and gives a bare `return` an explicit `None`.

# Conversion to the JSON IR

`src/transpile/node_visitor.py` walks the syntax tree and emits JSON. Every node becomes an
object with a `node_type` field, the children that node type carries, and the source line and
column. The same file holds the maps from Python operators to the names the IR uses,
`BINOP_MAP`, `BOOLOP_MAP`, `UNARYOP_MAP` and `COMPAREOP_MAP`, so `ast.Add` becomes `"add"` and
`ast.NotIn` becomes `"notin"`.

# Annotations added on the Python side

The third stage annotates the IR in place. It renames names that would collide with Lean
keywords and marks a reference to a supported library with the module and member it resolves to.
It marks a top-level function that mutates a parameter as handing it back. Then the effect
passes run: `annotate_exception_effects` marks what can raise, `annotate_io_effects` marks what
reads or writes, `annotate_real_flow` marks where a transcendental function forces a real-valued
computation, and `annotate_main_entrypoint` resolves the entry point.

`src/transpile/toplevel_state.py` runs last and does the analysis Lean cannot. Lean has no
top-level statement execution, so a bare `if` or `for` at module scope cannot mutate a module
global the way Python does. The pass computes, for each such block, the names it writes, versions
names that are re-initialised, and records the result on the IR as `mutated_names`, `state_init`,
`reexport_names` and `block_id`. The Lean backend reads those annotations and picks the syntax: a
fold, a tuple-valued `if`, or a re-export. Note that whole-module name analysis is what Python is
good at, so the analysis stays here while the decision about syntax stays with the generator.

# Rewrites on the IR, in Lean

The driver sends the whole module to the backend once, as the `inferTypes` task, before any code
generation request. `runInferTypesTask` in `py2lean.lean` rewrites the IR before inferring
anything, in a forced order.

`lowerGenerators` runs first, from `PastaLean/PyGens/Transform/GeneratorLower.lean`. It
materialises a Python function whose body contains `yield` into a list-builder: an accumulator
`__gen'acc` is prepended, `yield e` becomes an append, `yield from it` becomes an extend, and
every `return` returns the accumulator. Every consumer downstream then sees an ordinary `List`,
which the existing `PyIterable` protocol already handles. Note that materialisation is eager, so
an infinite generator consumed lazily does not terminate.

`desugarAst` runs second, from `PastaLean/PyGens/Transform/Desugar.lean`. It turns Python-only
shapes into shapes the lowering already handles. A nested `for` target `for i, (a, b) in xs`
becomes a plain binder plus a tuple assignment at the top of the body. A `for` over an unbounded
library iterator becomes a `while True` that advances the variable itself. The walrus operator is
hoisted to a preceding assignment, and the hoist is rejected wherever it would change when the
expression runs: a `while` test, an `and`/`or` operand, an `if`-expression, a comprehension or a
lambda. Generator lowering precedes desugaring so the `append` and `extend` it synthesises go
through the ordinary path.

Both passes precede inference, and the reason is recorded at the call site in `py2lean.lean`.
Inference would otherwise see an unsplit chained assignment `a = b = expr`, one node carrying
several targets from which it can learn nothing per target, and the later desugaring would strip
the stamps inference had just produced.

# Type inference

`TypeInfer.ssaModule` runs first. It is SSA renaming restricted to type mutations: a reassignment
that changes a variable's type gets a fresh version, written `x'v1`, and a reassignment at the
same type keeps the name, so an accumulator stays a single `let mut` binder. A variable holding a
`list[str]` and later a `list[int]` is therefore typed concretely at each point rather than boxed
to `PyAny`.

`TypeInfer.inferModule` then stamps an inferred type onto each binder as a `_ty` field. Inference
is interprocedural, so it sees across function boundaries in a way the per-statement generation
loop that follows cannot. Note that failure is not fatal: on any error the IR comes back
unchanged.

# Code generation

The driver walks the module's top-level statements and sends each one to the backend on its own,
as a `translate` task. A statement that came back from `inferTypes` carries an `_inferred`
marker, and `runTranslateTask` keys off it: with the marker present, generator lowering and
desugaring are skipped, since re-running them would desugar twice. Without it — a bare term, or a
module whose inference failed — codegen falls back to
`TypeInfer.stampNode (TypeInfer.ssaModule json)`, a context-free stamp of the one statement in
hand.

A generator registered for that node's `node_type` turns the statement into Lean `Syntax`, and
the syntax is printed to text. The target decides which declarations come back: `--target term`
produces an expression and `--target command` produces top-level declarations, which is what a
whole program wants. A `def main : IO Unit` appears only when the source itself has a `main`
function or an `if __name__ == "__main__":` guard.

Two rewrites are applied per definition rather than over the module, which is worth knowing when
looking for one. `closureConvertFunction` (`PastaLean/PyGens/Transform/ClosureConvert.lean`)
lifts a nested `def` to a sibling top-level `partial def` whose captured variables become extra
parameters, outermost first, so recursion through the nested name resolves and the enclosing
function stays an ordinary provable `def`. `PastaLean/PyGens/Transform/Decorators.lean` handles
the decorators applied to the definition in hand. The `FunctionDef` generator applies both.

Alongside `@[pygen "NodeType"]`, which registers a generator, `PastaLean/Codegen.lean` offers
`@[pygen_transform term]` and `@[pygen_transform command]`, which register a rewrite on the
`Syntax` a generator has just produced. `getCode` runs them after the generator returns.

# One file through every stage

Take this file, `total.py`:

```python
def total(xs: list[int]) -> int:
    s = 0
    for x in xs:
        s = s + x
    return s
```

*The Python syntax tree.* CPython parses the file first. Nothing here needs a source-to-source
rewrite, so the tree reaches the next stage as written:

```python
FunctionDef(
    name='total',
    args=arguments(args=[arg(arg='xs', annotation=Subscript(
        value=Name(id='list'), slice=Name(id='int')))]),
    body=[
        Assign(targets=[Name(id='s')], value=Constant(value=0)),
        For(target=Name(id='x'), iter=Name(id='xs'), body=[
            Assign(targets=[Name(id='s')],
                   value=BinOp(left=Name(id='s'), op=Add(), right=Name(id='x')))]),
        Return(value=Name(id='s'))],
    returns=Name(id='int'))
```

*The JSON IR.* `pastalean json total.py` prints the IR built from that tree. Trimmed to the loop:

```json
{
  "node_type": "For",
  "target": { "node_type": "Name", "id": "x", "_line": 3, "_col": 9 },
  "iter":   { "node_type": "Name", "id": "xs", "_line": 3, "_col": 14 },
  "body": [
    { "node_type": "Assign",
      "target": { "node_type": "Name", "id": "s", "_line": 4, "_col": 9 },
      "value": {
        "node_type": "BinOp",
        "op": "add",
        "left":  { "node_type": "Name", "id": "s", "_line": 4, "_col": 13 },
        "right": { "node_type": "Name", "id": "x", "_line": 4, "_col": 17 }
      } }
  ],
  "orelse": [],
  "for_assigned_names": ["s"]
}
```

The operator is already the string `"add"`, chosen by `BINOP_MAP`. `for_assigned_names` is one of
the annotations the Python side adds: it records that the loop writes `s`, which is what tells
the generator to emit `s` as a mutable binding. Note that nothing has yet decided that `add`
becomes `+ₚ`, or that `s` is an `Int`. Both are decided in Lean.

*The inferred types.* `pastalean typeinfer total.py` prints what inference found, written back as
PEP 484 annotations:

```python
def total(xs: list[int]) -> int:
    s: int = 0
    for x in xs:
        s = s + x
    return s
```

The source said nothing about `s`. Inference gave it `int`, and that stamp is what lets the next
stage pick the `Int` instance of `+ₚ`.

*The generated Lean.* `pastalean translate total.py` emits it:

```leanRaw
def total := fun (xs : List Int) ↦
  Id.run
    (do
      let mut s : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        s := s +ₚ x
      return s)

attribute [simp, taste_ingr] total

def total'rn := fun (xs : List Int) ↦
  Id.run
    (do
      let mut s : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        s := s +ₚ x
      return s)
```

Both twins are emitted, and here they agree character for character, because nothing in this body
behaves differently under exact arithmetic than it does at runtime. A function over floats, or
one that can raise, separates them.

`pastalean -v translate total.py` prints every stage above in one run, which is the quickest way
to find out which one went wrong.

# Why it is this way

Type annotation used to be a Python pre-pass, `annotate_python.py`, now deleted. The consumer of
the types is the Lean elaborator, so inference belongs next to it. One file in the Python package
still writes types onto Python source, `src/typeinfer/annotate.py`, and it runs in the opposite
direction: it takes what inference found and emits it as PEP 484 annotations for a human to read,
which is what the example above shows.

A code generator cannot emit well-typed Lean from untyped Python. Something has to decide that
`s` is an `Int` before `s + x` can become `s +ₚ x` with the right instance. What a generator
needs is a total assignment: a type for every binder, including the ones the source says nothing
about. Off-the-shelf Python checkers report problems to a person, so they stay silent where they
are unsure, and silence leaves the generator with nothing to emit.

So inference is written in Lean, as `TypeInfer`, and runs as a task on the same backend process
that generates the code. It is a library of its own, with its own entry in `lakefile.toml`.
Placing it there has one further consequence: the inference result and the elaborator that must
accept it live in one language and one environment, so an inferred type can be checked
against the runtime instance that would have to exist for it.
