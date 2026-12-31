import VersoManual
import PastaLean
import Libraries
import Docs.Shared

open Lean Meta Elab

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PastaLean
open Site
open Std.Do

set_option linter.unusedVariables false
set_option verso.code.warnLineLength 500

namespace Docs.Pages.Implementation.Pygens

#doc (Manual) "Code generation (PyGens)" =>
%%%
tag := "implementation-pygens"
%%%

Code generation is handled by one generator for each Python AST node type. These generators
turn an AST node into Lean syntax. They are registered with an attribute such as
`@[pygen "NodeType"]`, and {name}`PastaLean.getCode` chooses the generator using the IR node's
`node_type`.

Use this section to understand *how* a Python node becomes Lean code. Use [PyAPI](REL/implementation/pyapi/) to understand *what* the operation itself does.

Generators run in {lean}`PastaLean.PygenM` a state monad over Lean's `TermELabM`, which is defined in `PastaLean/Codegen.lean`. It combines parsing state with the Lean type-elaboration monad. The
state mainly tracks names that are in scope and names that have been declared with `let mut`.

```lean
abbrev PygenM := StateT PyGen.State TermElabM
```

`PastaLean/Codegen.lean` also contains the generator registry and
{name}`PastaLean.getCode`, as well as these state helpers:

* {name}`PastaLean.withFixedVariables` limits variable tracking to one block.
* {name}`PastaLean.hasVar` checks whether a name is in scope.
* {name}`PastaLean.addVar` registers a name in scope.

A second attribute, `@[pygen_transform <category>]`, registers a rewrite rather than a generator.
A function tagged with it has type `TSyntax kind → PygenM (TSyntax kind)` and is applied to every
piece of syntax {name}`PastaLean.getCode` produces in that category, after the generator has run
and before the result is returned. The transformers defined in `PastaLean/PyGens/Basic.lean` are
what let the backend elaborate each generated term and command as it is built, so that a failure
is reported against the node that caused it, and what inserts an `←` when a generated term turns
out to be `Id`-typed in a position that expects a value.

# Syntax categories

A Python AST node can become different Lean syntax in different places.

For example:

* An `Assign` at the top level becomes a `def` command.
* The same `Assign` inside a function becomes a `let mut` or a reassignment in a `do` block.
* An expression node becomes a Lean term.

Each generator takes the target syntax category as its first argument. It checks the category and
returns the appropriate Lean syntax.

If a generator cannot handle a category, it raises an error. {name}`PastaLean.getCode` then tries
the next generator registered for that AST node type.

# Pure function bodies

A function with no mutation or effects can be lowered to a pure Lean term instead of a `do` block.
This keeps the result easy to unfold with `simp` and `taste?`.

{name}`PastaLean.pureFunctionBodySyntax` handles this path:

1. {name}`PastaLean.splitList` takes the function's statements.
2. It prefixes the first statement's node type with `Head_`.
3. It stores the remaining statements under `rest`.
4. The `Head_*` generator lowers the first statement as a `let` or `if` whose body contains the remaining statements.

For example, a sequence of statements becomes a nested expression:

```lean
example :=
  let x := 1
  let y := 2
  y
```

Only the `term` category is implemented for `Head_*` nodes. If a statement cannot be expressed in
a pure term, the generator raises an error and lowering falls back to a `do` block.

We only convert the function body into a Monadic `do` block when it contains a mutation or an effectful operation, a best-effort is made to keep the generated code as pure as possible.

# Every generator

Listed by the file that defines it.

* [`PastaLean/PyGens/Basic.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/Basic.lean) — `BinOp`, `BoolOp`, `Compare`, `Constant`, `Dict`, `IfExp`, `List`, `Name`, `Set`, `Starred`, `Tuple`, `UnaryOp`
* [`PastaLean/PyGens/Calls/CallExpr.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/Calls/CallExpr.lean) — `Attribute`, `Call`, `FormattedValue`, `JoinedStr`
* [`PastaLean/PyGens/Core/Assign.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/Core/Assign.lean) — `AnnAssign`, `Assign`, `Delete`, `Return`
* [`PastaLean/PyGens/Core/Subscript.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/Core/Subscript.lean) — `Subscript`
* [`PastaLean/PyGens/UseCases/Assert.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/Assert.lean) — `Assert`, `Head_Assert`
* [`PastaLean/PyGens/UseCases/ClassDef.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/ClassDef.lean) — `ClassDef`
* [`PastaLean/PyGens/UseCases/Comments.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/Comments.lean) — `Comment`, `DocString`, `Head_Comment`, `Head_DocString`
* [`PastaLean/PyGens/UseCases/ControlFlow.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/ControlFlow.lean) — `AugAssign`, `Break`, `Continue`, `Expr`, `For`, `Global`, `If`, `Pass`, `While`
* [`PastaLean/PyGens/UseCases/Exceptions.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/Exceptions.lean) — `Raise`, `Try`
* [`PastaLean/PyGens/UseCases/FuncDef.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/FuncDef.lean) — `FunctionDef`, `Module`, `Head_AnnAssign`, `Head_Assign`, `Head_AugAssign`, `Head_FunctionDef`, `Head_If`, `Head_Match`, `Head_Pass`, `Head_Return`
* [`PastaLean/PyGens/UseCases/HeapPrelude.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/HeapPrelude.lean) — `HeapPrelude`
* [`PastaLean/PyGens/UseCases/Imports.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/Imports.lean) — `Import`, `ImportFrom`, `Head_Import`, `Head_ImportFrom`
* [`PastaLean/PyGens/UseCases/LambdaExpr.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/LambdaExpr.lean) — `Lambda`
* [`PastaLean/PyGens/UseCases/ListComp.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/ListComp.lean) — `DictComp`, `GeneratorExp`, `ListComp`, `Range`, `SetComp`
* [`PastaLean/PyGens/UseCases/Match.lean`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyGens/UseCases/Match.lean) — `Match`

Besides the `Head_*` keys, two of these names are not Python AST node types. `Range` is
introduced by the intermediate representation for the common iteration form, and `HeapPrelude`
is a synthetic node the driver prepends under `--heap` to carry the module's class declarations
ahead of everything that mentions them.
