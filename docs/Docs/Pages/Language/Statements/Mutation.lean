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

namespace Docs.Pages.Language.Statements.Mutation

#doc (Manual) "Rebinding a variable" =>
%%%
tag := "statements-mutation"
%%%

A name written inside a loop or a branch becomes a `let mut` binding in an `Id.run do` block; a
name rebound in straight-line code is only shadowed.

# Example

```python
def clamp(value: int, limit: int) -> int:
    result = value
    if result > limit:
        result = limit
    return result
```

```lean
def clamp := fun (value : Int) ↦ fun (limit : Int) ↦
  Id.run
    (do
      let mut result : Int := value
      if h_1 : result > limit then
        result := limit
      return result)
```

# What happens

Straight-line rebinding does not need mutability: a second `let` of the same name shadows the
first, and the statements after it see the newer binding, which is the form the page on
assignment shows. Mutability is needed when the write happens somewhere the read cannot be put
in scope of — a loop body, or a branch that writes a name read after the `if`. There the
generator lifts the function body into `Id.run do`, introduces the name once with `let mut` and
its inferred type, and turns each later Python assignment into `name := expr`.

The mechanism particular to branches is the pre-declaration. When a name is assigned in only
some arms of an `if` but read afterwards, the `let mut` is emitted before the `if` rather than
in the arms that write it. A Lean `let` introduced inside an arm ends with that arm, so
otherwise each arm would bind a name of its own, the arms that assign nothing would bind no name
at all, and the read after the `if` would have nothing in scope. One enclosing binding, written
by whichever arm runs, is what reproduces Python, where an assignment inside a branch outlives
it.

The binder's type is the join of every value written to it, settled before code generation; the
page on assignment explains why that cannot be left to Lean. The branches are dependent `if`s
carrying the condition as a hypothesis, as the page on `if` describes.

## Every local in the block is mutable

`let mut` is not applied per variable. Once a construct forces the body into a `do` block, every
local binding in that block is emitted as `let mut`, including the ones nothing ever writes twice:

```lean
def running_total := fun (xs : List Int) ↦
  Id.run
    (do
      let mut k : Int := (3 : Int)
      let mut total : Int := (0 : Int)
      for x in (PastaLean.pyIter xs) do
        total := total +ₚ x
      let p'_ret_1 := total +ₚ k
      return p'_ret_1)
```

`k` is assigned once and read once. It is `let mut` because it is a local of a `do` block that the
loop already forced, not because anything mutates it. The generator decides the shape of the body
and then binds every local in it uniformly, which is why reading `let mut` as a claim that the
variable changes is a mistake.

## How an escaping name is detected

The names that need the pre-declaration are computed on the Python side, by
`annotate_if_assigned_names` in `src/transpile/toplevel_state.py`, which walks each statement list
and annotates every `If`, `Try`, `For` and `While` in it. The annotation is an intersection of two
sets: the names assigned anywhere inside the block, collected recursively by
`_block_mutated_names`, and the names referenced by a later statement of the same list, collected
by `_names_referenced`. A name in both escapes the block and is hoisted.

Assignment here covers more than the `=` statement. A bare `xs.append(v)` counts as a write to
`xs`, because the value-semantics runtime lowers it to a rebind of the receiver, and so does a
library call declared to mutate an argument, such as `heapq.heappush(h, x)`. The set of such
method names is not a literal in the Python file: `driver.refresh_library_info` overwrites it from
the backend's `libraryInfo` task, so the analysis and the code generator cannot disagree about
which calls mutate. Note that a subscript or attribute target contributes no name to this set,
since it binds none; only plain names and the names inside a tuple target are collected.

Taking the intersection is what keeps the hoist narrow. A name assigned in a branch and used only
inside that branch is in the first set and not the second, so it is left where it is and keeps its
own per-branch scope and type. Because the inner collection recurses, a name first bound in a
nested loop is picked up by the outermost block that still reads it, which is the scope Python
would give it.

# Why it is this way

What decides between the two shapes is scope, not how often a name is written. Several writes in
straight-line code are several `let`s, however many there are, because each read that follows is
already inside the scope of the write it should see. A single write inside a branch or a loop
needs `let mut`, because the read that should see it is outside the scope Lean would give it. A
rule that counted assignments instead would misjudge both cases.

Climbing no further than the code forces is the principle the page on the effect ladder states:
a pure term can be rewritten by `simp` and `grind`, while a `do` block has to be reasoned about
through its weakest precondition. Lean offers local mutable bindings only inside `do` notation
and only for a monad, and `Id`, whose bind is application, is the weakest monad that has them,
so the block remains a pure value. The page on `while` loops gives the rest of the argument for
keeping that imperative shape rather than folding it away.
