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

namespace Docs.Pages.Language.Functions.Closures

#doc (Manual) "Nested functions and closures" =>
%%%
tag := "functions-closures"
%%%

A nested function is lifted out to a sibling definition whose extra parameters are the variables
it captured, and the enclosing function supplies them at each call site.

# Example

```python
def make_adder(offset: int):
    def add(value: int) -> int:
        return value + offset
    return add


def total(numbers: list[int]) -> int:
    running = 0

    def accumulate(value: int) -> None:
        nonlocal running
        running += value

    for number in numbers:
        accumulate(number)
    return running
```

```lean
def _make_adder'add := fun (value : Int) ↦ fun (offset : Int) ↦ value +ₚ offset

attribute [simp, taste_ingr] _make_adder'add

def make_adder := fun (offset : Int) ↦ fun (value : Int) ↦ _make_adder'add value offset

def _total'accumulate := fun (value : Int) ↦ fun (running : Int) ↦
  let running := (running +ₚ value : Int)
  running

def total := fun (numbers : List Int) ↦
  Id.run
    (do
      let mut running : Int := (0 : Int)
      for number in (PastaLean.pyIter numbers) do
        running := _total'accumulate number running
      return running)
```

# What happens

`closureConvertFunction`, in `PastaLean/PyGens/Transform/ClosureConvert.lean`, performs the lift
on the JSON IR before code generation. It works outermost-first, so a name that becomes a
parameter of one helper is available for a helper one level deeper to capture in turn; `def a:
def b: def c` needs no special case. Each lifted name is registered as a user name, so a
reference to it in the runnable twin picks up the `'rn` suffix like any other user function.

The inner function is emitted as a definition of its own, named by joining the outer and inner
names with an apostrophe and prefixing an underscore, as in `_make_adder'add`. Its Python
parameters come first and the captures follow. Where the outer function called the inner one
directly, the call passes the captures as extra arguments. Where the inner function escapes as a
value — returned, or handed to another function — the outer definition produces a Lean function
that partially applies the sibling with the captures already supplied. `make_adder` is therefore
a function from `offset` to a function from `value`.

## What counts as a capture

A capture is a name the inner body reads that the enclosing scope binds and the inner scope does
not. Builtins and module-level names fall outside the intersection, being already in scope in the
generated Lean. The intersection is computed with these refinements:

* Every Python binding form is counted as an inner binding — positional-only, positional,
  `*args`, keyword-only and `**kwargs` (`functionParamNames`). A `*args` name the enclosing
  function also binds would otherwise be captured as an extra parameter shadowing the real one.
* Comprehension and lambda targets are counted too (`comprehensionBoundNames`). A helper whose
  body contains `sum(v for v in arr)` does not capture `v`, which would arrive as an untyped
  parameter.
* A helper that calls an already-lifted sibling also captures that sibling's captures, whether or
  not it names them, so it can forward them at the call site.

A capture keeps the type of the outer binding it came from: the enclosing function's parameter
annotations first, then the inferred type of the local's first assignment.

## Threading a mutated capture

A capture the inner function assigns to, declared `nonlocal`, is threaded rather than mutated:
it becomes both a parameter and part of the result, and the caller rebinds it from what comes
back. In `total`, `accumulate` takes `running` as a second parameter and returns the updated
value, which the loop writes back into its own mutable `running`. Assignment through the name
counts as mutation as well — `grid[i][j] = v`, `xs.append(x)`, and passing the name in the
mutated argument slot a library declares, such as `heappush(h, x)`.

Threading imposes requirements on the helper, each refused with its own message:

* A body that mixes `return <value>` with a bare `return` would have to hand back an `Option`,
  which its callers do not expect.
* A body returning a value on some paths and falling off the end on others has no threaded state
  to return on the remaining path, so an explicit `return` is required.

A threaded call in an expression is hoisted into a statement that rebinds the state. Where
hoisting would change when the call runs — a guarded operand of `or`, the non-taken arm of a
conditional expression, the element of a comprehension — the call is lowered in place instead, as
a branch or an accumulator loop, so the short-circuit is preserved.

## Mutually recursive siblings

Nested defs are grouped into strongly connected components of the directed sibling-call graph. A
one-directional reference leaves a DAG, so each def stays its own lift, ordered callee before
caller.
A genuine cycle becomes one `mutual` block whose members share the union of their captures as
extra parameters:

```python
def classify(limit: int) -> list[int]:
    def is_even(n: int) -> bool:
        if n == 0:
            return True
        return is_odd(n - 1)

    def is_odd(n: int) -> bool:
        if n == 0:
            return False
        return is_even(n - 1)

    out = []
    for i in range(limit):
        if is_even(i):
            out.append(i)
    return out
```

```lean
mutual
  partial def _classify'is_even : Int → Bool := fun (n : Int) ↦
    if n = (0 : Int) then Bool.true else _classify'is_odd (n -ₚ (1 : Int))
  partial def _classify'is_odd : Int → Bool := fun (n : Int) ↦
    if n = (0 : Int) then Bool.false else _classify'is_even (n -ₚ (1 : Int))
end
```

A `mutual` block needs an explicit type on each member, so every parameter of every member of a
cycle must have a type inference can supply. A cycle whose members use `nonlocal` or mutate a
capture is refused: threading state across a cycle is not implemented.

## Mutation and escape together

A closure that both mutates a capture and escapes is not supported in the default value-semantics
mode. A stateful counter, whose returned function must see the updates its earlier calls made,
needs a cell that outlives the call that created it, and value threading has nowhere to put one.
The backend reports that it could not translate the `def` and, in the default best-effort mode,
leaves a `pyUnsupported` placeholder; under `--strict` the driver returns the error instead and
emits nothing:

```lean
def make_counter := pyUnsupported "unsupported FunctionDef (backend could not translate)"
```

A warning is printed when this happens, so the failure is visible. The placeholder also takes no
arguments, so a later `make_counter()` lowers to the bare name, binding the placeholder itself
rather than a function. Calling what that name holds, as in `c()`, keeps its argument list and
so applies a `PyUnsupportedValue` to `()`, which does not elaborate. The failure is therefore
reported twice: once as the warning, and again as a type error that stops the generated file
compiling.

Note that `--heap` translates the same program. In [heap mode](REL/implementation/heap-mode/) a
mutated capture becomes a `PastaLean.Ref` parameter the sibling is handed by reference, and the
sibling runs in `PastaLean.HeapM` rather than returning a tuple, so the value-threading machinery
is bypassed and the closure may escape. Its call sites await the result.

## Escaping as a value

A helper referenced outside call position — `sorted(xs, key=helper)`, or `return helper` — is
lowered by what it captures. A capture-free helper is the lifted name itself. A helper with
read-only captures becomes `fun p ↦ _outer'helper p caps`, which needs a type for each wrapper
parameter; a returned closure has its un-inferred parameters stamped `PyAny` to supply one, while
a closure handed to a foreign numeric callback is left alone, since `PyAny` would destroy its
numeric semantics, and reports the missing type instead.

# Why it is this way

The inner function could have been emitted inside the outer one, as a `where` clause or a
`let rec`. Both force the outer definition to be marked `partial`, because Lean cannot in
general see that a locally recursive helper terminates, and a `partial` definition has no
equation lemma. Losing the equation lemma means losing the ability to rewrite with the
definition, which is what a proof about the outer function needs. The sibling avoids that for a
non-recursive inner function: it is checked for termination on its own and keeps its `simp` and
`taste_ingr` tags, so an assertion such as `make_adder(5)(3) == 8` is discharged without help.

The argument stops at recursion. A lifted sibling that calls itself is emitted `partial`
regardless, so it carries no equation lemma and no tags. The memoised depth-first search of a
dynamic-programming solution becomes `partial def _max_score'dfs : Int → List Int → Int → Int`,
with no attribute line after it. Lifting has bought the outer function its own termination check;
the recursive helper that outer function depends on is as opaque as a `let rec` would have been.

Lifting also makes the data flow explicit. A Lean closure capturing `offset` implicitly would
hide it from any theorem about the inner function; as a parameter it can be quantified over and
constrained.

The gap on mutating closures that escape follows from the same commitment. Giving a closure a
cell it can update means a state monad, and a definition in one is no longer a pure function a
proof can reduce. Heap mode accepts that cost for a whole program at once, which is why it is a
mode rather than a per-function fallback. Supporting the case inside the default mode means
emitting it in the runnable twin alone and finding something else for the provable one, which has
not been done, so the construct is rejected instead of approximated.
