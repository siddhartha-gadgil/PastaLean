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

namespace Docs.Pages.Language.Statements.Scope

#doc (Manual) "Scope" =>
%%%
tag := "statements-scope"
%%%

A function's local names become bindings inside its body; a module-level name becomes a
top-level `def`, and rewriting one produces a further `def` rather than a mutation.

# Example

```python
threshold = 10

def is_large(value: int) -> bool:
    return value > threshold

counter = 0
for value in [4, 20, 30]:
    if is_large(value):
        counter = counter + 1
```

```lean
def threshold :=
  (10 : Int)

def is_large := fun (value : Int) ↦ decide (value > threshold)

def counter₀ :=
  (0 : Int)

def p'_for_a4cd4c :=
  List.foldl
    (fun p'_state_1 value =>
      Id.run
        (do
          let mut counter := p'_state_1
          if h_1 : PastaLean.pyTruthy (is_large value) then
            counter := counter +ₚ (1 : Int)
          return counter))
    counter₀ (PastaLean.pyIter [(4 : Int), (20 : Int), (30 : Int)])

def counter :=
  p'_for_a4cd4c
```

`threshold` is never written, so `is_large` names it directly. `counter` is written by the loop,
so its entry value takes the name `counter₀` and its exit value takes the name `counter`.

# What happens

Inside a function, scope works as Python's does: a parameter is a lambda binder, a local name is
a `let` or a `let mut`, and both end with the body. A module-level name that a function only
reads is left as a reference to the top-level `def` of that name. No argument is added and no
state is threaded, because an unwritten global is a constant.

Module level is where the two languages differ. Python executes top-level statements in order
and mutates module globals as it goes. Lean has no top-level statement execution and no mutable
globals: a `def` is one immutable binding and cannot be redefined in the same namespace. A
whole-module pass in `src/transpile/toplevel_state.py` works out which globals each top-level
block writes and which later statements read them, and the backend emits the block as a state
transformer over those names.

The mechanics are visible in the generated names. The value a block reads on entry is bound
under a versioned name, `counter₀`, leaving the clean name free. The block becomes a generated
`def` — `p'_for_...` for a loop, `p'_if_...` for a branch — whose body is an `Id.run do` over
the threaded names, a top-level `for` becoming a `List.foldl` whose accumulator is the tuple of
names it writes. The tuple is right-nested, so a block writing three names accumulates
`(a, (b, c))` and each re-export projects its own component. The six hex digits are the head of a
SHA-1 over the statement's position in the module body, which keeps two textually identical
blocks apart.

## Which blocks are threaded

Only an `If`, `For`, `While`, `Match` or `Try` at module level is a candidate, and only names
that already have a module-scope initializer at that point are threaded. A name the block assigns
without any earlier top-level assignment, such as a tuple-unpack temporary, is block-local and
stays inside the lowering.

The block must also be pure. `ensureTopLevelBlockIsPure` in
`PastaLean/PyGens/UseCases/ControlFlow.lean` rejects a threaded block whose body performs IO or
can raise, since the block and every name re-exported from it would have to be lowered in `IO` or
`PyExcept` instead of `Id.run`, and lowering them pure would drop the effect without saying so.
The error asks for the code to be moved into a function or an `if __name__ == "__main__"` block.

## Versioning across re-initialization

The analysis is sequential, so a name may be initialized, consumed by a block, and initialized
again. Each consumed initializer takes the next version of the name, and a block whose result a
later plain assignment shadows re-exports under a versioned name of its own, leaving the clean
name for the final definition:

```python
total = 0
for v in [1, 2]:
    total = total + v

total = 5
for v in [3, 4]:
    total = total + v
```

```lean
def total₀ :=
  (0 : Int)

def p'_for_be7090 :=
  List.foldl
    (fun p'_state_1 v =>
      Id.run
        (do
          let mut total := p'_state_1
          total := total +ₚ v
          return total))
    total₀ (PastaLean.pyIter [(1 : Int), (2 : Int)])

def total₀2 :=
  p'_for_be7090

def total₀3 :=
  (5 : Int)

def p'_for_710bfb :=
  List.foldl
    (fun p'_state_1 v =>
      Id.run
        (do
          let mut total := p'_state_1
          total := total +ₚ v
          return total))
    total₀3 (PastaLean.pyIter [(3 : Int), (4 : Int)])

def total :=
  p'_for_710bfb
```

The first loop's result is `total₀2`, dead as far as the program is concerned but still a
declaration, and the second loop owns `total`. A reader who wants the module's final value of a
global always reads the undecorated name.

A `global` declaration is itself a no-op. `PyGens/UseCases/ControlFlow.lean` registers a
`Global` generator that emits the same empty binding as `pass`, because a global the function
only reads already resolves to its top-level `def` and the declaration adds nothing. The limit
sits earlier, in `visit_FunctionDef` in `src/transpile/node_visitor.py`: a function that
declares a name `global` and then writes it is refused outright, whether the write is a rebind,
an item or attribute store, a `del`, or a bare mutating method call. Every one of those would
have to replace a top-level `def` from inside a call, which state threading does not reach: it
covers top-level blocks only. `nonlocal` is not handled here at all; a name an inner function
writes in an enclosing function goes through closure conversion.

# Why it is this way

The split between analysis and emission follows from how the backend is driven. The Lean process
is fed one top-level statement at a time, so it cannot see whether a statement three lines down
reads a name this block wrote. Python's AST tooling sees the whole module at once, so that is
where the question is answered.

Re-exporting each mutated name as its own `def` keeps the translated module usable. Collapsing
the whole module into a single `do` block would model the mutation equally well, and would bury
every module-level name in a local scope no later declaration could reach. Since the output is
meant to be Lean code someone imports and proves things about, the names have to survive as
declarations.

The versioned entry name exists because the clean name has to be the final one. Code written
against the translation should refer to `counter`, so the decoration goes on the entry value,
which nothing else mentions.
