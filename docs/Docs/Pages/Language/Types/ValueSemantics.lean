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

namespace Docs.Pages.Language.Types.ValueSemantics

#doc (Manual) "Value semantics" =>
%%%
tag := "types-value-semantics"
%%%

Python containers are mutable objects reached through references, Lean values are immutable, so
an in-place mutation becomes a rebuild of the container followed by a reassignment of the name.

# Example

```python
def enroll(roster: list[str], name: str) -> int:
    roster.append(name)
    return len(roster)


def alias_count(roster: list[str]) -> int:
    backup = roster
    backup.append("extra")
    return len(roster)
```

```lean
def enroll := fun (roster : List String) ↦ fun (name : String) ↦
  Id.run
    (do
      let mut roster := roster
      roster := PastaLean.pyAppend roster name
      let p'_ret_1 := (PastaLean.pyLen roster, roster)
      return p'_ret_1)

def alias_count := fun (roster : List String) ↦
  Id.run
    (do
      let mut backup : List String := roster
      backup := PastaLean.pyAppend backup "extra"
      let p'_ret_1 := PastaLean.pyLen roster
      return p'_ret_1)
```

In `enroll`, the parameter is shadowed by a mutable copy, {name}`PastaLean.pyAppend` rebuilds
the list, and the function returns the pair of its declared result and the updated roster. A
caller unpacks that pair:

```lean
def sign_up :=
  let roster := (["ada"] : List String)
  let p'_unpack_pair_1 := enroll roster "grace"
  let size := Prod.fst p'_unpack_pair_1
  let roster := Prod.snd p'_unpack_pair_1
  size +ₚ PastaLean.pyLen roster
```

`alias_count` is where the model shows its edge. CPython appends to the single list that both
names denote and returns a length one greater than it started with. The Lean copies the value
into `backup`, appends to the copy, and measures the untouched `roster`. The two programs
disagree, and they disagree quietly, because nothing in the Lean is ill-typed.

# What happens

`roster.append(name)` in Python changes one list object. Every name bound to that object sees
the change, because they all refer to the same thing. Lean has no such thing to refer to:
`List String` is a value, and a function over it can only produce another value.

## Rebuild and reassign

The translation turns each mutating operation into a pure function returning the new container,
and stores the result back into the variable. `xs.append(v)` becomes `xs := pyAppend xs v`, and
`d[k] = v` becomes `d := pySetItem d k v`. `PastaLean/Attributes.lean` holds the whole mapping:
`append` to {name}`PastaLean.pyAppend`, `extend` to {name}`PastaLean.pyExtend`, `reverse` to
{name}`PastaLean.pyReverse`, `copy` to {name}`PastaLean.pyCopy`, and so on. The variable is
declared `let mut` and the body runs inside `Id.run do`, which keeps the assignment syntactic
rather than monadic: the result is still a pure value, and the reassignment is a rebinding.

A method that both yields a value and mutates its receiver, such as `pop`, returns the pair
`(value, container)`. As a bare statement it reassigns the receiver and drops the value; as a
direct assignment `x = xs.pop()` it binds both. Where such a call appears nested inside a larger
expression, the desugaring pass hoists it into a preceding statement and leaves a fresh name
behind, because the two effects need separate statements. `setdefault` is deliberately left
un-hoisted: it yields a reference the caller then mutates, as in
`d.setdefault(k, []).append(v)`, and binding it to a temporary would append to the temporary and
lose the write. A value-mutating method on a receiver that is not a plain variable is rejected
with an error rather than translated.

## Mutated parameters

When the mutated container is a parameter, the change has to escape the function. Reassigning a
binder inside the body would be invisible to the caller, so a function that mutates a parameter
returns it alongside its declared result, and the call site unpacks the pair and rebinds the
argument. The generated names make the convention readable: `p'_ret_1` for the returned pair and
`p'_unpack_pair_1` for the temporary the caller destructures.

Library functions declare the same thing. `Libraries/heapq/Mapping.lean` marks `heappush` with a
`mutator` entry, so `heapq.heappush(h, x)` lowers to a reassignment of `h`, and `heappushpop`,
which yields a value as well, is marked `paired` and returns both. Methods that assign to `self`
are threaded the same way: the method returns `(value, self)` and the call site rebinds the
receiver.

Contracts can speak about the two ends of a mutated parameter. `Old(p)` names the entry value and
the bare name the exit value, so a postcondition can state `perm(heap, Old(heap) + [item])`.

## Aliasing

What this does not cover is aliasing. Two Python names bound to the same list are the same
object; two Lean names bound to the same value are two values. A mutation through one is not
seen through the other, and the generated program diverges from CPython there. No local check
detects it, since whether two names alias depends on how the values arrived.

# Why it is this way

Faithful reference semantics would need a heap: an `ST` or `IORef` model threaded through every
function that touches a container. That would drag otherwise pure code into a stateful monad and
take its provability with it, since a proof about such a function must reason about the heap as
well. Rebuilding the value keeps every container operation a function from values to values,
which is what lets induction, `simp`, and the Mathlib lemma library reach the generated code at
all.

The stance is to refuse rather than to miscompile where refusal is possible, and to state the
gap where it is not. Aliasing between two names is a stated limit, recorded under
[known gaps](REL/known-gaps/). For class instances, where aliasing is most often load-bearing in
trees and linked lists, [heap mode](REL/implementation/heap-mode/) opts into reference semantics,
at the cost of the provability that value semantics buys.

Differential testing is what keeps the gap honest. `pastalean run` executes the generated Lean,
and the harness under `cp_harness/` compares it against CPython on the same input, so a program
whose behaviour depends on aliasing shows up as a divergence rather than as a silent wrong
answer.
