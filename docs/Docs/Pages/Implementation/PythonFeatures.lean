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

namespace Docs.Pages.Implementation.PythonFeatures

#doc (Manual) "Python features we model" =>
%%%
tag := "implementation-python-features"
%%%

Python and Lean disagree about types, mutation, functions, effects and objects. This page names
each disagreement and the shape PastaLean settled on, and points at the reference page that works
it through with code.

# Types

A Python name carries no declared type, and a Lean binder carries one before its body is
elaborated. PastaLean closes the gap by inferring a type for every name a program binds, which is
what [Dynamic typing](REL/language/types/dynamic-typing/) sets out and
[TypeInfer](REL/typeinfer/) implements. Where no single type fits, as when a name holds an integer
on one line and a string on the next
([When a name changes type](REL/language/types/type-mutation/)), the value is boxed into
{lean}`PastaLean.PyAny`. Boxing keeps the translation total, and it costs the algebraic structure
that proof automation needs, so it is a last resort
([PyAny, the dynamic fallback](REL/language/types/pyany/)).

Python also spells several operations the same way: `+` for integers, strings and lists, `len` for
every container. Lean recovers the distinction from the operand types through typeclasses, so the
emitted text matches the Python and the binder types decide what it denotes
([One syntax, several semantics](REL/language/types/ad-hoc-polymorphism/)). Numeric widening
follows from the same mechanism, at the operator that mixes two types rather than from the
surrounding context ([Numbers and coercion](REL/language/data/numbers/)). `None` and `Optional[T]`
become Lean's `Option` ([None and Optional](REL/language/types/optional/)).

# Mutation and scope

Python containers are mutable objects, and Lean values are immutable. An in-place mutation becomes
a rebuild of the container followed by a rebinding of the name that held it
([Value semantics](REL/language/types/value-semantics/)). Python scopes names to the function, so
a name first assigned inside an `if`, a loop or a `try` is live after the block; the binding is
hoisted to a single `let mut` ahead of the block, and the inner assignments become reassignments
of it ([Scope](REL/language/statements/scope/)). Programs whose aliasing is essential rather than
incidental can be translated to reference cells instead
([Heap mode](REL/implementation/heap-mode/)).

# Functions

A Python `def` carries more than a Lean `def` does. Defaults map onto Lean's own optional
parameters ([Default arguments](REL/language/functions/default-arguments/)). Branches returning
different types force the result type to `PyAny`, and branches that agree keep the specific type
and stay provable ([Multiple return types](REL/language/functions/multiple-return-types/)). A
nested `def` is lifted to a top-level definition, since a `let`-bound function cannot recurse,
with its captured variables passed as parameters
([Nested functions and closures](REL/language/functions/closures/)). A function containing `yield`
is materialised to a list, so every consumer sees an ordinary sequence
([Generators and yield](REL/language/functions/generators/)). Decorators are applied by their
definition, `f = d(f)` ([Decorators](REL/language/oop/decorators/)), with `@cache` and
`@lru_cache` handled separately because they change a function's cost rather than its value
([Memoisation](REL/language/functions/memoisation/)).

# Effects

Python leaves effects implicit, and Lean tracks them in the type. `try`, `except` and `raise` are
lowered into the {lean}`PastaLean.PyExcept` monad
([Exceptions](REL/language/effects/exceptions/)), and `print` and `input` into `IO`, with an
action appearing in a pure position awaited inline rather than leaked as a raw `IO` value
([print and input](REL/language/effects/io/)). A function is emitted at the weakest effect its
body actually needs, which is the ladder from a pure `def` up to `IO`
([The effect ladder](REL/language/effects/effect-ladder/)).

# Objects

A class becomes a Lean `structure` whose fields come from the assignments to `self` in `__init__`,
with each method a function in the class namespace taking `self` first
([Classes and objects](REL/language/oop/classes/)). Dispatch is resolved statically rather than
through Python's method resolution order ([Inheritance](REL/language/oop/inheritance/)), and the
dunder methods become instances of the corresponding Lean classes, so `__add__` on a class makes
`+ₚ` work on its values ([Operators and dunder methods](REL/language/oop/dunders/)).

# The twins

Several of the choices above pull in two directions: the form that proves well is not the form
that runs well. A `List` has a free induction principle and a linear append; an `Array` has
neither. A memoised recursion runs in polynomial time and reasons like a state machine.

PastaLean settles these by emitting every function twice, as a provable definition and a runnable
one under the suffix `'rn`, and proving the two agree
([Provable and runnable twins](REL/implementation/twins/)). This is why Python's `/` appears as
division in `ℚ` in one twin and as float division in the other, and it is what
[List to prove, Array to run](REL/language/data/sequence-backing/) and
[Memoisation](REL/language/functions/memoisation/) are applications of. Note that there is deliberately no such
agreement between `Float` and `ℚ`: IEEE rounding makes that link an error enclosure rather than
an equation, which [Twins and trust](REL/proving/trust/) states precisely.
