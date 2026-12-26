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

namespace Docs.Pages.Language.Oop.Decorators

#doc (Manual) "Decorators" =>
%%%
tag := "oop-decorators"
%%%

A decorated function is emitted twice over: the undecorated body under a suffixed name, and the
decorated name bound to the decorator applied to it.

# Example

```python
def double_result(inner):
    def wrapper(value: int) -> int:
        return 2 * inner(value)
    return wrapper


@double_result
def square(value: int) -> int:
    return value * value


print(square(3))
```

```lean
def _double_result'wrapper := fun (value : Int) ↦ fun (inner : Int → Int) ↦ (2 : Int) *ₚ inner value

attribute [simp, taste_ingr] _double_result'wrapper

def double_result := fun (inner : Int → Int) ↦ fun (value : Int) ↦ _double_result'wrapper value inner

attribute [simp, taste_ingr] double_result

def square'undecorated := fun (value : Int) ↦ value *ₚ value

attribute [simp, taste_ingr] square'undecorated

def square :=
  double_result square'undecorated
```

The runnable twin mirrors this exactly, with `'rn` appended throughout: `square'rn` is
`double_result'rn square'undecorated'rn`.

# What happens

In Python, `@decorate` above a `def f` means `f = decorate(f)`. The translation takes that
reading literally. The body of the function is emitted as a definition named with the suffix
`'undecorated`, and the visible name is bound to the decorator applied to that definition.
Nothing about the decorator is special-cased; it is an ordinary function value being applied to
an ordinary function value. The split happens in `funcDefSyntax` in
`PastaLean/PyGens/UseCases/FuncDef.lean`, which rewrites the IR node to the suffixed name with an
empty `decorator_list`, re-enters the ordinary function path on it, and then emits the binding.

A user-written decorator is almost always a closure: it takes the function and returns a wrapper
that calls it. That wrapper is handled by lambda lifting, as described under
[closures](REL/language/functions/closures/). It becomes a sibling definition whose captured
variable — the function being decorated — is an extra parameter, and the decorator becomes a
function that partially applies the sibling.

Types flow through the application. `TypeInfer` unifies the decorator's parameter with the
function it is applied to, so `inner` acquires the type `Int → Int` from `square` without an
annotation in the Python. If several decorators are stacked, they are applied bottom-up, the one
nearest the `def` first, matching Python: `@a @b def f` is `a(b(f))`.

Note that a decorator whose wrapper captures a variable other than the decorated function, and a
decorator that recurses into itself, both depend on closure values that the lifting does not yet
produce. Non-recursive wrappers over top-level functions are the supported case.

## The transparent set

A transparent decorator does not change the value of the function, so the function is emitted
unchanged and the name is bound to it directly. `isTransparent` in
`PastaLean/PyGens/Transform/Decorators.lean` holds the fixed core: the method-binding markers
`@staticmethod`, `@classmethod` and `@property`, and the typing markers `@abstractmethod`,
`@final` and `@override`. A modelled library adds its own through
`Libraries.libraryTransparentDecorator?`, which is where `functools`' `@cache`, `@lru_cache` and
`@wraps` come from (`Libraries/functools/Mapping.lean`).

Matching is on the last dotted segment of the decorator's name, so `@cache`, `@functools.cache` and
`@ft.cache` are all the same decorator, and a call form such as `@lru_cache(maxsize=None)` is
matched by its callee. `@cache` and `@lru_cache` leave the value of the function unchanged and
change its cost, so the runnable twin memoises while the provable twin does not; see
[memoisation](REL/language/functions/memoisation/).

## Method-binding markers

`@property` leaves the method a function of `self`, which is already what Python's attribute access
reads: `b.area` elaborates through Lean's dot notation to `Box.area b`, so the Python access needs
no parentheses added or removed. `@staticmethod` drops the `self` binder, so a static method of no
arguments becomes a constant and `Box.unit()` emits `Box.unit`.

```lean
structure Box where
  side : Int
  deriving Inhabited, Repr, BEq

def Box.new : Int → Box := fun (side : Int) ↦ ({ side := side } : Box)

def Box.area := fun (self : Box) ↦ self.side *ₚ self.side

def Box.unit :=
  (1 : Int)

def box_total := fun (b : Box) ↦ b.area +ₚ Box.unit
```

## Everything else

Every decorator outside the transparent set is applied, whether or not PastaLean knows what it
means. An unrecognised `@retry` still produces `def f := retry f'undecorated`, and since nothing
defines `retry`, the generated Lean fails to elaborate on an unknown identifier. The alternative,
dropping the decorator, would run the function undecorated and give a wrong answer with no
warning, so the error is deliberate.

# Why it is this way

Keeping the undecorated body as a named definition rather than inlining it at the application
site serves the proof layer. Each piece is separately statable: a theorem can be proved about
`square'undecorated` on its own, a theorem can be proved about `double_result` on its own, and
the behaviour of `square` follows by unfolding the application. Inlining would collapse the two
into one opaque term and discard the structure the Python made explicit.

Declining to give decorators their own lowering is the reason they work at all. Python's
decorator syntax is sugar for function application, and a translation that treated it as
something else would reproduce, in a second mechanism, everything already done for closures:
capture analysis, lifting, partial application, type unification. Reading `@d` as `d(f)` means a
decorator of any shape — returning a closure, returning a different function entirely, built
from another decorator — is already covered.

Transparent decorators are listed rather than inferred because transparency is a semantic
property. Nothing in the shape of `@cache` says it preserves the function's value; that is
knowledge about `functools`, recorded as such, which is why the list is split between a fixed
core and a per-library extension point. Extending the set means supplying a Lean definition for
the decorator and registering it, not changing the code generator.
