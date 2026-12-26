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

namespace Docs.Pages.Language.Effects.Exceptions

#doc (Manual) "Exceptions" =>
%%%
tag := "effects-exceptions"
%%%

A `raise` becomes a `throw` in an exception monad, and the monad is written into the return type
of the raising function and of every function that calls it.

# Example

```python
def parse_age(text: str) -> int:
    if not text.isdigit():
        raise ValueError("age must be numeric")
    return int(text)


def age_or_default(text: str) -> int:
    try:
        return parse_age(text)
    except ValueError:
        return 0
```

```lean
def parse_age : String → PastaLean.ProofMode.PyProofM Int := fun (text : String) ↦ do
  if h_1 : ¬PastaLean.pyTruthy (PastaLean.pyIsDecimal text) = true then
    throw (PastaLean.PyException.Raise "ValueError" (ToString.toString "age must be numeric"))
  let p'_ret_1 := PastaLean.pyInt text
  return p'_ret_1

def age_or_default : String → PastaLean.ProofMode.PyProofM Int := fun (text : String) ↦ do
  try
    let p'_ret_1 := (← parse_age text)
    return p'_ret_1
  catch caught =>
    if PastaLean.pyExcIsA caught "ValueError" then
      return (0 : Int)
    else
      throw caught
```

Both parameters are annotated and both return types resolve, so the monad lands in the
declaration's signature as the codomain of an arrow type. `age_or_default` handles every exception
its callee can raise, yet it is still in the monad, because the call to `parse_age` is bound with
`←` inside the `try`. The runnable twins `parse_age'rn` and `age_or_default'rn` carry
`PastaLean.PyExcept Int` in the same position.

# What happens

A Python exception is modelled by {lean}`PastaLean.PyException`, a record of two strings: the
kind (`"ValueError"`) and the message. A `raise` statement lowers to
`throw (PastaLean.PyException.Raise kind msg)`, where `Raise` is a smart constructor over that
record rather than a case of it; the record has only `mk`, and `Raise` exists so that generated
Lean never has to name it. The message field is filled from the payload the `raise` carries:
`raise ValueError("bad")` gives `toString "bad"`, a bare `raise ValueError` gives `""`, and a
`raise` with no exception at all gives `PyException.Raise "Exception" "Python raise"`. The lowering
lives in `exceptionValueTerm` in `PastaLean/PyGens/UseCases/Exceptions.lean`. An exception named
through an attribute keeps the attribute as its kind, with one rename: `re.error` becomes
`"PatternError"`, the name Python itself now uses for it.

A function whose body can throw cannot stay a plain term, because a Lean function of type
`String → Int` must return an `Int` for every argument. The code generator therefore writes a
monad into the function. The provable twin gets `PastaLean.ProofMode.PyProofM Int`, which is
`ExceptT PyException (StateM IOState)`: still a pure value, so it can be reasoned about, but with
a throwing path. The runnable twin, named with the `'rn` suffix, gets `PastaLean.PyExcept Int`,
which is `ExceptT PyException IO`. A `try` that does no IO, in exact numeric mode with proof mode
off, gets {lean}`PastaLean.PyExceptId` instead, which is `ExceptT PyException Id`.

A `try` block becomes Lean's `try ... catch caught => ...`. The handler is a test,
`PastaLean.pyExcIsA caught "ValueError"`, followed by `throw caught` when no clause matches, which
is what Python does when a handler declines an exception. `except (KeyError, TypeError)` becomes
the disjunction of one test per member of the tuple, and `except Exception` becomes the literal
`true`, which leaves the trailing rethrow in a branch that is never taken. A `finally` block
becomes Lean's `finally`.

## The exception hierarchy

{name}`PastaLean.pyExcIsA` is {name}`PastaLean.pyKindIsA` on the caught exception's kind string.
That walks the parent chain given by {name}`PastaLean.pyExcParent`, a table of Python's builtin
hierarchy: `IndexError` and `KeyError` under `LookupError`, `ZeroDivisionError` and
`OverflowError` under `ArithmeticError`, `JSONDecodeError` and `PatternError` under `ValueError`,
and so on up to `BaseException`. So `except LookupError` catches a `KeyError` and
`except ValueError` catches a `json.JSONDecodeError`.

The walk is bounded at eight steps, which covers the whole table. A kind the table does not know,
including the name of a user-defined exception class, has no parent, and the walk then answers
`true` for `Exception` and `BaseException` and `false` for anything else: an unknown kind behaves
as a direct subclass of `Exception`.

## Variables assigned inside a try

A `try` in statement position is spliced straight into the enclosing `do` block, and the names it
assigns are hoisted ahead of it. The `try_assigned_names` field on the IR node lists the names
assigned anywhere in the body, the handlers or the `finally` clause and read after the block; the
generator emits one `let mut name : τ := default` per name before the `try`.

```python
def lookup(table: dict[str, int], key: str) -> int:
    try:
        found = table[key]
    except (KeyError, TypeError):
        found = -1
    return found
```

```lean
def lookup : Std.HashMap String Int → String → PastaLean.ProofMode.PyProofM Int :=
  fun (table : Std.HashMap String Int) ↦ fun (key : String) ↦ do
  let mut found : Int := default
  try
    found := table⦋key⦌
  catch caught =>
    if PastaLean.pyExcIsA caught "KeyError" || PastaLean.pyExcIsA caught "TypeError" then
      found := -(1 : Int)
    else
      throw caught
  return found
```

The hoist is what keeps `found` one mutable variable across the two branches. Splicing the body
into a nested `do` would make an outer `let mut` read-only, since Lean forbids mutating an
enclosing block's variable from inside a nested one, so the body statements go directly into the
`try`. A `try` that returns a value takes the other path and becomes an inner term ascribed
`PyProofM _`, with the result type left for Lean to infer: a `try` returning an integer and an
`except` returning a string box to [PyAny](REL/language/types/pyany/), while a pair of agreeing
branches keeps its concrete type.

## Errors from below the monad

A bare `except:` in Python catches the `EOFError` that `input()` raises at end of input. On the
runnable twin that error arrives as an `IO.Error` underneath the `ExceptT` layer, where a
`try ... catch` over `PyExcept` cannot see it, since that catch is typed to `PyException`. The
generator therefore wraps each `(← e)` await inside a run-mode `try` body with
{name}`PastaLean.PyExcept.captureIOErrors`, which converts an `IO.Error` into
`PyException.Raise "Exception" (toString e)` and leaves an already-raised `PyException` alone. The
wrapping is per await rather than around the whole body, so a hoisted `let mut` stays mutable.

The provable twin needs no wrapper. `pyInputProof` reads from the state's stream, and the lift
from `InputM` to `PyProofM` already turns the stream's `EndOfFile` into the `PyException`
`EOFError: EOF when reading a line`.

## Errors Python raises implicitly

An out-of-range subscript lowers to the pure term `items⦋2⦌`, and the list instance of `PyGetItem`
answers an out-of-range index with `PastaLean.pyPanic "IndexError: list index out of range"`. That
is logically `default`, as a Lean `panic!` is, but it also records the kind in `pyErrorLog`, so
`pastalean refute` can tell which error a run hit. Writing
`try: return items[2] / except IndexError:` therefore produces the exception monad and the
`pyExcIsA` test, while the subscript inside it never throws, leaving the handler unreachable.

# Why it is this way

Lean functions are total. An operation that sometimes fails must return a value on every input or
say so in its type. Writing the monad into the result type puts the fact where callers see it: a
caller that forgets to bind a throwing function gets a type error.

The monad is an exception monad over state rather than over `IO` because provability lives at
the pure end. A validation routine that raises `ValueError` on bad input does no input or
output, and dragging it into `IO` would make its result opaque and so unprovable, in exchange
for nothing.

The implicit errors stay with `pyPanic` for the same reason, from the other direction. Every
subscript, every dictionary lookup and every division could in principle raise, and routing them
through the exception monad would push almost every function in a program up the ladder. Keeping
them as total functions that return `default` on the failing input preserves both their purity
and their ordinary algebraic laws, and the kind recorded in `pyErrorLog` keeps the information
that a counterexample search needs. The cost is a real gap: on an input where Python raises
`IndexError`, the Lean twin returns a value, so a theorem proved about the Lean says nothing about
what the Python program does there. [`pastalean refute`](REL/refute/) reports such an input as a
`PARTIALITY_GAP`.
