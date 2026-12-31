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

namespace Docs.Pages.Implementation.Pyapi

#doc (Manual) "The runtime (PyAPI)" =>
%%%
tag := "implementation-pyapi"
%%%

The runtime: Lean implementations of what Python operations actually do. Generated code basically calls these functions and methods. These are all handwritten in order to model the standard library and the runtime behavior of Python. Per-declaration signatures and docstrings are in the generated API reference.

# What belongs here

The runtime and code generator have separate jobs. The runtime implements Python behaviour;
PyGens decides which Lean syntax to generate. For example, `str.removeprefix` is implemented
in `Strings.lean` and registered in the method-dispatch table. It does not add a new case to
the generator. This keeps generated code small and makes runtime behaviour easier to read,
test, and prove about.

Protocols that produce different element types use an `outParam`. For example,
{lean}`PastaLean.PyIterable` is `PyIterable (α : Type) (β : outParam Type)`. Once the container
type is known, Lean can determine the element type and resolve operations such as `BEq`,
`Hashable`, and arithmetic.

A Python runtime error in pure runtime code is {name}`PastaLean.pyPanic`, carrying the Python
message, rather than Lean's `panic!`. Logically the two are the same `default` value, so a proof
is unaffected. The difference is that {name}`PastaLean.pyPanic` records the error kind in
`pyErrorLog`, which is how `pastalean refute` distinguishes an input on which the program raises
`IndexError` from one on which it returns a wrong answer.

# Top level

* [`Arrays`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Arrays.lean) — Array-backed sequences for the runnable (`'rn`) twin
* [`BuiltinRegistry`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/BuiltinRegistry.lean) — Registry for Python builtins that lower to ordinary Lean runtime names
* [`Builtins`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Builtins.lean) — The builtin modules below, gathered into one import
* [`Closures`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Closures.lean) — Stateful closures, lowered to an `IO.Ref` cell, with the pure state transformer that `IO` lowering implements
* [`CommonProtocols`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols.lean) — Intentionally extensible runtime protocols shared by several Lean datatypes
* [`Core`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Core.lean) — Shared runtime types, `PyException` and the `PyExcept` monad, and the instances that see through `Id`
* [`Dicts`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Dicts.lean) — Python's `dict` over `Std.HashMap`: construction from pairs, and the methods that rebuild it
* [`ExtRat`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/ExtRat.lean) — Extended rationals, a provable `inf` that lowers with no runtime refactor
* [`FloatInterval`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/FloatInterval.lean) — Enclosures of IEEE-754 double results
* [`FloatOps`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/FloatOps.lean) — Python's float operations, bit for bit
* [`Heap`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Heap.lean) — The heap-mode runtime below, gathered into one import
* [`Input`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Input.lean) — `input()`, which reads one line and raises `EOFError` at end of input
* [`Linters`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Linters.lean) — Marker linters
* [`Lists`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Lists.lean) — Python's `list` methods over Lean's `List`, each returning a rebuilt list
* [`Operators`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Operators.lean) — The operator classes behind `+ₚ`, `-ₚ`, `*ₚ`, `/ₚ`, `%ₚ` and `^ₚ`, with an instance per operand pair
* [`PyAny`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/PyAny.lean) — `PyAny`, the dynamic-value fallback
* [`PyAnyProof`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/PyAnyProof.lean) — `pyany_cases`, which splits a `PyAny` goal into one goal per relevant runtime type
* [`PyPanic`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/PyPanic.lean) — `pyPanic`, a Python runtime error that records its kind in the per-thread error log
* [`PyPrint`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/PyPrint.lean) — `print`, and the `PyPrintable` class carrying Python's `str` and `repr` of a value
* [`Refinement`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Refinement.lean) — Proof-carrying container access
* [`RunPure`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/RunPure.lean) — Running a raising computation for its value
* [`Sets`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Sets.lean) — Python-style sets
* [`Strings`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Strings.lean) — Python's `str` methods, with Python's own whitespace set and index conventions
* [`TasteIngr`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/TasteIngr.lean) — The `@[taste_ingr]` attribute: `taste?`'s simp set, and best-effort registration with `grind`
* [`Types`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Types.lean) — `type()` and `isinstance()`, runtime type introspection

# Builtins

* [`Casting`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Builtins/Casting.lean) — `int()`, `str()`, `float()` and `list()`, one coercion class each
* [`Character`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Builtins/Character.lean) — This is for python's `chr()` builtin, which returns a string representing a character whose Unicode code point is the integer passed
* [`Eval`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Builtins/Eval.lean) — `eval()`, a runtime arithmetic-expression evaluator
* [`FloatRepr`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Builtins/FloatRepr.lean) — Python-style `repr` for `Float`
* [`Functional`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Builtins/Functional.lean) — `map`, `filter`, `zip`, `enumerate`, `sum`, `min` and `max`, returning lists rather than lazy iterators
* [`Math`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Builtins/Math.lean) — Python's builtin `pow`

# CommonProtocols

* [`AnyFunc`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/AnyFunc.lean) — `any()` and `all()` over any iterable of truthy values
* [`Bool`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Bool.lean) — `PyBool`, the per-type truth value that `any` and `all` test
* [`Clear`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Clear.lean) — `clear()`, returning an empty container of the same type
* [`Count`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Count.lean) — `count()`, the number of occurrences of an element
* [`Find`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Find.lean) — `find()`, the index of the first occurrence at or after a start, or `-1`
* [`GetItem`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/GetItem.lean) — `container[index]`, with the index and value types as `outParam`s
* [`Index`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Index.lean) — `index()`, the index of the first occurrence at or after a start
* [`IsNone`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/IsNone.lean) — `x is None`, dispatching on the operand's type so the test is meaningful on every value
* [`Iterable`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Iterable.lean) — `pyIter`, which normalises any iterable runtime value to a `List`
* [`Length`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Length.lean) — `len(x)`, one instance per container type
* [`Mapping`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Mapping.lean) — `items()`, `keys()` and `values()`
* [`Membership`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Membership.lean) — `value in container`, including the substring test Python spells the same way
* [`Pop`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Pop.lean) — `pop()`, returning the removed value together with the rebuilt container
* [`Remove`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Remove.lean) — `remove(x)`, dropping the first occurrence and returning the same container type
* [`Reversed`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Reversed.lean) — For python's `reversed()` builtin, which returns an iterator that yields the iterable of a sequence in reverse order
* [`SetItem`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/SetItem.lean) — `container[index] = value`, modelled as a pure rebuild that the caller reassigns
* [`Sorting`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Sorting.lean) — `sorted(...)`, whose result is a list whatever the container was
* [`Truthy`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Truthy.lean) — `bool(x)`, the implicit conversion in `if x:`, `while x:` and `not x`
* [`Update`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/CommonProtocols/Update.lean) — `update(other)`, which `dict` and `set` both spell the same way

# Heap

* [`Core`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Heap/Core.lean) — Heap runtime, core types
* [`Monad`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Heap/Monad.lean) — Heap runtime, monad composition
* [`Notation`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Heap/Notation.lean) — Heap runtime, pointer notation
* [`Ops`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Heap/Ops.lean) — Heap runtime, operations and runners
* [`Storable`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/Heap/Storable.lean) — Heap runtime, the `Storable` prism

# ProofMode

* [`IOStream`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/ProofMode/IOStream.lean) — The infinite, position-indexed input stream a program reads in proof mode
* [`Input`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/ProofMode/Input.lean) — `input()` in proof mode, consuming one string from the stream
* [`InputM`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/ProofMode/InputM.lean) — The state monad carrying the input stream, the accumulated output and the PRNG seed
* [`PyPrint`](https://github.com/siddhartha-gadgil/PastaLean/blob/master/PastaLean/PyAPI/ProofMode/PyPrint.lean) — `print()` in proof mode, appending to the output accumulator
