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

namespace Docs.Pages.Typeinfer.TypeChecking

#doc (Manual) "Type checking" =>
%%%
tag := "typeinfer-type-checking"
%%%

`pastalean typeinfer --check` asks the opposite question from inference: not "what type is
this?" but "is what the program says about this slot consistent with what it does to it?"

# Evidence and requirements

Evidence combines with `join` and requirements with `meet`, the duality the Theory page sets
out, and checking is the `meet` direction: the type that satisfies every use of a slot. It works
in `Req` rather than `PyType`, because requirements need a point for "nothing required yet"
distinct from "these requirements cannot all be met", and the second of those is the error it
reports.

Checking runs inference twice over the file, once on the source as written and once with the
annotations stripped, so the declared type and the inferred type are two independent answers
that can be compared.

# What it reports

Every slot a program names is judged: a parameter against the uses its body makes of it, a
return against the body re-inferred with return types removed, an annotated local or declared
class field against the value written to it, and every call argument — to a function, a
constructor or a method — against the parameter it is passed to. Ordinary unannotated locals are
judged too, so a conflict is reported wherever a variable is bound rather than only when it
arrived as an argument.

An error is printed Lean-first, since the Lean type is the one the transpiler would have had to
emit, with the Python type beside it.

```text
shout.py:1:11: error: type mismatch
  shout.name
has type
  String  -- python: str
but is expected to have type
  Int     -- python: int
```

Alongside the inference-derived evidence there is an *exact* layer, the facts about Python's
builtin types that hold for every value of a type rather than heuristically. An operand whose
other side has a known type, as in `s + 1` with `s: str`; an attribute the declared type does
not have, as in `n.pop()` with `n: int`; a subscript a builtin cannot take; a builtin whose
argument type is fixed, such as `ord` or `range`. What counts as known here is deliberately
narrow: a literal, a parameter whose concrete annotation is never rebound or narrowed, a local
bound exactly once, a declared return, a declared field, and builtins with a fixed result type.
Anything else is unknown, and unknown never accuses.

Python's arithmetic is the reason the two channels stay apart. `x + 1` does not require `int`,
because a `float` satisfies it too, so numeric evidence keeps widening through `join` and is
never routed through `meet`. `# type: ignore` and `@no_type_check` are honoured.

# Against the other checkers

The benchmark is a seeded-error one: 195 mechanical annotation flips over the 73 annotated
programs in `example_scripts/`, where a mutant counts as caught when it draws a diagnostic at a
`(line, rule)` its original does not.

```figure
typecheck.svg | Type checking on 195 seeded errors, by checker: errors caught, false reports on the unmodified originals, and wall-clock time
caption: TypeInfer catches the most seeded errors and is the only checker that reports nothing on the unmodified originals.
```

```text
checker            caught          on originals     time
TypeInfer          187/195 95.9%     0/73   0.0%    0.56 s
pyright 1.1.414    186/195 95.4%     4/73   5.5%    2.23 s
zuban 0.10.1       186/195 95.4%     8/73  11.0%    0.13 s
pyrefly 0.64.1     185/195 94.9%     5/73   6.8%    0.28 s
ty 0.0.90          185/195 94.9%     3/73   4.1%    0.07 s
mypy 2.4.0         181/195 92.8%    14/73  19.2%    0.96 s
```

The table wants qualifying. "Errors on originals" is not a false-positive rate; most of it is
checker strictness about things the originals do legitimately. And those originals are the
corpus TypeInfer's own filters were written against, so its zero has home advantage.

Precision is measured elsewhere, on the `mypy_primer` project list, where a project is included
only if it already type-checks in its own continuous integration. Every diagnostic emitted there
is therefore a candidate false positive. Over more than 160 projects and 69,857 files the
checker emits 245 diagnostics, about one per 285 files. The harnesses are under
`PastaBench/typecheck_bench/`.

# Certificates, and why they are the point

A boolean verdict asks you to trust the whole engine. Instead, the same pass that produces the
verdict produces a record: for every slot judged, the evidence weighed and the conclusion
reached. The asymmetry is what makes this worth doing. *Producing* a certificate needs the
inference engine; *checking* one needs none of it, because each judgment is a total function of
a slot's recorded evidence. `Certificate/Check.lean` imports nothing from the solver, so the
trusted base for "this module has no type error" is the requirement algebra plus a few hundred
lines of validator.

What an accepted certificate means is proved once, in `Theorem/Certificate.lean`. Wherever the
certificate says a slot's uses narrow to a type `t`, every runtime value of type `t` satisfies
every one of those uses. And every error it reports between two scalar types is a real error: no
runtime value inhabits both. That is a value-level impossibility, not a disagreement between
checkers.

What acceptance does not mean is worth stating as plainly. The evidence is taken as recorded, so
a body-use requirement cannot be traced back to the expression it was read from. The soundness
statement is over a small model of Python values rather than Python. And none of it verifies the
inference algorithm itself.

The command line separates the two claims a certificate supports. `--emit-proof` writes the Lean
half alone, and compiling it establishes the certificate-internal claim: the judgments recorded
are consistent with the requirement algebra. Which program the certificate is about is a
separate question, and `--verify-cert` is what answers it, re-checking each certificate against
the source file it names while running no inference at all, so a rejection is a statement about
the certificate rather than about the Python.

The design is still moving. Checking a Python file in isolation is the shallow half of the idea;
the half that matters for a transpiler is carrying certificates through the whole translation,
so that the emitted Lean is validated against the Python it came from rather than merely being
well-typed.
