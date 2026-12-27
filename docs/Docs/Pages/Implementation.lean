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

namespace Docs.Pages.Implementation

#doc (Manual) "How PastaLean is implemented" =>
%%%
tag := "implementation"
%%%

PastaLean is a transpiler from ordinary Python source to Lean 4 code that elaborates against a
hand-written runtime modelling Python's semantics.

It targets a practical class of programs in data analysis, artificial intelligence, and
competitive programming: algorithms over integers, strings, lists, dictionaries, loops,
comprehensions, functions, and exceptions. It accepts a Python file and produces Lean 4
declarations that can be compiled, executed, and proved correct.

# Names in the generated Lean

Before we go into detailed implementation details, we should know the different in the names that are generated in Lean for various Python identifiers.

Python identifiers carry over unchanged, so generated Lean contains names a reader of the
original source will recognise. Every name the translation introduces contains an apostrophe,
which a Python identifier cannot, so a generated name never shadows a user variable.

- `p'_ret_1`, `p'_pair`, `p'_row` — a binding invented for a value with no Python name: a
  `return` value, the pieces of a tuple unpacking, a comprehension's loop target. The trailing
  index is a collision counter, added only when the stem is already in scope.
- `x'v1`, `x'v2` — later versions of a variable reassigned at a different type. Note that
  reassignment at the same type is left alone, so a counter stays one binding.
- `average'rn`, `C'rn.m` — the runnable twin of a definition, alongside the provable one.
- `f_spec`, `f_correct` — the obligation generated from a function's contracts: `f_spec` for
  the Hoare triple and `f_correct` for the readable statement derived from it.

To understand the pipeline and overview of the implementation, read the pages below in order. In case you want to know the translation of a particular Python construct, see the [Translation Overview](REL/translation-overview/) page.
