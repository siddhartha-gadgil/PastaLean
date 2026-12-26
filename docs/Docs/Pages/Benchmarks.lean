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

namespace Docs.Pages.Benchmarks

#doc (Manual) "Benchmarks" =>
%%%
tag := "benchmarks"
%%%

PastaLean is evaluated along two independent lines. One asks whether the translation of a real
Python program is correct: does the generated Lean type-check, and does it compute what CPython
computes. The other asks how good the type inference engine is on its own terms, against the
Python type inference tools and type checkers people actually use.

The two are reported separately because they answer different questions and are produced by
different harnesses.

# What the translation numbers mean

*Elaborated* means the Lean generated from a solution type-checks. Lean's elaborator is
the oracle here: there are no golden files to compare against, and a translation that does not
elaborate is a translation that failed, whatever it looks like.

*Tests passed* means the runnable twin gave CPython's answer on a test case of that
problem. The denominator counts the test cases of the solutions that elaborated, so the two
columns measure different things. Elaboration measures coverage of Python's surface syntax and
semantics; tests passed measures whether the runtime models that surface faithfully. A high
elaboration rate with a low pass rate would mean the transpiler accepts programs and silently
mistranslates them, which is the worse failure of the two.

# Competitive programming datasets

On HumanEval+, 151 of 164 solutions elaborated, that is 92.1 per cent, and all 7,007 tests
passed.

On LeetCode, 2,391 of 2,589 solutions elaborated, that is 92.4 per cent, and 208,736 of 215,126
tests passed, that is 97.0 per cent.

On LiveCodeBench, 469 of 476 solutions elaborated, that is 98.5 per cent, and all 10,213 tests
passed.

The HumanEval+ figures come from `PastaBench/pastaeval.py humaneval`, which writes
`PastaBench/pastaeval_report.json` and the per-problem Lean under `PastaBench/_eval_out/`. That
report is committed, so the HumanEval+ row can be checked against the repository as it stands:
it records a per-problem status and a passed/total pair for each of the 164 problems.

The LeetCode and LiveCodeBench figures come from the same script's `cp` subcommand, with
`--source leetcode` and `--source livecodebench`, which forwards to the correctness harness
described below. Those two datasets are fetched on demand into `cp_harness/dataset_leetcode/`
and `cp_harness/dataset_livecodebench/`, and the harness writes its summaries there. Neither the
datasets nor the summaries are committed, so from a clean checkout those two rows have to be
regenerated rather than inspected. `REPRODUCE.md` gives the commands.

# How the correctness harness works

The harness is `cp_harness/cpasta_eval.py`. `CPastaEval` is its driver class: it fetches
problems, converts them, evaluates them, and plots the result. It has no default data source,
and each dataset enters through its own `fetch_` adapter, for `codecontests`, `leetcode` and
`livecodebench`. Around that class sit the module-level pieces the driver calls: the extraction
machinery that pulls a LeetCode `Solution` method out as a free function together with the
helpers it depends on, the test-harness generator that infers the Lean argument types of that
function and emits a `.lean` harness over its cases, and `WarmLeanEval`, a persistent
`lake exe palc eval` process that boots Mathlib once and then evaluates harness files in it,
rebooting on a timeout so one non-terminating problem costs a reboot rather than the run.

Each problem is stored under one of two test models, recorded in a `kind` file beside it, and
conversion and evaluation dispatch on that marker alone, so datasets of both kinds can share a
directory. A `stdio` problem is a solution that reads standard input and prints standard output,
with test cases as paired `.in` and `.out` files; it is wrapped in a `__main__` guard,
translated, run under `lake env lean --run` with the input fed to it, and its standard output
compared. A `function` problem is a callable, such as a LeetCode `Solution` method extracted as
a free function, with test cases in a JSON file; the bare function is translated and the
runnable twin called on the arguments, and the returned value compared.

Conversion runs inside a single `with CPastaEval(...)` block, which holds one warm
`pastalean.Session` open for the whole run. Mathlib is imported once instead of once per
solution, which is what makes a corpus of several thousand solutions tractable at all. Each
solution gets a status of `ok`, `convert_fail` or `compile_fail` written beside its generated
Lean, together with the failure log.

Three JSON files per dataset carry the results. `convert_summary.json` holds the conversion
coverage with a frequency histogram of failure reasons, which is how the unsupported constructs
are prioritised. `eval_report.json` holds the pass rates for CPython and for Lean, which should
agree. `eval_divergences.json` records the cases where the compiling Lean disagreed with
CPython; its `lean_wrong_python_right` bucket is the one that names runtime and API bugs.

Evaluation is a correctness instrument rather than a speed measurement. Every
`lake env lean --run` invocation reloads Mathlib, which costs several seconds, so a full
evaluation is dominated by that and says nothing about how fast the generated programs are.

# TypeInfer against other inference tools

TypeEvalPy's autogen set is 5,453 Python snippets carrying 77,268 ground-truth type facts,
scored by exact match. TypeInfer matched 72.7 per cent of them. HeaderGen matched 65.7 per cent,
Jedi 37.0 per cent, Scalpel 20.2 per cent and Type4Py 7.0 per cent. TypeInfer leads on return
types and on parameter types, which are the two a transpiler needs, since a Lean declaration
cannot be emitted without them.

TypyBench is a repository-level benchmark: fifty real projects with their annotations stripped,
scored by TypeSim, a similarity measure between the predicted type and the annotation the
project's authors wrote, which gives partial credit where exact match would give none. TypeInfer
scored 0.284. pyrefly scored 0.243, pyre 0.239, pytype 0.158 and hityper 0.105.

# TypeInfer as a type checker

A checker is judged by its catch rate and its false-positive rate together, because either alone
is easy to win. A tool that reports an error on everything catches every seeded error; a tool
that reports nothing never produces a false positive.

The corpus is 195 mechanically seeded type errors, produced by flipping annotations in programs
believed to be correct. A seeded error counts as caught when the mutated file draws a diagnostic
that its untouched original does not. The false-positive rate is the rate of diagnostics on
those untouched originals, which are candidate false positives since the originals are correct.
Time over the corpus is reported alongside both.

TypeInfer caught 95.9 per cent, reported errors on 0.0 per cent of the originals, and took 0.56
seconds. pyright caught 95.4 per cent with 5.5 per cent on the originals in 2.23 seconds. zuban
caught 95.4 per cent with 11.0 per cent in 0.13 seconds. pyrefly caught 94.9 per cent with 6.8
per cent in 0.28 seconds. ty caught 94.9 per cent with 4.1 per cent in 0.07 seconds. mypy caught
92.8 per cent with 19.2 per cent in 0.96 seconds.

Two of those are faster than TypeInfer and none catches more, but the column that separates them
is the middle one. A diagnostic on a program that was correct before it was touched is work
handed to the reader for nothing.

These figures come from `PastaBench/typecheck_bench/`: `mutate.py` produces the seeded corpus
from `example_scripts`, and `bench_checkers.py` runs every checker over it and records the
per-mutant catch set, so a regression names the files it lost rather than moving a percentage.

# Where everything is produced

The harnesses are `PastaBench/pastaeval.py` and `cp_harness/cpasta_eval.py` for the translation
numbers, `PastaBench/typeinfer_bench/` and `PastaBench/typybench_bench/` for the inference
numbers, and `PastaBench/typecheck_bench/` for the checking numbers. `REPRODUCE.md` maps each
published table and figure to the command that regenerates it and the file that command writes.

Separately from all of this, `lake test` runs PALC over `example_scripts/`, translating and
compile-checking the programs in a single warm pass. The value-semantics sweep leaves out the
directories listed as `skipDirs` in `PALC/PastaCheck.lean`. `terms/` holds single expressions,
which need `--target term` rather than a whole-program translation, and `imports/` is a
cross-file test whose imported module must be elaborated first. `heap/` holds
reference-semantics examples that exceed what value semantics supports, and a full run checks it
in a second sweep with `--heap`. PALC is the regression gate rather than a benchmark: it reports
no percentage, and any file that is not `OK` fails the build.
