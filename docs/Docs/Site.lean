-- The book: every page of the site, in the order the sidebar shows it.
-- A module's path under `Docs.Pages` IS its site slug, kebab-cased
-- (`Docs.Pages.Language.Data.Lists` renders at `language/data/lists`), so adding a page
-- means writing `docs/Docs/Pages/<Path>.lean`, importing it here and including it in its
-- group. `{include n}` is the header level: group pages are 2, language pages 3.
import VersoManual
import Docs.Pages.Home
import Docs.Pages.Installation
import Docs.Pages.Translations
import Docs.Pages.Language.Operators
import Docs.Pages.GettingStarted
import Docs.Pages.Implementation
import Docs.Pages.Implementation.Pipeline
import Docs.Pages.Implementation.Twins
import Docs.Pages.Implementation.PythonFeatures
import Docs.Pages.Implementation.HeapMode
import Docs.Pages.Implementation.Pygens
import Docs.Pages.Implementation.Pyapi
import Docs.Pages.Language.Statements.Assignment
import Docs.Pages.Language.Statements.AugmentedAssignment
import Docs.Pages.Language.Statements.TupleUnpacking
import Docs.Pages.Language.Statements.Mutation
import Docs.Pages.Language.Statements.Scope
import Docs.Pages.Language.Statements.Del
import Docs.Pages.Language.ControlFlow.IfElse
import Docs.Pages.Language.ControlFlow.ConditionalExpressions
import Docs.Pages.Language.ControlFlow.WhileLoops
import Docs.Pages.Language.ControlFlow.ForLoops
import Docs.Pages.Language.ControlFlow.BreakContinueReturn
import Docs.Pages.Language.ControlFlow.ShortCircuit
import Docs.Pages.Language.ControlFlow.Match
import Docs.Pages.Language.Data.Numbers
import Docs.Pages.Language.Data.Strings
import Docs.Pages.Language.Data.Lists
import Docs.Pages.Language.Data.Tuples
import Docs.Pages.Language.Data.Dictionaries
import Docs.Pages.Language.Data.Sets
import Docs.Pages.Language.Data.Comprehensions
import Docs.Pages.Language.Data.Slicing
import Docs.Pages.Language.Data.SequenceBacking
import Docs.Pages.Language.Functions.Functions
import Docs.Pages.Language.Functions.DefaultArguments
import Docs.Pages.Language.Functions.MultipleReturnTypes
import Docs.Pages.Language.Functions.Closures
import Docs.Pages.Language.Functions.Memoisation
import Docs.Pages.Language.Functions.Lambdas
import Docs.Pages.Language.Functions.Generators
import Docs.Pages.Language.Types.DynamicTyping
import Docs.Pages.Language.Types.Optional
import Docs.Pages.Language.Types.Pyany
import Docs.Pages.Language.Types.AdHocPolymorphism
import Docs.Pages.Language.Types.TypeMutation
import Docs.Pages.Language.Types.ValueSemantics
import Docs.Pages.Language.Oop.Classes
import Docs.Pages.Language.Oop.Inheritance
import Docs.Pages.Language.Oop.Dunders
import Docs.Pages.Language.Oop.Decorators
import Docs.Pages.Language.Effects.Exceptions
import Docs.Pages.Language.Effects.Io
import Docs.Pages.Language.Effects.EffectLadder
import Docs.Pages.Language.Effects.Imports
import Docs.Pages.Typeinfer
import Docs.Pages.Typeinfer.Theory
import Docs.Pages.Typeinfer.TypeChecking
import Docs.Pages.Typeinfer.Theorems
import Docs.Pages.Proving
import Docs.Pages.Proving.Verifying
import Docs.Pages.Proving.Trust
import Docs.Pages.Proving.Failures
import Docs.Pages.Libraries
import Docs.Pages.Refute
import Docs.Pages.Cli
import Docs.Pages.Mcp
import Docs.Pages.Ffi
import Docs.Pages.Ffi.Pastaffi
import Docs.Pages.Ffi.Nerodia
import Docs.Pages.Benchmarks
import Docs.Pages.KnownGaps
import Docs.Pages.Contributing
import Docs.Pages.Blog
import Docs.Pages.Contact

-- Page order below reproduces the site navigation. The groups are:
--   Getting started | Python Translations to Lean | Statements and binding | Control flow | Data and containers | Functions | Types and dynamism | Effects and objects | TypeInfer | Proving Python | Lean to Python | Reference | Project
-- They are comments, not Verso parts: every page is `{include 1}` so Verso renders
-- one file per page. The site's own nav is built by docs/_src/build.py, not from here.

open Verso.Genre Manual

#doc (Manual) "PastaLean" =>

PastaLean translates ordinary Python into Lean 4 and proves the result correct.
Every function becomes two Lean definitions: a provable twin, a pure term a proof can
reduce, and a runnable twin that executes.


{include 1 Docs.Pages.Home}

{include 1 Docs.Pages.Installation}

{include 1 Docs.Pages.Translations}

{include 1 Docs.Pages.Language.Operators}

{include 1 Docs.Pages.GettingStarted}

{include 1 Docs.Pages.Implementation}

{include 1 Docs.Pages.Implementation.Pipeline}

{include 1 Docs.Pages.Implementation.Twins}

{include 1 Docs.Pages.Implementation.PythonFeatures}

{include 1 Docs.Pages.Implementation.HeapMode}

{include 1 Docs.Pages.Implementation.Pygens}

{include 1 Docs.Pages.Implementation.Pyapi}



{include 1 Docs.Pages.Language.Statements.Assignment}

{include 1 Docs.Pages.Language.Statements.AugmentedAssignment}

{include 1 Docs.Pages.Language.Statements.TupleUnpacking}

{include 1 Docs.Pages.Language.Statements.Mutation}

{include 1 Docs.Pages.Language.Statements.Scope}

{include 1 Docs.Pages.Language.Statements.Del}


{include 1 Docs.Pages.Language.ControlFlow.IfElse}

{include 1 Docs.Pages.Language.ControlFlow.ConditionalExpressions}

{include 1 Docs.Pages.Language.ControlFlow.WhileLoops}

{include 1 Docs.Pages.Language.ControlFlow.ForLoops}

{include 1 Docs.Pages.Language.ControlFlow.BreakContinueReturn}

{include 1 Docs.Pages.Language.ControlFlow.ShortCircuit}

{include 1 Docs.Pages.Language.ControlFlow.Match}


{include 1 Docs.Pages.Language.Data.Numbers}

{include 1 Docs.Pages.Language.Data.Strings}

{include 1 Docs.Pages.Language.Data.Lists}

{include 1 Docs.Pages.Language.Data.Tuples}

{include 1 Docs.Pages.Language.Data.Dictionaries}

{include 1 Docs.Pages.Language.Data.Sets}

{include 1 Docs.Pages.Language.Data.Comprehensions}

{include 1 Docs.Pages.Language.Data.Slicing}

{include 1 Docs.Pages.Language.Data.SequenceBacking}


{include 1 Docs.Pages.Language.Functions.Functions}

{include 1 Docs.Pages.Language.Functions.DefaultArguments}

{include 1 Docs.Pages.Language.Functions.MultipleReturnTypes}

{include 1 Docs.Pages.Language.Functions.Closures}


{include 1 Docs.Pages.Language.Functions.Memoisation}

{include 1 Docs.Pages.Language.Functions.Lambdas}

{include 1 Docs.Pages.Language.Functions.Generators}


{include 1 Docs.Pages.Language.Types.DynamicTyping}

{include 1 Docs.Pages.Language.Types.Optional}

{include 1 Docs.Pages.Language.Types.Pyany}

{include 1 Docs.Pages.Language.Types.AdHocPolymorphism}

{include 1 Docs.Pages.Language.Types.TypeMutation}

{include 1 Docs.Pages.Language.Types.ValueSemantics}


{include 1 Docs.Pages.Language.Oop.Classes}

{include 1 Docs.Pages.Language.Oop.Inheritance}

{include 1 Docs.Pages.Language.Oop.Dunders}

{include 1 Docs.Pages.Language.Oop.Decorators}

{include 1 Docs.Pages.Language.Effects.Exceptions}

{include 1 Docs.Pages.Language.Effects.Io}

{include 1 Docs.Pages.Language.Effects.EffectLadder}


{include 1 Docs.Pages.Language.Effects.Imports}


{include 1 Docs.Pages.Typeinfer}

{include 1 Docs.Pages.Typeinfer.Theory}

{include 1 Docs.Pages.Typeinfer.TypeChecking}

{include 1 Docs.Pages.Typeinfer.Theorems}


{include 1 Docs.Pages.Proving}

{include 1 Docs.Pages.Proving.Verifying}

{include 1 Docs.Pages.Proving.Trust}

{include 1 Docs.Pages.Proving.Failures}


{include 1 Docs.Pages.Ffi}

{include 1 Docs.Pages.Ffi.Pastaffi}

{include 1 Docs.Pages.Ffi.Nerodia}


{include 1 Docs.Pages.Libraries}

{include 1 Docs.Pages.Refute}

{include 1 Docs.Pages.Cli}

{include 1 Docs.Pages.Mcp}


{include 1 Docs.Pages.Benchmarks}

{include 1 Docs.Pages.KnownGaps}

{include 1 Docs.Pages.Contributing}

{include 1 Docs.Pages.Blog}

{include 1 Docs.Pages.Contact}

