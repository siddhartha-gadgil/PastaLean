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

namespace Docs.Pages.Translations

#doc (Manual) "Python Translations to Lean" =>
%%%
tag := "translation-overview"
%%%

This section covers the syntax and semantics of Python that PastaLean translates, construct by construct. The groups
below take the language in order, from binding a name to defining a class and more.

Each page talks about:

- *What happens* states the rule the transpiler applies for a given Python construct.
- *Example* gives a small Python program and the Lean it becomes.
- *Why it is this way* gives the reason for the choice and what it costs.

We model behavior of Python constructs in Lean, and this is not particularly easy since Python is a dynamically typed object-oriented language, while Lean is a statically typed functional language. The translation is not always straightforward, and some Python constructs do not have a direct equivalent in Lean. Though we try to cover as much of Python as possible, with correctness in mind.

Some of the known gaps are listed on [Known gaps](REL/known-gaps/) or mentioned in the GitHub Issues, together with what PastaLean does with them today.

In case you find anything missing that is relevant and is missing, feel free to reach out to us so that we can improve the documentation and the transpiler.
