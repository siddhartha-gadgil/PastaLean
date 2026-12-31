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

namespace Docs.Pages.Blog

#doc (Manual) "Blog and talks" =>
%%%
tag := "blog"
%%%

Read the PastaLean's blog and see slides from talks about it. They provide a narrative of the project, and a record of the design decisions behind it in a short form.

# The paper

[PastaLean on arXiv](https://arxiv.org/abs/2610.34205) is the paper: the design of the transpiler, the type inference engine, the verification path, and the evaluation whose numbers appear on the benchmarks page.

# Blog

The blogs of PastaLean include:

- Blog at Emergence AI: [PastaLean: Deterministic Transpilation from Python to Lean for Verification](https://www.emergence.ai/blog/pastalean-deterministic-transpilation-from-python-to-lean-for-verification)

- Personal Blog Post: [Link](https://anirudhg07.github.io/blogs/pastalean-proving-python-correct/)


# The talk

Slides presentation of PastaLean at:

- [Summer School: Lean for Programming](https://anirudhg07.github.io/presentations/pastalean/summerschool-july2026/), organized by IISc Bengaluru × Emergence AI. Presented in July 2026, at IISc Bengaluru

This is the latest version of the slides, which is being updated frequently as the project progresses.

- [Latest Slides](https://anirudhg07.github.io/presentations/pastalean/latest/)

# Discussion Threads

Discuss PastaLean on the following threads:
- [Zulip PastaLean](https://leanprover.zulipchat.com/#narrow/channel/113488-general/topic/Discussion.3A.20PastaLean/with/635311434)
- [Github Discussions](https://github.com/siddhartha-gadgil/PastaLean/discussions)

Reach out to us for any questions, suggestions, or collaborations. We welcome contributions and feedback from the community to improve PastaLean.
