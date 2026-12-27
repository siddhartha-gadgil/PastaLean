import VersoManual

open Lean
open Verso Doc Elab

namespace Site

/-- A Python source block. Verso does not elaborate it; the site generator colours it
with the same lexical highlighter it uses elsewhere. -/
@[code_block_expander python]
meta def python : CodeBlockExpander
  | _, str => do
    return #[← ``(Verso.Doc.Block.code $(Lean.quote str.getVersoCodeBlock))]

/-- A Lean source block that is shown but not elaborated. Reserved for excerpts that
cannot stand alone, such as a fragment of a larger generated file. Prefer `lean`, which
checks what it shows. -/
@[code_block_expander leanRaw]
meta def leanRaw : CodeBlockExpander
  | _, str => do
    return #[← ``(Verso.Doc.Block.code $(Lean.quote str.getVersoCodeBlock))]

/-- Raw HTML, passed through untouched. For page furniture the prose markup cannot express
(the landing page's hero, cards and tables); not for anything that could be written as prose. -/
@[code_block_expander html]
meta def html : CodeBlockExpander
  | _, str => do
    return #[← ``(Verso.Doc.Block.code $(Lean.quote str.getVersoCodeBlock))]

/-- A shell transcript. Shown verbatim. -/
@[code_block_expander bash]
meta def bash : CodeBlockExpander
  | _, str => do
    return #[← ``(Verso.Doc.Block.code $(Lean.quote str.getVersoCodeBlock))]

/-- A figure: one `name.svg | alt text` line per image, plus an optional `caption:` line.
The site generator turns it into an `<img>`; Verso shows it verbatim. -/
@[code_block_expander figure]
meta def figure : CodeBlockExpander
  | _, str => do
    return #[← ``(Verso.Doc.Block.code $(Lean.quote str.getVersoCodeBlock))]

/-- JSON: a configuration file or a fragment of the IR. Coloured by the site generator. -/
@[code_block_expander json]
meta def json : CodeBlockExpander
  | _, str => do
    return #[← ``(Verso.Doc.Block.code $(Lean.quote str.getVersoCodeBlock))]

/-- TOML: a Lake manifest or a fragment of one. Coloured by the site generator. -/
@[code_block_expander toml]
meta def toml : CodeBlockExpander
  | _, str => do
    return #[← ``(Verso.Doc.Block.code $(Lean.quote str.getVersoCodeBlock))]

/-- Plain text: program output, a file tree, a table. Shown verbatim. -/
@[code_block_expander text]
meta def text : CodeBlockExpander
  | _, str => do
    return #[← ``(Verso.Doc.Block.code $(Lean.quote str.getVersoCodeBlock))]

end Site
