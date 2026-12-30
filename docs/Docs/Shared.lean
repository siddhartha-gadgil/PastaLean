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

/-- Reads the file at a repo-relative path and emits its path followed by its contents, which
`docs/_src/from_verso.py` turns into a collapsed `<details>`. A missing path fails the build.
Note that Lake does not treat the file as an input to this module, so editing it alone does not
re-elaborate the page. -/
meta def fileSource (what : String) : CodeBlockExpander
  | _, str => do
    let path := str.getVersoCodeBlock.trimAscii.copy
    unless ← System.FilePath.pathExists path do
      throwError "{what} source: no such file: {path}"
    let body ← IO.FS.readFile path
    return #[← ``(Verso.Doc.Block.code $(Lean.quote (path ++ "\n" ++ body)))]

/-- A Python file of the repository, shown behind a toggle that starts closed. The block holds
one repo-relative path and nothing else. -/
@[code_block_expander sourcePython]
meta def sourcePython : CodeBlockExpander := fileSource "python"

/-- A Lean file of the repository, shown behind a toggle that starts closed. The block holds one
repo-relative path and nothing else. -/
@[code_block_expander sourceLean]
meta def sourceLean : CodeBlockExpander := fileSource "lean"

end Site
