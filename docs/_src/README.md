# Building the documentation site

The content column of every "Python Translations to Lean" page is rendered by Verso, so its
Lean blocks are elaborated by Lean and carry semantic highlighting and type-on-hover. The
surrounding page -- header, sidebar, rail, footer -- is this site's own.

The Verso modules under `docs/Docs/` are the single source and are written by hand.
One module is one page: its module path under `Docs.Pages` is its site slug, kebab-cased,
so `Docs/Pages/Language/Data/Lists.lean` is `language/data/lists`. `docs/Docs/Site.lean`
is the book -- the table of contents that imports and includes every page, in the order
the sidebar shows them. Adding a page means writing the module and listing it there.

`docs/docs.sh` drives all of this; the steps below are what it runs.

## The three steps

```bash
cd /path/to/PastaLean

# 1. Index the pages (tag -> module, path, slug, title) for steps 2 and 3.
python3 docs/_src/manifest.py

# 2. Elaborate and render. A block that will not elaborate fails the build.
prlimit --as=$((64<<30)) lake build site
prlimit --as=$((64<<30)) lake exe site --output /tmp/versoout

# 3. Lift each page's content column and the hover assets back out, then
#    generate the site.
cd docs/_src
python3 from_verso.py /tmp/versoout
python3 build.py
```

Step 3 writes `sections/<tag>.html` (one per page) and refreshes `docs/assets/verso/`.
Neither is edited by hand.

## Fences

| Fence | Elaborated | Highlighted by |
|---|---|---|
| ` ```lean ` | yes | Verso, semantically; hover works |
| ` ```leanRaw ` | no | `highlight.py`, lexically |
| ` ```python ` | no | `highlight.py`, lexically |

Use `leanRaw` only for an excerpt that cannot stand alone -- a fragment of a larger
generated file, or output that the transpiler emits but that does not itself compile.
Everything else should be `lean`, so that wrong Lean cannot reach the page. The four
current uses are in `Language/Effects/EffectLadder.lean`, `Language/Functions/Functions.lean`,
`Language/Functions/DefaultArguments.lean` and `Language/Functions/Lambdas.lean`.

## Files

| File | Role |
|---|---|
| `../Docs/` | The Verso pages and the book. The source of truth. |
| `../docs.sh` | The entry point: `build`, `serve`, `site`, `api`, `blog`. |
| `topics.py` | The page tree for the language reference. |
| `manifest.py` | Indexes `../Docs/Pages/` into `../_verso/reference-manifest.json`. |
| `from_verso.py` | Verso render -> `sections/` and `../assets/verso/`. |
| `build.py` | Everything -> the output directory given by `--output`. |
| `serve.py` | The editing server: no caching, and the open page reloads when a build lands. |
| `highlight.py` | Lexical highlighting for Python and non-elaborated Lean. |
| `extract.py` | Pulls list content out of the repo for a few generated pages. |
| `api.sh` | doc-gen4 over PastaLean, Libraries and TypeInfer -> `<out>/api`. |
| `prune_navbar.py` | Cuts Mathlib out of the doc-gen4 sidebar. Used by `api.sh`. |
| `prune_declaration_data.py` | Cuts Mathlib out of the doc-gen4 search index. Used by `api.sh`. |
