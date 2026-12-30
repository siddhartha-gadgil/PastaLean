"""Splice each Verso-rendered section into the site theme and write the pages.

The content column comes from Lean (docs/Docs/**), rendered by Verso and lifted
out by from_verso.py; this adds the nav, the shell and the theme. Output goes
wherever --output says, so nothing is written into the committed tree.
"""
import argparse
import json
import re
from html import unescape
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

_args = argparse.ArgumentParser(description=__doc__.splitlines()[0])
_args.add_argument("--output", default=None,
                   help="directory to write the site into (default: docs/ in the repo)")
OUT = Path(_args.parse_known_args()[0].output or (ROOT / "docs")).resolve()

GITHUB = "https://github.com/siddhartha-gadgil/PastaLean"
ARXIV = "https://arxiv.org/abs/2610.34205"
BLOG = "https://anirudhg07.github.io/blogs/pastalean-proving-python-correct/"

# (title, slug, children). slug "" is the home page; a slug ending in "/" is a raw link.
NAV = [
    (None, [("Home", "", [])]),
    ("Getting started", [
        ("Installation", "installation", []),
        ("How to get started", "getting-started", []),
        ("How PastaLean is implemented", "implementation", [
            ("The pipeline", "implementation/pipeline", []),
            ("Provable and runnable twins", "implementation/twins", []),
            ("Python features we model", "implementation/python-features", []),
            ("Heap mode", "implementation/heap-mode", []),
            ("Code generation (PyGens)", "implementation/pygens", []),
            ("The runtime (PyAPI)", "implementation/pyapi", []),
        ]),
    ]),
    ("TypeInfer", [
        ("What it is", "typeinfer", []),
        ("Theory", "typeinfer/theory", []),
        ("Type checking", "typeinfer/type-checking", []),
        ("What is proved", "typeinfer/theorems", []),
    ]),
    ("Proving Python", [
        ("Contracts", "proving", []),
        ("How to verify", "proving/verifying", []),
        ("Twins and trust", "proving/trust", []),
        ("When a proof fails", "proving/failures", []),
    ]),
    ("Lean to Python", [
        ("What the FFI does", "ffi", []),
        ("PastaFFI", "ffi/pastaffi", []),
        ("Nerodia", "ffi/nerodia", []),
    ]),
    ("Reference", [
        ("Libraries", "libraries", []),
        ("Refute", "refute", []),
        ("The command line", "cli", []),
        ("MCP server", "mcp", []),
        ("API reference", "api/", []),
    ]),
    ("Project", [
        ("Benchmarks", "benchmarks", []),
        ("Known gaps", "known-gaps", []),
        ("Contributing", "contributing", []),
        ("Blog and talks", "blog", []),
        ("Contact us", "contact", []),
    ]),
]

# ---------------------------------------------------------------- markdown
SRC = ROOT / "docs" / "_src"
sys.path.insert(0, str(ROOT / "docs" / "_src"))
import topics
import highlight
from highlight import highlight as _hl


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def inline(s):
    out, i = [], 0
    for m in re.finditer(r"`([^`]+)`", s):
        out.append(_emph(esc(s[i:m.start()])))
        out.append(f"<code>{esc(m.group(1))}</code>")
        i = m.end()
    out.append(_emph(esc(s[i:])))
    return "".join(out)


def _emph(s):
    s = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", r'<a href="\2">\1</a>', s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", s)
    s = re.sub(r"(?<![*\w])\*([^*]+)\*(?![*\w])", r"<em>\1</em>", s)
    return s


# ---------------------------------------------------------------- highlighting
# Lean token categories follow leanprover-community/highlightjs-lean
# (keyword / built_in / literal / meta / symbol / title / sorry / doctag),
# with the vocabulary updated from Lean 3 to Lean 4.





SECTIONS = SRC / "sections"

#: Site slug -> the Verso section built from the same Markdown. Written by
#: from_verso.py; see docs/_src/README.md for the order of the three steps.
_MANIFEST = ROOT / "docs" / "_verso" / "reference-manifest.json"


def verso_slug(slug):
    """The Verso tag for a site slug, or None if the page is not a Verso one."""
    if slug == "":
        return "home"
    if slug == "implementation/heap-mode":
        return "heap-mode"
    if slug == topics.BASE:
        return "translation-overview"
    if slug.startswith(topics.BASE + "/"):
        return slug[len(topics.BASE) + 1:].replace("/", "-")
    if slug in topics.SITE_PAGES:
        return slug.replace("/", "-")
    return None


import json as _json

_MANIFEST_CACHE = None


def manifest():
    """tag -> {module, path, slug, title}, written by manifest.py from docs/Docs/."""
    global _MANIFEST_CACHE
    if _MANIFEST_CACHE is None:
        _MANIFEST_CACHE = (_json.loads(_MANIFEST.read_text())
                           if _MANIFEST.exists() else {})
    return _MANIFEST_CACHE


def md_page(slug):
    """A page's content column: the Verso-rendered section, titled from the manifest.

    The source is Lean (docs/Docs/**); Verso elaborates each page's Lean blocks and
    renders them with semantic highlighting and hover, and from_verso.py lifts the
    section out. There is no Markdown fallback -- a missing section is a build error,
    not a reason to emit a stale hand-written body.
    """
    tag = verso_slug(slug)
    if not tag:
        return None
    rendered = SECTIONS / f"{tag}.html"
    if not rendered.exists():
        # A cluster index has no page of its own; cluster_body() synthesises it.
        if slug not in {f"{topics.BASE}/{c}" for c, _, _ in topics.CLUSTERS}:
            print(f"  MISSING Verso section for {slug} (tag {tag})", file=sys.stderr)
        return None
    return (manifest().get(tag, {}).get("title") or slug), rendered.read_text()


#: Inline markup a card keeps; anything else in a lede is unwrapped to its text.
_LEDE_KEEP = ("code", "em", "strong")


def section_lede(slug):
    """First sentence of a page's rendered section — the prose that actually ships.

    Keeps inline code/emphasis, drops links (a card is already a link) and any block
    markup. Only cuts at a sentence end that leaves every kept tag balanced, so a
    truncated lede can never emit broken HTML.
    """
    tag = verso_slug(slug)
    src = SECTIONS / f"{tag}.html" if tag else None
    if not src or not src.exists():
        return ""
    m = re.search(r"<p\b[^>]*>(.*?)</p>", src.read_text(), re.S)
    if not m:
        return ""
    html = re.sub(r"</?(?!/?(?:%s)\b)[a-zA-Z][^>]*>" % "|".join(_LEDE_KEEP), "", m.group(1))
    html = re.sub(r"\s+", " ", html).strip()
    for cut in re.finditer(r"(?<=[a-z0-9\)])\.(?=\s)", html):
        head = html[:cut.end()]
        if all(head.count(f"<{k}") == head.count(f"</{k}>") for k in _LEDE_KEEP):
            return head
    return html


def impl_cards():
    """Cards for the sub-pages of the implementation index."""
    kids = next(k for _, items in NAV for _t, s, k in items if s == "implementation")
    rows = []
    for title, slug, _ in kids:
        lede = section_lede(slug)
        leaf = slug.split("/")[-1]
        rows.append(f'<div class="card"><h4><a href="{leaf}/">{title}</a></h4><p>{lede}</p></div>')
    return f'<div class="cards">{"".join(rows)}</div>'


def language_cards():
    """Cards for the clusters, on the 'Python Translations to Lean' overview."""
    rows = []
    for cslug, ctitle, pages_ in topics.CLUSTERS:
        blurb = topics.BLURBS.get(cslug, "")
        rows.append(f'<div class="card"><h4><a href="{cslug}/">{ctitle}</a></h4>'
                    f'<p>{inline(blurb)}</p>'
                    f'<p class="count">{len(pages_)} pages</p></div>')
    return f'<div class="cards">{"".join(rows)}</div>'


def language_nav():
    """The 'Python Translations to Lean' group, straight from topics.py."""
    items = [("Translation Overview", topics.BASE, []),
             ("Operators", f"{topics.BASE}/operators", [])]
    for cslug, ctitle, pages_ in topics.CLUSTERS:
        kids = [(t, f"{topics.BASE}/{cslug}/{s}", []) for s, t in pages_]
        items.append((ctitle, f"{topics.BASE}/{cslug}", kids))
    return ("Python Translations to Lean", items)


def cluster_body(cslug, ctitle, pages_):
    rows = []
    for s, t in pages_:
        lede = section_lede(f"{topics.BASE}/{cslug}/{s}")
        rows.append(f'<div class="card"><h4><a href="{s}/">{t}</a></h4><p>{lede}</p></div>')
    return f'<p class="lede">{ctitle} — how each construct reaches Lean.</p>' \
           f'<div class="cards">{"".join(rows)}</div>'


NAV.insert(2, language_nav())

PAGES = {}


def page(slug, title, eyebrow, body):
    PAGES[slug] = (title, eyebrow, body)


page("", "PastaLean", None, "")  # home is rendered separately

page("installation", "Installation", "Getting started", """
<p class="lede">PastaLean is a Lean 4 package with a Python front end. You need both
halves: Lean for the runtime and the proofs, Python for the parser and the CLI.</p>

<h2>Prerequisites</h2>
<ul>
<li><a href="https://leanprover-community.github.io/get_started.html">elan</a>, the Lean toolchain
manager. The pinned toolchain is read from <code>lean-toolchain</code>; you never install it
by hand.</li>
<li><a href="https://docs.astral.sh/uv/">uv</a> for the Python side.</li>
<li>Around 8&nbsp;GB of disk for Mathlib, and at least 64&nbsp;GB of address space available to
the Lean process.</li>
</ul>

<h2>Building</h2>
<pre><code>git clone https://github.com/siddhartha-gadgil/PastaLean
cd PastaLean
lake exe cache get      # prebuilt Mathlib oleans — do not skip this
lake build
uv sync</code></pre>

<div class="note"><span class="tag">Note</span>
<p><code>lake exe cache get</code> downloads Mathlib's compiled artefacts. Without it the first
build compiles Mathlib from source, which takes hours.</p></div>

<h2>Checking the install</h2>
<pre><code>uv run pastalean translate example_scripts/commands/union_find.py
uv run pastalean run example_scripts/commands/union_find.py</code></pre>

<p>The first prints Lean; the second translates, compiles and executes it, and should
print exactly what CPython prints for the same file.</p>

<h2>Memory</h2>
<p>Every process PastaLean spawns is capped at <code>PASTALEAN_MEM_GB</code> (default 64). The cap
is virtual memory, not resident memory: 32&nbsp;GB is too low for Lean, which fails to create
threads below it.</p>
""")

page("getting-started", "How to get started", "Getting started", """
<p class="lede">The shortest path from a Python file to a Lean theorem about it.</p>

<h2>Translate something</h2>
<pre><code>pastalean translate your_program.py          # Lean on stdout, then compile-check
pastalean translate your_program.py --no-check   # codegen only, faster
pastalean translate your_program.py -v           # show the JSON IR and Lean syntax</code></pre>

<div class="note"><span class="tag">Gotcha</span>
<p>A <code>def main</code> is emitted only when your source has an
<code>if __name__ == "__main__":</code> block. Without one you will see
<em>Unknown identifier main</em>. PastaLean never wraps bare top-level code for you.</p></div>

<h2>Run it against CPython</h2>
<pre><code>python3 your_program.py &lt; input.txt
pastalean run your_program.py &lt; input.txt</code></pre>
<p>Those two outputs disagreeing is the single most useful bug report you can send.</p>

<h2>Add contracts and prove</h2>
<pre><code>from pastalean.contracts import *

def clamp(x: int) -> int:
    Requires(True)
    Ensures(Result() &gt;= 0)
    if x &lt; 0:
        return 0
    return x</code></pre>
<p>Translating this emits a spec theorem alongside the definition. See
<a href="REL/proving/">Contracts</a>.</p>

<h2>Search for counterexamples first</h2>
<pre><code>pastalean refute your_program.py</code></pre>
<p>Before spending effort on a proof, let <a href="REL/refute/">refute</a> look for an input on
which the claim is simply false.</p>
""")

page("typeinfer", "TypeInfer", "TypeInfer", """
<p class="lede">A standalone type inference engine and type checker for Python, written in
Lean 4, that runs without Mathlib.</p>

<figure class="wide">
  <div class="figrow">
    <img src="REL/assets/typeevalpy.svg" alt="TypeEvalPy autogen: TypeInfer 72.7% exact match vs HeaderGen 65.7%, Jedi 37.0%, Scalpel 20.2%, Type4Py 7.0%"/>
    <img src="REL/assets/typybench.svg" alt="TypyBench: TypeInfer TypeSim 0.284 vs pyrefly 0.243, pyre 0.239, pytype 0.158, hityper 0.105"/>
  </div>
  <figcaption>Inference accuracy against the standard baselines. TypeEvalPy autogen,
  exact match; TypyBench, TypeSim.</figcaption>
</figure>

<figure class="wide">
  <img src="REL/assets/typecheck.svg" alt="Type checking on 195 seeded errors: caught, errors on originals, and time per checker"/>
  <figcaption>Type checking, 195 seeded errors: caught / errors on originals / time.</figcaption>
</figure>

<h2>Why it exists</h2>
<p>The Lean backend cannot emit well-typed Lean from untyped Python. Something has to decide
that <code>x</code> is an <code>Int</code> before <code>x + 1</code> can become
<code>x +ₚ (1 : Int)</code>. Off-the-shelf checkers were not usable for this: they are built to
report problems to a human, not to produce a total assignment that a code generator can rely on,
and none of them hands back a machine-checkable account of why it believes what it believes.</p>

<p>So TypeInfer is a pre-pass of the transpiler first and a type checker second. It infers a type
for every binder it can and stamps it on the IR; it rewrites nothing else.</p>

<h2>The lattice</h2>
<p>Types form a lattice with <code>⊥</code> for the unconstrained binder and <code>⊤</code> for
the binder that could be anything. Inference is a fixpoint over the call graph. A binder's type is
the join of everything written to it, so each pass can only move it up the lattice, never down;
that is what makes the fixpoint terminate, and the pass stops when nothing moves. The dual
operation, <code>meet</code>, combines the requirements a binder's uses impose and narrows
instead.</p>

<p>The lattice, the join and meet rules, and the interprocedural fixpoint are set out on the
Theory page.</p>

<h2>Certificates</h2>
<p>Every verdict can carry a certificate: the evidence weighed and the conclusion reached, in a
form a separate checker validates without trusting the solver that produced it.</p>
""")

page("proving", "Contracts", "Proving Python", """
<p class="lede">Contracts are ordinary Python. They are stripped before code generation and
re-emitted as Lean specifications.</p>

<h2>The vocabulary</h2>
<table>
<tr><th>Form</th><th>Means</th></tr>
<tr><td><code>Requires(p)</code></td><td>Precondition. The caller must establish it.</td></tr>
<tr><td><code>Ensures(q)</code></td><td>Postcondition. <code>Result()</code> names the return value.</td></tr>
<tr><td><code>Invariant(p)</code></td><td>Loop invariant. Must be the loop's first statement.</td></tr>
<tr><td><code>Decreases(e)</code></td><td>Termination measure for a loop or a recursion.</td></tr>
<tr><td><code>Old(p)</code></td><td>A mutated parameter's value on entry.</td></tr>
</table>

<h2>State the purpose, not the bookkeeping</h2>
<p>A contract that says <code>Result() == n!</code> is worth proving. A contract that restates the
last line of the function body is not. Quantify with <code>all()</code> and <code>any()</code>
rather than naming indices where you can.</p>

<h2>Two tracks</h2>
<p>A straight-line body lowers to a pure equation: <code>f x = …</code>. A body with branching or
an early return lowers to a Hoare triple in <code>PyProofM</code>, with a binder for the
result:</p>
<pre><code>⦃⌜True⌝⦄ clamp x ⦃⇓r => ⌜r ≥ 0⌝⦄</code></pre>

<div class="note"><span class="tag">To write</span>
<p>Worked examples end to end, the <code>taste?</code> and <code>mvcgen</code> workflow, and what
to do when the postcondition turns out to be false.</p></div>
""")

import sys
sys.path.insert(0, str(Path(__file__).parent))
import extract


def _features_page():
    rows = extract.features()
    out = [f"""<p class="lede">Several of Python's habits do not survive a naive translation into a
statically typed language. Each section below sets out what Python does, why Lean cannot do it
directly, and the shape we settled on.</p>

<div class="note"><span class="tag">Imported</span>
<p>The leads below come from the README's feature accordion, flattened into one page. Each one
wants expanding into a worked example.</p></div>
"""]
    for title, lead in rows:
        out.append(f"<h2>{title}</h2>\n<p>{lead}</p>")
    return "\n".join(out)


def _pygens_page():
    rows = extract.pygens()
    body = [f"""<p class="lede">One generator per Python AST node type. Each is a function tagged
<code>@[pygen "NodeType"]</code> returning <code>PygenM (TSyntax kind)</code>;
<code>getCode</code> dispatches on the IR node's <code>node_type</code>.</p>

<p>If you are deciding <em>how</em> a Python node should look in Lean, the answer lives here.
If you are deciding <em>what</em> a Python operation does, it lives in
<a href="REL/implementation/pyapi/">PyAPI</a> instead.</p>

<h2>Every generator</h2>
<table><tr><th>Node type</th><th>Defined in</th></tr>"""]
    for node, path, line in rows:
        link = f"{GITHUB}/blob/master/{path}#L{line}"
        body.append(f'<tr><td><code>{node}</code></td>'
                    f'<td><a href="{link}"><code>{path}</code></a></td></tr>')
    body.append("</table>")
    return "\n".join(body)


def _pyapi_page():
    groups = extract.pyapi()
    total = sum(len(v) for v in groups.values())
    body = [f"""<p class="lede">The runtime: Lean implementations of what Python operations actually
do. Generated code calls into these.</p>

<p>Per-declaration signatures and docstrings are in the
<a href="REL/api/PastaLean/PyAPI.html">generated API reference</a>; this page is the map of which
module owns which part of Python.</p>
"""]
    order = ["Top level", "Builtins", "CommonProtocols", "Heap"]
    for group in order + [g for g in sorted(groups) if g not in order]:
        if group not in groups:
            continue
        body.append(f"<h2>{group}</h2>")
        body.append("<table><tr><th>Module</th><th>Covers</th></tr>")
        for stem, path, doc in groups[group]:
            link = f"{GITHUB}/blob/master/{path}"
            body.append(f'<tr><td><a href="{link}"><code>{stem}</code></a></td>'
                        f"<td>{doc or '&mdash;'}</td></tr>")
        body.append("</table>")
    return "\n".join(body)


page("implementation/python-features", "Python features we model", "How PastaLean is implemented",
     _features_page())
page("implementation/pygens", "Code generation (PyGens)", "How PastaLean is implemented",
     _pygens_page())
page("implementation/pyapi", "The runtime (PyAPI)", "How PastaLean is implemented",
     _pyapi_page())

STUB = """
<p class="lede">This page is part of the planned structure and has not been written yet.</p>
<div class="note"><span class="tag">Draft</span>
<p>The demo exists to settle the look and the navigation. Content comes next, written by
hand rather than generated.</p></div>
"""


def flat(nav):
    out = []
    for _group, items in nav:
        for t, s, kids in items:
            out.append((t, s))
            for t2, s2, kids2 in kids:
                out.append((t2, s2))
                for t3, s3, _ in kids2:
                    out.append((t3, s3))
    return out


ORDER = [(t, s) for t, s in flat(NAV) if not s.endswith("/")]


def group_of(slug):
    """The nav group a slug sits in, used as its eyebrow."""
    for group, items in NAV:
        for _t, s, kids in items:
            if s == slug or any(s2 == slug for _t2, s2, _k in kids):
                return group
    return None


def rel(slug):
    depth = 0 if slug == "" else slug.count("/") + 1
    return "../" * depth if depth else "./"


def href(target, here):
    if target.endswith("/"):
        return rel(here) + target
    return rel(here) + (target + "/" if target else "")


def sidebar(here):
    out = []
    first = True
    for group, items in NAV:
        if group:
            if not first:
                out.append("<hr/>")
            out.append(f'<div class="group">{group}</div>')
        first = False
        dd = group == "Python Translations to Lean"
        out.append("<ul>")
        for t, s, kids in items:
            out.append(li(t, s, kids, here, dd))
        out.append("</ul>")
    return "\n".join(out)


def li(t, s, kids, here, collapsible=False):
    cls = []
    if s == here:
        cls.append("here")
    if s in PAGES or s.endswith("/"):
        pass
    else:
        cls.append("todo")
    c = f' class="{" ".join(cls)}"' if cls else ""
    link = f'<a{c} href="{href(s, here)}">{t}</a>'
    if kids and collapsible:
        inner = "".join(li(a, b, k, here) for a, b, k in kids)
        opened = " open" if (here == s or here.startswith(s + "/")) else ""
        return (f'<li class="dd"><details{opened}><summary>{link}</summary>'
                f'<ul class="sub">{inner}</ul></details></li>')
    html = f'<li>{link}'
    if kids:
        html += '<ul class="sub">' + "".join(li(a, b, k, here) for a, b, k in kids) + "</ul>"
    return html + "</li>"


def rail(body):
    heads = re.findall(r"<h([23])[^>]*>(.*?)</h\1>", body, re.S)
    if not heads:
        return ""
    rows = []
    for lvl, text in heads:
        label = re.sub(r"<[^>]+>", "", text).strip()
        anchor = re.sub(r"[^a-z0-9]+", "-", label.lower()).strip("-")
        cls = ' class="d2"' if lvl == "3" else ""
        rows.append(f'<li><a{cls} href="#{anchor}">{label}</a></li>')
    return '<h4>On this page</h4><ul>' + "".join(rows) + "</ul>"


def anchors(body):
    def add(m):
        lvl, attrs, text = m.group(1), m.group(2), m.group(3)
        label = re.sub(r"<[^>]+>", "", text).strip()
        anchor = re.sub(r"[^a-z0-9]+", "-", label.lower()).strip("-")
        # Verso gives its headings an id of its own; two on one element is invalid HTML and
        # the first wins, so drop Verso's rather than emit both.
        attrs = re.sub(r'\s+id="[^"]*"', "", attrs)
        # The link's own text is empty, so the search index and the right rail stay clean; the
        # mark comes from CSS.
        link = (f'<a class="hlink" href="#{anchor}" aria-label="Link to this section"></a>')
        return f'<h{lvl} id="{anchor}"{attrs}>{text}{link}</h{lvl}>'
    return re.sub(r"<h([23])([^>]*)>(.*?)</h\1>", add, body, flags=re.S)


def pager(here):
    idx = [s for _t, s in ORDER].index(here)
    prev = ORDER[idx - 1] if idx > 0 else None
    nxt = ORDER[idx + 1] if idx < len(ORDER) - 1 else None
    out = ['<nav class="pager">']
    out.append(f'<a href="{href(prev[1], here)}"><span class="where">Previous</span>← {prev[0]}</a>'
               if prev else "<span></span>")
    out.append(f'<a href="{href(nxt[1], here)}"><span class="where">Next</span>{nxt[0]} →</a>'
               if nxt else "<span></span>")
    out.append("</nav>")
    return "\n".join(out)


def source_path(slug):
    """The page's own .lean source, repo-relative, or None for a generated page."""
    m, tag = manifest(), verso_slug(slug)
    if tag and tag in m:
        return "docs/" + m[tag]["path"]
    # A cluster index is generated from topics.py; point at the directory its pages live in.
    for cslug, _ctitle, items in topics.CLUSTERS:
        if slug == f"{topics.BASE}/{cslug}" and items:
            child = m.get(f"{cslug}-{items[0][0]}")
            if child:
                return "docs/" + child["path"].rsplit("/", 1)[0] + "/"
    return None


def footer(here):
    r = rel(here)
    src = source_path(here)
    edit = ""
    if src:
        what = "directory" if src.endswith("/") else src.rsplit("/", 1)[1]
        edit = (f'\n  <p class="edit">Spotted an error on this page? '
                f'<a href="{GITHUB}/blob/master/{src}">Edit its source</a>, '
                f'<code>{what}</code>.</p>')
    return f"""<footer class="site">
<div class="row">
  <a href="{GITHUB}">GitHub</a>
  <a href="{ARXIV}">arXiv</a>
  <a href="{BLOG}">Blog</a>
  <a href="{r}api/">API reference</a>
</div>
<div class="bar">
  <p>Found a bug in PastaLean or this Documentation? <a href="{GITHUB}/issues">Open an issue</a>.
  <a href="{r}contributing/">Contributions</a> are welcome.</p>
{edit}
  <p class="legal">&copy; 2026 PastaLean ·
  <a href="{GITHUB}/blob/master/LICENSE">Apache&nbsp;2.0</a></p>
</div>
</footer>"""


SHELL = """<!DOCTYPE html>
<html lang="en" data-theme="light">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width, initial-scale=1"/>
<title>{title}</title>
<link rel="icon" href="{r}assets/logo.png"/>
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Newsreader:ital,opsz,wght@0,6..72,400;0,6..72,600;1,6..72,400&family=Source+Sans+3:ital,wght@0,400;0,600;1,400&family=JetBrains+Mono:wght@400;500&display=swap"/>
<link rel="stylesheet" href="{r}assets/theme.css"/>
<link rel="stylesheet" href="{r}assets/verso/verso-hl.css"/>
<link rel="stylesheet" href="{r}assets/verso/tippy-border.css"/>
<script>
  (function () {{
    var t = null;
    try {{ t = localStorage.getItem('pastalean-docs-theme'); }} catch (e) {{}}
    if (!t) t = matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light';
    document.documentElement.setAttribute('data-theme', t);
  }})();
</script>
</head>
<body>
<header class="mast">
  <a class="brand" href="{r}">PastaLean</a>
  <div class="search" id="search"><input type="search" id="q" placeholder="Search the documentation" autocomplete="off" spellcheck="false"/><kbd>⌘K</kbd><div class="results" id="qr" hidden></div></div>
  <span class="spacer"></span>
  <nav class="metanav">
    <a class="on" href="{r}">Manual</a>
    <a href="{r}api/">API</a>
    <a href="{github}">GitHub</a>
  </nav>
  <button class="themer" title="Toggle theme" onclick="
    var h=document.documentElement, n=h.getAttribute('data-theme')==='dark'?'light':'dark';
    h.setAttribute('data-theme',n);
    try {{ localStorage.setItem('pastalean-docs-theme',n); }} catch(e) {{}}">
    <svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.6">
      <path d="M21 12.8A9 9 0 1 1 11.2 3a7 7 0 0 0 9.8 9.8z"/></svg>
  </button>
</header>
<div class="shell">
  <aside class="toc">{sidebar}</aside>
  <main>{main}</main>
  <aside class="rail">{rail}</aside>
</div>
<script>
  // The sidebar is its own scroller, so a page change would otherwise send it back to the top.
  (function () {{
    var toc = document.querySelector('aside.toc');
    if (!toc) return;
    var KEY = 'pastalean-docs-toc-scroll', saved = null;
    try {{ saved = sessionStorage.getItem(KEY); }} catch (e) {{}}
    if (saved !== null) toc.scrollTop = parseInt(saved, 10) || 0;
    var here = toc.querySelector('a.here');
    // Centre the current page when the restored position would leave it off screen.
    if (here && (here.offsetTop < toc.scrollTop ||
                 here.offsetTop + here.offsetHeight > toc.scrollTop + toc.clientHeight)) {{
      toc.scrollTop = here.offsetTop - toc.clientHeight / 2;
    }}
    var save = function () {{
      try {{ sessionStorage.setItem(KEY, String(toc.scrollTop)); }} catch (e) {{}}
    }};
    toc.addEventListener('scroll', save, {{passive: true}});
    addEventListener('pagehide', save);
  }})();
</script>
{footer}
<script>window.versoDocsUrl="{r}assets/verso/verso-docs.json";</script>
<script>
  // A copy button on every code block. Runs before the Verso hover scripts, so the wrapper it
  // adds is in place by the time tooltips are attached.
  (function () {{
    var blocks = document.querySelectorAll('main pre, main code.hl.lean.block');
    Array.prototype.forEach.call(blocks, function (block) {{
      var wrap = document.createElement('div');
      wrap.className = 'codebox';
      block.parentNode.insertBefore(wrap, block);
      wrap.appendChild(block);
      var btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'copybtn';
      btn.textContent = 'Copy';
      btn.setAttribute('aria-label', 'Copy this code');
      btn.addEventListener('click', function () {{
        // Verso puts hover text and tactic states inside the block; they are not part of the code.
        var clone = block.cloneNode(true);
        Array.prototype.forEach.call(
          clone.querySelectorAll('.hover-info, .tactic-state'),
          function (n) {{ n.parentNode.removeChild(n); }});
        var text = clone.textContent.replace(/\\s+$/, '');
        var done = function (ok) {{
          btn.textContent = ok ? 'Copied' : 'Failed';
          setTimeout(function () {{ btn.textContent = 'Copy'; }}, 1200);
        }};
        if (navigator.clipboard && navigator.clipboard.writeText) {{
          navigator.clipboard.writeText(text).then(
            function () {{ done(true); }}, function () {{ done(false); }});
          return;
        }}
        var ta = document.createElement('textarea');
        ta.value = text;
        document.body.appendChild(ta);
        ta.select();
        try {{ done(document.execCommand('copy')); }} catch (e) {{ done(false); }}
        document.body.removeChild(ta);
      }});
      wrap.appendChild(btn);
    }});
  }})();
</script>
<script src="{r}assets/verso/popper.min.js"></script>
<script src="{r}assets/verso/tippy-bundle.umd.min.js"></script>
<script src="{r}assets/verso/verso-hover.js"></script>
<script>window.searchIndexUrl="{r}assets/search-index.json";window.siteRoot="{r}";</script>
<script src="{r}assets/search.js"></script>
</body>
</html>
"""


# ---- search index ----
# One entry per page and one per <h2>, with the plain text under it. assets/search.js
# does the fuzzy matching in the browser.
INDEX = []


def _plain(html):
    html = re.sub(r"(?is)<(script|style)\b.*?</\1>", " ", html)
    html = re.sub(r"<[^>]+>", " ", html)
    html = unescape(html)
    return re.sub(r"\s+", " ", html).strip()


def index_page(slug, title, eyebrow, main):
    body = re.sub(r"(?is)<nav class=\"pager\".*?</nav>", "", main)
    parts = re.split(r'<h2 id="([^"]*)"[^>]*>(.*?)</h2>', body, flags=re.S)
    INDEX.append({"u": slug, "t": title, "s": eyebrow or "", "x": _plain(parts[0])[:900]})
    for i in range(1, len(parts) - 2, 3):
        anchor, head, text = parts[i], _plain(parts[i + 1]), _plain(parts[i + 2])
        if head:
            INDEX.append({"u": f"{slug}#{anchor}" if slug else f"#{anchor}",
                          "t": head, "s": title, "x": text[:900]})

WRITTEN = set()


def write(slug, title, main, railhtml):
    d = OUT if slug == "" else OUT / slug
    d.mkdir(parents=True, exist_ok=True)
    WRITTEN.add(slug)
    index_page(slug, title.split(" — ")[0], None, main)
    (d / "index.html").write_text(SHELL.format(
        title=title, r=rel(slug), github=GITHUB,
        sidebar=sidebar(slug), main=main, rail=railhtml, footer=footer(slug)))


# ---- home ----
# The landing page is docs/Docs/Pages/Home.lean, like every other page; the hero, the
# table and the cards are `html` fences in it.
home = md_page("")[1].replace("REL/", rel(""))

write("", "PastaLean — Python, proved in Lean 4", anchors(home), rail(home))

for title, slug in ORDER:
    if slug == "":
        continue
    md = md_page(slug)
    cluster = next(((c, ct, ps) for c, ct, ps in topics.CLUSTERS
                    if slug == f"{topics.BASE}/{c}"), None)
    if md:
        # The overview's own title is the group name; an eyebrow would just repeat it.
        eyebrow = (None if slug == topics.BASE
                   else group_of(slug) if slug in topics.SITE_PAGES
                   else "How PastaLean is implemented" if slug.startswith("implementation/")
                   else "Python Translations to Lean")
        t, body = md[0], md[1]
        if slug == "implementation":
            body += impl_cards()
        if slug == topics.BASE:
            body += language_cards()
    elif cluster:
        t, eyebrow, body = cluster[1], "Python Translations to Lean", cluster_body(*cluster)
    elif slug in PAGES:
        t, eyebrow, body = PAGES[slug]
    else:
        t, eyebrow, body = title, None, STUB
    body = body.replace("REL/", rel(slug))
    head = (f'<p class="eyebrow">{eyebrow}</p>' if eyebrow else "") + f"<h1>{t}</h1>"
    main = head + anchors(body) + pager(slug)
    write(slug, f"{t} — PastaLean", main, rail(body))

# Every page links assets/ relatively, so the output tree needs its own copy when it
# is not docs/ itself (the committed tree holds no generated HTML any more).
_ASSETS = ROOT / "docs" / "assets"
if OUT != (ROOT / "docs") and _ASSETS.is_dir():
    import shutil
    shutil.copytree(_ASSETS, OUT / "assets", dirs_exist_ok=True)
    print(f"copied assets/ into {OUT}")

# A page whose slug changed leaves its old directory behind, and nothing removes it, so the
# stale copy would still be deployed. Drop the ones this run did not write; api/ and resources/
# come from the other targets and are left alone.
import shutil as _shutil

_KEEP = ("api", "resources")
_stale = sorted(
    f.parent for f in OUT.rglob("index.html")
    if (lambda sl: sl not in WRITTEN
        and sl.split("/")[0] not in _KEEP)(
            "" if f.parent == OUT else f.parent.relative_to(OUT).as_posix()))
for d in _stale:
    _shutil.rmtree(d)
    print(f"removed stale page {d.relative_to(OUT).as_posix()}/")

(OUT / "assets").mkdir(parents=True, exist_ok=True)
(OUT / "assets" / "search-index.json").write_text(
    json.dumps(INDEX, separators=(",", ":"), ensure_ascii=False))
print(f"wrote {len(ORDER)} pages, {len(INDEX)} search entries")
