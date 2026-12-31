"""Lift each page's rendered content column out of the Verso build.

Verso renders a whole page; the site keeps only the <section> it puts inside
.content-wrapper and drops that into its own template, so the surrounding chrome
stays the site's own. Blocks Verso elaborated arrive already highlighted
semantically; the rest are coloured here with the lexical highlighter.
"""
import json, pathlib, re, shutil, sys

import highlight

SRC = pathlib.Path(__file__).resolve().parent
VERSO = SRC.parent / "_verso"
DOCS = SRC.parent
OUT = SRC / "sections"
ASSETS = SRC.parent / "assets" / "verso"

#: Fence languages Verso elaborates; these render as <pre class="hl lean ...">.
ELABORATED = {"lean"}
#: What to colour each verbatim fence as. Any other verbatim fence is left plain.
AS_LANG = {"python": "python", "leanRaw": "lean", "bash": "shell",
           "json": "json", "toml": "toml"}
#: Fences the `sourcePython` / `sourceLean` expanders emit: the file's path on the first line,
#: its contents after. These render as a collapsed <details> rather than a bare <pre>.
SOURCE_FENCES = {"sourcePython": "python", "sourceLean": "lean"}


def plain_fences(rel: str) -> list[str]:
    """Every verbatim fence of one page module, in document order.

    Each of these becomes a bare <pre>, so the list must include the ones that
    stay uncoloured (bash, text) or the positional match slips.
    """
    text = (DOCS / rel).read_text()
    langs, in_fence = [], False
    for ln in text.splitlines():
        if not ln.startswith("```"):
            continue
        if in_fence:
            in_fence = False
            continue
        in_fence = True
        lang = ln[3:].split()[0] if ln[3:].strip() else ""
        if lang not in ELABORATED:
            langs.append(lang)
    return langs


def section_of(page_html: str) -> tuple[str, str] | None:
    """The slug and inner HTML of a rendered page's content section."""
    m = re.search(r'<div class="content-wrapper">(.*)</div>\s*</main>', page_html, re.S)
    if not m:
        return None
    body = re.sub(r'<nav class="prev-next-buttons">.*?</nav>', "", m.group(1), flags=re.S)
    sec = re.search(r"<section\b[^>]*>(.*)</section>", body, re.S)
    if not sec:
        return None
    inner = sec.group(1)
    tag = re.search(r'<h1 id="([^"]+)"', inner)
    if not tag:
        return None
    # The site template renders the page title itself, so drop Verso's.
    inner = re.sub(r"<h1\b.*?</h1>", "", inner, count=1, flags=re.S)
    return tag.group(1), inner


def clean(sec: str) -> str:
    # Verso's manual genre numbers its headings and appends a permalink; this
    # site does neither.
    sec = re.sub(r"(<h[1-6]\b[^>]*>)\s*[\d.]+\s+", r"\1", sec)
    sec = re.sub(r'<span class="permalink-widget[^"]*">.*?</span>', "", sec, flags=re.S)
    return footnotes(sec).strip()


# Verso flattens an inline footnote's <details> to a span, so its body is bare text with
# nothing to select. Wrap it so the theme can keep it out of the sentence.
_FN = re.compile(r'<span data-verso-former="details" class="footnote">'
                 r'<span data-verso-former="summary">(.*?)</span>', re.S)
_TAG = re.compile(r"</?span\b")


def footnotes(sec: str) -> str:
    while (m := _FN.search(sec)):
        depth, i = 1, m.end()
        while depth:
            t = _TAG.search(sec, i)
            if not t:
                return sec
            depth += 1 if t.group(0) == "<span" else -1
            i = sec.index(">", t.start()) + 1
        body = sec[m.end():i - len("</span>")]
        sec = (sec[:m.start()] + f'<span class="footnote"><sup class="fn-mark">'
               f'{m.group(1)}</sup><span class="fn-body">{body}</span></span>' + sec[i:])
    return sec


def unescape(code: str) -> str:
    return code.replace("&lt;", "<").replace("&gt;", ">").replace("&amp;", "&")


def figure(code: str) -> str:
    """A `figure` fence: `name.svg | alt` per image, optional trailing `caption:`."""
    imgs, caption = [], ""
    for ln in unescape(code).strip().splitlines():
        ln = ln.strip()
        if not ln:
            continue
        if ln.lower().startswith("caption:"):
            caption = ln.split(":", 1)[1].strip()
            continue
        src, _, alt = ln.partition("|")
        imgs.append(f'<img src="REL/assets/{src.strip()}" alt="{alt.strip()}"/>')
    body = "".join(imgs)
    if len(imgs) > 1:
        body = f'<div class="figrow">{body}</div>'
    caption = re.sub(r"`([^`]+)`", r"<code>\1</code>", caption)
    cap = f"<figcaption>{caption}</figcaption>" if caption else ""
    return f"<figure>{body}{cap}</figure>"


def colour(sec: str, langs: list[str]) -> str:
    """Colour the blocks Verso left verbatim, matching them up in order."""
    pending = list(langs)

    def one(m: re.Match) -> str:
        if not pending:
            return m.group(0)
        fence = pending.pop(0)
        if fence == "figure":
            return figure(m.group(1))
        if fence == "html":
            return unescape(m.group(1))
        if fence in SOURCE_FENCES:
            lang = SOURCE_FENCES[fence]
            path, _, raw = unescape(m.group(1)).partition("\n")
            body = highlight.highlight(raw, lang)
            return (f'<details class="srcfile"><summary>{path.strip()}</summary>'
                    f'<pre data-lang="{lang}"><code>{body}</code></pre></details>')
        lang = AS_LANG.get(fence)
        if lang is None:
            return m.group(0)
        code = m.group(1)
        # Verso has already escaped the source; the highlighter escapes again.
        raw = unescape(code)
        return f'<pre data-lang="{lang}"><code>{highlight.highlight(raw, lang)}</code></pre>'

    out = re.sub(r"<pre>(.*?)</pre>", one, sec, flags=re.S)
    if pending:
        print(f"    warning: {len(pending)} verbatim fence(s) had no <pre> to match", file=sys.stderr)
    return out


def assets(multi: pathlib.Path, page: str) -> None:
    """Copy out what the site needs to render and hover Verso's Lean."""
    ASSETS.mkdir(parents=True, exist_ok=True)

    styles = re.findall(r"<style[^>]*>(.*?)</style>", page, re.S)
    hl = next(s for s in styles if ".hl.lean .keyword" in s)
    (ASSETS / "verso-hl.css").write_text(hl.strip() + "\n")

    scripts = re.findall(r"<script(?![^>]*\bsrc=)[^>]*>(.*?)</script>", page, re.S)
    hover = next(s for s in scripts if "versoLoadDocData" in s)
    # The original fetches "-verso-docs.json" relative to the page; site pages
    # sit at varying depths, so let each page name the file.
    hover = hover.replace('fetch("-verso-docs.json")',
                          'fetch(window.versoDocsUrl || "-verso-docs.json")')
    (ASSETS / "verso-hover.js").write_text(hover.strip() + "\n")

    for rel in ("-verso-data/popper.min.js",
                "-verso-data/tippy-bundle.umd.min.js",
                "-verso-data/tippy-border.css"):
        shutil.copy(multi / rel, ASSETS / pathlib.Path(rel).name)
    shutil.copy(multi / "-verso-docs.json", ASSETS / "verso-docs.json")


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: from_verso.py <verso-output-dir>", file=sys.stderr)
        return 2
    rendered = pathlib.Path(sys.argv[1])
    multi = rendered / "html-multi" if (rendered / "html-multi").is_dir() else rendered
    manifest = json.loads((VERSO / "reference-manifest.json").read_text())

    OUT.mkdir(exist_ok=True)
    for stale in OUT.glob("*.html"):
        stale.unlink()

    found = {}
    for page in sorted(multi.rglob("index.html")):
        got = section_of(page.read_text())
        if not got:
            continue
        slug, sec = got
        if slug not in manifest:
            continue
        langs = plain_fences(manifest[slug]["path"])
        (OUT / f"{slug}.html").write_text(colour(clean(sec), langs) + "\n")
        found[slug] = len(langs)

    assets(multi, (multi / "index.html").read_text())

    missing = sorted(set(manifest) - set(found))
    print(f"{len(found)} sections written to {OUT}")
    if missing:
        print(f"MISSING {len(missing)}: {', '.join(missing)}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
