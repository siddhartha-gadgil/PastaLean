"""Index the hand-written Verso pages under docs/Docs/Pages/.

The pages are the source now; nothing generates them. This only reads them back,
so `build.py` and `from_verso.py` can find each page's module and rendered
section. A page's module path under `Docs.Pages` is its site slug, kebab-cased:
`Docs.Pages.Language.Data.Lists` renders at `language/data/lists`.

The manifest is keyed by each page's Verso `tag`, which is the id Verso puts on
the rendered <h1> and is how `from_verso.py` matches a rendered directory back to
its page.
"""
import json
import pathlib
import re

DOCS = pathlib.Path(__file__).resolve().parents[1]
PAGES = DOCS / "Docs" / "Pages"
OUT = DOCS / "_verso" / "reference-manifest.json"


def kebab(component: str) -> str:
    return re.sub(r"(?<!^)(?=[A-Z])", "-", component).lower()


def slug_of(parts: tuple[str, ...]) -> str:
    return "/".join(kebab(p) for p in parts)


def main() -> int:
    manifest = {}
    for path in sorted(PAGES.rglob("*.lean")):
        parts = path.relative_to(PAGES).with_suffix("").parts
        text = path.read_text()
        tag = re.search(r'^tag := "([^"]+)"', text, re.M).group(1)
        title = re.search(r'^#doc \(Manual\) "(.+)" =>', text, re.M).group(1)
        manifest[tag] = {
            "module": "Docs.Pages." + ".".join(parts),
            "path": str(path.relative_to(DOCS)),
            "slug": slug_of(parts),
            "title": title,
        }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    print(f"{len(manifest)} pages indexed to {OUT}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
