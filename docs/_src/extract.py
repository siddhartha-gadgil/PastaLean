"""Pull the long-list page content out of the repo, so the lists are real."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def md_inline(s):
    s = s.strip()
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)
    s = re.sub(r"\[([^\]]+)\]\((\.[^)]+|https?://[^)]+)\)", r"\1", s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", s)
    s = re.sub(r"(?<![*\w])_([^_]+)_(?![*\w])", r"<em>\1</em>", s)
    return s


def features():
    txt = (ROOT / "README.md").read_text()
    out = []
    for m in re.finditer(r"<details><summary>(.*?)</summary>\n(.*?)</details>", txt, re.S):
        title = md_inline(re.sub(r"<[^>]+>", "", m.group(1)))
        body = m.group(2).strip()
        lead = ""
        for para in body.split("\n\n"):
            p = para.strip()
            if p and not p.startswith(("```", "|", "<", "-", "_Why")):
                lead = md_inline(" ".join(p.split("\n")))
                break
        out.append((title, lead))
    return out


def pygens():
    rows = []
    for f in sorted((ROOT / "PastaLean/PyGens").rglob("*.lean")):
        src = f.read_text()
        for m in re.finditer(r'@\[pygen "([A-Za-z]+)"\]', src):
            line = src.count("\n", 0, m.start()) + 1
            rows.append((m.group(1), str(f.relative_to(ROOT)), line))
    seen, out = set(), []
    for node, path, line in rows:
        if node not in seen:
            seen.add(node)
            out.append((node, path, line))
    return sorted(out)


def pyapi():
    groups = {}
    for f in sorted((ROOT / "PastaLean/PyAPI").rglob("*.lean")):
        rel = f.relative_to(ROOT / "PastaLean/PyAPI")
        group = str(rel.parent) if str(rel.parent) != "." else "Top level"
        doc = ""
        # Only module-level `/-! ... -/` docs: a plain `/- ... -/` is a declaration's.
        src = f.read_text()
        # The module header only: a `/-!` after the first declaration is a section marker.
        first = re.search(r"^(def|theorem|instance|abbrev|structure|inductive|class)\b",
                          src, re.M)
        head = src[:first.start()] if first else src
        m = re.search(r"/-!(.*?)-/", head, re.S)
        if m:
            text = m.group(1).strip()
            text = re.sub(r"^#+\s*", "", text)          # drop a leading `# Heading`
            text = text.split("\n\n")[0]
            if text.lstrip().startswith(("-", "*")):      # a bullet list is not a summary
                text = ""
            sentence = re.split(r"(?<=[a-z0-9`)])\.\s", " ".join(text.split()))[0]
            doc = md_inline(sentence.strip().rstrip("."))
        groups.setdefault(group, []).append(
            (rel.stem, str(f.relative_to(ROOT)), doc))
    return groups


if __name__ == "__main__":
    print(len(features()), "features;", len(pygens()), "generators;",
          sum(len(v) for v in pyapi().values()), "PyAPI modules in", len(pyapi()), "groups")
    for t, l in features()[:3]:
        print(" -", t, "|", l[:80])
