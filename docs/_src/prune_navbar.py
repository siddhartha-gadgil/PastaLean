"""Drop everything but our own libraries from the doc-gen4 sidebar.

The generated navbar lists every module in the import closure, Mathlib included,
which is both 1.3 MB and the wrong tree to show a reader of this project.
"""
import re
import sys
from pathlib import Path

path = Path(sys.argv[1])
keep = {f"./{lib}.html" for lib in sys.argv[2:]}
html = path.read_text()

start = html.index('<div class="module_list">') + len('<div class="module_list">')
end = html.index("</div>", html.rindex("</details>"))
body, kept = html[start:end], []

# Walk the top-level <details> siblings, tracking nesting so a library's subtree stays whole.
for m in re.finditer(r'<details class="nav_sect" data-path="([^"]+)">', body):
    if m.start() < len(body) and body.count("<details", 0, m.start()) != body.count("</details>", 0, m.start()):
        continue  # nested inside a library we are already deciding on
    depth, i = 0, m.start()
    while i < len(body):
        nxt = re.compile(r"</?details").search(body, i)
        depth += 1 if nxt.group().startswith("<d") else -1
        i = nxt.end()
        if depth == 0:
            break
    close = body.index(">", i) + 1
    if m.group(1) in keep:
        kept.append(body[m.start():close])

path.write_text(html[:start] + "".join(kept) + html[end:])
print(f"navbar: kept {len(kept)} libraries, {path.stat().st_size / 1024:.0f} KB")
