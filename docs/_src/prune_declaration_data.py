"""Cut the doc-gen4 search index down to the libraries we publish.

doc-gen4 indexes the whole import closure, so the raw declaration-data is ~67 MB
of mostly Mathlib. Keeping only our own declarations makes site search cover
exactly the published pages.
"""
import json
import sys
from pathlib import Path

path = Path(sys.argv[1])
ours = tuple(f"./{lib}/" for lib in sys.argv[2:])
data = json.loads(path.read_text())

decls = {n: d for n, d in data["declarations"].items() if d["docLink"].startswith(ours)}
mods = {n: m for n, m in data["modules"].items() if m["url"].startswith(ours)}
for m in mods.values():
    m["importedBy"] = [i for i in m["importedBy"] if i in mods]

def keep(table):
    out = {}
    for name, names in table.items():
        kept = [n for n in names if n in decls]
        if kept:
            out[name] = kept
    return out

path.write_text(json.dumps({
    "declarations": decls,
    "instances": keep(data["instances"]),
    "instancesFor": keep(data["instancesFor"]),
    "modules": mods,
}, separators=(",", ":")))
print(f"{len(decls)} declarations, {len(mods)} modules, {path.stat().st_size / 1048576:.1f} MB")
