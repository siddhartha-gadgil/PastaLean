#!/usr/bin/env bash
# Build the generated API reference and stage it at docs/api/.
#
# doc-gen4 documents the whole import closure, so the raw build is ~1.4 GB and
# mostly Mathlib. This script keeps only PastaLean, Libraries and TypeInfer,
# prunes the sidebar and the search index to match, and rewrites links into the
# dropped modules so they point at the hosted Mathlib docs instead of 404ing.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BUILD="$ROOT/docbuild/.lake/build/doc"
OUT="$ROOT/docs/api"
MEM_GB="${PASTALEAN_MEM_GB:-64}"
EXTERNAL="https://leanprover-community.github.io/mathlib4_docs"

# Libraries whose declarations we publish. Everything else in the closure is dropped.
OURS=(PastaLean Libraries TypeInfer)

cd "$ROOT/docbuild"
if [ ! -f lake-manifest.json ]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4
fi
targets=()
for lib in "${OURS[@]}"; do targets+=("$lib:docs"); done
prlimit --as=$((MEM_GB << 30)) lake build "${targets[@]}"

[ -d "$BUILD" ] || { echo "no build output at $BUILD" >&2; exit 1; }

rm -rf "$OUT"
mkdir -p "$OUT"

# Shared assets, the search index and the landing page.
find "$BUILD" -maxdepth 1 -type f -exec cp {} "$OUT/" \;
for d in declarations find; do
  [ -e "$BUILD/$d" ] && cp -r "$BUILD/$d" "$OUT/"
done
for lib in "${OURS[@]}"; do
  cp -r "$BUILD/$lib" "$OUT/"
done

# Per-library index pages for libraries we did not publish.
KEEP="$(IFS='|'; echo "${OURS[*]}")"
find "$OUT" -maxdepth 1 -name '[A-Z]*.html' -regextype posix-extended \
  -not -regex ".*/($KEEP)\.html" -delete

python3 "$ROOT/scripts/prune-navbar.py" "$OUT/navbar.html" "${OURS[@]}"
python3 "$ROOT/scripts/prune-declaration-data.py" \
  "$OUT/declarations/declaration-data.bmp" "${OURS[@]}"

# Point links at modules we did not publish to the hosted Mathlib docs. doc-gen4
# writes them relative, with a `./` segment at the site root: `../.././Mathlib/…`.
find "$OUT" -name '*.html' -print0 | xargs -0 perl -pi -e \
  "s{\"(?:\\.\\.?/)+(?!(?:$KEEP)/)([A-Z][A-Za-z0-9_]*(?:/[^\"]*)?\\.html)}{\"$EXTERNAL/\$1}g"

touch "$ROOT/docs/.nojekyll"
echo "staged $(find "$OUT" -type f | wc -l) files, $(du -sh "$OUT" | cut -f1), at docs/api/"
