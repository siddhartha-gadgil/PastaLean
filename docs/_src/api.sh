#!/usr/bin/env bash
# Build the generated API reference into the directory given as $1.
#
# doc-gen4 documents the whole import closure, so the raw build is ~1.4 GB and
# mostly Mathlib. This script keeps only PastaLean, Libraries and TypeInfer,
# prunes the sidebar and the search index to match, and rewrites links into the
# dropped modules so they point at the hosted Mathlib docs instead of 404ing.
#
# doc-gen4 works in two stages: `single`, run once per module, fills a SQLite
# database, and `fromDb` renders every page out of it. Only the first stage is
# expensive — it costs about 1.5 s a module, and the closure holds 8,700 Mathlib
# modules, so filling the database from nothing takes over an hour, while
# rendering all 11,877 pages from a full one takes half a minute.
#
# Lake's `:docs` facet rebuilds the whole closure whenever its dependency traces
# miss, which on CI they do. So when the database is already there, this script
# drives doc-gen4 itself and runs `single` only for our own ~220 modules. The
# database still holds every Mathlib declaration, so links into Mathlib are
# generated exactly as before and the rewrite below still finds them. Only when
# there is no database at all — a toolchain or Mathlib bump — does it fall back
# to the facet and pay the full cost once.
set -euo pipefail

SRC="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SRC/../.." && pwd)"
BUILDDIR="$ROOT/docbuild/.lake/build"
BUILD="$BUILDDIR/doc"
DB="$BUILDDIR/api-docs.db"
DOCGEN="$ROOT/.lake/packages/doc-gen4/.lake/build/bin/doc-gen4"
OUT="${1:?usage: api.sh <output-dir>}"
MEM_GB="${PASTALEAN_MEM_GB:-64}"
# Each `single` maps the Mathlib environment, so keep the fan-out modest.
JOBS="${PASTALEAN_DOCGEN_JOBS:-4}"
EXTERNAL="https://leanprover-community.github.io/mathlib4_docs"

# Libraries whose declarations we publish. Everything else in the closure is dropped.
OURS=(PastaLean Libraries TypeInfer)

cd "$ROOT/docbuild"
if [ ! -f lake-manifest.json ]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4
fi

run() { prlimit --as=$((MEM_GB << 30)) "$@"; }

if [ -s "$DB" ]; then
  run lake build doc-gen4/doc-gen4:exe "${OURS[@]}"

  # `single` wants the module's own source URI; the package facet gives the base
  # it is built from, and all three libraries sit at the package root.
  base="$(run lake query PastaLean:srcUri | tail -1)"

  : > "$BUILDDIR/our-modules.txt"
  for lib in "${OURS[@]}"; do
    run lake query "$lib:modules" | grep . >> "$BUILDDIR/our-modules.txt"
  done
  sort -u -o "$BUILDDIR/our-modules.txt" "$BUILDDIR/our-modules.txt"
  echo "refreshing $(grep -c . "$BUILDDIR/our-modules.txt") modules in $DB"

  DOCGEN="$DOCGEN" BUILDDIR="$BUILDDIR" MEM_GB="$MEM_GB" base="$base" \
    xargs -a "$BUILDDIR/our-modules.txt" -P "$JOBS" -I{} -- \
      sh -c 'exec lake env prlimit --as=$((MEM_GB << 30)) "$DOCGEN" single \
               --build "$BUILDDIR" "$1" api-docs.db \
               "$base/$(printf %s "$1" | tr . /).lean"' sh {}

  run lake env "$DOCGEN" fromDb --build "$BUILDDIR" \
    --manifest "$BUILDDIR/doc-manifest.json" "$DB" "${OURS[@]}"
else
  echo "no $DB: filling it from the whole import closure, which is slow" >&2
  targets=()
  for lib in "${OURS[@]}"; do targets+=("$lib:docs"); done
  run lake build "${targets[@]}"
fi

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

python3 "$SRC/prune_navbar.py" "$OUT/navbar.html" "${OURS[@]}"
python3 "$SRC/prune_declaration_data.py" \
  "$OUT/declarations/declaration-data.bmp" "${OURS[@]}"

# Point links at modules we did not publish to the hosted Mathlib docs. doc-gen4
# writes them relative, with a `./` segment at the site root: `../.././Mathlib/…`.
find "$OUT" -name '*.html' -print0 | xargs -0 perl -pi -e \
  "s{\"(?:\\.\\.?/)+(?!(?:$KEEP)/)([A-Z][A-Za-z0-9_]*(?:/[^\"]*)?\\.html)}{\"$EXTERNAL/\$1}g"

echo "staged $(find "$OUT" -type f | wc -l) files, $(du -sh "$OUT" | cut -f1), at $OUT"
