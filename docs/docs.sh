#!/bin/sh
# Build the documentation site. Nothing it writes is committed: every producer's
# output is collected under $OUT (_site/), which .gitignore holds, and CI deploys
# that directory to GitHub Pages.
#
#   docs/docs.sh build      all three producers
#   docs/docs.sh serve [t]  build (or just t), then serve $OUT on localhost and
#                           rebuild on every change; the open page reloads itself.
#                           `serve site` is the fast loop. WATCH=0 to build once.
#   docs/docs.sh site       the hand-written Verso pages only
#   docs/docs.sh api        the generated API reference only (slow)
#   docs/docs.sh blog       the standalone blog post only
#
# Only the first run is slow (Mathlib); Lake is incremental afterwards, so a
# one-page prose edit followed by `docs/docs.sh site` is seconds.
set -eu

DOCS=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(CDPATH= cd -- "$DOCS/.." && pwd)
SRC=$DOCS/_src
OUT=${PASTALEAN_DOCS_OUT:-$ROOT/_site}
WORK=$ROOT/.docs-build
PORT=${PORT:-8000}

# Virtual-memory cap for Lean (address space, not resident memory). 64 GB is the floor: below it
# Lean cannot create threads. The default is 128 because `TypeInfer.Theorem`, which the proved-about
# pages import, elaborates with `maxHeartbeats 0` and exceeds 64 on a many-core machine.
MEM_GB=${PASTALEAN_MEM_GB:-128}
[ "$MEM_GB" -ge 64 ] 2>/dev/null || MEM_GB=64

die() { printf '%s: %s\n' "docs.sh" "$*" >&2; exit 1; }
step() { printf '==> %s\n' "$*"; }

require() {
  command -v "$1" >/dev/null 2>&1 || die "$1 is not on PATH. $2"
}

require lake "Install the Lean toolchain with elan, then re-run from the repository."

# Python: plain python3 if there is one, otherwise the uv venv.
if command -v python3 >/dev/null 2>&1; then
  PY=python3
elif command -v uv >/dev/null 2>&1; then
  PY="uv run python3"
else
  die "neither python3 nor uv is on PATH. Install one; the docs scripts are stdlib-only."
fi

if command -v prlimit >/dev/null 2>&1; then
  lake_run() { prlimit --as=$((MEM_GB << 30)) lake "$@"; }
else
  lake_run() { lake "$@"; }
fi

build_site() {
  mkdir -p "$OUT" "$WORK"
  step "site: indexing docs/Docs (manifest.py)"
  $PY "$SRC/manifest.py"
  step "site: elaborating the Verso pages (lake build site)"
  (cd "$ROOT" && lake_run build site)
  step "site: rendering them (lake exe site)"
  rm -rf "$WORK/verso"
  mkdir -p "$WORK/verso"
  (cd "$ROOT" && lake_run exe site --output "$WORK/verso")
  step "site: lifting the rendered content and hover assets back out"
  $PY "$SRC/from_verso.py" "$WORK/verso"
  step "site: generating pages into $OUT"
  $PY "$SRC/build.py" --output "$OUT"
  touch "$OUT/.nojekyll"
}

build_api() {
  mkdir -p "$OUT"
  step "api: doc-gen4 over PastaLean, Libraries and TypeInfer (slow on a cold build)"
  PASTALEAN_MEM_GB=$MEM_GB "$SRC/api.sh" "$OUT/api"
  touch "$OUT/.nojekyll"
}

build_blog() {
  step "blog: rendering the standalone post"
  mkdir -p "$OUT/resources/blog"
  $PY "$DOCS/resources/blog/build_site.py" --out "$OUT/resources/blog/index.html"
}

# Everything `serve` watches. The build's own outputs are excluded, or a rebuild would
# retrigger itself: sections/, assets/verso/ and the manifest are all generated.
fingerprint() {
  find "$DOCS/Docs" "$SRC" "$DOCS/assets" "$DOCS/resources/blog" -type f \
    ! -path '*/__pycache__/*' ! -path "$SRC/sections/*" ! -path "$DOCS/assets/verso/*" \
    -exec stat -c '%n %Y' {} + 2>/dev/null | sort | cksum
}

build_target() {
  _build_one "$@"
  touch "$OUT/.build-stamp"
}

_build_one() {
  case "$1" in
    site) build_site ;;
    api) build_api ;;
    blog) build_blog ;;
    build) build_site; build_api; build_blog ;;
    *) die "unknown target '$1'. Try: build | site | api | blog" ;;
  esac
}

case "${1:-build}" in
  build) build_target build; step "done: $OUT" ;;
  site)  build_target site;  step "done: $OUT" ;;
  api)   build_target api;   step "done: $OUT/api" ;;
  blog)  build_target blog;  step "done: $OUT/resources/blog" ;;
  serve)
    # `serve site` rebuilds the pages only, which is the fast editing loop.
    target=${2:-build}
    build_target "$target"
    step "serving $OUT at http://localhost:$PORT/ (Ctrl-C to stop)"
    $PY "$SRC/serve.py" --directory "$OUT" --port "$PORT" &
    server=$!
    trap 'kill $server 2>/dev/null || true; exit 0' INT TERM
    if [ "${WATCH:-1}" = "0" ]; then
      wait $server
    else
      step "watching docs/ for changes; the open page reloads itself when a build lands"
      seen=$(fingerprint)
      while kill -0 $server 2>/dev/null; do
        sleep "${WATCH_INTERVAL:-2}"
        now=$(fingerprint)
        [ "$now" = "$seen" ] && continue
        step "change detected: rebuilding '$target'"
        build_target "$target" || step "build FAILED; still serving the last good output"
        seen=$(fingerprint)
        step "serving $OUT at http://localhost:$PORT/"
      done
    fi
    ;;
  -h|--help|help)
    sed -n "2,15p" "$0" | sed 's/^# \{0,1\}//'
    ;;
  *) die "unknown subcommand '$1'. Try: build | serve | site | api | blog" ;;
esac
