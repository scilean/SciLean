#!/usr/bin/env bash
# Assemble the static site into `_site/`:
#   /             site/index.html           (landing page)
#   /comparison/  docs/index.html           (generated from comparison.json)
#   /api/         docbuild/.lake/build/doc  (doc-gen4 output, if built)
# Usage: scripts/build_site.sh [--no-api]
set -euo pipefail
cd "$(dirname "$0")/.."

python3 scripts/comparison_site.py > /dev/null

rm -rf _site
mkdir -p _site/comparison
cp site/index.html _site/index.html
cp docs/index.html _site/comparison/index.html
touch _site/.nojekyll

if [ "${1:-}" != "--no-api" ]; then
  if [ -d docbuild/.lake/build/doc ]; then
    cp -r docbuild/.lake/build/doc _site/api
  else
    echo "no docbuild/.lake/build/doc: run 'cd docbuild && lake build SciLeanReborn:docs' first (or pass --no-api)" >&2
    exit 1
  fi
fi
echo "site in $(pwd)/_site"
