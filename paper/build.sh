#!/usr/bin/env bash
# Build the PDF from the TeX source, the generated tables and the figures.
#   build.sh            tables and PDF
#   build.sh --figures  draw the figures first (needs landscape.json and align.json)
set -euo pipefail
cd "$(dirname "$0")"
if [ "${1:-}" = "--figures" ]; then
  uv run --no-project --with matplotlib --with numpy --with scipy python -B figures.py
fi
uv run --no-project python -B tables.py >/dev/null
NAME=schur-six-538
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
for _ in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$WORK" "$NAME.tex" >/dev/null || {
    tail -40 "$WORK/$NAME.log" >&2; exit 1; }
done
grep -n -E "Overfull|Missing character|undefined|multiply" "$WORK/$NAME.log" >&2 || true
cp "$WORK/$NAME.pdf" "$NAME.pdf"
pdfinfo "$NAME.pdf" | grep Pages
