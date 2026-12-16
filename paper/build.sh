#!/bin/sh
# paper/build.sh
#
# Compiles main.tex to main.pdf with pdfLaTeX and BibTeX through latexmk. The figures are
# drawn as EPS files; pdfLaTeX reads their PDF copies in figures/, which the script makes with
# epstopdf when a copy is missing or older than its EPS file, and always after --figures or
# with FORCE_PDFS=1. With FORCE_PDFS=1, latexmk also compiles even if main.pdf seems up to
# date, so that main.fls records the files read (package.sh uses this). The arXiv archive uses
# the same PDF figures and includes main.bbl. The text of the paper is in sections/, and
# main.tex inputs it. Before compiling, the script checks that the Lean statements reproduced
# in sections/appC-lean.tex agree with the sources in ../Intermittency and that every non-ASCII
# character in them has a listings translation.
#
#   sh build.sh              compile with the figures in figures/
#   sh build.sh --figures    redraw the figures first (Python, see ../analysis/README.md)
#
# Needs TeX Live (pdflatex, bibtex, latexmk, epstopdf and the newtx fonts), Ghostscript and
# mktemp on PATH, and python3 for the listings check. Redrawing the figures also needs latex
# and dvips (see ../analysis/README.md).
#
# Author: Arash Hamzehloo, ETH Zurich, 2026
set -eu
cd "$(dirname "$0")"

python3 - <<'PY'
from pathlib import Path
import re

source = Path("sections", "appC-lean.tex").read_text(encoding="utf-8")
headers = re.findall(r"\\begin\{lstlisting\}\n(.*?)\n\\end\{lstlisting\}", source, re.S)
if not headers or len(headers) != source.count(r"\begin{lstlisting}"):
    raise SystemExit("Could not read all Lean listings")
used = {c for h in headers for c in h if not c.isascii()}
table = source.split(r"\lstset{", 1)[1].split("\n}", 1)[0]
mapped = set(re.findall(r"\{([^\x00-\x7f])\}\{\{\$", table))
if used - mapped:
    raise SystemExit("Missing listings mappings for " + repr(sorted(used - mapped)))
library = Path("..", "Intermittency")
modules = [p.read_text(encoding="utf-8") for p in library.rglob("*.lean")]
if not modules:
    raise SystemExit("Lean sources not found in " + str(library))
for header in headers:
    if not any(header + tail in text for text in modules for tail in (" :=", " where", "\n\n")):
        raise SystemExit("Lean header differs from source for " + header.split()[1])
print("Checked", len(headers), "listings and", len(used), "Unicode characters")
PY

if [ "${1:-}" = "--figures" ]; then
    (cd ../analysis/figures && FIGURE_DIR="$OLDPWD/figures" PYTHONHASHSEED=0 python3 make_figures.py)
fi

# A PDF copy is replaced only after its conversion succeeded; a failed conversion leaves no
# temporary file behind.
force=${FORCE_PDFS:-0}
[ "${1:-}" = "--figures" ] && force=1
for eps in figures/*.eps; do
    [ -f "$eps" ] || { echo "no EPS figures in figures/" >&2; exit 1; }
    pdf="${eps%.eps}.pdf"
    if [ "$force" = 1 ] || [ ! -s "$pdf" ] || [ "$eps" -nt "$pdf" ]; then
        (
            tmp=$(mktemp "$pdf.XXXXXX")
            trap 'rm -f "$tmp"' 0
            trap 'exit 1' HUP INT TERM
            epstopdf --outfile="$tmp" "$eps"
            [ -s "$tmp" ] || exit 1
            mv -f "$tmp" "$pdf"
        )
    else
        [ "$?" -eq 1 ] || exit 1
    fi
done

if [ "$force" = 1 ]; then
    latexmk -pdf -g -recorder -halt-on-error -interaction=nonstopmode main.tex
else
    latexmk -pdf -recorder -halt-on-error -interaction=nonstopmode main.tex
fi
