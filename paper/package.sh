#!/bin/sh
# paper/package.sh
#
# Builds the arXiv source archive arxiv_submission.zip. The archive holds only the files that
# compile the paper: main.tex, title.tex, macros.tex, the section files and PDF figures that
# pdfLaTeX reads, refs.bib and main.bbl. arXiv reads main.bbl; Overleaf runs BibTeX on
# refs.bib. On arXiv, the processor to choose is pdflatex. The Lean library, the analysis code
# and the logs are in the repository and are not part of the archive.
#
# The script compiles the paper first (build.sh, with fresh PDF copies of the figures and a
# forced compilation) and takes the section files and figures from the file record of that
# compilation (main.fls). Then it compiles the staged files twice, each time in an empty
# folder. The first test runs pdfLaTeX three times with main.bbl and without shell escape,
# with the options of arXiv's pdflatex processor. The second runs pdfLaTeX and BibTeX through
# latexmk under the job name "output", as Overleaf does. The script refuses to write the
# archive if a compilation stops, leaves an undefined citation or reference, or reports a
# BibTeX problem, if the arXiv compilation gives a page count other than that of main.pdf, or
# if a staged file name, file or figure metadata contains a common form of machine path, the
# name of the user account or an e-mail address other than the author's.
#
#   sh package.sh
#
# Needs what build.sh needs, plus zip and pdfinfo.
#
# Author: Arash Hamzehloo, ETH Zurich, 2026
set -eu
cd "$(dirname "$0")"
paper="$(pwd)"
rm -f arxiv_submission.zip main.fls         # a failed run leaves no archive behind

FORCE_PDFS=1 sh build.sh

stage="$(mktemp -d)"
trap 'rm -rf "$stage"' EXIT
src="$stage/source"
mkdir -p "$src/sections" "$src/figures"

# The top-level files, then the section files and figures that the compilation read.
cp main.tex title.tex macros.tex refs.bib main.bbl "$src/"
[ -s main.fls ] || { echo "main.fls is missing: build.sh did not record the files it read"; exit 1; }
for file in sections/*.tex figures/*.pdf; do
    if grep -Fqx -e "INPUT $file" -e "INPUT ./$file" -e "INPUT $paper/$file" main.fls; then
        case "$file" in
            figures/*.pdf)
                [ -f "${file%.pdf}.eps" ] \
                    || { echo "no EPS source for $file, so it may be out of date"; exit 1; }
                ;;
        esac
        cp "$file" "$src/$file"
    else
        [ "$?" -eq 1 ] || exit 1
        echo "not packaged, not read by LaTeX: $file"
    fi
done
[ -n "$(ls "$src/sections")" ] && [ -n "$(ls "$src/figures")" ] \
    || { echo "no section files or no figures staged"; exit 1; }

# No machine paths, no user name and no e-mail address other than the author's, in the file
# names and in the files. For a PDF figure, its metadata is read through pdfinfo: the document
# information, any custom fields and the XMP metadata, where Ghostscript records titles and
# file names. The XMP text is also decoded as XML, with its namespace declarations, so that
# character references cannot hide a match. A diagnostic from pdfinfo, malformed XMP, or a
# metadata stream that pdfinfo cannot show stops the script. The compressed drawing data is
# not read: it can match the patterns by chance.
user=${USER:-$(id -un)} || exit 1
python3 - "$src" "$user" <<'EOF'
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from io import BytesIO
from pathlib import Path

root, user = Path(sys.argv[1]), sys.argv[2].encode()
if not user:
    sys.exit("the name of the user account is unknown")
author = b"ahamzehlo@ethz.ch"
mail = re.compile(rb"[\w.%+-]+(?:'[\w.%+-]+)*@[\w.-]+\.[A-Za-z]{2,}")
paths = [b"/" + name + b"/" for name in (b"home", b"Users", b"tmp", b"opt")]
paths.append(bytes(Path.home()) + b"/")
# File URLs are matched before the backslashes of TeX become slashes, so that "file:\texttt"
# is not one. A Windows path is a drive letter followed by a user folder or by a path to a file
# whose extension starts with a letter; a path with spaces needs a folder and an extension of
# two to five characters. Doubled separators and the escaped colon of bibliography entries
# ("D\:") count as well. TeX such as "u:\Omega\to X" or "$a:\,0.5$" has no such file name and
# is not taken for a path.
file_url = re.compile(rb"(?i)(?<![\w.+-])file:/")
drive = re.compile(rb"(?i)(?<![\w.+-])[a-z]:/+(?:users/|"
                   rb"[^/:\r\n{}$%]+/[^:\r\n{}$%]+\.[a-z][a-z0-9]{1,4}(?!\w)|"
                   rb"(?:[^/\s{}$%]+/+)*[^/\s{}$%]+\.[a-z][a-z0-9]{0,4}(?!\w))")


def pdf_info(path, *options):
    result = subprocess.run(["pdfinfo", *options, str(path)], capture_output=True, check=True)
    if result.stderr.strip():
        sys.exit(f"pdfinfo reported a problem with {path.name}")
    return result.stdout


def pdf_metadata(path):
    report = pdf_info(path)
    fields = pdf_info(path, "-custom")
    xmp = pdf_info(path, "-meta")
    stream = re.search(rb"(?m)^Metadata Stream:[ \t]+(yes|no)$", report)
    if not stream or (stream[1] == b"yes") != bool(xmp.strip()):
        sys.exit(f"could not verify the metadata of {path.name}")
    parts = [report, fields, xmp]
    if xmp.strip():
        # Namespace declarations are not attributes in ElementTree; the start-ns events give
        # their decoded URIs.
        try:
            events = ET.iterparse(BytesIO(xmp.strip()), events=("start-ns",))
            parts += [uri.encode() for _, (_, uri) in events]
            tree = events.root
        except ET.ParseError:
            sys.exit(f"malformed XMP metadata in {path.name}")
        for element in tree.iter():
            parts += [(element.text or "").encode(), (element.tail or "").encode()]
            parts += [value.encode() for value in element.attrib.values()]
    return b"\n".join(parts)


found = []
for path in sorted(root.rglob("*")):
    if not path.is_file():
        continue
    if path.suffix == ".pdf":
        data = pdf_metadata(path)
    else:
        data = re.sub(rb"(?m)^[ \t]*%+", b"", path.read_bytes())   # comment markers
    data = bytes(path.relative_to(root)) + b"\n" + data
    other = set(mail.findall(data)) - {author}
    data = data.replace(author, b"").replace(b"github.com/Arahamz/turbulence-intermittency", b"")
    slashes = data.replace(b"\\:", b":").replace(b"\\", b"/")
    if (other or file_url.search(data) or drive.search(slashes)
            or any(item in slashes for item in paths)
            or re.search(rb"(?<!\w)" + re.escape(user) + rb"(?!\w)", data)):
        found.append(str(path.relative_to(root)))
if found:
    sys.exit("these files contain a machine path, the user name or an e-mail address other "
             "than the author's: " + ", ".join(found))
EOF

# A log passes if it exists and matches none of the patterns. A read error also fails.
check_log() {
    [ -s "$1" ] || { echo "missing or empty log: $1"; exit 1; }
    if grep -nE "$2" "$1"; then
        echo "the staged source does not compile cleanly ($1)"
        exit 1
    else
        [ "$?" -eq 1 ] || exit 1
    fi
}

# A compilation passes if its final log reports no error, no undefined citation or reference,
# no repeated label or link target, no link to a missing target, no float too large for its
# page and no request to rerun ("Rerun to get" or "Rerun LaTeX"), and if its reference list
# has at least one entry. TeX can wrap a long message in its log; the warning about a repeated
# link target is therefore matched by its start and by its end.
clean() {
    check_log "$1" "^! |Warning: (Citation|Reference)|There were undefined|multiply.defined|Rerun (to get|LaTeX)|destination with the same identifier|duplicate ignored|pdfTeX warning [(]dest[)]|Float too large"
    grep -q '^\\bibitem[[:space:]]*[[{]' "${1%.log}.bbl" \
        || { echo "no reference list in ${1%.log}.bbl"; exit 1; }
}

page_count() {
    report=$(LC_ALL=C pdfinfo "$1") || return 1
    printf '%s\n' "$report" | awk '$1 == "Pages:" && $2 ~ /^[1-9][0-9]*$/ {n = $2}
                                   END {if (!n) exit 1; print n}'
}

# arXiv with its pdflatex processor: pdfLaTeX three times with main.bbl, without BibTeX and
# without shell escape, with the options of arXiv's log. With -file-line-error, an error line
# starts with the file name and line number instead of "!", so the log is also checked for
# that form.
arxiv="$stage/arxiv"
mkdir "$arxiv"
cp -R "$src/." "$arxiv/"
(
    cd "$arxiv"
    for pass in 1 2 3; do
        pdflatex -no-shell-escape -interaction=batchmode -recorder -no-parse-first-line \
            -file-line-error main.tex > /dev/null \
            || { tail -n 30 main.log; echo "the arXiv compilation failed"; exit 1; }
    done
    clean main.log
    check_log main.log "^[^ ]+:[0-9]+: "
)
staged=$(page_count "$arxiv/main.pdf") || exit 1
built=$(page_count main.pdf) || exit 1
[ "$staged" = "$built" ] || { echo "page count $staged differs from main.pdf ($built)"; exit 1; }

# Overleaf: pdfLaTeX and BibTeX through latexmk under the job name "output".
overleaf="$stage/overleaf"
mkdir "$overleaf"
cp -R "$src/." "$overleaf/"
(
    cd "$overleaf"
    latexmk -pdf -jobname=output -interaction=nonstopmode -halt-on-error main.tex > latexmk.log 2>&1 \
        || { tail -n 30 latexmk.log; echo "the Overleaf compilation failed"; exit 1; }
    clean output.log
    check_log output.blg "^(Warning|I couldn.t|I found no|Repeated entry)|error message"
)
overleaf_pages=$(page_count "$overleaf/output.pdf") || exit 1

# Count the warnings and bad boxes that remain in each final log.
remaining() { grep -cE "Warning|^Overfull|^Underfull" "$1" || true; }

(cd "$src" && zip -MM -qrX "$paper/arxiv_submission.zip" .) \
    || { rm -f arxiv_submission.zip; echo "could not write arxiv_submission.zip"; exit 1; }
echo "arxiv_submission.zip: $(cd "$src" && find . -type f | wc -l) files;" \
    "arXiv compilation $staged pages," \
    "warnings and bad boxes: $(remaining "$arxiv/main.log");" \
    "Overleaf compilation $overleaf_pages pages," \
    "warnings and bad boxes: $(remaining "$overleaf/output.log")"
