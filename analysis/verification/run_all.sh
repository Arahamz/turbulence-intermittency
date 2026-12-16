#!/bin/sh
# analysis/verification/run_all.sh
#
# Runs every verification script and writes one log per script to logs/, or to the folder
# given as the first argument. The scripts evaluate explicit formulas deterministically, in
# 30-digit arithmetic with mpmath and sympy.
# check_formal_names.py compares the two tables of Appendix B of the paper
# (paper/sections/appB-map.tex) with the declarations of the compiled library, listed by
# scripts/ListDeclarations.lean; it is skipped when that list (the file named by
# DECLARATIONS, default ../../declarations.tsv) is absent.
#
#   sh run_all.sh [log folder] [processes]
#
# The default is 4 processes; the whole run takes about an hour with 4 and a quarter of an
# hour with 16.
#
# Author: Arash Hamzehloo, ETH Zurich, 2026
set -u
cd "$(dirname "$0")"
logs="${1:-logs}"
workers="${2:-4}"
mkdir -p "$logs"
status=0

run() {
    name="$1"
    shift
    if python3 "$name.py" "$@" > "$logs/$name.log" 2>&1; then
        echo "$name: $(tail -n 1 "$logs/$name.log")"
    else
        echo "$name: FAILED, see $logs/$name.log"
        status=1
    fi
}

run check_running_text
run check_realisation "$workers"
run check_similarity "$workers"
run check_breaking_time "$workers"

declarations="${DECLARATIONS:-../../declarations.tsv}"
if [ -f "$declarations" ]; then
    run check_formal_names ../../paper/sections/appB-map.tex "$declarations"
else
    echo "check_formal_names: skipped; run 'lake env lean scripts/ListDeclarations.lean > declarations.tsv' at the repository root first"
fi
exit $status
