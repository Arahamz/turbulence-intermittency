#!/usr/bin/env bash
# scripts/check_kernel.sh
#
# Re-checks the compiled library with type checkers that do not depend on Lean's
# elaborator. leanchecker and leanchecker-paranoid replay the declarations of each module
# of the library through the Lean kernel. lean4export (leanexport) then writes the named
# declarations of the library, together with everything they depend on, to an export
# file, and nanoda, an independent implementation of Lean's type theory, checks that file
# and reports the axioms it meets. All three tools ship with the Lean toolchain named in
# lean-toolchain.
#
# Run from the repository root after `lake build`:
#   bash scripts/check_kernel.sh [output directory]
# The default output directory is kernel-check/. A leanchecker process needs about 7 GB
# of memory and the export about 7 GB; the steps run one after another. Set NANODA_THREADS
# to change the number of threads used by nanoda (default 4).
#
# Author: Arash Hamzehloo, ETH Zurich, 2026
set -euo pipefail

out="${1:-kernel-check}"
threads="${NANODA_THREADS:-4}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
bin="$(dirname "$(elan which lean)")"

modules=$(sed -n 's/^public import \(Intermittency\..*\)$/\1/p' Intermittency.lean)
for mod in $modules; do
  for checker in leanchecker leanchecker-paranoid; do
    if ! lake env "$checker" "$mod" > "$out/$checker.$mod.log" 2>&1; then
      echo "$checker failed on $mod; see $out/$checker.$mod.log" >&2
      exit 1
    fi
  done
  echo "leanchecker, leanchecker-paranoid: $mod ok"
done

lake env lean scripts/ListDeclarations.lean > "$out/declarations.tsv"
cut -f1 "$out/declarations.tsv" > "$out/names.txt"
echo "declarations listed: $(wc -l < "$out/names.txt")"

# shellcheck disable=SC2046
lake env leanexport Intermittency -- $(cat "$out/names.txt") > "$out/export.ndjson"
cat > "$out/nanoda.json" <<JSON
{
  "export_file_path": "$out/export.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": $threads,
  "print_success_message": true
}
JSON
"$bin/nanoda_bin" "$out/nanoda.json" | tee "$out/nanoda.log"
