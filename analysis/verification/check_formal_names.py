"""
analysis/verification/check_formal_names.py

Check that every Lean declaration named in the appendix of the paper that maps results to
declarations exists in the module that the table gives for it and belongs to the
declarations selected for the independent export.

The two tables of the appendix (numbered results, and statements in the running text) are
read from the LaTeX source; the abbreviated prefixes are expanded as the appendix explains.
The declarations of the library, with their modules, are listed by
scripts/ListDeclarations.lean.  scripts/check_kernel.sh passes the names of the same list to
the export that nanoda checks, so a name found in the list is also a root of that export.

Usage: python check_formal_names.py <appendix.tex> <declarations.tsv>

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import re
import sys

PREFIXES = {"S.": "HasScalingExponent.", "H.": "HasExponents.", "F.": "FluxAdmissible.",
            "A.": "Admissible.", "Y.": "IsHopfLaxSelection.", "P.": "PreshockData.",
            "C.": "CubeRootProfile.", "G.": "Similarity.PreshockSetting."}
TABLES = ("tab:index", "tab:text")


def table_rows(tex, label):
    start = tex.index(r"\label{" + label + "}")
    body = tex[start:tex.index(r"\end{longtable}", start)]
    body = body[body.index(r"\endfoot") + len(r"\endfoot"):]
    lines = [ln for ln in body.split("\n")
             if ln.strip() and not ln.strip().startswith("%")
             and not ln.strip().startswith(r"\addlinespace")]
    rows, current_file = [], None
    for row in re.split(r"\\\\\*?", "\n".join(lines)):
        row = " ".join(row.split())
        if not row:
            continue
        cells = row.split("&")
        if len(cells) != 3:
            raise ValueError(f"unexpected row in {label}: {row}")
        if cells[1].strip():
            current_file = cells[1].strip()
        for name in cells[2].split(","):
            name = name.strip().replace(r"\_", "_")
            if name:
                rows.append((current_file, name))
    return rows


def expand(name):
    for short, full in PREFIXES.items():
        if name.startswith(short):
            return "Intermittency." + full + name[len(short):]
    return "Intermittency." + name


def module_of(file):
    return "Intermittency." + file.replace("B/", "Burgers.").replace("/", ".")


def main(tex_path, tsv_path):
    tex = open(tex_path, encoding="utf-8").read()
    modules = {}
    for line in open(tsv_path, encoding="utf-8"):
        line = line.rstrip("\n")
        if "\t" in line:
            name, module = line.split("\t")
            modules[name] = module
    failures, total, distinct = [], 0, set()
    for label in TABLES:
        rows = table_rows(tex, label)
        total += len(rows)
        for file, short in rows:
            full = expand(short)
            distinct.add(full)
            expected = module_of(file)
            if full not in modules:
                failures.append(f"missing: {full}")
            elif modules[full] != expected:
                failures.append(f"{full} is in {modules[full]}, the table says {expected}")
    for f in failures:
        print("FAIL ", f)
    print(f"-- Appendix tables: {total} names ({len(distinct)} distinct) checked against "
          f"{len(modules)} declarations, {len(failures)} failures")
    return failures


if __name__ == "__main__":
    sys.exit(1 if main(sys.argv[1], sys.argv[2]) else 0)
