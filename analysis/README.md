# Figures, quoted numbers and numerical checks

Author: Arash Hamzehloo, ETH Zurich, 2026

The Python code in this folder draws the figures of the paper and prints the numbers that
the paper quotes. It also checks the explicit examples and the quoted values independently in
30-digit arithmetic. The Lean library proves the mathematical statements of the paper, apart
from results quoted from other work. These scripts add an independent numerical check of its
examples and numbers.

Every value is a closed form or a deterministic evaluation of an explicit formula at a fixed
time. Bisection gives the foot of a characteristic in the Hopf–Lax formula, and quadrature
gives the integrals in one variable. Finite differences in the separation give the local
exponents.

## Requirements

Python 3.11 or later with the packages of `requirements.txt` (tested with Python 3.12 and
3.14, NumPy 2.5.5, Matplotlib 3.11.2, mpmath 1.3.0 and SymPy 1.14.0). LaTeX typesets the
labels of the figures in the Times fonts of the text. Hence `latex`, `dvips` and Ghostscript
must be on the path, with the `newtx` fonts.

```
python3 -m pip install -r requirements.txt
```

## Figures

`figures/make_figures.py` writes the nine figures as EPS files to `paper/figures`, or to the
folder named by `FIGURE_DIR`. `FIGURE_PREVIEW` names a folder for PNG previews.
`paper/build.sh` converts the EPS files in `paper/figures` to the PDF copies that pdfLaTeX
reads.

```
cd figures
python3 make_figures.py                 # all figures
python3 make_figures.py hopflax         # one figure
```

| File | Figure | Content |
| --- | --- | --- |
| `fig_overview.py` | 1 | the results and the settings in which they hold |
| `fig_statistics.py` | 2, 3, 4 | admissible exponents, the constructed family, cascades |
| `fig_dynamics.py` | 5, 6, 8, 9 | Hopf–Lax solution, sawtooth, exponents through the breaking time, similarity |
| `fig_anatomy.py` | 7 | where the structure functions at the breaking time come from |
| `fig_data.py` | 8, 9 | the arrays of structure functions behind Figures 8 and 9 |
| `burgers.py` | 5 to 9 | Hopf–Lax velocity for periodic potentials and its structure functions |
| `spectra.py` | 1 to 4 | model exponents and amplitude moments |
| `style.py` | all | fonts, colours, line widths and the EPS writer |
| `quoted_values.py` | none | prints every number that the paper quotes from these evaluations |

Besides black and grey, the figures use four hues: blue, violet, green and orange. These
hues stay distinct for readers with colour-vision deficiencies, and no element is
transparent. The arrays of `fig_data.py`, some ten thousand quadratures, are the slow part.
They are computed in `FIGURE_WORKERS` processes (default eight) and cached in
`figures/cache`, which can be deleted at any time. The other figures take a few seconds each.

## Numerical checks

`verification/run_all.sh` runs the scripts below and writes their logs to
`verification/logs`. The logs of the run reported in the paper are kept there.

```
cd verification
sh run_all.sh logs 8                    # log folder and number of processes
```

| Script | What it checks |
| --- | --- |
| `check_realisation.py` | Section 3: moments of the amplitude, the four-point variable, the exact tail law and its examples, exact power laws and Bernstein functions, and the local exponents quoted in Sections 3.3 and 8.2 |
| `check_breaking_time.py` | Section 7: the cube-root singularity, the exponents at the breaking time with their limits for three potentials, the measure of steep gradients, Table 2 and the quoted local exponents |
| `check_similarity.py` | Sections 7.4 and 7.5: continuity in time, the profiles of the cubic normal form, the similarity functions and the quoted differences and exponents |
| `check_running_text.py` | Proposition 6.11 and the numbers and formulae quoted in the running text, the remarks and the captions |
| `check_formal_names.py` | that every declaration named in the two tables of Appendix B exists in the module given there and belongs to the declarations selected for the independent export |
| `hp_common.py` | shared multiple-precision routines |

`check_formal_names.py` needs the list of declarations of the compiled library. The command
`lake env lean scripts/ListDeclarations.lean > declarations.tsv` writes it at the repository
root, and `run_all.sh` skips this check when the list is absent. `scripts/check_kernel.sh`
writes the same list and passes its names to the export that nanoda checks.
