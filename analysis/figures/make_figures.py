"""
analysis/figures/make_figures.py

Draw the figures of the paper as EPS files.

    python make_figures.py                  every figure
    python make_figures.py hopflax collapse the named figures only

Output goes to paper/figures, or to FIGURE_DIR when set; FIGURE_PREVIEW names a folder for
PNG previews.  The arrays behind the figures on the breaking time are filled first, in
FIGURE_WORKERS processes, and kept in FIGURE_CACHE (default analysis/figures/cache).  Every
value is a closed form or a deterministic quadrature at fixed time.

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import sys

import fig_anatomy
import fig_data
import fig_dynamics
import fig_overview
import fig_statistics

FIGURES = {
    "overview": fig_overview.overview,
    "admissible": fig_statistics.admissible,
    "realisation": fig_statistics.realisation,
    "cascade": fig_statistics.cascade,
    "hopflax": fig_dynamics.hopf_lax,
    "sawtooth": fig_dynamics.sawtooth,
    "anatomy": fig_anatomy.anatomy,
    "transition": fig_dynamics.transition,
    "collapse": fig_dynamics.collapse,
}


def main(names):
    unknown = [name for name in names if name not in FIGURES]
    if unknown:
        sys.exit("unknown figure %s; choose from %s" % (", ".join(unknown), ", ".join(FIGURES)))
    if not names or {"transition", "collapse"} & set(names):
        fig_data.fill()
    for name in names or FIGURES:
        print("%-12s %s" % (name, FIGURES[name]()))


if __name__ == "__main__":
    main(sys.argv[1:])
