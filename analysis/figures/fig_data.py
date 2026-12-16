"""
analysis/figures/fig_data.py

The arrays behind the figures on the breaking time: structure functions of the Hopf--Lax
velocity for the cosine potential on grids of time and scale, their logarithmic slopes,
and the similarity functions of the cubic normal form.  Every entry is a deterministic
quadrature at a fixed time (module burgers); entries are evaluated in parallel processes
and stored in the cache folder of module style.

    python fig_data.py          fill the cache (FIGURE_WORKERS processes, default 8)

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import os
from multiprocessing import Pool

import numpy as np

import burgers
from style import cached

WORKERS = int(os.environ.get("FIGURE_WORKERS", min(8, os.cpu_count() or 1)))

# The plane of time and scale (local exponent of S_4).
MAP_TIMES = np.unique(np.r_[np.linspace(.8, 1.2, 81), 1 - np.geomspace(1e-5, .03, 36),
                            1 + np.geomspace(1e-5, .03, 36), 1.0])
MAP_STEP = 10**.1
MAP_SCALES = np.geomspace(1e-6/MAP_STEP, 1e-1*MAP_STEP, 53)

# Local exponents of S_4 against the scale at seven times.
SERIES_TIMES = (.5, .9, .97, 1.0, 1.03, 1.1, 2.0)
SERIES_SCALES = np.geomspace(1e-6, .2, 49)

# Local-exponent estimates at l = 1e-5 before, at and after breaking.
ORDERS = (.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0)
SPECTRUM_TIMES = (.5, 1.0, 2.0)

# Similarity variables near the breaking time.
GAPS = (1e-1, 1e-2, 1e-3, 1e-4)
XI = np.geomspace(3e-3, 3e3, 61)


def _structure(task):
    p, ell, t = task
    return burgers.structure_function(p, ell, t)


def _slope(task):
    p, t, ell, ratio = task
    return burgers.local_slope(p, t, ell, ratio)


def _scaling(task):
    p, xi, sign = task
    return burgers.scaling_function(p, xi, sign)


def parallel(function, tasks):
    if WORKERS <= 1:
        return np.array([function(task) for task in tasks])
    with Pool(WORKERS) as pool:
        return np.array(pool.map(function, tasks, chunksize=2))


def s4_map():
    """log S_4 on MAP_TIMES x MAP_SCALES."""
    def compute():
        tasks = [(4.0, ell, t) for t in MAP_TIMES for ell in MAP_SCALES]
        return np.log(parallel(_structure, tasks)).reshape(MAP_TIMES.size, MAP_SCALES.size)
    return cached("s4_map", compute)


def s4_series():
    """Centred logarithmic slopes of S_4 (ratio 1.25) at SERIES_TIMES x SERIES_SCALES."""
    def compute():
        tasks = [(4.0, t, ell, 1.25) for t in SERIES_TIMES for ell in SERIES_SCALES]
        return parallel(_slope, tasks).reshape(len(SERIES_TIMES), SERIES_SCALES.size)
    return cached("s4_series", compute)


def spectrum_slopes():
    """Centred logarithmic slopes (ratio 1.5) at l = 1e-5 for ORDERS at SPECTRUM_TIMES."""
    def compute():
        tasks = [(p, t, 1e-5, 1.5) for t in SPECTRUM_TIMES for p in ORDERS]
        return parallel(_slope, tasks).reshape(len(SPECTRUM_TIMES), len(ORDERS))
    return cached("spectrum_slopes", compute)


def collapse_curves(order):
    """S_p(l, 1 + sign gap)/l^(1 + p/3) at l = xi gap^(3/2), for l <= 1e-2 (NaN elsewhere)."""
    def compute():
        tasks, where = [], []
        for g, gap in enumerate(GAPS):
            for s, sign in enumerate((-1, 1)):
                for k, xi in enumerate(XI):
                    ell = xi*gap**1.5
                    if ell <= 1e-2:
                        tasks.append((float(order), ell, 1 + sign*gap))
                        where.append((g, s, k))
        values = parallel(_structure, tasks)
        out = np.full((len(GAPS), 2, XI.size), np.nan)
        for (g, s, k), value, (p, ell, t) in zip(where, values, tasks):
            out[g, s, k] = value/ell**(1 + p/3)
        return out
    return cached("collapse_p%d" % order, compute)


def similarity_functions(order):
    """Phi_p^- and Phi_p^+ on XI."""
    def compute():
        tasks = [(float(order), xi, sign) for sign in (-1, 1) for xi in XI]
        return parallel(_scaling, tasks).reshape(2, XI.size)
    return cached("phi_p%d" % order, compute)


def fill():
    s4_map()
    s4_series()
    spectrum_slopes()
    for order in (2, 4):
        collapse_curves(order)
        similarity_functions(order)


if __name__ == "__main__":
    fill()
