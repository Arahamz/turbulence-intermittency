"""
analysis/figures/fig_overview.py

Figure 1: constraints on structure-function exponents and three sources of further
information.  The top row shows the object (increments at one separation and their
structure functions), the necessary conditions and their converse; the bottom row shows
three separate settings that give bounds or explicit exponents.  The exponent curves
follow from explicit formulae.  The profile in panel (a) is the exact Hopf--Lax velocity,
evaluated by bisection.

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import numpy as np

import burgers
from spectra import (betamodel, burgers_breaking, burgers_late, k41, lognormal, sheleveque,
                     sl_tangent)
from style import (AFTER, AT, BEFORE, BETA, GREY, INK, MAIN, TINT, WIDTH, arrow, box, canvas,
                   dot, finish, lead, model, note, sheet)

EDGE, GAP = .01, .345                           # margin to the canvas edge, gap between cells
BOX_W = (WIDTH - 2*EDGE - 2*GAP)/3              # width of the outlined cells, inches
COLUMNS = tuple(EDGE + k*(BOX_W + GAP) for k in range(3))
PLOT_H, ABOVE, LABELS, LEADING = .70, .27, .33, .14   # plot height, space for the heading, space
                                                # for tick labels and axis label, line spacing
ROWS = {"top": 4, "bottom": 3}                  # most text lines in a cell of each row
PAD = .085                                      # last text baseline above the cell edge, inches
BAND = .42                                      # the text and arrows between the rows


def low(row):
    """Lower edge of the plots of a row, above its text lines, relative to the cell."""
    return PAD + LEADING*(ROWS[row] - 1) + .1 + LABELS


def height(row):
    return low(row) + PLOT_H + ABOVE


HEIGHT = round((2*EDGE + height("top") + BAND + height("bottom"))*72)/72     # whole points
BOTTOM = (HEIGHT - height("top") - BAND - height("bottom"))/2
TOP = BOTTOM + height("bottom") + BAND


def inset(fig, x, y, row, left=.40, right=.10):
    """Axes inside the cell whose lower-left corner is (x, y) inches."""
    ax = fig.add_axes([(x + left)/WIDTH, (y + low(row))/HEIGHT, (BOX_W - left - right)/WIDTH,
                       PLOT_H/HEIGHT])
    ax.xaxis.labelpad = 1.0
    ax.yaxis.labelpad = 2.0
    return ax


def heading(board, x, y, row, letter, title):
    note(board, x + .07, y + height(row) - .14, r"(%s)\enspace %s" % (letter, title), 9,
         ha="left", va="baseline")


def lines(board, x, y, row, rows):
    """Text lines centred below the plot: (string, colour) pairs, the setting in grey and
    the result in black.  A block with fewer lines than the row allows is centred on the
    space that the longest block of the row fills."""
    middle = PAD + LEADING*(ROWS[row] - 1)/2
    for k, (s, colour) in enumerate(rows):
        baseline = middle + LEADING*((len(rows) - 1)/2 - k)
        note(board, x + BOX_W/2, y + baseline, s, 8, colour=colour, va="baseline")


def orders(ax, top, ymax, xticks, yticks):
    ax.set(xlim=(0, top), ylim=(0, ymax), xticks=xticks, yticks=yticks)
    ax.set_xlabel(r"$p$")
    ax.set_ylabel(r"$\zeta_p$")


def overview():
    fig = canvas(HEIGHT)
    board = sheet(fig, xlim=(0, WIDTH), ylim=(0, HEIGHT))
    for x in COLUMNS:
        box(board, x, TOP, BOX_W, height("top"))
        box(board, x, BOTTOM, BOX_W, height("bottom"))

    # (a) the object: increments of a velocity at one separation
    x0 = COLUMNS[0]
    heading(board, x0, TOP, "top", "a", r"The increment $X_\ell$")
    a = inset(fig, x0, TOP, "top", left=.28, right=.14)
    xs = np.linspace(-.5, .5, 1201)
    u = burgers.velocity(xs, 2.0)
    left, right = xs < 0, xs >= 0
    a.plot(xs[left], u[left], color=INK, lw=1.0)
    a.plot(xs[right], u[right], color=INK, lw=1.0)
    a.plot([0, 0], [u[left][-1], u[right][0]], color=GREY, lw=.5, ls=(0, (1.2, 1.4)))
    xa, ell = .10, .24
    ua, ub = burgers.velocity(np.array([xa, xa + ell]), 2.0)
    a.plot([xa, xa + ell], [ua, ua], color=GREY, lw=.5)
    a.plot([xa + ell, xa + ell], [ua, ub], color=INK, lw=1.6)
    dot(a, [xa, xa + ell], [ua, ub], INK, True, 3.0)
    note(a, xa + ell/2, ua - .05, r"$\ell$", 8)
    note(a, xa + ell + .035, (ua + ub)/2, r"$X_\ell$", 8, ha="left")
    a.set(xlim=(-.5, .5), ylim=(-.2, .2), xticks=[], yticks=[])
    a.set_xlabel(r"$x$")
    a.set_ylabel(r"$u$")
    a.xaxis.labelpad = 2.0
    lines(board, x0, TOP, "top", [(r"$X_\ell=u(x+\ell)-u(x)$,", GREY), (r"$x$ uniform", GREY),
                                  (r"$S_p(\ell)=\mathbb{E}\lvert X_\ell\rvert^p"
                                   r"=\ell^{\,\zeta_p+o(1)}$", INK)])

    # (b) necessary conditions
    x0 = COLUMNS[1]
    heading(board, x0, TOP, "top", "b", "Necessary conditions")
    b = inset(fig, x0, TOP, "top", right=.36)
    p = np.linspace(0, 9, 451)
    b.fill_between(p, np.minimum(p/3, 1), np.maximum(p/3, 1), color=TINT, lw=0, zorder=.5)
    model(b, "K41", p, k41(p))
    model(b, "Burgers", p, burgers_late(p))
    model(b, "beta", p[1:], betamodel(p[1:]))
    model(b, "SL", p, sheleveque(p))
    dot(b, 0, float(betamodel(np.array([1e-9]))[0]), BETA, False, 3.2)
    dot(b, 3, 1, INK, True, 3.4)
    for value, label in ((3.0, "K41"), (float(sheleveque(9)) + .05, "SL"),
                         (float(betamodel(np.array([9.0]))[0]) - .12, r"$\beta$")):
        note(b, 9.45, value, label, ha="left")
    note(b, 6.1, .72, "Burgers")
    orders(b, 9, 3.1, [0, 3, 6, 9], [0, 1, 2, 3])
    lines(board, x0, TOP, "top", [(r"H\"older, $\lvert X_\ell\rvert\le M$, "
                                   r"$\lvert\mathbb{E}X_\ell^3\rvert\ge c\ell$", GREY),
                                  (r"$\zeta$ concave and nondecreasing,", INK),
                                  (r"$\zeta_0=0$, $\zeta_3\le1$", INK)])

    # (c) the converse: the exponents as the envelope of their supporting lines
    x0 = COLUMNS[2]
    heading(board, x0, TOP, "top", "c", "The converse")
    c = inset(fig, x0, TOP, "top")
    q = np.linspace(0, 9, 451)
    for order in (.4, 1.3, 2.6, 4.5, 7.5):
        tau, slope = sl_tangent(order)
        c.plot(q, tau + slope*q, color=GREY, lw=.5, zorder=1.5)
    tau, slope = sl_tangent(3.0)
    c.plot(q, tau + slope*q, color=INK, lw=.7, zorder=2)
    dot(c, 0, tau, INK, True, 3.0)
    model(c, "SL", q, sheleveque(q))
    lead(c, (5.6, tau + slope*5.6), (3.5, 3.05), r"slope $G(\tau)$", ha="center")
    orders(c, 9, 3.6, [0, 3, 6, 9], [0, 1, 2, 3])
    lines(board, x0, TOP, "top", [(r"$X_\ell=AY_\ell Z_{s(\ell)}$ for every such $\zeta$",
                                   GREY),
                                  (r"$\zeta_p=\min_\tau[\tau+pG(\tau)]\ (p{>}0)$", INK),
                                  (r"$\lvert X_\ell\rvert\le2A$, $\mathbb{E}X_\ell=0$,", INK),
                                  (r"$\mathbb{E}X_\ell^3=-c\ell$", INK)])

    # arrows of the top row, at the middle of the plots
    mid = TOP + low("top") + PLOT_H/2
    arrow(board, (COLUMNS[0] + BOX_W + .05, mid), (COLUMNS[1] - .05, mid))
    arrow(board, (COLUMNS[2] - .05, mid), (COLUMNS[1] + BOX_W + .05, mid))
    note(board, COLUMNS[0] + BOX_W + GAP/2, mid + .08, "imply", va="baseline")
    note(board, COLUMNS[1] + BOX_W + GAP/2, mid + .08, "attain", va="baseline")

    # the band between the rows
    band = BOTTOM + height("bottom") + BAND/2
    note(board, WIDTH/2, band + .085, "Many exponent functions satisfy these conditions.",
         va="baseline")
    note(board, WIDTH/2, band - .055, "Three further settings give bounds or explicit "
         "exponents:", va="baseline")
    for x in COLUMNS:
        arrow(board, (x + BOX_W/2, band - .085), (x + BOX_W/2, TOP - BAND + .02), GREY,
              .6, 6.0)

    # (d) concentration of the third absolute moment on rare events
    x0 = COLUMNS[0]
    heading(board, x0, BOTTOM, "bottom", "d", r"Concentration of $S_3$")
    d = inset(fig, x0, BOTTOM, "bottom")
    kappa = .5
    q = np.linspace(3, 9, 200)
    bound = q/3 - kappa*(q - 3)/3
    d.fill_between(q, bound, 3.1, color=TINT, lw=0, zorder=.4)
    model(d, "K41", p, k41(p))
    model(d, "beta", q, bound, lw=MAIN)
    dot(d, 3, 1, INK, True, 3.4)
    note(d, 4.75, 2.55, "excluded", colour=GREY)
    note(d, 6.6, .95, r"$\beta$-model")
    note(d, 6.6, .38, r"$\kappa=1/2$")
    orders(d, 9, 3.1, [0, 3, 6, 9], [0, 1, 2, 3])
    lines(board, x0, BOTTOM, "bottom", [(r"$\mathbb{P}(A_\ell)\le C\ell^{\kappa}$,", GREY),
                                        (r"$\mathbb{E}[\lvert X_\ell\rvert^3;A_\ell]\ge c\ell$",
                                         GREY),
                                        (r"$\zeta_p\le\frac p3-\frac{\kappa(p-3)}3$ "
                                         r"for $p\ge3$", INK)])

    # (e) multiplicative cascades
    x0 = COLUMNS[1]
    heading(board, x0, BOTTOM, "bottom", "e", "Multiplicative cascades")
    e = inset(fig, x0, BOTTOM, "bottom")
    r = np.linspace(0, 21, 526)
    model(e, "K41", r, k41(r))
    model(e, "beta", r[1:], betamodel(r[1:]))
    dot(e, 0, float(betamodel(np.array([1e-9]))[0]), BETA, False, 3.2)
    model(e, "K62", r, lognormal(r))
    model(e, "SL", r, sheleveque(r))
    lead(e, (18.5, float(lognormal(18.5))), (15.8, 1.15), "log-normal", ha="center")
    lead(e, (9.5, float(betamodel(9.5))), (8.4, 1.15), r"$\beta$", ha="center")
    note(e, 18.7, 4.9, "SL", ha="center")
    note(e, 12.2, 5.3, "K41", ha="right")
    orders(e, 21, 6.4, [0, 7, 14, 21], [0, 2, 4, 6])
    lines(board, x0, BOTTOM, "bottom",
          [(r"$X_\ell=\bigl(\lambda^{-n}\lvert W_0\cdots W_{n-1}\rvert\bigr)^{1/3}$", GREY),
           (r"$\zeta_p=\frac p3-\log_\lambda\mathbb{E}\lvert W\rvert^{p/3}$", INK)])

    # (f) an equation of motion
    x0 = COLUMNS[2]
    heading(board, x0, BOTTOM, "bottom", "f", "An equation of motion")
    f = inset(fig, x0, BOTTOM, "bottom")
    s = np.linspace(0, 4.2, 300)
    f.plot(s, s, color=BEFORE, lw=MAIN)
    f.plot(s, burgers_breaking(s), color=AT, lw=MAIN)
    f.plot(s, burgers_late(s), color=AFTER, lw=MAIN)
    note(f, 1.25, 3.05, r"$t<t_*$")
    (px0, py0), (px1, py1) = f.transData.transform([(1.5, 1.5), (4.2, 2.4)])
    angle = np.arctan2(py1 - py0, px1 - px0)                # the line 1 + p/3 on screen
    f.annotate(r"$t=t_*$", (3.45, 1 + 3.45/3), xytext=(-5.5*np.sin(angle), 5.5*np.cos(angle)),
               textcoords="offset points", ha="center", va="center", fontsize=8, color=INK,
               rotation=np.degrees(angle), rotation_mode="anchor")
    note(f, 3.35, .62, r"$t>t_*$")
    orders(f, 4.2, 4.2, [0, 1, 2, 3, 4], [0, 1, 2, 3, 4])
    lines(board, x0, BOTTOM, "bottom", [(r"Burgers, $\partial_tu+\partial_x(u^2/2)=0$", GREY),
                                        (r"$\zeta_p=p,\ \min(p,1+\tfrac p3)$,", INK),
                                        (r"$\min(p,1)$", INK)])
    return finish(fig, "fig1-overview")


if __name__ == "__main__":
    overview()
