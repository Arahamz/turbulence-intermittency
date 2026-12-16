"""
analysis/figures/fig_anatomy.py

The figure that explains the exponents at the breaking time: the exact Hopf--Lax velocity
at t* for the cosine potential, the distribution of the contributions to S_p over the
distance from the preshock, and the two singularity classes whose lower envelope is
min(p, 1 + p/3).  The velocity is evaluated by bisection at fixed time; S_p is a
Gauss--Legendre quadrature.  Nothing is sampled and no equation is advanced in time.

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import numpy as np

import burgers
from style import (AT, GREY, HAIR, INK, MAIN, PRESHOCK_CLASS, SMOOTH_CLASS, THIN, TINT, VIOLETS,
                   axes, canvas, dot, finish, fractions, guide, logaxes, logticks, note, tag)

ELL = 1e-6                     # scale of panel (b)
ORDERS = ((1.0, SMOOTH_CLASS, r"$p=1$"), (1.5, AT, r"$p=\frac32$"),
          (2.0, VIOLETS[1], r"$p=2$"), (4.0, PRESHOCK_CLASS, r"$p=4$"))


def contribution_share(p, rho, ell=ELL):
    """Share of S_p(l) per decade of the distance |r| between the preshock and the centre of
    the window [r - l/2, r + l/2]; both signs of r are added.  rho = |r|/l."""
    r = rho*ell
    total = np.zeros_like(r)
    for sign in (-1, 1):
        x = sign*r - ell/2
        total += np.abs(burgers.velocity(x + ell, 1.0) - burgers.velocity(x, 1.0))**p
    return np.log(10)*r*total/burgers.structure_function(p, ell, 1.0)


def anatomy():
    fig = canvas(2.15)
    low, tall = .40, 1.52

    # (a) the velocity at the breaking time and two increments of one length
    a = axes(fig, (.50, low, 1.12, tall), r"$x$", r"$u(x,t_*)$")
    tag(a, "a")
    xs = np.linspace(-.5, .5, 2001)
    a.plot(xs, burgers.velocity(xs, 1.0), color=AT, lw=MAIN, zorder=3)
    ell = .05
    for x0, colour in ((-ell/2, PRESHOCK_CLASS), (.26, SMOOTH_CLASS)):
        ua, ub = burgers.velocity(np.array([x0, x0 + ell]), 1.0)
        a.plot([x0, x0 + ell], [ua, ua], color=GREY, lw=HAIR, zorder=2)
        a.plot([x0 + ell, x0 + ell], [ua, ub], color=colour, lw=1.5, zorder=4)
        dot(a, [x0, x0 + ell], [ua, ub], INK, True, 2.8, z=5)
    note(a, .065, .02, r"$\asymp\ell^{1/3}$", ha="left")
    note(a, .34, -.145, r"$\asymp\ell$", ha="left")
    a.set(xlim=(-.5, .5), ylim=(-.2, .2), yticks=[-.15, 0, .15])
    a.set_yticklabels([r"$-0.15$", r"$0$", r"$0.15$"])
    fractions(a, [-.5, -.25, 0, .25, .5],
              [r"$-\frac12$", r"$-\frac14$", r"$0$", r"$\frac14$", r"$\frac12$"])

    # (b) where S_p comes from: shares per decade of distance from the preshock
    b = axes(fig, (2.22, low, 1.15, tall), r"$\lvert r\rvert/\ell$",
             r"share of $S_p$ per decade")
    tag(b, "b")
    rho = np.geomspace(1e-2, .5/ELL, 800)                  # up to the half period |r| = 1/2
    logaxes(b, (1e-2, .5/ELL), (1e-4, 6))
    b.fill_between([1e-2, .5], 1e-4, 6, color=TINT, lw=0, zorder=.3)
    for p, colour, label in ORDERS:
        b.plot(rho, contribution_share(p, rho), color=colour, lw=MAIN)
    logticks(b, "x", [1e-2, 1, 1e2, 1e4])
    logticks(b, "y", [1e-4, 1e-3, 1e-2, 1e-1, 1])
    note(b, 1.0e4, .70, r"$p=1$")
    note(b, 25, .32, r"$p=\frac32$")
    note(b, 9e2, 4e-3, r"$p=2$")
    note(b, 60, 7e-4, r"$p=4$")
    note(b, 1.6e-2, 2.0e-4, r"$\lvert r\rvert<\ell/2$", ha="left")
    note(b, 1.5e5, 3.2, r"$\propto(\lvert r\rvert/\ell)^{1-2p/3}$", ha="right", colour=GREY)
    note(b, 3.0e3, 1.8e-4, r"$\ell=10^{-6}$")

    # (c) the two classes and their lower envelope
    c = axes(fig, (4.05, low, 1.15, tall), r"$p$", r"$\zeta_p$")
    tag(c, "c")
    p = np.linspace(0, 4.5, 400)
    c.plot(p, p, color=SMOOTH_CLASS, lw=THIN, zorder=2)
    c.plot(p, 1 + p/3, color=PRESHOCK_CLASS, lw=THIN, zorder=2)
    c.plot(p, np.minimum(p, 1 + p/3), color=AT, lw=1.6, zorder=3)
    guide(c, [1.5, 1.5], [0, 1.5])
    dot(c, 1.5, 1.5, "white", True, 4.2, edge=AT, z=6)
    c.set(xlim=(0, 4.5), ylim=(0, 3.2), xticks=[0, 1.5, 3], yticks=[0, 1, 2, 3])
    fractions(c, [0, 1.5, 3], [r"$0$", r"$\frac32$", r"$3$"])
    note(c, .15, 2.85, r"smooth part, $p$", ha="left")
    note(c, 3.45, 1.78, r"$1+\frac p3$", ha="center")
    note(c, 3.45, 1.38, "preshock", ha="center", colour=GREY)
    note(c, 1.62, .40, r"$\ell^{3/2}\lvert\log\ell\rvert$", ha="left")
    return finish(fig, "fig7-anatomy")


if __name__ == "__main__":
    anatomy()
