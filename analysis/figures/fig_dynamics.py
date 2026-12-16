"""
analysis/figures/fig_dynamics.py

Figures on the Burgers flow: the Hopf--Lax solution for the cosine potential and the
sawtooth solution (Section 6), the exponents through the breaking time and the similarity
near it (Section 7).  The velocity is constant along characteristics, so the space-time view is
drawn exactly, as polygons bounded by straight characteristics and the shock.  Structure
functions are deterministic quadratures of the explicit velocity at fixed time (modules
burgers and fig_data); no differential equation is discretised or advanced in time.

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import numpy as np
from matplotlib.colors import Normalize
from matplotlib.lines import Line2D
from matplotlib.patches import Polygon

import fig_data as data
from burgers import (AMPLITUDE, TWO_PI, cube_root_integral, foot, initial_velocity, potential,
                     shock_foot, similarity_profile, velocity)
from style import (AFTER, AT, BEFORE, BLUES, DASHED, DIVERGING, GREY, HAIR, INK, MAIN,
                   SEQUENTIAL, THIN, TINT, VERMILION, VERMILIONS, axes, canvas, colourbar, dot,
                   finish, fractions, guide, lead, logaxes, logticks, note, slope_mark, tag)

HALVES = [r"$-\frac12$", r"$-\frac14$", r"$0$", r"$\frac14$", r"$\frac12$"]
# Times of figure 8(b): darker shades are closer to the breaking time t* = 1.  Alternate
# steps of the ramps keep neighbouring times apart.
TIME_COLOURS = {.5: BLUES[0], .9: BLUES[2], .97: BLUES[4], 1.0: AT, 1.03: VERMILIONS[4],
                1.1: VERMILIONS[2], 2.0: VERMILIONS[0]}
# Time differences |t - t*| of figure 9, light to dark as the breaking time is approached.
GAP_SHADES = {-1: BLUES[1:], 1: VERMILIONS[1:]}
BACKED = dict(fc="white", ec="none", pad=1.0)        # a white backing for labels on a field


def spatial(ax, ylim, yticks):
    ax.set(xlim=(-.5, .5), ylim=ylim, yticks=yticks)
    fractions(ax, [-.5, -.25, 0, .25, .5], HALVES)


def broken(ax, x, y, colour, jump, **kw):
    """Plot a profile that may be discontinuous at x = 0."""
    if not jump:
        ax.plot(x, y, color=colour, **kw)
        return
    ax.plot(x[x < 0], y[x < 0], color=colour, **kw)
    ax.plot(x[x > 0], y[x > 0], color=colour, **kw)


# ------------------------------------------------------------------ the Hopf--Lax solution
def arrival(y):
    """Time at which the characteristic from y in (-1/2, 1/2) reaches the shock at x = 0."""
    z = TWO_PI*abs(y)
    if z < 1e-12:
        return 1.0
    if abs(abs(y) - .5) < 1e-12:
        return np.inf
    return z/np.sin(z)


def band(ya, yb, t_max):
    """The region swept by the characteristics from [ya, yb], with ya < yb <= 0, up to t_max."""
    def x(y, t):
        return y + t*initial_velocity(y)
    ta, tb = arrival(ya), arrival(yb)
    points = [(ya, 0.0), (yb, 0.0)]
    if tb < t_max:
        points.append((0.0, tb))
        points.append((0.0, min(ta, t_max)))
        if ta > t_max:
            points.append((x(ya, t_max), t_max))
    else:
        points.append((x(yb, t_max), t_max))
        points.append((x(ya, t_max), t_max))
    return np.array(points)


def hopf_lax():
    fig = canvas(3.95)
    t_max, umax = 2.4, .16
    norm = Normalize(-umax, umax)

    a = axes(fig, (.42, .40, 2.02, 3.10), r"$x$", r"$t$")
    tag(a, "a")
    edges = np.linspace(-.5, 0, 57)
    for ya, yb in zip(edges[:-1], edges[1:]):
        u_mid = initial_velocity(.5*(ya + yb))
        for mirror, value in ((1, u_mid), (-1, -u_mid)):
            shape = band(ya, yb, t_max)*np.array([mirror, 1])
            colour = DIVERGING(norm(value))
            a.add_patch(Polygon(shape, closed=True, fc=colour, ec=colour, lw=.5, zorder=1))
    for y0 in edges[::4]:
        end = min(arrival(y0), t_max)
        for mirror in (1, -1):
            a.plot([mirror*y0, mirror*(y0 + end*initial_velocity(y0))], [0, end],
                   color=INK, lw=HAIR, zorder=2)
    a.plot([0, 0], [1, t_max], color=INK, lw=1.6, zorder=4)
    dot(a, 0, 1, "white", True, 4.6, z=5, edge=INK)
    a.set(xlim=(-.5, .5), ylim=(0, t_max), yticks=[0, .5, 1, 1.5, 2])
    fractions(a, [-.5, -.25, 0, .25, .5], HALVES)
    a.annotate("preshock", (0, 1), xytext=(-.28, 1.30), fontsize=8, ha="center", va="center",
               bbox=BACKED, zorder=6,
               arrowprops=dict(arrowstyle="-", color=INK, lw=HAIR, shrinkA=1, shrinkB=2.8))
    a.text(.035, 2.2, "shock", fontsize=8, ha="left", va="center", bbox=BACKED, zorder=6)
    for t, colour in ((.5, BEFORE), (1.0, AT), (2.0, AFTER)):
        a.plot(.535, t, marker="<", color=colour, ms=4.4, mew=.6, clip_on=False, zorder=7,
               ls="none")
    colourbar(fig, (1.52, 3.585, .92, .055), DIVERGING, norm, [-.15, 0, .15],
              [r"$-0.15$", r"$0$", r"$0.15$"], orientation="horizontal")
    fig.axes[-1].xaxis.set_ticks_position("top")
    fig.axes[-1].tick_params(top=True, bottom=False, labeltop=True, labelbottom=False)
    fig.text(1.47/fig.get_size_inches()[0], 3.61/fig.get_size_inches()[1], r"$u$", fontsize=9,
             ha="right", va="center")

    # (b) the function minimised by the Hopf--Lax formula, at t = 2
    b = axes(fig, (3.08, 2.70, 2.12, .80), r"$z$", r"$\psi(z)+(x-z)^2/2t$")
    tag(b, "b")
    z = np.linspace(-.62, .62, 500)
    star = shock_foot(2.0)
    for x0, colour in ((0.0, INK), (.08, GREY)):
        b.plot(z, potential(z) + (x0 - z)**2/4, color=colour, lw=MAIN)
    for zz in (-star, star):
        dot(b, zz, potential(zz) + zz**2/4, INK, True, 3.6)
    z8 = float(foot(np.array([.08]), 2.0)[0])
    dot(b, z8, potential(z8) + (.08 - z8)**2/4, GREY, True, 3.6)
    b.set(xlim=(-.62, .62), ylim=(0, .044), yticks=[0, .02, .04])
    b.set_yticklabels([r"$0$", r"$0.02$", r"$0.04$"])
    fractions(b, [-.5, -.25, 0, .25, .5], HALVES)
    note(b, -star, .0062, r"$x=0$")
    lead(b, (.215, potential(.215) + (.08 - .215)**2/4), (.10, .0062), r"$x=0.08$",
         ha="right")
    note(b, .0, .0395, r"$t=2$")

    # (c) the monotone map from position to foot, and the interval it omits
    c = axes(fig, (3.08, 1.45, 2.12, .80), "", r"$y$")
    tag(c, "c")
    xs = np.linspace(-.5, .5, 1001)
    c.axhspan(-star, star, color=TINT, lw=0, zorder=.5)
    for t, colour in ((.5, BEFORE), (1.0, AT), (2.0, AFTER)):
        broken(c, xs, foot(xs, t), colour, t > 1, lw=MAIN)
    dot(c, 0, -star, AFTER, False, 3.6)
    dot(c, 0, star, AFTER, True, 3.6)
    spatial(c, (-.56, .56), [-.5, 0, .5])
    c.set_yticklabels([r"$-\frac12$", r"$0$", r"$\frac12$"])
    c.tick_params(labelbottom=False)
    note(c, -.30, .03, "omitted feet", colour=GREY)
    lead(c, (.19, float(foot(np.array([.19]), .5)[0])), (.34, .02), r"$t=\frac12$", ha="center")
    lead(c, (-.004, float(foot(np.array([-.004]), 1.0)[0])), (.21, -.30), r"$t=1$",
         ha="center")
    lead(c, (.06, float(foot(np.array([.06]), 2.0)[0])), (-.10, .45), r"$t=2$", ha="center")

    # (d) the velocity u = (x - y)/t
    d = axes(fig, (3.08, .40, 2.12, .80), r"$x$", r"$u$")
    tag(d, "d")
    for t, colour in ((.5, BEFORE), (1.0, AT), (2.0, AFTER)):
        broken(d, xs, velocity(xs, t), colour, t > 1, lw=MAIN)
    dot(d, 0, star/2, AFTER, False, 3.6)
    dot(d, 0, -star/2, AFTER, True, 3.6)
    spatial(d, (-.2, .2), [-.15, 0, .15])
    d.set_yticklabels([r"$-0.15$", r"$0$", r"$0.15$"])
    note(d, .36, float(velocity(np.array([.36]), .5)[0]) - .025, r"$t=\frac12$", va="top")
    near = np.linspace(-.02, 0, 2001)                 # the steep part of u(., 1) left of x = 0
    k = np.argmin(np.abs(velocity(near, 1.0) - .08))
    lead(d, (near[k], .08), (.13, .10), r"$t=1$", ha="center")
    lead(d, (.25, float(velocity(np.array([.25]), 2.0)[0])), (.34, .07), r"$t=2$", ha="center")
    return finish(fig, "fig5-hopflax")


# ------------------------------------------------------------------ the sawtooth
def sawtooth():
    fig = canvas(2.15)
    shades = (VERMILIONS[3], VERMILIONS[2], VERMILIONS[0])

    a = axes(fig, (.46, .40, 1.15, 1.52), r"$x$", r"$u(x,t)$")
    tag(a, "a")
    for t, colour in zip((1.0, 2.0, 4.0), shades):
        for k in (0, 1):
            a.plot([k, k + 1], [-.5/t, .5/t], color=colour, lw=MAIN)
        dot(a, 1, .5/t, colour, False, 3.0, z=8)       # left limit at the shock x = 1
        dot(a, 1, -.5/t, colour, True, 3.0, z=8)       # value of u, equal to its right limit
        a.text(1.06, .5/t, r"$t=%g$" % t, fontsize=8, ha="left", va="center")
    x1, x2 = .28, .58
    a.plot([x1, x2, x2], [x1 - .5, x1 - .5, x2 - .5], color=GREY, lw=HAIR)
    dot(a, [x1, x2], [x1 - .5, x2 - .5], INK, True, 3.0, z=8)
    note(a, .5*(x1 + x2), x1 - .5 - .08, r"$\ell$")
    a.set(xlim=(0, 2), ylim=(-.62, .68), xticks=[0, 1, 2], yticks=[-.5, 0, .5])
    a.set_yticklabels([r"$-\frac12$", r"$0$", r"$\frac12$"])

    b = axes(fig, (2.21, .40, 1.15, 1.52), r"$\ell$", r"$S_p(\ell)$")
    tag(b, "b")
    ell = np.geomspace(1e-4, .5, 400)
    logaxes(b, (1e-4, .5), (1.5e-5, 3))
    for order, colour in ((.5, VERMILIONS[0]), (1, VERMILIONS[1]), (2, VERMILIONS[2]),
                          (4, VERMILIONS[3]), (6, VERMILIONS[4])):
        moment = (1 - ell)*ell**order + ell*(1 - ell)**order
        b.plot(ell, moment, color=colour, lw=MAIN)
        if order >= 2:                                   # S_p(1/2) = 2^-p
            note(b, .58, .5**order, r"$p=%d$" % order, ha="left")
    logticks(b, "x", [1e-4, 1e-3, 1e-2, 1e-1])
    logticks(b, "y", [1e-4, 1e-2, 1])
    note(b, 3.4e-4, .07, r"$p=\frac12$")
    lead(b, (1.0e-2, 1.0e-2), (1.3e-2, 2.8e-4), r"$p=2,4,6$", ha="center")
    lead(b, (2.0e-3, 4.0e-3), (3.4e-4, 5.0e-3), r"$p=1$", ha="center")
    slope_mark(b, 4.0e-2, 1.3e-3, 1, r"$\ell$", decades=.6)
    slope_mark(b, 2.6e-4, .40, .5, r"$\ell^{1/2}$", decades=.8)

    c = axes(fig, (4.05, .40, 1.15, 1.52), r"$\ell$", r"$-B_3(\ell)/(12\,\varepsilon\,\ell)$")
    tag(c, "c")
    l3 = np.linspace(0, 1, 401)
    guide(c, [0, 1], [1, 1])
    guide(c, [0, 1], [0, 0])
    c.plot(l3, (1 - l3)*(1 - 2*l3), color=VERMILION, lw=MAIN)
    dot(c, 0, 1, VERMILION, True, 3.6)
    c.set(xlim=(0, 1), ylim=(-.22, 1.12), yticks=[0, .5, 1])
    fractions(c, [0, .5, 1], [r"$0$", r"$\frac12$", r"$1$"])
    c.set_yticklabels([r"$0$", r"$\frac12$", r"$1$"])
    note(c, .60, .62, r"$(1-\ell)(1-2\ell)$")
    return finish(fig, "fig6-sawtooth")


# ------------------------------------------------------------------ through the breaking time
def transition():
    fig = canvas(2.38)
    low, tall = .40, 1.50

    # (a) local logarithmic slope of S_4 in the (t, l) plane
    a = axes(fig, (.50, low, 1.10, tall), r"$t$", r"$\ell$")
    tag(a, "a")
    log_s = data.s4_map()
    scales = data.MAP_SCALES[1:-1]
    slope = (log_s[:, 2:] - log_s[:, :-2])/(2*np.log(data.MAP_STEP))
    levels = np.linspace(.6, 4.4, 77)
    a.contourf(data.MAP_TIMES, scales, slope.T, levels=levels, cmap=SEQUENTIAL,
               vmin=.75, vmax=4.25, extend="both", antialiased=False)
    a.contour(data.MAP_TIMES, scales, slope.T, levels=[1.5, 2.0, 3.0], colors=INK,
              linewidths=HAIR)
    cross = np.geomspace(1e-6, .2**1.5, 240)
    for side in (-1, 1):
        a.plot(1 + side*cross**(2/3), cross, color="white", lw=2.0, zorder=3)
        a.plot(1 + side*cross**(2/3), cross, color=INK, lw=THIN, ls=DASHED, zorder=4)
    logaxes(a, x=False)
    a.set(xlim=(.8, 1.2), ylim=(1e-6, 1e-1), xticks=[.8, 1, 1.2])
    a.set_xticklabels([r"$0.8$", r"$1$", r"$1.2$"])
    logticks(a, "y", [1e-6, 1e-4, 1e-2])
    a.text(.87, 5e-6, "smooth", fontsize=8, color="white", ha="center", va="center")
    a.text(1.13, 5e-6, "shock", fontsize=8, color=INK, ha="center", va="center")
    a.text(1.0, 1.03, "preshock", fontsize=8, color=INK, ha="center", va="bottom",
           transform=a.get_xaxis_transform(), clip_on=False)
    colourbar(fig, (1.30, low + tall + .20, .45, .055), SEQUENTIAL, Normalize(.75, 4.25),
              [1, 7/3, 4], [r"$1$", r"$\frac73$", r"$4$"], orientation="horizontal")
    fig.axes[-1].xaxis.set_ticks_position("top")
    fig.axes[-1].tick_params(top=True, bottom=False, labeltop=True, labelbottom=False)

    # (b) the same slope along seven fixed times
    b = axes(fig, (2.24, low, 1.10, tall), r"$\ell$",
             r"$\mathrm{d}\log S_4/\mathrm{d}\log\ell$")
    tag(b, "b")
    for level in (1, 7/3, 4):
        guide(b, [1e-6, .3], [level, level])
    curves = data.s4_series()
    for t, curve in zip(data.SERIES_TIMES, curves):
        b.plot(data.SERIES_SCALES, curve, color=TIME_COLOURS[t], lw=MAIN)
    logaxes(b, (1e-6, .3), y=False)
    b.set(ylim=(0, 4.75), yticks=[0, 1, 7/3, 4])
    b.set_yticklabels([r"$0$", r"$1$", r"$\frac73$", r"$4$"])
    logticks(b, "x", [1e-6, 1e-4, 1e-2])
    handles = [Line2D([], [], color=TIME_COLOURS[t], lw=MAIN) for t in data.SERIES_TIMES]
    b.legend(handles, [r"$%g$" % t for t in data.SERIES_TIMES], title=r"$t$",
             loc="upper left", bbox_to_anchor=(1.05, 1.04), handlelength=1.4,
             handletextpad=.5, labelspacing=.25, borderaxespad=0, borderpad=0,
             title_fontsize=8, alignment="left")

    # (c) exponents before, at and after breaking, with local exponents at l = 1e-5
    c = axes(fig, (4.14, low, 1.10, tall), r"$p$", r"$\zeta_p$")
    tag(c, "c")
    c.plot([0, 4.2], [0, 4.2], color=BEFORE, lw=MAIN)
    c.plot([0, 1, 4.2], [0, 1, 1], color=AFTER, lw=MAIN)
    c.plot([1.5, 4.2], [1.5, 1 + 4.2/3], color=AT, lw=MAIN)
    measured = data.spectrum_slopes()
    for values, colour, size in zip(measured, (BEFORE, AT, AFTER), (5.6, 4.0, 2.4)):
        c.plot(data.ORDERS, values, "o", ms=size, mfc="white", mec=colour, mew=.6, zorder=6,
               clip_on=False, ls="none")
    c.set(xlim=(0, 4.2), ylim=(0, 4.4), xticks=range(5), yticks=range(5))
    note(c, 1.5, 3.05, r"$t<t_*$")
    note(c, 3.3, 2.5, r"$t=t_*$")
    note(c, 3.3, .6, r"$t>t_*$")
    return finish(fig, "fig8-transition")


# ------------------------------------------------------------------ similarity near breaking
def collapse():
    fig = canvas(2.15)
    low, tall = .40, 1.52

    # (a) velocity in similarity variables, with the two profiles of the cubic normal form
    a = axes(fig, (.46, low, 1.15, tall), r"$x/\lvert t-t_*\rvert^{3/2}$",
             r"$u/\lvert t-t_*\rvert^{1/2}$")
    tag(a, "a")
    xi = np.linspace(-3, 3, 1201)
    guide(a, xi, -np.sign(xi)*AMPLITUDE*np.abs(xi)**(1/3), colour=INK, width=THIN)
    for k, gap in enumerate((1e-1, 1e-2, 1e-3)):
        for sign in (-1, 1):
            u = velocity(xi*gap**1.5, 1 + sign*gap)/np.sqrt(gap)
            broken(a, xi, u, GAP_SHADES[sign][k], sign > 0, lw=MAIN)
    for sign in (-1, 1):
        broken(a, xi, similarity_profile(xi, sign), INK, sign > 0, lw=HAIR, zorder=5)
    a.set(xlim=(-3, 3), ylim=(-1.15, 1.15), xticks=[-3, 0, 3], yticks=[-1, 0, 1])
    note(a, -1.0, .12, r"$t<t_*$")
    note(a, -1.25, 1.0, r"$t>t_*$")
    lead(a, (.3, -AMPLITUDE*.3**(1/3)), (.45, .32), "cube root", ha="left")
    lead(a, (.62, float(similarity_profile(.62, 1))), (1.55, -1.0), r"$U_\pm$", ha="center")

    # (b, c) compensated structure functions against the similarity variable
    for left, order, letter, y_lim, ticks, marks in (
            (2.21, 2, "b", (5e-2, 60), [1e-1, 1, 10],
             ((7e-3, .058, 1/3, r"$\xi^{1/3}$"), (3.2e-2, 26, -2/3, r"$\xi^{-2/3}$"))),
            (4.05, 4, "c", (4e-6, 6e3), [1e-5, 1e-3, 1e-1, 10, 1e3],
             ((2.2e-2, 1.3e-5, 5/3, r"$\xi^{5/3}$"), (2.2e-2, 3.0e3, -4/3, r"$\xi^{-4/3}$")))):
        ax = axes(fig, (left, low, 1.15, tall), r"$\xi$",
                  r"$\ell^{-%s}S_%d$" % ({2: "5/3", 4: "7/3"}[order], order))
        tag(ax, letter)
        logaxes(ax, (3e-3, 3e3), y_lim)
        curves = data.collapse_curves(order)
        for g in range(len(data.GAPS)):
            for s, sign in enumerate((-1, 1)):
                ax.plot(data.XI, curves[g, s], color=GAP_SHADES[sign][g], lw=MAIN)
        universal = data.similarity_functions(order)
        for s in range(2):
            ax.plot(data.XI, universal[s], color=INK, lw=HAIR, zorder=5)
        plateau = AMPLITUDE**order*cube_root_integral(order)
        dot(ax, 3e3, plateau, INK, True, 3.4)
        lead(ax, (3e3, plateau), (4.0e2, plateau*({2: .32, 4: .012}[order])),
             r"$a_1^{%d}I_{%d}$" % (order, order), ha="center")
        logticks(ax, "x", [1e-2, 1, 1e2])
        logticks(ax, "y", ticks)
        for lx, ly, power, text in marks:
            slope_mark(ax, lx, ly, power, text, decades=.9)
        branches = {2: ((10, 2.5), (3, .3)), 4: ((10, 8.0), (10, 2.5e-3))}[order]
        note(ax, *branches[0], r"$t>t_*$")
        note(ax, *branches[1], r"$t<t_*$")
    return finish(fig, "fig9-collapse")


if __name__ == "__main__":
    hopf_lax()
    sawtooth()
    transition()
    collapse()
