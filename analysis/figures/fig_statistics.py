"""
analysis/figures/fig_statistics.py

Figures on statistics at individual separations, including the constraints on exponents in
Section 2, the construction and tail law in Section 3, and multiplicative cascades in
Section 5.  Every curve is a closed-form expression, except the moments of the She--Leveque
amplitude, which are Gauss--Legendre quadratures of an explicit integrand.  Nothing is
sampled.

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
from math import erf, factorial

import numpy as np
from matplotlib.colors import LinearSegmentedColormap, Normalize
from matplotlib.patches import Rectangle

from spectra import (A_SL, H_MAX, betamodel, burgers_amplitude_moment, burgers_late, k41,
                     lognormal, sheleveque, sl_amplitude_moment, sl_tangent)
from style import (BETA, BLUES, BURGERS, GREY, HAIR, INK, K41, K62, MAIN, SEQUENTIAL, SL, THIN,
                   TINT, VIOLETS, WIDTH, axes, canvas, colourbar, dot, finish, fractions, guide,
                   lead, logaxes, logticks, model, note, sheet, tag)


# ------------------------------------------------------------------ admissible exponents
def admissible():
    fig = canvas(3.30)
    p = np.linspace(0, 14, 701)
    q = p[p > 0]

    a = axes(fig, (.40, .38, 2.40, 2.72), r"$p$", r"$\zeta_p$")
    tag(a, "a")
    a.fill_between(p, np.minimum(p/3, 1), np.maximum(p/3, 1), color=TINT, lw=0, zorder=.5)
    a.plot([0, 1], [1, 1], color=GREY, lw=HAIR, zorder=1)
    model(a, "K41", p, k41(p))
    model(a, "Burgers", p, burgers_late(p))
    model(a, "beta", q, betamodel(q))
    model(a, "K62", p, lognormal(p))
    model(a, "SL", p, sheleveque(p))
    dot(a, 0, .5, BETA, False, 3.6)
    dot(a, 3, 1, INK, True, 4.2)
    a.set(xlim=(0, 14), ylim=(0, 4.95), xticks=[0, 3, 6, 9, 12], yticks=[0, 1, 2, 3, 4])
    for y, y1, s in [(14/3, 4.67, "K41"), (float(sheleveque(14)), 3.42, "SL"),
                     (float(lognormal(14)), 2.98, "K62"), (float(betamodel(14)), 2.54,
                                                         r"$\beta$-model"),
                     (1.0, 1.0, "Burgers")]:
        lead(a, (14, y), (14.6, y1), s)
    lead(a, (3, 1), (4.5, .42), r"$\zeta_3=1$")
    note(a, 10.6, 1.42, "allowed", colour=GREY)
    note(a, 10.6, .45, "excluded", colour=GREY)
    note(a, 10.0, 4.45, "excluded", colour=GREY)

    ins = axes(fig, (.76, 2.10, .86, .80))
    r = np.linspace(0, 3, 301)
    ins.fill_between(r, r/3, 1, color=TINT, lw=0, zorder=.5)
    model(ins, "K41", r, r/3)
    model(ins, "Burgers", r, burgers_late(r))
    model(ins, "beta", r[1:], betamodel(r[1:]))
    model(ins, "K62", r, lognormal(r))
    model(ins, "SL", r, sheleveque(r))
    dot(ins, 0, .5, BETA, False, 3.2)
    dot(ins, 3, 1, INK, True, 3.6)
    ins.set(xlim=(0, 3), ylim=(0, 1.1), xticks=[0, 1, 2, 3], yticks=[0, .5, 1])
    ins.set_yticklabels([r"$0$", r"$\frac12$", r"$1$"])

    b = axes(fig, (3.93, 1.98, 1.35, 1.12), r"$p$", r"$p/3-\zeta_p$")
    tag(b, "b")
    d6 = 2 - float(sheleveque(6))
    pr = np.array([6.0, 14.0])
    b.fill_between(pr, -.6, (pr - 3)/3*d6, color=TINT, lw=0, zorder=.5)
    model(b, "K41", [0, 14], [0, 0])
    b.plot([3, 14], [0, 11/3*d6], color=INK, lw=THIN, zorder=2)
    model(b, "beta", q, q/3 - betamodel(q))
    model(b, "K62", p, p/3 - lognormal(p))
    model(b, "SL", p, p/3 - sheleveque(p))
    dot(b, 0, -.5, BETA, False, 3.2)
    dot(b, 6, d6, SL, True, 3.6)
    b.set(xlim=(0, 14), ylim=(-.6, 2.1), xticks=[0, 3, 6, 9, 12], yticks=[0, 1, 2])
    note(b, 11.0, -.32, "excluded", colour=GREY)
    lead(b, (9.6, 6.6/3*d6), (5.6, 1.5), "linear\nlower bound", ha="center")

    c = axes(fig, (3.93, .38, 1.35, 1.12), r"$p$", r"$\zeta_p$")
    tag(c, "c")
    hi = np.linspace(0, 40, 801)
    up = hi <= 16.5
    c.fill_between([16.5, 40], -1.4, 7.6, color=TINT, lw=0, zorder=.4)
    guide(c, [0, 40], [0, 0])
    model(c, "beta", hi[1:], betamodel(hi[1:]))
    dot(c, 0, .5, BETA, False, 3.4)
    model(c, "SL", hi, sheleveque(hi))
    model(c, "K62", hi[up], lognormal(hi[up]))
    model(c, "K62", hi[~up], lognormal(hi[~up]), color=VIOLETS[0])
    dot(c, 16.5, float(lognormal(16.5)), K62, True, 3.4)
    dot(c, 33, 0, K62, True, 3.4)
    c.set(xlim=(0, 40), ylim=(-1.4, 7.6), xticks=[0, 10, 20, 30, 40], yticks=[0, 2, 4, 6])
    lead(c, (16.5, float(lognormal(16.5))), (9.0, 5.7), r"$p=16.5$", ha="center")
    lead(c, (33, 0), (25.5, -.75), r"$p=33$", ha="right")
    note(c, 32.0, 3.9, "K62", colour=GREY)
    note(c, 32.0, 3.0, "decreases", colour=GREY)
    return finish(fig, "fig2-admissible")


# ------------------------------------------------------------------ the realisation
def realisation():
    fig = canvas(3.66)
    left, width, height = (.46, 2.22, 3.98), 1.22, 1.22
    top, bottom = 2.24, .38

    # (a) the exponents as the lower envelope of their supporting lines
    a = axes(fig, (left[0], top, width, height), r"$p$", r"$\zeta_p$")
    tag(a, "a")
    p = np.linspace(0, 12, 481)
    for q0 in (.35, 1.2, 2.4, 6.5, 10.0):
        t0, h0 = sl_tangent(q0)
        a.plot(p, t0 + h0*p, color=GREY, lw=HAIR, zorder=1.5)
    t4, h4 = sl_tangent(4.0)
    a.plot(p, t4 + h4*p, color=INK, lw=THIN, zorder=2)
    model(a, "SL", p, sheleveque(p))
    dot(a, 0, t4, INK, True, 3.4)
    dot(a, 4, float(sheleveque(4)), SL, True, 3.4)
    a.set(xlim=(0, 12), ylim=(0, 3.3), xticks=[0, 3, 6, 9, 12], yticks=[0, 1, 2, 3])
    lead(a, (0, t4), (2.9, .2), r"intercept $\tau$")
    lead(a, (8.0, t4 + 8.0*h4), (8.0, 1.15), r"slope $G(\tau)$", ha="center")

    # (b) the tail exponent C(h) = sup_q (zeta_q - q h)
    b = axes(fig, (left[1], top, width, height), r"$h$", r"$C(h)$")
    tag(b, "b")
    s = np.linspace(1e-9, 1, 500)
    h_sl, c_sl = 1/9 + A_SL*s, 2*(1 - s + s*np.log(s))
    model(b, "K41", [1/3, 1/3], [0, 2.3])
    model(b, "beta", [1/6, 1/6, 1.1], [2.3, .5, .5])
    model(b, "Burgers", [0, 1], [1, 0])
    model(b, "SL", np.r_[1/9, h_sl], np.r_[2.3, c_sl])
    for x0, colour in ((1/3, K41), (1.0, BURGERS), (H_MAX, SL)):
        dot(b, x0, 0, colour, True, 3.6)
    b.set(xlim=(0, 1.1), ylim=(0, 2.3), yticks=[0, 1, 2])
    fractions(b, [0, 1/9, 1/3, 1], [r"$0$", r"$\frac19$", r"$\frac13$", r"$1$"])
    note(b, .39, 1.95, "K41", ha="left")
    note(b, .215, 1.42, "SL", ha="left")
    note(b, 1.05, .66, r"$\beta$-model", ha="right")
    (x0, y0), (x1, y1) = b.transData.transform([(0, 1), (1, 0)])
    note(b, .62, .26, "Burgers", rotation=np.degrees(np.arctan2(y1 - y0, x1 - x0)),
         rotation_mode="anchor")

    # (c) the exact tail law P(Y >= l^h) = l^C(h), drawn for l = 10^-3
    c = axes(fig, (left[2], top, width, height), r"$y$", r"$\mathbb{P}(Y_\ell\ge y)$")
    tag(c, "c")
    ell, x_min, y_min = 1e-3, 10**-3.5, 10**-6.7
    logaxes(c, (x_min, 2.2), (y_min, 4))
    model(c, "K41", [x_min, ell**(1/3), ell**(1/3)], [1, 1, y_min])
    model(c, "beta", [x_min, ell**(1/6), ell**(1/6)], [ell**.5, ell**.5, y_min])
    yb = np.geomspace(ell, 1, 200)
    model(c, "Burgers", np.r_[x_min, yb, 1], np.r_[1, ell/yb, y_min])
    model(c, "SL", np.r_[x_min, (ell**h_sl)[::-1], ell**(1/9)], np.r_[1, (ell**c_sl)[::-1], y_min])
    logticks(c, "x", [1e-3, 1e-2, 1e-1, 1])
    logticks(c, "y", [1e-6, 1e-4, 1e-2, 1])
    note(c, 4.5e-3, 6.5e-3, r"$\beta$-model")
    note(c, .062, 2.6e-5, "K41", ha="right")
    (x0, y0), (x1, y1) = c.transData.transform([(ell, 1), (1, ell)])
    angle = np.arctan2(y1 - y0, x1 - x0)                    # the Burgers line P = l/y on screen
    c.annotate("Burgers", (.013, ell/.013), xytext=(-6.5*np.sin(angle), 6.5*np.cos(angle)),
               textcoords="offset points", ha="center", va="center", fontsize=8, color=INK,
               rotation=np.degrees(angle), rotation_mode="anchor")
    k = np.argmin(np.abs(c_sl - 1/3))                       # the point with P = l^(1/3) = 0.1
    lead(c, (ell**h_sl[k], ell**c_sl[k]), (.75, .25), "SL", ha="left")
    note(c, 6e-4, 1.6e-6, r"$\ell=10^{-3}$", ha="left")

    # (d) the four-point factor that carries the sign and the third moment
    d = axes(fig, (left[0], bottom, width, height), r"$z$", r"$\mathbb{P}(Z_s=z)$")
    tag(d, "d")
    values = np.array([-2.0, -1.0, 1.0, 2.0])
    for skew, colour, shift, solid in ((0.0, GREY, -.11, False), (.6, INK, .11, True)):
        weights = np.array([(1 + skew)/6, (1 - skew)/3, (1 + skew)/3, (1 - skew)/6])
        d.vlines(values + shift, 0, weights, color=colour, lw=MAIN, zorder=3)
        dot(d, values + shift, weights, colour, solid, 3.6, z=4)
    d.set(xlim=(-2.75, 2.75), ylim=(0, .7), xticks=[-2, -1, 1, 2], yticks=[0, .2, .4, .6])
    note(d, 1.11, .615, r"$s=0.6$")
    note(d, .66, .365, r"$s=0$", ha="right")
    note(d, -2.45, .625, r"$\mathbb{E}Z_s=0$", ha="left")
    note(d, -2.45, .545, r"$\mathbb{E}Z_s^3=-2s$", ha="left")

    # (e) compensated amplitude moments of the constructed She--Leveque family
    e = axes(fig, (left[1], bottom, width, height), r"$\ell$", r"$M_p(\ell)/\ell^{\zeta_p}$")
    tag(e, "e")
    scales = np.geomspace(1e-8, 1, 161)
    logaxes(e, (1e-8, 1), (.8, 14))
    guide(e, [1e-8, 1], [1, 1])
    gap = 10**(2/72*np.log10(14/.8)/height)               # 2 pt on the logarithmic y axis
    right = 10**-5.2                                        # right end of the labels
    for order, colour, label in ((2, BLUES[1], r"$2$"), (4, BLUES[3], r"$4$"),
                                 (6, BLUES[4], r"$p=6$")):
        ratio = np.array([sl_amplitude_moment(order, l) for l in scales])/scales**sheleveque(order)
        e.plot(scales, ratio, color=colour, lw=MAIN)
        if order == 6:                                      # above the curve, which falls with l
            y0, va = np.interp(np.log10(right) - 1.8, np.log10(scales), ratio)*gap, "bottom"
        else:
            y0, va = np.interp(np.log10(right), np.log10(scales), ratio)/gap, "top"
        note(e, right, y0, label, ha="right", va=va)
    logticks(e, "x", [1e-8, 1e-6, 1e-4, 1e-2, 1])
    logticks(e, "y", [1, 10])

    # (f) flatness of three realisations sharing the third moment -c l
    f = axes(fig, (left[2], bottom, width, height), r"$\ell$", r"$S_4/S_2^2$")
    tag(f, "f")
    scales = np.geomspace(1e-6, 1, 181)
    logaxes(f, (1e-6, 1), (.25, 2e6))
    model(f, "K41", scales, np.full_like(scales, 1.5))
    sl = np.array([sl_amplitude_moment(4, l)/sl_amplitude_moment(2, l)**2 for l in scales])
    model(f, "SL", scales, 1.5*sl)
    model(f, "Burgers", scales,
          1.5*burgers_amplitude_moment(4, scales)/burgers_amplitude_moment(2, scales)**2)
    logticks(f, "x", [1e-6, 1e-4, 1e-2, 1])
    logticks(f, "y", [1, 1e2, 1e4, 1e6])
    note(f, 2e-6, 9e2, "Burgers", ha="left")
    note(f, 2e-6, 5.2, "SL", ha="left", va="bottom")
    note(f, 2e-6, 1.05, "K41", ha="left", va="top")
    zoom = axes(fig, (left[2] + .60, bottom + .70, .55, .44))
    model(zoom, "K41", scales, np.full_like(scales, 1.5))
    model(zoom, "SL", scales, 1.5*sl)
    logaxes(zoom, (1e-6, 1), y=False)
    zoom.set(ylim=(1.2, 4), yticks=[2, 3, 4])
    logticks(zoom, "x", [1e-6, 1e-4, 1e-2, 1], minor="decades")
    zoom.set_xticklabels([])
    return finish(fig, "fig3-realisation")


# ------------------------------------------------------------------ multiplicative cascades
BINARY_W = (1.4, .6)          # multipliers for the binary digits 0 and 1 in panel (a)
DEPTH = 7                     # rows of panel (a)
POINT = .2                    # the outlined branch is the one that contains this point


def cell_products(n):
    """Products W_0 ... W_{n-1} on the 2^n dyadic cells of level n, from left to right."""
    values = np.ones(1)
    for _ in range(n):
        values = np.column_stack([values*BINARY_W[0], values*BINARY_W[1]]).ravel()
    return values


def cascade():
    height = 2.50
    fig = canvas(height)
    plot_bottom, plot_height = .40, 1.86

    # (a) the family X_l on the unit interval with two-point multipliers, in inches
    a = sheet(fig, xlim=(0, WIDTH), ylim=(0, height))
    x0, x1, y_top, row = .44, 2.00, 2.02, .158
    span = x1 - x0
    lo, hi = np.log(BINARY_W[1]**DEPTH), np.log(BINARY_W[0]**DEPTH)
    shades = LinearSegmentedColormap.from_list("cells", SEQUENTIAL(np.linspace(.04, .98, 64)))

    def shade(v):
        return shades((np.log(v) - lo)/(hi - lo))
    a.text(x0 - .03, plot_bottom + plot_height + 5.0/72, "(a)", ha="right", va="baseline",
           fontsize=9)
    for n in range(DEPTH + 1):
        values = cell_products(n)
        widths = span/2**n
        gap = .012 if n < 5 else 0.0
        y = y_top - n*row
        for k, v in enumerate(values):
            a.add_patch(Rectangle((x0 + k*widths + gap/2, y - row*.80), widths - gap, row*.80,
                                  fc=shade(v), ec="none", lw=0))
        branch = int(POINT*2**n)
        a.add_patch(Rectangle((x0 + branch*widths + gap/2, y - row*.80), widths - gap, row*.80,
                              fc="none", ec=INK, lw=.8, zorder=5))
        note(a, .03, y - row*.40, r"$\ell=1$" if n == 0 else r"$2^{-%d}$" % n, ha="left")
    # the product on a finer level as a profile
    fine = cell_products(9)
    base = y_top - (DEPTH + 1)*row - .26
    tall = .20
    xs = x0 + span*np.arange(fine.size + 1)/fine.size
    a.fill_between(np.repeat(xs, 2)[1:-1], base, base + tall*np.repeat(fine, 2)/fine.max(),
                   color=INK, lw=0)
    a.plot([x0, x1], [base, base], color=INK, lw=HAIR)
    note(a, .03, base + .06, r"$2^{-9}$", ha="left")
    a.plot(x0 + span*POINT, base - .05, marker="^", ms=4.0, color=INK, mec=INK, mew=.6,
           clip_on=False, zorder=6)
    note(a, x0 + span*POINT + .06, base - .055, r"$x=0.2$", ha="left")
    note(a, (x0 + x1)/2 - .05, .07,
         r"$X_\ell(x)=\bigl(\lambda^{-n}W_0(x)\cdots W_{n-1}(x)\bigr)^{1/3}$",
         va="baseline")
    key = colourbar(fig, (1.20, 2.165, .80, .055), shades, Normalize(lo, hi),
                    [np.log(.1), 0.0, np.log(10)], [r"$0.1$", r"$1$", r"$10$"],
                    orientation="horizontal")
    key.xaxis.set_ticks_position("top")
    key.tick_params(top=True, bottom=False, labeltop=True, labelbottom=False)
    note(a, 1.14, 2.192, r"$W_0\cdots W_{n-1}$", ha="right")

    # (b) distribution functions of the three multiplier laws for lambda = 2
    b = axes(fig, (2.50, plot_bottom, 1.12, plot_height), r"$w$", r"$\mathbb{P}(W\le w)$")
    tag(b, "b")
    lam = 2.0
    var = .2*np.log(lam)
    w = np.linspace(1e-4, 2.6, 700)
    normal = np.array([.5*(1 + erf((np.log(x) + var/2)/np.sqrt(2*var))) for x in w])
    guide(b, [1, 1], [0, .56])
    model(b, "K62", w, normal)
    beta = lam**(2.5 - 3)
    model(b, "beta", [0, 1/beta, 1/beta, 2.6], [1 - beta, 1 - beta, 1, 1])
    dot(b, 0, 1 - beta, BETA, True, 3.4)
    atoms = lam**(2/3)*(2/3)**np.arange(60)
    rate = 2*np.log(lam)
    mass = np.array([np.exp(-rate)*rate**n/factorial(n) for n in range(60)])
    order = np.argsort(atoms)
    b.step(np.r_[0, atoms[order], 2.6], np.r_[0, np.cumsum(mass[order]), 1], where="post",
           color=SL, lw=MAIN)
    b.set(xlim=(0, 2.6), ylim=(0, 1.04), xticks=[0, 1, 2], yticks=[0, .5, 1])
    b.set_yticklabels([r"$0$", r"$0.5$", r"$1$"])
    note(b, 1.07, .07, r"$\mathbb{E}W=1$", ha="left", colour=GREY)
    note(b, .62, .87, "log-normal")
    note(b, 1.5, .42, r"$\beta$-model", ha="left")
    lead(b, (1.50, np.cumsum(mass[order])[np.searchsorted(atoms[order], 1.50) - 1]),
         (1.92, .60), "log-Poisson", ha="center")
    note(b, 2.5, .22, r"$\lambda=2$", ha="right")

    # (c) the exact structure functions are staircases in the scale
    c = axes(fig, (4.08, plot_bottom, 1.12, plot_height), r"$\ell$", r"$S_p(\ell)$")
    tag(c, "c")
    logaxes(c, (1e-3, 1), (2e-6, 2.5))
    levels = np.arange(0, 11)
    edges = lam**(-levels.astype(float))
    scales = np.geomspace(1e-3, 1, 50)
    for order_p, colour, where in ((2, BLUES[1], (1.1e-2, .30)), (6, SL, (2.0e-2, 2.0e-5))):
        z = float(sheleveque(order_p))
        guide(c, scales, scales**z)
        c.step(np.r_[edges[::-1]], np.r_[lam**(-z*levels[::-1])], where="pre", color=colour,
               lw=MAIN)
        note(c, where[0], where[1], r"$p=%d$" % order_p)
    logticks(c, "x", [1e-3, 1e-2, 1e-1, 1])
    logticks(c, "y", [1e-5, 1e-3, 1e-1])
    return finish(fig, "fig4-cascade")


if __name__ == "__main__":
    admissible()
    realisation()
    cascade()
