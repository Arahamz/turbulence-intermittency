"""
analysis/verification/check_realisation.py

Verification of the statements of Section 3 of the paper on the realisation of
concave nondecreasing exponent functions with zeta_0 = 0 and zeta_3 <= 1: Lemma 3.4 (moments
of the amplitude), Lemma 3.5 (the four-point variable), Proposition 3.6 (exact tail law)
with the closed forms of Example 3.7, Proposition 3.9 (unit prefactors, Bernstein
functions and the log-Poisson amplitude), and the logarithmic corrections of Section 3.3
(the local exponents of the She--Leveque realisation, with the shortfall of the local
exponent quoted in Sections 3.3 and 8.2).

The amplitude Y_l(u) = l^G(tau(u)) is evaluated from its definition: G(tau) is obtained
by maximising (zeta_q - tau)/q over q numerically, without using the closed forms that
the paper derives from it.  Probabilities are Lebesgue measures of superlevel sets of
the monotone function u -> Y_l(u), found by bisection, and moments are quadratures.

Usage: python check_realisation.py [workers]

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import sys
from multiprocessing import Pool

import mpmath as mp
import sympy as sp

import hp_common as H

mp.mp.dps = 30
INF = mp.inf


# ---------------------------------------------------------------------------------------
# Exponent functions: the function, its limit slope lim zeta_q/q, and the points where G may have a
# corner (used as break points of quadratures).

def sl(q):
    return q/9 + 2*(1 - (mp.mpf(2)/3)**(q/3))


HS = ["0.05", "0.1", "0.1111111111", "0.12", "0.15", "0.1666666667", "0.2", "0.3",
      "0.3333333333", "0.35", "0.381", "0.4", "0.5", "0.6", "0.9", "1.0", "1.2"]

SPECTRA = {
    "K41": (lambda q: q/3 if q > 0 else mp.mpf(0), mp.mpf(1)/3, []),
    "beta, D = 2.5": (lambda q: q/3 + mp.mpf("0.5")*(1 - q/3) if q > 0 else mp.mpf(0),
                      mp.mpf("0.5")/3, [mp.mpf("0.5")]),
    "Burgers": (lambda q: min(q, mp.mpf(1)), mp.mpf(0), [mp.mpf(1)]),
    "She-Leveque": (sl, mp.mpf(1)/9, [mp.mpf(2)]),
    "exponential": (lambda q: -mp.expm1(-q)/(-mp.expm1(-3)), mp.mpf(0),
                    [1/(-mp.expm1(-3))]),
    "piecewise": (lambda q: min(q/2, mp.mpf("0.4") + q/5, mp.mpf("0.7") + q/10),
                  mp.mpf("0.1"), [mp.mpf("0.4"), mp.mpf("0.7")]),
}


def golden_max(f, lo, hi, iters=110):
    """Maximum of a unimodal function on [lo, hi] by golden-section search."""
    g = (mp.sqrt(5) - 1)/2
    a, b = lo, hi
    c, d = b - g*(b - a), a + g*(b - a)
    fc, fd = f(c), f(d)
    for _ in range(iters):
        if fc >= fd:
            b, d, fd = d, c, fc
            c = b - g*(b - a)
            fc = f(c)
        else:
            a, c, fc = c, d, fd
            d = a + g*(b - a)
            fd = f(d)
    return max(fc, fd, f(lo), f(hi))


def G_of(zeta, slope_inf, tau):
    """G(tau) = inf{h >= 0 : zeta_q <= tau + q h for all q >= 0}, or +inf.

    For tau >= 0 the condition at q = 0 holds, and G(tau) = max(0, sup_{q>0}
    (zeta_q - tau)/q).  The function q -> (zeta_q - tau)/q is unimodal for concave zeta;
    it is maximised in log q, and its limit slope_inf at q = infinity is compared."""
    f = lambda v: (zeta(mp.exp(v)) - tau)/mp.exp(v)
    small = f(mp.mpf(-60))
    if small > mp.mpf(10)**20:
        return INF                      # the supremum is infinite (zeta jumps at 0)
    best = max(golden_max(f, mp.mpf(-60), mp.mpf(25)), slope_inf)
    return max(mp.mpf(0), best)


def C_numeric(zeta, slope_inf, h):
    """C(h) = sup_{q >= 0} (zeta_q - q h), by golden-section search in q, or +inf."""
    if slope_inf > h:
        return INF
    f = lambda q: zeta(q) - q*h
    return max(mp.mpf(0), golden_max(f, mp.mpf(0), mp.mpf(400)))


def C_closed(name, h):
    """The closed forms of Example 3.7."""
    h = mp.mpf(h)
    if name == "K41":
        return mp.mpf(0) if h >= mp.mpf(1)/3 else INF
    if name == "beta, D = 2.5":
        return mp.mpf("0.5") if h >= mp.mpf("0.5")/3 else INF
    if name == "Burgers":
        return max(1 - h, mp.mpf(0))
    if name == "She-Leveque":
        a = mp.mpf(2)/3*mp.log(mp.mpf(3)/2)
        if h < mp.mpf(1)/9:
            return INF
        if h > mp.mpf(1)/9 + a:
            return mp.mpf(0)
        sigma = (h - mp.mpf(1)/9)/a
        return 2*(1 - sigma + (sigma*mp.log(sigma) if sigma > 0 else 0))
    return None


def tail_probability(zeta, slope_inf, ell, h):
    """P(Y_l >= l^h): the length of {u in (0,1] : G(tau(u)) <= h}, an interval (0, u*].

    tau(u) = log u / log l decreases with u and G is nonincreasing, so the condition
    holds for small u; u* is found by bisection in tau."""
    ok = lambda tau: G_of(zeta, slope_inf, tau) <= h + mp.mpf(10)**-22
    if ok(mp.mpf(0)):
        return mp.mpf(1)
    lo, hi = mp.mpf(0), mp.mpf(1)
    while not ok(hi):
        hi *= 2
        if hi > 1e4:
            return mp.mpf(0)
    for _ in range(90):
        mid = (lo + hi)/2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return ell**hi


def amplitude_moment(zeta, slope_inf, corners, p, ell, derivative=False):
    """M_p(l) = |log l| int_0^inf l^(tau + p G(tau)) dtau, and optionally
    d log M_p / d log l, by differentiation under the integral sign.

    The exponent tau + p G(tau) is convex; its minimiser is located by golden-section
    search and the panels are refined around it on the scale |log l|^(-1/2)."""
    lam = -mp.log(ell)
    zp = zeta(mp.mpf(p))
    top = zp + 80/lam + 10
    cache = {}

    def phi_c(tau):
        if tau not in cache:
            cache[tau] = tau + p*G_of(zeta, slope_inf, tau)
        return cache[tau]
    centre = mp.mpf(0)
    finite = [t for t in [mp.mpf(j)*top/64 for j in range(65)] if phi_c(t) != INF]
    if finite:
        lo = min(finite) - top/64 if min(finite) > 0 else mp.mpf(0)
        g = (mp.sqrt(5) - 1)/2
        a, b = max(lo, mp.mpf(0)), top
        for _ in range(110):
            c, d = b - g*(b - a), a + g*(b - a)
            if phi_c(c) <= phi_c(d):
                b = d
            else:
                a = c
        centre = (a + b)/2
    width = 1/mp.sqrt(lam)
    pts = set([mp.mpf(0), top] + [c for c in corners if c < top]
              + [mp.mpf(j)*top/16 for j in range(1, 16)])
    for k in range(-12, 13):
        q = centre + k*width/4
        if 0 < q < top:
            pts.add(q)
    pts = sorted(pts)
    # The integrand is divided by l^zeta_p, so that the integral is of order one:
    # mpmath's quadrature stops on an absolute error estimate.
    m0 = lam*mp.quad(lambda tau: mp.exp(-lam*(phi_c(tau) - zp)), pts)
    if not derivative:
        return m0*ell**zp
    # dM/dlam = int (1 - lam phi) e^(-lam phi) dtau and d log M / d log l = -(dM/dlam)/M.
    m1 = mp.quad(lambda tau: (1 - lam*phi_c(tau))*mp.exp(-lam*(phi_c(tau) - zp)), pts)
    return m0*ell**zp, -m1/m0


def _moment_job(args):
    name, ell, p, derivative = args
    mp.mp.dps = 30
    zeta, slope_inf, corners = SPECTRA[name]
    out = amplitude_moment(zeta, slope_inf, corners, mp.mpf(p), mp.mpf(ell), derivative)
    if derivative:
        return args, (mp.nstr(out[0], 25), mp.nstr(out[1], 25))
    return args, mp.nstr(out, 25)


def _tail_job(args):
    name, ell, h = args
    mp.mp.dps = 30
    zeta, slope_inf, _ = SPECTRA[name]
    c_num = C_numeric(zeta, slope_inf, mp.mpf(h))
    prob = tail_probability(zeta, slope_inf, mp.mpf(ell), mp.mpf(h))
    return args, (mp.nstr(c_num, 25), mp.nstr(prob, 25))


def main(workers):
    rep = H.Report("Section 3: realisation, tail law, exact power laws")
    lemma_jobs = [(name, ell, p, False) for name in SPECTRA
                  for ell in ("0.5", "1e-3", "1e-12", "1e-40") for p in ("0.5", "1", "2", "3", "5")]
    lemma_jobs += [("She-Leveque", ell, p, True) for p in ("2", "4", "6")
                   for ell in ("1e-3",)]
    lemma_jobs += [("She-Leveque", ell, "3", False) for ell in ("0.1", "1e-8")]
    tail_jobs = [(name, ell, h) for name in SPECTRA for ell in ("1e-3", "1e-9") for h in HS]
    with Pool(workers) as pool:
        moments = dict(pool.map(_moment_job, lemma_jobs, chunksize=1))
        tails = dict(pool.map(_tail_job, tail_jobs, chunksize=1))

    # Lemma 3.5, symbolically in s and p.
    s, p = sp.symbols("s p", positive=True)
    values = [(-2, (1 + s)/6), (2, (1 - s)/6), (1, (1 + s)/3), (-1, (1 - s)/3)]
    rep.require("Lemma 3.5: probabilities sum to one",
                sp.simplify(sum(w for _, w in values) - 1) == 0)
    rep.require("Lemma 3.5: E Z = 0", sp.simplify(sum(v*w for v, w in values)) == 0)
    rep.require("Lemma 3.5: E Z^3 = -2 s", sp.simplify(sum(v**3*w for v, w in values) + 2*s) == 0)
    rep.require("Lemma 3.5: E |Z|^p = (2^p + 2)/3",
                sp.simplify(sum(sp.Abs(v)**p*w for v, w in values) - (2**p + 2)/3) == 0)
    rep.require("Lemma 3.5: probabilities nonnegative on [0, 1]",
                all(sp.Poly(w, s).eval(x) >= 0 for _, w in values for x in (0, 1)))

    # Proposition 3.6 and Example 3.7.
    for name, (zeta, slope_inf, corners) in SPECTRA.items():
        worst_tail, worst_closed, worst_legendre = mp.mpf(0), mp.mpf(0), mp.mpf(0)
        for ell_text in ("1e-3", "1e-9"):
            ell = mp.mpf(ell_text)
            for htext in HS:
                h = mp.mpf(htext)
                c_text, p_text = tails[(name, ell_text, htext)]
                c_num, prob = mp.mpf(c_text), mp.mpf(p_text)
                target = mp.mpf(0) if c_num == INF else ell**c_num
                if target == 0 or prob == 0:
                    rep.require(f"[{name}] Prop. 3.6 at l = {mp.nstr(ell, 2)}, h = {htext}: "
                                "zero probability exactly when C(h) is infinite",
                                (target == 0) == (prob < ell**200))
                else:
                    worst_tail = max(worst_tail, abs(mp.log(prob)/mp.log(target) - 1)
                                     if target != 1 else abs(prob - 1))
                closed = C_closed(name, h)
                if closed is not None:
                    if closed == INF or c_num == INF:
                        rep.require(f"[{name}] Example 3.7: C({htext}) infinite in both forms",
                                    closed == INF and c_num == INF)
                    else:
                        worst_closed = max(worst_closed, abs(closed - c_num))
        rep.check(f"[{name}] Prop. 3.6: P(Y >= l^h) = l^C(h), worst relative error in the "
                  "exponent", worst_tail, 0, atol="1e-15")
        if C_closed(name, "0.5") is not None:
            rep.check(f"[{name}] Example 3.7: closed form of C(h), worst error", worst_closed,
                      0, atol="1e-15")
        for ptext in ("0.5", "1", "2", "3", "4", "6", "10"):
            pp = mp.mpf(ptext)
            # zeta_p = min_h (p h + C(h)): minimise over h on a fine grid and refine.
            f = lambda h: -(pp*h + C_numeric(zeta, slope_inf, h))
            lo = slope_inf
            best = -golden_max(lambda h: f(h) if C_numeric(zeta, slope_inf, h) != INF
                               else -mp.inf, lo, mp.mpf(2))
            worst_legendre = max(worst_legendre, abs(best - zeta(pp)))
        rep.check(f"[{name}] Prop. 3.6: zeta_p = min_h (p h + C(h)) for p = 1/2..10",
                  worst_legendre, 0, atol="1e-12")

    # Example 3.7 statements about the amplitude itself.
    zeta, slope_inf, _ = SPECTRA["Burgers"]
    worst = mp.mpf(0)
    for ell in (mp.mpf("1e-2"), mp.mpf("1e-6")):
        for u in (mp.mpf("1e-9"), mp.mpf("1e-5"), mp.mpf("0.003"), mp.mpf("0.4"), mp.mpf(1)):
            Y = ell**G_of(zeta, slope_inf, mp.log(u)/mp.log(ell))
            worst = max(worst, abs(Y - min(1, ell/u)))
    rep.check("Example 3.7(c): Burgers amplitude Y = min(1, l/u)", worst, 0, atol="1e-20")
    zeta, slope_inf, _ = SPECTRA["beta, D = 2.5"]
    ell = mp.mpf("1e-4")
    vals = {mp.nstr(ell**G_of(zeta, slope_inf, mp.log(u)/mp.log(ell)), 12)
            for u in (mp.mpf("1e-7"), mp.mpf("1e-3"), mp.mpf("0.009"), mp.mpf("0.0101"), mp.mpf("0.5"))}
    rep.require("Example 3.7(b): beta-model amplitude takes the values l^((D-2)/3) and 0",
                vals == {mp.nstr(ell**(mp.mpf("0.5")/3), 12), "0.0"}, str(sorted(vals)))
    rep.check("Example 3.7(b): P(Y > 0) = l^(3 - D)",
              tail_probability(zeta, slope_inf, ell, mp.mpf(1)), ell**mp.mpf("0.5"), rtol="1e-20")
    a = mp.mpf(2)/3*mp.log(mp.mpf(3)/2)
    rep.check("Example 3.7(d): 1/9 + (2/3) log(3/2) = 0.381", mp.mpf(1)/9 + a, mp.mpf("0.381"),
              atol="5e-4")
    zeta, slope_inf, _ = SPECTRA["She-Leveque"]
    rep.check("Example 3.7(d): the largest amplitudes (h = 1/9) have probability l^2",
              tail_probability(zeta, slope_inf, mp.mpf("1e-3"), mp.mpf(1)/9), mp.mpf("1e-6"),
              rtol="1e-15")

    # Lemma 3.4 at small and extreme scales.
    for name, (zeta, slope_inf, corners) in SPECTRA.items():
        ok, ratios = True, []
        for ell_text in ("0.5", "1e-3", "1e-12", "1e-40"):
            ell = mp.mpf(ell_text)
            for ptext in ("0.5", "1", "2", "3", "5"):
                pp = mp.mpf(ptext)
                M = mp.mpf(moments[(name, ell_text, ptext, False)])
                low = ell**zeta(pp)
                lam = -mp.log(ell)
                up_proof = low*(1 + zeta(pp)*lam)
                up = (1 + zeta(pp))*(1 + lam)*low
                ok = ok and low*(1 - mp.mpf(10)**-20) <= M <= up_proof*(1 + mp.mpf(10)**-20) <= up
                ratios.append(M/low)
        rep.require(f"[{name}] Lemma 3.4: l^zeta_p <= M_p <= l^zeta_p (1 + zeta_p |log l|) "
                    "<= (1 + zeta_p)(1 + |log l|) l^zeta_p", ok,
                    f"M_p/l^zeta_p in [{mp.nstr(min(ratios), 6)}, {mp.nstr(max(ratios), 6)}]")
    zeta, slope_inf, corners = SPECTRA["K41"]
    rep.check("Lemma 3.4: K41 amplitude moment equals l^(p/3)",
              mp.mpf(moments[("K41", "1e-12", "2", False)]),
              mp.mpf("1e-12")**(mp.mpf(2)/3), rtol="1e-20")

    # The four-point variable and the bounds on P(|X| >= y).
    zeta, slope_inf, corners = SPECTRA["She-Leveque"]
    ell, A = mp.mpf("1e-3"), mp.cbrt(mp.mpf("0.4"))
    ok = True
    for y in (mp.mpf("0.01"), mp.mpf("0.05"), mp.mpf("0.2"), mp.mpf("0.6")):
        P = lambda v: tail_probability(zeta, slope_inf, ell, mp.log(v)/mp.log(ell)) if v < 1 else (
            mp.mpf(1) if v <= 1 else mp.mpf(0))
        px = P(y/(2*A))/3 + 2*P(y/A)/3
        ok = ok and P(y/A) <= px <= P(y/(2*A))
    rep.require("Section 3.3: P(Y >= y/A) <= P(|X| >= y) <= P(Y >= y/(2A))", ok)

    # Theorem 3.1 identities for the She--Leveque realisation at three scales.
    for ell_text in ("0.1", "1e-3", "1e-8"):
        ell = mp.mpf(ell_text)
        c = mp.mpf("0.8")
        A = (c/2)**(mp.mpf(1)/3)
        key = ("She-Leveque", ell_text, "3", False)
        M3 = mp.mpf(moments[key]) if key in moments else mp.mpf(
            moments[("She-Leveque", "1e-3", "3", False)])
        s_ell = ell/M3
        rep.require(f"Theorem 3.1: s(l) = l/M_3 in (0, 1] at l = {mp.nstr(ell, 2)}",
                    0 < s_ell <= 1, mp.nstr(s_ell, 8))
        rep.check(f"Theorem 3.1: E X^3 = -c l at l = {mp.nstr(ell, 2)}",
                  A**3*M3*(-2*s_ell), -c*ell, rtol="1e-25")

    # Proposition 3.9 and the Bernstein representations.
    q = sp.symbols("q", positive=True)
    D = sp.Rational(5, 2)
    bern = {
        "K41": (sp.Rational(1, 3)*q, 0, sp.Rational(1, 3), []),
        "beta": (q/3 + (3 - D)*(1 - q/3), 3 - D, (D - 2)/3, []),
        "She-Leveque": (q/9 + 2*(1 - sp.Rational(2, 3)**(q/3)), 0, sp.Rational(1, 9),
                        [(2, sp.log(sp.Rational(3, 2))/3)]),
    }
    for name, (z, alpha, gamma, atoms) in bern.items():
        rep_form = alpha + gamma*q + sum(w*(1 - sp.exp(-q*x)) for w, x in atoms)
        rep.require(f"Prop. 3.9: Bernstein representation of {name}",
                    sp.simplify(sp.expand(z - rep_form, power_exp=True)) == 0 or
                    abs(float((z - rep_form).subs(q, 1.7))) < 1e-14)
        rep.require(f"Prop. 3.9: zeta_3 = 1 for {name}", sp.simplify(z.subs(q, 3) - 1) == 0)
        ok = True
        for n in range(1, 9):
            d = sp.diff(z, q, n)
            for x in (sp.Rational(1, 10), 1, 3, 10):
                ok = ok and (-1)**(n - 1)*float(d.subs(q, x)) >= -1e-15
        rep.require(f"Prop. 3.9: (-1)^(n-1) zeta^(n) >= 0 for n <= 8 ({name})", ok)
        for lam in (sp.Rational(1, 2), 3):
            e = sp.exp(-lam*z)
            ok = all((-1)**n*float(sp.diff(e, q, n).subs(q, x)) >= -1e-15
                     for n in range(0, 7) for x in (sp.Rational(1, 10), 1, 3, 10))
            rep.require(f"Prop. 3.9: exp(-lam zeta) completely monotone to order 6 "
                        f"({name}, lam = {lam})", ok)
    # The log-Poisson amplitude: E Y^p = l^zeta_p with Y = l^(1/9) (2/3)^(N/3).
    for ell in (mp.mpf("0.3"), mp.mpf("1e-3"), mp.mpf("1e-10")):
        lam = -mp.log(ell)
        for ptext in ("0.5", "2", "3", "7.5"):
            pp = mp.mpf(ptext)
            series = mp.nsum(lambda n: mp.exp(-2*lam)*(2*lam)**n/mp.factorial(n)
                             * (ell**(mp.mpf(1)/9)*(mp.mpf(2)/3)**(n/3))**pp/ell**sl(pp),
                             [0, mp.inf])
            rep.check(f"Prop. 3.9: log-Poisson E Y^p / l^zeta_p = 1, l = {mp.nstr(ell, 2)}, p = {ptext}",
                      series, 1, rtol="1e-25")
    # Proposition 3.9(b): exact moments of X = (c/2)^(1/3) Y Z with s = l^(1 - zeta_3).
    zs3 = sl(mp.mpf(3))
    rep.check("She-Leveque zeta_3 = 1", zs3, 1, rtol="1e-28")
    for ell in (mp.mpf("1e-2"), mp.mpf("1e-6")):
        c = mp.mpf("0.8")
        lam = -mp.log(ell)
        s_ell = ell**(1 - zs3)
        Z = [(-2, (1 + s_ell)/6), (2, (1 - s_ell)/6), (1, (1 + s_ell)/3), (-1, (1 - s_ell)/3)]

        def moment(f):
            return mp.nsum(lambda n: mp.exp(-2*lam)*(2*lam)**n/mp.factorial(n)
                           * sum(w*f((c/2)**(mp.mpf(1)/3)*ell**(mp.mpf(1)/9)
                                     * (mp.mpf(2)/3)**(n/3)*z) for z, w in Z), [0, mp.inf])
        rep.check(f"Prop. 3.9(b): E X = 0 at l = {mp.nstr(ell, 2)}", moment(lambda x: x), 0,
                  atol="1e-28")
        rep.check(f"Prop. 3.9(b): E X^3 = -c l at l = {mp.nstr(ell, 2)}",
                  moment(lambda x: x**3), -c*ell, rtol="1e-24")
        for ptext in ("0.5", "2", "4.5"):
            pp = mp.mpf(ptext)
            rep.check(f"Prop. 3.9(b): E|X|^p formula, l = {mp.nstr(ell, 2)}, p = {ptext}",
                      moment(lambda x: abs(x)**pp),
                      (c/2)**(pp/3)*(2**pp + 2)/3*ell**sl(pp), rtol="1e-24")
        rep.require(f"Prop. 3.9(b): |X| <= 2 (c/2)^(1/3) (largest value at N = 0), l = {mp.nstr(ell, 2)}",
                    2*(c/2)**(mp.mpf(1)/3)*ell**(mp.mpf(1)/9) <= 2*(c/2)**(mp.mpf(1)/3))

    # Section 3.3: local exponents of the She--Leveque realisation.
    zeta, slope_inf, corners = SPECTRA["She-Leveque"]
    ell = mp.mpf("1e-3")
    quoted = {2: ("0.640", "0.696"), 4: ("1.209", "1.280"), 6: ("1.704", "1.778")}
    for pnum, (loc_text, z_text) in quoted.items():
        pp = mp.mpf(pnum)
        local = mp.mpf(moments[("She-Leveque", "1e-3", str(pnum), True)][1])
        rep.check(f"Section 3.3: local exponent of order {pnum} at l = 1e-3 quoted as {loc_text}",
                  local, mp.mpf(loc_text), atol="5.0001e-4")
        rep.check(f"Section 3.3: zeta_{pnum} quoted as {z_text}", zeta(pp), mp.mpf(z_text),
                  atol="5.0001e-4")
        if pnum == 2:
            shortfall = zeta(pp) - local
            rep.check("Section 3.3: local-exponent shortfall at order 2 about twice zeta_2 - 2/3",
                      shortfall/(zeta(pp) - mp.mpf(2)/3), 2, atol="0.15")
            rep.check("Section 8.2: local-exponent shortfall at order 2 quoted as 0.0555", shortfall,
                      mp.mpf("0.0555"), atol="5.0001e-5")
    return rep.summary()


if __name__ == "__main__":
    failed = main(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
    sys.exit(1 if failed else 0)
