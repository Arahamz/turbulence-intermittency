"""
analysis/verification/check_similarity.py

Numerical check of Section 7.5 of the paper (similarity near the breaking time) and of the
continuity in time of Proposition 7.5, for the cosine potential.

The profiles U_- and U_+ of the cubic normal form are evaluated from Cardano's formula,
and the functions Phi_p^+- by quadrature over the line.  The checks cover the jump of
U_+, the cube-root asymptotes, the limits of Phi_p^+- for large and small xi, the
relative differences between the Hopf--Lax structure functions and the similarity form
quoted in the text, the convergence of S_p(l, t) to S_p(l, t*), and the local and fitted
exponents quoted at t = 0.9999.

Usage: python check_similarity.py [workers]

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import sys
from multiprocessing import Pool

import mpmath as mp

import hp_common as H

mp.mp.dps = 30
M = mp.mpf(1)                                  # slope m of the cosine potential
B = 2*mp.pi**2/3                               # b_1 = u0'''(0)/6
A = mp.cbrt(M**4/B)                            # a_1


def sigma_minus(X):
    """The real root of (b/m) s^3 + m s = X."""
    P, Q = M**2/B, M*X/B
    if Q == 0:
        return mp.mpf(0)
    w = mp.cbrt(abs(Q)/2 + mp.sqrt(Q**2/4 + P**3/27))
    return mp.sign(Q)*(w - P/(3*w))


def sigma_plus(X):
    """For X != 0, the root of (b/m) s^3 - m s = X that has the sign of X."""
    P, Q = M**2/B, M*abs(X)/B
    disc = Q**2/4 - P**3/27
    if disc > 0:
        w = mp.cbrt(Q/2 + mp.sqrt(disc))
        r = w + P/(3*w)
    else:
        r = 2*mp.sqrt(P/3)*mp.cos(mp.acos(3*Q/(2*P)*mp.sqrt(3/P))/3)
    return mp.sign(X)*r


def U(sign, X):
    return -M*(sigma_minus(X) if sign < 0 else sigma_plus(X))


def Phi(sign, p, xi):
    """xi^(-1-p/3) int_R |U(X + xi) - U(X)|^p dX, in units in which it is of order one."""
    p, xi = mp.mpf(p), mp.mpf(xi)
    f = lambda X: abs(U(sign, X + xi) - U(sign, X))**p
    big = [mp.mpf(10)**k for k in range(0, 13)]
    pts = sorted(set([-mp.inf, mp.inf, -xi, -xi/2, mp.mpf(0)]
                     + [x*c for x in big for c in (1, -1)]
                     + [-xi + x*c for x in big for c in (1, -1)]))
    return mp.quad(f, pts)/xi**(1 + p/3)


def _hopf_lax(args):
    t, ell, orders = args
    mp.mp.dps = 30
    inc = H.Increments(H.cosine_potential(), mp.mpf(ell), t=mp.mpf(t))
    return args, {p: mp.nstr(inc.moment(p), 25) for p in orders}


def _phi(args):
    sign, p, xi = args
    mp.mp.dps = 30
    return args, mp.nstr(Phi(sign, p, xi), 25)


def main(workers):
    rep = H.Report("Section 7.5: similarity near the breaking time")
    a = A
    rep.check("a_1 = (3/(2 pi^2))^(1/3)", a, mp.cbrt(3/(2*mp.pi**2)), rtol="1e-28")
    # Normal-form profiles.
    for X in (mp.mpf("0.37"), mp.mpf("-2.1"), mp.mpf(15)):
        s = sigma_minus(X)
        rep.check(f"sigma_- solves the cubic at X = {mp.nstr(X, 3)}", (B/M)*s**3 + M*s, X,
                  rtol="1e-27")
        s = sigma_plus(X)
        rep.check(f"sigma_+ solves the cubic at X = {mp.nstr(X, 3)}", (B/M)*s**3 - M*s, X,
                  rtol="1e-27")
        rep.require(f"sigma_+ has the sign of X at X = {mp.nstr(X, 3)}", mp.sign(s) == mp.sign(X))
    eps = mp.mpf("1e-25")
    jump = U(1, -eps) - U(1, eps)
    rep.check("U_+ jumps by 2 m^2 / b^(1/2) at X = 0", jump, 2*M**2/mp.sqrt(B), rtol="1e-12")
    rep.check("U_- is continuous at X = 0", U(-1, -eps) - U(-1, eps), 0, atol="1e-24")
    for sign in (-1, 1):
        for X in (mp.mpf("1e9"), mp.mpf("-1e15")):
            rep.check(f"U_{'+' if sign > 0 else '-'}(X) / (-a X^(1/3)) at X = {mp.nstr(X, 2)}",
                      U(sign, X)/(-a*H.real_cbrt(X)), 1, rtol=f"{mp.nstr(3/abs(X)**(mp.mpf(2)/3), 3)}")

    I = {2: H.limit_integral(2), 4: H.limit_integral(4)}
    phi_jobs = [(sign, p, xi) for sign in (-1, 1) for p in (2, 4)
                for xi in ("1e-4", "1e-3", "0.1", "0.3", "1", "3", "10", "30", "100", "3e3", "1e6",
                           "1e8")]
    hl_jobs = []
    thetas = {"1e-4": ("0.1", "0.3", "1", "3", "10", "30", "100", "3e3")}
    for theta, xis in thetas.items():
        for sign in (-1, 1):
            t = 1 + sign*mp.mpf(theta)
            for xi in xis:
                ell = mp.mpf(xi)*mp.mpf(theta)**mp.mpf("1.5")
                hl_jobs.append((mp.nstr(t, 20), mp.nstr(ell, 20), ("2", "4")))
    # Local exponent of S_4 at t = 0.9999 and l = 1e-3, and continuity in time at l = 1e-3.
    for t in ("0.9999", "1", "1.0001"):
        for ell in (mp.mpf("1e-3")*mp.mpf("1.25"), mp.mpf("1e-3")/mp.mpf("1.25"),
                    mp.mpf("1e-3")*mp.exp(mp.mpf("1e-6")), mp.mpf("1e-3")*mp.exp(-mp.mpf("1e-6"))):
            hl_jobs.append((t, mp.nstr(ell, 25), ("4",)))
    for t in ("0.999999", "1.000001", "1"):
        hl_jobs.append((t, "1e-3", ("2", "4")))
    with Pool(workers) as pool:
        phis = dict(pool.map(_phi, phi_jobs, chunksize=1))
        hls = dict(pool.map(_hopf_lax, hl_jobs, chunksize=1))

    for sign in (-1, 1):
        tag = "+" if sign > 0 else "-"
        for p in (2, 4):
            big = mp.mpf(phis[(sign, p, "1e8")])
            rep.check(f"Phi_{p}^{tag}(xi) -> a^p I_p as xi -> infinity (xi = 1e8)", big,
                      a**p*I[p], rtol="2e-2" if p == 2 else "1e-3")
            r1, r2 = mp.mpf(phis[(sign, p, "1e-4")]), mp.mpf(phis[(sign, p, "1e-3")])
            slope = mp.log(r2/r1)/mp.log(10)
            expected = mp.mpf(2*p)/3 - 1 if sign < 0 else -mp.mpf(p)/3
            rep.check(f"Phi_{p}^{tag}(xi) ~ xi^({mp.nstr(expected, 4)}) as xi -> 0 "
                      "(slope between 1e-4 and 1e-3)", slope, expected, atol="1e-2")

    def rel(sign, t_text, ell_text, p, xi_text):
        S = mp.mpf(hls[(t_text, ell_text, ("2", "4"))][str(p)])
        ell = mp.mpf(ell_text)
        return S/(ell**(1 + mp.mpf(p)/3)*mp.mpf(phis[(sign, p, xi_text)])) - 1

    theta = mp.mpf("1e-4")
    worst = {2: mp.mpf(0), 4: mp.mpf(0)}
    far = {2: [], 4: []}
    for sign in (-1, 1):
        t_text = mp.nstr(1 + sign*theta, 20)
        for xi in thetas["1e-4"]:
            ell_text = mp.nstr(mp.mpf(xi)*theta**mp.mpf("1.5"), 20)
            for p in (2, 4):
                d = rel(sign, t_text, ell_text, p, xi)
                rep.note(f"t = {t_text}, xi = {xi}, p = {p}: relative difference {mp.nstr(d, 5)}")
                if xi == "3e3":
                    far[p].append(abs(d))
                else:
                    worst[p] = max(worst[p], abs(d))
    rep.check("Sec. 7.5: largest difference at |t-t*| = 1e-4, 0.1 <= xi <= 100, order 4 (about 1%)",
              worst[4], mp.mpf("0.01"), atol="0.0035")
    rep.check("Sec. 7.5: largest difference at |t-t*| = 1e-4, 0.1 <= xi <= 100, order 2 (about 5%)",
              worst[2], mp.mpf("0.05"), atol="0.0075")
    rep.check("Sec. 7.5: difference at xi = 3e3, order 4 (9%, larger side)", max(far[4]),
              mp.mpf("0.09"), atol="0.0075")
    rep.check("Sec. 7.5: difference at xi = 3e3, order 2 (16%, larger side)", max(far[2]),
              mp.mpf("0.16"), atol="0.0075")
    # Local exponent of S_4 at l = 1e-3.
    for t in ("0.9999", "1", "1.0001"):
        get = lambda e: mp.mpf(hls[(t, mp.nstr(e, 25), ("4",))]["4"])
        e0 = mp.mpf("1e-3")
        ratio = mp.log(get(e0*mp.mpf("1.25"))/get(e0/mp.mpf("1.25")))/(2*mp.log(mp.mpf("1.25")))
        exact = (mp.log(get(e0*mp.exp(mp.mpf("1e-6")))) - mp.log(get(e0*mp.exp(-mp.mpf("1e-6")))))/mp.mpf("2e-6")
        rep.note(f"t = {t}: local exponent of S_4 at l = 1e-3: derivative {mp.nstr(exact, 8)}, "
                 f"ratio-1.25 difference {mp.nstr(ratio, 8)}")
        if t == "0.9999":
            rep.check("Sec. 7.5: local exponent of S_4 at t = 0.9999, l = 1e-3 quoted as 2.311",
                      exact, mp.mpf("2.311"), atol="0.0005")
            rep.check("Sec. 7.5: slope of log S_4 between 8e-4 and 1.25e-3 at t = 0.9999 quoted "
                      "as 2.311", ratio, mp.mpf("2.311"), atol="0.0005")
            rep.require("Sec. 7.5: both values lie below 7/3 and 4",
                        max(exact, ratio) < mp.mpf(7)/3)
    # Continuity in time at a fixed scale.
    at = hls[("1", "1e-3", ("2", "4"))]
    for t in ("0.999999", "1.000001"):
        near = hls[(t, "1e-3", ("2", "4"))]
        for p in ("2", "4"):
            rep.check(f"Proposition 7.5: S_{p}(1e-3, t) -> S_{p}(1e-3, t*) (t = {t})", mp.mpf(near[p]), mp.mpf(at[p]),
                      rtol="1e-3")
    return rep.summary()


if __name__ == "__main__":
    failed = main(int(sys.argv[1]) if len(sys.argv) > 1 else 4)
    sys.exit(1 if failed else 0)
