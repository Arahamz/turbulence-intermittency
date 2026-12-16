"""
analysis/verification/check_running_text.py

Numerical and symbolic check of statements in the running text of the paper and of
Proposition 6.11: velocity jumps and the energy dissipated at shocks, the time threshold
pi^2/4 for the cosine potential, the illustrative numbers of Remark 2.9 and of Figure 2,
the recursion of the She--Leveque exponents, the cascade bounds on the third absolute
moment, the consequences of the exponents at the breaking time quoted after Theorem 7.3,
and the flatness values and exponent differences quoted in Sections 8.1 and 8.2.

Usage: python check_running_text.py

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import sys

import mpmath as mp
import sympy as sp

import hp_common as H

mp.mp.dps = 30


# ---------------------------------------------------------------------------------------
# Proposition 6.11: functions of bounded variation

def saw(x):
    return x - mp.floor(x) - mp.mpf(1)/2


class PiecewiseLinear:
    """u(x) = sum_k J_k w(x - x_k) with J_k > 0: periodic, with slope sum_k J_k between
    the jumps and a jump -J_k at each x_k.  Structure functions are exact finite sums,
    because the increment over a fixed l is piecewise constant in x."""

    def __init__(self, jumps):
        self.jumps = [(mp.mpf(x) % 1, mp.mpf(J)) for x, J in jumps]   # J > 0: a drop of J
        self.slope = sum(J for _, J in self.jumps)

    def increment(self, x, ell):
        drops = 0
        for xk, J in self.jumps:
            # number of points xk + n in (x, x + l]
            drops += J*(mp.floor(x + ell - xk) - mp.floor(x - xk))
        return self.slope*ell - drops

    def moment(self, f, ell):
        """int_0^1 f(u(x + l) - u(x)) dx by a sweep over the break points: crossing
        xk - l from the left, the jump at xk enters the window (x, x + l] and the
        increment falls by J; crossing xk it leaves the window and the increment rises."""
        events = sorted([((xk - ell) % 1, -J) for xk, J in self.jumps]
                        + [(xk, J) for xk, J in self.jumps], key=lambda e: e[0])
        first = events[0][0]
        value = self.increment(first/2, ell)
        total = first*f(value)
        for k, (pos, change) in enumerate(events):
            value += change
            nxt = events[k + 1][0] if k + 1 < len(events) else mp.mpf(1)
            total += (nxt - pos)*f(value)
        return total


def smooth_plus_jumps_moment(f, ell):
    """u(x) = w(x) + 0.3 w(2x + 0.1) + 0.1 sin(2 pi x): jumps -1 at 0 and -0.3 at 0.45
    and 0.95, and a smooth part.  Integrated by quadrature between break points."""
    u = lambda x: saw(x) + mp.mpf("0.3")*saw(2*x + mp.mpf("0.1")) + mp.sin(2*mp.pi*x)/10
    jumps = [mp.mpf(0), mp.mpf("0.45"), mp.mpf("0.95")]
    cuts = sorted(set([mp.mpf(0), mp.mpf(1)] + jumps + [(x - ell) % 1 for x in jumps]))
    g = lambda x: f(u(x + ell) - u(x))
    return mp.quad(g, cuts)


def burgers_energy(t):
    """(1/2) int_0^1 u(x, t)^2 dx for the cosine potential after breaking, written in the
    Lagrangian variable over the feet that are not omitted."""
    pot = H.cosine_potential()
    ys = H.cosine_shock_foot(mp.mpf(t))
    f = lambda y: pot.u0(y)**2*H.lagrangian_slope(pot, y, mp.mpf(t))
    return mp.quad(f, [ys, mp.mpf(1)/4, mp.mpf(1)/2, mp.mpf(3)/4, 1 - ys])/2


def main():
    rep = H.Report("Running text")

    # Proposition 6.11, finitely many jumps and a smooth part.
    for p in ("1.5", "2", "3", "4"):
        pp = mp.mpf(p)
        limit = 1 + 2*mp.mpf("0.3")**pp
        vals = [smooth_plus_jumps_moment(lambda d: abs(d)**pp, mp.mpf(e))/mp.mpf(e)
                for e in ("1e-4", "1e-6", "1e-8")]
        rep.note(f"Proposition 6.11, smooth part and three jumps, S_{p}/l: "
                 + ", ".join(mp.nstr(v, 12) for v in vals) + f"; limit {mp.nstr(limit, 12)}")
        rep.check(f"Proposition 6.11: S_{p}/l -> sum |J|^p (three jumps, smooth part), l = 1e-8",
                  vals[-1], limit, rtol=f"{mp.nstr(50*mp.mpf('1e-8')**(min(pp - 1, mp.mpf(1))), 3)}")
    vals = [smooth_plus_jumps_moment(lambda d: d**3, mp.mpf(e))/mp.mpf(e) for e in ("1e-4", "1e-8")]
    rep.check("Proposition 6.11: (1/l) int (du)^3 -> sum J^3 (three jumps, smooth part)", vals[-1],
              -(1 + 2*mp.mpf("0.3")**3), rtol="1e-6")
    # Infinitely many jumps, J_k = 1/k^2 at frac(k sqrt 2), truncated where the tail is
    # below the tolerance of the comparison.
    K = 3000
    u = PiecewiseLinear([(k*mp.sqrt(2), mp.mpf(1)/k**2) for k in range(1, K + 1)])
    for p in ("2", "3"):
        pp = mp.mpf(p)
        limit = mp.zeta(2*pp) - mp.nsum(lambda k: k**(-2*pp), [K + 1, mp.inf])
        vals = [u.moment(lambda d: abs(d)**pp, mp.mpf(e))/mp.mpf(e) for e in ("1e-5", "1e-7", "1e-9")]
        rep.note(f"Proposition 6.11, {K} jumps 1/k^2, S_{p}/l at l = 1e-5, 1e-7, 1e-9: "
                 + ", ".join(mp.nstr(v, 12) for v in vals) + f"; limit {mp.nstr(limit, 12)}")
        rep.check(f"Proposition 6.11: S_{p}/l -> sum |J_k|^p with infinitely many jumps (l = 1e-9)",
                  vals[-1], limit, rtol="1e-4")
    v = u.moment(lambda d: d**3, mp.mpf("1e-9"))/mp.mpf("1e-9")
    rep.check("Proposition 6.11: (1/l) int (du)^3 -> sum J_k^3 with infinitely many jumps",
              v, -(mp.zeta(6) - mp.nsum(lambda k: k**-6, [K + 1, mp.inf])), rtol="1e-4")
    # Hopf--Lax velocity after breaking: the third moment over l tends to the cube of the
    # jump, and the energy decays at the rate |J|^3/12.
    pot = H.cosine_potential()
    for t in ("1.5", "2", "4"):
        t = mp.mpf(t)
        ys = H.cosine_shock_foot(t)
        J = pot.u0(ys) - pot.u0(1 - ys)                         # u(0+) - u(0-)
        rep.require(f"t = {mp.nstr(t, 3)}: the jump at the shock is negative", J < 0, mp.nstr(J, 10))
        h = mp.mpf("1e-8")
        rate = (burgers_energy(t + h) - burgers_energy(t - h))/(2*h)
        rep.check(f"Proposition 6.11: d/dt (1/2) int u^2 = -|J|^3/12 at t = {mp.nstr(t, 3)}", rate,
                  -abs(J)**3/12, rtol="1e-12")
        inc = H.Increments(pot, mp.mpf("1e-7"), t=t)
        cube = inc.moment(3, signed=True)/mp.mpf("1e-7")
        rep.check(f"Proposition 6.11: (1/l) int (du)^3 -> J^3 at t = {mp.nstr(t, 3)} (l = 1e-7)",
                  cube, J**3, rtol="1e-5")
        S2 = inc.moment(2)/mp.mpf("1e-7")
        rep.check(f"Proposition 6.11: S_2/l -> J^2 at t = {mp.nstr(t, 3)} (l = 1e-7)", S2, J**2,
                  rtol="1e-5")

    # Text after Theorem 6.9: the sufficient condition of Theorem 6.7 for the cosine
    # potential, t > 1/(8 (max psi - min psi)) = pi^2/4.
    z = sp.symbols("z", real=True)
    psi = sp.cos(2*sp.pi*z)/(4*sp.pi**2)
    spread = sp.maximum(psi, z, sp.Interval(0, 1)) - sp.minimum(psi, z, sp.Interval(0, 1))
    rep.require("Text after Theorem 6.9: threshold 1/(8 (max psi - min psi)) = pi^2/4",
                sp.simplify(1/(8*spread) - sp.pi**2/4) == 0)
    rep.require("Text after Theorem 6.9: m = 1 at y0 = 0 (cosine potential)",
                sp.simplify(sp.diff(psi, z, 2).subs(z, 0) + 1) == 0
                and sp.minimum(sp.diff(psi, z, 2), z, sp.Interval(0, 1)) == -1)

    # Remark 2.9 and Proposition 2.7(i): zeta_p <= p/3 - (p - 3)(zeta_2 - 2/3).
    for pnum, text in ((4, "1.28"), (6, "1.84"), (12, "3.52")):
        bound = sp.Rational(pnum, 3) - (pnum - 3)*(sp.Rational(72, 100) - sp.Rational(2, 3))
        rep.require(f"Remark 2.9: zeta_{pnum} <= {text} for zeta_2 = 0.72",
                    sp.nsimplify(bound) == sp.Rational(text))
    # Remark 2.9: with zeta_2 = 0.72 and zeta_3 = 1, every zeta_6 in [1, 1.84] occurs.
    # Interpolate through (0, 0), (2, 0.72), (3, 1) and (6, v), then keep the exponent
    # constant.  Concavity and monotonicity require 0 <= (v - 1)/3 <= 0.28, and then
    # zeta_6 = v; the cross-order inequality and monotonicity exclude every other value.
    slopes_ok = []
    for v in (sp.Integer(1), sp.Rational(142, 100), sp.Rational(184, 100)):
        s_after = (v - 1)/3
        slopes = [sp.Rational(72, 100)/2, 1 - sp.Rational(72, 100), s_after]
        slopes_ok.append(all(a >= b for a, b in zip(slopes, slopes[1:])) and s_after >= 0)
    too_high = (sp.Rational(185, 100) - 1)/3 > 1 - sp.Rational(72, 100)
    rep.require("Remark 2.9: zeta_6 = 1, 1.42 and 1.84 are attained with zeta_2 = 0.72, zeta_3 = 1",
                all(slopes_ok))
    rep.require("Remark 2.9: zeta_6 = 1.85 is not concave with zeta_2 = 0.72, zeta_3 = 1", too_high)
    # Section 8.1: flatness of the realising family with the signed third moment fixed.
    # X = A Y Z with Y and Z independent and E|Z|^p = (2^p + 2)/3; for the Kolmogorov
    # exponents Y = l^(1/3), for the Burgers exponents Y = min(1, l/U) with U uniform, so that
    # E Y^p = l + (l^p - l)/(1 - p) for p != 1 and E Y = l (1 + |log l|).
    ell = sp.symbols("ell", positive=True)
    z_flat = sp.Rational(2**4 + 2, 3)/sp.Rational(2**2 + 2, 3)**2
    rep.require("Section 8.1: the Kolmogorov realisation has flatness 3/2 at every separation",
                z_flat == sp.Rational(3, 2), str(z_flat))
    y_moment = lambda pw: ell + (ell**pw - ell)/(1 - pw)
    burgers_flat = z_flat*y_moment(4)/y_moment(2)**2
    rep.require("Section 8.1: the Burgers realisation has flatness ~ 1/(2 l)",
                sp.limit(ell*burgers_flat, ell, 0, "+") == sp.Rational(1, 2),
                str(sp.limit(ell*burgers_flat, ell, 0, "+")))
    # Section 8.2: differences between the Kolmogorov and She--Leveque exponents.
    sl = lambda pw: sp.Rational(pw, 9) + 2*(1 - sp.Rational(2, 3)**sp.Rational(pw, 3))
    rep.check("Section 8.2: zeta_2(SL) - 2/3 quoted as 0.0293", sp.N(sl(2) - sp.Rational(2, 3), 30),
              mp.mpf("0.0293"), atol="5.0001e-5")
    rep.require("Section 3.1: 2 - zeta_6(SL) = 2/9 exactly", sp.simplify(2 - sl(6) - sp.Rational(2, 9)) == 0)
    rep.check("Section 8.1: zeta_4(SL) - 2 zeta_2(SL) quoted as -0.11",
              sp.N(sl(4) - 2*sl(2), 30), mp.mpf("-0.11"), atol="5.0001e-3")
    # Section 3.2: E Z_s^2 = 2 and E Z_s^3 = -2s give the skewness -s/sqrt(2).
    s_ = sp.symbols("s_", nonnegative=True)
    law = ((-2, (1 + s_)/6), (2, (1 - s_)/6), (1, (1 + s_)/3), (-1, (1 - s_)/3))
    m2 = sum(sp.Integer(z)**2*w for z, w in law)
    m3 = sum(sp.Integer(z)**3*w for z, w in law)
    rep.require("Section 3.2: the skewness of Z_s is -s/sqrt(2)",
                sp.simplify(m3/m2**sp.Rational(3, 2) + s_/sp.sqrt(2)) == 0)
    # Section 6.4: for u = w/t the sawtooth limits are 2/t (p = 1) and t^-p (p > 1).
    l_, t_ = sp.symbols("l_ t_", positive=True)
    saw = lambda pw: (1 - l_)*(l_/t_)**pw + l_*((1 - l_)/t_)**pw
    rep.require("Section 6.4: S_1(l)/l -> 2/t for u = w/t",
                sp.simplify(sp.limit(saw(1)/l_, l_, 0, "+") - 2/t_) == 0)
    rep.require("Section 6.4: S_p(l)/l -> t^-p for u = w/t at p = 2, 3/2 and 4",
                all(sp.simplify(sp.limit(saw(pw)/l_, l_, 0, "+") - t_**(-pw)) == 0
                    for pw in (2, sp.Rational(3, 2), 4)))
    q = sp.symbols("q", nonnegative=True)

    # Figure 2 and Proposition 5.4: the log-normal exponents with mu = 0.2.
    mu = sp.Rational(1, 5)
    k62 = q/3 - mu*q*(q - 3)/18
    crit = sp.solve(sp.diff(k62, q), q)
    zeros = sp.solve(k62, q)
    rep.require("Figure 2: the log-normal exponents (mu = 0.2) have their maximum at p = 16.5",
                crit == [sp.Rational(33, 2)])
    rep.require("Figure 2: the log-normal exponents are negative beyond p = 33", sorted(zeros) == [0, 33]
                and k62.subs(q, 34) < 0)
    m_ = sp.symbols("mu", positive=True)
    k62g = q/3 - m_*q*(q - 3)/18
    rep.require("Prop. 5.4: maximum at 3/2 + 3/mu and second zero at 3 + 6/mu",
                sp.simplify(sp.solve(sp.diff(k62g, q), q)[0] - (sp.Rational(3, 2) + 3/m_)) == 0
                and any(sp.simplify(r - (3 + 6/m_)) == 0 for r in sp.solve(k62g, q)))
    # The She--Leveque recursion with tau_q = zeta_{3q} - q.
    x = sp.symbols("x", real=True)
    zsl = lambda v: v/9 + 2*(1 - sp.Rational(2, 3)**(v/3))
    tau = lambda v: zsl(3*v) - v
    rel = sp.simplify(tau(x + 2) - sp.Rational(5, 3)*tau(x + 1) + sp.Rational(2, 3)*tau(x)
                      + sp.Rational(2, 9))
    numeric = max(abs(float((tau(x + 2) - sp.Rational(5, 3)*tau(x + 1) + sp.Rational(2, 3)*tau(x)
                             + sp.Rational(2, 9)).subs(x, v).evalf(40)))
                  for v in (sp.Rational(-13, 10), 0, sp.Rational(7, 10), sp.Rational(5, 2), 11))
    rep.require("Section 5: tau_{q+2} - (5/3) tau_{q+1} + (2/3) tau_q + 2/9 = 0",
                rel == 0 or numeric < 1e-30, f"largest residual {numeric:.1e}")
    rep.require("Section 5: tau_0 = tau_1 = 0", tau(0) == 0 and sp.simplify(tau(1)) == 0)
    rep.require("Prop. 5.4: zeta_4 < 2 zeta_2 for She--Leveque",
                float(zsl(4)) < 2*float(zsl(2)))
    # Cascade: the third moment lambda^(-n(l)) lies in [l, lambda l).
    ok = True
    for lam in (mp.mpf(2), mp.mpf("1.7"), mp.mpf(10)):
        for e in (mp.mpf("0.3"), mp.mpf("1e-3"), mp.mpf("0.125"), mp.mpf("1e-7")):
            n = 0                                   # n(l) = max{k : lam^k <= 1/l}
            while lam**(n + 1)*e <= 1:
                n += 1
            ok = ok and e <= lam**(-n) < lam*e
    rep.require("Section 5: l <= lambda^(-n(l)) < lambda l", ok)

    # After Theorem 7.3: properties of zeta_p = min(p, 1 + p/3).
    zp = sp.Min(q, 1 + q/3)
    rep.require("zeta_3 = 2 and zeta_4 - 2 zeta_2 = -1 for min(p, 1 + p/3)",
                zp.subs(q, 3) == 2 and sp.simplify(zp.subs(q, 4) - 2*zp.subs(q, 2)) == -1)
    rep.require("min(p, 1) <= min(p, 1 + p/3) <= p", all(
        min(v, 1) <= min(v, 1 + v/3) <= v for v in [0.1*j for j in range(0, 80)]))
    h = sp.symbols("h", real=True)
    worst = 0
    for hv in [sp.Rational(1, 3) + sp.Rational(j, 30) for j in range(0, 21)]:
        C = max(float(min(v, 1 + v/3) - v*hv) for v in [0.001*j for j in range(0, 20001)])
        worst = max(worst, abs(C - 1.5*(1 - float(hv))))
    rep.check("C(h) = (3/2)(1 - h) on [1/3, 1] for min(p, 1 + p/3)", worst, 0, atol="1e-3")
    # Two-class formula with (kappa, h) = (0, 1) and (1, 1/3).
    rep.require("min over the classes (kappa + p h): min(p, 1 + p/3)", all(
        min(0 + v*1, 1 + v/3) == min(v, 1 + v/3) for v in [0.25*j for j in range(0, 40)]))
    # Distance at which an increment of size l^h occurs near a preshock.
    r, ell_s, a_s, h_s = sp.symbols("r ell a h", positive=True)
    sol = sp.solve(sp.Eq(ell_s*(a_s/3)*r**sp.Rational(-2, 3), ell_s**h_s), r)
    rep.require("An increment l^h occurs at distance of order l^(3(1-h)/2)", len(sol) == 1 and
                sp.simplify(sp.diff(sp.log(sol[0]), ell_s)*ell_s - sp.Rational(3, 2)*(1 - h_s)) == 0)
    # zeta_2 = 5/3 corresponds to the energy spectrum k^(-8/3) and amplitudes k^(-4/3).
    rep.require("zeta_2 = 5/3 <-> E(k) ~ k^(-1-5/3) = k^(-8/3), |u_k| ~ k^(-4/3)",
                -1 - sp.Rational(5, 3) == sp.Rational(-8, 3) and sp.Rational(-8, 3)/2 == sp.Rational(-4, 3))
    return rep.summary()


if __name__ == "__main__":
    failed = main()
    sys.exit(1 if failed else 0)
