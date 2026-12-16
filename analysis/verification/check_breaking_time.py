"""
analysis/verification/check_breaking_time.py

Numerical check of Lemma 7.2 and Theorem 7.3 (the exponents at the breaking time) and of
the numbers quoted in Section 7.3 of the paper.

Three periodic potentials are used: the cosine potential of the figures, a potential
without symmetry, and a potential whose strongest compression is attained at two points
with different constants b_i.  For each, the cube-root singularity of Lemma 7.2 and the
limits (i)-(iv) of Theorem 7.3 are compared with high-precision quadratures at scales
down to 1e-12.  For the cosine potential the entries of Table 2, the constant K, the
local exponents at the breaking time and the local exponents before and after it are
recomputed.  The quadratures are independent of the double-precision code that draws
the figures.

Usage: python check_breaking_time.py [workers]

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import sys
from multiprocessing import Pool

import mpmath as mp

import hp_common as H

POTENTIALS = {"cosine": H.cosine_potential,
              "skewed": H.skewed_potential,
              "two preshocks": H.two_preshock_potential}
ORDERS = ["0.5", "1", "1.25", "1.5", "2", "3", "4", "6"]
SCALES = ["1e-4", "1e-6", "1e-8", "1e-10", "1e-12"]
PAPER_SCALES = ["1e-3", "1e-4", "1e-5", "1e-6"]


def _moments(args):
    """Structure functions of all orders, and the signed cube, at one scale and time."""
    name, ell, t, grading, orders = args
    mp.mp.dps = 30
    pot = POTENTIALS[name]()
    inc = H.Increments(pot, ell, t=t, grading=grading)
    out = {p: mp.nstr(inc.moment(p), 28) for p in orders}
    if t is None:
        out["cube"] = mp.nstr(inc.moment(3, signed=True), 28)
    return (name, ell, t, grading), out


def _local_slope(args):
    """d log S_p / d log l (central difference with step 1e-6 in log l) and the centred
    finite difference with ratio 1.5 used for the figures."""
    name, ell_text, t, p = args
    mp.mp.dps = 30
    pot = POTENTIALS[name]()
    ell = mp.mpf(ell_text)
    h = mp.mpf("1e-6")
    s = {}
    for key, scale in (("+", ell*mp.exp(h)), ("-", ell*mp.exp(-h)),
                       ("r+", ell*mp.mpf("1.5")), ("r-", ell/mp.mpf("1.5"))):
        s[key] = H.Increments(pot, scale, t=t).moment(p)
    exact = (mp.log(s["+"]) - mp.log(s["-"]))/(2*h)
    ratio = (mp.log(s["r+"]) - mp.log(s["r-"]))/(2*mp.log(mp.mpf("1.5")))
    return (name, ell_text, t, p), (mp.nstr(exact, 20), mp.nstr(ratio, 20))


def lemma_checks(rep, pot):
    info = pot.preshocks()
    m, t = info["m"], info["t_star"]
    # (a) F is nondecreasing with F' = 0 only at the points y_i, and F(y + 1) = F(y) + 1.
    grid = [mp.mpf(j)/4000 for j in range(4000)]
    away = [y for y in grid if all(min(abs(y - yi), 1 - abs(y - yi)) > mp.mpf("1e-3")
                                   for yi in info["y"])]
    rep.require(f"[{pot.name}] Lemma 7.2(a): F' > 0 away from the points y_i",
                min(H.lagrangian_slope(pot, y, t) for y in away) > 0,
                f"min F' = {mp.nstr(min(H.lagrangian_slope(pot, y, t) for y in away), 6)}")
    rep.check(f"[{pot.name}] Lemma 7.2(a): F'(y_i) = 0",
              max(abs(H.lagrangian_slope(pot, yi, t)) for yi in info["y"]), 0, atol="1e-20")
    rep.check(f"[{pot.name}] Lemma 7.2(a): F(y+1) - F(y) = 1",
              H.lagrangian(pot, mp.mpf("0.3") + 1, t) - H.lagrangian(pot, mp.mpf("0.3"), t),
              1, rtol="1e-25")
    # Uniqueness of the Hopf--Lax minimiser: z -> psi(z) + (x - z)^2/(2t) is minimised only
    # at F^{-1}(x).  Checked against a brute-force search on a grid of candidate feet.
    for x in (mp.mpf("0.137"), info["x"][0] + mp.mpf("1e-3"), info["x"][0] - mp.mpf("1e-3")):
        foot = H.invert_lagrangian(pot, x, t)
        zs = [x - 1 + mp.mpf(j)/4000 for j in range(8001)]
        cost = [pot.psi(z) + (x - z)**2/(2*t) for z in zs]
        best = zs[min(range(len(zs)), key=lambda j: cost[j])]
        rep.check(f"[{pot.name}] Lemma 7.2(a): grid minimiser at x = {mp.nstr(x, 6)}",
                  best, foot, atol="3e-4")
    # (b) cube-root singularity and (c) the Hoelder quotient.
    for yi, ai, xi in zip(info["y"], info["a"], info["x"]):
        ui = pot.u0(yi)
        for k in (6, 12, 18):
            for sgn in (1, -1):
                r = sgn*mp.mpf(10)**(-k)
                y = H.invert_lagrangian(pot, xi + r, t)
                du = pot.u0(y) - ui
                ratio = du/(-ai*mp.sign(r)*abs(r)**(mp.mpf(1)/3))
                slope = pot.du0(y)/H.lagrangian_slope(pot, y, t)
                ratio_x = slope/(-(ai/3)*abs(r)**(-mp.mpf(2)/3))
                tol = 20*mp.mpf(10)**(-k/3)
                rep.check(f"[{pot.name}] Lemma 7.2(b): increment ratio, y_i = "
                          f"{mp.nstr(yi, 4)}, r = {mp.nstr(r, 2)}", ratio, 1, rtol=tol)
                rep.check(f"[{pot.name}] Lemma 7.2(b): gradient ratio, y_i = "
                          f"{mp.nstr(yi, 4)}, r = {mp.nstr(r, 2)}", ratio_x, 1, rtol=tol)
        r = mp.mpf("1e-15")
        q = abs(pot.u0(H.invert_lagrangian(pot, xi + r, t))
                - pot.u0(H.invert_lagrangian(pot, xi - r, t)))/(2*r)**(mp.mpf(1)/3)
        rep.check(f"[{pot.name}] Lemma 7.2(d): Hoelder quotient at y_i = "
                  f"{mp.nstr(yi, 4)} tends to 2^(2/3) a_i", q, mp.cbrt(4)*ai, rtol="1e-4")


def theorem_limits(pot):
    info = pot.preshocks()
    a = info["a"]
    I = {p: H.limit_integral(p) for p in ("2", "3", "4", "6")}
    lim = {p: H.gradient_integral(pot, mp.mpf(p)) for p in ("0.5", "1", "1.25")}
    lim["1.5"] = 2*sum((ai/3)**mp.mpf("1.5") for ai in a)
    for p in ("2", "3", "4", "6"):
        lim[p] = I[p]*sum(ai**mp.mpf(p) for ai in a)
    lim["cube"] = -I["3"]*sum(ai**3 for ai in a)
    lim["flatness"] = I["4"]*sum(ai**4 for ai in a)/(I["2"]*sum(ai**2 for ai in a))**2
    return lim, I


def compensated(p, ell, value):
    p, ell = mp.mpf(p), mp.mpf(ell)
    if p < mp.mpf("1.5"):
        return value/ell**p
    if p == mp.mpf("1.5"):
        return value/ell**p
    return value/ell**(1 + p/3)


def main(workers):
    rep = H.Report("Lemma 7.2 and Theorem 7.3 (breaking time)")
    for name in POTENTIALS:
        pot = POTENTIALS[name]()
        info = pot.preshocks()
        rep.note(f"{name}: m = {mp.nstr(info['m'], 15)}, y_i = "
                 f"{[mp.nstr(y, 12) for y in info['y']]}, a_i = {[mp.nstr(x, 12) for x in info['a']]}")
        lemma_checks(rep, pot)

    jobs = [(name, ell, None, 2, ORDERS) for name in POTENTIALS for ell in SCALES]
    jobs += [("cosine", ell, None, 3, ORDERS) for ell in SCALES]            # second rule
    jobs += [("cosine", ell, None, 2, ORDERS) for ell in ("1e-3", "1e-5", "1e-2")]
    with Pool(workers) as pool:
        results = dict(pool.map(_moments, jobs))

    # Independence of the quadrature: two different sets of panels.
    worst = mp.mpf(0)
    for ell in SCALES:
        a = results[("cosine", ell, None, 2)]
        b = results[("cosine", ell, None, 3)]
        for key in a:
            worst = max(worst, abs(mp.mpf(a[key])/mp.mpf(b[key]) - 1))
    rep.check("two panel gradings agree (cosine, all orders and scales)", worst, 0, atol="1e-15")

    for name in POTENTIALS:
        pot = POTENTIALS[name]()
        info = pot.preshocks()
        lim, I = theorem_limits(pot)
        table = {ell: results[(name, ell, None, 2)] for ell in SCALES}
        for p in ("0.5", "1", "1.25"):
            vals = [compensated(p, ell, mp.mpf(table[ell][p])) for ell in SCALES]
            rep.note(f"[{name}] S_{p}/l^{p}: " + ", ".join(mp.nstr(v, 10) for v in vals)
                     + f"  limit {mp.nstr(lim[p], 10)}")
            # The neighbourhood of a preshock contributes l^(1 + p/3) to S_p, so the
            # relative difference from the limit is of order l^(1 - 2p/3).
            rate = 1 - 2*mp.mpf(p)/3
            rel = abs(vals[-1]/lim[p] - 1)
            rep.require(f"[{name}] Theorem 7.3(i), p = {p}: |S_p/(l^p limit) - 1| <= "
                        "10 l^(1 - 2p/3) at l = 1e-12", rel <= 10*mp.mpf("1e-12")**rate,
                        f"{mp.nstr(rel, 4)} against {mp.nstr(10*mp.mpf('1e-12')**rate, 4)}")
            if p in ("0.5", "1.25"):
                diffs = [abs(v - lim[p]) for v in vals]
                ratio = diffs[-2]/diffs[-1]
                rep.check(f"[{name}] Theorem 7.3(i), p = {p}: the difference from the limit "
                          f"falls by 100^{mp.nstr(rate, 3)} per two decades", ratio,
                          mp.mpf(100)**rate, rtol="0.05")
        # (ii): increase of S_{3/2}/l^{3/2} per unit of |log l| over two decades.
        vals = [compensated("1.5", ell, mp.mpf(table[ell]["1.5"])) for ell in SCALES]
        slopes = [(vals[j + 1] - vals[j])/mp.log(100) for j in range(len(vals) - 1)]
        rep.note(f"[{name}] slopes of S_3/2/l^3/2 against |log l|: "
                 + ", ".join(mp.nstr(v, 10) for v in slopes) + f"  limit {mp.nstr(lim['1.5'], 10)}")
        rep.check(f"[{name}] Theorem 7.3(ii): logarithmic coefficient (last two decades)",
                  slopes[-1], lim["1.5"], rtol="1e-4")
        ratio_log = vals[-1]/(abs(mp.log(mp.mpf(SCALES[-1])))*lim["1.5"])
        rep.note(f"[{name}] S_3/2/(l^3/2 |log l| * limit) at 1e-12 = {mp.nstr(ratio_log, 8)}"
                 " (tends to one as 1/|log l|)")
        for p in ("2", "3", "4", "6"):
            vals = [compensated(p, ell, mp.mpf(table[ell][p]))/lim[p] for ell in SCALES]
            rep.note(f"[{name}] S_{p}/(l^(1+p/3) I_p sum a^p): " + ", ".join(mp.nstr(v, 10) for v in vals))
            rep.check(f"[{name}] Theorem 7.3(iii), p = {p}: ratio at l = 1e-12", vals[-1], 1,
                      rtol="2e-3")
        vals = [mp.mpf(table[ell]["cube"])/mp.mpf(ell)**2/lim["cube"] for ell in SCALES]
        rep.note(f"[{name}] signed cube/(l^2 limit): " + ", ".join(mp.nstr(v, 10) for v in vals))
        rep.check(f"[{name}] Theorem 7.3(iv): signed cube ratio at l = 1e-12", vals[-1], 1,
                  rtol="2e-3")
        flat = [mp.mpf(ell)*mp.mpf(table[ell]["4"])/mp.mpf(table[ell]["2"])**2 for ell in SCALES]
        rep.check(f"[{name}] Theorem 7.3: flatness l S4/S2^2 at l = 1e-12", flat[-1],
                  lim["flatness"], rtol="5e-3")
        # Energy at the breaking time equals the initial energy.
        t = info["t_star"]
        y0 = info["y"][0] + mp.mpf(1)/2
        e_t = mp.quad(lambda y: pot.u0(y)**2*H.lagrangian_slope(pot, y, t), [y0, y0 + 1])
        e_0 = mp.quad(lambda y: pot.u0(y)**2, [y0, y0 + 1])
        rep.check(f"[{name}] Theorem 7.3(iv): int u^2 at t* equals int u0^2", e_t, e_0,
                  rtol="1e-25")
        # Measure of the set where |u_x| > g, against 2 sum (a_i/(3g))^(3/2).
        for g in ("1e3", "1e6", "1e9"):
            g = mp.mpf(g)
            measure = 0
            for yi in info["y"]:
                for side in (1, -1):
                    f = lambda s: abs(pot.du0(yi + side*s))/H.lagrangian_slope(pot, yi + side*s, t)
                    lo, hi = mp.mpf("1e-30"), mp.mpf("0.2")
                    for _ in range(300):
                        mid = (lo + hi)/2
                        if f(mid) > g:
                            lo = mid
                        else:
                            hi = mid
                    s = (lo + hi)/2
                    measure += abs(H.lagrangian(pot, yi + side*s, t) - H.lagrangian(pot, yi, t))
            predicted = 2*sum((ai/(3*g))**mp.mpf("1.5") for ai in info["a"])
            rep.check(f"[{name}] Proposition 7.4: measure of {{|u_x| > {mp.nstr(g, 2)}}}", measure, predicted,
                      rtol=f"{mp.nstr(2/g**(mp.mpf(1)/2), 3)}")

    # The numbers of Section 7.3 for the cosine potential.
    pot = H.cosine_potential()
    info = pot.preshocks()
    lim, I = theorem_limits(pot)
    tab = {ell: results[("cosine", ell, None, 2)] for ell in ("1e-3", "1e-4", "1e-5", "1e-6")}
    printed = {
        "S1/2": (["0.6699", "0.6697", "0.6696"], "0.6696"),
        "slope": (["0.15074", "0.15020", "0.15008"], "0.15005"),
        "S2": (["0.8592", "0.8841", "0.8956"], "0.9056"),
        "S4": (["0.4240", "0.4273", "0.4281"], "0.4283"),
        "cube": (["-0.5463", "-0.5502", "-0.5511"], "-0.5513"),
        "flat": (["0.5743", "0.5467", "0.5336"], "0.5222"),
    }
    rows = {"S1/2": [], "slope": [], "S2": [], "S4": [], "cube": [], "flat": []}
    for j, ell in enumerate(("1e-4", "1e-5", "1e-6")):
        e = mp.mpf(ell)
        v = tab[ell]
        rows["S1/2"].append(mp.mpf(v["0.5"])/e**mp.mpf("0.5"))
        prev = mp.mpf(tab[("1e-3", "1e-4", "1e-5")[j]]["1.5"])/(10*e)**mp.mpf("1.5")
        rows["slope"].append((mp.mpf(v["1.5"])/e**mp.mpf("1.5") - prev)/mp.log(10))
        rows["S2"].append(mp.mpf(v["2"])/e**(mp.mpf(5)/3))
        rows["S4"].append(mp.mpf(v["4"])/e**(mp.mpf(7)/3))
        rows["cube"].append(mp.mpf(v["cube"])/e**2)
        rows["flat"].append(e*mp.mpf(v["4"])/mp.mpf(v["2"])**2)
    limits = {"S1/2": lim["0.5"], "slope": lim["1.5"], "S2": lim["2"], "S4": lim["4"],
              "cube": lim["cube"], "flat": lim["flatness"]}
    for key, (numbers, limit) in printed.items():
        digits = len(numbers[0].split(".")[1])
        for value, text in zip(rows[key], numbers):
            rep.check(f"Table 2 {key} entry {text}", value, mp.mpf(text),
                      atol=f"{mp.nstr(mp.mpf(10)**(-digits)/2*1.0001, 3)}")
        rep.check(f"Table 2 {key} limit {limit}", limits[key], mp.mpf(limit),
                  atol=f"{mp.nstr(mp.mpf(10)**(-digits)/2*1.0001, 3)}")
    rep.check("a_1 = 0.5337", info["a"][0], mp.mpf("0.5337"), atol="5.0001e-5")
    rep.check("a_1 = (3/(2 pi^2))^(1/3)", info["a"][0], mp.cbrt(3/(2*mp.pi**2)), rtol="1e-25")
    s6 = mp.mpf(tab["1e-6"]["1.5"])/mp.mpf("1e-6")**mp.mpf("1.5")
    K = s6/lim["1.5"] - abs(mp.log(mp.mpf("1e-6")))
    rep.check("K = 2.74 at l = 1e-6", K, mp.mpf("2.74"), atol="0.005")

    slope_jobs = [("cosine", "1e-5", None, p) for p in ("0.5", "1", "1.5", "2", "2.5", "3", "3.5", "4")]
    slope_jobs += [("cosine", "1e-5", t, p) for t in ("0.5", "2")
                   for p in ("0.5", "1", "1.5", "2", "2.5", "3", "3.5", "4")]
    with Pool(workers) as pool:
        slopes = dict(pool.map(_local_slope, slope_jobs))
    quoted = {"0.5": "0.50", "1": "1.00", "1.5": "1.43", "2": "1.66", "2.5": "1.83",
              "3": "2.00", "3.5": "2.17", "4": "2.33"}
    for p, text in quoted.items():
        exact, ratio = (mp.mpf(v) for v in slopes[("cosine", "1e-5", None, p)])
        rep.note(f"local exponent at t*, p = {p}: derivative {mp.nstr(exact, 8)}, "
                 f"ratio-1.5 difference {mp.nstr(ratio, 8)}, formula {mp.nstr(min(mp.mpf(p), 1 + mp.mpf(p)/3), 6)}")
        rep.check(f"Section 7.3: local exponent at t*, p = {p} quoted as {text}", ratio,
                  mp.mpf(text), atol="0.005")
    exact = mp.mpf(slopes[("cosine", "1e-5", None, "1.5")][0])
    rep.check("Section 7.3: reduction of the local exponent at p = 3/2 (0.070)",
              mp.mpf("1.5") - exact, mp.mpf("0.070"), atol="0.0015")
    for t, rule in (("0.5", lambda p: p), ("2", lambda p: min(p, 1))):
        for key, (exact, ratio) in slopes.items():
            if key[2] == t:
                p = mp.mpf(key[3])
                rep.check(f"Section 7.3: local exponent at t = {t}, p = {key[3]}"
                          " within 0.002 of Theorem 6.9", mp.mpf(ratio), rule(p), atol="0.002")
    return rep.summary()


if __name__ == "__main__":
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    failed = main(workers)
    sys.exit(1 if failed else 0)
