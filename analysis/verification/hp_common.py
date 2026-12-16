"""
analysis/verification/hp_common.py

High-precision building blocks for an independent numerical check of the explicit examples
and of the values that the paper quotes. The statements themselves have Lean proofs.

The module provides periodic initial potentials given by finite Fourier series, the
Lagrangian map y -> y + t u0(y) and its inverse, the Hopf--Lax velocity at a fixed time,
structure functions written as integrals over the Lagrangian variable, and the limiting
constants of the breaking-time theorem.  Every quantity is a deterministic evaluation of
an explicit formula in multiple-precision arithmetic (mpmath): no differential equation
is discretised, nothing is advanced in time and nothing is sampled.

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import mpmath as mp

mp.mp.dps = 30


def mpf(x):
    return mp.mpf(x)


def real_cbrt(x):
    """The real cube root (mpmath's cbrt returns the principal complex root for x < 0)."""
    return mp.sign(x)*mp.cbrt(abs(x))


class TrigPotential:
    """A 1-periodic potential psi whose velocity u0 = psi' has zero mean.

    The derivative of the velocity is the trigonometric polynomial
        u0'(y) = sum_k alpha_k cos(2 pi k y) + beta_k sin(2 pi k y),
    so that u0 and psi follow by termwise integration with zero mean.
    """

    def __init__(self, name, alpha, beta):
        self.name = name
        self.alpha = {k: mpf(v) for k, v in alpha.items()}
        self.beta = {k: mpf(v) for k, v in beta.items()}
        self.modes = sorted(set(self.alpha) | set(self.beta))
        self._preshocks = None

    def _terms(self, y):
        for k in self.modes:
            w = 2*k*mp.pi
            yield k, w, self.alpha.get(k, 0), self.beta.get(k, 0), mp.cos(w*y), mp.sin(w*y)

    def psi(self, y):
        return sum((-a*c - b*s)/w**2 for k, w, a, b, c, s in self._terms(y))

    def u0(self, y):
        return sum((a*s - b*c)/w for k, w, a, b, c, s in self._terms(y))

    def du0(self, y):
        return sum(a*c + b*s for k, w, a, b, c, s in self._terms(y))

    def d2u0(self, y):
        return sum(w*(-a*s + b*c) for k, w, a, b, c, s in self._terms(y))

    def d3u0(self, y):
        return sum(w**2*(-a*c - b*s) for k, w, a, b, c, s in self._terms(y))

    def derivative_of_du0(self, y0, n):
        """The n-th derivative of u0' at y0 (n >= 0), cached per point."""
        key = (y0, n)
        cache = self.__dict__.setdefault("_dcache", {})
        if key not in cache:
            shift = n*mp.pi/2
            cache[key] = sum(w**n*(a*mp.cos(w*y0 + shift) + b*mp.sin(w*y0 + shift))
                             for k, w, a, b, c, s in self._terms(y0))
        return cache[key]

    def du0_increment(self, y0, s, critical=False):
        """u0'(y0 + s) - u0'(y0), summed as a Taylor series for small |s| so that no
        cancellation occurs next to a minimum of u0'.  With critical=True the first-order
        term is omitted, because u0''(y0) = 0 at a minimum of u0'."""
        if abs(s) > mpf("0.05"):
            return self.du0(y0 + s) - self.du0(y0)
        eps = mp.mpf(2)**(-mp.mp.prec - 8)
        # |d^n u0'/dy^n| <= amp * wmax^n, so the remainder after the term of order n is at
        # most amp (wmax |s|)^(n+1)/(n+1)! e^(wmax |s|); terms may vanish by symmetry, so the
        # series is stopped on this bound and not on the size of the last term.
        amp = sum(abs(self.alpha.get(k, 0)) + abs(self.beta.get(k, 0)) for k in self.modes)
        wmax = 2*mp.pi*max(self.modes)
        total, power, bound, n = mpf(0), mpf(1), mpf(1), 0
        while True:
            n += 1
            power *= s/n
            bound *= wmax*abs(s)/n
            if not (critical and n == 1):
                total += self.derivative_of_du0(y0, n)*power
            if n >= 3 and amp*bound*wmax*abs(s)/(n + 1)*mp.exp(wmax*abs(s)) <= eps*abs(total):
                return total

    def bound(self):
        """An upper bound for |u0|."""
        return sum((abs(self.alpha.get(k, 0)) + abs(self.beta.get(k, 0)))/(2*k*mp.pi)
                   for k in self.modes)

    def preshocks(self, samples=4000):
        """Global minimisers y_i of u0' in [0, 1), the slope m and the constants b_i, a_i."""
        if self._preshocks is not None:
            return self._preshocks
        grid = [mpf(j)/samples for j in range(samples)]
        vals = [self.du0(y) for y in grid]
        candidates = []
        for j in range(samples):
            if vals[j] <= vals[j - 1] and vals[j] <= vals[(j + 1) % samples]:
                y = grid[j]
                for _ in range(60):                     # Newton on u0'' = 0
                    step = self.d2u0(y)/self.d3u0(y)
                    y -= step
                    if abs(step) < mp.mpf(10)**(-mp.mp.dps + 3):
                        break
                candidates.append(y % 1)
        values = [self.du0(y) for y in candidates]
        low = min(values)
        m = -low
        tol = mp.mpf(10)**(-mp.mp.dps + 8)
        ys = []
        for y, v in zip(candidates, values):
            if v - low < tol and all(abs(y - z) > mpf("1e-8") for z in ys):
                ys.append(y)
        ys.sort()
        b = [self.d3u0(y)/6 for y in ys]
        a = [mp.cbrt(m**4/bi) for bi in b]
        x = [y + self.u0(y)/m for y in ys]
        self._preshocks = dict(m=m, y=ys, b=b, a=a, x=x, t_star=1/m)
        return self._preshocks


def cosine_potential():
    """The potential cos(2 pi y)/(4 pi^2) of the paper: u0 = -sin(2 pi y)/(2 pi)."""
    return TrigPotential("cosine", {1: -1}, {})


def skewed_potential(eps="0.25"):
    """u0' = -cos(2 pi y) + eps sin(4 pi y): one nondegenerate preshock, no symmetry."""
    return TrigPotential("skewed", {1: -1}, {2: eps})


def two_preshock_potential():
    """u0' = g - mean(g) with g = sin^2(pi y) sin^2(pi (y - 2/5)) (1 + sin(2 pi y)/2).

    g is nonnegative with double zeros at y = 0 and y = 2/5 of different curvature, so u0'
    attains its minimum -mean(g) at two points with different constants b_i.  g is a
    trigonometric polynomial of degree three, so an 8-point trapezoidal rule gives its
    Fourier coefficients exactly.
    """
    def g(y):
        return (mp.sin(mp.pi*y)**2*mp.sin(mp.pi*(y - mpf(2)/5))**2
                * (1 + mp.sin(2*mp.pi*y)/2))
    n = 16
    nodes = [mpf(j)/n for j in range(n)]
    alpha, beta = {}, {}
    for k in (1, 2, 3):
        alpha[k] = 2*sum(g(y)*mp.cos(2*mp.pi*k*y) for y in nodes)/n
        beta[k] = 2*sum(g(y)*mp.sin(2*mp.pi*k*y) for y in nodes)/n
    return TrigPotential("two preshocks", alpha, beta)


# ---------------------------------------------------------------------------------------
# The Lagrangian map and the Hopf--Lax velocity

def lagrangian(pot, y, t):
    return y + t*pot.u0(y)


def lagrangian_slope(pot, y, t):
    return 1 + t*pot.du0(y)


def solve_increasing(f, df, target, lo, hi, tol=None):
    """Root of f(y) = target on [lo, hi] for nondecreasing f, by safeguarded Newton."""
    tol = tol or mp.mpf(10)**(-mp.mp.dps + 4)
    flo, fhi = f(lo) - target, f(hi) - target
    slack = mp.mpf(10)**(-mp.mp.dps + 6)*(1 + abs(target))
    if flo > 0:
        if flo <= slack:                   # the target lies at lo up to rounding
            return lo
        raise ValueError("target not bracketed")
    if fhi < 0:
        if -fhi <= slack:
            return hi
        raise ValueError("target not bracketed")
    y = (lo + hi)/2
    for _ in range(400):
        fy = f(y) - target
        if fy == 0:
            return y
        if fy > 0:
            hi = y
        else:
            lo = y
        d = df(y)
        new = y - fy/d if d > 0 else (lo + hi)/2
        if not lo < new < hi:
            new = (lo + hi)/2
        if abs(new - y) <= tol*(1 + abs(y)) and hi - lo <= 4*tol*(1 + abs(y)) or hi - lo < tol:
            return new
        y = new
    return y


def invert_lagrangian(pot, x, t, lo=None, hi=None):
    """The foot y with y + t u0(y) = x on a branch where the map increases on [lo, hi]."""
    if lo is None:
        r = t*pot.bound()
        lo, hi = x - r - mpf("1e-3"), x + r + mpf("1e-3")
    return solve_increasing(lambda y: lagrangian(pot, y, t),
                            lambda y: lagrangian_slope(pot, y, t), x, lo, hi)


def cosine_shock_foot(t):
    """For the cosine potential and t > 1: the half-width y* of the omitted feet,
    the positive root of y = t sin(2 pi y)/(2 pi)."""
    turn = mp.acos(1/t)/(2*mp.pi)
    f = lambda y: y - t*mp.sin(2*mp.pi*y)/(2*mp.pi)
    df = lambda y: 1 - t*mp.cos(2*mp.pi*y)
    return solve_increasing(f, df, 0, turn, mpf(1)/2)


# ---------------------------------------------------------------------------------------
# Structure functions as integrals over the Lagrangian variable

class Increments:
    """Structure functions S_p(l) = int_0^1 |u(x+l) - u(x)|^p dx at a fixed time.

    With x = F(y), F(y) = y + t u0(y), one has u(x) = u0(y) and dx = F'(y) dy on the
    interval of feet that are not omitted, and u(x + l) = u0(eta) with F(eta) = F(y) + l,
    or F(y) + l - 1 once x + l passes the shock at the end of the period.  The integrand
    is smooth between the break points listed in edges(); each piece is integrated with
    tanh-sinh quadrature, and evaluations are cached so that several orders share them.
    """

    def __init__(self, pot, ell, t=None, grading=2):
        self.pot, self.ell = pot, mpf(ell)
        info = pot.preshocks()
        self.t = info["t_star"] if t is None else mpf(t)
        self.grading = mpf(grading)
        self.cache = {}
        self.info = info
        self._setup()
        self._zeros = None

    def _setup(self):
        pot, t, ell = self.pot, self.t, self.ell
        info = self.info
        if t < info["t_star"] - mpf("1e-25"):
            self.kind = "smooth"
            y0 = info["y"][0] + mpf(1)/2
            self.y_start, self.y_end = y0, y0 + 1
            self.period_shift = 1
        elif abs(t - info["t_star"]) <= mpf("1e-25"):
            self.kind = "preshock"
            y0 = info["y"][0] + mpf(1)/2
            self.y_start, self.y_end = y0, y0 + 1
            self.period_shift = 1
        else:
            if pot.name != "cosine":
                raise NotImplementedError("after breaking only the cosine potential is used")
            self.kind = "shock"
            ys = cosine_shock_foot(t)
            self.y_star = ys
            self.y_start, self.y_end = ys, 1 - ys
            self.period_shift = 0

    def F(self, y):
        return lagrangian(self.pot, y, self.t)

    def dF(self, y):
        return lagrangian_slope(self.pot, y, self.t)

    def foot_of(self, x):
        """The foot of the point x, for x in [F(y_start), F(y_start) + 1]."""
        if self.kind == "shock":
            # x in (0, 1): the foot lies in [y*, 1 - y*]
            return solve_increasing(self.F, self.dF, x, self.y_start, self.y_end)
        lo = self.y_start - mpf("1e-6")
        hi = self.y_end + mpf("1e-6")
        return solve_increasing(self.F, self.dF, x, lo, hi)

    def eta(self, y):
        """The foot of F(y) + l, reduced to the same period of feet."""
        target = self.F(y) + self.ell
        if self.kind == "shock":
            if target >= 1:
                target -= 1
            return self.foot_of(target)
        top = self.F(self.y_start) + 1
        if target > top:
            return self.foot_of(target - 1) + 1
        return self.foot_of(target)

    def values(self, y):
        key = y
        if key not in self.cache:
            e = self.eta(y)
            self.cache[key] = (self.pot.u0(e) - self.pot.u0(y), self.dF(y))
        return self.cache[key]

    def edges(self):
        """Break points of the integrand in the Lagrangian variable.

        Before and at the breaking time the panels are refined geometrically towards the
        preshock feet y_i and towards the points z_i whose image is a distance l to the
        left of F(y_i); after it (cosine potential) towards the ends of the interval of
        feet and towards the foot whose image is a distance l to the left of the shock."""
        ell, g = self.ell, self.grading
        pts = {self.y_start, self.y_end}

        def refine(c, scale, jmin, jmax, sides=(-1, 1)):
            for j in range(jmin, jmax):
                for sgn in sides:
                    q = c + sgn*scale*g**j
                    if self.y_start < q < self.y_end:
                        pts.add(q)
        if self.kind in ("preshock", "smooth"):
            info = self.info
            for yi, bi in zip(info["y"], info["b"]):
                yi = yi + 1 if yi < self.y_start else yi
                xi = self.F(yi)
                target = xi - ell
                zi = self.foot_of(target if target >= self.F(self.y_start) else target + 1)
                scale = mp.cbrt(info["m"]*ell/bi)
                for c in (yi, zi):
                    if self.y_start < c < self.y_end:
                        pts.add(c)
                    refine(c, scale, -12, 40)
            if self.kind == "smooth":
                n = int(4*g)
                for j in range(1, n):
                    pts.add(self.y_start + mpf(j)/n)
        else:
            ys = self.foot_of(1 - ell)               # x + l reaches the shock
            pts.add(ys)
            refine(ys, 1, -40, 0)
            refine(self.y_start, 1, -40, 0, sides=(1,))
            refine(self.y_end, 1, -40, 0, sides=(-1,))
        return sorted(pts)

    def zeros(self, samples=600):
        """Zeros of the increment u(x+l) - u(x) in the Lagrangian variable.

        |u(x+l) - u(x)|^p is not smooth where the increment changes sign, so these points
        are added to the break points for orders that are not even integers.
        """
        if self._zeros is not None:
            return self._zeros
        a, b = self.y_start, self.y_end
        grid = sorted(set([a + (b - a)*mpf(j)/samples for j in range(1, samples)])
                      | set(q for q in self.edges() if a < q < b))
        vals = [self.values(y)[0] for y in grid]
        found = []
        for (y0, v0), (y1, v1) in zip(zip(grid, vals), zip(grid[1:], vals[1:])):
            if v0 == 0:
                found.append(y0)
            elif v0*v1 < 0:
                lo, hi = y0, y1
                for _ in range(mp.mp.prec + 10):
                    mid = (lo + hi)/2
                    if self.values(mid)[0]*v0 > 0:
                        lo = mid
                    else:
                        hi = mid
                    if hi - lo < mp.mpf(2)**(-mp.mp.prec)*(1 + abs(mid)):
                        break
                found.append((lo + hi)/2)
        self._zeros = found
        return found

    def magnitude(self, p, signed=False):
        """The order of magnitude of the moment, used to normalise the integrand:
        mpmath's quadrature stops on an absolute error estimate, so the integral is
        computed in units in which it is of order one."""
        p = mpf(p)
        if self.kind == "preshock":
            e = 2 if signed else min(p, 1 + p/3)
        elif self.kind == "shock":
            e = 1 if signed else min(p, mpf(1))
        else:
            e = 3 if signed else p
        return self.ell**e

    def moment(self, p, signed=False):
        p = mpf(p)
        pts = self.edges()
        unit = self.magnitude(p, signed)
        if signed:
            f = lambda y: (lambda v: v[0]**int(p)*v[1])(self.values(y))/unit
        else:
            f = lambda y: (lambda v: abs(v[0])**p*v[1])(self.values(y))/unit
            if p != int(p) or int(p) % 2:
                pts = sorted(set(pts) | set(self.zeros()))
        return unit*mp.quad(f, pts)


def zeros_of_du0(pot, samples=2000):
    """Zeros of u0' in [0, 1), by sign changes on a grid refined by bisection."""
    grid = [mpf(j)/samples for j in range(samples + 1)]
    vals = [pot.du0(y) for y in grid]
    out = []
    for (y0, v0), (y1, v1) in zip(zip(grid, vals), zip(grid[1:], vals[1:])):
        if v0 == 0:
            out.append(y0)
        elif v0*v1 < 0:
            out.append(mp.findroot(pot.du0, (y0, y1), solver="anderson"))
    return out


def gradient_integral(pot, p):
    """int_0^1 |u_x|^p dx at the breaking time, = int |u0'|^p F'^(1 - p) dy.

    The period is split at the preshock points y_i and at the zeros of u0'.  On a panel
    that ends at a preshock point the variable is the distance s to that point, and
    F'(y_i + s) = t* (u0'(y_i + s) - u0'(y_i)) is summed as a Taylor series, so that the
    integrable singularity |s|^(2 - 2p) is resolved without cancellation.
    """
    info = pot.preshocks()
    t, p = info["t_star"], mpf(p)
    pre = [y % 1 for y in info["y"]]
    cuts = sorted(set([mpf(0), mpf(1)] + pre + [y + 1 for y in pre if y == 0]
                      + zeros_of_du0(pot)))
    total = mpf(0)

    def plain(y):
        return abs(pot.du0(y))**p*max(lagrangian_slope(pot, y, t), mpf(0))**(1 - p)

    def near(y0, sgn):
        def f(s):
            slope = t*pot.du0_increment(y0, sgn*s, critical=True)
            return abs(pot.du0(y0 + sgn*s))**p*max(slope, mpf(0))**(1 - p)
        return f

    def is_pre(y):
        return any(abs(y - q) < mpf("1e-25") or abs(y - q - 1) < mpf("1e-25") for q in pre)

    for a, b in zip(cuts, cuts[1:]):
        if is_pre(a) and is_pre(b):
            mid = (a + b)/2
            total += mp.quad(near(a, 1), [0, mid - a]) + mp.quad(near(b, -1), [0, b - mid])
        elif is_pre(a):
            total += mp.quad(near(a, 1), [0, b - a])
        elif is_pre(b):
            total += mp.quad(near(b, -1), [0, b - a])
        else:
            total += mp.quad(plain, [a, b])
    return total


def limit_integral(p):
    """I_p = int_R ((X+1)^(1/3) - X^(1/3))^p dX, finite for p > 3/2.

    The integrand is symmetric about X = -1/2; the tail beyond X = 1 is mapped to (0, 1]
    by X = 1/v, where it equals v^(-1/3) ((1+v)^(1/3) - 1), evaluated without cancellation.
    """
    p = mpf(p)
    body = mp.quad(lambda X: (real_cbrt(X + 1) - real_cbrt(X))**p, [-mpf(1)/2, 0, 1])
    tail = mp.quad(lambda v: (v**(-mpf(1)/3)*mp.expm1(mp.log1p(v)/3))**p/v**2, [0, 1])
    return 2*(body + tail)


# ---------------------------------------------------------------------------------------
# Reporting

class Report:
    """Collects named comparisons and prints them as PASS or FAIL lines."""

    def __init__(self, title):
        self.title = title
        self.rows = []
        print(f"\n== {title}")

    def check(self, name, value, target, rtol=None, atol=None):
        value, target = mpf(value), mpf(target)
        err = abs(value - target)
        ok = True
        if rtol is not None:
            ok = ok and err <= mpf(rtol)*abs(target)
        if atol is not None:
            ok = ok and err <= mpf(atol)
        self.rows.append((name, ok))
        tol = f"rtol {rtol}" if rtol is not None else f"atol {atol}"
        print(f"{'PASS' if ok else 'FAIL'}  {name}: {mp.nstr(value, 12)} vs {mp.nstr(target, 12)}"
              f" ({tol})", flush=True)
        return ok

    def require(self, name, condition, detail=""):
        self.rows.append((name, bool(condition)))
        print(f"{'PASS' if condition else 'FAIL'}  {name}{': ' + detail if detail else ''}",
              flush=True)
        return bool(condition)

    def note(self, text):
        print(f"      {text}", flush=True)

    def summary(self):
        failed = [n for n, ok in self.rows if not ok]
        print(f"-- {self.title}: {len(self.rows) - len(failed)} passed, {len(failed)} failed")
        return failed
