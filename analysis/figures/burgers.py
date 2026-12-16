"""
analysis/figures/burgers.py

Direct evaluation of the Hopf--Lax solution of the inviscid Burgers equation for the
potential psi(z) = cos(2 pi z)/(4 pi^2), whose breaking time is t* = 1, and of the
limiting quantities of the breaking-time theorem and the cubic normal form.

Nothing here discretises a differential equation or advances a state in time.  At a fixed
time t the velocity is u(x,t) = (x - y(x,t))/t, where the foot y(x,t) minimises
psi(z) + (x-z)^2/(2t).  For this potential u0 = psi' = -sin(2 pi y)/(2 pi) and the minimiser
solves x = y + t u0(y) on a known monotone branch, so it is found by bisection.  Cell
averages are Gauss--Legendre quadratures on panels refined geometrically towards the
singular points and the zeros of the increment.

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import numpy as np

TWO_PI = 2*np.pi
SLOPE = 1.0                          # m = max(-u0'), attained at y0 = 0
BREAKING = 1.0/SLOPE                 # the breaking time 1/m
CUBIC = TWO_PI**2/6                  # b, one sixth of the third derivative of u0 at y0
AMPLITUDE = (SLOPE**4/CUBIC)**(1/3)  # a = (m^4/b)^(1/3), the cube-root amplitude at breaking


def potential(z):
    return np.cos(TWO_PI*z)/(4*np.pi**2)


def initial_velocity(y):
    return -np.sin(TWO_PI*y)/TWO_PI


def characteristic(y, t):
    """y + t u0(y); a series near zero avoids cancellation close to the preshock."""
    z = TWO_PI*np.asarray(y, float)
    small = np.abs(z) < .05
    zs = np.where(small, z, 0.0)
    series = (1 - t)*zs + t*(zs**3/6 - zs**5/120 + zs**7/5040 - zs**9/362880)
    return np.where(small, series, z - t*np.sin(z))/TWO_PI


def foot(x, t, iterations=64):
    """The minimiser for x in [-1/2, 1/2]; the right-hand one at a tie (x = 0, t > 1)."""
    x = np.asarray(x, float)
    if t <= BREAKING:
        lo, hi = np.full_like(x, -.5), np.full_like(x, .5)
    else:
        turn = np.arccos(1/t)/TWO_PI           # the map increases on [turn, 1/2]
        lo, hi = np.where(x >= 0, turn, -.5), np.where(x >= 0, .5, -turn)
    for _ in range(iterations):
        mid = .5*(lo + hi)
        below = characteristic(mid, t) < x
        lo, hi = np.where(below, mid, lo), np.where(below, hi, mid)
    return .5*(lo + hi)


def velocity(x, t):
    reduced = x - np.round(x)
    return (reduced - foot(reduced, t))/t


def shock_foot(t):
    """Half-width y* of the interval of feet omitted at time t > 1: y* = t sin(2 pi y*)/(2 pi)."""
    return float(foot(np.array([0.0]), t)[0])


def minimise_on_grid(x, t, n=48001):
    """Independent check of foot(): brute-force search over a grid of candidate feet."""
    z = np.linspace(-1, 1, n)
    psi = potential(z)
    return np.array([z[np.argmin(psi + (xi - z)**2/(2*t))] for xi in np.atleast_1d(x)])


_RULES = {}


def rule(order):
    """Gauss--Legendre nodes and weights on [-1, 1], kept by order."""
    if order not in _RULES:
        _RULES[order] = np.polynomial.legendre.leggauss(order)
    return _RULES[order]


def graded(a, b, ends, n=64, ratio=.70):
    """Panel edges on [a, b], geometrically refined towards the named ends."""
    length = b - a
    steps = np.r_[0, np.cumsum((ratio**np.arange(n))[::-1])]
    steps = steps/steps[-1]
    if ends == "both":
        half = steps*length/2
        return np.r_[a + half, (b - half)[::-1][1:]]
    if ends == "left":
        return a + steps*length
    return (b - steps*length)[::-1]


def quadrature(f, edges, order=12):
    nodes, weights = rule(order)
    a, b = edges[:-1], edges[1:]
    x = .5*(a + b)[:, None] + .5*(b - a)[:, None]*nodes[None, :]
    return float(np.sum(.5*(b - a)[:, None]*weights[None, :]*f(x)))


def increment_zeros(ell, t, samples=2001):
    """Points of (0, 1-l) at which u(x+l,t) - u(x,t) vanishes or changes sign.

    Both u(x) and u(x+l) are continuous on this interval, so a change of sign is a zero.
    The sample points are uniform in the interior and geometric towards both ends, so
    that a zero close to an end of the interval is not missed; changes of sign are then
    located by bisection.
    """
    def increment(x):
        return velocity(x + ell, t) - velocity(x, t)
    span = 1.0 - ell
    edge = np.geomspace(1e-14, 1e-3, 221)*span
    x = np.unique(np.r_[edge, np.linspace(0.0, span, samples), span - edge])
    x = x[(x > 0) & (x < span)]
    v = increment(x)
    zeros = list(x[v == 0])
    for i in np.nonzero(v[:-1]*v[1:] < 0)[0]:
        lo, hi, left = x[i], x[i + 1], v[i]
        for _ in range(60):
            mid = .5*(lo + hi)
            if float(increment(np.array([mid]))[0])*left > 0:
                lo = mid
            else:
                hi = mid
        zeros.append(.5*(lo + hi))
    return sorted(zeros)


def structure_function(p, ell, t, signed=False, n=64, grading=.70, order=12):
    """Cell average of |u(x+l,t)-u(x,t)|^p (or of the signed cube when signed=True).

    The integrand is singular or steep at x = 0 and x = -l, and for orders that are not even
    integers it is not smooth where the increment vanishes.  The panels are refined
    geometrically, with ratio `grading`, towards all these points; n is the number of
    panels in each graded family and `order` the number of Gauss--Legendre nodes a panel.
    """
    def f(x):
        d = velocity(x + ell, t) - velocity(x, t)
        return d**3 if signed else np.abs(d)**p
    smooth = signed or (float(p).is_integer() and int(p) % 2 == 0)
    breaks = [0.0] + ([] if smooth else increment_zeros(ell, t)) + [1.0 - ell]
    total = quadrature(f, graded(-ell, 0.0, "both", n, grading), order)
    for a, b in zip(breaks[:-1], breaks[1:]):
        total += quadrature(f, graded(a, b, "both", n, grading), order)
    return total


def local_slope(p, t, ell=1e-5, ratio=1.5, **mesh):
    """Centred logarithmic difference of log S_p between ell/ratio and ell*ratio."""
    hi = structure_function(p, ell*ratio, t, **mesh)
    lo = structure_function(p, ell/ratio, t, **mesh)
    return np.log(hi/lo)/(2*np.log(ratio))


# ------------------------------------------------- the breaking time and its neighbourhood
def log_panels(lo, hi, per_decade=8):
    return np.geomspace(lo, hi, int(round(per_decade*np.log10(hi/lo))) + 1)


def gradient_moment(p):
    """Integral over a period of |u_x(x, t*)|^p, finite for p < 3/2.

    With x = y + t* u0(y) it equals the integral over a period of |u0'|^p (1 + t* u0')^(1-p),
    here |cos|^p (1 - cos)^(1-p); the panels are refined at y = 0 and at the zeros of the cosine.
    """
    def f(y):
        return np.abs(np.cos(TWO_PI*y))**p*(2*np.sin(np.pi*y)**2)**(1 - p)
    return 2*(quadrature(f, graded(0.0, .25, "both")) + quadrature(f, graded(.25, .5, "both")))


def cube_root_integral(p, signed=False, big=1e6):
    """I_p, the integral over the line of |cbrt(X+1) - cbrt(X)|^p, for p > 3/2.

    Beyond |X| = big the integrand is replaced by its leading term (1/3)^p |X|^(-2p/3),
    which is integrated exactly; the relative error of that tail is of order 1/big.
    With signed=True the cube of the (positive) difference is integrated, which is I_3.
    """
    order = 3.0 if signed else p

    def f(x):
        return np.abs(np.cbrt(x + 1) - np.cbrt(x))**order
    outward = np.r_[0.0, log_panels(1e-12, big)]
    total = (quadrature(f, graded(-1.0, 0.0, "both")) + quadrature(f, outward)
             + quadrature(f, (-1.0 - outward)[::-1]))
    q = 2*order/3
    return total + 2*(1/3)**order*big**(1 - q)/(q - 1)


def similarity_profile(X, sign):
    """The profile U(X) of the cubic normal form near breaking, where
    u - u0(y0) = |t - t*|^(1/2) U and x - x0(t) = |t - t*|^(3/2) X.

    Before breaking (sign = -1) S solves X = (b/m) S^3 + m S; after it (sign = +1) S is the
    outer root of X = (b/m) S^3 - m S, positive for X >= 0; in both cases U = -m S.  The roots
    are the hyperbolic and trigonometric closed forms of the solution of a cubic.
    """
    X = np.asarray(X, float)
    P = SLOPE**2/CUBIC                     # S^3 +- P S = R with R = (m/b) X
    R = SLOPE*X/CUBIC
    w = 2*np.sqrt(P/3)
    arg = 3*np.abs(R)/(2*P)*np.sqrt(3/P)
    if sign < 0:
        S = np.sign(R)*w*np.sinh(np.arcsinh(arg)/3)
    else:
        outer = w*np.where(arg >= 1, np.cosh(np.arccosh(np.maximum(arg, 1.0))/3),
                           np.cos(np.arccos(np.minimum(arg, 1.0))/3))
        S = np.where(R >= 0, outer, -outer)
    return -SLOPE*S


def similarity_jump():
    """Strength of the shock of U_+ at X = 0, namely 2 m^2 / b^(1/2)."""
    return 2*SLOPE**2/np.sqrt(CUBIC)


def scaling_function(p, xi, sign, big=1e6):
    """Phi_p(xi): xi^(-1-p/3) times the integral over the line of |U(X+xi) - U(X)|^p, p > 3/2.

    Panels are refined at X = 0 and X = -xi; beyond |X| = big*max(xi, 1) the increment is
    replaced by its far-field form (a xi/3) |X|^(-2/3) and integrated exactly.
    """
    def f(X):
        return np.abs(similarity_profile(X + xi, sign) - similarity_profile(X, sign))**p
    reach = big*max(xi, 1.0)
    outward = np.r_[0.0, log_panels(1e-12*min(xi, 1.0), reach)]
    total = (quadrature(f, graded(-xi, 0.0, "both")) + quadrature(f, outward)
             + quadrature(f, (-xi - outward)[::-1]))
    q = 2*p/3
    total += 2*(AMPLITUDE*xi/3)**p*reach**(1 - q)/(q - 1)
    return total*xi**(-1 - p/3)
