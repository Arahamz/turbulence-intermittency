"""
analysis/figures/spectra.py

Closed-form exponent functions of the models discussed in the manuscript, and the moments
of the amplitude Y_l of the realisation (Section 3) for the She--Leveque and Burgers
exponents.  The She--Leveque moments are Gauss--Legendre quadratures of an explicit
integrand; nothing is sampled.

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import numpy as np

A_SL = (2/3)*np.log(3/2)          # zeta_SL'(0) - 1/9
H_MAX = 1/9 + A_SL                # upper endpoint of the nontrivial C(h) branch for She--Leveque


def k41(p):
    return np.asarray(p, float)/3


def sheleveque(p):
    p = np.asarray(p, float)
    return p/9 + 2*(1 - (2/3)**(p/3))


def lognormal(p, mu=.2):
    p = np.asarray(p, float)
    return p/3 - mu*p*(p - 3)/18


def betamodel(p, dim=2.5):
    """For p > 0; the limit at p = 0+ is 3 - D."""
    p = np.asarray(p, float)
    return p/3 + (3 - dim)*(1 - p/3)


def burgers_late(p):
    return np.minimum(np.asarray(p, float), 1.0)


def burgers_breaking(p):
    p = np.asarray(p, float)
    return np.minimum(p, 1 + p/3)


def sl_tangent(q):
    """Intercept and slope of the tangent to the She--Leveque exponents at order q."""
    s = (2/3)**(q/3)
    return 2*(1 - s + s*np.log(s)), 1/9 + A_SL*s


def sl_tail_exponent(h):
    """C(h) = sup_q (zeta_q - q h) for She--Leveque: infinite below 1/9, zero above H_MAX."""
    h = np.asarray(h, float)
    s = np.clip((h - 1/9)/A_SL, 1e-300, 1.0)
    value = 2*(1 - s + s*np.log(s))
    return np.where(h < 1/9, np.inf, np.where(h > H_MAX, 0.0, value))


GL_X, GL_W = np.polynomial.legendre.leggauss(600)


def sl_amplitude_moment(p, ell):
    """E Y_l^p for the She--Leveque amplitude of the realisation.

    With u = l^tau the moment is |log l| int_0^inf l^(tau + p G(tau)) dtau.  On 0 < tau < 2
    the pair (tau, G) is the (intercept, slope) of a tangent, parametrised by s in (0, 1);
    for tau >= 2 the slope is 1/9 and the integral is explicit.
    """
    s = (.5*(GL_X + 1))**2                      # s = r^2 softens the logarithm at s = 0
    ds = GL_W*.5*2*np.sqrt(s)
    tau, slope = 2*(1 - s + s*np.log(s)), 1/9 + A_SL*s
    log_l = np.log(ell)
    return -log_l*np.sum(ds*(-2*np.log(s))*np.exp(log_l*(tau + p*slope))) + ell**(2 + p/9)


def burgers_amplitude_moment(p, ell):
    """E Y_l^p for Y_l = min(1, l/u): l + (l^p - l)/(1 - p), for p != 1."""
    ell = np.asarray(ell, float)
    return ell + (ell**p - ell)/(1 - p)


def sign_factor_moment(p):
    """E|Z_s|^p for the four-point variable of Lemma 3.5, the same for every s."""
    return (2.0**p + 2)/3
