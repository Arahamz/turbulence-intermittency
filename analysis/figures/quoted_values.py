"""
analysis/figures/quoted_values.py

Print every number quoted in the text, from the same routines as the figures.

    python quoted_values.py

Only closed-form expressions, bisection for the Hopf--Lax minimiser and Gauss--Legendre
quadrature are used; nothing is sampled and no differential equation is discretised.  The
independent high-precision checks of the same numbers are in analysis/verification.

Author: Arash Hamzehloo, ETH Zurich, 2026
"""
import numpy as np

import burgers as B
from spectra import A_SL, GL_W, GL_X, H_MAX, sl_amplitude_moment
from spectra import sheleveque as zeta_sl


def heading(text):
    print("\n" + text + "\n" + "-"*len(text))


def sl_local_exponent(p, ell):
    """d log M_p / d log l for the She--Leveque amplitude, from the differentiated integral."""
    L = -np.log(ell)
    s = (.5*(GL_X + 1))**2
    w = GL_W*.5*2*np.sqrt(s)*(-2*np.log(s))
    phi = 2*(1 - s + s*np.log(s)) + p*(1/9 + A_SL*s)
    e = np.exp(-L*phi)
    edge = np.exp(-L*(2 + p/9))
    zeroth = np.sum(w*e) + edge/L
    first = np.sum(w*phi*e) + edge*((2 + p/9)/L + 1/L**2)
    return first/zeroth - 1/L


heading("Remark on the cross-order inequality (zeta_2 = 0.72)")
for p in (4, 6, 12):
    print("  zeta_%d <= %.2f" % (p, p/3 - (p - 3)*(.72 - 2/3)))

heading("She--Leveque exponents")
print("  zeta_2, zeta_4, zeta_6 = %.4f %.4f %.4f" % tuple(zeta_sl(np.array([2., 4., 6.]))))
print("  (2/3) log(3/2) = %.6f, upper endpoint of the nontrivial C(h) branch, "
      "1/9 + (2/3) log(3/2) = %.4f"
      % (A_SL, H_MAX))

heading("Log-normal exponents with mu = 0.2")
print("  maximum at p = %.1f, second zero at p = %.0f" % (1.5 + 3/.2, 3 + 6/.2))

heading("She--Leveque realisation: local exponents at l = 1e-3")
L = np.log(1e3)
for p in (2, 4, 6):
    local = sl_local_exponent(p, 1e-3)
    step = 1.0005
    check = np.log(sl_amplitude_moment(p, 1e-3*step)/sl_amplitude_moment(p, 1e-3/step))/(2*np.log(step))
    print("  p = %d: local %.4f (difference quotient %.4f), zeta_p %.4f, bias %.4f"
          % (p, local, check, zeta_sl(p), zeta_sl(p) - local))
print("  leading estimate 1/(2|log l|) = %.4f; bias at p = 2 over zeta_2 - 2/3: %.2f"
      % (1/(2*L), (zeta_sl(2) - sl_local_exponent(2, 1e-3))/(zeta_sl(2) - 2/3)))

heading("Cosine potential: constants")
print("  a = (3/(2 pi^2))^(1/3) = %.4f; late-time threshold pi^2/4 = %.4f"
      % (B.AMPLITUDE, np.pi**2/4))
print("  shock strength of the similarity profile, 2 m^2/b^(1/2) = %.4f" % B.similarity_jump())

heading("Breaking time t = 1: local exponents at l = 1e-5 (ratio 1.5), two quadrature rules")
orders = (.5, 1, 1.5, 2, 2.5, 3, 3.5, 4)
other = dict(n=96, grading=.80, order=16)      # different panel edges and a higher order
for t in (.5, 1.0, 2.0):
    first = [B.local_slope(p, t) for p in orders]
    second = [B.local_slope(p, t, **other) for p in orders]
    print("  t = %.1f:" % t, " ".join("%.4f" % v for v in first))
    print("    largest difference between the two rules: %.1e"
          % np.max(np.abs(np.array(first) - second)))
print("  predicted at t = 1:", " ".join("%.4f" % min(p, 1 + p/3) for p in orders))
checks = [(p, s, l) for p, s in ((.5, False), (1.5, False), (2, False), (3, True), (4, False))
          for l in (1e-4, 1e-5, 1e-6)] + [(1.5, False, 1e-3)]
worst = max(abs(B.structure_function(p, l, 1.0, signed=s, **other)
                /B.structure_function(p, l, 1.0, signed=s) - 1) for p, s, l in checks)
print("  largest relative difference between the two rules over the entries of Table 2"
      " (S_p for p = 1/2, 3/2, 2, 4 and the signed cube; l = 1e-4, 1e-5, 1e-6, and 1e-3 for p = 3/2):"
      " %.1e" % worst)

heading("Breaking time: prefactors")
for p in (.5, 1.0):
    print("  p = %.1f: integral of |u_x|^p = %.5f; S_p/l^p at l = 1e-4, 1e-5, 1e-6: %s"
          % (p, B.gradient_moment(p),
             " ".join("%.5f" % (B.structure_function(p, l, 1.0)/l**p) for l in (1e-4, 1e-5, 1e-6))))
print("  2/pi = %.5f" % (2/np.pi))
for p in (2, 4):
    limit = B.AMPLITUDE**p*B.cube_root_integral(p)
    print("  p = %d: I_p = %.4f, a^p I_p = %.4f; S_p/l^(1+p/3) at l = 1e-4, 1e-5, 1e-6: %s"
          % (p, B.cube_root_integral(p), limit,
             " ".join("%.4f" % (B.structure_function(p, l, 1.0)/l**(1 + p/3))
                      for l in (1e-4, 1e-5, 1e-6))))
third = -B.AMPLITUDE**3*B.cube_root_integral(3)
print("  signed third moment: -a^3 I_3 = %.4f (I_3 = %.4f); B_3/l^2 at l = 1e-4, 1e-5, 1e-6: %s"
      % (third, B.cube_root_integral(3),
         " ".join("%.4f" % (B.structure_function(3, l, 1.0, signed=True)/l**2)
                  for l in (1e-4, 1e-5, 1e-6))))
critical = 2*(B.AMPLITUDE/3)**1.5
values = {l: B.structure_function(1.5, l, 1.0)/l**1.5 for l in (1e-3, 1e-4, 1e-5, 1e-6, 1e-7)}
print("  p = 3/2: 2 (a/3)^(3/2) = %.5f; increments of S/l^(3/2) per unit of |log l|: %s"
      % (critical, " ".join("%.5f" % ((values[b] - values[a])/np.log(a/b))
                            for a, b in ((1e-3, 1e-4), (1e-4, 1e-5), (1e-5, 1e-6), (1e-6, 1e-7)))))
offset = values[1e-6]/critical - np.log(1e6)
print("  S_{3/2} = 2 (a/3)^(3/2) l^(3/2) (|log l| + K) with K = %.3f at l = 1e-6;" % offset)
print("  local exponent 3/2 - 1/(|log l| + K) at l = 1e-5: %.4f" % (1.5 - 1/(np.log(1e5) + offset)))
flat = B.AMPLITUDE**4*B.cube_root_integral(4)/(B.AMPLITUDE**2*B.cube_root_integral(2))**2
print("  flatness: l S_4/S_2^2 -> %.4f; at l = 1e-4, 1e-5, 1e-6: %s"
      % (flat, " ".join("%.4f" % (l*B.structure_function(4, l, 1.0)/B.structure_function(2, l, 1.0)**2)
                        for l in (1e-4, 1e-5, 1e-6))))

heading("Similarity near breaking: S_p / l^(1+p/3) at |t - 1| = 1e-4 against Phi_p(xi)")
gap = 1e-4
for p in (2, 4):
    for xi in (1e-1, 1.0, 1e1, 1e2, 1e3, 3e3):
        ell = xi*gap**1.5
        row = []
        for sign in (-1, 1):
            data = B.structure_function(p, ell, 1 + sign*gap)/ell**(1 + p/3)
            model = B.scaling_function(p, xi, sign)
            row.append("%s: %.4f against %.4f (%+.2f%%)"
                       % ("before" if sign < 0 else "after", data, model, 100*(data/model - 1)))
        print("  p = %d, xi = %-6g l = %-8.1e %s" % (p, xi, ell, "; ".join(row)))
print("  relative difference at xi = 1, for |t - 1| = 1e-2, 1e-3, 1e-4, 1e-5:")
for p in (2, 4):
    for sign in (-1, 1):
        model = B.scaling_function(p, 1.0, sign)
        row = [B.structure_function(p, g**1.5, 1 + sign*g)/g**(1.5*(1 + p/3))/model - 1
               for g in (1e-2, 1e-3, 1e-4, 1e-5)]
        print("    p = %d, %s: %s; successive ratios %s"
              % (p, "before" if sign < 0 else "after ", " ".join("%+.3f%%" % (100*r) for r in row),
                 " ".join("%.2f" % (row[i]/row[i + 1]) for i in range(3))))
print("  local exponent of S_4 at l = 1e-3 (centred, ratio 1.25) for t = 0.9999, 1, 1.0001: %s"
      % " ".join("%.4f" % B.local_slope(4, t, 1e-3, 1.25) for t in (0.9999, 1.0, 1.0001)))

heading("Sawtooth: third moment identity at l = 0.3")
l = .3
print("  (1-l) l^3 - l (1-l)^3 = %.6f, -l (1-l)(1-2l) = %.6f"
      % ((1 - l)*l**3 - l*(1 - l)**3, -l*(1 - l)*(1 - 2*l)))
