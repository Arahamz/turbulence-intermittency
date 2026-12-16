/-
Intermittency.lean

Root of the library: imports every module, in the order in which the paper uses them, so that
`lake build` checks the whole formal development that accompanies the paper.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Intermittency.Scaling
public import Intermittency.Moments
public import Intermittency.Universal
public import Intermittency.Exponents
public import Intermittency.Realization
public import Intermittency.Models
public import Intermittency.TailLaw
public import Intermittency.SupportingLines
public import Intermittency.PowerLaws
public import Intermittency.Hausdorff
public import Intermittency.Bernstein
public import Intermittency.OneScale
public import Intermittency.Concentration
public import Intermittency.Cascade
public import Intermittency.BinaryCascade
public import Intermittency.Burgers.Oleinik
public import Intermittency.Regularity
public import Intermittency.Burgers.HopfLax
public import Intermittency.Burgers.ShockFormation
public import Intermittency.Burgers.Characteristics
public import Intermittency.Burgers.Sawtooth
public import Intermittency.Burgers.Jumps
public import Intermittency.Burgers.EnergyBalance
public import Intermittency.Burgers.Cosine
public import Intermittency.Burgers.Examples
public import Intermittency.Burgers.CubeRoot
public import Intermittency.Burgers.Breaking
public import Intermittency.Burgers.Preshock
public import Intermittency.Burgers.PreshockScaling
public import Intermittency.Burgers.BreakingTime
public import Intermittency.Burgers.SimilarityProfiles
public import Intermittency.Burgers.SimilaritySetting
public import Intermittency.Burgers.SimilarityConvergence
public import Intermittency.Burgers.SimilarityLimits
public import Intermittency.Burgers.SimilarityBounds
public import Intermittency.Burgers.SimilarityDomination
public import Intermittency.Burgers.SimilarityCollapse
public import Intermittency.Burgers.SimilarityProperties
public import Intermittency.Burgers.Similarity
public import Intermittency.Supplement
public import Intermittency.Complements
public import Intermittency.Remarks

/-!
# Structure-function exponents, the four-fifths law and the onset of intermittency

The structure functions `S_p(ℓ) = E |δ_ℓ u|^p` of a turbulent velocity field are expected to
scale as `ℓ ^ ζ_p` at small separations `ℓ`.  Kolmogorov's 1941 theory gives `ζ_p = p / 3`, and
measured exponents of high order fall below this line.  The library proves the statements of
the accompanying paper about these exponents in two settings: one-scale statistics, with one
random variable for each separation, and the inviscid Burgers equation, whose solution is
defined by the Hopf–Lax formula.  The exponents of three-dimensional Navier–Stokes turbulence are
outside its scope.

The modules, in the order of the paper:

* Scaling exponents and moment inequalities (Section 2).  `Intermittency.Scaling` defines
  logarithmic scaling exponents (`HasScalingExponent`) and their calculus.
  `Intermittency.Moments` treats structure functions as moments: Lyapunov's inequality and the
  consequences of a signed third-moment law.  `Intermittency.Universal` collects the necessary
  conditions for a family of random variables indexed by the separation (`HasExponents`), and
  `Intermittency.Exponents` studies the resulting classes of exponent functions
  (`FluxAdmissible`, `Admissible`).
* Increments with prescribed exponents (Section 3).  `Intermittency.Realization` constructs,
  for every concave nondecreasing `ζ` with `ζ 0 = 0` and `ζ 3 ≤ 1`, uniformly bounded centred
  increments with an exact signed third moment whose exponents are `ζ`
  (`exponents_characterization`).  `Intermittency.Models` holds the classical exponent
  functions, `Intermittency.TailLaw` the exact tail law of the amplitude,
  `Intermittency.SupportingLines` the supporting lines behind the amplitude, and
  `Intermittency.PowerLaws`, `Intermittency.Hausdorff` and `Intermittency.Bernstein` the exact
  power laws.  `Intermittency.OneScale` compares one-scale statistics with the increments of a
  velocity field.
* Large increments (Section 4): `Intermittency.Concentration`.
* Random multiplicative cascades (Section 5): `Intermittency.Cascade`, and
  `Intermittency.BinaryCascade` for the cascade on the binary digits of figure 4.
* Burgers flow before and after breaking (Section 6).  `Intermittency.Burgers.Oleinik` treats
  profiles with a shock and `Intermittency.Regularity` Hölder and Lipschitz profiles.
  `Intermittency.Burgers.HopfLax` and `Intermittency.Burgers.ShockFormation` give the Hopf–Lax
  selections and the change of exponents at the breaking time.
  `Intermittency.Burgers.Characteristics` adds the single foot, the velocity gradient before
  breaking and the breaking time of smooth periodic data.
  `Intermittency.Burgers.Sawtooth` solves the sawtooth example, `Intermittency.Burgers.Jumps`
  proves the third-order law `-12 ε ℓ` after breaking, and `Intermittency.Burgers.EnergyBalance`
  shows that a piecewise smooth solution loses energy at the rate `ε` between shock interactions.
  `Intermittency.Burgers.Cosine` and `Intermittency.Burgers.Examples` treat the cosine potential
  of the figures and the increments of the sawtooth.
* The breaking time (Section 7).  `Intermittency.Burgers.CubeRoot`,
  `Intermittency.Burgers.Breaking`, `Intermittency.Burgers.Preshock`,
  `Intermittency.Burgers.PreshockScaling` and `Intermittency.Burgers.BreakingTime` prove the
  cube-root preshocks and the exponents `min p (1 + p / 3)` at the breaking time.  The modules
  `Intermittency.Burgers.SimilarityProfiles` to `Intermittency.Burgers.Similarity` treat a
  single nondegenerate preshock near the breaking time: the profiles of the cubic normal form,
  the convergence of the rescaled velocity and the similarity functions of the structure
  functions and the flatness.
* `Intermittency.Supplement` proves the statements of the running text of the paper,
  including its examples and the exact values behind the decimal numbers it quotes.
  `Intermittency.Complements` adds further consequences that the running text uses: the
  moments of the sign factor, the sawtooth at time `t`, the concentration of `S_3` at a shock,
  the exact tail of the increments, flux bounds and two-separation slopes.
  `Intermittency.Remarks` proves the remaining remarks of the running text: the share of a
  moment carried by large values, the convolution of the logarithmic amplitude laws, the
  high-order moments of the samples that carry the third moment, the transport of the
  velocity along characteristics, and the zero mean of the initial velocity of a periodic
  potential.

Appendix B of the paper lists the declaration behind each numbered result.
-/
