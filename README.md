# Structure-function exponents compatible with the four-fifths law and the onset of intermittency in Burgers flow

Author: Arash Hamzehloo, ETH Zurich, 2026

This repository contains a Lean 4 library of machine-checked theorems on the scaling of
structure functions in turbulence. It also holds the accompanying paper and the Python code
that draws its figures and checks its numbers. The paper is available on arXiv as
[arXiv:2612.26698](https://arxiv.org/abs/2612.26698).

## The question

In a turbulent flow the structure functions `S_p(ℓ) = E|δ_ℓ u|^p` are the absolute moments of
the velocity difference across a distance `ℓ`. At small separations they are expected to scale
as `ℓ^ζ_p`, and Kolmogorov's 1941 theory gives `ζ_p = p/3`. Measured exponents of high order
fall below this line. When `ζ_4 < 2ζ_2`, the flatness `S_4/S_2²` grows without bound as the
separation decreases. Such growth is the usual sign of intermittency. No derivation of the
measured values from the Navier–Stokes equations is known.

The paper asks which exponents are compatible with constraints that can be proved. These are
Hölder's inequality, bounded velocities and the four-fifths law, which ties the signed third
moment to the mean energy flux. The paper then follows the exponents of inviscid Burgers flow
through the formation of its first singularity.

## Results

- One-scale statistics. Fix `c > 0`, and let `X_ℓ` be uniformly bounded centred random
  variables with `E X_ℓ³ = -c ℓ` for `0 < ℓ < 1`. Their possible exponents, defined as
  logarithmic limits, are exactly the concave nondecreasing functions `ζ` on `[0, ∞)` with
  `ζ_0 = 0` and `ζ_3 ≤ 1` (`exponents_characterization`). An explicit family realises each of
  them (`exists_realization`). For every `h ≥ 0`, its amplitude has the exact tail law
  `P(Y_ℓ ≥ ℓ^h) = ℓ^C(h)`, with `ℓ^∞ = 0` (`tail_law`, `tail_law_of_not_bddAbove`). The
  Kolmogorov and She–Leveque exponents occur with the same signed third moment
  (`exists_k41_and_sheLeveque`). At fixed `c`, the values `ζ_2 = 0.72` and `ζ_3 = 1` allow
  every `ζ_6` in `[1, 1.84]`.
- Exact power laws. Exact power laws at two distinct separations, with common positive
  prefactors for every `p > 0`, make the exponents real-analytic on `(0, ∞)`
  (`analyticOnNhd_of_exact_power_laws`). For amplitudes in `[0, 1]`, unit prefactors at every
  separation characterise the Bernstein functions (`exists_unitPowerLaw_iff`).
- Large increments and cascades. Suppose that events of probability `O(ℓ^κ)` contribute at
  least `a ℓ` to the third absolute moment, with `a > 0`. If the increments have finite moments
  of order `p ≥ 3` and `S_p` has an exponent `ζ_p`, then `ζ_p ≤ p/3 - κ(p-3)/3`
  (`scalingExponent_le_of_flux_concentration`). In a cascade with scale ratio `λ > 1`, let the
  multipliers `W_i` be independent with a common moment `E|W_i|^(p/3) = m > 0`. Then
  `ζ_p = p/3 - log m / log λ` (`cascade_hasScalingExponent`). Among log-normal exponent
  functions, only Kolmogorov's is compatible with bounded increments
  (`k62_not_exponents_of_bounded`).
- Burgers flow. Take periodic inviscid Burgers flow given by the Hopf–Lax formula with a smooth
  nonconstant periodic potential. Then `ζ_p = p` before the breaking time and
  `ζ_p = min(p, 1)` afterwards (`burgers_transition_flatness`). Once shocks form, the signed
  third moment is asymptotic to `-ℓ` times the sum of the cubed jump magnitudes in one period
  (`hopfLax_tendsto_integral_increment_cube_div_eq`). For a piecewise smooth entropy solution,
  this sum is twelve times the rate of energy dissipation between shock interactions
  (`hasDerivAt_energy_piecewise_of_lax`).
- The breaking time. Suppose that the points of maximum compression are nondegenerate. At the
  breaking time the velocity then has cube-root preshocks, and `ζ_p = min(p, 1 + p/3)`. Each
  structure function has an explicit leading term, with a factor `|log ℓ|` at `p = 3/2`
  (`PreshockData.structureFunctions_at_breaking`). The flatness diverges as `ℓ^-1`, while the
  signed third moment is of order `ℓ²` and the energy keeps its initial value. In this flow the
  increments become intermittent at the instant of breaking, before any energy is dissipated.
  At fixed separation the structure functions are continuous in time through breaking
  (`PreshockData.continuous_in_time`).
- Similarity near the breaking time. For a single nondegenerate preshock, fix
  `ξ = ℓ/|t - t*|^(3/2)`. As `t → t*`, the rescaled velocity converges pointwise to the
  profile of the cubic normal form, except at the shock after breaking. The compensated
  moments `S_p(ℓ)/ℓ^(1+p/3)` for `p > 3/2` and the compensated flatness `ℓ S_4/S_2²` also
  converge (`Similarity.PreshockSetting.similarity_before`, `similarity_after`,
  `tendsto_flatness_before`, `tendsto_flatness_after`). Their limits are
  different functions of `ξ` on the two sides of `t*`. As `ξ → ∞`, these functions tend to
  their values at breaking. In this order of limits, the `ℓ^-1` scaling of the flatness
  appears before any singularity forms.

Every numbered result of the paper has a Lean proof. Appendix B of the paper also lists the
formal proofs of the mathematical statements in the running text, examples, remarks and figure
captions. Results attributed to other work, numerical evaluations and the heuristic scaling
argument of Section 7.2 are outside this scope. The scripts in `analysis/verification`
evaluate the explicit examples independently in 30-digit arithmetic.

## Layout

| Path | Content |
| --- | --- |
| `Intermittency/`, `Intermittency.lean` | the Lean library and its root file |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Lean 4.36.0, with Mathlib pinned at v4.36.0 |
| `scripts/` | axiom audit, declaration list and kernel checks, with the logs of the last run in `scripts/logs/` |
| `analysis/figures/` | Python sources of the nine figures and of the numbers quoted in the paper |
| `analysis/verification/` | the 30-digit checks, with their logs |
| `paper/` | LaTeX source (`main.tex` and `sections/`), bibliography, figures (EPS as drawn, PDF for pdfLaTeX), the compiled PDF and the arXiv packaging script |

## Checking the proofs

With [elan](https://github.com/leanprover/elan) installed, the toolchain named in
`lean-toolchain` is fetched automatically.

```
lake exe cache get                                         # prebuilt Mathlib, optional
lake build                                                 # no errors, no warnings
lake env lean scripts/AuditAxioms.lean                     # axioms of every declaration
lake env lean scripts/ListDeclarations.lean > declarations.tsv
bash scripts/check_kernel.sh                               # leanchecker and nanoda
```

The sources contain no `sorry`, no added axiom and no `native_decide`. In the run logged in
`scripts/logs/`, the 1,372 declarations whose names begin with `Intermittency` depend only on
`propext`, `Classical.choice` and `Quot.sound`. These declarations include those that Lean
generates, and the three axioms are those that Mathlib itself uses. `leanchecker` and
`leanchecker-paranoid` accept all 42 modules. The type checker nanoda is written
independently of the Lean kernel. It accepts the export of 1,318 declarations of the library
with all their dependencies, 65,703 declarations in all.

`scripts/ListDeclarations.lean` selects these 1,318 declarations.
`analysis/verification/check_formal_names.py` checks every declaration named in Appendix B of
the paper against the same list. The nanoda log contains the message `Unable to print axioms`,
which means that the pretty-printer could not list the axioms that nanoda met. The checker
configuration written by `scripts/check_kernel.sh` permits only the three axioms above and
rejects any other. Each `leanchecker` process and the export need about 7 GB of memory.

## Figures and numbers

```
(cd analysis/figures && python3 make_figures.py)            # the nine figures, as EPS
(cd analysis/verification && sh run_all.sh logs 8)          # the 30-digit checks
```

Every value is a closed form or a deterministic evaluation of an explicit formula at a fixed
time. The check of the declaration names in the paper's appendix reads `declarations.tsv`,
which the command above writes. `analysis/README.md` lists the requirements and the scripts.
`paper/README.md` explains how to compile the paper and build the arXiv archive.

## Scope

The one-scale theorems take the signed third-moment law as a hypothesis. The characterisation
concerns the statistics at each separation separately, with no relation imposed between
separations and no underlying velocity field. In the Burgers results the Hopf–Lax formula
defines the solution, and the statistics are averages over one period at a fixed time. Lean's
functions are total, so `log 0 = 0`, `x / 0 = 0` and the integral of a non-integrable function
is `0`. The theorems assume or prove the nondegeneracy they need. No statement here concerns
solutions of the Navier–Stokes equations.

## How the work was produced

The author used Claude Fable 5.2 and Claude Opus 5.5 (Anthropic), through Claude Code, to
prepare the library, the analysis code and the paper. The author used the gpt-6.3-astra model
(OpenAI), through Codex, to review the paper and to suggest changes of wording. All three
models were used in December 2026. The author checked the content and takes full
responsibility for it.

## Citation

To cite the paper or the library, use this BibTeX entry.

```bibtex
@misc{hamzehloo2026structure,
  author        = {Hamzehloo, Arash},
  title         = {Structure-function exponents compatible with the four-fifths law and the
                   onset of intermittency in {B}urgers flow},
  year          = {2026},
  eprint        = {2612.26698},
  archivePrefix = {arXiv},
  primaryClass  = {physics.flu-dyn},
  doi           = {10.48550/arXiv.2612.26698},
  url           = {https://arxiv.org/abs/2612.26698}
}
```
