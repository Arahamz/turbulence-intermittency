# Verification of the bibliography

Checked on 14 December 2026 and again on 15 December 2026. The bibliography `refs.bib` has 96 entries: 80 published works cited by DOI, 2 published works without a DOI, 10 preprints and 4 web sources. Every entry is cited in the text. Personal names use initials for given names. Corporate names and repository account names retain their original form. Places of publication are omitted. Journal names are given in full, as in the Crossref record of the journal.

## Method

Each DOI was resolved through the Crossref REST API, or through DataCite when Crossref does not hold it, and the record was compared with the entry: title, first author and number of authors, year, volume, issue, and first page or article number. The comparison was scripted and run on the final file on 15 December 2026; apart from the case below, it found only differences of format, such as an issue written as 07 or a page range written with a single hyphen. The remaining difference is that the Crossref record of `preshock` carries no publication date and no editors. The year 2001, the editors and the volume number 74 in the series follow Springer's recommended citation for the chapter, checked on 15 December 2026. The publisher's page for the volume (ISBN 9783540429784) gives the same editors and the copyright year 2001.

Two published works have no DOI, and the four web and repository records are cited by their address and date of access. For the article of Fournier and Frisch (`ff83`), the journal, volume, issue, year and page range were read from the first page of a scan of the article, and the statements attributed to it in the manuscript were checked against the text of that scan. For the chapter of Parisi and Frisch (`pf85`), the volume (title, editors, publisher, place and year) was checked against a library catalogue record, and the chapter title, the authors and the series of the volume against citations of it in the journal literature. Those citations do not agree on the page range (84-87 or 84-88), so the entry gives none.

A work that has a journal or proceedings version is cited in that version, with the preprint omitted. Each preprint was checked against its arXiv record (title, authors, year of first posting) and is cited with the DOI that arXiv assigns to it. On 15 December 2026 none of the ten arXiv records carried a journal reference or a journal DOI, and searches of Crossref and OpenAlex by title, and a general web search, found no published version of any of them. A preprint that is published later should be replaced by its version of record.

The web sources were opened on the dates given in their entries, and on 15 December 2026 all four addresses still resolved. Their entries give the address and the date of access, since such pages can change.

For works whose findings are described in the manuscript, the description was compared with the abstract of the record (Crossref, arXiv or OpenAlex) or with the opened text. For eight published works the statements were checked against an arXiv text of the article. The first version was used for `skew` (Chevillard, Garban, Rhodes and Vargas), `vol` (Cheskidov and Shvydkoy), `fmmy` (Frisch, Martins Afonso, Mazzino and Yakhot), `four` (Bedrossian, Coti Zelati, Punshon-Smith and Weber) and `exact` (Novack). The second version was used for `dns` (Iyer, Sreenivasan and Yeung) and `geom` (De Rosa, Drivas, Inversi and Isett), and the third for `hpzz25` (Hofmanová, Pappalettera, Zhu and Zhu). The publisher's page for the journal version of `skew` could not be opened without a subscription. Page, figure, theorem and section numbers of cited works are not quoted in the manuscript, because numbering can differ between versions. Classical works cited only for attribution were checked bibliographically. No claim is attributed to a work on the strength of its title.

## Published works

| Key | Title | Cited version | Identifier | Record |
|---|---|---|---|---|
| `k41a` | The local structure of turbulence in incompressible viscous fluid for very large Reynolds numbers | Proceedings of the Royal Society of London. Series A: Mathematical and Physical Sciences 1991 | doi:10.1098/rspa.1991.0075 | Crossref record |
| `k41c` | Dissipation of energy in the locally isotropic turbulence | Proceedings of the Royal Society of London. Series A: Mathematical and Physical Sciences 1991 | doi:10.1098/rspa.1991.0076 | Crossref record |
| `frisch` | Turbulence: The Legacy of A. N. Kolmogorov | Cambridge University Press 1995 | doi:10.1017/CBO9781139170666 | Crossref record |
| `bp` | Turbulence intermittency and velocity gradients | Journal of Fluid Mechanics 2026 | doi:10.1017/jfm.2026.11494 | Crossref record |
| `anselmet` | High-order velocity structure functions in turbulent shear flows | Journal of Fluid Mechanics 1984 | doi:10.1017/S0022112084000513 | Crossref record |
| `dns` | Scaling exponents saturate in three-dimensional isotropic turbulence | Physical Review Fluids 2020 | doi:10.1103/PhysRevFluids.5.054605 | Crossref record; statements compared with the text of the arXiv record 2002.11900 |
| `four` | A sufficient condition for the Kolmogorov 4/5 law for stationary martingale solutions to the 3D Navier-Stokes equations | Communications in Mathematical Physics 2019 | doi:10.1007/s00220-019-03396-6 | Crossref record; statements compared with the text of the arXiv record 1803.09695 |
| `exact` | Scaling laws and exact results in turbulence | Nonlinearity 2024 | doi:10.1088/1361-6544/ad6057 | Crossref record; statements compared with the text of the arXiv record 2310.01375 |
| `forced` | Onsager critical solutions of the forced Navier-Stokes equations | Communications on Pure and Applied Analysis 2024 | doi:10.3934/cpaa.2023071 | Crossref record |
| `geom` | Intermittency and dissipation regularity in turbulence | Archive for Rational Mechanics and Analysis 2026 | doi:10.1007/s00205-026-02245-w | Crossref record; statements compared with the text of the arXiv record 2502.10032 |
| `k62` | A refinement of previous hypotheses concerning the local structure of turbulence in a viscous incompressible fluid at high Reynolds number | Journal of Fluid Mechanics 1962 | doi:10.1017/S0022112062000518 | Crossref record |
| `obukhov` | Some specific features of atmospheric turbulence | Journal of Fluid Mechanics 1962 | doi:10.1017/S0022112062000506 | Crossref record |
| `mandelbrot` | Intermittent turbulence in self-similar cascades: divergence of high moments and dimension of the carrier | Journal of Fluid Mechanics 1974 | doi:10.1017/S0022112074000711 | Crossref record |
| `kp` | Sur certaines martingales de Benoit Mandelbrot | Advances in Mathematics 1976 | doi:10.1016/0001-8708(76)90151-1 | Crossref record |
| `fsn` | A simple dynamical model of intermittent fully developed turbulence | Journal of Fluid Mechanics 1978 | doi:10.1017/S0022112078001846 | Crossref record |
| `sl` | Universal scaling laws in fully developed turbulence | Physical Review Letters 1994 | doi:10.1103/PhysRevLett.72.336 | Crossref record |
| `dub` | Intermittency in fully developed turbulence: log-Poisson statistics and generalized scale covariance | Physical Review Letters 1994 | doi:10.1103/PhysRevLett.73.959 | Crossref record |
| `sw` | Quantized energy cascade and log-Poisson statistics in fully developed turbulence | Physical Review Letters 1995 | doi:10.1103/PhysRevLett.74.262 | Crossref record |
| `table` | Multiscale velocity correlations in turbulence and Burgers turbulence: fusion rules, Markov processes in scale, and multifractal predictions | Physical Review E 2018 | doi:10.1103/PhysRevE.98.023104 | Crossref record |
| `similar` | Refined similarity hypothesis using three-dimensional local averages | Physical Review E 2015 | doi:10.1103/PhysRevE.92.063024 | Crossref record |
| `vol` | Volumetric theory of intermittency in fully developed turbulence | Archive for Rational Mechanics and Analysis 2023 | doi:10.1007/s00205-023-01878-5 | Crossref record; statements compared with the text of the arXiv record 2203.11060 |
| `barral` | Inverse problems in multifractal analysis of measures | Annales Scientifiques de l'École Normale Supérieure 2015 | doi:10.24033/asens.2274 | Crossref record |
| `besovI` | The Frisch-Parisi conjecture I: prescribed multifractal behavior, and a partial solution | Journal de Mathématiques Pures et Appliquées 2023 | doi:10.1016/j.matpur.2023.05.003 | Crossref record |
| `besov` | The Frisch-Parisi conjecture II: Besov spaces in multifractal environment, and a full solution | Journal de Mathématiques Pures et Appliquées 2023 | doi:10.1016/j.matpur.2023.05.010 | Crossref record |
| `skew` | On a skewed and multifractal unidimensional random field, as a probabilistic representation of Kolmogorov's views on turbulence | Annales Henri Poincaré 2019 | doi:10.1007/s00023-019-00842-y | Crossref record; statements compared with the text of the arXiv record 1712.00332 |
| `onsager49` | Statistical hydrodynamics | Il Nuovo Cimento 1949 | doi:10.1007/BF02780991 | Crossref record |
| `eyink` | Energy dissipation without viscosity in ideal hydrodynamics I. Fourier analysis and local energy transfer | Physica D: Nonlinear Phenomena 1994 | doi:10.1016/0167-2789(94)90117-1 | Crossref record |
| `cet` | Onsager's conjecture on the energy conservation for solutions of Euler's equation | Communications in Mathematical Physics 1994 | doi:10.1007/BF02099744 | Crossref record |
| `dr` | Inertial energy dissipation for weak solutions of incompressible Euler and Navier-Stokes equations | Nonlinearity 2000 | doi:10.1088/0951-7715/13/1/312 | Crossref record |
| `onsager` | A proof of Onsager's conjecture | Annals of Mathematics 2018 | doi:10.4007/annals.2018.188.3.4 | Crossref record |
| `inter` | An intermittent Onsager theorem | Inventiones Mathematicae 2023 | doi:10.1007/s00222-023-01185-6 | Crossref record |
| `hopf` | The partial differential equation $u_t+uu_x=\mu u_{xx}$ | Communications on Pure and Applied Mathematics 1950 | doi:10.1002/cpa.3160030302 | Crossref record |
| `lax` | Hyperbolic systems of conservation laws II | Communications on Pure and Applied Mathematics 1957 | doi:10.1002/cpa.3160100406 | Crossref record |
| `evans` | Partial Differential Equations | Graduate Studies in Mathematics 2010 | doi:10.1090/gsm/019 | Crossref record |
| `aurell` | On the multifractal properties of the energy dissipation derived from turbulence data | Journal of Fluid Mechanics 1992 | doi:10.1017/S0022112092001782 | Crossref record |
| `preshock` | Burgulence | New Trends in Turbulence. Turbulence: nouveaux aspects 2001 | doi:10.1007/3-540-45674-0_7 | Crossref record; see Method |
| `burg` | Burgers turbulence | Physics Reports 2007 | doi:10.1016/j.physrep.2007.04.002 | Crossref record |
| `boritgafa` | Sharp estimates for turbulence in white-forced generalised Burgers equation | Geometric and Functional Analysis 2013 | doi:10.1007/s00039-013-0245-4 | Crossref record |
| `borit` | Decaying turbulence in the generalised Burgers equation | Archive for Rational Mechanics and Analysis 2014 | doi:10.1007/s00205-014-0766-5 | Crossref record |
| `bk` | One-Dimensional Turbulence and the Stochastic Burgers Equation | Mathematical Surveys and Monographs 2021 | doi:10.1090/surv/255 | Crossref record |
| `cascade` | On the action of multiplicative cascades on measures | International Mathematics Research Notices 2022 | doi:10.1093/imrn/rnab125 | Crossref record |
| `kraichnan` | Anomalous scaling of a randomly advected passive scalar | Physical Review Letters 1994 | doi:10.1103/PhysRevLett.72.1016 | Crossref record |
| `scalar` | Anomalous scaling of the passive scalar | Physical Review Letters 1995 | doi:10.1103/PhysRevLett.75.3834 | Crossref record |
| `modes` | Anomalous scaling in the N-point functions of a passive scalar | Physical Review E 1996 | doi:10.1103/PhysRevE.54.2564 | Crossref record |
| `mt` | Perturbative anomalous exponents from Kolmogorov multipliers | Physical Review Letters 2026 | doi:10.1103/6qrr-3646 | Crossref record |
| `sy` | Dynamics of three-dimensional turbulence from Navier-Stokes equations | Physical Review Fluids 2021 | doi:10.1103/PhysRevFluids.6.104604 | Crossref record |
| `lean4` | The Lean 4 theorem prover and programming language | Automated Deduction - CADE 28 2021 | doi:10.1007/978-3-030-79876-5_37 | Crossref record |
| `mathlib` | The Lean mathematical library | Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020) 2020 | doi:10.1145/3372885.3373824 | Crossref record |
| `kernel` | Lean4Lean: verifying a typechecker for Lean, in Lean | Types for Proofs and Programs (TYPES 2025) 2026 | doi:10.4230/LIPIcs.TYPES.2025.2 | DataCite record |
| `hamilton24` | Nonlinear Acoustics (third edition, edited by M. F. Hamilton and D. T. Blackstock) | Springer 2024 | doi:10.1007/978-3-031-58963-8 | Crossref record |
| `whitham` | Linear and Nonlinear Waves | Wiley 1999, reissue of the edition of 1974 | doi:10.1002/9781118032954 | Crossref record |
| `hpzz25` | Kolmogorov 4/5 law for the forced 3D Navier-Stokes equations | Stochastics and Partial Differential Equations: Analysis and Computations 2025 | doi:10.1007/s40072-025-00380-1 | Crossref record; statements compared with the abstract and text of the arXiv record 2304.14470 |
| `drops` | Intermittency and collisions of fast sedimenting droplets in turbulence | Physical Review Fluids 2022 | doi:10.1103/PhysRevFluids.7.124303 | Crossref record |
| `closure` | Statistical machine learning tools for probabilistic closures of turbulence models | Chaos: An Interdisciplinary Journal of Nonlinear Science 2025 | doi:10.1063/5.0267896 | Crossref record |
| `generative` | Turbulence scaling from deep learning diffusion generative models | Journal of Computational Physics 2024 | doi:10.1016/j.jcp.2024.113239 | Crossref record |
| `sa97` | The phenomenology of small-scale turbulence | Annual Review of Fluid Mechanics 1997 | doi:10.1146/annurev.fluid.29.1.435 | Crossref record |
| `cnt99` | Bounds for second order structure functions and energy spectrum in turbulence | Physics of Fluids 1999 | doi:10.1063/1.870086 | Crossref record |
| `align` | Self-regularization in turbulence from the Kolmogorov 4/5-law and alignment | Philosophical Transactions of the Royal Society A: Mathematical, Physical and Engineering Sciences 2022 | doi:10.1098/rsta.2021.0033 | Crossref record |
| `kraichnan97` | Passive scalar: scaling exponents and realizability | Physical Review Letters 1997 | doi:10.1103/PhysRevLett.78.4922 | Crossref record |
| `dat` | Scaling of turbulent velocity structure functions: plausibility constraints | Journal of Fluid Mechanics 2023 | doi:10.1017/jfm.2023.416 | Crossref record |
| `bppv84` | On the multifractal nature of fully developed turbulence and chaotic systems | Journal of Physics A: Mathematical and General 1984 | doi:10.1088/0305-4470/17/18/021 | Crossref record |
| `jaffard97` | Multifractal formalism for functions part I: results valid for all functions | SIAM Journal on Mathematical Analysis 1997 | doi:10.1137/S0036141095282991 | Crossref record |
| `jaffard00` | On the Frisch-Parisi conjecture | Journal de Mathématiques Pures et Appliquées 2000 | doi:10.1016/S0021-7824(00)00161-6 | Crossref record |
| `ms87` | Simple multifractal cascade model for fully developed turbulence | Physical Review Letters 1987 | doi:10.1103/PhysRevLett.59.1424 | Crossref record |
| `ekms97` | Probability distribution functions for the random forced Burgers equation | Physical Review Letters 1997 | doi:10.1103/PhysRevLett.78.1904 | Crossref record |
| `bf00` | Probability distribution functions of derivatives and increments for decaying Burgers turbulence | Physical Review E 2000 | doi:10.1103/PhysRevE.61.1395 | Crossref record |
| `dubrulle19` | Beyond Kolmogorov cascades | Journal of Fluid Mechanics 2019 | doi:10.1017/jfm.2019.98 | Crossref record |
| `ssv12` | Bernstein Functions: Theory and Applications | De Gruyter 2012 | doi:10.1515/9783110269338 | Crossref record |
| `novikov94` | Infinitely divisible distributions in turbulence | Physical Review E 1994 | doi:10.1103/PhysRevE.50.R3303 | Crossref record |
| `fmmy` | Does multifractal theory of turbulence have logarithms in the scaling relations? | Journal of Fluid Mechanics 2005 | doi:10.1017/S0022112005006178 | Crossref record; statements compared with the text of the arXiv record nlin/0506003 |
| `bacrymuzy` | Log-infinitely divisible multifractal processes | Communications in Mathematical Physics 2003 | doi:10.1007/s00220-003-0827-3 | Crossref record |
| `eyink03` | Local 4/5-law and energy dissipation anomaly in turbulence | Nonlinearity 2003 | doi:10.1088/0951-7715/16/1/309 | Crossref record |
| `eve00` | Statistical theory for the stochastic Burgers equation in the inviscid limit | Communications on Pure and Applied Mathematics 2000 | doi:10.1002/(SICI)1097-0312(200007)53:7<852::AID-CPA3>3.0.CO;2-5 | Crossref record |
| `pelinovsky13` | Universal power law for the energy spectrum of breaking Riemann waves | JETP Letters 2013 | doi:10.1134/S0021364013170116 | Crossref record |
| `oleinik` | Discontinuous solutions of non-linear differential equations | American Mathematical Society Translations: Series 2 1963 | doi:10.1090/trans2/026/05 | Crossref record |
| `poliakovsky18` | Jump detection in Besov spaces via a new BBM formula. Applications to Aviles-Giga-type functionals | Communications in Contemporary Mathematics 2018 | doi:10.1142/S0219199717500961 | Crossref record |
| `dat21` | Mathematical constraints on the scaling exponents in the inertial range of fluid turbulence | Physics of Fluids 2021 | doi:10.1063/5.0039643 | Crossref record |
| `kopyev21` | Comment on “Mathematical constraints on the scaling exponents in the inertial range of fluid turbulence” [Phys. Fluids 33(3), 031703 (2021)] | Physics of Fluids 2021 | doi:10.1063/5.0070027 | Crossref record |
| `kuksin24` | The K41 theory and turbulence in 1D Burgers equation | Chaos: An Interdisciplinary Journal of Nonlinear Science 2024 | doi:10.1063/5.0177259 | Crossref record |
| `kh38` | On the statistical theory of isotropic turbulence | Proceedings of the Royal Society of London. Series A - Mathematical and Physical Sciences 1938 | doi:10.1098/rspa.1938.0013 | Crossref record |

## Published works without a DOI

| Key | Title | Cited version | Identifier | Record |
|---|---|---|---|---|
| `pf85` | On the singularity structure of fully developed turbulence | Turbulence and Predictability in Geophysical Fluid Dynamics and Climate Dynamics 1985 | no DOI | catalogue record of the volume; see Method |
| `ff83` | L'équation de Burgers déterministe et statistique | Journal de Mécanique Théorique et Appliquée 1983 | no DOI | scan of the article; see Method |

## Preprints with no published version on 15 December 2026

| Key | Title | Cited version | Identifier | Record |
|---|---|---|---|---|
| `exp` | Experimental evidence for longitudinal scaling exponent saturation in shear turbulence | preprint 2026 | arXiv:2605.01867, doi:10.48550/arXiv.2605.01867 | arXiv record; no journal reference or journal DOI on the record; statements compared with the text of the first version |
| `shell` | First-principles perturbative theory of anomalous scaling in a stochastic shell model of turbulence | preprint 2026 | arXiv:2608.25167, doi:10.48550/arXiv.2608.25167 | arXiv record; no journal reference or journal DOI on the record |
| `brownian` | Formalization of Brownian motion in Lean | preprint 2025 | arXiv:2511.20118, doi:10.48550/arXiv.2511.20118 | arXiv record; no journal reference or journal DOI on the record |
| `elliptic` | Formalization of De Giorgi-Nash-Moser theory in Lean | preprint 2026 | arXiv:2604.05984, doi:10.48550/arXiv.2604.05984 | arXiv record; no journal reference or journal DOI on the record |
| `landau` | Formalization of Landau damping in the Vlasov-Poisson equations in Lean | preprint 2026 | arXiv:2609.16801, doi:10.48550/arXiv.2609.16801 | arXiv record; no journal reference or journal DOI on the record |
| `galerkin` | Formalization of the Galerkin construction for the two-dimensional Navier-Stokes equations in Lean | preprint 2026 | arXiv:2609.33033, doi:10.48550/arXiv.2609.33033 | arXiv record; no journal reference or journal DOI on the record |
| `leray` | Formalizing Leray-Hopf nonuniqueness for the unforced Navier-Stokes equations | preprint 2026 | arXiv:2612.04720, doi:10.48550/arXiv.2612.04720 | arXiv record; no journal reference or journal DOI on the record |
| `fidelity` | Navier-Stokes lost in translation: why Lean verification of AI autoformalisation does not guarantee correct natural language proofs | preprint 2026 | arXiv:2610.08144, doi:10.48550/arXiv.2610.08144 | arXiv record; no journal reference or journal DOI on the record |
| `wind` | Intermittency of turbulent inflow persists in short-lived wind turbine load extremes | preprint 2026 | arXiv:2612.08391, doi:10.48550/arXiv.2612.08391 | arXiv record; no journal reference or journal DOI on the record |
| `acg25` | Shock formation in 1D conservation laws I: inviscid structure | preprint 2025 | arXiv:2506.17148, doi:10.48550/arXiv.2506.17148 | arXiv record; no journal reference or journal DOI on the record |

## Web sources

| Key | Title | Cited version | Identifier | Record |
|---|---|---|---|---|
| `openai` | On the Navier-Stokes Millennium Prize Problem | Web page, 8 September (updated 10 September) 2026 | https://openai.com/index/navier-stokes-solution/ | page opened on 14 December 2026 |
| `blowup` | Finite-time blow-up for the Navier-Stokes equations | Manuscript, version of 20 November, with a Lean 4 formalisation 2026 | https://github.com/tristanbuckmaster/navier-stokes | page opened on 14 December 2026 |
| `leanturb` | lean-turbulence | GitHub repository 2026 | https://github.com/richardsondx/lean-turbulence | page opened on 14 December 2026 |
| `nanoda` | nanoda_lib: type inference and checking for the Lean theorem prover | GitHub repository 2026, version 0.4.17 as distributed with the Lean 4.36.0 toolchain | https://github.com/ammkrn/nanoda_lib | repository record read on 15 December 2026 |
