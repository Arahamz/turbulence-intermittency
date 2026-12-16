/-
Intermittency/Universal.lean

The necessary conditions on the exponents of a family of random variables (concavity,
monotonicity, zeta_3 <= 1) and the divergence of the flatness.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Moments
public import Intermittency.Exponents

/-!
# The universal constraints, assembled

`HasExponents μ X ζ` records that the structure functions of all orders `p ≥ 0` of the family
`X` have (logarithmic) scaling exponents `ζ p`.  This file states, for such a family, the
following consequences of moment inequalities and of the additional hypotheses stated in each
theorem:

* `HasExponents.zero`: `ζ 0 = 0`;
* `HasExponents.concaveOn`: `ζ` is concave on `[0, ∞)`;
* `HasExponents.monotoneOn_of_bounded`, `HasExponents.monotoneOn_of_moments_bounded`: `ζ` is
  nondecreasing for bounded velocities, and more generally whenever all moments stay bounded;
* `HasExponents.three_le_one_of_flux`: a signed third-order flux law gives `ζ 3 ≤ 1`;
* `HasExponents.le_k41_of_flux`: hence `ζ p ≤ p / 3` for all `p ≥ 3`;
* `HasExponents.three_eq_one`: with a matching upper bound, `ζ 3 = 1`;
* `HasExponents.bowtie`: `min (p/3) 1 ≤ ζ p ≤ max (p/3) 1` for bounded velocities with `ζ 3 = 1`;
* `HasExponents.flatness_tendsto_atTop`: `ζ 4 < 2 ζ 2` forces the flatness to blow up;
* `HasExponents.flatness_tendsto_atTop_of_flux`: under the flux law, `ζ 2 > 2/3` forces the
  flatness to blow up.

These theorems use only moment inequalities and the stated hypotheses; none of them uses the
Navier–Stokes equations, and none of them determines `ζ`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The family `X` (one real random variable `X ℓ` per scale `ℓ`) has structure-function
exponents `ζ p` at every order `p ≥ 0`, with the measurability and integrability needed for the
moments to be meaningful.

Only measurability in the sample variable at each fixed small scale is required: there is no
joint measurability in `(ℓ, ω)`, and `X` is not assumed to be the family of increments of a
field. -/
structure HasExponents (μ : Measure Ω) (X : ℝ → Ω → ℝ) (ζ : ℝ → ℝ) : Prop where
  /-- The increments are measurable at small scales. -/
  measurable : ∀ᶠ ℓ in 𝓝[>] 0, AEStronglyMeasurable (X ℓ) μ
  /-- For each fixed `p ≥ 0`, the absolute moment of order `p` is finite at all sufficiently
  small scales (the threshold may depend on `p`). -/
  integrable : ∀ p : ℝ, 0 ≤ p → ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ p) μ
  /-- The structure function of order `p` has scaling exponent `ζ p`. -/
  exponent : ∀ p : ℝ, 0 ≤ p → HasScalingExponent (structureFunction μ X p) (ζ p)

namespace HasExponents

variable {X : ℝ → Ω → ℝ} {ζ : ℝ → ℝ}

/-- `ζ 0 = 0`. -/
theorem zero [IsProbabilityMeasure μ] (h : HasExponents μ X ζ) : ζ 0 = 0 :=
  scalingExponent_zero (h.exponent 0 le_rfl)

/-- **The exponent function is concave.** -/
theorem concaveOn [IsProbabilityMeasure μ] (h : HasExponents μ X ζ) :
    ConcaveOn ℝ (Ici 0) ζ := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul]
  exact scalingExponent_concave hx hy ha (by linarith) h.measurable (h.integrable x hx)
    (h.integrable y hy) (h.exponent x hx) (h.exponent y hy)
    (h.exponent _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)))

/-- **For bounded velocities the exponent function is nondecreasing.** -/
theorem monotoneOn_of_bounded [IsProbabilityMeasure μ] (h : HasExponents μ X ζ) {M : ℝ}
    (hbdd : ∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂μ, |X ℓ ω| ≤ M) : MonotoneOn ζ (Ici 0) :=
  fun x hx y hy hxy =>
    scalingExponent_mono_of_bounded hx hxy h.measurable hbdd (h.exponent x hx) (h.exponent y hy)

/-- **If every moment stays bounded at small scales, the exponent function is nondecreasing.**
This needs no uniform bound on the increments themselves. -/
theorem monotoneOn_of_moments_bounded [IsProbabilityMeasure μ] (h : HasExponents μ X ζ)
    (hbdd : ∀ p : ℝ, 0 ≤ p → ∃ C, ∀ᶠ ℓ in 𝓝[>] 0, structureFunction μ X p ℓ ≤ C) :
    MonotoneOn ζ (Ici 0) :=
  monotoneOn_of_concaveOn_of_nonneg h.concaveOn fun p hp => by
    obtain ⟨C, hC⟩ := hbdd p hp
    exact (h.exponent p hp).nonneg_of_le
      (Eventually.of_forall fun ℓ => structureFunction_nonneg X p ℓ) hC

/-- **A signed flux law gives `ζ 3 ≤ 1`.**  If `c ℓ ≤ |E (X ℓ)³|` at small scales for some
`c > 0` (for instance Kolmogorov's 4/5 law, `E (X ℓ)³ = -(4/5) ε ℓ`), then `ζ 3 ≤ 1`. -/
theorem three_le_one_of_flux (h : HasExponents μ X ζ) {c : ℝ} (hc : 0 < c)
    (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ ω, X ℓ ω ^ 3 ∂μ|) : ζ 3 ≤ 1 := by
  have h1 : HasScalingExponent (fun ℓ : ℝ => ℓ ^ (1 : ℝ)) 1 := hasScalingExponent_rpow 1
  refine h1.le_of_le (h.exponent 3 (by norm_num)) (inv_pos.mpr hc) ?_
  filter_upwards [hflux, eventually_small] with ℓ hℓ hs
  rw [Real.rpow_one]
  refine ⟨hs.1, ?_⟩
  have h2 : c * ℓ ≤ structureFunction μ X 3 ℓ :=
    hℓ.trans (abs_integral_cube_le_absMoment (X ℓ))
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith

/-- Under a signed flux law the exponent function is flux-admissible. -/
theorem fluxAdmissible_of_flux [IsProbabilityMeasure μ] (h : HasExponents μ X ζ) {c : ℝ}
    (hc : 0 < c) (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ ω, X ℓ ω ^ 3 ∂μ|) : FluxAdmissible ζ :=
  ⟨h.concaveOn, h.zero, h.three_le_one_of_flux hc hflux⟩

/-- **K41 is an upper bound for all orders above three, as a consequence of the flux law alone**:
if `c ℓ ≤ |E (X ℓ)³|` at small scales, then `ζ p ≤ p / 3` for every `p ≥ 3`. -/
theorem le_k41_of_flux [IsProbabilityMeasure μ] (h : HasExponents μ X ζ) {c : ℝ} (hc : 0 < c)
    (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ ω, X ℓ ω ^ 3 ∂μ|) {p : ℝ} (hp : 3 ≤ p) :
    ζ p ≤ p / 3 :=
  (h.fluxAdmissible_of_flux hc hflux).le_k41 hp

/-- **The absolute third-order normalisation.**  If the signed flux is bounded below,
`c ℓ ≤ |E (X ℓ)³|`, and the absolute third moment is bounded above, `E|X ℓ|³ ≤ C ℓ`, then
`ζ 3 = 1`. -/
theorem three_eq_one (h : HasExponents μ X ζ) {c C : ℝ} (hc : 0 < c)
    (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ ω, X ℓ ω ^ 3 ∂μ|)
    (hup : ∀ᶠ ℓ in 𝓝[>] 0, structureFunction μ X 3 ℓ ≤ C * ℓ) : ζ 3 = 1 := by
  refine (h.exponent 3 (by norm_num)).unique (hasScalingExponent_of_bounds (c := c) (C := C) hc ?_)
  filter_upwards [hflux, hup] with ℓ h1 h2
  rw [Real.rpow_one]
  exact ⟨h1.trans (abs_integral_cube_le_absMoment (X ℓ)), h2⟩

/-- With the absolute third-order normalisation the exponent function is admissible. -/
theorem admissible [IsProbabilityMeasure μ] (h : HasExponents μ X ζ) (h3 : ζ 3 = 1) :
    Admissible ζ :=
  ⟨h.concaveOn, h.zero, h3⟩

/-- **The bow-tie theorem.**  For bounded increments normalised by `ζ 3 = 1`, every exponent lies
between the Kolmogorov value `p / 3` and the shock value `1`:
`min (p/3) 1 ≤ ζ p ≤ max (p/3) 1` for all `p ≥ 0`. -/
theorem bowtie [IsProbabilityMeasure μ] (h : HasExponents μ X ζ) {M : ℝ}
    (hbdd : ∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂μ, |X ℓ ω| ≤ M) (h3 : ζ 3 = 1) {p : ℝ} (hp : 0 ≤ p) :
    min (p / 3) 1 ≤ ζ p ∧ ζ p ≤ max (p / 3) 1 :=
  (h.admissible h3).bowtie (h.monotoneOn_of_bounded hbdd) hp

/-- At small scales the increments are non-degenerate as soon as some exponent is nonzero. -/
theorem eventually_not_ae_zero [IsProbabilityMeasure μ] (h : HasExponents μ X ζ) {p : ℝ}
    (hp : 0 ≤ p) (hζ : ζ p ≠ 0) : ∀ᶠ ℓ in 𝓝[>] 0, ¬ X ℓ =ᵐ[μ] 0 := by
  by_contra hcon
  rw [not_eventually] at hcon
  refine hζ (tendsto_nhds_unique_of_frequently_eq (h.exponent p hp) tendsto_const_nhds
    (hcon.mono fun ℓ hℓ => ?_))
  simp [structureFunction, log_absMoment_of_ae_zero (not_not.mp hℓ)]

/-- **A fourth-order exponent gap is intermittency.**  If `ζ 4 < 2 ζ 2`, then the flatness
`S₄ / S₂²` of the increments tends to `+∞` as `ℓ → 0⁺`.  No non-degeneracy hypothesis is needed:
the exponent gap forces it. -/
theorem flatness_tendsto_atTop [IsProbabilityMeasure μ] (h : HasExponents μ X ζ)
    (hanom : ζ 4 < 2 * ζ 2) :
    Tendsto (fun ℓ => structureFunction μ X 4 ℓ / structureFunction μ X 2 ℓ ^ 2)
      (𝓝[>] 0) atTop := by
  have hnd : ∀ᶠ ℓ in 𝓝[>] 0, ¬ X ℓ =ᵐ[μ] 0 := by
    by_cases h2 : ζ 2 = 0
    · exact h.eventually_not_ae_zero (p := 4) (by norm_num) (by linarith)
    · exact h.eventually_not_ae_zero (p := 2) (by norm_num) h2
  have hpos : ∀ p : ℝ, 0 ≤ p → ∀ᶠ ℓ in 𝓝[>] 0, 0 < structureFunction μ X p ℓ := fun p hp => by
    filter_upwards [hnd, h.integrable p hp] with ℓ h1 h2
    exact absMoment_pos h1 h2
  exact Intermittency.flatness_tendsto_atTop (h.exponent 2 (by norm_num))
    (h.exponent 4 (by norm_num)) (hpos 2 (by norm_num)) (hpos 4 (by norm_num)) hanom

/-- **Given the flux law, a second-order anomaly is intermittency.**  If the signed third moment
satisfies `c ℓ ≤ |E (X ℓ)³|` and the second-order exponent exceeds `2/3`, then the flatness tends
to `+∞`. -/
theorem flatness_tendsto_atTop_of_flux [IsProbabilityMeasure μ] (h : HasExponents μ X ζ) {c : ℝ}
    (hc : 0 < c) (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ ω, X ℓ ω ^ 3 ∂μ|) (h2 : 2 / 3 < ζ 2) :
    Tendsto (fun ℓ => structureFunction μ X 4 ℓ / structureFunction μ X 2 ℓ ^ 2)
      (𝓝[>] 0) atTop := by
  have h4 := (h.fluxAdmissible_of_flux hc hflux).le_k41_sub_of_two (p := 4) (by norm_num)
  exact h.flatness_tendsto_atTop (by linarith)

end HasExponents

end Intermittency
