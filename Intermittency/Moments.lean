/-
Intermittency/Moments.lean

Structure functions of a family of random variables: Hoelder interpolation between orders
and the lower bounds on the moments implied by the four-fifths law.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Scaling

/-!
# Structure functions and the universal constraints on their exponents

Let `(Ω, μ)` be a probability space and `X ℓ : Ω → ℝ` the (longitudinal) velocity increment at
separation `ℓ`.  The structure function of order `p` is `S_p(ℓ) = E |X ℓ| ^ p`.

This file proves model-independent facts about such moments.  Nothing here uses the equations
of motion: the results follow from standard moment inequalities (Hölder, Lyapunov, Markov)
together with the scaling, boundedness and flux hypotheses stated in each theorem.

* `absMoment_interp_le`: Lyapunov's inequality (log-convexity of `p ↦ S_p`);
* `scalingExponent_concave`: the exponents `ζ_p` form a concave function of `p`;
* `scalingExponent_mono_of_bounded`: for bounded velocities `ζ_p` is nondecreasing (Frisch);
* `hyperflatness_tendsto_atTop`, `flatness_tendsto_atTop`: a strict exponent gap
  `ζ_q < (q / p) ζ_p` forces the normalised moment `S_q / S_p ^ (q / p)` to blow up at small
  scales; in particular `ζ_4 < 2 ζ_2` forces the flatness to blow up;
* `absMoment_ge_of_flux`, `absMoment_ge_of_fourFifths`, `absMoment_ge_of_flux_of_bounded`: exact
  single-scale consequences of a signed third-order flux law such as Kolmogorov's 4/5 law.

**Conventions.**  The expectation interpretation requires `μ` to be a probability measure (the
theorems that need it assume `IsProbabilityMeasure μ`).  The definitions allow orders `p < 0`,
with Lean's convention `0 ^ p = 0` for `p ≠ 0`: for negative `p`, `absMoment μ X p` ignores the
set where `X` vanishes and agrees with the usual negative moment only if `X ≠ 0` almost surely.
All headline results are stated for `p ≥ 0`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The absolute moment of order `p` of the random variable `X`. -/
noncomputable def absMoment (μ : Measure Ω) (X : Ω → ℝ) (p : ℝ) : ℝ := ∫ ω, |X ω| ^ p ∂μ

/-- The structure function of order `p` at scale `ℓ` of a family of increments `X`. -/
noncomputable def structureFunction (μ : Measure Ω) (X : ℝ → Ω → ℝ) (p ℓ : ℝ) : ℝ :=
  absMoment μ (X ℓ) p

theorem absMoment_nonneg (X : Ω → ℝ) (p : ℝ) : 0 ≤ absMoment μ X p :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem structureFunction_nonneg (X : ℝ → Ω → ℝ) (p ℓ : ℝ) : 0 ≤ structureFunction μ X p ℓ :=
  absMoment_nonneg _ _

@[simp]
theorem absMoment_zero [IsProbabilityMeasure μ] (X : Ω → ℝ) : absMoment μ X 0 = 1 := by
  simp [absMoment]

theorem absMoment_of_ae_zero {X : Ω → ℝ} (h : X =ᵐ[μ] 0) {p : ℝ} (hp : p ≠ 0) :
    absMoment μ X p = 0 := by
  have h0 : (fun ω => |X ω| ^ p) =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards [h] with ω hω
    simp [hω, Real.zero_rpow hp]
  rw [absMoment, integral_congr_ae h0, integral_zero]

/-- With Lean's conventions the logarithm of every moment of a vanishing increment is `0`. -/
theorem log_absMoment_of_ae_zero [IsProbabilityMeasure μ] {X : Ω → ℝ} (h : X =ᵐ[μ] 0) (p : ℝ) :
    Real.log (absMoment μ X p) = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [absMoment_zero, Real.log_one]
  · rw [absMoment_of_ae_zero h hp, Real.log_zero]

/-- A non-degenerate random variable has strictly positive absolute moments. -/
theorem absMoment_pos {X : Ω → ℝ} (hX : ¬ X =ᵐ[μ] 0) {p : ℝ}
    (hint : Integrable (fun ω => |X ω| ^ p) μ) : 0 < absMoment μ X p := by
  rw [absMoment, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _) hint]
  have h1 : μ {ω | X ω ≠ 0} ≠ 0 := fun h0 => hX (ae_iff.mpr h0)
  refine lt_of_lt_of_le (pos_iff_ne_zero.mpr h1) (measure_mono ?_)
  intro ω hω
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hω) p).ne'

/-- Measurability of `|X| ^ p`. -/
theorem aestronglyMeasurable_abs_rpow {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (p : ℝ) :
    AEStronglyMeasurable (fun ω => |X ω| ^ p) μ :=
  ((continuous_abs.comp_aestronglyMeasurable hX).aemeasurable.pow_const p).aestronglyMeasurable

/-- On a probability space, integrability of a high moment implies integrability of the lower
ones. -/
theorem integrable_abs_rpow_of_le [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hint : Integrable (fun ω => |X ω| ^ q) μ) :
    Integrable (fun ω => |X ω| ^ p) μ := by
  have h := integrable_norm_rpow_of_le hX hp (hp.trans hpq) hpq
    (by simpa only [Real.norm_eq_abs] using hint)
  simpa only [Real.norm_eq_abs] using h

/-- **Lyapunov's inequality** (log-convexity of the moments in the order): for `p, q ≥ 0` and
`θ ∈ [0, 1]`, `S_{θ p + (1-θ) q} ≤ S_p ^ θ * S_q ^ (1-θ)`. -/
theorem absMoment_interp_le {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {p q θ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpi : Integrable (fun ω => |X ω| ^ p) μ) (hqi : Integrable (fun ω => |X ω| ^ q) μ) :
    absMoment μ X (θ * p + (1 - θ) * q) ≤ absMoment μ X p ^ θ * absMoment μ X q ^ (1 - θ) := by
  rcases hθ0.eq_or_lt with rfl | hθ0'
  · simp [absMoment]
  rcases hθ1.eq_or_lt with rfl | hθ1'
  · simp [absMoment]
  have hθ1'' : 0 < 1 - θ := by linarith
  have hconj : (1 / θ).HolderConjugate (1 / (1 - θ)) :=
    Real.holderConjugate_one_div hθ0' hθ1'' (by ring)
  have hfg : ∀ ω, |X ω| ^ (θ * p + (1 - θ) * q) = |X ω| ^ (θ * p) * |X ω| ^ ((1 - θ) * q) :=
    fun ω => Real.rpow_add_of_nonneg (abs_nonneg _) (mul_nonneg hθ0'.le hp)
      (mul_nonneg hθ1''.le hq)
  have hfp : ∀ ω, (|X ω| ^ (θ * p)) ^ (1 / θ) = |X ω| ^ p := fun ω => by
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  have hgq : ∀ ω, (|X ω| ^ ((1 - θ) * q)) ^ (1 / (1 - θ)) = |X ω| ^ q := fun ω => by
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  have hf_mem : MemLp (fun ω => |X ω| ^ (θ * p)) (ENNReal.ofReal (1 / θ)) μ := by
    rw [← integrable_norm_rpow_iff (aestronglyMeasurable_abs_rpow hX _)
      (by simpa using hθ0') ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    refine hpi.congr (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (X ω)) (θ * p))]
    exact (hfp ω).symm
  have hg_mem : MemLp (fun ω => |X ω| ^ ((1 - θ) * q)) (ENNReal.ofReal (1 / (1 - θ))) μ := by
    rw [← integrable_norm_rpow_iff (aestronglyMeasurable_abs_rpow hX _)
      (by simpa using hθ1') ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)]
    refine hqi.congr (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (X ω)) ((1 - θ) * q))]
    exact (hgq ω).symm
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg (X ω)) (θ * p))
    (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg (X ω)) ((1 - θ) * q)) hf_mem hg_mem
  simp only [hfp, hgq] at hH
  simp only [one_div, inv_inv] at hH
  simpa only [absMoment, hfg] using hH

/-- Logarithmic form of Lyapunov's inequality on a probability space.  Thanks to the conventions
`log 0 = 0` and `0 ^ 0 = 1`, no non-degeneracy assumption is needed. -/
theorem log_absMoment_interp_le [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {p q θ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hpi : Integrable (fun ω => |X ω| ^ p) μ)
    (hqi : Integrable (fun ω => |X ω| ^ q) μ) :
    Real.log (absMoment μ X (θ * p + (1 - θ) * q)) ≤
      θ * Real.log (absMoment μ X p) + (1 - θ) * Real.log (absMoment μ X q) := by
  by_cases hdeg : X =ᵐ[μ] 0
  · simp [log_absMoment_of_ae_zero hdeg]
  have hr0 : 0 ≤ θ * p + (1 - θ) * q :=
    add_nonneg (mul_nonneg hθ0 hp) (mul_nonneg (by linarith) hq)
  have hri : Integrable (fun ω => |X ω| ^ (θ * p + (1 - θ) * q)) μ := by
    rcases le_total p q with hpq | hqp
    · refine integrable_abs_rpow_of_le hX hr0 ?_ hqi
      nlinarith [mul_nonneg hθ0 (sub_nonneg.mpr hpq)]
    · refine integrable_abs_rpow_of_le hX hr0 ?_ hpi
      nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hqp)]
  have hSp : 0 < absMoment μ X p := absMoment_pos hdeg hpi
  have hSq : 0 < absMoment μ X q := absMoment_pos hdeg hqi
  have hSr : 0 < absMoment μ X (θ * p + (1 - θ) * q) := absMoment_pos hdeg hri
  have h := Real.log_le_log hSr (absMoment_interp_le hX hp hq hθ0 hθ1 hpi hqi)
  rwa [Real.log_mul (Real.rpow_pos_of_pos hSp _).ne' (Real.rpow_pos_of_pos hSq _).ne',
    Real.log_rpow hSp, Real.log_rpow hSq] at h

/-- **Concavity of the scaling exponents.**  If the structure functions of orders `p`, `q` and
`θ p + (1-θ) q` have scaling exponents, then `ζ_{θ p + (1-θ) q} ≥ θ ζ_p + (1-θ) ζ_q`.
This holds for *any* family of random variables: it is a consequence of Hölder's inequality and
uses nothing about fluid mechanics. -/
theorem scalingExponent_concave [IsProbabilityMeasure μ] {X : ℝ → Ω → ℝ}
    {p q θ ζp ζq ζr : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hX : ∀ᶠ ℓ in 𝓝[>] 0, AEStronglyMeasurable (X ℓ) μ)
    (hpi : ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ p) μ)
    (hqi : ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ q) μ)
    (hζp : HasScalingExponent (structureFunction μ X p) ζp)
    (hζq : HasScalingExponent (structureFunction μ X q) ζq)
    (hζr : HasScalingExponent (structureFunction μ X (θ * p + (1 - θ) * q)) ζr) :
    θ * ζp + (1 - θ) * ζq ≤ ζr := by
  have hlim : Tendsto (fun ℓ => θ * (Real.log (structureFunction μ X p ℓ) / Real.log ℓ) +
      (1 - θ) * (Real.log (structureFunction μ X q ℓ) / Real.log ℓ)) (𝓝[>] 0)
      (𝓝 (θ * ζp + (1 - θ) * ζq)) := (hζp.const_mul θ).add (hζq.const_mul (1 - θ))
  refine le_of_tendsto_of_tendsto hlim hζr ?_
  filter_upwards [hX, hpi, hqi, eventually_log_neg] with ℓ h1 h2 h3 hlog
  have h := log_absMoment_interp_le h1 hp hq hθ0 hθ1 h2 h3
  have h' : θ * (Real.log (structureFunction μ X p ℓ) / Real.log ℓ) +
      (1 - θ) * (Real.log (structureFunction μ X q ℓ) / Real.log ℓ) =
      (θ * Real.log (absMoment μ (X ℓ) p) + (1 - θ) * Real.log (absMoment μ (X ℓ) q)) /
        Real.log ℓ := by
    simp only [structureFunction]
    ring
  rw [h']
  exact div_le_div_of_nonpos_of_le hlog.le h

/-- For a bounded random variable the moments of order `q ≥ p` are controlled by the moment of
order `p`: `S_q ≤ M ^ (q - p) * S_p`. -/
theorem absMoment_le_of_bounded [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    {M p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hbdd : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    absMoment μ X q ≤ M ^ (q - p) * absMoment μ X p := by
  have hq : 0 ≤ q := hp.trans hpq
  have hint : ∀ {s : ℝ}, 0 ≤ s → Integrable (fun ω => |X ω| ^ s) μ := fun {s} hs => by
    refine Integrable.of_bound (aestronglyMeasurable_abs_rpow hX s) (M ^ s) ?_
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hω hs
  rw [absMoment, absMoment, ← integral_const_mul]
  refine integral_mono_ae (hint hq) ((hint hp).const_mul _) ?_
  filter_upwards [hbdd] with ω hω
  have hsplit : |X ω| ^ q = |X ω| ^ (q - p) * |X ω| ^ p := by
    rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hpq) hp, sub_add_cancel]
  change |X ω| ^ q ≤ M ^ (q - p) * |X ω| ^ p
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) hω (sub_nonneg.mpr hpq)) (Real.rpow_nonneg (abs_nonneg _) _)

/-- A bounded measurable random variable has integrable absolute powers. -/
theorem integrable_abs_rpow_of_bounded [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {M s : ℝ} (hs : 0 ≤ s) (hbdd : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    Integrable (fun ω => |X ω| ^ s) μ := by
  refine Integrable.of_bound (aestronglyMeasurable_abs_rpow hX s) (M ^ s) ?_
  filter_upwards [hbdd] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) hω hs

/-- **Monotonicity of the exponents for bounded velocities** (Frisch's argument).  If the
increments are uniformly bounded, then `p ≤ q` implies `ζ_p ≤ ζ_q`. -/
theorem scalingExponent_mono_of_bounded [IsProbabilityMeasure μ] {X : ℝ → Ω → ℝ} {M : ℝ}
    {p q ζp ζq : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hX : ∀ᶠ ℓ in 𝓝[>] 0, AEStronglyMeasurable (X ℓ) μ)
    (hbdd : ∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂μ, |X ℓ ω| ≤ M)
    (hζp : HasScalingExponent (structureFunction μ X p) ζp)
    (hζq : HasScalingExponent (structureFunction μ X q) ζq) : ζp ≤ ζq := by
  set M' : ℝ := max M 1 with hM'
  have hM1 : 1 ≤ M' := le_max_right _ _
  have hlogM : 0 ≤ (q - p) * Real.log M' :=
    mul_nonneg (sub_nonneg.mpr hpq) (Real.log_nonneg hM1)
  have hlim : Tendsto (fun ℓ => Real.log (structureFunction μ X p ℓ) / Real.log ℓ +
      (q - p) * Real.log M' / Real.log ℓ) (𝓝[>] 0) (𝓝 ζp) := by
    simpa using hζp.add (tendsto_const_div_log ((q - p) * Real.log M'))
  refine le_of_tendsto_of_tendsto hlim hζq ?_
  filter_upwards [hX, hbdd, eventually_log_neg] with ℓ h1 h2 hlog
  have h2' : ∀ᵐ ω ∂μ, |X ℓ ω| ≤ M' := h2.mono fun ω hω => hω.trans (le_max_left _ _)
  by_cases hdeg : X ℓ =ᵐ[μ] 0
  · simp only [structureFunction, log_absMoment_of_ae_zero hdeg, zero_div, zero_add]
    exact div_nonpos_of_nonneg_of_nonpos hlogM hlog.le
  have hq : 0 ≤ q := hp.trans hpq
  have hSp : 0 < absMoment μ (X ℓ) p :=
    absMoment_pos hdeg (integrable_abs_rpow_of_bounded h1 hp h2')
  have hSq : 0 < absMoment μ (X ℓ) q :=
    absMoment_pos hdeg (integrable_abs_rpow_of_bounded h1 hq h2')
  have hle := Real.log_le_log hSq (absMoment_le_of_bounded h1 hp hpq h2')
  rw [Real.log_mul (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hM1) _).ne' hSp.ne',
    Real.log_rpow (lt_of_lt_of_le one_pos hM1)] at hle
  rw [← add_div]
  refine div_le_div_of_nonpos_of_le hlog.le ?_
  simp only [structureFunction]
  linarith

/-- **A strict exponent gap forces the normalised moment to blow up.**  If `ζ_q < (q / p) ζ_p`,
then the hyperflatness `S_q / S_p ^ (q / p)` tends to `+∞` as `ℓ → 0⁺`.  (The statement has its
intended meaning for `0 < p < q`.  An exponent function can be anomalous without such a gap at a
given pair of orders: `ζ p = min (p / 3) 2` has `ζ 4 = 2 ζ 2`.) -/
theorem hyperflatness_tendsto_atTop {X : ℝ → Ω → ℝ} {p q ζp ζq : ℝ}
    (hζp : HasScalingExponent (structureFunction μ X p) ζp)
    (hζq : HasScalingExponent (structureFunction μ X q) ζq)
    (hpos_p : ∀ᶠ ℓ in 𝓝[>] 0, 0 < structureFunction μ X p ℓ)
    (hpos_q : ∀ᶠ ℓ in 𝓝[>] 0, 0 < structureFunction μ X q ℓ)
    (hanom : ζq < q / p * ζp) :
    Tendsto (fun ℓ => structureFunction μ X q ℓ / structureFunction μ X p ℓ ^ (q / p))
      (𝓝[>] 0) atTop := by
  have hpow := hζp.rpow_const (q / p) hpos_p
  have hpow0 : ∀ᶠ ℓ in 𝓝[>] 0, structureFunction μ X p ℓ ^ (q / p) ≠ 0 :=
    hpos_p.mono fun ℓ h => (Real.rpow_pos_of_pos h _).ne'
  have hdiv := hζq.div hpow (hpos_q.mono fun ℓ h => h.ne') hpow0
  refine hdiv.tendsto_atTop_of_neg (by linarith) ?_
  filter_upwards [hpos_p, hpos_q] with ℓ h1 h2
  exact div_nonneg h2.le (Real.rpow_nonneg h1.le _)

/-- **Intermittency in Frisch's sense.**  If `ζ_4 < 2 ζ_2`, the flatness `S_4 / S_2 ^ 2` of the
velocity increments is unbounded at small scales. -/
theorem flatness_tendsto_atTop {X : ℝ → Ω → ℝ} {ζ₂ ζ₄ : ℝ}
    (h2 : HasScalingExponent (structureFunction μ X 2) ζ₂)
    (h4 : HasScalingExponent (structureFunction μ X 4) ζ₄)
    (hpos2 : ∀ᶠ ℓ in 𝓝[>] 0, 0 < structureFunction μ X 2 ℓ)
    (hpos4 : ∀ᶠ ℓ in 𝓝[>] 0, 0 < structureFunction μ X 4 ℓ)
    (hanom : ζ₄ < 2 * ζ₂) :
    Tendsto (fun ℓ => structureFunction μ X 4 ℓ / structureFunction μ X 2 ℓ ^ 2)
      (𝓝[>] 0) atTop := by
  have h := hyperflatness_tendsto_atTop h2 h4 hpos2 hpos4 (by norm_num; linarith)
  refine h.congr fun ℓ => ?_
  rw [show (4 : ℝ) / 2 = 2 by norm_num, Real.rpow_two]

/-- The order-zero structure function of a probability measure is `1`, so its exponent is `0`. -/
theorem structureFunction_zero_hasScalingExponent [IsProbabilityMeasure μ] (X : ℝ → Ω → ℝ) :
    HasScalingExponent (structureFunction μ X 0) 0 := by
  simp [HasScalingExponent, structureFunction]

/-- Any scaling exponent of the order-zero structure function vanishes: `ζ_0 = 0`. -/
theorem scalingExponent_zero [IsProbabilityMeasure μ] {X : ℝ → Ω → ℝ} {ζ₀ : ℝ}
    (h : HasScalingExponent (structureFunction μ X 0) ζ₀) : ζ₀ = 0 :=
  h.unique (structureFunction_zero_hasScalingExponent X)

/-! ### Signed third moment versus absolute structure functions

Kolmogorov's 4/5 law concerns the *signed* third moment `E X³` of the longitudinal increment.
The structure functions studied here are *absolute* moments.  The two are linked by the trivial
but crucial inequality `|E X³| ≤ E|X|³`: a signed flux law gives a *lower* bound on the absolute
third-order structure function (hence `ζ_3 ≤ 1`), and via Lyapunov's inequality a lower bound on
all higher orders. -/

/-- The signed third moment is dominated by the absolute third moment. -/
theorem abs_integral_cube_le_absMoment (X : Ω → ℝ) : |∫ ω, X ω ^ 3 ∂μ| ≤ absMoment μ X 3 := by
  have h := norm_integral_le_integral_norm (μ := μ) (fun ω => X ω ^ 3)
  have h' : ∀ ω, ‖X ω ^ 3‖ = |X ω| ^ (3 : ℝ) := fun ω => by
    rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast]
    norm_num
  simp only [h'] at h
  simpa [absMoment] using h

/-- **Cauchy–Schwarz between the orders 2, 3, 4**: `(E|X|³)² ≤ E X² · E X⁴`. -/
theorem absMoment_three_sq_le {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (h2 : Integrable (fun ω => |X ω| ^ (2 : ℝ)) μ) (h4 : Integrable (fun ω => |X ω| ^ (4 : ℝ)) μ) :
    absMoment μ X 3 ^ 2 ≤ absMoment μ X 2 * absMoment μ X 4 := by
  have h := absMoment_interp_le hX (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) h2 h4
  rw [show (1 / 2 : ℝ) * 2 + (1 - 1 / 2) * 4 = 3 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have e : ∀ {x : ℝ}, 0 ≤ x → (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun {x} hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  calc absMoment μ X 3 ^ 2
      ≤ (absMoment μ X 2 ^ (1 / 2 : ℝ) * absMoment μ X 4 ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (absMoment_nonneg X 3) h 2
    _ = absMoment μ X 2 * absMoment μ X 4 := by
        rw [mul_pow, e (absMoment_nonneg X 2), e (absMoment_nonneg X 4)]

/-- **The flux bounds the flatness from below**: `(E X³)² ≤ E X² · E X⁴`, so that
`E X⁴ / (E X²)² ≥ (E X³)² / (E X²)³` whenever `E X² > 0`. -/
theorem sq_integral_cube_le {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (h2 : Integrable (fun ω => |X ω| ^ (2 : ℝ)) μ) (h4 : Integrable (fun ω => |X ω| ^ (4 : ℝ)) μ) :
    (∫ ω, X ω ^ 3 ∂μ) ^ 2 ≤ absMoment μ X 2 * absMoment μ X 4 := by
  refine le_trans ?_ (absMoment_three_sq_le hX h2 h4)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_integral_cube_le_absMoment X) 2

/-- Lyapunov between the orders `3` and `p ≥ 3` on a probability space:
`(E|X|³) ^ (p/3) ≤ E|X|^p`. -/
theorem absMoment_three_rpow_le [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {p : ℝ} (hp : 3 ≤ p)
    (hint : Integrable (fun ω => |X ω| ^ p) μ) :
    absMoment μ X 3 ^ (p / 3) ≤ absMoment μ X p := by
  have hp0 : 0 < p := by linarith
  have hθ0 : 0 ≤ 1 - 3 / p := by
    rw [sub_nonneg, div_le_one hp0]
    exact hp
  have hθ1 : 1 - 3 / p ≤ 1 := by
    have : 0 ≤ 3 / p := by positivity
    linarith
  have hL := absMoment_interp_le hX le_rfl hp0.le hθ0 hθ1 (by simp) hint
  have hr : (1 - 3 / p) * 0 + (1 - (1 - 3 / p)) * p = 3 := by
    field_simp
    ring
  rw [hr, absMoment_zero, Real.one_rpow, one_mul, sub_sub_cancel] at hL
  have h5 := Real.rpow_le_rpow (absMoment_nonneg X 3) hL (by positivity : (0 : ℝ) ≤ p / 3)
  rwa [← Real.rpow_mul (absMoment_nonneg X p), show 3 / p * (p / 3) = 1 by field_simp,
    Real.rpow_one] at h5

/-- **A flux law bounds all high-order moments from below.**  If the signed third moment
satisfies `c ≤ |E X³|` (with `c ≥ 0`), then `c ^ (p/3) ≤ E|X|^p` for every `p ≥ 3`. -/
theorem absMoment_ge_of_flux [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {c p : ℝ} (hc : 0 ≤ c) (hp : 3 ≤ p)
    (hint : Integrable (fun ω => |X ω| ^ p) μ) (hflux : c ≤ |∫ ω, X ω ^ 3 ∂μ|) :
    c ^ (p / 3) ≤ absMoment μ X p :=
  (Real.rpow_le_rpow hc (hflux.trans (abs_integral_cube_le_absMoment X))
    (by linarith [div_nonneg (show (0 : ℝ) ≤ p by linarith) (show (0 : ℝ) ≤ 3 by norm_num)])).trans
    (absMoment_three_rpow_le hX hp hint)

/-- **Kolmogorov's 4/5 law bounds all high-order moments from below.**  If a random variable
`X` (the longitudinal increment at scale `ℓ`) satisfies the signed identity
`E X³ = -(4/5) ε ℓ` with `ε, ℓ > 0`, then `E|X|^p ≥ ((4/5) ε ℓ) ^ (p/3)` for every finite moment
of order `p ≥ 3`.  This is a rigorous lower bound with the K41 power of `ℓ`; K41 itself predicts
an exponent, with order-dependent prefactors. -/
theorem absMoment_ge_of_fourFifths [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {ε ℓ p : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) (hp : 3 ≤ p)
    (hint : Integrable (fun ω => |X ω| ^ p) μ)
    (h45 : ∫ ω, X ω ^ 3 ∂μ = -(4 / 5) * ε * ℓ) :
    ((4 / 5) * ε * ℓ) ^ (p / 3) ≤ absMoment μ X p := by
  have hpos : 0 < (4 / 5) * ε * ℓ := by positivity
  refine absMoment_ge_of_flux hX hpos.le hp hint ?_
  rw [h45, show -(4 / 5) * ε * ℓ = -((4 / 5) * ε * ℓ) by ring, abs_neg, abs_of_pos hpos]

/-- **A flux law and bounded velocities bound the low-order moments from below.**  If
`c ≤ |E X³|` and `|X| ≤ M`, then for `0 ≤ p ≤ 3`, `c ≤ M ^ (3 - p) * E|X|^p`:
no structure function of order at most `3` can decay faster than the flux. -/
theorem absMoment_ge_of_flux_of_bounded [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {c p M : ℝ} (hp0 : 0 ≤ p) (hp3 : p ≤ 3)
    (hbdd : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hflux : c ≤ |∫ ω, X ω ^ 3 ∂μ|) :
    c ≤ M ^ (3 - p) * absMoment μ X p :=
  (hflux.trans (abs_integral_cube_le_absMoment X)).trans
    (absMoment_le_of_bounded hX hp0 hp3 hbdd)

/-- The 4/5-law version of `absMoment_ge_of_flux_of_bounded`: if `E X³ = -(4/5) ε ℓ` and
`|X| ≤ M`, then `(4/5) ε ℓ ≤ M ^ (3 - p) * E|X|^p` for `0 ≤ p ≤ 3`.  (The statement has content
when `ε ℓ > 0`; no sign condition is needed for its proof.) -/
theorem absMoment_ge_of_fourFifths_of_bounded [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {ε ℓ p M : ℝ} (hp0 : 0 ≤ p) (hp3 : p ≤ 3)
    (hbdd : ∀ᵐ ω ∂μ, |X ω| ≤ M) (h45 : ∫ ω, X ω ^ 3 ∂μ = -(4 / 5) * ε * ℓ) :
    (4 / 5) * ε * ℓ ≤ M ^ (3 - p) * absMoment μ X p := by
  refine absMoment_ge_of_flux_of_bounded hX hp0 hp3 hbdd ?_
  rw [h45, show -(4 / 5) * ε * ℓ = -((4 / 5) * ε * ℓ) by ring, abs_neg]
  exact le_abs_self _

/-! ### The unit cell as a probability space -/

/-- The uniform probability measure on the unit cell `(0, 1]` (space average). -/
noncomputable def unitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitMeasure := ⟨by simp [unitMeasure]⟩

/-- Integrals over the unit cell are interval integrals. -/
theorem integral_unitMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂unitMeasure = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  rfl

/-- A bounded measurable function is interval integrable. -/
theorem intervalIntegrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := C)) hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hC x)

/-! ### Increments of a function on the line, averaged over the unit cell -/

/-- The spatial increment field `δ_ℓ u (x) = u (x + ℓ) - u x`. -/
def increment (u : ℝ → ℝ) (ℓ x : ℝ) : ℝ := u (x + ℓ) - u x

/-- Structure functions for the space average are interval integrals over the unit cell. -/
theorem structureFunction_unit (u : ℝ → ℝ) (p ℓ : ℝ) :
    structureFunction unitMeasure (increment u) p ℓ =
      ∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| ^ p := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem measurable_increment {u : ℝ → ℝ} (hu : Measurable u) (ℓ : ℝ) :
    Measurable (increment u ℓ) :=
  (hu.comp (measurable_id.add_const ℓ)).sub hu

theorem abs_increment_le {u : ℝ → ℝ} {U : ℝ} (hU : ∀ x, |u x| ≤ U) (ℓ x : ℝ) :
    |increment u ℓ x| ≤ 2 * U := by
  have h1 := abs_le.mp (hU (x + ℓ))
  have h2 := abs_le.mp (hU x)
  rw [increment, abs_le]
  constructor <;> linarith

/-- **Lyapunov's inequality between two orders** on a probability space: for `0 < q ≤ p`,
`(E|X|^q) ^ (p/q) ≤ E|X|^p`. -/
theorem absMoment_rpow_le [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hint : Integrable (fun ω => |X ω| ^ p) μ) :
    absMoment μ X q ^ (p / q) ≤ absMoment μ X p := by
  have hp0 : 0 < p := hq.trans_le hqp
  have hθ0 : 0 ≤ 1 - q / p := by
    rw [sub_nonneg, div_le_one hp0]
    exact hqp
  have hθ1 : 1 - q / p ≤ 1 := by
    have : 0 ≤ q / p := by positivity
    linarith
  have hL := absMoment_interp_le hX le_rfl hp0.le hθ0 hθ1 (by simp) hint
  have hr : (1 - q / p) * 0 + (1 - (1 - q / p)) * p = q := by
    field_simp
    ring
  rw [hr, absMoment_zero, Real.one_rpow, one_mul, sub_sub_cancel] at hL
  have h5 := Real.rpow_le_rpow (absMoment_nonneg X q) hL (by positivity : (0 : ℝ) ≤ p / q)
  rwa [← Real.rpow_mul (absMoment_nonneg X p), show q / p * (p / q) = 1 by field_simp,
    Real.rpow_one] at h5

end Intermittency
