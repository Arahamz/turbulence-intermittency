/-
Intermittency/Supplement.lean

Worked examples, model properties and remarks that accompany the main theorems of the
manuscript.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Realization
public import Intermittency.Models
public import Intermittency.Exponents
public import Intermittency.Universal
public import Intermittency.Concentration
public import Intermittency.Cascade
public import Intermittency.Regularity
public import Intermittency.Burgers.Sawtooth
public import Intermittency.OneScale

/-!
# Supplementary examples and remarks

This file proves the smaller statements of the manuscript that accompany the main theorems.

* **Remark 2.9.**  If `ζ_2 = 18/25` for a flux-admissible `ζ`, then `ζ_4 ≤ 32/25`,
  `ζ_6 ≤ 46/25` and `ζ_12 ≤ 88/25`.  The piecewise-affine functions `zetaSix v` show that every
  value `v ∈ [1, 46/25]` is a sixth-order exponent of a bounded family with a flux law, and the
  set of such values is exactly `[1, 46/25]` (`sixthOrder_exponents_eq`).
* **Saturation approached but not attained.**  `saturationExample p = (1 - e^(-p))/(1 - e^(-3))`
  is admissible, strictly increasing and strictly concave, and tends to `1/(1 - e^(-3))` without
  reaching it.
* **Absolute and signed third moments.**  For `ζ_3 < 1` the realised family has
  `E X_ℓ³ = -c ℓ` while `S_3(ℓ) / (c ℓ) → ∞`.
* **Flatness of three families.**  The Kolmogorov family has flatness `3/2` at every scale, the
  family with `ζ_p = min p 1` has flatness `(4ℓ - ℓ⁴)/(2 (2ℓ - ℓ²)²) ~ 1/(2ℓ)`, and the
  She–Leveque family has flatness tending to infinity.
* **The β-model.**  For `2 ≤ D ≤ 3` its exponents are admissible and realised; for `D < 2` they
  decrease.  The concentration bound of Proposition 4.2 equals the β-model exponents with
  `D = 3 - κ` and is attained; `κ ≤ 1` for bounded fields.
* **The log-normal model.**  `k62 μ` increases up to `3/2 + 3/μ`, decreases after it, and is
  negative exactly beyond `3 + 6/μ`; the log-normal cascade has diverging structure functions
  there.
* **She–Leveque.**  The exponents are strictly concave and `ζ_6 = 16/9`.
* **Discrete cascades.**  Exact structure functions, exact power laws on the scales `λ^(-n)`,
  log-periodic compensated structure functions, and the third-order bounds `ℓ ≤ S_3 < λ ℓ`.
* **Regular profiles.**  Hölder profiles of exponent `α > 1/3` have `S_3(ℓ)/ℓ → 0`.
* **The sawtooth.**  `S_1/ℓ → 2` and `S_p/ℓ → 1` for `p > 1`; at each scale `p ↦ S_p(ℓ)` is
  analytic, while `p ↦ min p 1` is not differentiable at `1`.
* **Burgers exponents.**  Bounds and shape of `min p (1 + p/3)`, two-sided power-law bounds for
  finite multifractals, the exclusion of a logarithmic correction `ℓ^(3/2) |log ℓ|`, and the local
  slope of a log-corrected power law.
* **Exceedance probabilities with the optimal exponent.**  The Chebyshev bound of
  Proposition 4.1 optimised over the order `p`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Intermittency

/-! ### Affine pieces -/

/-- A function that is affine on `ℝ` is concave on every convex set. -/
private theorem concaveOn_of_eq_affine {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ} (a b : ℝ)
    (hf : ∀ p, f p = a * p + b) : ConcaveOn ℝ s f := by
  refine ⟨hs, fun x _ y _ α β _ _ hαβ => le_of_eq ?_⟩
  simp only [smul_eq_mul, hf]
  have hβ : β = 1 - α := by linarith
  subst hβ
  ring

/-- The amplitude `(c/2)^(1/3)` used in `exists_realization` gives the flux law
`E X_ℓ³ = -c ℓ` for `0 < ℓ < 1`. -/
theorem integral_realization_cube_amplitude {ζ : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) ζ)
    (hm : MonotoneOn ζ (Ici 0)) (h0 : ζ 0 = 0) (h3 : ζ 3 ≤ 1) {c : ℝ} (hcpos : 0 < c) {ℓ : ℝ}
    (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ∫ z, realization ζ ((c / 2) ^ (1 / 3 : ℝ)) ℓ z ^ 3 ∂squareMeasure = -(c * ℓ) := by
  have hc2 : 0 < c / 2 := by positivity
  have hA3 : ((c / 2) ^ (1 / 3 : ℝ)) ^ 3 = c / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc2.le]
    norm_num
  rw [integral_realization_cube hc hm h0 h3 _ hℓ0 hℓ1, hA3]
  ring

/-! ### Remark 2.9: the sixth-order exponent when `ζ_2 = 18/25` -/

/-- **Remark 2.9, upper bounds.**  If `ζ` is flux-admissible and `ζ_2 = 18/25`, then
`ζ_4 ≤ 32/25`, `ζ_6 ≤ 46/25` and `ζ_12 ≤ 88/25`. -/
theorem FluxAdmissible.bounds_of_two_eq {ζ : ℝ → ℝ} (h : FluxAdmissible ζ)
    (h2 : ζ 2 = 18 / 25) : ζ 4 ≤ 32 / 25 ∧ ζ 6 ≤ 46 / 25 ∧ ζ 12 ≤ 88 / 25 := by
  have h4 := h.le_k41_sub_of_two (p := 4) (by norm_num)
  have h6 := h.le_k41_sub_of_two (p := 6) (by norm_num)
  have h12 := h.le_k41_sub_of_two (p := 12) (by norm_num)
  rw [h2] at h4 h6 h12
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The exponent function of Remark 2.9 with prescribed sixth-order value `v`: the minimum of the
four affine functions `9p/25`, `(7p + 4)/25`, `1 + (v - 1)(p - 3)/3` and `v`. -/
noncomputable def zetaSix (v p : ℝ) : ℝ :=
  min (min (9 / 25 * p) (7 / 25 * p + 4 / 25)) (min (1 + (v - 1) / 3 * (p - 3)) v)

theorem zetaSix_concaveOn (v : ℝ) : ConcaveOn ℝ (Ici 0) (zetaSix v) := by
  have h1 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun p : ℝ => 9 / 25 * p) :=
    concaveOn_of_eq_affine (convex_Ici 0) (9 / 25) 0 fun p => by ring
  have h2 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun p : ℝ => 7 / 25 * p + 4 / 25) :=
    concaveOn_of_eq_affine (convex_Ici 0) (7 / 25) (4 / 25) fun p => by ring
  have h3 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun p : ℝ => 1 + (v - 1) / 3 * (p - 3)) :=
    concaveOn_of_eq_affine (convex_Ici 0) ((v - 1) / 3) (2 - v) fun p => by ring
  have h4 : ConcaveOn ℝ (Ici (0 : ℝ)) (fun _ : ℝ => v) :=
    concaveOn_of_eq_affine (convex_Ici 0) 0 v fun p => by ring
  exact (h1.inf h2).inf (h3.inf h4)

theorem zetaSix_monotone {v : ℝ} (hv : 1 ≤ v) : Monotone (zetaSix v) := by
  have h1 : Monotone (fun p : ℝ => 9 / 25 * p) := fun x y h => by
    show 9 / 25 * x ≤ 9 / 25 * y
    linarith
  have h2 : Monotone (fun p : ℝ => 7 / 25 * p + 4 / 25) := fun x y h => by
    show 7 / 25 * x + 4 / 25 ≤ 7 / 25 * y + 4 / 25
    linarith
  have h3 : Monotone (fun p : ℝ => 1 + (v - 1) / 3 * (p - 3)) := fun x y h => by
    show 1 + (v - 1) / 3 * (x - 3) ≤ 1 + (v - 1) / 3 * (y - 3)
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h 3) (show 0 ≤ (v - 1) / 3 by linarith)
    linarith
  exact (h1.min h2).min (h3.min monotone_const)

/-- **Remark 2.9, the exponent function `zetaSix v`.**  For `1 ≤ v ≤ 46/25` the function
`zetaSix v` is concave and nondecreasing on `[0, ∞)`, with `ζ_0 = 0`, `ζ_2 = 18/25`, `ζ_3 = 1`
and `ζ_6 = v`. -/
theorem zetaSix_spec {v : ℝ} (hv1 : 1 ≤ v) (hv2 : v ≤ 46 / 25) :
    ConcaveOn ℝ (Ici 0) (zetaSix v) ∧ MonotoneOn (zetaSix v) (Ici 0) ∧ zetaSix v 0 = 0 ∧
      zetaSix v 2 = 18 / 25 ∧ zetaSix v 3 = 1 ∧ zetaSix v 6 = v := by
  refine ⟨zetaSix_concaveOn v, (zetaSix_monotone hv1).monotoneOn _, ?_, ?_, ?_, ?_⟩ <;>
    simp only [zetaSix, min_def] <;> split_ifs <;> linarith

/-- **Remark 2.9, every value in `[1, 46/25]` is a sixth-order exponent.**  For every `c > 0`
and `1 ≤ v ≤ 46/25` there is a uniformly bounded, centred family on the unit square with
`E X_ℓ³ = -c ℓ` for `0 < ℓ < 1`, whose exponent function has `ζ_2 = 18/25`, `ζ_3 = 1` and
`ζ_6 = v`. -/
theorem exists_sixthOrder_exponent {c v : ℝ} (hc : 0 < c) (hv : v ∈ Icc (1 : ℝ) (46 / 25)) :
    ∃ (X : ℝ → ℝ × ℝ → ℝ) (M : ℝ) (ζ : ℝ → ℝ), HasExponents squareMeasure X ζ ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∀ ω, |X ℓ ω| ≤ M) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ∂squareMeasure = 0) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ^ 3 ∂squareMeasure = -(c * ℓ)) ∧
      ζ 2 = 18 / 25 ∧ ζ 3 = 1 ∧ ζ 6 = v := by
  obtain ⟨hcv, hmv, h0, h2, h3, h6⟩ := zetaSix_spec hv.1 hv.2
  obtain ⟨X, M, hX, -, hbdd, hmean, hflux⟩ := exists_realization hcv hmv h0 h3.le hc
  exact ⟨X, M, zetaSix v, hX, hbdd, hmean, hflux, h2, h3, h6⟩

/-- **Remark 2.9, every sixth-order exponent lies in `[1, 46/25]`.**  On any probability space,
a family with exponents `ζ` that is bounded at small scales and satisfies `|E X_ℓ³| ≥ c ℓ`,
`ζ_2 = 18/25` and `ζ_3 = 1` has `1 ≤ ζ_6 ≤ 46/25`. -/
theorem sixthOrder_exponent_mem {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → ℝ} {ζ : ℝ → ℝ} (hX : HasExponents μ X ζ) {M c : ℝ}
    (hc : 0 < c) (hbdd : ∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂μ, |X ℓ ω| ≤ M)
    (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ ω, X ℓ ω ^ 3 ∂μ|) (h2 : ζ 2 = 18 / 25)
    (h3 : ζ 3 = 1) : ζ 6 ∈ Icc (1 : ℝ) (46 / 25) := by
  have h36 := hX.monotoneOn_of_bounded hbdd (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 3))
    (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 6)) (by norm_num : (3 : ℝ) ≤ 6)
  exact ⟨by linarith, ((hX.fluxAdmissible_of_flux hc hflux).bounds_of_two_eq h2).2.1⟩

/-- **Remark 2.9, the set of sixth-order exponents.**  For every `c > 0`, the values `ζ_6` of the
exponent functions of uniformly bounded, centred families on the unit square with
`E X_ℓ³ = -c ℓ`, `ζ_2 = 18/25` and `ζ_3 = 1` form exactly the interval `[1, 46/25]`. -/
theorem sixthOrder_exponents_eq {c : ℝ} (hc : 0 < c) :
    {v : ℝ | ∃ (X : ℝ → ℝ × ℝ → ℝ) (M : ℝ) (ζ : ℝ → ℝ), HasExponents squareMeasure X ζ ∧
      (∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂squareMeasure, |X ℓ ω| ≤ M) ∧
      (∀ᶠ ℓ in 𝓝[>] 0, ∫ ω, X ℓ ω ∂squareMeasure = 0) ∧
      (∀ᶠ ℓ in 𝓝[>] 0, ∫ ω, X ℓ ω ^ 3 ∂squareMeasure = -(c * ℓ)) ∧
      ζ 2 = 18 / 25 ∧ ζ 3 = 1 ∧ ζ 6 = v} = Icc 1 (46 / 25) := by
  ext v
  constructor
  · rintro ⟨X, M, ζ, hX, hbdd, -, hflux, h2, h3, rfl⟩
    refine sixthOrder_exponent_mem hX hc hbdd ?_ h2 h3
    filter_upwards [hflux, eventually_small] with ℓ hℓ hs
    rw [hℓ, abs_neg, abs_of_pos (mul_pos hc hs.1)]
  · intro hv
    obtain ⟨X, M, ζ, hX, hbdd, hmean, hflux, h2, h3, h6⟩ := exists_sixthOrder_exponent hc hv
    refine ⟨X, M, ζ, hX, ?_, ?_, ?_, h2, h3, h6⟩
    · filter_upwards [eventually_small] with ℓ hs
      exact ae_of_all _ (hbdd ℓ hs.1 hs.2)
    · filter_upwards [eventually_small] with ℓ hs
      exact hmean ℓ hs.1 hs.2
    · filter_upwards [eventually_small] with ℓ hs
      exact hflux ℓ hs.1 hs.2

/-! ### Saturation approached but not attained -/

/-- An admissible exponent function that increases to the saturation value
`1 / (1 - e^(-3))` without reaching it. -/
noncomputable def saturationExample (p : ℝ) : ℝ := (1 - Real.exp (-p)) / (1 - Real.exp (-3))

theorem saturationExample_denom_pos : 0 < 1 - Real.exp (-3) := by
  have h : Real.exp (-3) < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
  rw [Real.exp_zero] at h
  linarith

theorem saturationExample_strictMono : StrictMono saturationExample := fun x y hxy => by
  have h : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.2 (by linarith)
  simp only [saturationExample]
  rw [div_lt_div_iff_of_pos_right saturationExample_denom_pos]
  linarith

theorem saturationExample_strictConcaveOn : StrictConcaveOn ℝ (Ici 0) saturationExample := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have h := strictConvexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) (neg_injective.ne hxy) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have e1 : a * saturationExample x + (1 - a) * saturationExample y =
      (1 - (a * Real.exp (-x) + (1 - a) * Real.exp (-y))) / (1 - Real.exp (-3)) := by
    simp only [saturationExample]
    ring
  have e2 : saturationExample (a * x + (1 - a) * y) =
      (1 - Real.exp (a * -x + (1 - a) * -y)) / (1 - Real.exp (-3)) := by
    rw [saturationExample, show -(a * x + (1 - a) * y) = a * -x + (1 - a) * -y by ring]
  rw [e1, e2, div_lt_div_iff_of_pos_right saturationExample_denom_pos]
  linarith

theorem saturationExample_tendsto :
    Tendsto saturationExample atTop (𝓝 (1 / (1 - Real.exp (-3)))) := by
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
    Real.tendsto_exp_neg_atTop_nhds_zero).div_const (1 - Real.exp (-3))
  rw [sub_zero] at h
  exact h

theorem saturationExample_lt (p : ℝ) : saturationExample p < 1 / (1 - Real.exp (-3)) := by
  rw [saturationExample, div_lt_div_iff_of_pos_right saturationExample_denom_pos]
  linarith [Real.exp_pos (-p)]

theorem saturationExample_admissible : Admissible saturationExample where
  concave := saturationExample_strictConcaveOn.concaveOn
  zero := by simp [saturationExample]
  three := div_self saturationExample_denom_pos.ne'

/-- **Saturation is approached but not attained.**  The function
`p ↦ (1 - e^(-p)) / (1 - e^(-3))` is admissible, strictly increasing and strictly concave on
`[0, ∞)`, tends to `1 / (1 - e^(-3))` as `p → ∞`, and stays strictly below this value. -/
theorem saturationExample_spec :
    Admissible saturationExample ∧ StrictMonoOn saturationExample (Ici 0) ∧
      StrictConcaveOn ℝ (Ici 0) saturationExample ∧
      Tendsto saturationExample atTop (𝓝 (1 / (1 - Real.exp (-3)))) ∧
      ∀ p, saturationExample p < 1 / (1 - Real.exp (-3)) :=
  ⟨saturationExample_admissible, saturationExample_strictMono.strictMonoOn _,
    saturationExample_strictConcaveOn, saturationExample_tendsto, saturationExample_lt⟩

/-- **The saturating example is realised.**  For every `c > 0` a uniformly bounded, centred
family on the unit square with `E X_ℓ³ = -c ℓ` has the exponents `saturationExample`. -/
theorem exists_realization_saturationExample {c : ℝ} (hc : 0 < c) :
    ∃ (X : ℝ → ℝ × ℝ → ℝ) (M : ℝ), HasExponents squareMeasure X saturationExample ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∀ ω, |X ℓ ω| ≤ M) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ∂squareMeasure = 0) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ^ 3 ∂squareMeasure = -(c * ℓ)) := by
  obtain ⟨X, M, hX, -, hbdd, hmean, hflux⟩ :=
    exists_realization saturationExample_admissible.concave
      (saturationExample_strictMono.monotone.monotoneOn _) saturationExample_admissible.zero
      saturationExample_admissible.three.le hc
  exact ⟨X, M, hX, hbdd, hmean, hflux⟩

/-! ### The absolute third moment can be much larger than the signed one -/

/-- **The absolute third moment dominates the signed one.**  For a concave nondecreasing `ζ`
with `ζ_0 = 0` and `ζ_3 < 1`, the realised family with amplitude `(c/2)^(1/3)` satisfies the
exact signed law `E X_ℓ³ = -c ℓ`, while `S_3(ℓ) / (c ℓ) → ∞` as `ℓ → 0`. -/
theorem tendsto_absThird_div_flux {ζ : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) ζ)
    (hm : MonotoneOn ζ (Ici 0)) (h0 : ζ 0 = 0) (h3 : ζ 3 < 1) {c : ℝ} (hcpos : 0 < c) :
    (∀ ℓ, 0 < ℓ → ℓ < 1 →
      ∫ z, realization ζ ((c / 2) ^ (1 / 3 : ℝ)) ℓ z ^ 3 ∂squareMeasure = -(c * ℓ)) ∧
    Tendsto (fun ℓ => structureFunction squareMeasure (realization ζ ((c / 2) ^ (1 / 3 : ℝ))) 3 ℓ /
      (c * ℓ)) (𝓝[>] 0) atTop := by
  refine ⟨fun ℓ h1 h2 => integral_realization_cube_amplitude hc hm h0 h3.le hcpos h1 h2, ?_⟩
  have hA : 0 < (c / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hS := realization_hasScalingExponent hc hm h0 hA (p := 3) (by norm_num)
  have hL : HasScalingExponent (fun ℓ : ℝ => c * ℓ) 1 :=
    hasScalingExponent_of_bounds (C := c) hcpos (Eventually.of_forall fun ℓ => by
      rw [Real.rpow_one]
      exact ⟨le_rfl, le_rfl⟩)
  have hSpos : ∀ᶠ ℓ in 𝓝[>] 0,
      0 < structureFunction squareMeasure (realization ζ ((c / 2) ^ (1 / 3 : ℝ))) 3 ℓ := by
    filter_upwards [eventually_small] with ℓ hs
    rw [structureFunction_realization hA.le hs.1.le]
    have hM := (profileMoment_bounds hc hm h0 (by norm_num : (0 : ℝ) < 3) hs.1 hs.2).1
    have h1 : 0 < ℓ ^ ζ 3 := Real.rpow_pos_of_pos hs.1 _
    have h2 : 0 < ((c / 2) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := Real.rpow_pos_of_pos hA _
    exact mul_pos (mul_pos h2 (h1.trans_le hM)) (by positivity)
  have hdiv := hS.div hL (hSpos.mono fun ℓ h => h.ne')
    (eventually_small.mono fun ℓ hs => (mul_pos hcpos hs.1).ne')
  refine hdiv.tendsto_atTop_of_neg (by linarith) ?_
  filter_upwards [hSpos, eventually_small] with ℓ h1 hs
  exact div_nonneg h1.le (mul_pos hcpos hs.1).le

/-! ### Flatness of three realised families -/

/-- **Flatness of the Kolmogorov family**: `S_4 / S_2² = 3/2` at every scale `0 < ℓ < 1`. -/
theorem flatness_realization_k41 {A ℓ : ℝ} (hA : 0 < A) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    structureFunction squareMeasure (realization k41 A) 4 ℓ /
      structureFunction squareMeasure (realization k41 A) 2 ℓ ^ 2 = 3 / 2 := by
  rw [structureFunction_realization hA.le hℓ0.le, structureFunction_realization hA.le hℓ0.le,
    profileMoment_k41 hℓ0 hℓ1, profileMoment_k41 hℓ0 hℓ1]
  have e1 : ℓ ^ ((4 : ℝ) / 3) = (ℓ ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le]
    norm_num
  have e2 : A ^ (4 : ℝ) = (A ^ (2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    norm_num
  have e3 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  have e4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  have hl : ℓ ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hℓ0 _).ne'
  have hA2 : A ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  rw [e1, e2, e3, e4]
  field_simp
  ring

/-- `ζ_p = min p 1` is concave on `[0, ∞)`. -/
theorem minOne_concaveOn : ConcaveOn ℝ (Ici 0) (fun p : ℝ => min p 1) :=
  (concaveOn_of_eq_affine (f := fun p : ℝ => p) (convex_Ici 0) 1 0 fun p => by ring).inf
    (concaveOn_of_eq_affine (f := fun _ : ℝ => (1 : ℝ)) (convex_Ici 0) 0 1 fun p => by ring)

theorem minOne_monotone : Monotone (fun p : ℝ => min p 1) := monotone_id.min monotone_const

theorem mem_dominatingSlopes_minOne {τ : ℝ} (hτ : 0 ≤ τ) :
    max (1 - τ) 0 ∈ dominatingSlopes (fun p : ℝ => min p 1) τ := by
  refine ⟨le_max_right _ _, fun p hp => ?_⟩
  show min p 1 ≤ τ + p * max (1 - τ) 0
  have hm1 : 1 - τ ≤ max (1 - τ) 0 := le_max_left _ _
  have hm0 : 0 ≤ max (1 - τ) 0 := le_max_right _ _
  rcases le_total p 1 with hp1 | hp1
  · rw [min_eq_left hp1]
    have h1 := mul_le_mul_of_nonneg_left hm1 hp
    have h2 : 0 ≤ τ * (1 - p) := mul_nonneg hτ (by linarith)
    linarith
  · rw [min_eq_right hp1]
    have h1 := mul_le_mul_of_nonneg_right hp1 hm0
    linarith

/-- For `ζ_p = min p 1` the least dominating slope at the intercept `τ ≥ 0` is
`max (1 - τ) 0`. -/
theorem sInf_dominatingSlopes_minOne {τ : ℝ} (hτ : 0 ≤ τ) :
    sInf (dominatingSlopes (fun p : ℝ => min p 1) τ) = max (1 - τ) 0 :=
  IsLeast.csInf_eq ⟨mem_dominatingSlopes_minOne hτ, fun h hh => by
    have h1 := hh.2 1 zero_le_one
    simp only [min_self, one_mul] at h1
    exact max_le (by linarith) hh.1⟩

/-- The profile of the family with `ζ_p = min p 1` is `min 1 (ℓ / u)` on `(0, 1]`. -/
theorem profile_minOne {ℓ u : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    profile (fun p : ℝ => min p 1) ℓ u = min 1 (ℓ / u) := by
  have hlogℓ : Real.log ℓ < 0 := Real.log_neg hℓ0 hℓ1
  have hτ : 0 ≤ Real.log u / Real.log ℓ :=
    div_nonneg_of_nonpos (Real.log_nonpos hu0.le hu1) hlogℓ.le
  rw [profile, amplitude_of_nonempty ⟨_, mem_dominatingSlopes_minOne hτ⟩,
    sInf_dominatingSlopes_minOne hτ]
  rcases le_total u ℓ with h | h
  · have hτ1 : 1 ≤ Real.log u / Real.log ℓ := by
      rw [le_div_iff_of_neg hlogℓ, one_mul]
      exact Real.log_le_log hu0 h
    have h1 : 1 ≤ ℓ / u := by
      rw [le_div_iff₀ hu0, one_mul]
      exact h
    rw [max_eq_right (by linarith), Real.rpow_zero, min_eq_left h1]
  · have hτ1 : Real.log u / Real.log ℓ ≤ 1 := by
      rw [div_le_iff_of_neg hlogℓ, one_mul]
      exact Real.log_le_log hℓ0 h
    have h1 : ℓ / u ≤ 1 := by
      rw [div_le_iff₀ hu0, one_mul]
      exact h
    rw [max_eq_left (by linarith), Real.rpow_sub hℓ0, Real.rpow_one,
      Real.log_div_log, Real.rpow_logb hℓ0 hℓ1.ne hu0, min_eq_right h1]

/-- The profile of the family with `ζ_p = min p 1` equals `1` below the scale `ℓ`. -/
theorem integral_profile_minOne_low {ℓ p : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ∫ u in (0 : ℝ)..ℓ, profile (fun p : ℝ => min p 1) ℓ u ^ p = ℓ := by
  have h : EqOn (fun u => profile (fun p : ℝ => min p 1) ℓ u ^ p) (fun _ => (1 : ℝ))
      (uIoo 0 ℓ) := by
    intro u hu
    rw [uIoo_of_le hℓ0.le] at hu
    have h1 : 1 ≤ ℓ / u := by
      rw [le_div_iff₀ hu.1, one_mul]
      exact hu.2.le
    show profile (fun p : ℝ => min p 1) ℓ u ^ p = 1
    rw [profile_minOne hℓ0 hℓ1 hu.1 (hu.2.le.trans hℓ1.le), min_eq_left h1, Real.one_rpow]
  rw [intervalIntegral.integral_congr_uIoo h, intervalIntegral.integral_const]
  simp

/-- **Profile moments of the family with `ζ_p = min p 1`**: for `p > 0`, `p ≠ 1`,
`M_p(ℓ) = (p ℓ - ℓ^p) / (p - 1)`. -/
theorem profileMoment_minOne {ℓ p : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hp : 0 < p) (hp1 : p ≠ 1) :
    profileMoment (fun p : ℝ => min p 1) p ℓ = (p * ℓ - ℓ ^ p) / (p - 1) := by
  have hI := intervalIntegrable_profile_rpow (ζ := fun p : ℝ => min p 1) hℓ0 hℓ1.le hp.le
  rw [profileMoment, ← intervalIntegral.integral_add_adjacent_intervals (hI 0 ℓ) (hI ℓ 1),
    integral_profile_minOne_low hℓ0 hℓ1]
  have h : EqOn (fun u => profile (fun p : ℝ => min p 1) ℓ u ^ p) (fun u => ℓ ^ p * u ^ (-p))
      (uIcc ℓ 1) := by
    intro u hu
    rw [uIcc_of_le hℓ1.le] at hu
    have hu0 : 0 < u := hℓ0.trans_le hu.1
    have h1 : ℓ / u ≤ 1 := by
      rw [div_le_iff₀ hu0, one_mul]
      exact hu.1
    show profile (fun p : ℝ => min p 1) ℓ u ^ p = ℓ ^ p * u ^ (-p)
    rw [profile_minOne hℓ0 hℓ1 hu0 hu.2, min_eq_right h1, Real.div_rpow hℓ0.le hu0.le,
      Real.rpow_neg hu0.le, div_eq_mul_inv]
  have hr : -1 < -p ∨ -p ≠ -1 ∧ (0 : ℝ) ∉ uIcc ℓ 1 := by
    refine Or.inr ⟨fun h => hp1 (by linarith), ?_⟩
    rw [uIcc_of_le hℓ1.le]
    exact fun h => absurd h.1 (not_le.2 hℓ0)
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul, integral_rpow hr,
    Real.one_rpow]
  have hXY : ℓ ^ p * ℓ ^ (-p + 1) = ℓ := by
    rw [← Real.rpow_add hℓ0]
    norm_num
  have hq : -p + 1 ≠ 0 := fun h => hp1 (by linarith)
  have hq' : p - 1 ≠ 0 := sub_ne_zero.2 hp1
  rw [mul_div_assoc', mul_sub, mul_one, hXY]
  field_simp
  ring

/-- **The first profile moment of the family with `ζ_p = min p 1`**:
`M_1(ℓ) = ℓ (1 + |log ℓ|)`. -/
theorem profileMoment_minOne_one {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    profileMoment (fun p : ℝ => min p 1) 1 ℓ = ℓ * (1 + |Real.log ℓ|) := by
  have hI := intervalIntegrable_profile_rpow (ζ := fun p : ℝ => min p 1) hℓ0 hℓ1.le
    (zero_le_one' ℝ)
  rw [profileMoment, ← intervalIntegral.integral_add_adjacent_intervals (hI 0 ℓ) (hI ℓ 1),
    integral_profile_minOne_low hℓ0 hℓ1]
  have h : EqOn (fun u => profile (fun p : ℝ => min p 1) ℓ u ^ (1 : ℝ)) (fun u => ℓ * u⁻¹)
      (uIcc ℓ 1) := by
    intro u hu
    rw [uIcc_of_le hℓ1.le] at hu
    have hu0 : 0 < u := hℓ0.trans_le hu.1
    have h1 : ℓ / u ≤ 1 := by
      rw [div_le_iff₀ hu0, one_mul]
      exact hu.1
    show profile (fun p : ℝ => min p 1) ℓ u ^ (1 : ℝ) = ℓ * u⁻¹
    rw [profile_minOne hℓ0 hℓ1 hu0 hu.2, min_eq_right h1, Real.rpow_one, div_eq_mul_inv]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hℓ0 one_pos, one_div, Real.log_inv, abs_of_neg (Real.log_neg hℓ0 hℓ1)]
  ring

/-- **Flatness of the family with `ζ_p = min p 1`**:
`S_4 / S_2² = (4ℓ - ℓ⁴) / (2 (2ℓ - ℓ²)²)` at every scale `0 < ℓ < 1`. -/
theorem flatness_realization_minOne {A ℓ : ℝ} (hA : 0 < A) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    structureFunction squareMeasure (realization (fun p : ℝ => min p 1) A) 4 ℓ /
      structureFunction squareMeasure (realization (fun p : ℝ => min p 1) A) 2 ℓ ^ 2 =
        (4 * ℓ - ℓ ^ 4) / (2 * (2 * ℓ - ℓ ^ 2) ^ 2) := by
  rw [structureFunction_realization hA.le hℓ0.le, structureFunction_realization hA.le hℓ0.le,
    profileMoment_minOne hℓ0 hℓ1 (by norm_num) (by norm_num),
    profileMoment_minOne hℓ0 hℓ1 (by norm_num) (by norm_num)]
  have e1 : ℓ ^ (4 : ℝ) = ℓ ^ 4 := by
    rw [← Real.rpow_natCast]
    norm_num
  have e2 : ℓ ^ (2 : ℝ) = ℓ ^ 2 := by
    rw [← Real.rpow_natCast]
    norm_num
  have e3 : A ^ (4 : ℝ) = (A ^ (2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]
    norm_num
  have e4 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  have e5 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  have hA2 : A ^ (2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have hd : 2 * ℓ - ℓ ^ 2 ≠ 0 := by nlinarith
  rw [e1, e2, e3, e4, e5]
  field_simp
  ring

/-- **The flatness of the family with `ζ_p = min p 1` grows like `1/(2ℓ)`**:
`ℓ S_4 / S_2² → 1/2` as `ℓ → 0`. -/
theorem tendsto_mul_flatness_minOne {A : ℝ} (hA : 0 < A) :
    Tendsto (fun ℓ => ℓ * (structureFunction squareMeasure (realization (fun p : ℝ => min p 1) A)
      4 ℓ / structureFunction squareMeasure (realization (fun p : ℝ => min p 1) A) 2 ℓ ^ 2))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hcont : ContinuousAt (fun ℓ : ℝ => (4 - ℓ ^ 3) / (2 * (2 - ℓ) ^ 2)) 0 := by
    fun_prop (disch := norm_num)
  have h : Tendsto (fun ℓ : ℝ => (4 - ℓ ^ 3) / (2 * (2 - ℓ) ^ 2)) (𝓝 0) (𝓝 (1 / 2)) := by
    convert hcont.tendsto using 2
    norm_num
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_small] with ℓ hs
  rw [flatness_realization_minOne hA hs.1 hs.2]
  have h1 : 2 - ℓ ≠ 0 := by linarith
  have h2 : 2 * ℓ - ℓ ^ 2 ≠ 0 := by nlinarith
  have h3 : ℓ ≠ 0 := hs.1.ne'
  field_simp

/-- **Flatness of the She–Leveque family** tends to infinity as `ℓ → 0`. -/
theorem tendsto_flatness_realization_sheLeveque {A : ℝ} (hA : 0 < A) :
    Tendsto (fun ℓ => structureFunction squareMeasure (realization sheLeveque A) 4 ℓ /
      structureFunction squareMeasure (realization sheLeveque A) 2 ℓ ^ 2) (𝓝[>] 0) atTop :=
  (realization_hasExponents sheLeveque_concaveOn (sheLeveque_monotone.monotoneOn _)
    sheLeveque_zero hA).flatness_tendsto_atTop sheLeveque_four_lt

/-- **Flatness of three families with the same flux law.**  With the amplitude
`A = (c/2)^(1/3)`, the realised families with the Kolmogorov exponents, with `ζ_p = min p 1` and
with the She–Leveque exponents all satisfy `E X_ℓ³ = -c ℓ` for `0 < ℓ < 1`.  Their flatness is
`3/2` at every scale, `(4ℓ - ℓ⁴)/(2 (2ℓ - ℓ²)²)` with `ℓ S_4/S_2² → 1/2`, and tends to infinity,
respectively. -/
theorem flatness_three_families {c : ℝ} (hc : 0 < c) :
    (∀ ℓ, 0 < ℓ → ℓ < 1 →
      ∫ z, realization k41 ((c / 2) ^ (1 / 3 : ℝ)) ℓ z ^ 3 ∂squareMeasure = -(c * ℓ) ∧
      ∫ z, realization (fun p : ℝ => min p 1) ((c / 2) ^ (1 / 3 : ℝ)) ℓ z ^ 3 ∂squareMeasure =
        -(c * ℓ) ∧
      ∫ z, realization sheLeveque ((c / 2) ^ (1 / 3 : ℝ)) ℓ z ^ 3 ∂squareMeasure = -(c * ℓ)) ∧
    (∀ ℓ, 0 < ℓ → ℓ < 1 →
      structureFunction squareMeasure (realization k41 ((c / 2) ^ (1 / 3 : ℝ))) 4 ℓ /
        structureFunction squareMeasure (realization k41 ((c / 2) ^ (1 / 3 : ℝ))) 2 ℓ ^ 2 =
          3 / 2) ∧
    (∀ ℓ, 0 < ℓ → ℓ < 1 →
      structureFunction squareMeasure
          (realization (fun p : ℝ => min p 1) ((c / 2) ^ (1 / 3 : ℝ))) 4 ℓ /
        structureFunction squareMeasure
          (realization (fun p : ℝ => min p 1) ((c / 2) ^ (1 / 3 : ℝ))) 2 ℓ ^ 2 =
          (4 * ℓ - ℓ ^ 4) / (2 * (2 * ℓ - ℓ ^ 2) ^ 2)) ∧
    Tendsto (fun ℓ => ℓ * (structureFunction squareMeasure
        (realization (fun p : ℝ => min p 1) ((c / 2) ^ (1 / 3 : ℝ))) 4 ℓ /
      structureFunction squareMeasure
        (realization (fun p : ℝ => min p 1) ((c / 2) ^ (1 / 3 : ℝ))) 2 ℓ ^ 2))
      (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun ℓ => structureFunction squareMeasure
        (realization sheLeveque ((c / 2) ^ (1 / 3 : ℝ))) 4 ℓ /
      structureFunction squareMeasure (realization sheLeveque ((c / 2) ^ (1 / 3 : ℝ))) 2 ℓ ^ 2)
      (𝓝[>] 0) atTop := by
  have hA : 0 < (c / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨fun ℓ h1 h2 => ⟨?_, ?_, ?_⟩, fun ℓ h1 h2 => flatness_realization_k41 hA h1 h2,
    fun ℓ h1 h2 => flatness_realization_minOne hA h1 h2, tendsto_mul_flatness_minOne hA,
    tendsto_flatness_realization_sheLeveque hA⟩
  · exact integral_realization_cube_amplitude k41_admissible.concave
      (k41_monotone.monotoneOn _) k41_admissible.zero k41_admissible.three.le hc h1 h2
  · exact integral_realization_cube_amplitude minOne_concaveOn (minOne_monotone.monotoneOn _)
      (by norm_num) (by norm_num) hc h1 h2
  · exact integral_realization_cube_amplitude sheLeveque_concaveOn
      (sheLeveque_monotone.monotoneOn _) sheLeveque_zero sheLeveque_three.le hc h1 h2

/-! ### The β-model -/

theorem betaModel_le_affine {D : ℝ} (hD : D ≤ 3) (p : ℝ) :
    betaModel D p ≤ p / 3 + (3 - D) * (1 - p / 3) := by
  unfold betaModel
  split_ifs with h
  · subst h
    linarith
  · exact le_rfl

/-- The β-model exponents are concave on `[0, ∞)` for `D ≤ 3`. -/
theorem betaModel_concaveOn {D : ℝ} (hD : D ≤ 3) : ConcaveOn ℝ (Ici 0) (betaModel D) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  rw [mem_Ici] at hx hy
  simp only [smul_eq_mul]
  by_cases hne : a * x + b * y = 0
  · have hax : a * x = 0 :=
      le_antisymm (by linarith [mul_nonneg hb hy]) (mul_nonneg ha hx)
    have hby : b * y = 0 :=
      le_antisymm (by linarith [mul_nonneg ha hx]) (mul_nonneg hb hy)
    have h1 : a * betaModel D x = 0 := by
      rcases mul_eq_zero.mp hax with h | h
      · rw [h, zero_mul]
      · rw [h, betaModel_zero, mul_zero]
    have h2 : b * betaModel D y = 0 := by
      rcases mul_eq_zero.mp hby with h | h
      · rw [h, zero_mul]
      · rw [h, betaModel_zero, mul_zero]
    rw [h1, h2, add_zero, hne, betaModel_zero]
  · have e : betaModel D (a * x + b * y) =
        (a * x + b * y) / 3 + (3 - D) * (1 - (a * x + b * y) / 3) := by
      simp only [betaModel, hne, ↓reduceIte]
    have h1 := mul_le_mul_of_nonneg_left (betaModel_le_affine hD x) ha
    have h2 := mul_le_mul_of_nonneg_left (betaModel_le_affine hD y) hb
    have e2 : a * (x / 3 + (3 - D) * (1 - x / 3)) + b * (y / 3 + (3 - D) * (1 - y / 3)) =
        (a * x + b * y) / 3 + (3 - D) * (1 - (a * x + b * y) / 3) := by
      obtain rfl : b = 1 - a := by linarith
      ring
    rw [e]
    linarith

theorem betaModel_nonneg {D : ℝ} (hD2 : 2 ≤ D) (hD3 : D ≤ 3) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ betaModel D p := by
  unfold betaModel
  split_ifs
  · exact le_rfl
  · nlinarith [mul_nonneg hp (sub_nonneg.2 hD2)]

/-- The β-model exponents are nondecreasing on `[0, ∞)` for `2 ≤ D ≤ 3`. -/
theorem betaModel_monotoneOn {D : ℝ} (hD2 : 2 ≤ D) (hD3 : D ≤ 3) :
    MonotoneOn (betaModel D) (Ici 0) :=
  monotoneOn_of_concaveOn_of_nonneg (betaModel_concaveOn hD3) fun _ hp =>
    betaModel_nonneg hD2 hD3 hp

/-- The β-model exponents tend to the codimension `3 - D` as `p → 0⁺`. -/
theorem betaModel_tendsto (D : ℝ) : Tendsto (betaModel D) (𝓝[>] 0) (𝓝 (3 - D)) := by
  have hc : Continuous (fun p : ℝ => p / 3 + (3 - D) * (1 - p / 3)) := by fun_prop
  have hL : Tendsto (fun p : ℝ => p / 3 + (3 - D) * (1 - p / 3)) (𝓝[>] 0) (𝓝 (3 - D)) := by
    have h : Tendsto (fun p : ℝ => p / 3 + (3 - D) * (1 - p / 3)) (𝓝[>] 0)
        (𝓝 (0 / 3 + (3 - D) * (1 - 0 / 3))) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    convert h using 2
    norm_num
  refine hL.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp0 : p ≠ 0 := (show (0 : ℝ) < p from hp).ne'
  simp only [betaModel, hp0, ↓reduceIte]

/-- **The β-model for `2 ≤ D ≤ 3`.**  The exponents `betaModel D` are concave and nondecreasing on
`[0, ∞)`, and `ζ_p → 3 - D` as `p → 0⁺` (while `ζ_0 = 0`). -/
theorem betaModel_spec {D : ℝ} (hD2 : 2 ≤ D) (hD3 : D ≤ 3) :
    ConcaveOn ℝ (Ici 0) (betaModel D) ∧ MonotoneOn (betaModel D) (Ici 0) ∧
      Tendsto (betaModel D) (𝓝[>] 0) (𝓝 (3 - D)) :=
  ⟨betaModel_concaveOn hD3, betaModel_monotoneOn hD2 hD3, betaModel_tendsto D⟩

/-- **The β-model is realised.**  For `2 ≤ D ≤ 3` and `c > 0` a uniformly bounded, centred
family on the unit square with `E X_ℓ³ = -c ℓ` has the exponents `betaModel D`. -/
theorem exists_realization_betaModel {D c : ℝ} (hD2 : 2 ≤ D) (hD3 : D ≤ 3) (hc : 0 < c) :
    ∃ (X : ℝ → ℝ × ℝ → ℝ) (M : ℝ), HasExponents squareMeasure X (betaModel D) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∀ ω, |X ℓ ω| ≤ M) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ∂squareMeasure = 0) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ^ 3 ∂squareMeasure = -(c * ℓ)) := by
  obtain ⟨X, M, hX, -, hbdd, hmean, hflux⟩ := exists_realization (betaModel_concaveOn hD3)
    (betaModel_monotoneOn hD2 hD3) (betaModel_zero D) (betaModel_three D).le hc
  exact ⟨X, M, hX, hbdd, hmean, hflux⟩

/-- **The β-model below `D = 2` decreases**: for `D < 2` the exponents are strictly decreasing
on `(0, ∞)`. -/
theorem betaModel_strictAntiOn {D : ℝ} (hD : D < 2) : StrictAntiOn (betaModel D) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : x ≠ 0 := (show (0 : ℝ) < x from hx).ne'
  have hy0 : y ≠ 0 := (show (0 : ℝ) < y from hy).ne'
  simp only [betaModel, hx0, hy0, ↓reduceIte]
  nlinarith [mul_pos (sub_pos.2 hxy) (sub_pos.2 hD)]

theorem betaModel_not_monotoneOn {D : ℝ} (hD : D < 2) : ¬ MonotoneOn (betaModel D) (Ici 0) := by
  intro h
  have h1 := h (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 1)) (mem_Ici.2 (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num : (1 : ℝ) ≤ 2)
  have h2 := betaModel_strictAntiOn hD (mem_Ioi.2 (by norm_num : (0 : ℝ) < 1))
    (mem_Ioi.2 (by norm_num : (0 : ℝ) < 2)) (by norm_num : (1 : ℝ) < 2)
  linarith

/-- For `D < 2` the β-model exponents are not those of any family bounded at small scales. -/
theorem betaModel_not_exponents_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {D M : ℝ} (hD : D < 2)
    (hX : HasExponents P X (betaModel D)) : ¬ ∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂P, |X ℓ ω| ≤ M :=
  fun hbdd => betaModel_not_monotoneOn hD (hX.monotoneOn_of_bounded hbdd)

/-! ### Concentration of the flux -/

/-- **Bounded fields cannot concentrate the flux faster than `ℓ`.**  If `|X_ℓ| ≤ M` at small
scales, the flux `∫_{A_ℓ} |X_ℓ|³ ≥ c ℓ` is carried by sets with `μ(A_ℓ) ≤ C ℓ^κ`, and `c > 0`,
then `κ ≤ 1`. -/
theorem concentration_exponent_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℝ → Ω → ℝ} {A : ℝ → Set Ω} {M κ c C : ℝ} (hc : 0 < c)
    (hbdd : ∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂μ, |X ℓ ω| ≤ M)
    (hvol : ∀ᶠ ℓ in 𝓝[>] 0, μ.real (A ℓ) ≤ C * ℓ ^ κ)
    (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ ∫ ω in A ℓ, |X ℓ ω| ^ (3 : ℝ) ∂μ) : κ ≤ 1 := by
  by_contra hκ
  have hκ1 : 1 < κ := not_le.1 hκ
  have hlim : Tendsto (fun ℓ : ℝ => |M| ^ (3 : ℝ) * C * ℓ ^ (κ - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const (show (0 : ℝ) ≤ κ - 1 by linarith)).tendsto 0).const_mul
      (|M| ^ (3 : ℝ) * C)
    rw [Real.zero_rpow (by linarith : κ - 1 ≠ 0), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨ℓ, h1, h2, h3, h4, hs⟩ := (hbdd.and (hvol.and (hflux.and
    ((hlim.eventually (gt_mem_nhds hc)).and eventually_small)))).exists
  have hM : 0 ≤ |M| ^ (3 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hle : ∫ ω in A ℓ, |X ℓ ω| ^ (3 : ℝ) ∂μ ≤ |M| ^ (3 : ℝ) * μ.real (A ℓ) := by
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const_ae
      (measure_lt_top μ (A ℓ)) (ae_restrict_of_ae (h1.mono fun ω hω => ?_)))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hω.trans (le_abs_self M)) (by norm_num)
  have h5 : c * ℓ ≤ |M| ^ (3 : ℝ) * C * ℓ ^ (κ - 1) * ℓ := by
    calc c * ℓ ≤ ∫ ω in A ℓ, |X ℓ ω| ^ (3 : ℝ) ∂μ := h3
      _ ≤ |M| ^ (3 : ℝ) * μ.real (A ℓ) := hle
      _ ≤ |M| ^ (3 : ℝ) * (C * ℓ ^ κ) := mul_le_mul_of_nonneg_left h2 hM
      _ = |M| ^ (3 : ℝ) * C * ℓ ^ (κ - 1) * ℓ := by
        rw [mul_assoc _ (ℓ ^ (κ - 1)), ← Real.rpow_add_one hs.1.ne', sub_add_cancel]
        ring
  have h6 : c ≤ |M| ^ (3 : ℝ) * C * ℓ ^ (κ - 1) := le_of_mul_le_mul_right h5 hs.1
  linarith

/-- The concentration bound of Proposition 4.2 coincides with the β-model exponents with
codimension `κ`: `betaModel (3 - κ) p = p/3 - κ (p - 3)/3` for `p ≠ 0`. -/
theorem betaModel_eq_concentration_bound (κ : ℝ) {p : ℝ} (hp : p ≠ 0) :
    betaModel (3 - κ) p = p / 3 - κ * (p - 3) / 3 := by
  simp only [betaModel, hp, ↓reduceIte]
  ring

/-- `squareMeasure (Ioc 0 t × ℝ) = t` for `0 ≤ t ≤ 1`. -/
private theorem squareMeasure_real_Ioc_prod_univ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    squareMeasure.real (Ioc 0 t ×ˢ (univ : Set ℝ)) = t := by
  rw [measureReal_def, squareMeasure, Measure.prod_prod, measure_univ, mul_one, unitMeasure,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 (Ioc_subset_Ioc_right ht1),
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht0]

/-- **The concentration bound is attained.**  For `0 ≤ κ ≤ 1` and `c > 0` the β-model family
with `D = 3 - κ` (amplitude `(c/2)^(1/3)`) is bounded and centred, satisfies `E X_ℓ³ = -c ℓ`,
and carries a fixed fraction of its flux on the sets `A_ℓ = (0, ℓ^κ] × ℝ` of measure `ℓ^κ`:
`∫_{A_ℓ} |X_ℓ|³ ≥ (c/2) ℓ`.  Its exponents equal the bound `p/3 - κ (p - 3)/3` of
Proposition 4.2 for every `p > 0`. -/
theorem exists_concentrated_realization {κ c : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hc : 0 < c) :
    ∃ (X : ℝ → ℝ × ℝ → ℝ) (M : ℝ) (A : ℝ → Set (ℝ × ℝ)),
      HasExponents squareMeasure X (betaModel (3 - κ)) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∀ ω, |X ℓ ω| ≤ M) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ∂squareMeasure = 0) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ^ 3 ∂squareMeasure = -(c * ℓ)) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → squareMeasure.real (A ℓ) = ℓ ^ κ) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → c / 2 * ℓ ≤ ∫ ω in A ℓ, |X ℓ ω| ^ (3 : ℝ) ∂squareMeasure) ∧
      ∀ p, 0 < p → betaModel (3 - κ) p = p / 3 - κ * (p - 3) / 3 := by
  have hD2 : 2 ≤ 3 - κ := by linarith
  have hD3 : 3 - κ ≤ 3 := by linarith
  have hconc := betaModel_concaveOn hD3
  have hmono := betaModel_monotoneOn hD2 hD3
  have hc2 : 0 < c / 2 := by positivity
  have hA : 0 < (c / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc2 _
  have hA3 : ((c / 2) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = c / 2 := by
    rw [← Real.rpow_mul hc2.le]
    norm_num
  have hmem : (1 - κ) / 3 ∈ dominatingSlopes (betaModel (3 - κ)) κ := by
    refine ⟨by linarith, fun p hp => ?_⟩
    rcases hp.eq_or_lt with rfl | hp
    · rw [betaModel_zero]
      linarith
    · rw [betaModel_eq_concentration_bound κ hp.ne']
      linarith
  refine ⟨realization (betaModel (3 - κ)) ((c / 2) ^ (1 / 3 : ℝ)), 2 * (c / 2) ^ (1 / 3 : ℝ),
    fun ℓ => Ioc 0 (ℓ ^ κ) ×ˢ univ, realization_hasExponents hconc hmono (betaModel_zero _) hA,
    fun ℓ h1 h2 ω => abs_realization_le hA.le h1.le h2.le ω,
    fun ℓ h1 h2 => integral_realization hconc hmono (betaModel_zero _) (betaModel_three _).le _
      h1 h2,
    fun ℓ h1 h2 => integral_realization_cube_amplitude hconc hmono (betaModel_zero _)
      (betaModel_three _).le hc h1 h2,
    fun ℓ h1 h2 => squareMeasure_real_Ioc_prod_univ (Real.rpow_nonneg h1.le κ)
      (Real.rpow_le_one h1.le h2.le hκ0), fun ℓ h1 h2 => ?_,
    fun p hp => betaModel_eq_concentration_bound κ hp.ne'⟩
  set A := (c / 2) ^ (1 / 3 : ℝ) with hA_def
  have hpt : ∀ z ∈ Ioc (0 : ℝ) (ℓ ^ κ) ×ˢ (univ : Set ℝ),
      A ^ (3 : ℝ) * ℓ ^ (1 - κ) ≤ |realization (betaModel (3 - κ)) A ℓ z| ^ (3 : ℝ) := by
    rintro z ⟨⟨hz0, hz1⟩, -⟩
    have hprof := profile_ge (ζ := betaModel (3 - κ)) h1 h2 hmem hz0 hz1
    have hsign :
        1 ≤ |signVariable (ℓ / profileMoment (betaModel (3 - κ)) 3 ℓ) z.2| := by
      rw [abs_signVariable]
      split_ifs <;> norm_num
    have hlow : A * ℓ ^ ((1 - κ) / 3) ≤ |realization (betaModel (3 - κ)) A ℓ z| := by
      rw [abs_realization hA.le h1.le]
      calc A * ℓ ^ ((1 - κ) / 3) = A * ℓ ^ ((1 - κ) / 3) * 1 := (mul_one _).symm
        _ ≤ A * profile (betaModel (3 - κ)) ℓ z.1 *
            |signVariable (ℓ / profileMoment (betaModel (3 - κ)) 3 ℓ) z.2| :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprof hA.le) hsign zero_le_one
            (mul_nonneg hA.le (profile_nonneg h1.le _))
    have h0 : 0 ≤ A * ℓ ^ ((1 - κ) / 3) := mul_nonneg hA.le (Real.rpow_nonneg h1.le _)
    calc A ^ (3 : ℝ) * ℓ ^ (1 - κ) = (A * ℓ ^ ((1 - κ) / 3)) ^ (3 : ℝ) := by
          rw [Real.mul_rpow hA.le (Real.rpow_nonneg h1.le _), ← Real.rpow_mul h1.le,
            show (1 - κ) / 3 * 3 = 1 - κ by ring]
      _ ≤ |realization (betaModel (3 - κ)) A ℓ z| ^ (3 : ℝ) :=
          Real.rpow_le_rpow h0 hlow (by norm_num)
  have hS : MeasurableSet (Ioc (0 : ℝ) (ℓ ^ κ) ×ˢ (univ : Set ℝ)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hint : Integrable (fun z => |realization (betaModel (3 - κ)) A ℓ z| ^ (3 : ℝ))
      squareMeasure :=
    integrable_abs_rpow_of_bounded (measurable_realization A h1 h2.le).aestronglyMeasurable
      (by norm_num) (ae_of_all _ (abs_realization_le hA.le h1.le h2.le))
  have hmono' := setIntegral_mono_on (integrable_const (A ^ (3 : ℝ) * ℓ ^ (1 - κ))).integrableOn
    hint.integrableOn hS hpt
  rw [setIntegral_const, smul_eq_mul, squareMeasure_real_Ioc_prod_univ (Real.rpow_nonneg h1.le κ)
    (Real.rpow_le_one h1.le h2.le hκ0)] at hmono'
  calc c / 2 * ℓ = ℓ ^ κ * (A ^ (3 : ℝ) * ℓ ^ (1 - κ)) := by
        rw [hA3, mul_left_comm, ← Real.rpow_add h1, show κ + (1 - κ) = 1 by ring, Real.rpow_one]
    _ ≤ _ := hmono'

/-! ### The log-normal model -/

theorem k62_sub (μ x y : ℝ) :
    k62 μ y - k62 μ x = (y - x) * (1 / 3 - μ * (x + y - 3) / 18) := by
  unfold k62
  ring

/-- The K62 exponents increase strictly up to `p = 3/2 + 3/μ`. -/
theorem k62_strictMonoOn_Iic {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (k62 μ) (Iic (3 / 2 + 3 / μ)) := by
  intro x hx y hy hxy
  rw [mem_Iic] at hx hy
  have h0 : x + y - 3 < 2 * (3 / μ) := by linarith
  have e : μ * (2 * (3 / μ)) = 6 := by
    rw [mul_left_comm, mul_div_cancel₀ 3 hμ.ne']
    norm_num
  have h1 : μ * (x + y - 3) < 6 := by
    have := mul_lt_mul_of_pos_left h0 hμ
    linarith
  have h2 : 0 < (y - x) * (1 / 3 - μ * (x + y - 3) / 18) := mul_pos (by linarith) (by linarith)
  linarith [k62_sub μ x y]

/-- The K62 exponents decrease strictly beyond `p = 3/2 + 3/μ`. -/
theorem k62_strictAntiOn {μ : ℝ} (hμ : 0 < μ) : StrictAntiOn (k62 μ) (Ici (3 / 2 + 3 / μ)) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy
  have h0 : 2 * (3 / μ) < x + y - 3 := by linarith
  have e : μ * (2 * (3 / μ)) = 6 := by
    rw [mul_left_comm, mul_div_cancel₀ 3 hμ.ne']
    norm_num
  have h1 : 6 < μ * (x + y - 3) := by
    have := mul_lt_mul_of_pos_left h0 hμ
    linarith
  have h2 : (y - x) * (1 / 3 - μ * (x + y - 3) / 18) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith [k62_sub μ x y]

/-- For `p ≥ 0` the K62 exponent is negative exactly when `p > 3 + 6/μ`. -/
theorem k62_neg_iff {μ p : ℝ} (hμ : 0 < μ) (hp : 0 ≤ p) : k62 μ p < 0 ↔ 3 + 6 / μ < p := by
  refine ⟨fun h => ?_, k62_neg hμ⟩
  by_contra hle
  have hle' : p - 3 ≤ 6 / μ := by linarith [not_lt.1 hle]
  have h1 : μ * (p - 3) ≤ 6 := by
    have := mul_le_mul_of_nonneg_left hle' hμ.le
    rwa [mul_div_cancel₀ 6 hμ.ne'] at this
  have h2 : k62 μ p = p / 18 * (6 - μ * (p - 3)) := by
    unfold k62
    ring
  have h3 : 0 ≤ p / 18 * (6 - μ * (p - 3)) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- **Shape of the K62 exponents.**  For `μ > 0` the exponent `k62 μ` is strictly increasing on
`[0, 3/2 + 3/μ]`, strictly decreasing on `[3/2 + 3/μ, ∞)`, and for `p ≥ 0` it is negative
exactly when `p > 3 + 6/μ`. -/
theorem k62_shape {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (k62 μ) (Icc 0 (3 / 2 + 3 / μ)) ∧ StrictAntiOn (k62 μ) (Ici (3 / 2 + 3 / μ)) ∧
      ∀ p, 0 ≤ p → (k62 μ p < 0 ↔ 3 + 6 / μ < p) :=
  ⟨(k62_strictMonoOn_Iic hμ).mono Icc_subset_Iic_self, k62_strictAntiOn hμ,
    fun _ hp => k62_neg_iff hμ hp⟩

/-- **The K62 exponents with `μ = 1/5`** increase up to `p = 33/2`, decrease after it, and are
negative exactly for `p > 33`. -/
theorem k62_one_fifth :
    StrictMonoOn (k62 (1 / 5)) (Icc 0 (33 / 2)) ∧ StrictAntiOn (k62 (1 / 5)) (Ici (33 / 2)) ∧
      ∀ p, 0 ≤ p → (k62 (1 / 5) p < 0 ↔ 33 < p) := by
  have h := k62_shape (μ := 1 / 5) (by norm_num)
  rw [show (3 / 2 + 3 / (1 / 5) : ℝ) = 33 / 2 by norm_num,
    show (3 + 6 / (1 / 5) : ℝ) = 33 by norm_num] at h
  exact h

/-- **Diverging structure functions of the log-normal cascade.**  For the log-normal cascade with
variance `v > 0` and ratio `λ > 1` the exponents are `k62 (v / log λ)`, and the structure
functions of every order `p > 3 + 6 log λ / v` tend to infinity as `ℓ → 0`. -/
theorem logNormalCascade_tendsto_atTop {v : ℝ≥0} (hv : 0 < v) {lam : ℝ} (hlam : 1 < lam) {p : ℝ}
    (hp : 3 + 6 / (v / Real.log lam) < p) :
    Tendsto (structureFunction (iidMeasure (logNormalLaw v)) (cascadeIncrement lam coordinate) p)
      (𝓝[>] 0) atTop := by
  have hμ : 0 < (v : ℝ) / Real.log lam := div_pos (NNReal.coe_pos.2 hv) (Real.log_pos hlam)
  exact (logNormalCascade_hasScalingExponent v hlam p).tendsto_atTop_of_neg (k62_neg hμ hp)
    (Eventually.of_forall fun ℓ => structureFunction_nonneg _ p ℓ)

/-! ### The She–Leveque model -/

/-- The She–Leveque exponents are strictly concave. -/
theorem sheLeveque_strictConcaveOn : StrictConcaveOn ℝ (Ici 0) sheLeveque := by
  refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hl : Real.log (2 / 3 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  have hne : Real.log (2 / 3) * (x / 3) ≠ Real.log (2 / 3) * (y / 3) := by
    intro h
    apply hxy
    have := mul_left_cancel₀ hl h
    linarith
  have h := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hne ha hb hab
  have g : ∀ p : ℝ, (2 / 3 : ℝ) ^ (p / 3) = Real.exp (Real.log (2 / 3) * (p / 3)) := fun p =>
    Real.rpow_def_of_pos (by norm_num) _
  simp only [smul_eq_mul] at h ⊢
  simp only [sheLeveque, g]
  have e : Real.log (2 / 3) * ((a * x + b * y) / 3) =
      a * (Real.log (2 / 3) * (x / 3)) + b * (Real.log (2 / 3) * (y / 3)) := by ring
  rw [e]
  obtain rfl : b = 1 - a := by linarith
  linarith

/-- The She–Leveque sixth-order exponent is `16/9`. -/
theorem sheLeveque_six : sheLeveque 6 = 16 / 9 := by
  rw [sheLeveque, show (6 : ℝ) / 3 = 2 by norm_num, Real.rpow_two]
  norm_num

/-- The She–Leveque sixth-order exponent lies `2/9` below Kolmogorov's value `2`. -/
theorem k41_sub_sheLeveque_six : k41 6 - sheLeveque 6 = 2 / 9 := by
  rw [sheLeveque_six, k41]
  norm_num

/-! ### Discrete multiplicative cascades -/

section Cascade

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Exact structure functions of a cascade**:
`S_p(ℓ) = λ^(-ζ_p n(ℓ))` with `ζ_p = p/3 - log m / log λ`, `m = E|W|^(p/3)`. -/
theorem cascade_structureFunction_eq_rpow {lam : ℝ} (hlam : 1 < lam) {W : ℕ → Ω → ℝ}
    (hind : iIndepFun W μ) (hmeas : ∀ i, AEMeasurable (W i) μ) {p m : ℝ} (hm0 : 0 < m)
    (hm : ∀ i, ∫ ω, |W i ω| ^ (p / 3) ∂μ = m) (ℓ : ℝ) :
    structureFunction μ (cascadeIncrement lam W) p ℓ =
      lam ^ (-((p / 3 - Real.log m / Real.log lam) * cascadeDepth lam ℓ)) := by
  have hlam0 : 0 < lam := by linarith
  rw [cascade_structureFunction hlam0 hind hmeas hm ℓ]
  have e1 : lam ^ (Real.log m / Real.log lam) = m := Real.rpow_logb hlam0 hlam.ne' hm0
  have e2 : lam ^ (-(p / 3)) * m = lam ^ (-(p / 3 - Real.log m / Real.log lam)) := by
    rw [show -(p / 3 - Real.log m / Real.log lam) = -(p / 3) + Real.log m / Real.log lam by ring,
      Real.rpow_add hlam0, e1]
  rw [e2, ← Real.rpow_natCast, ← Real.rpow_mul hlam0.le]
  congr 1
  ring

/-- On the scales `λ^(-n)` the cascade depth is exactly `n`. -/
theorem cascadeDepth_rpow_neg {lam : ℝ} (hlam : 1 < lam) (n : ℕ) :
    cascadeDepth lam (lam ^ (-(n : ℝ))) = n := by
  have hlam0 : 0 < lam := by linarith
  have hlog : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  rw [cascadeDepth, Real.log_rpow hlam0, neg_mul, neg_neg, mul_div_assoc, div_self hlog, mul_one,
    Nat.floor_natCast]

/-- **Exact power laws on the scales `λ^(-n)`**: `S_p(λ^(-n)) = (λ^(-n))^ζ_p`. -/
theorem cascade_structureFunction_rpow_neg {lam : ℝ} (hlam : 1 < lam) {W : ℕ → Ω → ℝ}
    (hind : iIndepFun W μ) (hmeas : ∀ i, AEMeasurable (W i) μ) {p m : ℝ} (hm0 : 0 < m)
    (hm : ∀ i, ∫ ω, |W i ω| ^ (p / 3) ∂μ = m) (n : ℕ) :
    structureFunction μ (cascadeIncrement lam W) p (lam ^ (-(n : ℝ))) =
      (lam ^ (-(n : ℝ))) ^ (p / 3 - Real.log m / Real.log lam) := by
  have hlam0 : 0 < lam := by linarith
  rw [cascade_structureFunction_eq_rpow hlam hind hmeas hm0 hm, cascadeDepth_rpow_neg hlam,
    ← Real.rpow_mul hlam0.le]
  congr 1
  ring

/-- Dividing a scale `0 < ℓ ≤ 1` by `λ` adds one cascade step. -/
theorem cascadeDepth_div_lam {lam ℓ : ℝ} (hlam : 1 < lam) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    cascadeDepth lam (ℓ / lam) = cascadeDepth lam ℓ + 1 := by
  have hlam0 : 0 < lam := by linarith
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have h0 : 0 ≤ -Real.log ℓ / Real.log lam :=
    div_nonneg (by linarith [Real.log_nonpos hℓ0.le hℓ1]) hlog.le
  rw [cascadeDepth, cascadeDepth, Real.log_div hℓ0.ne' hlam0.ne', ← Nat.floor_add_one h0, neg_sub,
    sub_div, div_self hlog.ne', neg_div]
  congr 1
  ring

/-- **Log-periodicity of compensated cascade structure functions**:
`S_p(ℓ/λ) / (ℓ/λ)^ζ_p = S_p(ℓ) / ℓ^ζ_p` for `0 < ℓ ≤ 1`. -/
theorem cascade_compensated_div_lam {lam : ℝ} (hlam : 1 < lam) {W : ℕ → Ω → ℝ}
    (hind : iIndepFun W μ) (hmeas : ∀ i, AEMeasurable (W i) μ) {p m : ℝ} (hm0 : 0 < m)
    (hm : ∀ i, ∫ ω, |W i ω| ^ (p / 3) ∂μ = m) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    structureFunction μ (cascadeIncrement lam W) p (ℓ / lam) /
        (ℓ / lam) ^ (p / 3 - Real.log m / Real.log lam) =
      structureFunction μ (cascadeIncrement lam W) p ℓ /
        ℓ ^ (p / 3 - Real.log m / Real.log lam) := by
  have hlam0 : 0 < lam := by linarith
  rw [cascade_structureFunction_eq_rpow hlam hind hmeas hm0 hm,
    cascade_structureFunction_eq_rpow hlam hind hmeas hm0 hm, cascadeDepth_div_lam hlam hℓ0 hℓ1,
    Real.div_rpow hℓ0.le hlam0.le]
  set z := p / 3 - Real.log m / Real.log lam
  set n := cascadeDepth lam ℓ
  have h1 : lam ^ z ≠ 0 := (Real.rpow_pos_of_pos hlam0 z).ne'
  have h2 : ℓ ^ z ≠ 0 := (Real.rpow_pos_of_pos hℓ0 z).ne'
  have e : lam ^ (-(z * ((n + 1 : ℕ) : ℝ))) = lam ^ (-(z * (n : ℝ))) / lam ^ z := by
    rw [Nat.cast_add_one, show -(z * ((n : ℝ) + 1)) = -(z * n) - z by ring, Real.rpow_sub hlam0]
  rw [e]
  field_simp

/-- **Third-order law of a cascade with `E|W| = 1`.**  For `0 < ℓ ≤ 1`, `ℓ ≤ S_3(ℓ) < λ ℓ`.  The
increments are nonnegative, so the signed third moment equals `S_3(ℓ)` and satisfies the flux
bound `E X_ℓ³ ≥ ℓ`. -/
theorem cascade_third_order {lam : ℝ} (hlam : 1 < lam) {W : ℕ → Ω → ℝ} (hind : iIndepFun W μ)
    (hmeas : ∀ i, AEMeasurable (W i) μ) (hW : ∀ i, ∫ ω, |W i ω| ∂μ = 1) {ℓ : ℝ} (hℓ0 : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) :
    ℓ ≤ structureFunction μ (cascadeIncrement lam W) 3 ℓ ∧
      structureFunction μ (cascadeIncrement lam W) 3 ℓ < lam * ℓ ∧
      ∫ ω, cascadeIncrement lam W ℓ ω ^ 3 ∂μ =
        structureFunction μ (cascadeIncrement lam W) 3 ℓ := by
  have hlam0 : 0 < lam := by linarith
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hm : ∀ i, ∫ ω, |W i ω| ^ ((3 : ℝ) / 3) ∂μ = 1 := fun i => by
    rw [show (3 : ℝ) / 3 = 1 by norm_num]
    simp only [Real.rpow_one]
    exact hW i
  have hS : structureFunction μ (cascadeIncrement lam W) 3 ℓ =
      lam ^ (-(cascadeDepth lam ℓ : ℝ)) := by
    rw [cascade_structureFunction hlam0 hind hmeas hm, show -((3 : ℝ) / 3) = -1 by norm_num,
      Real.rpow_neg_one, mul_one, Real.rpow_neg hlam0.le, Real.rpow_natCast, inv_pow]
  set x := -Real.log ℓ / Real.log lam with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith [Real.log_nonpos hℓ0.le hℓ1]) hlog.le
  have hn1 : (cascadeDepth lam ℓ : ℝ) ≤ x := Nat.floor_le hx0
  have hn2 : x < (cascadeDepth lam ℓ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hℓeq : lam ^ (-x) = ℓ := by
    rw [Real.rpow_def_of_pos hlam0, hx,
      show Real.log lam * -(-Real.log ℓ / Real.log lam) = Real.log ℓ by field_simp,
      Real.exp_log hℓ0]
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]
    calc ℓ = lam ^ (-x) := hℓeq.symm
      _ ≤ lam ^ (-(cascadeDepth lam ℓ : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hlam.le (by linarith)
  · rw [hS]
    calc lam ^ (-(cascadeDepth lam ℓ : ℝ)) < lam ^ (1 + -x) :=
          Real.rpow_lt_rpow_of_exponent_lt hlam (by linarith)
      _ = lam * ℓ := by rw [Real.rpow_add hlam0, Real.rpow_one, hℓeq]
  · have hpt : ∀ ω, |cascadeIncrement lam W ℓ ω| ^ (3 : ℝ) = cascadeIncrement lam W ℓ ω ^ 3 :=
      fun ω => by
        rw [abs_of_nonneg (cascadeIncrement_nonneg hlam0.le W ℓ ω), ← Real.rpow_natCast]
        norm_num
    simp only [structureFunction, absMoment, hpt]

end Cascade

/-! ### Regular profiles -/

/-- **Regular profiles carry no flux.**  A measurable profile with
`|u x - u y| ≤ L |x - y|^α` and `α > 1/3` has `S_3(ℓ)/ℓ → 0` as `ℓ → 0`. -/
theorem tendsto_structureFunction_three_div_of_holder {u : ℝ → ℝ} {L α : ℝ} (hu : Measurable u)
    (hH : ∀ x y, |u x - u y| ≤ L * |x - y| ^ α) (hα : 1 / 3 < α) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment u) 3 ℓ / ℓ) (𝓝[>] 0) (𝓝 0) := by
  have hβ : 0 < 3 * α - 1 := by linarith
  have hL : 0 ≤ L := by
    have h := hH 1 0
    rw [sub_zero, abs_one, Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  have h0 : Tendsto (fun ℓ : ℝ => L ^ (3 : ℝ) * ℓ ^ (3 * α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hβ.le).tendsto 0).const_mul (L ^ (3 : ℝ))
    rw [Real.zero_rpow hβ.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    exact div_nonneg (structureFunction_nonneg _ _ _) (le_of_lt hℓ)
  · filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    have hℓ0 : (0 : ℝ) < ℓ := hℓ
    rw [div_le_iff₀ hℓ0]
    refine (structureFunction_le_of_holder hu hH (by norm_num) hℓ0.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow hL (Real.rpow_nonneg hℓ0.le _), ← Real.rpow_mul hℓ0.le, mul_assoc,
      ← Real.rpow_add_one hℓ0.ne']
    congr 2
    ring

/-! ### The sawtooth -/

/-- **First-order sawtooth structure function**: `S_1(ℓ)/ℓ → 2`. -/
theorem tendsto_sawtooth_one_div :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment sawtooth) 1 ℓ / ℓ) (𝓝[>] 0)
      (𝓝 2) := by
  have hc : Continuous (fun ℓ : ℝ => 2 * (1 - ℓ)) := by fun_prop
  have h : Tendsto (fun ℓ : ℝ => 2 * (1 - ℓ)) (𝓝[>] 0) (𝓝 2) := by
    convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    norm_num
  refine h.congr' ?_
  filter_upwards [eventually_small] with ℓ hs
  have hℓ : ℓ ≠ 0 := hs.1.ne'
  rw [sawtooth_structureFunction hs.1 hs.2, Real.rpow_one, Real.rpow_one]
  field_simp
  ring

/-- **Higher-order sawtooth structure functions**: `S_p(ℓ)/ℓ → 1` for `p > 1`. -/
theorem tendsto_sawtooth_div {p : ℝ} (hp : 1 < p) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment sawtooth) p ℓ / ℓ) (𝓝[>] 0)
      (𝓝 1) := by
  have hc : Continuous (fun ℓ : ℝ => (1 - ℓ) * ℓ ^ (p - 1) + (1 - ℓ) ^ p) :=
    ((continuous_const.sub continuous_id).mul
      (continuous_id.rpow_const fun _ => Or.inr (by linarith))).add
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by linarith))
  have h : Tendsto (fun ℓ : ℝ => (1 - ℓ) * ℓ ^ (p - 1) + (1 - ℓ) ^ p) (𝓝[>] 0) (𝓝 1) := by
    convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 2
    simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  refine h.congr' ?_
  filter_upwards [eventually_small] with ℓ hs
  have hℓ : ℓ ≠ 0 := hs.1.ne'
  rw [sawtooth_structureFunction hs.1 hs.2, Real.rpow_sub_one hℓ]
  field_simp

/-- **Analyticity in the order.**  For fixed `0 < ℓ < 1` the function
`p ↦ (1 - ℓ) ℓ^p + ℓ (1 - ℓ)^p` is real analytic on `ℝ`. -/
theorem analyticOnNhd_sawtooth_moments {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    AnalyticOnNhd ℝ (fun p : ℝ => (1 - ℓ) * ℓ ^ p + ℓ * (1 - ℓ) ^ p) univ := by
  have e : (fun p : ℝ => (1 - ℓ) * ℓ ^ p + ℓ * (1 - ℓ) ^ p) =
      fun p => (1 - ℓ) * Real.exp (Real.log ℓ * p) + ℓ * Real.exp (Real.log (1 - ℓ) * p) := by
    funext p
    rw [Real.rpow_def_of_pos hℓ0, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 - ℓ)]
  rw [e]
  intro p _
  exact (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).rexp)).add
    (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).rexp))

/-- **Analyticity in the order, structure-function form.**  At each scale `0 < ℓ < 1` the sawtooth
structure function `p ↦ S_p(ℓ)` is real analytic on `ℝ`. -/
theorem analyticOnNhd_sawtooth_structureFunction {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    AnalyticOnNhd ℝ (fun p => structureFunction unitMeasure (increment sawtooth) p ℓ) univ := by
  have e : (fun p => structureFunction unitMeasure (increment sawtooth) p ℓ) =
      fun p : ℝ => (1 - ℓ) * ℓ ^ p + ℓ * (1 - ℓ) ^ p := by
    funext p
    exact sawtooth_structureFunction hℓ0 hℓ1 p
  rw [e]
  exact analyticOnNhd_sawtooth_moments hℓ0 hℓ1

/-- The limiting exponent `p ↦ min p 1` of the sawtooth is not differentiable at `p = 1`. -/
theorem not_differentiableAt_minOne : ¬ DifferentiableAt ℝ (fun p : ℝ => min p 1) 1 := by
  intro h
  have hd := h.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hl : Tendsto (slope (fun p : ℝ => min p 1) 1) (𝓝[<] 1)
      (𝓝 (deriv (fun p : ℝ => min p 1) 1)) :=
    hd.mono_left (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
  have hr : Tendsto (slope (fun p : ℝ => min p 1) 1) (𝓝[>] 1)
      (𝓝 (deriv (fun p : ℝ => min p 1) 1)) :=
    hd.mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  have el : slope (fun p : ℝ => min p 1) 1 =ᶠ[𝓝[<] 1] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy1 : y < 1 := hy
    rw [slope_def_field]
    show (min y 1 - min 1 1) / (y - 1) = 1
    rw [min_eq_left hy1.le, min_self]
    exact div_self (sub_ne_zero.2 hy1.ne)
  have er : slope (fun p : ℝ => min p 1) 1 =ᶠ[𝓝[>] 1] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy1 : 1 < y := hy
    rw [slope_def_field]
    show (min y 1 - min 1 1) / (y - 1) = 0
    rw [min_eq_right hy1.le, min_self, sub_self, zero_div]
  have h1 := tendsto_nhds_unique hl (tendsto_const_nhds.congr' el.symm)
  have h0 := tendsto_nhds_unique hr (tendsto_const_nhds.congr' er.symm)
  rw [h1] at h0
  exact one_ne_zero h0

/-! ### Burgers exponent functions -/

/-- **The Burgers exponent range.**  For `p ≥ 0`, `min p 1 ≤ min p (1 + p/3) ≤ p`. -/
theorem minOne_le_min_one_add_third {p : ℝ} (hp : 0 ≤ p) :
    min p 1 ≤ min p (1 + p / 3) ∧ min p (1 + p / 3) ≤ p :=
  ⟨min_le_min_left p (by linarith), min_le_left _ _⟩

/-- **Shape of `p ↦ min p (1 + p/3)`**: concave and nondecreasing on `[0, ∞)`, `0` at `p = 0`
and `2` at `p = 3`. -/
theorem min_one_add_third_spec :
    ConcaveOn ℝ (Ici 0) (fun p : ℝ => min p (1 + p / 3)) ∧
      MonotoneOn (fun p : ℝ => min p (1 + p / 3)) (Ici 0) ∧
      min (0 : ℝ) (1 + 0 / 3) = 0 ∧ min (3 : ℝ) (1 + 3 / 3) = 2 := by
  refine ⟨(concaveOn_of_eq_affine (f := fun p : ℝ => p) (convex_Ici 0) 1 0 fun p => by ring).inf
    (concaveOn_of_eq_affine (f := fun p : ℝ => 1 + p / 3) (convex_Ici 0) (1 / 3) 1
      fun p => by ring), ?_, ?_, ?_⟩
  · have hm : Monotone (fun p : ℝ => 1 + p / 3) := fun x y h => by
      show 1 + x / 3 ≤ 1 + y / 3
      linarith
    exact (monotone_id.min hm).monotoneOn _
  · rw [min_eq_left (by norm_num)]
  · rw [min_eq_right (by norm_num)]
    norm_num

/-- **Two-sided power laws for finite multifractals.**  Under the hypotheses of
`hasScalingExponent_of_finite_multifractal`, for each `p > 0` there are constants
`0 < c' ≤ C'` with `c' ℓ^e ≤ S_p(ℓ) ≤ C' ℓ^e` at small scales, `e = min_i (κ_i + p h_i)`. -/
theorem finite_multifractal_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {X : ℝ → Ω → ℝ}
    {A : ι → ℝ → Set Ω} {κ h c C a b : ι → ℝ} {p : ℝ} (hp : 0 < p) (hc : ∀ i ∈ s, 0 < c i)
    (ha : ∀ i ∈ s, 0 < a i) (hX : ∀ᶠ ℓ in 𝓝[>] 0, AEStronglyMeasurable (X ℓ) μ)
    (hA : ∀ᶠ ℓ in 𝓝[>] 0, ∀ i ∈ s, MeasurableSet (A i ℓ))
    (hmeas : ∀ᶠ ℓ in 𝓝[>] 0, ∀ i ∈ s,
      c i * ℓ ^ κ i ≤ μ.real (A i ℓ) ∧ μ.real (A i ℓ) ≤ C i * ℓ ^ κ i)
    (hamp : ∀ᶠ ℓ in 𝓝[>] 0, ∀ i ∈ s, ∀ ω ∈ A i ℓ,
      a i * ℓ ^ h i ≤ |X ℓ ω| ∧ |X ℓ ω| ≤ b i * ℓ ^ h i)
    (hzero : ∀ᶠ ℓ in 𝓝[>] 0, ∀ ω, (∀ i ∈ s, ω ∉ A i ℓ) → X ℓ ω = 0) :
    ∃ c' C' : ℝ, 0 < c' ∧ c' ≤ C' ∧ ∀ᶠ ℓ in 𝓝[>] 0,
      c' * ℓ ^ (s.inf' hs fun i => κ i + p * h i) ≤ structureFunction μ X p ℓ ∧
        structureFunction μ X p ℓ ≤ C' * ℓ ^ (s.inf' hs fun i => κ i + p * h i) := by
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_mem_eq_inf' hs fun i => κ i + p * h i
  rw [hmin]
  have hle : ∀ i ∈ s, κ i₀ + p * h i₀ ≤ κ i + p * h i := fun i hi => by
    rw [← hmin]
    exact Finset.inf'_le (fun i => κ i + p * h i) hi
  have hc0 : 0 < a i₀ ^ p * c i₀ := mul_pos (Real.rpow_pos_of_pos (ha i₀ hi₀) p) (hc i₀ hi₀)
  refine ⟨a i₀ ^ p * c i₀, max (a i₀ ^ p * c i₀) (∑ i ∈ s, |b i| ^ p * |C i|), hc0,
    le_max_left _ _, ?_⟩
  filter_upwards [hX, hA, hmeas, hamp, hzero, eventually_small] with ℓ hXℓ hAℓ hmℓ haℓ hzℓ hℓ
  have hrp : ∀ e : ℝ, 0 ≤ ℓ ^ e := fun e => Real.rpow_nonneg hℓ.1.le e
  have hgi : Integrable
      (fun ω => ∑ i ∈ s, (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω) μ :=
    integrable_finsetSum _ fun i hi => (integrable_const _).indicator (hAℓ i hi)
  have hterm : ∀ i ω, 0 ≤ (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω := fun i ω =>
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (hrp _)) _) ω
  have hpt : ∀ ω, |X ℓ ω| ^ p ≤
      ∑ i ∈ s, (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω := by
    intro ω
    by_cases hω : ∃ i ∈ s, ω ∈ A i ℓ
    · obtain ⟨i, hi, hωi⟩ := hω
      have h1 : |X ℓ ω| ^ p ≤ (|b i| * ℓ ^ h i) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) ((haℓ i hi ω hωi).2.trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (hrp _))) hp.le
      have h2 : (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω = (|b i| * ℓ ^ h i) ^ p :=
        Set.indicator_of_mem hωi _
      calc |X ℓ ω| ^ p ≤ (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω := by
            rw [h2]
            exact h1
        _ ≤ ∑ i ∈ s, (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω :=
            Finset.single_le_sum
              (f := fun i => (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω)
              (fun j _ => hterm j ω) hi
    · have hω' : ∀ i ∈ s, ω ∉ A i ℓ := fun i hi hωi => hω ⟨i, hi, hωi⟩
      rw [hzℓ ω hω', abs_zero, Real.zero_rpow hp.ne']
      exact Finset.sum_nonneg fun j _ => hterm j ω
  have hint : Integrable (fun ω => |X ℓ ω| ^ p) μ :=
    hgi.mono' (aestronglyMeasurable_abs_rpow hXℓ p) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hpt ω)
  have hlow : a i₀ ^ p * c i₀ * ℓ ^ (κ i₀ + p * h i₀) ≤ structureFunction μ X p ℓ := by
    have ha0 : 0 ≤ a i₀ * ℓ ^ h i₀ := mul_nonneg (ha i₀ hi₀).le (hrp _)
    have h1 : ∫ ω in A i₀ ℓ, |X ℓ ω| ^ p ∂μ ≤ ∫ ω, |X ℓ ω| ^ p ∂μ :=
      setIntegral_le_integral hint (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    have h2 : ∫ _ω in A i₀ ℓ, (a i₀ * ℓ ^ h i₀) ^ p ∂μ ≤ ∫ ω in A i₀ ℓ, |X ℓ ω| ^ p ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn (hAℓ i₀ hi₀)
        fun ω hω => Real.rpow_le_rpow ha0 (haℓ i₀ hi₀ ω hω).1 hp.le
    rw [setIntegral_const, smul_eq_mul] at h2
    have h3 : a i₀ ^ p * c i₀ * ℓ ^ (κ i₀ + p * h i₀) =
        c i₀ * ℓ ^ κ i₀ * (a i₀ * ℓ ^ h i₀) ^ p := by
      rw [Real.mul_rpow (ha i₀ hi₀).le (hrp _), ← Real.rpow_mul hℓ.1.le, Real.rpow_add hℓ.1,
        mul_comm (h i₀) p]
      ring
    rw [h3]
    calc c i₀ * ℓ ^ κ i₀ * (a i₀ * ℓ ^ h i₀) ^ p
        ≤ μ.real (A i₀ ℓ) * (a i₀ * ℓ ^ h i₀) ^ p :=
          mul_le_mul_of_nonneg_right (hmℓ i₀ hi₀).1 (Real.rpow_nonneg ha0 _)
      _ ≤ ∫ ω in A i₀ ℓ, |X ℓ ω| ^ p ∂μ := h2
      _ ≤ structureFunction μ X p ℓ := h1
  have hup : structureFunction μ X p ℓ ≤
      (∑ i ∈ s, |b i| ^ p * |C i|) * ℓ ^ (κ i₀ + p * h i₀) := by
    have h1 : structureFunction μ X p ℓ ≤
        ∫ ω, ∑ i ∈ s, (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω ∂μ :=
      integral_mono hint hgi hpt
    rw [integral_finsetSum _ fun i hi => (integrable_const _).indicator (hAℓ i hi)] at h1
    refine h1.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [integral_indicator_const _ (hAℓ i hi), smul_eq_mul]
    have h3 : (|b i| * ℓ ^ h i) ^ p = |b i| ^ p * ℓ ^ (p * h i) := by
      rw [Real.mul_rpow (abs_nonneg _) (hrp _), ← Real.rpow_mul hℓ.1.le, mul_comm (h i) p]
    have h4 : μ.real (A i ℓ) ≤ |C i| * ℓ ^ κ i :=
      (hmℓ i hi).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hrp _))
    have h5 : ℓ ^ κ i * ℓ ^ (p * h i) ≤ ℓ ^ (κ i₀ + p * h i₀) := by
      rw [← Real.rpow_add hℓ.1]
      exact Real.rpow_le_rpow_of_exponent_ge hℓ.1 hℓ.2.le (hle i hi)
    have hbp : 0 ≤ |b i| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    calc μ.real (A i ℓ) * (|b i| * ℓ ^ h i) ^ p
        ≤ |C i| * ℓ ^ κ i * (|b i| ^ p * ℓ ^ (p * h i)) := by
          rw [h3]
          exact mul_le_mul_of_nonneg_right h4 (mul_nonneg hbp (hrp _))
      _ = |b i| ^ p * |C i| * (ℓ ^ κ i * ℓ ^ (p * h i)) := by ring
      _ ≤ |b i| ^ p * |C i| * ℓ ^ (κ i₀ + p * h i₀) :=
          mul_le_mul_of_nonneg_left h5 (mul_nonneg hbp (abs_nonneg _))
  exact ⟨hlow, hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hrp _))⟩

/-- **No logarithmic correction for pure power laws.**  A function with
`c' ℓ^e ≤ f ℓ ≤ C' ℓ^e` at small scales (`c' > 0`) cannot satisfy
`f ℓ / (ℓ^(3/2) |log ℓ|) → K` with `K > 0`. -/
theorem not_tendsto_log_correction_of_bounds {f : ℝ → ℝ} {e c' C' K : ℝ} (hc' : 0 < c')
    (hK : 0 < K) (hb : ∀ᶠ ℓ in 𝓝[>] 0, c' * ℓ ^ e ≤ f ℓ ∧ f ℓ ≤ C' * ℓ ^ e) :
    ¬ Tendsto (fun ℓ => f ℓ / (ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ|)) (𝓝[>] 0) (𝓝 K) := by
  intro hT
  have hlogabs : Tendsto (fun ℓ : ℝ => |Real.log ℓ|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  rcases le_or_gt (3 / 2) e with he | he
  · have h0 : Tendsto (fun ℓ : ℝ => |C'| / |Real.log ℓ|) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogabs
    obtain ⟨ℓ, h1, h2, h3, hs, hlog⟩ := ((h0.eventually (gt_mem_nhds (half_pos hK))).and
      ((hT.eventually (lt_mem_nhds (half_lt_self hK))).and
        (hb.and (eventually_small.and eventually_log_neg)))).exists
    have hla : 0 < |Real.log ℓ| := abs_pos.2 hlog.ne
    have hpos : 0 < ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ| := mul_pos (Real.rpow_pos_of_pos hs.1 _) hla
    have hfe : f ℓ ≤ |C'| * ℓ ^ (3 / 2 : ℝ) := by
      calc f ℓ ≤ C' * ℓ ^ e := h3.2
        _ ≤ |C'| * ℓ ^ e := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hs.1.le _)
        _ ≤ |C'| * ℓ ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le he) (abs_nonneg _)
    have hratio : f ℓ / (ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ|) ≤ |C'| / |Real.log ℓ| := by
      rw [div_le_div_iff₀ hpos hla]
      have := mul_le_mul_of_nonneg_right hfe hla.le
      linarith
    linarith
  · set r := 3 / 2 - e with hr
    have hr0 : 0 < r := by linarith
    have hsmall : Tendsto (fun ℓ : ℝ => ℓ ^ r * |Real.log ℓ|) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_log_mul_rpow_nhdsGT_zero hr0).abs
      rw [abs_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hℓ r), mul_comm]
    have hK2 : 0 < c' / (2 * K) := by positivity
    obtain ⟨ℓ, h1, h2, h3, hs, hlog⟩ := ((hsmall.eventually (gt_mem_nhds hK2)).and
      ((hT.eventually (gt_mem_nhds (show K < 2 * K by linarith))).and
        (hb.and (eventually_small.and eventually_log_neg)))).exists
    have hla : 0 < |Real.log ℓ| := abs_pos.2 hlog.ne
    have hℓr : 0 < ℓ ^ r := Real.rpow_pos_of_pos hs.1 r
    have hℓe : 0 < ℓ ^ e := Real.rpow_pos_of_pos hs.1 e
    have hsplit : ℓ ^ (3 / 2 : ℝ) = ℓ ^ e * ℓ ^ r := by
      rw [← Real.rpow_add hs.1, hr]
      congr 1
      ring
    have hle : c' / (ℓ ^ r * |Real.log ℓ|) ≤ f ℓ / (ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ|) := by
      rw [hsplit, div_le_div_iff₀ (mul_pos hℓr hla) (mul_pos (mul_pos hℓe hℓr) hla)]
      have := mul_le_mul_of_nonneg_right h3.1 (mul_pos hℓr hla).le
      linarith
    have hgt : 2 * K < c' / (ℓ ^ r * |Real.log ℓ|) := by
      rw [lt_div_iff₀ (mul_pos hℓr hla)]
      calc 2 * K * (ℓ ^ r * |Real.log ℓ|) < 2 * K * (c' / (2 * K)) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ = c' := by field_simp
    linarith

/-- **Finite multifractals have no logarithmic correction.**  Under the hypotheses of
`hasScalingExponent_of_finite_multifractal`, the structure function of order `p > 0` cannot
satisfy `S_p(ℓ) / (ℓ^(3/2) |log ℓ|) → K` with `K > 0`. -/
theorem finite_multifractal_not_log_corrected {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {X : ℝ → Ω → ℝ} {A : ι → ℝ → Set Ω} {κ h c C a b : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (hc : ∀ i ∈ s, 0 < c i) (ha : ∀ i ∈ s, 0 < a i)
    (hX : ∀ᶠ ℓ in 𝓝[>] 0, AEStronglyMeasurable (X ℓ) μ)
    (hA : ∀ᶠ ℓ in 𝓝[>] 0, ∀ i ∈ s, MeasurableSet (A i ℓ))
    (hmeas : ∀ᶠ ℓ in 𝓝[>] 0, ∀ i ∈ s,
      c i * ℓ ^ κ i ≤ μ.real (A i ℓ) ∧ μ.real (A i ℓ) ≤ C i * ℓ ^ κ i)
    (hamp : ∀ᶠ ℓ in 𝓝[>] 0, ∀ i ∈ s, ∀ ω ∈ A i ℓ,
      a i * ℓ ^ h i ≤ |X ℓ ω| ∧ |X ℓ ω| ≤ b i * ℓ ^ h i)
    (hzero : ∀ᶠ ℓ in 𝓝[>] 0, ∀ ω, (∀ i ∈ s, ω ∉ A i ℓ) → X ℓ ω = 0) {K : ℝ} (hK : 0 < K) :
    ¬ Tendsto (fun ℓ => structureFunction μ X p ℓ / (ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ|)) (𝓝[>] 0)
      (𝓝 K) := by
  obtain ⟨c', C', hc', -, hb⟩ := finite_multifractal_bounds hs hp hc ha hX hA hmeas hamp hzero
  exact not_tendsto_log_correction_of_bounds hc' hK hb

/-- **Local slope of a log-corrected power law.**  If `f x = A x^(3/2) (-log x + K)` near `ℓ > 0`,
with `A ≠ 0` and `-log ℓ + K > 0`, then the local slope is
`ℓ f'(ℓ) / f(ℓ) = 3/2 - 1/(-log ℓ + K)`. -/
theorem logCorrected_local_slope {f : ℝ → ℝ} {A K ℓ : ℝ} (hA : A ≠ 0) (hℓ : 0 < ℓ)
    (hK : 0 < -Real.log ℓ + K)
    (hf : ∀ᶠ x in 𝓝 ℓ, f x = A * x ^ (3 / 2 : ℝ) * (-Real.log x + K)) :
    ℓ * deriv f ℓ / f ℓ = 3 / 2 - 1 / (-Real.log ℓ + K) := by
  have hd : HasDerivAt (fun x => A * x ^ (3 / 2 : ℝ) * (-Real.log x + K))
      (A * (3 / 2 * ℓ ^ (3 / 2 - 1 : ℝ)) * (-Real.log ℓ + K) + A * ℓ ^ (3 / 2 : ℝ) * -ℓ⁻¹) ℓ :=
    ((Real.hasDerivAt_rpow_const (Or.inl hℓ.ne')).const_mul A).mul
      ((Real.hasDerivAt_log hℓ.ne').neg.add_const K)
  rw [(hd.congr_of_eventuallyEq hf).deriv, hf.self_of_nhds]
  have h1 : ℓ ^ (3 / 2 - 1 : ℝ) = ℓ ^ (3 / 2 : ℝ) / ℓ := Real.rpow_sub_one hℓ.ne' _
  have h2 : ℓ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hℓ _).ne'
  have h3 : ℓ ≠ 0 := hℓ.ne'
  have h4 : -Real.log ℓ + K ≠ 0 := hK.ne'
  rw [h1]
  field_simp
  ring

/-- **Local slope of a log-corrected power law on an interval.**  If
`f x = A x^(3/2) (-log x + K)` with `A ≠ 0` on an open interval `(a, b)` with `a ≥ 0` where
`-log x + K > 0`, then `ℓ f'(ℓ) / f(ℓ) = 3/2 - 1/(-log ℓ + K)` at every `ℓ` in the interval. -/
theorem logCorrected_local_slope_of_mem_Ioo {f : ℝ → ℝ} {A K a b : ℝ} (hA : A ≠ 0) (ha : 0 ≤ a)
    (hf : ∀ x ∈ Ioo a b, f x = A * x ^ (3 / 2 : ℝ) * (-Real.log x + K))
    (hK : ∀ x ∈ Ioo a b, 0 < -Real.log x + K) {ℓ : ℝ} (hℓ : ℓ ∈ Ioo a b) :
    ℓ * deriv f ℓ / f ℓ = 3 / 2 - 1 / (-Real.log ℓ + K) :=
  logCorrected_local_slope hA (ha.trans_lt hℓ.1) (hK ℓ hℓ)
    (Filter.eventually_of_mem (Ioo_mem_nhds hℓ.1 hℓ.2) hf)

/-! ### Exceedance probabilities with the optimal exponent -/

section Exceedance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Exceedance bound with the optimal exponent.**  Suppose that for every `p > 0` the
moments `E|X_ℓ|^p` are finite at small scales and `S_p` has scaling exponent `ζ_p`.  If the
numbers `ζ_p - p h`, `p > 0`, have least upper bound `C`, then for every `η > 0`, at small
scales, `μ {|X_ℓ| ≥ ℓ^h} ≤ ℓ^(C - η)`. -/
theorem measureReal_ge_le_of_isLUB [IsFiniteMeasure μ] {X : ℝ → Ω → ℝ} {ζ : ℝ → ℝ}
    (hint : ∀ p : ℝ, 0 < p → ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ p) μ)
    (hζ : ∀ p, 0 < p → HasScalingExponent (structureFunction μ X p) (ζ p)) {h C : ℝ}
    (hC : IsLUB ((fun p => ζ p - p * h) '' Ioi 0) C) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ℓ in 𝓝[>] 0, μ.real {ω | ℓ ^ h ≤ |X ℓ ω|} ≤ ℓ ^ (C - η) := by
  obtain ⟨_, ⟨p, hp, rfl⟩, hlt, -⟩ := hC.exists_between (sub_lt_self C (half_pos hη))
  have hlt' : C - η / 2 < ζ p - p * h := hlt
  filter_upwards [measureReal_ge_le_of_hasScalingExponent hp (hint p hp) (hζ p hp) h
    (half_pos hη), eventually_small] with ℓ h1 hs
  exact h1.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (by linarith))

/-- **Exceedance bound with the optimal exponent, supremum form.**  If the numbers `ζ_p - p h`,
`p > 0`, are bounded above, then for every `η > 0`, at small scales,
`μ {|X_ℓ| ≥ ℓ^h} ≤ ℓ^(sup_p (ζ_p - p h) - η)`. -/
theorem measureReal_ge_le_of_bddAbove [IsFiniteMeasure μ] {X : ℝ → Ω → ℝ} {ζ : ℝ → ℝ}
    (hint : ∀ p : ℝ, 0 < p → ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ p) μ)
    (hζ : ∀ p, 0 < p → HasScalingExponent (structureFunction μ X p) (ζ p)) {h : ℝ}
    (hbdd : BddAbove ((fun p => ζ p - p * h) '' Ioi 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ℓ in 𝓝[>] 0,
      μ.real {ω | ℓ ^ h ≤ |X ℓ ω|} ≤ ℓ ^ (sSup ((fun p => ζ p - p * h) '' Ioi 0) - η) :=
  measureReal_ge_le_of_isLUB hint hζ
    (isLUB_csSup ⟨_, mem_image_of_mem _ (mem_Ioi.2 one_pos)⟩ hbdd) hη

/-- **Exceedance probabilities decay faster than any power** when the numbers `ζ_p - p h`,
`p > 0`, are not bounded above: for every `N`, at small scales, `μ {|X_ℓ| ≥ ℓ^h} ≤ ℓ^N`. -/
theorem measureReal_ge_le_of_not_bddAbove [IsFiniteMeasure μ] {X : ℝ → Ω → ℝ} {ζ : ℝ → ℝ}
    (hint : ∀ p : ℝ, 0 < p → ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ p) μ)
    (hζ : ∀ p, 0 < p → HasScalingExponent (structureFunction μ X p) (ζ p)) {h : ℝ}
    (hnb : ¬ BddAbove ((fun p => ζ p - p * h) '' Ioi 0)) (N : ℝ) :
    ∀ᶠ ℓ in 𝓝[>] 0, μ.real {ω | ℓ ^ h ≤ |X ℓ ω|} ≤ ℓ ^ N := by
  obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := not_bddAbove_iff.1 hnb (N + 1)
  have hlt' : N + 1 < ζ p - p * h := hlt
  filter_upwards [measureReal_ge_le_of_hasScalingExponent hp (hint p hp) (hζ p hp) h one_pos,
    eventually_small] with ℓ h1 hs
  exact h1.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (by linarith))

end Exceedance

end Intermittency
