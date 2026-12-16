/-
Intermittency/Complements.lean

Consequences of the main results that the running text of the paper states: moments of the sign
factor, the sawtooth at time `t`, shocks, tails, flux bounds and two-separation slopes.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Supplement
public import Intermittency.TailLaw
public import Intermittency.Burgers.BreakingTime

/-!
# Complements to the main results

This file proves short consequences of the main results that the running text of the paper
uses without a separate statement.

* **Moments of the sign factor.**  `integral_signVariable_sq`: `E Z² = 2` for every `s`.  The
  law and the third moment `-2 s` hold for `|s| ≤ 1` (`integral_comp_signVariable_of_abs_le`,
  `integral_signVariable_cube_of_abs_le`), and then the skewness is `-s / √2`
  (`skewness_signVariable`).
* **The sawtooth at time `t`.**  Structure functions scale as `|c|^p` under `u ↦ c u`
  (`structureFunction_increment_const_mul`, `structureFunction_increment_div_const`).  For
  `u = w / t` with `t > 0`, `S_1(ℓ)/ℓ → 2/t` and `S_p(ℓ)/ℓ → t^(-p)` for `p > 1`
  (`tendsto_sawtooth_div_const_one_div`, `tendsto_sawtooth_div_const_div`, and
  `tendsto_burgersSawtooth_one_div`, `tendsto_burgersSawtooth_div` for the Burgers sawtooth).
* **A shock concentrates the third moment.**  On `(x₀ - ℓ, x₀)` the increment is at most `-J`
  (`HasShock.increment_le`, `HasShock.rpow_le_abs_increment`); for a periodic bounded velocity a
  set of measure `ℓ` in the unit cell carries at least `J³ ℓ` of `S_3`
  (`HasShock.exists_flux_concentration`), so that `ζ_p ≤ 1` for `p ≥ 3`
  (`HasShock.scalingExponent_le_one`).
* **The exact tail of the constructed increments.**
  `P(|X_ℓ| ≥ y) = (2/3) T_ℓ(y/A) + (1/3) T_ℓ(y/(2A))` (`tail_realization_eq`).
* **Flux bounds.**  A normalised flux `E X_ℓ³ / ℓ → L ≠ 0` gives the flux bound with
  `c = |L|/2` (`eventually_mul_le_abs_of_tendsto_div`, `flux_bound_of_tendsto`,
  `HasExponents.three_le_one_of_tendsto_flux`).  Sets that carry `c ℓ` of an `S_3 ≤ C₃ ℓ` carry
  at least the fraction `c / C₃` of it
  (`eventually_div_le_setIntegral_div_structureFunction`).
* **Two-separation slopes.**  From `f ℓ / ℓ^α → L ≠ 0`: `f (r ℓ) / f ℓ → r^α` and
  `log (f (r ℓ) / f ℓ) / log r → α` (`tendsto_div_comp_mul_of_tendsto_div_rpow`,
  `tendsto_two_scale_slope_of_tendsto_div_rpow`).  At the breaking time the slope tends to
  `1 + p/3` for `p > 3/2` (`PreshockData.tendsto_structureFunction_ratio`,
  `PreshockData.tendsto_two_scale_slope`), and at each small separation it is continuous in time
  through the breaking time (`PreshockData.two_scale_slope_continuous_in_time`).
* **Positivity under the flux bound.**  `eventually_not_ae_zero_of_flux`,
  `eventually_structureFunction_pos_of_flux`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### Moments of the sign factor -/

/-- The law of the sign variable for `|s| ≤ 1`: it takes the values `-2`, `2`, `1`, `-1` with
probabilities `(1 + s) / 6`, `(1 - s) / 6`, `(1 + s) / 3`, `(1 - s) / 3`. -/
theorem integral_comp_signVariable_of_abs_le (F : ℝ → ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    ∫ v in (0 : ℝ)..1, F (signVariable s v) =
      (1 + s) / 6 * F (-2) + (1 - s) / 6 * F 2 + (1 + s) / 3 * F 1 + (1 - s) / 3 * F (-1) := by
  obtain ⟨hs0, hs1⟩ := abs_le.mp hs
  have h01 : (0 : ℝ) ≤ (1 + s) / 6 := by linarith
  have h12 : (1 + s) / 6 ≤ 1 / 3 := by linarith
  have h23 : (1 / 3 : ℝ) ≤ (2 + s) / 3 := by linarith
  have h34 : (2 + s) / 3 ≤ 1 := by linarith
  have hA : EqOn (fun _ : ℝ => F (-2)) (fun v => F (signVariable s v))
      (uIoo 0 ((1 + s) / 6)) := by
    intro v hv
    rw [uIoo_of_le h01] at hv
    have h1 : v ≤ 1 / 3 := hv.2.le.trans h12
    have h2 : v ≤ (1 + s) / 6 := hv.2.le
    simp only [signVariable, h1, h2, ↓reduceIte]
  have hB : EqOn (fun _ : ℝ => F 2) (fun v => F (signVariable s v))
      (uIoo ((1 + s) / 6) (1 / 3)) := by
    intro v hv
    rw [uIoo_of_le h12] at hv
    have h1 : v ≤ 1 / 3 := hv.2.le
    have h2 : ¬ v ≤ (1 + s) / 6 := not_le.mpr hv.1
    simp only [signVariable, h1, h2, ↓reduceIte]
  have hC : EqOn (fun _ : ℝ => F 1) (fun v => F (signVariable s v))
      (uIoo (1 / 3) ((2 + s) / 3)) := by
    intro v hv
    rw [uIoo_of_le h23] at hv
    have h1 : ¬ v ≤ 1 / 3 := not_le.mpr hv.1
    have h2 : v ≤ (2 + s) / 3 := hv.2.le
    simp only [signVariable, h1, h2, ↓reduceIte]
  have hD : EqOn (fun _ : ℝ => F (-1)) (fun v => F (signVariable s v))
      (uIoo ((2 + s) / 3) 1) := by
    intro v hv
    rw [uIoo_of_le h34] at hv
    have h1 : ¬ v ≤ 1 / 3 := not_le.mpr (lt_of_le_of_lt h23 hv.1)
    have h2 : ¬ v ≤ (2 + s) / 3 := not_le.mpr hv.1
    simp only [signVariable, h1, h2, ↓reduceIte]
  have hIA : IntervalIntegrable (fun v => F (signVariable s v)) volume 0 ((1 + s) / 6) :=
    intervalIntegrable_const.congr_uIoo hA
  have hIB : IntervalIntegrable (fun v => F (signVariable s v)) volume ((1 + s) / 6) (1 / 3) :=
    intervalIntegrable_const.congr_uIoo hB
  have hIC : IntervalIntegrable (fun v => F (signVariable s v)) volume (1 / 3) ((2 + s) / 3) :=
    intervalIntegrable_const.congr_uIoo hC
  have hID : IntervalIntegrable (fun v => F (signVariable s v)) volume ((2 + s) / 3) 1 :=
    intervalIntegrable_const.congr_uIoo hD
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hIA.trans hIB).trans hIC) hID,
    ← intervalIntegral.integral_add_adjacent_intervals (hIA.trans hIB) hIC,
    ← intervalIntegral.integral_add_adjacent_intervals hIA hIB,
    ← intervalIntegral.integral_congr_uIoo hA, ← intervalIntegral.integral_congr_uIoo hB,
    ← intervalIntegral.integral_congr_uIoo hC, ← intervalIntegral.integral_congr_uIoo hD]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The second moment of the sign variable is `2` for every `s`. -/
theorem integral_signVariable_sq (s : ℝ) : ∫ v in (0 : ℝ)..1, signVariable s v ^ 2 = 2 := by
  have h : ∀ v, signVariable s v ^ 2 = |signVariable s v| ^ (2 : ℝ) := fun v => by
    rw [Real.rpow_two, sq_abs]
  simp_rw [h]
  rw [integral_abs_signVariable_rpow, Real.rpow_two]
  norm_num

/-- The third moment of the sign variable is `-2 s` for `|s| ≤ 1`. -/
theorem integral_signVariable_cube_of_abs_le {s : ℝ} (hs : |s| ≤ 1) :
    ∫ v in (0 : ℝ)..1, signVariable s v ^ 3 = -(2 * s) := by
  have h := integral_comp_signVariable_of_abs_le (fun w => w ^ 3) hs
  rw [h]
  ring

/-- **Skewness of the sign factor.**  For `|s| ≤ 1` the sign variable has skewness
`E Z³ / (E Z²)^(3/2) = -s / √2`.  (For `s > 1` the third moment is `-2`, not `-2 s`, so the
hypothesis is needed.) -/
theorem skewness_signVariable {s : ℝ} (hs : |s| ≤ 1) :
    (∫ v in (0 : ℝ)..1, signVariable s v ^ 3) /
        (∫ v in (0 : ℝ)..1, signVariable s v ^ 2) ^ (3 / 2 : ℝ) = -s / Real.sqrt 2 := by
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rw [integral_signVariable_cube_of_abs_le hs, integral_signVariable_sq, h2,
    div_eq_div_iff (mul_ne_zero two_ne_zero hs2) hs2]
  ring

/-! ### The sawtooth at time `t` -/

/-- Structure functions of `c u` are `|c|^p` times those of `u`. -/
theorem structureFunction_increment_const_mul (μ : Measure ℝ) (u : ℝ → ℝ) (c p ℓ : ℝ) :
    structureFunction μ (increment fun x => c * u x) p ℓ =
      |c| ^ p * structureFunction μ (increment u) p ℓ := by
  have h : ∀ x, |increment (fun x => c * u x) ℓ x| ^ p = |c| ^ p * |increment u ℓ x| ^ p :=
    fun x => by
      simp only [increment]
      rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  simp only [structureFunction, absMoment, h, integral_const_mul]

/-- Structure functions of `u / t` are `|t|^(-p)` times those of `u`. -/
theorem structureFunction_increment_div_const (μ : Measure ℝ) (u : ℝ → ℝ) (t p ℓ : ℝ) :
    structureFunction μ (increment fun x => u x / t) p ℓ =
      |t| ^ (-p) * structureFunction μ (increment u) p ℓ := by
  have h : (fun x => u x / t) = fun x => t⁻¹ * u x := funext fun x => div_eq_inv_mul _ _
  rw [h, structureFunction_increment_const_mul, abs_inv, Real.inv_rpow (abs_nonneg t),
    Real.rpow_neg (abs_nonneg t)]

/-- For the sawtooth velocity `u = w / t` at time `t > 0`, `S_1(ℓ) / ℓ → 2 / t`. -/
theorem tendsto_sawtooth_div_const_one_div {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment fun x => sawtooth x / t) 1 ℓ / ℓ)
      (𝓝[>] 0) (𝓝 (2 / t)) := by
  have h := tendsto_sawtooth_one_div.const_mul t⁻¹
  rw [← div_eq_inv_mul] at h
  refine h.congr fun ℓ => ?_
  rw [structureFunction_increment_div_const, abs_of_pos ht, Real.rpow_neg_one, mul_div_assoc]

/-- For the sawtooth velocity `u = w / t` at time `t > 0` and `p > 1`,
`S_p(ℓ) / ℓ → t^(-p)`. -/
theorem tendsto_sawtooth_div_const_div {t p : ℝ} (ht : 0 < t) (hp : 1 < p) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment fun x => sawtooth x / t) p ℓ / ℓ)
      (𝓝[>] 0) (𝓝 (t ^ (-p))) := by
  have h := (tendsto_sawtooth_div hp).const_mul (t ^ (-p))
  rw [mul_one] at h
  refine h.congr fun ℓ => ?_
  rw [structureFunction_increment_div_const, abs_of_pos ht, mul_div_assoc]

/-- The Burgers sawtooth `burgersSawtooth t = w / t` at time `t > 0` has `S_1(ℓ) / ℓ → 2 / t`. -/
theorem tendsto_burgersSawtooth_one_div {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment (burgersSawtooth t)) 1 ℓ / ℓ)
      (𝓝[>] 0) (𝓝 (2 / t)) :=
  tendsto_sawtooth_div_const_one_div ht

/-- The Burgers sawtooth at time `t > 0` has `S_p(ℓ) / ℓ → t^(-p)` for `p > 1`. -/
theorem tendsto_burgersSawtooth_div {t p : ℝ} (ht : 0 < t) (hp : 1 < p) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment (burgersSawtooth t)) p ℓ / ℓ)
      (𝓝[>] 0) (𝓝 (t ^ (-p))) :=
  tendsto_sawtooth_div_const_div ht hp

/-! ### A shock concentrates the third moment -/

/-- **Increments across a shock.**  If `ℓ < r`, every `x` with `x < x₀ < x + ℓ` has
`δ_ℓ u (x) ≤ -J`. -/
theorem HasShock.increment_le {u : ℝ → ℝ} {x₀ J r ℓ x : ℝ} (hshock : HasShock u x₀ J r)
    (hℓr : ℓ < r) (hx : x ∈ Ioo (x₀ - ℓ) x₀) : increment u ℓ x ≤ -J :=
  hshock x (x + ℓ) (by linarith [hx.1]) hx.2 (by linarith [hx.1]) (by linarith [hx.2])

/-- Across a shock of size `J ≥ 0`, `J^p ≤ |δ_ℓ u (x)|^p` for `p ≥ 0` and `x ∈ (x₀ - ℓ, x₀)`. -/
theorem HasShock.rpow_le_abs_increment {u : ℝ → ℝ} {x₀ J r ℓ x : ℝ}
    (hshock : HasShock u x₀ J r) (hJ : 0 ≤ J) (hℓr : ℓ < r) (hx : x ∈ Ioo (x₀ - ℓ) x₀) {p : ℝ}
    (hp : 0 ≤ p) : J ^ p ≤ |increment u ℓ x| ^ p := by
  refine Real.rpow_le_rpow hJ ?_ hp
  have h := hshock.increment_le hℓr hx
  rw [le_abs]
  right
  linarith

/-- A shock of a `1`-periodic velocity is repeated at every integer translate. -/
theorem HasShock.sub_int {u : ℝ → ℝ} {x₀ J r : ℝ} (hshock : HasShock u x₀ J r)
    (hper : Function.Periodic u 1) (n : ℤ) : HasShock u (x₀ - (n : ℝ)) J r := by
  intro a b ha1 ha2 hb1 hb2
  have hn : ∀ x, u (x + n) = u x := fun x => by
    simpa only [mul_one] using hper.int_mul n x
  have h := hshock (a + n) (b + n) (by linarith) (by linarith) (by linarith) (by linarith)
  rwa [hn, hn] at h

/-- The measure of an interval inside the unit cell is its length. -/
theorem unitMeasure_real_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitMeasure.real (Ioo a b) = b - a := by
  have hsub : Ioo a b ⊆ Ioc (0 : ℝ) 1 := fun x hx => ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
  rw [unitMeasure, measureReal_restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub,
    Real.volume_real_Ioo_of_le hab]

/-- A shock at `x₀ ≤ 1` of a measurable bounded velocity puts at least `J^p ℓ` of `S_p(ℓ)` on
the interval `(x₀ - ℓ, x₀)` of length `ℓ`, for `0 ≤ ℓ < r` with `ℓ ≤ x₀`. -/
theorem HasShock.rpow_mul_le_setIntegral {u : ℝ → ℝ} (hu : Measurable u) {U : ℝ}
    (hU : ∀ x, |u x| ≤ U) {x₀ J r : ℝ} (hshock : HasShock u x₀ J r) (hJ : 0 ≤ J) {ℓ p : ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓr : ℓ < r) (hℓx : ℓ ≤ x₀) (hx₀ : x₀ ≤ 1) (hp : 0 ≤ p) :
    J ^ p * ℓ ≤ ∫ x in Ioo (x₀ - ℓ) x₀, |increment u ℓ x| ^ p ∂unitMeasure := by
  have hint : Integrable (fun x => |increment u ℓ x| ^ p) unitMeasure :=
    integrable_abs_rpow_of_bounded (measurable_increment hu ℓ).aestronglyMeasurable hp
      (ae_of_all _ (abs_increment_le hU ℓ))
  have h1 := setIntegral_mono_on (integrable_const (J ^ p)).integrableOn hint.integrableOn
    measurableSet_Ioo fun x hx => hshock.rpow_le_abs_increment hJ hℓr hx hp
  rw [setIntegral_const, smul_eq_mul, unitMeasure_real_Ioo (by linarith) (by linarith) hx₀,
    sub_sub_cancel, mul_comm ℓ (J ^ p)] at h1
  exact h1

/-- **A shock gives concentrated third moments.**  Let `u` be measurable, bounded and
`1`-periodic with a shock of size `J > 0` and range `r > 0`.  For small `ℓ > 0` the translate
`A ℓ` of `(x₀ - ℓ, x₀)` into the unit cell has measure `ℓ` and carries at least `J³ ℓ` of the
third-order structure function. -/
theorem HasShock.exists_flux_concentration {u : ℝ → ℝ} (hu : Measurable u) {U : ℝ}
    (hU : ∀ x, |u x| ≤ U) (hper : Function.Periodic u 1) {x₀ J r : ℝ}
    (hshock : HasShock u x₀ J r) (hJ : 0 < J) (hr : 0 < r) :
    ∃ A : ℝ → Set ℝ, (∀ ℓ, MeasurableSet (A ℓ)) ∧ ∀ᶠ ℓ in 𝓝[>] 0, A ℓ ⊆ Ioc 0 1 ∧
      unitMeasure.real (A ℓ) = ℓ ∧
      J ^ 3 * ℓ ≤ ∫ x in A ℓ, |increment u ℓ x| ^ (3 : ℝ) ∂unitMeasure := by
  obtain ⟨x₁, hx₁, hshock₁⟩ : ∃ x₁ ∈ Ioc (0 : ℝ) 1, HasShock u x₁ J r := by
    refine ⟨x₀ - toIocDiv (zero_lt_one' ℝ) 0 x₀, ?_, hshock.sub_int hper _⟩
    have h := toIocMod_mem_Ioc (zero_lt_one' ℝ) 0 x₀
    rwa [← self_sub_toIocDiv_zsmul, zsmul_one, zero_add] at h
  refine ⟨fun ℓ => Ioo (x₁ - ℓ) x₁, fun ℓ => measurableSet_Ioo, ?_⟩
  filter_upwards [eventually_lt_of_pos (lt_min hr hx₁.1)] with ℓ hℓ
  have hℓr : ℓ < r := hℓ.2.trans_le (min_le_left _ _)
  have hℓx : ℓ < x₁ := hℓ.2.trans_le (min_le_right _ _)
  refine ⟨fun x hx => ⟨by linarith [hx.1], hx.2.le.trans hx₁.2⟩, ?_, ?_⟩
  · rw [unitMeasure_real_Ioo (by linarith) (by linarith) hx₁.2]
    ring
  · have h := hshock₁.rpow_mul_le_setIntegral hu hU hJ.le hℓ.1.le hℓr hℓx.le hx₁.2
      (p := 3) (by norm_num)
    rwa [show J ^ (3 : ℝ) = J ^ 3 by rw [← Real.rpow_natCast]; norm_num] at h

/-- **A shock bounds the exponents of order `p ≥ 3` by `1`.**  Under the hypotheses of
`HasShock.exists_flux_concentration`, the concentration bound
`scalingExponent_le_of_flux_concentration` with `κ = 1` gives `ζ_p ≤ 1` for every `p ≥ 3`. -/
theorem HasShock.scalingExponent_le_one {u : ℝ → ℝ} (hu : Measurable u) {U : ℝ}
    (hU : ∀ x, |u x| ≤ U) (hper : Function.Periodic u 1) {x₀ J r : ℝ}
    (hshock : HasShock u x₀ J r) (hJ : 0 < J) (hr : 0 < r) {p ζp : ℝ} (hp : 3 ≤ p)
    (hζ : HasScalingExponent (structureFunction unitMeasure (increment u) p) ζp) : ζp ≤ 1 := by
  obtain ⟨A, -, hA⟩ := hshock.exists_flux_concentration hu hU hper hJ hr
  have h := scalingExponent_le_of_flux_concentration (μ := unitMeasure) (X := increment u)
    (A := A) (κ := 1) (C := 1) hp (pow_pos hJ 3) one_pos
    (Eventually.of_forall fun ℓ => (measurable_increment hu ℓ).aestronglyMeasurable)
    (Eventually.of_forall fun ℓ => integrable_abs_rpow_of_bounded
      (measurable_increment hu ℓ).aestronglyMeasurable (by linarith)
      (ae_of_all _ (abs_increment_le hU ℓ)))
    (hA.mono fun ℓ hℓ => by rw [Real.rpow_one, one_mul]; exact hℓ.2.1.le)
    (hA.mono fun ℓ hℓ => hℓ.2.2) hζ
  linarith

/-! ### The exact tail of the constructed increments -/

/-- **Exact tail of the constructed increments.**  For `A > 0` and `ℓ ≥ 0`, the increment
`X_ℓ = A Y_ℓ Z` of the realisation theorem satisfies, for every `y`,
`P(|X_ℓ| ≥ y) = (2/3) T_ℓ(y/A) + (1/3) T_ℓ(y/(2A))` with `T_ℓ(y) = P(Y_ℓ ≥ y)`. -/
theorem tail_realization_eq {ζ : ℝ → ℝ} {A ℓ : ℝ} (hA : 0 < A) (hℓ : 0 ≤ ℓ) (y : ℝ) :
    squareMeasure.real {z | y ≤ |realization ζ A ℓ z|} =
      2 / 3 * unitMeasure.real {v | y / A ≤ profile ζ ℓ v} +
        1 / 3 * unitMeasure.real {v | y / (2 * A) ≤ profile ζ ℓ v} := by
  have h2A : 0 < 2 * A := mul_pos two_pos hA
  have hT : MeasurableSet ((univ : Set ℝ) ×ˢ Iic (1 / 3 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Iic
  have h1 : {z : ℝ × ℝ | y ≤ |realization ζ A ℓ z|} ∩ ((univ : Set ℝ) ×ˢ Iic (1 / 3 : ℝ)) =
      {v | y / (2 * A) ≤ profile ζ ℓ v} ×ˢ Iic (1 / 3 : ℝ) := by
    ext z
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_Iic,
      abs_realization hA.le hℓ, abs_signVariable]
    constructor
    · rintro ⟨h, hz⟩
      rw [ite_eq_left hz] at h
      refine ⟨?_, hz⟩
      rw [div_le_iff₀ h2A]
      exact h.trans_eq (by ring)
    · rintro ⟨h, hz⟩
      rw [div_le_iff₀ h2A] at h
      refine ⟨?_, hz⟩
      rw [ite_eq_left hz]
      exact h.trans_eq (by ring)
  have h2 : {z : ℝ × ℝ | y ≤ |realization ζ A ℓ z|} \ ((univ : Set ℝ) ×ˢ Iic (1 / 3 : ℝ)) =
      {v | y / A ≤ profile ζ ℓ v} ×ˢ Ioi (1 / 3 : ℝ) := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_Iic, mem_Ioi,
      not_le, abs_realization hA.le hℓ, abs_signVariable]
    constructor
    · rintro ⟨h, hz⟩
      rw [ite_eq_right (not_le.mpr hz)] at h
      refine ⟨?_, hz⟩
      rw [div_le_iff₀ hA]
      exact h.trans_eq (by ring)
    · rintro ⟨h, hz⟩
      rw [div_le_iff₀ hA] at h
      refine ⟨?_, hz⟩
      rw [ite_eq_right (not_le.mpr hz)]
      exact h.trans_eq (by ring)
  have hI : unitMeasure.real (Iic (1 / 3 : ℝ)) = 1 / 3 := by
    have hset : Iic (1 / 3 : ℝ) ∩ Ioc 0 1 = Ioc 0 (1 / 3) := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, by linarith⟩
    rw [unitMeasure, measureReal_restrict_apply measurableSet_Iic, hset,
      Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have hO : unitMeasure.real (Ioi (1 / 3 : ℝ)) = 2 / 3 := by
    have hset : Ioi (1 / 3 : ℝ) ∩ Ioc 0 1 = Ioc (1 / 3) 1 := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith, h2⟩
    rw [unitMeasure, measureReal_restrict_apply measurableSet_Ioi, hset,
      Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num
  have hsq : ∀ s t : Set ℝ, squareMeasure.real (s ×ˢ t) = unitMeasure.real s * unitMeasure.real t :=
    fun s t => measureReal_prod_prod s t
  rw [← measureReal_inter_add_sdiff (μ := squareMeasure)
      (s := {z : ℝ × ℝ | y ≤ |realization ζ A ℓ z|}) hT, h1, h2, hsq, hsq, hI, hO]
  ring

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Flux bounds -/

/-- If `f ℓ / ℓ → L ≠ 0` as `ℓ → 0⁺`, then `|L| / 2 · ℓ ≤ |f ℓ|` for small `ℓ`. -/
theorem eventually_mul_le_abs_of_tendsto_div {f : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (h : Tendsto (fun ℓ => f ℓ / ℓ) (𝓝[>] 0) (𝓝 L)) :
    ∀ᶠ ℓ in 𝓝[>] 0, |L| / 2 * ℓ ≤ |f ℓ| := by
  have hL' : 0 < |L| := abs_pos.2 hL
  filter_upwards [h.abs.eventually (lt_mem_nhds (half_lt_self hL')), self_mem_nhdsWithin]
    with ℓ h1 h2
  have hℓ : 0 < ℓ := h2
  rw [abs_div, abs_of_pos hℓ, lt_div_iff₀ hℓ] at h1
  exact h1.le

/-- **Flux bound from a normalised flux.**  If `E X_ℓ³ / ℓ → L ≠ 0` as `ℓ → 0⁺`, then the
flux bound `c ℓ ≤ |E X_ℓ³|` of `HasExponents.three_le_one_of_flux` holds at small scales with
`c = |L| / 2 > 0`. -/
theorem flux_bound_of_tendsto {X : ℝ → Ω → ℝ} {L : ℝ} (hL : L ≠ 0)
    (h : Tendsto (fun ℓ => (∫ ω, X ℓ ω ^ 3 ∂μ) / ℓ) (𝓝[>] 0) (𝓝 L)) :
    0 < |L| / 2 ∧ ∀ᶠ ℓ in 𝓝[>] 0, |L| / 2 * ℓ ≤ |∫ ω, X ℓ ω ^ 3 ∂μ| :=
  ⟨half_pos (abs_pos.2 hL), eventually_mul_le_abs_of_tendsto_div hL h⟩

/-- A normalised flux `E X_ℓ³ / ℓ → L ≠ 0` gives `ζ 3 ≤ 1`. -/
theorem HasExponents.three_le_one_of_tendsto_flux {X : ℝ → Ω → ℝ} {ζ : ℝ → ℝ}
    (h : HasExponents μ X ζ) {L : ℝ} (hL : L ≠ 0)
    (hlim : Tendsto (fun ℓ => (∫ ω, X ℓ ω ^ 3 ∂μ) / ℓ) (𝓝[>] 0) (𝓝 L)) : ζ 3 ≤ 1 :=
  h.three_le_one_of_flux (flux_bound_of_tendsto hL hlim).1 (flux_bound_of_tendsto hL hlim).2

/-- **Fraction of the third moment on the concentration sets.**  If the sets `A ℓ` carry
`∫_{A ℓ} |X_ℓ|³ ≥ c ℓ` and `S_3(ℓ) ≤ C₃ ℓ` with `c, C₃ > 0`, and `|X_ℓ|³` is integrable, then at
small scales the sets carry at least the fraction `c / C₃` of `S_3(ℓ)`.  (Without the
integrability hypothesis the statement fails: the Bochner integral of a non-integrable function
is `0`.) -/
theorem eventually_div_le_setIntegral_div_structureFunction {X : ℝ → Ω → ℝ} {A : ℝ → Set Ω}
    {c C₃ : ℝ} (hc : 0 < c) (hC₃ : 0 < C₃)
    (hint : ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ (3 : ℝ)) μ)
    (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ ∫ ω in A ℓ, |X ℓ ω| ^ (3 : ℝ) ∂μ)
    (h3 : ∀ᶠ ℓ in 𝓝[>] 0, structureFunction μ X 3 ℓ ≤ C₃ * ℓ) :
    ∀ᶠ ℓ in 𝓝[>] 0,
      c / C₃ ≤ (∫ ω in A ℓ, |X ℓ ω| ^ (3 : ℝ) ∂μ) / structureFunction μ X 3 ℓ := by
  filter_upwards [hint, hflux, h3, self_mem_nhdsWithin] with ℓ hi hf hs hℓ
  have hℓ0 : 0 < ℓ := hℓ
  have hle : ∫ ω in A ℓ, |X ℓ ω| ^ (3 : ℝ) ∂μ ≤ structureFunction μ X 3 ℓ :=
    setIntegral_le_integral hi (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
  have hS : 0 < structureFunction μ X 3 ℓ := by
    have := mul_pos hc hℓ0
    linarith
  rw [div_le_div_iff₀ hC₃ hS]
  calc c * structureFunction μ X 3 ℓ ≤ c * (C₃ * ℓ) := by gcongr
    _ = C₃ * (c * ℓ) := by ring
    _ ≤ C₃ * ∫ ω in A ℓ, |X ℓ ω| ^ (3 : ℝ) ∂μ := by gcongr
    _ = (∫ ω in A ℓ, |X ℓ ω| ^ (3 : ℝ) ∂μ) * C₃ := by ring

/-! ### Positivity under the flux bound -/

/-- Under the flux bound `c ℓ ≤ |E X_ℓ³|` with `c > 0`, the increments are not almost
everywhere zero at small scales. -/
theorem eventually_not_ae_zero_of_flux {X : ℝ → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ ω, X ℓ ω ^ 3 ∂μ|) :
    ∀ᶠ ℓ in 𝓝[>] 0, ¬ X ℓ =ᵐ[μ] 0 := by
  filter_upwards [hflux, self_mem_nhdsWithin] with ℓ h hℓ
  intro hX
  have hℓ0 : 0 < ℓ := hℓ
  have h0 : ∫ ω, X ℓ ω ^ 3 ∂μ = 0 := by
    have hae : (fun ω => X ℓ ω ^ 3) =ᵐ[μ] 0 := hX.mono fun ω hω => by simp [hω]
    rw [integral_congr_ae hae]
    simp
  rw [h0, abs_zero] at h
  linarith [mul_pos hc hℓ0]

/-- **Positivity of the structure functions under the flux bound.**  For a family with the flux
bound `c ℓ ≤ |E X_ℓ³|`, `c > 0`, that is almost everywhere strongly measurable and bounded at
small scales, `S_p(ℓ) > 0` for every `p ≥ 0` at all small scales. -/
theorem eventually_structureFunction_pos_of_flux [IsFiniteMeasure μ] {X : ℝ → Ω → ℝ} {c M : ℝ}
    (hc : 0 < c) (hX : ∀ᶠ ℓ in 𝓝[>] 0, AEStronglyMeasurable (X ℓ) μ)
    (hbdd : ∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂μ, |X ℓ ω| ≤ M)
    (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ ω, X ℓ ω ^ 3 ∂μ|) :
    ∀ᶠ ℓ in 𝓝[>] 0, ∀ p : ℝ, 0 ≤ p → 0 < structureFunction μ X p ℓ := by
  filter_upwards [hX, hbdd, eventually_not_ae_zero_of_flux hc hflux] with ℓ h1 h2 h3 p hp
  exact absMoment_pos h3 (integrable_abs_rpow_of_bounded h1 hp h2)

end Moments

/-! ### Two-separation slopes -/

/-- The map `ℓ ↦ r ℓ` with `r > 0` preserves the filter `ℓ → 0⁺`. -/
theorem tendsto_const_mul_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ℓ : ℝ => r * ℓ) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ℓ hℓ => ?_⟩
  · have h : Tendsto (fun ℓ : ℝ => r * ℓ) (𝓝 0) (𝓝 (r * 0)) := (continuous_const_mul r).tendsto 0
    rw [mul_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  · exact mul_pos hr hℓ

/-- **Ratio at two separations.**  If `f ℓ / ℓ^α → L ≠ 0` as `ℓ → 0⁺`, then
`f (r ℓ) / f ℓ → r^α` for every `r > 0`. -/
theorem tendsto_div_comp_mul_of_tendsto_div_rpow {f : ℝ → ℝ} {α L r : ℝ} (hL : L ≠ 0)
    (hr : 0 < r) (h : Tendsto (fun ℓ => f ℓ / ℓ ^ α) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ℓ => f (r * ℓ) / f ℓ) (𝓝[>] 0) (𝓝 (r ^ α)) := by
  have h1 : Tendsto (fun ℓ => f (r * ℓ) / (r * ℓ) ^ α) (𝓝[>] 0) (𝓝 L) :=
    h.comp (tendsto_const_mul_nhdsGT_zero hr)
  have h2 := (h1.div h hL).mul_const (r ^ α)
  rw [div_self hL, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have hℓ0 : 0 < ℓ := hℓ
  have hra : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have hℓa : 0 < ℓ ^ α := Real.rpow_pos_of_pos hℓ0 α
  simp only [Pi.div_apply]
  rw [Real.mul_rpow hr.le hℓ0.le]
  rcases eq_or_ne (f ℓ) 0 with hf | hf
  · simp [hf]
  · field_simp

/-- **Two-separation slope.**  If `f ℓ / ℓ^α → L ≠ 0` as `ℓ → 0⁺`, then for every `r > 0`,
`r ≠ 1`, the slope `log (f (r ℓ) / f ℓ) / log r` fitted at the separations `ℓ` and `r ℓ` tends
to `α`. -/
theorem tendsto_two_scale_slope_of_tendsto_div_rpow {f : ℝ → ℝ} {α L r : ℝ} (hL : L ≠ 0)
    (hr : 0 < r) (hr1 : r ≠ 1) (h : Tendsto (fun ℓ => f ℓ / ℓ ^ α) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ℓ => Real.log (f (r * ℓ) / f ℓ) / Real.log r) (𝓝[>] 0) (𝓝 α) := by
  have h1 := ((tendsto_div_comp_mul_of_tendsto_div_rpow hL hr h).log
    (Real.rpow_pos_of_pos hr α).ne').div_const (Real.log r)
  rwa [Real.log_rpow hr, mul_div_cancel_right₀ α (Real.log_ne_zero_of_pos_of_ne_one hr hr1)]
    at h1

/-- **Ratio at two separations at the breaking time.**  Under nondegenerate compression, for
`p > 3/2` and `r > 0`, the structure functions of the velocity at the breaking time satisfy
`S_p(r ℓ) / S_p(ℓ) → r^(1 + p/3)` as `ℓ → 0⁺`. -/
theorem PreshockData.tendsto_structureFunction_ratio {ψ : ℝ → ℝ} {m : ℝ}
    (h : PreshockData ψ m) {p r : ℝ} (hp : 3 / 2 < p) (hr : 0 < r) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment (breakingVelocity ψ m)) p (r * ℓ) /
        structureFunction unitMeasure (increment (breakingVelocity ψ m)) p ℓ) (𝓝[>] 0)
      (𝓝 (r ^ (1 + p / 3))) := by
  obtain ⟨N, y, hN, hinj, hmem, hall, hcr⟩ := breakingVelocity_cubeRootProfile h
  have hlim := (h.structureFunctions_at_breaking hinj hmem hall
    (a := fun i => (m ^ 4 / (iteratedDeriv 4 ψ (y i) / 6)) ^ (1 / 3 : ℝ))
    (fun i => rfl)).2.2.1 p hp
  exact tendsto_div_comp_mul_of_tendsto_div_rpow
    (mul_pos (cubeRootIntegral_pos hp) (hcr.sum_rpow_pos hN p)).ne' hr hlim

/-- **Two-separation slope at the breaking time.**  Under nondegenerate compression, for
`p > 3/2`, `r > 0` and `r ≠ 1`, the slope `log (S_p(r ℓ) / S_p(ℓ)) / log r` of the velocity at
the breaking time tends to `1 + p/3` as `ℓ → 0⁺`. -/
theorem PreshockData.tendsto_two_scale_slope {ψ : ℝ → ℝ} {m : ℝ} (h : PreshockData ψ m)
    {p r : ℝ} (hp : 3 / 2 < p) (hr : 0 < r) (hr1 : r ≠ 1) :
    Tendsto (fun ℓ => Real.log
        (structureFunction unitMeasure (increment (breakingVelocity ψ m)) p (r * ℓ) /
          structureFunction unitMeasure (increment (breakingVelocity ψ m)) p ℓ) / Real.log r)
      (𝓝[>] 0) (𝓝 (1 + p / 3)) := by
  have h1 := ((h.tendsto_structureFunction_ratio hp hr).log
    (Real.rpow_pos_of_pos hr _).ne').div_const (Real.log r)
  rwa [Real.log_rpow hr, mul_div_cancel_right₀ _ (Real.log_ne_zero_of_pos_of_ne_one hr hr1)]
    at h1

/-- Under nondegenerate compression, for `p > 0` the structure function of order `p` of the
velocity at the breaking time is positive at all small separations. -/
theorem PreshockData.eventually_structureFunction_pos {ψ : ℝ → ℝ} {m : ℝ}
    (h : PreshockData ψ m) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ ℓ in 𝓝[>] 0, 0 < structureFunction unitMeasure (increment (breakingVelocity ψ m)) p ℓ := by
  have hlim := h.hasExponents.exponent p hp.le
  have hpos : (0 : ℝ) < min p (1 + p / 3) := lt_min hp (by positivity)
  filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with ℓ hℓ
  rcases (structureFunction_nonneg (μ := unitMeasure) (increment (breakingVelocity ψ m)) p
    ℓ).lt_or_eq with hlt | heq
  · exact hlt
  · rw [← heq, Real.log_zero, zero_div] at hℓ
    exact absurd hℓ (lt_irrefl 0)

/-- **Continuity in time of the two-separation slope through the breaking time.**  Under
nondegenerate compression, let `Y t` be a Hopf–Lax selection at every time `t > 0`, and let
`p > 0` and `r > 0`.  For every sufficiently small separation `ℓ > 0` (so that `S_p(ℓ, t*)` and
`S_p(r ℓ, t*)` are positive at the breaking time `t* = 1 / m`), the fitted slope
`log (S_p(r ℓ, t) / S_p(ℓ, t)) / log r` tends to its value at `t*` as `t → t*`. -/
theorem PreshockData.two_scale_slope_continuous_in_time {ψ : ℝ → ℝ} {m : ℝ}
    (h : PreshockData ψ m) {Y : ℝ → ℝ → ℝ} (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t))
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    ∀ᶠ ℓ in 𝓝[>] 0,
      Tendsto (fun t => Real.log
          (structureFunction unitMeasure (increment (hopfLaxVelocity t (Y t))) p (r * ℓ) /
            structureFunction unitMeasure (increment (hopfLaxVelocity t (Y t))) p ℓ) /
          Real.log r) (𝓝 (1 / m))
        (𝓝 (Real.log
          (structureFunction unitMeasure (increment (breakingVelocity ψ m)) p (r * ℓ) /
            structureFunction unitMeasure (increment (breakingVelocity ψ m)) p ℓ) /
          Real.log r)) := by
  have hpos := h.eventually_structureFunction_pos hp
  have hc := (h.continuous_in_time hY).2.2
  filter_upwards [hpos, (tendsto_const_mul_nhdsGT_zero hr).eventually hpos] with ℓ h1 h2
  exact (((hc p (r * ℓ) hp.le).div (hc p ℓ hp.le) h1.ne').log (div_pos h2 h1).ne').div_const _

end Intermittency
