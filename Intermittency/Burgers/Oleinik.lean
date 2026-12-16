/-
Intermittency/Burgers/Oleinik.lean

Velocity profiles with a one-sided Lipschitz bound and a shock: exponents min(p, 1), a
negative third moment of order l and a divergent flatness.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Universal

/-!
# Burgers turbulence I: the exponents from a one-sided Lipschitz bound and a shock

Entropy solutions of the Burgers equation `u_t + u u_x = 0` satisfy Oleinik's one-sided Lipschitz
estimate `u (x + ℓ) - u x ≤ ℓ / t` for `ℓ ≥ 0` (for a suitable pointwise representative; this
classical fact is not formalised).  This file contains the structural half of the
computation of the Burgers exponents.  It is a statement about *profiles*: bounded measurable
functions satisfying a one-sided estimate `u (x + ℓ) - u x ≤ K ℓ` for all `x` and all `ℓ ≥ 0`.
The equation itself does not appear.

* `integral_abs_increment_le_of_oleinik`: the first-order structure function is `O(ℓ)`;
* `structureFunction_le_of_oleinik`: so is every structure function of order `p ≥ 1`;
* `structureFunction_ge_of_shock`: a shock in the averaging cell `(0, 1]` gives the matching
  lower bound `S_p(ℓ) ≥ J^p ℓ` at small scales;
* `hasScalingExponent_one_of_oleinik_shock`: therefore `ζ_p = 1` for every `p ≥ 1`
  (the extreme, "bifractal" form of anomalous scaling: `ζ_p / p` is not constant);
* `scalingExponent_mem_Icc_of_oleinik_shock`: for `0 ≤ p ≤ 1`, any existing exponent satisfies
  `p ≤ ζ_p ≤ 1`;
* `hasScalingExponent_min_of_oleinik_shock_periodic`: for `1`-periodic profiles the exponent
  function is `ζ_p = min p 1`, for every `p ≥ 0`.  (Periodicity is used for `p < 1`: a unit
  downward step located in `(0, 1]` has `S_p(ℓ) = ℓ` for every `p > 0` and all small `ℓ > 0`.)
* `integral_increment_cube_le_of_oleinik_shock`, `flux_of_oleinik_shock`,
  `abs_integral_increment_cube_le_of_oleinik`: the signed third moment is negative and
  comparable in magnitude to `ℓ` at small scales, `-C ℓ ≤ ∫ (δ_ℓ u)³ ≤ -(J³/2) ℓ`, so the
  profile satisfies a flux law of the kind assumed in `Intermittency.Universal`;
* `flatness_tendsto_atTop_of_oleinik_shock`: the flatness blows up at small scales.

Structure functions are space averages over the unit cell `(0, 1]`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-- A quantitative downward jump (a shock) at `x₀`: for all `a < x₀ < b` within distance `r` of
`x₀`, `u b - u a ≤ -J`.  The definition refers to the pointwise representative of `u`.  It has
content for `J > 0` and `r > 0`, which are assumed separately wherever they are needed. -/
def HasShock (u : ℝ → ℝ) (x₀ J r : ℝ) : Prop :=
  ∀ a b, x₀ - r < a → a < x₀ → x₀ < b → b < x₀ + r → u b - u a ≤ -J

section Oleinik

variable {u : ℝ → ℝ} {U K : ℝ}

/-- **Oleinik's inequality gives a first-order (BV-type) bound.**  If `u` is bounded by `U` and
satisfies the one-sided Lipschitz estimate `u (x + ℓ) - u x ≤ K ℓ`, then
`∫₀¹ |u (x + ℓ) - u x| dx ≤ 2 (K + U) ℓ`. -/
theorem integral_abs_increment_le_of_oleinik (hu : Measurable u) (hU : ∀ x, |u x| ≤ U)
    (hK0 : 0 ≤ K) (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| ≤ 2 * (K + U) * ℓ := by
  have hint : ∀ a b : ℝ, IntervalIntegrable u volume a b := intervalIntegrable_of_bounded hu hU
  have hint' : IntervalIntegrable (fun x => u (x + ℓ)) volume 0 1 :=
    intervalIntegrable_of_bounded (hu.comp (measurable_id.add_const ℓ)) (fun x => hU (x + ℓ)) 0 1
  have hd : IntervalIntegrable (fun x => u (x + ℓ) - u x) volume 0 1 := hint'.sub (hint 0 1)
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, |u (x + ℓ) - u x| ≤ 2 * K * ℓ - (u (x + ℓ) - u x) :=
    fun x _ => by
      have h1 := hK x ℓ hℓ
      have h2 : 0 ≤ K * ℓ := mul_nonneg hK0 hℓ
      rw [abs_le]
      constructor <;> linarith
  have h1 : ∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| ≤
      ∫ x in (0 : ℝ)..1, (2 * K * ℓ - (u (x + ℓ) - u x)) :=
    intervalIntegral.integral_mono_on zero_le_one hd.abs (intervalIntegrable_const.sub hd) hpt
  have h2 : ∫ x in (0 : ℝ)..1, (2 * K * ℓ - (u (x + ℓ) - u x)) =
      2 * K * ℓ - ∫ x in (0 : ℝ)..1, (u (x + ℓ) - u x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hd]
    simp
  have h3 : ∫ x in (0 : ℝ)..1, (u (x + ℓ) - u x) =
      (∫ x in ℓ..0, u x) - ∫ x in (1 + ℓ)..1, u x := by
    rw [intervalIntegral.integral_sub hint' (hint 0 1), intervalIntegral.integral_comp_add_right,
      zero_add, intervalIntegral.integral_interval_sub_interval_comm (hint _ _) (hint _ _)
        (hint _ _)]
  have h4 : |∫ x in ℓ..0, u x| ≤ U * ℓ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ℓ) (b := 0) (C := U)
      (f := u) (fun x _ => by simpa using hU x)
    simpa [abs_of_nonneg hℓ] using h
  have h5 : |∫ x in (1 + ℓ)..1, u x| ≤ U * ℓ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 + ℓ) (b := 1) (C := U)
      (f := u) (fun x _ => by simpa using hU x)
    simpa [abs_of_nonneg hℓ] using h
  have h6 := abs_le.mp h4
  have h7 := abs_le.mp h5
  linarith [h6.1, h7.2]

/-- **Upper bound for all orders `p ≥ 1`.**  Under Oleinik's inequality every structure function
of order `p ≥ 1` is `O(ℓ)`. -/
theorem structureFunction_le_of_oleinik (hu : Measurable u) (hU : ∀ x, |u x| ≤ U)
    (hK0 : 0 ≤ K) (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ) {p ℓ : ℝ} (hp : 1 ≤ p)
    (hℓ : 0 ≤ ℓ) :
    structureFunction unitMeasure (increment u) p ℓ ≤ (2 * U) ^ (p - 1) * (2 * (K + U) * ℓ) := by
  have hU0 : 0 ≤ U := (abs_nonneg (u 0)).trans (hU 0)
  have hmeas : AEStronglyMeasurable (increment u ℓ) unitMeasure :=
    (measurable_increment hu ℓ).aestronglyMeasurable
  have hbdd : ∀ᵐ x ∂unitMeasure, |increment u ℓ x| ≤ 2 * U :=
    ae_of_all _ (abs_increment_le hU ℓ)
  have h1 := absMoment_le_of_bounded hmeas zero_le_one hp hbdd
  have h2 : absMoment unitMeasure (increment u ℓ) 1 = ∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| := by
    have h := structureFunction_unit u 1 ℓ
    simpa only [Real.rpow_one, structureFunction] using h
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (integral_abs_increment_le_of_oleinik hu hU hK0 hK hℓ)
    (Real.rpow_nonneg (by linarith) _))

/-- **Upper bound for orders `0 ≤ p ≤ 1`**: `S_p(ℓ) ≤ (2 (K + U) ℓ) ^ p`. -/
theorem structureFunction_le_of_oleinik_low (hu : Measurable u) (hU : ∀ x, |u x| ≤ U)
    (hK0 : 0 ≤ K) (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ) {p ℓ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hℓ : 0 ≤ ℓ) :
    structureFunction unitMeasure (increment u) p ℓ ≤ (2 * (K + U) * ℓ) ^ p := by
  have hmeas : AEStronglyMeasurable (increment u ℓ) unitMeasure :=
    (measurable_increment hu ℓ).aestronglyMeasurable
  have hbdd : ∀ᵐ x ∂unitMeasure, |increment u ℓ x| ≤ 2 * U :=
    ae_of_all _ (abs_increment_le hU ℓ)
  have hL := absMoment_interp_le hmeas (p := 1) (q := 0) zero_le_one le_rfl hp0 hp1
    (integrable_abs_rpow_of_bounded hmeas zero_le_one hbdd) (by simp)
  have h2 : absMoment unitMeasure (increment u ℓ) 1 = ∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| := by
    have h := structureFunction_unit u 1 ℓ
    simpa only [Real.rpow_one, structureFunction] using h
  rw [mul_one, mul_zero, add_zero, absMoment_zero, Real.one_rpow, mul_one, h2] at hL
  refine hL.trans (Real.rpow_le_rpow ?_ (integral_abs_increment_le_of_oleinik hu hU hK0 hK hℓ)
    hp0)
  rw [← h2]
  exact absMoment_nonneg _ _

end Oleinik

/-- **Lower bound from a single shock.**  If `u` drops by at least `J > 0` across a point
`x₀ ∈ (0, 1]`, uniformly near `x₀` (`HasShock u x₀ J r`), then `S_p(ℓ) ≥ J ^ p ℓ` for every order
`p ≥ 0` and every small `ℓ`. -/
theorem structureFunction_ge_of_shock {u : ℝ → ℝ} (hu : Measurable u) {U : ℝ}
    (hU : ∀ x, |u x| ≤ U) {x₀ J r : ℝ} (hJ : 0 < J) (hx₀' : x₀ ≤ 1)
    (hshock : HasShock u x₀ J r) {p ℓ : ℝ} (hp : 0 ≤ p) (hℓ0 : 0 < ℓ) (hℓr : ℓ < r)
    (hℓx : ℓ ≤ x₀) :
    J ^ p * ℓ ≤ structureFunction unitMeasure (increment u) p ℓ := by
  rw [structureFunction_unit]
  have hU0 : 0 ≤ U := (abs_nonneg (u 0)).trans (hU 0)
  have hgm : Measurable fun x => |u (x + ℓ) - u x| ^ p :=
    (continuous_abs.measurable.comp (measurable_increment hu ℓ)).pow_const p
  have hgb : ∀ x, |(|u (x + ℓ) - u x| ^ p)| ≤ (2 * U) ^ p := fun x => by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_increment_le hU ℓ x) hp
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => |u (x + ℓ) - u x| ^ p) volume a b :=
    intervalIntegrable_of_bounded hgm hgb
  have h1 : ∫ x in (x₀ - ℓ)..x₀, |u (x + ℓ) - u x| ^ p ≤
      ∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| ^ p :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hx₀'
      (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg _) _) (hint 0 1)
  have h2 : ∫ _ in (x₀ - ℓ)..x₀, J ^ p ≤ ∫ x in (x₀ - ℓ)..x₀, |u (x + ℓ) - u x| ^ p := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
      (hint _ _) fun x hx => ?_
    have hd := hshock x (x + ℓ) (by linarith [hx.1]) hx.2 (by linarith [hx.1])
      (by linarith [hx.2])
    refine Real.rpow_le_rpow hJ.le ?_ hp
    rw [le_abs]
    right
    linarith
  have h3 : ∫ _ in (x₀ - ℓ)..x₀, J ^ p = J ^ p * ℓ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

/-- **Bifractality of Burgers turbulence.**  Let `u` be bounded, satisfy Oleinik's one-sided
Lipschitz inequality, and have at least one shock in the unit cell.  Then for every order `p ≥ 1`
the structure function has scaling exponent exactly `1`:
`J^p ℓ ≤ S_p(ℓ) ≤ C_p ℓ`, hence `ζ_p = 1`. -/
theorem hasScalingExponent_one_of_oleinik_shock {u : ℝ → ℝ} (hu : Measurable u) {U K x₀ J r : ℝ}
    (hU : ∀ x, |u x| ≤ U) (hK0 : 0 ≤ K) (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ)
    (hJ : 0 < J) (hr : 0 < r) (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 1) (hshock : HasShock u x₀ J r)
    {p : ℝ} (hp : 1 ≤ p) :
    HasScalingExponent (structureFunction unitMeasure (increment u) p) 1 := by
  refine hasScalingExponent_of_bounds (c := J ^ p) (C := (2 * U) ^ (p - 1) * (2 * (K + U)))
    (Real.rpow_pos_of_pos hJ p) ?_
  filter_upwards [eventually_lt_of_pos (lt_min hr hx₀)] with ℓ hℓ
  rw [Real.rpow_one]
  refine ⟨structureFunction_ge_of_shock hu hU hJ hx₀' hshock (by linarith) hℓ.1
    (hℓ.2.trans_le (min_le_left _ _)) (hℓ.2.le.trans (min_le_right _ _)), ?_⟩
  have h := structureFunction_le_of_oleinik hu hU hK0 hK hp hℓ.1.le
  rwa [← mul_assoc] at h

/-- **Low orders.**  Under the same hypotheses, for `0 ≤ p ≤ 1` any scaling exponent of the
structure function of order `p` lies in `[p, 1]`. -/
theorem scalingExponent_mem_Icc_of_oleinik_shock {u : ℝ → ℝ} (hu : Measurable u)
    {U K x₀ J r : ℝ} (hU : ∀ x, |u x| ≤ U) (hK0 : 0 ≤ K)
    (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ) (hJ : 0 < J) (hr : 0 < r) (hx₀ : 0 < x₀)
    (hx₀' : x₀ ≤ 1) (hshock : HasShock u x₀ J r) {p ζ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hζ : HasScalingExponent (structureFunction unitMeasure (increment u) p) ζ) :
    p ≤ ζ ∧ ζ ≤ 1 := by
  have hU0 : 0 ≤ U := (abs_nonneg (u 0)).trans (hU 0)
  have hlow : ∀ᶠ ℓ : ℝ in 𝓝[>] 0,
      J ^ p * ℓ ≤ structureFunction unitMeasure (increment u) p ℓ := by
    filter_upwards [eventually_lt_of_pos (lt_min hr hx₀)] with ℓ hℓ
    exact structureFunction_ge_of_shock hu hU hJ hx₀' hshock hp0 hℓ.1
      (hℓ.2.trans_le (min_le_left _ _)) (hℓ.2.le.trans (min_le_right _ _))
  have hJp : 0 < J ^ p := Real.rpow_pos_of_pos hJ p
  constructor
  · -- `S_p ≤ (2 (K + U)) ^ p * ℓ ^ p`
    have hC : 0 < (2 * (K + U) + 1) ^ p := Real.rpow_pos_of_pos (by linarith) p
    refine hζ.le_of_le (hasScalingExponent_rpow p) hC ?_
    filter_upwards [hlow, eventually_small] with ℓ h1 h2
    refine ⟨lt_of_lt_of_le (mul_pos hJp h2.1) h1, ?_⟩
    have h3 := structureFunction_le_of_oleinik_low hu hU hK0 hK hp0 hp1 h2.1.le
    refine h3.trans ?_
    rw [← Real.mul_rpow (by linarith) h2.1.le]
    refine Real.rpow_le_rpow (mul_nonneg (by linarith) h2.1.le) ?_ hp0
    nlinarith [h2.1]
  · -- `J ^ p * ℓ ≤ S_p`
    have h1 : HasScalingExponent (fun ℓ : ℝ => ℓ ^ (1 : ℝ)) 1 := hasScalingExponent_rpow 1
    have hC : 0 < (J ^ p)⁻¹ := inv_pos.mpr hJp
    refine h1.le_of_le hζ hC ?_
    filter_upwards [hlow, eventually_small] with ℓ h2 h3
    rw [Real.rpow_one]
    refine ⟨h3.1, ?_⟩
    rw [inv_mul_eq_div, le_div_iff₀ hJp]
    linarith

/-- **Lower bound for the orders `0 < p ≤ 1`, periodic case.**  For a `1`-periodic velocity the
increments have zero mean, so the negative jump across the shock must be compensated by positive
increments; by Oleinik's inequality these are at most `K ℓ`, hence they occupy a set of measure
bounded below.  Quantitatively `S_p(ℓ) ≥ (J/2) K^(p-1) ℓ^p`. -/
theorem structureFunction_ge_of_oleinik_periodic {u : ℝ → ℝ} (hu : Measurable u) {U K : ℝ}
    (hU : ∀ x, |u x| ≤ U) (hK0 : 0 < K) (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ)
    (hper : Function.Periodic u 1) {x₀ J r : ℝ} (hJ : 0 < J) (hx₀' : x₀ ≤ 1)
    (hshock : HasShock u x₀ J r) {p ℓ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hℓ0 : 0 < ℓ)
    (hℓr : ℓ < r) (hℓx : ℓ ≤ x₀) :
    J / 2 * K ^ (p - 1) * ℓ ^ p ≤ structureFunction unitMeasure (increment u) p ℓ := by
  rw [structureFunction_unit]
  have hKℓ : 0 < K * ℓ := mul_pos hK0 hℓ0
  have hc0 : 0 ≤ (K * ℓ) ^ (p - 1) / 2 := by positivity
  have hum : Measurable fun x => u (x + ℓ) := hu.comp (measurable_id.add_const ℓ)
  have hwm : Measurable fun x => u (x + ℓ) - u x := hum.sub hu
  have hwb : ∀ x, |u (x + ℓ) - u x| ≤ 2 * U := abs_increment_le hU ℓ
  have hwi : IntervalIntegrable (fun x => u (x + ℓ) - u x) volume 0 1 :=
    intervalIntegrable_of_bounded hwm hwb 0 1
  have hai : IntervalIntegrable (fun x => |u (x + ℓ) - u x|) volume 0 1 := hwi.abs
  have hpi : IntervalIntegrable (fun x => |u (x + ℓ) - u x| ^ p) volume 0 1 :=
    intervalIntegrable_of_bounded (hwm.abs.pow_const p) (C := (2 * U) ^ p) (fun x => by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hwb x) hp0.le) 0 1
  -- the increments have zero mean
  have hmean : ∫ x in (0 : ℝ)..1, (u (x + ℓ) - u x) = 0 := by
    have h1 : ∫ x in (0 : ℝ)..1, u (x + ℓ) = ∫ x in (0 : ℝ)..1, u x := by
      rw [intervalIntegral.integral_comp_add_right]
      have := hper.intervalIntegral_add_eq ℓ 0
      simpa [add_comm] using this
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_of_bounded hum (fun x => hU (x + ℓ)) 0 1)
      (intervalIntegrable_of_bounded hu hU 0 1), h1, sub_self]
  -- the shock gives `∫ |δu| ≥ J ℓ`
  have hS1 : J * ℓ ≤ ∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| := by
    have h := structureFunction_ge_of_shock hu hU hJ hx₀' hshock (p := 1) zero_le_one hℓ0 hℓr hℓx
    rw [structureFunction_unit] at h
    simpa only [Real.rpow_one] using h
  -- pointwise: `|w|^p ≥ (K ℓ)^(p-1) (|w| + w) / 2`
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, (K * ℓ) ^ (p - 1) / 2 * |u (x + ℓ) - u x| +
      (K * ℓ) ^ (p - 1) / 2 * (u (x + ℓ) - u x) ≤ |u (x + ℓ) - u x| ^ p := by
    intro x _
    have hwK : u (x + ℓ) - u x ≤ K * ℓ := hK x ℓ hℓ0.le
    generalize u (x + ℓ) - u x = w at hwK
    rcases le_or_gt w 0 with hw0 | hw0
    · rw [abs_of_nonpos hw0]
      have : 0 ≤ (-w) ^ p := Real.rpow_nonneg (by linarith) p
      linarith
    · rw [abs_of_pos hw0]
      have h1 : (K * ℓ) ^ (p - 1) ≤ w ^ (p - 1) :=
        Real.rpow_le_rpow_of_nonpos hw0 hwK (by linarith)
      have h2 : w ^ (p - 1) * w = w ^ p := by
        rw [Real.rpow_sub_one hw0.ne']
        field_simp
      calc (K * ℓ) ^ (p - 1) / 2 * w + (K * ℓ) ^ (p - 1) / 2 * w = (K * ℓ) ^ (p - 1) * w := by
            ring
        _ ≤ w ^ (p - 1) * w := mul_le_mul_of_nonneg_right h1 hw0.le
        _ = w ^ p := h2
  have hint := intervalIntegral.integral_mono_on zero_le_one
    ((hai.const_mul ((K * ℓ) ^ (p - 1) / 2)).add (hwi.const_mul ((K * ℓ) ^ (p - 1) / 2))) hpi hpt
  rw [intervalIntegral.integral_add (hai.const_mul _) (hwi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hmean, mul_zero,
    add_zero] at hint
  have e : J / 2 * K ^ (p - 1) * ℓ ^ p = (K * ℓ) ^ (p - 1) / 2 * (J * ℓ) := by
    rw [Real.mul_rpow hK0.le hℓ0.le, Real.rpow_sub_one hℓ0.ne']
    field_simp
  rw [e]
  exact (mul_le_mul_of_nonneg_left hS1 hc0).trans hint

/-- **Bifractality of Burgers turbulence.**  Let `u` be a bounded measurable `1`-periodic
function satisfying Oleinik's one-sided Lipschitz condition and having at least one shock.  Then
the structure functions of every order `p ≥ 0` have the scaling exponent `ζ_p = min p 1`.
For `0 < p < 1`, the downward jump must be compensated, over a period, by positive increments,
which the one-sided bound limits to `K ℓ`: this yields the matching lower estimate of order
`ℓ ^ p`.  For `p > 1` a shock supplies the matching estimate of order `ℓ`.  At `p = 1` the two
powers coincide. -/
theorem hasScalingExponent_min_of_oleinik_shock_periodic {u : ℝ → ℝ} (hu : Measurable u)
    {U K x₀ J r : ℝ} (hU : ∀ x, |u x| ≤ U) (hK0 : 0 < K)
    (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ) (hper : Function.Periodic u 1) (hJ : 0 < J)
    (hr : 0 < r) (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 1) (hshock : HasShock u x₀ J r) {p : ℝ}
    (hp : 0 ≤ p) :
    HasScalingExponent (structureFunction unitMeasure (increment u) p) (min p 1) := by
  rcases le_total 1 p with h1 | h1
  · rw [min_eq_right h1]
    exact hasScalingExponent_one_of_oleinik_shock hu hU hK0.le hK hJ hr hx₀ hx₀' hshock h1
  · rw [min_eq_left h1]
    rcases hp.eq_or_lt with rfl | hp0
    · exact structureFunction_zero_hasScalingExponent _
    · have hU0 : 0 ≤ U := (abs_nonneg (u 0)).trans (hU 0)
      refine hasScalingExponent_of_bounds (c := J / 2 * K ^ (p - 1)) (C := (2 * (K + U)) ^ p)
        (by positivity) ?_
      filter_upwards [eventually_lt_of_pos (lt_min hr hx₀)] with ℓ hℓ
      constructor
      · exact structureFunction_ge_of_oleinik_periodic hu hU hK0 hK hper hJ hx₀' hshock hp0 h1
          hℓ.1 (hℓ.2.trans_le (min_le_left _ _)) (hℓ.2.le.trans (min_le_right _ _))
      · have := structureFunction_le_of_oleinik_low hu hU hK0.le hK hp h1 hℓ.1.le
        rwa [Real.mul_rpow (by positivity) hℓ.1.le] at this

/-- **The signed third moment of a profile with a shock.**  If `u` satisfies the one-sided bound
`u (x + ℓ) - u x ≤ K ℓ` and drops by at least `J` across `x₀ ∈ (0, 1]` (`HasShock`), then for
small `ℓ`, `∫₀¹ (δ_ℓ u)³ dx ≤ K³ ℓ³ - J³ ℓ`: positive increments are at most `K ℓ`, and the
increments across the shock are at most `-J`. -/
theorem integral_increment_cube_le_of_oleinik_shock {u : ℝ → ℝ} (hu : Measurable u)
    {U K x₀ J r : ℝ} (hU : ∀ x, |u x| ≤ U) (hK0 : 0 ≤ K)
    (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ) (hx₀' : x₀ ≤ 1) (hshock : HasShock u x₀ J r)
    {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓr : ℓ < r) (hℓx : ℓ ≤ x₀) :
    ∫ x in (0 : ℝ)..1, increment u ℓ x ^ 3 ≤ K ^ 3 * ℓ ^ 3 - J ^ 3 * ℓ := by
  have hodd : Odd 3 := by decide
  have hwm : Measurable fun x => increment u ℓ x ^ 3 := (measurable_increment hu ℓ).pow_const 3
  have hwb : ∀ x, |increment u ℓ x ^ 3| ≤ (2 * U) ^ 3 := fun x => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_increment_le hU ℓ x) 3
  have hwi : ∀ a b : ℝ, IntervalIntegrable (fun x => increment u ℓ x ^ 3) volume a b :=
    intervalIntegrable_of_bounded hwm hwb
  have hgi : ∀ a b : ℝ,
      IntervalIntegrable (fun x => (K * ℓ) ^ 3 - increment u ℓ x ^ 3) volume a b := fun a b =>
    intervalIntegrable_const.sub (hwi a b)
  have hnn : ∀ x, 0 ≤ (K * ℓ) ^ 3 - increment u ℓ x ^ 3 := fun x =>
    sub_nonneg.mpr (hodd.pow_le_pow.mpr (hK x ℓ hℓ0.le))
  have h1 : ∫ x in (x₀ - ℓ)..x₀, ((K * ℓ) ^ 3 - increment u ℓ x ^ 3) ≤
      ∫ x in (0 : ℝ)..1, ((K * ℓ) ^ 3 - increment u ℓ x ^ 3) :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hx₀'
      (ae_of_all _ hnn) (hgi 0 1)
  have h2 : ∫ _ in (x₀ - ℓ)..x₀, J ^ 3 ≤
      ∫ x in (x₀ - ℓ)..x₀, ((K * ℓ) ^ 3 - increment u ℓ x ^ 3) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const
      (hgi _ _) fun x hx => ?_
    have hd : u (x + ℓ) - u x ≤ -J :=
      hshock x (x + ℓ) (by linarith [hx.1]) hx.2 (by linarith [hx.1]) (by linarith [hx.2])
    have h3 : increment u ℓ x ^ 3 ≤ (-J) ^ 3 := hodd.pow_le_pow.mpr hd
    have h5 : (-J) ^ 3 = -J ^ 3 := by ring
    have h6 : (0 : ℝ) ≤ (K * ℓ) ^ 3 := by positivity
    linarith
  have h3 : ∫ _ in (x₀ - ℓ)..x₀, J ^ 3 = J ^ 3 * ℓ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h4 : ∫ x in (0 : ℝ)..1, ((K * ℓ) ^ 3 - increment u ℓ x ^ 3) =
      (K * ℓ) ^ 3 - ∫ x in (0 : ℝ)..1, increment u ℓ x ^ 3 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hwi 0 1)]
    simp
  have h5 : (K * ℓ) ^ 3 = K ^ 3 * ℓ ^ 3 := mul_pow K ℓ 3
  linarith

/-- **The signed third moment is at most linear.**  Under the one-sided bound,
`|∫₀¹ (δ_ℓ u)³ dx| ≤ (2U)² · 2 (K + U) ℓ`. -/
theorem abs_integral_increment_cube_le_of_oleinik {u : ℝ → ℝ} (hu : Measurable u) {U K : ℝ}
    (hU : ∀ x, |u x| ≤ U) (hK0 : 0 ≤ K) (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) :
    |∫ x, increment u ℓ x ^ 3 ∂unitMeasure| ≤ (2 * U) ^ ((3 : ℝ) - 1) * (2 * (K + U) * ℓ) :=
  (abs_integral_cube_le_absMoment (increment u ℓ)).trans
    (structureFunction_le_of_oleinik hu hU hK0 hK (p := 3) (by norm_num) hℓ)

/-- **A flux law for profiles with a shock.**  Under the one-sided bound and in the presence, in
the cell `(0, 1]`, of a uniform local drop of at least `J > 0` (`HasShock`), the signed third
moment of the increments is negative and at least linear in the scale:
`∫₀¹ (δ_ℓ u)³ dx ≤ -(J³/2) ℓ` for all small `ℓ`.  Together with
`abs_integral_increment_cube_le_of_oleinik` this is the analogue, for such profiles, of the sign
and the linearity in Kolmogorov's 4/5 law. -/
theorem flux_of_oleinik_shock {u : ℝ → ℝ} (hu : Measurable u) {U K x₀ J r : ℝ}
    (hU : ∀ x, |u x| ≤ U) (hK0 : 0 ≤ K) (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ)
    (hJ : 0 < J) (hr : 0 < r) (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 1) (hshock : HasShock u x₀ J r) :
    ∀ᶠ ℓ in 𝓝[>] 0, ∫ x, increment u ℓ x ^ 3 ∂unitMeasure ≤ -(J ^ 3 / 2 * ℓ) := by
  have hK3 : 0 ≤ K ^ 3 := by positivity
  have hδ : 0 < min (min r x₀) (min 1 (J ^ 3 / (2 * (K ^ 3 + 1)))) :=
    lt_min (lt_min hr hx₀) (lt_min one_pos (by positivity))
  filter_upwards [eventually_lt_of_pos hδ] with ℓ hℓ
  have hℓr : ℓ < r := hℓ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hℓx : ℓ ≤ x₀ := hℓ.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hℓ1 : ℓ ≤ 1 := hℓ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hℓJ : ℓ < J ^ 3 / (2 * (K ^ 3 + 1)) :=
    hℓ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h := integral_increment_cube_le_of_oleinik_shock hu hU hK0 hK hx₀' hshock hℓ.1 hℓr hℓx
  rw [integral_unitMeasure]
  have h3 : ℓ * (2 * (K ^ 3 + 1)) < J ^ 3 := (lt_div_iff₀ (by positivity)).mp hℓJ
  have h5 : K ^ 3 * ℓ ≤ J ^ 3 / 2 := by nlinarith [hℓ.1]
  have h6 : K ^ 3 * ℓ ^ 3 ≤ J ^ 3 / 2 * ℓ := by
    calc K ^ 3 * ℓ ^ 3 = K ^ 3 * ℓ * ℓ ^ 2 := by ring
      _ ≤ J ^ 3 / 2 * ℓ ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ℓ)
      _ ≤ J ^ 3 / 2 * ℓ := mul_le_mul_of_nonneg_left (by nlinarith [hℓ.1]) (by positivity)
  linarith

/-- The flux law in the form used in `Intermittency.Universal`:
`(J³/2) ℓ ≤ |∫₀¹ (δ_ℓ u)³ dx|` at small scales. -/
theorem flux_lower_bound_of_oleinik_shock {u : ℝ → ℝ} (hu : Measurable u) {U K x₀ J r : ℝ}
    (hU : ∀ x, |u x| ≤ U) (hK0 : 0 ≤ K) (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ)
    (hJ : 0 < J) (hr : 0 < r) (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 1) (hshock : HasShock u x₀ J r) :
    ∀ᶠ ℓ in 𝓝[>] 0, J ^ 3 / 2 * ℓ ≤ |∫ x, increment u ℓ x ^ 3 ∂unitMeasure| := by
  filter_upwards [flux_of_oleinik_shock hu hU hK0 hK hJ hr hx₀ hx₀' hshock] with ℓ hℓ
  exact le_abs.mpr (Or.inr (by linarith))

/-- Under the hypotheses of the bifractality theorem, the increments form a family with
exponents `ζ_p = min p 1` in the sense of `Intermittency.Universal`. -/
theorem hasExponents_of_oleinik_shock_periodic {u : ℝ → ℝ} (hu : Measurable u)
    {U K x₀ J r : ℝ} (hU : ∀ x, |u x| ≤ U) (hK0 : 0 < K)
    (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ) (hper : Function.Periodic u 1) (hJ : 0 < J)
    (hr : 0 < r) (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 1) (hshock : HasShock u x₀ J r) :
    HasExponents unitMeasure (increment u) (fun p => min p 1) where
  measurable := Eventually.of_forall fun ℓ => (measurable_increment hu ℓ).aestronglyMeasurable
  integrable := fun _ hp => Eventually.of_forall fun ℓ =>
    integrable_abs_rpow_of_bounded (measurable_increment hu ℓ).aestronglyMeasurable hp
      (ae_of_all _ (abs_increment_le hU ℓ))
  exponent := fun _ hp =>
    hasScalingExponent_min_of_oleinik_shock_periodic hu hU hK0 hK hper hJ hr hx₀ hx₀' hshock hp

/-- **Unbounded flatness.**  For a bounded measurable function satisfying the one-sided
inequality and having a shock in the cell `(0, 1]`, the flatness `S₄ / S₂²` of the increments
tends to `+∞` as `ℓ → 0⁺`. -/
theorem flatness_tendsto_atTop_of_oleinik_shock {u : ℝ → ℝ} (hu : Measurable u)
    {U K x₀ J r : ℝ} (hU : ∀ x, |u x| ≤ U) (hK0 : 0 ≤ K)
    (hK : ∀ x ℓ, 0 ≤ ℓ → u (x + ℓ) - u x ≤ K * ℓ) (hJ : 0 < J) (hr : 0 < r) (hx₀ : 0 < x₀)
    (hx₀' : x₀ ≤ 1) (hshock : HasShock u x₀ J r) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment u) 4 ℓ /
      structureFunction unitMeasure (increment u) 2 ℓ ^ 2) (𝓝[>] 0) atTop := by
  have h2 := hasScalingExponent_one_of_oleinik_shock hu hU hK0 hK hJ hr hx₀ hx₀' hshock
    (p := 2) (by norm_num)
  have h4 := hasScalingExponent_one_of_oleinik_shock hu hU hK0 hK hJ hr hx₀ hx₀' hshock
    (p := 4) (by norm_num)
  have hpos : ∀ p : ℝ, 0 ≤ p → ∀ᶠ ℓ in 𝓝[>] 0,
      0 < structureFunction unitMeasure (increment u) p ℓ := fun p hp => by
    filter_upwards [eventually_lt_of_pos (lt_min hr hx₀)] with ℓ hℓ
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hJ p) hℓ.1)
      (structureFunction_ge_of_shock hu hU hJ hx₀' hshock hp hℓ.1
        (hℓ.2.trans_le (min_le_left _ _)) (hℓ.2.le.trans (min_le_right _ _)))
  exact flatness_tendsto_atTop h2 h4 (hpos 2 (by norm_num)) (hpos 4 (by norm_num)) (by norm_num)

end Intermittency
