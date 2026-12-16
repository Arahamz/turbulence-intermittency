/-
Intermittency/Regularity.lean

Hoelder and Lipschitz velocity profiles: upper bounds on the structure functions and on
the third moment, and the exponents p of Lipschitz profiles.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Universal

/-!
# Scaling of Lipschitz fields and flux bounds for Hölder fields

This file treats the space averages, over the unit cell `(0, 1]`, of the increments of a regular
function `u : ℝ → ℝ`.

**Hölder fields** (`|u x - u y| ≤ L |x - y| ^ α` for all `x`, `y`):

* `structureFunction_le_of_holder`: `S_p(ℓ) ≤ (L ℓ^α)^p` for `p ≥ 0`;
* `scalingExponent_ge_of_holder`: hence `α p ≤ ζ_p` whenever the exponent exists and
  `S_p(ℓ) > 0` for every sufficiently small `ℓ > 0`;
* `flux_tendsto_zero_of_holder`, `not_flux_of_holder`: if `α > 1/3`, the third moment satisfies
  `∫₀¹ (δ_ℓ u)³ dx = o(ℓ)`, so no linear third-order law `c ℓ ≤ |∫₀¹ (δ_ℓ u)³ dx|` with `c > 0`
  can hold.  This is the elementary structure-function form of the regularity threshold `1/3`
  in Onsager's conjecture; it is not a statement about solutions of the Euler equations.

**Lipschitz fields** (`α = 1`) which are not constant on the cell `[0, 1]`:

* `hasScalingExponent_of_lipschitz`, `hasExponents_of_lipschitz`: `ζ_p = p` for every `p ≥ 0`;
* `flatness_le_of_lipschitz`: the flatness `S₄ / S₂²` stays bounded as `ℓ → 0⁺`.

The hypothesis that `u` is not constant on the cell cannot be dropped.  The Lipschitz function
`u x = max (x - 1) 0` vanishes on the cell.  For `p > 0` and `0 < ℓ ≤ 1` its increments,
restricted to the cell, give `S_p(ℓ) = ℓ^(p+1) / (p + 1)` and the flatness `9 / (5 ℓ)`, which is
unbounded.  (This example is not formalised.)

For a fixed Lipschitz function which is not constant on the averaging cell, the limit `ℓ → 0⁺`
thus gives the exponents `ζ_p = p`.  This applies, for example, to a smooth function with
bounded derivative which is not constant on the cell.  Compare the periodic Hopf–Lax velocities
with a shock of `Intermittency.Burgers.ShockFormation`, whose exponents are `min p 1`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### Hölder fields -/

section Holder

variable {u : ℝ → ℝ} {L α : ℝ}

/-- The Hölder constant is nonnegative. -/
theorem holder_const_nonneg (hH : ∀ x y, |u x - u y| ≤ L * |x - y| ^ α) : 0 ≤ L := by
  have h := hH 1 0
  rw [sub_zero, abs_one, Real.one_rpow, mul_one] at h
  exact (abs_nonneg _).trans h

/-- Increments of a Hölder function: `|u (x + ℓ) - u x| ≤ L ℓ^α`. -/
theorem abs_increment_le_of_holder (hH : ∀ x y, |u x - u y| ≤ L * |x - y| ^ α) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (x : ℝ) : |increment u ℓ x| ≤ L * ℓ ^ α := by
  have h := hH (x + ℓ) x
  rwa [add_sub_cancel_left, abs_of_nonneg hℓ] at h

/-- **Structure functions of a Hölder field**: `S_p(ℓ) ≤ (L ℓ^α)^p` for every `p ≥ 0`. -/
theorem structureFunction_le_of_holder (hu : Measurable u)
    (hH : ∀ x y, |u x - u y| ≤ L * |x - y| ^ α) {p ℓ : ℝ} (hp : 0 ≤ p) (hℓ : 0 ≤ ℓ) :
    structureFunction unitMeasure (increment u) p ℓ ≤ (L * ℓ ^ α) ^ p := by
  have h := absMoment_le_of_bounded (μ := unitMeasure)
    (measurable_increment hu ℓ).aestronglyMeasurable le_rfl hp
    (ae_of_all _ (abs_increment_le_of_holder hH hℓ))
  rw [sub_zero, absMoment_zero, mul_one] at h
  exact h

/-- **The third moment of a Hölder field**: `|∫₀¹ (δ_ℓ u)³ dx| ≤ (L ℓ^α)³`. -/
theorem abs_integral_increment_cube_le_of_holder (hu : Measurable u)
    (hH : ∀ x y, |u x - u y| ≤ L * |x - y| ^ α) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    |∫ x, increment u ℓ x ^ 3 ∂unitMeasure| ≤ (L * ℓ ^ α) ^ 3 := by
  have h := (abs_integral_cube_le_absMoment (μ := unitMeasure) (increment u ℓ)).trans
    (structureFunction_le_of_holder hu hH (p := 3) (by norm_num) hℓ)
  have e : (L * ℓ ^ α) ^ (3 : ℝ) = (L * ℓ ^ α) ^ 3 := by
    rw [← Real.rpow_natCast]
    norm_num
  rwa [e] at h

/-- **The `1/3` threshold.**  For a Hölder field of exponent `α > 1/3`, the third moment of the
increments is `o(ℓ)`: `ℓ⁻¹ ∫₀¹ (δ_ℓ u)³ dx → 0` as `ℓ → 0⁺`. -/
theorem flux_tendsto_zero_of_holder (hu : Measurable u)
    (hH : ∀ x y, |u x - u y| ≤ L * |x - y| ^ α) (hα : 1 / 3 < α) :
    Tendsto (fun ℓ => (∫ x, increment u ℓ x ^ 3 ∂unitMeasure) / ℓ) (𝓝[>] 0) (𝓝 0) := by
  have hβ : 0 < 3 * α - 1 := by linarith
  have h0 : Tendsto (fun ℓ : ℝ => L ^ 3 * ℓ ^ (3 * α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hβ.le).tendsto 0).const_mul (L ^ 3)
    rw [Real.zero_rpow hβ.ne', mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have hℓ0 : (0 : ℝ) < ℓ := hℓ
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hℓ0, div_le_iff₀ hℓ0]
  refine (abs_integral_increment_cube_le_of_holder hu hH hℓ0.le).trans (le_of_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (ℓ ^ α) 3, ← Real.rpow_mul hℓ0.le, mul_assoc,
    ← Real.rpow_add_one hℓ0.ne']
  congr 2
  push_cast
  ring

/-- **No flux law above the `1/3` threshold.**  A Hölder field of exponent `α > 1/3` satisfies no
linear third-order law `c ℓ ≤ |∫₀¹ (δ_ℓ u)³ dx|`, `c > 0`. -/
theorem not_flux_of_holder (hu : Measurable u) (hH : ∀ x y, |u x - u y| ≤ L * |x - y| ^ α)
    (hα : 1 / 3 < α) {c : ℝ} (hc : 0 < c) :
    ¬ ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ x, increment u ℓ x ^ 3 ∂unitMeasure| := by
  intro hflux
  have h := (flux_tendsto_zero_of_holder hu hH hα).abs
  rw [abs_zero] at h
  have h2 := h.eventually (gt_mem_nhds hc)
  obtain ⟨ℓ, h3, h4, h5⟩ := (hflux.and (h2.and self_mem_nhdsWithin)).exists
  have hℓ0 : (0 : ℝ) < ℓ := h5
  rw [abs_div, abs_of_pos hℓ0, div_lt_iff₀ hℓ0] at h4
  linarith

/-- **Hölder regularity bounds the exponents from below**: `α p ≤ ζ_p`, whenever the structure
function of order `p` has an exponent and is positive at all small scales.  (For a constant
field all structure functions of positive order vanish, and their totalised logarithmic
exponents are `0`.) -/
theorem scalingExponent_ge_of_holder (hu : Measurable u)
    (hH : ∀ x y, |u x - u y| ≤ L * |x - y| ^ α) {p ζ : ℝ} (hp : 0 ≤ p)
    (hζ : HasScalingExponent (structureFunction unitMeasure (increment u) p) ζ)
    (hpos : ∀ᶠ ℓ in 𝓝[>] 0, 0 < structureFunction unitMeasure (increment u) p ℓ) :
    α * p ≤ ζ := by
  have hL0 : 0 ≤ L := holder_const_nonneg hH
  refine hζ.le_of_le (hasScalingExponent_rpow (α * p)) (C := (L + 1) ^ p)
    (Real.rpow_pos_of_pos (by linarith) p) ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with ℓ h1 hℓ
  have hℓ0 : (0 : ℝ) < ℓ := hℓ
  refine ⟨h1, (structureFunction_le_of_holder hu hH hp hℓ0.le).trans ?_⟩
  have hpow : 0 ≤ ℓ ^ α := Real.rpow_nonneg hℓ0.le _
  rw [Real.rpow_mul hℓ0.le, ← Real.mul_rpow (by linarith) hpow]
  exact Real.rpow_le_rpow (mul_nonneg hL0 hpow)
    (mul_le_mul_of_nonneg_right (by linarith) hpow) hp

end Holder

/-! ### Lipschitz fields -/

section Lipschitz

variable {u : ℝ → ℝ} {L : ℝ}

/-- A function satisfying a Lipschitz estimate is continuous. -/
theorem continuous_of_lipschitz (hL : ∀ x y, |u x - u y| ≤ L * |x - y|) : Continuous u := by
  refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal']
  exact (hL x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- A Lipschitz estimate is a Hölder estimate of exponent `1`. -/
theorem holder_one_of_lipschitz (hL : ∀ x y, |u x - u y| ≤ L * |x - y|) :
    ∀ x y, |u x - u y| ≤ L * |x - y| ^ (1 : ℝ) := fun x y => by
  rw [Real.rpow_one]
  exact hL x y

/-- **Telescoping.**  For a Lipschitz function,
`∫_a^b (u (x + ℓ) - u x) dx = ∫_b^{b+ℓ} u - ∫_a^{a+ℓ} u ≥ ℓ (u b - u a - 2 L ℓ)`. -/
theorem integral_increment_ge_of_lipschitz (hL : ∀ x y, |u x - u y| ≤ L * |x - y|) (a b : ℝ)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ℓ * (u b - u a - 2 * L * ℓ) ≤ ∫ x in a..b, (u (x + ℓ) - u x) := by
  have hL0 : 0 ≤ L := holder_const_nonneg (holder_one_of_lipschitz hL)
  have hc : Continuous u := continuous_of_lipschitz hL
  have hi : ∀ c d : ℝ, IntervalIntegrable u volume c d := fun c d => hc.intervalIntegrable c d
  have hci : IntervalIntegrable (fun x => u (x + ℓ)) volume a b :=
    (hc.comp (continuous_id.add continuous_const)).intervalIntegrable a b
  have hti : ∀ c : ℝ, IntervalIntegrable (fun s => u (c + s)) volume 0 ℓ := fun c =>
    (hc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 ℓ
  have e1 : ∫ x in a..b, (u (x + ℓ) - u x) =
      (∫ x in b..b + ℓ, u x) - ∫ x in a..a + ℓ, u x := by
    rw [intervalIntegral.integral_sub hci (hi a b), intervalIntegral.integral_comp_add_right u ℓ,
      intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
      intervalIntegral.integral_symm a (a + ℓ), intervalIntegral.integral_symm b (b + ℓ)]
    ring
  have e2 : ∀ c : ℝ, ∫ x in c..c + ℓ, u x = ∫ s in (0 : ℝ)..ℓ, u (c + s) := fun c => by
    rw [intervalIntegral.integral_comp_add_left u c, add_zero]
  have h3 : ∫ _ in (0 : ℝ)..ℓ, (u b - u a - 2 * L * ℓ) = ℓ * (u b - u a - 2 * L * ℓ) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [e1, e2 b, e2 a, ← intervalIntegral.integral_sub (hti b) (hti a), ← h3]
  refine intervalIntegral.integral_mono_on hℓ intervalIntegrable_const ((hti b).sub (hti a))
    fun s hs => ?_
  have h4 := abs_le.mp (hL (b + s) b)
  have h5 := abs_le.mp (hL (a + s) a)
  rw [add_sub_cancel_left, abs_of_nonneg hs.1] at h4 h5
  have h6 : L * s ≤ L * ℓ := mul_le_mul_of_nonneg_left hs.2 hL0
  linarith [h4.1, h5.2]

/-- **The first-order structure function of a Lipschitz field** is bounded below in terms of the
variation of `u` between two points of the unit cell:
`∫₀¹ |u (x + ℓ) - u x| dx ≥ ℓ (|u b - u a| - 2 L ℓ)`. -/
theorem integral_abs_increment_ge_of_lipschitz (hL : ∀ x y, |u x - u y| ≤ L * |x - y|)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ℓ * (|u b - u a| - 2 * L * ℓ) ≤ ∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| := by
  have hc : Continuous u := continuous_of_lipschitz hL
  have hci : Continuous fun x => u (x + ℓ) - u x :=
    (hc.comp (continuous_id.add continuous_const)).sub hc
  have h1 := integral_increment_ge_of_lipschitz hL a b hℓ
  have h2 := integral_increment_ge_of_lipschitz hL b a hℓ
  rw [intervalIntegral.integral_symm a b] at h2
  have h3 : ℓ * (|u b - u a| - 2 * L * ℓ) ≤ |∫ x in a..b, (u (x + ℓ) - u x)| := by
    rcases abs_cases (u b - u a) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      exact h1.trans (le_abs_self _)
    · rw [h]
      refine le_trans ?_ (neg_le_abs _)
      have e : ℓ * (-(u b - u a) - 2 * L * ℓ) = ℓ * (u a - u b - 2 * L * ℓ) := by ring
      linarith
  have h4 : |∫ x in a..b, (u (x + ℓ) - u x)| ≤ ∫ x in a..b, |u (x + ℓ) - u x| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have h5 : ∫ x in a..b, |u (x + ℓ) - u x| ≤ ∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| :=
    intervalIntegral.integral_mono_interval ha hab hb (ae_of_all _ fun x => abs_nonneg _)
      (hci.abs.intervalIntegrable 0 1)
  exact h3.trans (h4.trans h5)

/-- `S₁(ℓ) ≥ (|u b - u a| / 2) ℓ` at the scales `ℓ ≤ |u b - u a| / (4 L)`. -/
theorem structureFunction_one_ge_of_lipschitz (hL : ∀ x y, |u x - u y| ≤ L * |x - y|)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ * (4 * L) ≤ |u b - u a|) :
    |u b - u a| / 2 * ℓ ≤ structureFunction unitMeasure (increment u) 1 ℓ := by
  rw [structureFunction_unit]
  simp only [Real.rpow_one]
  refine le_trans ?_ (integral_abs_increment_ge_of_lipschitz hL ha hab hb hℓ0)
  linarith [mul_nonneg hℓ0 (sub_nonneg.mpr hℓ)]

/-- A Lipschitz function which takes two different values has a positive Lipschitz constant. -/
theorem lipschitz_const_pos (hL : ∀ x y, |u x - u y| ≤ L * |x - y|) {a b : ℝ}
    (hne : u a ≠ u b) : 0 < L := by
  by_contra hcon
  have h := hL b a
  have h1 : L * |b - a| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) (abs_nonneg _)
  have h2 : 0 < |u b - u a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  linarith

/-- **Regular fields have the trivial exponents.**  Let `u` be Lipschitz and not constant on the
unit cell (`u a ≠ u b` for some `0 ≤ a ≤ b ≤ 1`).  Then for every order `p ≥ 0` the structure
function `S_p(ℓ) = ∫₀¹ |u (x + ℓ) - u x|^p dx` has the scaling exponent `ζ_p = p`. -/
theorem hasScalingExponent_of_lipschitz (hL : ∀ x y, |u x - u y| ≤ L * |x - y|) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hne : u a ≠ u b) {p : ℝ} (hp : 0 ≤ p) :
    HasScalingExponent (structureFunction unitMeasure (increment u) p) p := by
  have hc : Continuous u := continuous_of_lipschitz hL
  have hD : 0 < |u b - u a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hD2 : 0 < |u b - u a| / 2 := half_pos hD
  have hLpos : 0 < L := lipschitz_const_pos hL hne
  have hH := holder_one_of_lipschitz hL
  have hup : ∀ ℓ : ℝ, 0 < ℓ →
      structureFunction unitMeasure (increment u) p ℓ ≤ L ^ p * ℓ ^ p := fun ℓ hℓ => by
    have h := structureFunction_le_of_holder hc.measurable hH hp hℓ.le
    rwa [Real.rpow_one, Real.mul_rpow hLpos.le hℓ.le] at h
  have hδ : 0 < |u b - u a| / (4 * L) := div_pos hD (by positivity)
  have hlow : ∀ ℓ : ℝ, 0 < ℓ → ℓ < |u b - u a| / (4 * L) →
      |u b - u a| / 2 * ℓ ≤ structureFunction unitMeasure (increment u) 1 ℓ := fun ℓ hℓ0 hℓ =>
    structureFunction_one_ge_of_lipschitz hL ha hab hb hℓ0.le
      ((lt_div_iff₀ (by positivity)).mp hℓ).le
  rcases le_or_gt 1 p with hp1 | hp1
  · -- orders `p ≥ 1`: Lyapunov's inequality `S₁ ^ p ≤ S_p`
    refine hasScalingExponent_of_bounds (c := (|u b - u a| / 2) ^ p) (C := L ^ p)
      (Real.rpow_pos_of_pos hD2 p) ?_
    filter_upwards [eventually_lt_of_pos hδ] with ℓ hℓ
    refine ⟨?_, hup ℓ hℓ.1⟩
    have hmeas : AEStronglyMeasurable (increment u ℓ) unitMeasure :=
      (measurable_increment hc.measurable ℓ).aestronglyMeasurable
    have hint : Integrable (fun x => |increment u ℓ x| ^ p) unitMeasure :=
      integrable_abs_rpow_of_bounded hmeas hp
        (ae_of_all _ (abs_increment_le_of_holder hH hℓ.1.le))
    have h1 := absMoment_rpow_le hmeas one_pos hp1 hint
    rw [div_one] at h1
    calc (|u b - u a| / 2) ^ p * ℓ ^ p = (|u b - u a| / 2 * ℓ) ^ p :=
          (Real.mul_rpow hD2.le hℓ.1.le).symm
      _ ≤ structureFunction unitMeasure (increment u) 1 ℓ ^ p :=
          Real.rpow_le_rpow (mul_nonneg hD2.le hℓ.1.le) (hlow ℓ hℓ.1 hℓ.2) hp
      _ ≤ structureFunction unitMeasure (increment u) p ℓ := h1
  · -- orders `p < 1`: `S₁ ≤ (L ℓ) ^ (1 - p) S_p`
    refine hasScalingExponent_of_bounds (c := |u b - u a| / 2 / L ^ (1 - p)) (C := L ^ p)
      (div_pos hD2 (Real.rpow_pos_of_pos hLpos _)) ?_
    filter_upwards [eventually_lt_of_pos hδ] with ℓ hℓ
    refine ⟨?_, hup ℓ hℓ.1⟩
    have hmeas : AEStronglyMeasurable (increment u ℓ) unitMeasure :=
      (measurable_increment hc.measurable ℓ).aestronglyMeasurable
    have h1 := absMoment_le_of_bounded hmeas hp hp1.le
      (ae_of_all _ (abs_increment_le_of_holder hH hℓ.1.le))
    rw [Real.rpow_one, Real.mul_rpow hLpos.le hℓ.1.le] at h1
    have hsplit : ℓ ^ p * ℓ ^ (1 - p) = ℓ := by
      rw [← Real.rpow_add hℓ.1, show p + (1 - p) = (1 : ℝ) by ring, Real.rpow_one]
    have hpos : 0 < ℓ ^ (1 - p) := Real.rpow_pos_of_pos hℓ.1 _
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]
    refine le_of_mul_le_mul_right ?_ hpos
    calc |u b - u a| / 2 * ℓ ^ p * ℓ ^ (1 - p) = |u b - u a| / 2 * ℓ := by
          rw [mul_assoc, hsplit]
      _ ≤ structureFunction unitMeasure (increment u) 1 ℓ := hlow ℓ hℓ.1 hℓ.2
      _ ≤ L ^ (1 - p) * ℓ ^ (1 - p) * structureFunction unitMeasure (increment u) p ℓ := h1
      _ = structureFunction unitMeasure (increment u) p ℓ * L ^ (1 - p) * ℓ ^ (1 - p) := by
          ring

/-- The increments of a Lipschitz field which is not constant on the unit cell form a family
with exponents `ζ_p = p`. -/
theorem hasExponents_of_lipschitz (hL : ∀ x y, |u x - u y| ≤ L * |x - y|) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hne : u a ≠ u b) :
    HasExponents unitMeasure (increment u) (fun p => p) where
  measurable := Eventually.of_forall fun ℓ =>
    (measurable_increment (continuous_of_lipschitz hL).measurable ℓ).aestronglyMeasurable
  integrable := fun p hp => by
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    have hℓ0 : (0 : ℝ) < ℓ := hℓ
    exact integrable_abs_rpow_of_bounded
      (measurable_increment (continuous_of_lipschitz hL).measurable ℓ).aestronglyMeasurable hp
      (ae_of_all _ (abs_increment_le_of_holder (holder_one_of_lipschitz hL) hℓ0.le))
  exponent := fun _ hp => hasScalingExponent_of_lipschitz hL ha hab hb hne hp

/-- **Bounded flatness.**  For a Lipschitz field which is not constant on the unit cell
(`u a ≠ u b` for some `0 ≤ a ≤ b ≤ 1`), the flatness `S₄ / S₂²` of the increments stays bounded
as `ℓ → 0⁺`. -/
theorem flatness_le_of_lipschitz (hL : ∀ x y, |u x - u y| ≤ L * |x - y|) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hne : u a ≠ u b) :
    ∀ᶠ ℓ in 𝓝[>] 0, structureFunction unitMeasure (increment u) 4 ℓ /
      structureFunction unitMeasure (increment u) 2 ℓ ^ 2 ≤ (2 * L / |u b - u a|) ^ 4 := by
  have hc : Continuous u := continuous_of_lipschitz hL
  have hD : 0 < |u b - u a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hD2 : 0 < |u b - u a| / 2 := half_pos hD
  have hLpos : 0 < L := lipschitz_const_pos hL hne
  have hH := holder_one_of_lipschitz hL
  have hδ : 0 < |u b - u a| / (4 * L) := div_pos hD (by positivity)
  filter_upwards [eventually_lt_of_pos hδ] with ℓ hℓ
  have hmeas : AEStronglyMeasurable (increment u ℓ) unitMeasure :=
    (measurable_increment hc.measurable ℓ).aestronglyMeasurable
  have hbdd : ∀ᵐ x ∂unitMeasure, |increment u ℓ x| ≤ L * ℓ ^ (1 : ℝ) :=
    ae_of_all _ (abs_increment_le_of_holder hH hℓ.1.le)
  have h4 : structureFunction unitMeasure (increment u) 4 ℓ ≤ (L * ℓ) ^ 4 := by
    have h := structureFunction_le_of_holder hc.measurable hH (p := 4) (by norm_num) hℓ.1.le
    have e : (L * ℓ) ^ (4 : ℝ) = (L * ℓ) ^ 4 := by
      rw [← Real.rpow_natCast]
      norm_num
    rwa [Real.rpow_one, e] at h
  have h2 := absMoment_rpow_le hmeas one_pos (by norm_num : (1 : ℝ) ≤ 2)
    (integrable_abs_rpow_of_bounded hmeas (by norm_num) hbdd)
  rw [div_one, Real.rpow_two] at h2
  have h1 := structureFunction_one_ge_of_lipschitz hL ha hab hb hℓ.1.le
    ((lt_div_iff₀ (by positivity)).mp hℓ.2).le
  have hpos : 0 < (|u b - u a| / 2 * ℓ) ^ 2 := pow_pos (mul_pos hD2 hℓ.1) 2
  have h3 : (|u b - u a| / 2 * ℓ) ^ 2 ≤ structureFunction unitMeasure (increment u) 2 ℓ :=
    (pow_le_pow_left₀ (mul_nonneg hD2.le hℓ.1.le) h1 2).trans h2
  calc structureFunction unitMeasure (increment u) 4 ℓ /
        structureFunction unitMeasure (increment u) 2 ℓ ^ 2
      ≤ (L * ℓ) ^ 4 / ((|u b - u a| / 2 * ℓ) ^ 2) ^ 2 :=
        div_le_div₀ (by positivity) h4 (pow_pos hpos 2) (pow_le_pow_left₀ hpos.le h3 2)
    _ = (2 * L / |u b - u a|) ^ 4 := by
        rw [div_pow, div_eq_div_iff (pow_pos hpos 2).ne' (pow_pos hD 4).ne']
        ring

end Lipschitz

end Intermittency
