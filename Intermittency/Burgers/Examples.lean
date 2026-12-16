/-
Intermittency/Burgers/Examples.lean

The two explicit examples of the Burgers sections: the cosine potential, whose minimisers keep
the sign of `x` and which has a shock at `x = 0` after the breaking time, and the sawtooth, whose
increments take exactly two values.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.Cosine
public import Intermittency.Burgers.Sawtooth

/-!
# The cosine potential and the sawtooth

**The cosine potential** `ψ z = cos (2πz) / (4π²)` (`Intermittency.Burgers.Cosine`).

* `cosine_isMinimiser_pos`, `cosine_isMinimiser_neg`: for `t > 0`, every global minimiser of the
  Hopf–Lax functional at `x` has the sign of `x`; hence `cosine_selection_pos`,
  `cosine_selection_neg` for Hopf–Lax selections.
* `le_of_isMinimiser_of_lt`: minimisers at `x < x'` are ordered, for every potential.
* `cosine_exists_shock`: for `t > 1` there is `c > 0` such that every Hopf–Lax selection
  satisfies `y x ≥ c` for `x > 0` and `y x ≤ -c` for `x < 0`: the fluid particles that start in
  `(-c, c)` have been absorbed into the shock at `x = 0`.
* `cosine_velocity_drop`: hence `u ≤ (x - c) / t` for `x > 0` and `u ≥ (x + c) / t` for `x < 0`,
  so that `u b - u a ≤ (b - a - 2 c) / t` for `a < 0 < b`: the velocity drops by at least
  `2 c / t` across `x = 0`; `cosine_hasShock` states this as a shock in the sense of `HasShock`.

**The sawtooth** `u (x, t) = (fract x - 1/2) / t` (`Intermittency.Burgers.Sawtooth`).

* `integral_comp_increment_burgersSawtooth`: for `0 < ℓ < 1` and every `F`,
  `∫₀¹ F (δ_ℓ u) = (1 - ℓ) F (ℓ / t) + ℓ F (-(1 - ℓ) / t)`.
* `measureReal_increment_burgersSawtooth`, `unitMeasure_increment_burgersSawtooth_ramp`,
  `unitMeasure_increment_burgersSawtooth_shock`: for `t ≠ 0` the increment equals `ℓ / t` (no
  shock between `x` and `x + ℓ`) on a set of measure `1 - ℓ` of the unit cell, and
  `-(1 - ℓ) / t` (a shock in between) on a set of measure `ℓ`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### The cosine potential: minimisers keep the sign of `x` -/

/-- **Minimisers of the cosine potential keep the sign of `x`.**  For `t > 0` and `x > 0`, every
global minimiser `z` of `w ↦ ψ w + (x - w)² / (2 t)`, `ψ z = cos (2πz) / (4π²)`, is positive: a
negative `z` does worse than `-z`, and `z = 0` does worse than `w = x`. -/
theorem cosine_isMinimiser_pos {t x z : ℝ} (ht : 0 < t) (hx : 0 < x)
    (hz : ∀ w, cosinePotential z + (x - z) ^ 2 / (2 * t) ≤
      cosinePotential w + (x - w) ^ 2 / (2 * t)) : 0 < z := by
  have h2t : 0 < 2 * t := by positivity
  rcases lt_trichotomy z 0 with hz0 | rfl | hz0
  · have h1 := hz (-z)
    rw [cosinePotential_neg] at h1
    have h2 : (x - -z) ^ 2 < (x - z) ^ 2 := by nlinarith
    have h3 : (x - -z) ^ 2 / (2 * t) < (x - z) ^ 2 / (2 * t) :=
      (div_lt_div_iff_of_pos_right h2t).mpr h2
    linarith
  · have h1 := hz x
    have h2 : cosinePotential x ≤ cosinePotential 0 := by
      rw [cosinePotential_zero]
      exact (le_abs_self _).trans (abs_cosinePotential_le x)
    have h3 : 0 < (x - 0) ^ 2 / (2 * t) := by
      rw [sub_zero]
      positivity
    rw [sub_self, zero_pow two_ne_zero, zero_div, add_zero] at h1
    linarith
  · exact hz0

/-- For `t > 0` and `x < 0`, every global minimiser of the cosine Hopf–Lax functional at `x` is
negative (the mirror image of `cosine_isMinimiser_pos`). -/
theorem cosine_isMinimiser_neg {t x z : ℝ} (ht : 0 < t) (hx : x < 0)
    (hz : ∀ w, cosinePotential z + (x - z) ^ 2 / (2 * t) ≤
      cosinePotential w + (x - w) ^ 2 / (2 * t)) : z < 0 := by
  have h := cosine_isMinimiser_pos (z := -z) ht (neg_pos.mpr hx) fun w => by
    have h1 := hz (-w)
    rw [cosinePotential_neg] at h1
    rw [cosinePotential_neg, show (-x - -z) ^ 2 = (x - z) ^ 2 by ring,
      show (-x - w) ^ 2 = (x - -w) ^ 2 by ring]
    exact h1
  linarith

/-- For `t > 0`, a Hopf–Lax selection of the cosine potential is positive at every `x > 0`. -/
theorem cosine_selection_pos {t : ℝ} (ht : 0 < t) {y : ℝ → ℝ}
    (hsel : IsHopfLaxSelection cosinePotential t y) {x : ℝ} (hx : 0 < x) : 0 < y x :=
  cosine_isMinimiser_pos ht hx (hsel x)

/-- For `t > 0`, a Hopf–Lax selection of the cosine potential is negative at every `x < 0`. -/
theorem cosine_selection_neg {t : ℝ} (ht : 0 < t) {y : ℝ → ℝ}
    (hsel : IsHopfLaxSelection cosinePotential t y) {x : ℝ} (hx : x < 0) : y x < 0 :=
  cosine_isMinimiser_neg ht hx (hsel x)

/-! ### The cosine potential: the shock at `x = 0` -/

/-- **Cross monotonicity of minimisers.**  For every potential and `t > 0`, a global minimiser of
the Hopf–Lax functional at `x` lies below every global minimiser at `x' > x`. -/
theorem le_of_isMinimiser_of_lt {ψ : ℝ → ℝ} {t x x' z z' : ℝ} (ht : 0 < t) (hxx' : x < x')
    (hz : ∀ w, ψ z + (x - z) ^ 2 / (2 * t) ≤ ψ w + (x - w) ^ 2 / (2 * t))
    (hz' : ∀ w, ψ z' + (x' - z') ^ 2 / (2 * t) ≤ ψ w + (x' - w) ^ 2 / (2 * t)) : z ≤ z' := by
  have h1 := hz z'
  have h2 := hz' z
  have h2t : 0 < 2 * t := by positivity
  have h3 : (x - z) ^ 2 / (2 * t) + (x' - z') ^ 2 / (2 * t) ≤
      (x - z') ^ 2 / (2 * t) + (x' - z) ^ 2 / (2 * t) := by linarith
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right h2t] at h3
  by_contra hcon
  have hlt : z' < z := not_le.mp hcon
  nlinarith [mul_pos (sub_pos.mpr hxx') (sub_pos.mpr hlt)]

/-- **The cosine potential has a shock at `x = 0` after the breaking time.**  For `t > 1` there is
`c > 0` such that every Hopf–Lax selection `y` of the cosine potential at time `t` satisfies
`y x ≥ c` for `x > 0` and `y x ≤ -c` for `x < 0`.  Here `c = |z₀|` for a minimiser `z₀ ≠ 0` at
`x = 0`; both `z₀` and `-z₀` are minimisers there (`cosine_two_minimisers`). -/
theorem cosine_exists_shock {t : ℝ} (ht : 1 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ → ℝ, IsHopfLaxSelection cosinePotential t y →
      (∀ x, 0 < x → c ≤ y x) ∧ ∀ x, x < 0 → y x ≤ -c := by
  have ht0 : 0 < t := by linarith
  obtain ⟨y₁, hy₁⟩ := exists_isHopfLaxSelection continuous_cosinePotential
    abs_cosinePotential_le ht0
  obtain ⟨hne, hmin1, hmin2⟩ := cosine_two_minimisers ht hy₁
  have hc : 0 < |y₁ 0| := abs_pos.mpr fun h => hne (by rw [h, neg_zero])
  have hplus : ∀ w, cosinePotential |y₁ 0| + (0 - |y₁ 0|) ^ 2 / (2 * t) ≤
      cosinePotential w + (0 - w) ^ 2 / (2 * t) := by
    rcases abs_choice (y₁ 0) with h | h <;> rw [h]
    exacts [hmin1, hmin2]
  have hminus : ∀ w, cosinePotential (-|y₁ 0|) + (0 - -|y₁ 0|) ^ 2 / (2 * t) ≤
      cosinePotential w + (0 - w) ^ 2 / (2 * t) := by
    rcases abs_choice (y₁ 0) with h | h <;> rw [h]
    · exact hmin2
    · rw [neg_neg]
      exact hmin1
  exact ⟨|y₁ 0|, hc, fun y hy => ⟨fun x hx => le_of_isMinimiser_of_lt ht0 hx hplus (hy x),
    fun x hx => le_of_isMinimiser_of_lt ht0 hx (hy x) hminus⟩⟩

/-- **The velocity drops across `x = 0`.**  For `t > 1` there is `c > 0` such that the velocity
`u = (x - y x) / t` of every Hopf–Lax selection of the cosine potential at time `t` satisfies
`u x ≤ (x - c) / t` for `x > 0` and `u x ≥ (x + c) / t` for `x < 0`.  Hence
`u b - u a ≤ (b - a - 2 c) / t` for `a < 0 < b`: the velocity drops by at least `2 c / t` across
`x = 0`. -/
theorem cosine_velocity_drop {t : ℝ} (ht : 1 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ → ℝ, IsHopfLaxSelection cosinePotential t y →
      (∀ x, 0 < x → hopfLaxVelocity t y x ≤ (x - c) / t) ∧
      (∀ x, x < 0 → (x + c) / t ≤ hopfLaxVelocity t y x) ∧
      ∀ a b, a < 0 → 0 < b →
        hopfLaxVelocity t y b - hopfLaxVelocity t y a ≤ (b - a - 2 * c) / t := by
  have ht0 : 0 < t := by linarith
  obtain ⟨c, hc, hshock⟩ := cosine_exists_shock ht
  refine ⟨c, hc, fun y hy => ?_⟩
  have hpos : ∀ x, 0 < x → hopfLaxVelocity t y x ≤ (x - c) / t := fun x hx =>
    (div_le_div_iff_of_pos_right ht0).mpr (by linarith [(hshock y hy).1 x hx])
  have hneg : ∀ x, x < 0 → (x + c) / t ≤ hopfLaxVelocity t y x := fun x hx =>
    (div_le_div_iff_of_pos_right ht0).mpr (by linarith [(hshock y hy).2 x hx])
  refine ⟨hpos, hneg, fun a b ha hb => ?_⟩
  have e : (b - a - 2 * c) / t = (b - c) / t - (a + c) / t := by ring
  rw [e]
  linarith [hpos b hb, hneg a ha]

/-- **The shock at `x = 0` in the sense of `HasShock`.**  For `t > 1` there is `c > 0` such that
the velocity of every Hopf–Lax selection of the cosine potential at time `t` has a shock at `0`
of strength `c / t` within the distance `c / 2`. -/
theorem cosine_hasShock {t : ℝ} (ht : 1 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ → ℝ, IsHopfLaxSelection cosinePotential t y →
      HasShock (hopfLaxVelocity t y) 0 (c / t) (c / 2) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨c, hc, hdrop⟩ := cosine_velocity_drop ht
  refine ⟨c, hc, fun y hy a b ha1 ha2 hb1 hb2 => ?_⟩
  have h := (hdrop y hy).2.2 a b ha2 hb1
  have h2 : (b - a - 2 * c) / t ≤ -(c / t) := by
    rw [← neg_div, div_le_div_iff_of_pos_right ht0]
    linarith
  linarith

/-! ### The sawtooth: the law of the increments -/

/-- **The increments of the Burgers sawtooth take two values.**  For every `t`, every `F` and
`0 < ℓ < 1`, `∫₀¹ F (δ_ℓ u) = (1 - ℓ) F (ℓ / t) + ℓ F (-(1 - ℓ) / t)` for
`u (x, t) = (fract x - 1/2) / t`. -/
theorem integral_comp_increment_burgersSawtooth (F : ℝ → ℝ) (t : ℝ) {ℓ : ℝ} (hℓ0 : 0 < ℓ)
    (hℓ1 : ℓ < 1) :
    ∫ x in (0 : ℝ)..1, F (increment (burgersSawtooth t) ℓ x) =
      (1 - ℓ) * F (ℓ / t) + ℓ * F (-(1 - ℓ) / t) := by
  have h := integral_comp_increment_sawtooth (fun d => F (d / t)) hℓ0 hℓ1
  have e : ∀ x, increment (burgersSawtooth t) ℓ x = increment sawtooth ℓ x / t := fun x => by
    simp only [increment, burgersSawtooth]
    ring
  simp only [e]
  rw [h, show (ℓ - 1) / t = -(1 - ℓ) / t by ring]

/-- **The law of the increments of the Burgers sawtooth.**  For `0 < ℓ < 1`, the set of points of
the unit cell where the increment `δ_ℓ u` takes the value `v` has measure
`(1 - ℓ) [ℓ / t = v] + ℓ [-(1 - ℓ) / t = v]`, where `[P]` is `1` if `P` holds and `0`
otherwise. -/
theorem measureReal_increment_burgersSawtooth (t v : ℝ) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    unitMeasure.real {x | increment (burgersSawtooth t) ℓ x = v} =
      (1 - ℓ) * (if ℓ / t = v then 1 else 0) + ℓ * (if -(1 - ℓ) / t = v then 1 else 0) := by
  have hmeas : MeasurableSet {x | increment (burgersSawtooth t) ℓ x = v} :=
    measurableSet_eq_fun (measurable_increment (measurable_sawtooth.div_const t) ℓ)
      measurable_const
  rw [← integral_indicator_one hmeas, integral_unitMeasure,
    ← integral_comp_increment_burgersSawtooth (fun d => if d = v then 1 else 0) t hℓ0 hℓ1]
  refine intervalIntegral.integral_congr fun x _ => ?_
  by_cases hx : increment (burgersSawtooth t) ℓ x = v <;> simp [hx]

/-- **The ramps of the sawtooth.**  For `t ≠ 0` and `0 < ℓ < 1`, the increment of the Burgers
sawtooth equals `ℓ / t` (no shock between `x` and `x + ℓ`) on a set of measure `1 - ℓ` of the unit
cell. -/
theorem unitMeasure_increment_burgersSawtooth_ramp {t ℓ : ℝ} (ht : t ≠ 0) (hℓ0 : 0 < ℓ)
    (hℓ1 : ℓ < 1) :
    unitMeasure {x | increment (burgersSawtooth t) ℓ x = ℓ / t} = ENNReal.ofReal (1 - ℓ) := by
  have hne : -(1 - ℓ) / t ≠ ℓ / t := by
    intro h
    rw [div_left_inj₀ ht] at h
    linarith
  have h := measureReal_increment_burgersSawtooth t (ℓ / t) hℓ0 hℓ1
  simp only [hne, ↓reduceIte, mul_one, mul_zero, add_zero] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top unitMeasure _), ← measureReal_def, h]

/-- **The shocks of the sawtooth.**  For `t ≠ 0` and `0 < ℓ < 1`, the increment of the Burgers
sawtooth equals `-(1 - ℓ) / t` (a shock between `x` and `x + ℓ`) on a set of measure `ℓ` of the
unit cell. -/
theorem unitMeasure_increment_burgersSawtooth_shock {t ℓ : ℝ} (ht : t ≠ 0) (hℓ0 : 0 < ℓ)
    (hℓ1 : ℓ < 1) :
    unitMeasure {x | increment (burgersSawtooth t) ℓ x = -(1 - ℓ) / t} = ENNReal.ofReal ℓ := by
  have hne : ℓ / t ≠ -(1 - ℓ) / t := by
    intro h
    rw [div_left_inj₀ ht] at h
    linarith
  have h := measureReal_increment_burgersSawtooth t (-(1 - ℓ) / t) hℓ0 hℓ1
  simp only [hne, ↓reduceIte, mul_one, mul_zero, zero_add] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top unitMeasure _), ← measureReal_def, h]

end Intermittency
