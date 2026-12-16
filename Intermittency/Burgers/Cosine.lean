/-
Intermittency/Burgers/Cosine.lean

The cosine initial potential of the Burgers figures: its velocity, breaking time, preshock
coefficients, range, and the symmetric pairs of minimisers after the breaking time.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.ShockFormation

/-!
# The cosine initial potential

The Burgers figures of the manuscript use the `1`-periodic initial potential
`ψ z = cos (2πz) / (4π²)`, whose derivative is the initial velocity `u₀ z = -sin (2πz) / (2π)`.
This file proves the facts about this example that the text states.

* `hasDerivAt_cosinePotential`, `hasDerivAt_cosineVelocity`: `ψ' = u₀` and `u₀' z = -cos (2πz)`.
* `neg_one_le_deriv_cosineVelocity`, `deriv_cosineVelocity_eq_neg_one_iff`: `u₀' ≥ -1`, with
  equality exactly at the integers.
* `abs_cosineVelocity_sub_le`, `neg_le_cosineVelocity_sub`, `hasDerivAt_cosineVelocity_zero`: the
  hypotheses of `burgers_exponent_transition` with `L = 1`, `m = 1` and `y₀ = 0`; hence
  `cosine_exponent_transition`: the breaking time is `1`.
* `iteratedDeriv_three_cosineVelocity`, `cosine_preshock_coefficients`: `u₀'''(0) = 4π²`, so
  `b = u₀'''(0)/6 = 2π²/3` and `(1⁴/b)^(1/3) = (3/(2π²))^(1/3)`.
* `cosinePotential_sSup_sub_sInf`, `cosine_bifractal_threshold`, `cosine_bifractal_threshold_le`,
  `cosine_bifractal`: the range of `ψ` has length `1/(2π²)`, so the sufficient time
  `1/(8 (ψ b - ψ a))` of `burgers_bifractal` is at best `π²/4`, and this value is attained.
* `cosine_selection_ne_int`, `cosine_isMinimiser_neg_iff`, `cosine_two_minimisers`: for `t > 1`
  no Hopf–Lax selection takes an integer value, and at `x = 0` the minimisers come in pairs
  `± z`, so there are two distinct minimisers.
-/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped Real

namespace Intermittency

/-- The cosine initial potential `ψ z = cos (2πz) / (4π²)`. -/
noncomputable def cosinePotential (z : ℝ) : ℝ := Real.cos (2 * π * z) / (4 * π ^ 2)

/-- The cosine initial velocity `u₀ z = -sin (2πz) / (2π)`, the derivative of
`cosinePotential`. -/
noncomputable def cosineVelocity (z : ℝ) : ℝ := -Real.sin (2 * π * z) / (2 * π)

/-! ### Derivatives -/

/-- The derivative of the cosine potential is the cosine velocity. -/
theorem hasDerivAt_cosinePotential (z : ℝ) :
    HasDerivAt cosinePotential (cosineVelocity z) z := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h := (((hasDerivAt_id' z).const_mul (2 * π)).cos).div_const (4 * π ^ 2)
  refine h.congr_deriv ?_
  rw [cosineVelocity]
  field_simp
  ring

theorem deriv_cosinePotential : deriv cosinePotential = cosineVelocity :=
  funext fun z => (hasDerivAt_cosinePotential z).deriv

/-- The derivative of the cosine velocity is `u₀' z = -cos (2πz)`. -/
theorem hasDerivAt_cosineVelocity (z : ℝ) :
    HasDerivAt cosineVelocity (-Real.cos (2 * π * z)) z := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have h := ((((hasDerivAt_id' z).const_mul (2 * π)).sin).neg).div_const (2 * π)
  refine h.congr_deriv ?_
  field_simp

theorem deriv_cosineVelocity (z : ℝ) : deriv cosineVelocity z = -Real.cos (2 * π * z) :=
  (hasDerivAt_cosineVelocity z).deriv

/-- The velocity gradient of the cosine example is at least `-1`. -/
theorem neg_one_le_deriv_cosineVelocity (z : ℝ) : -1 ≤ deriv cosineVelocity z := by
  rw [deriv_cosineVelocity]
  exact neg_le_neg (Real.cos_le_one _)

/-- The velocity gradient of the cosine example equals `-1` exactly at the integers. -/
theorem deriv_cosineVelocity_eq_neg_one_iff (z : ℝ) :
    deriv cosineVelocity z = -1 ↔ ∃ n : ℤ, z = n := by
  have h2π : 2 * π ≠ 0 := by positivity
  rw [deriv_cosineVelocity, neg_inj, Real.cos_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply mul_left_cancel₀ h2π
    rw [← hn]
    ring
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-- At every integer the cosine velocity has slope `-1`. -/
theorem hasDerivAt_cosineVelocity_int (n : ℤ) : HasDerivAt cosineVelocity (-1) n := by
  have h := hasDerivAt_cosineVelocity n
  have hc : Real.cos (2 * π * n) = 1 := (Real.cos_eq_one_iff _).2 ⟨n, by ring⟩
  rwa [hc] at h

theorem hasDerivAt_cosineVelocity_zero : HasDerivAt cosineVelocity (-1) 0 := by
  have h := hasDerivAt_cosineVelocity_int 0
  rwa [Int.cast_zero] at h

/-! ### The hypotheses of the exponent transition -/

/-- The cosine velocity is Lipschitz with constant `1`. -/
theorem abs_cosineVelocity_sub_le (a b : ℝ) :
    |cosineVelocity a - cosineVelocity b| ≤ 1 * |a - b| := by
  have h2π : 0 < 2 * π := by positivity
  have h := Real.abs_sin_sub_sin_le (2 * π * a) (2 * π * b)
  have e1 : cosineVelocity a - cosineVelocity b =
      -(Real.sin (2 * π * a) - Real.sin (2 * π * b)) / (2 * π) := by
    simp only [cosineVelocity]
    ring
  have e2 : |2 * π * a - 2 * π * b| = 2 * π * |a - b| := by
    rw [← mul_sub, abs_mul, abs_of_pos h2π]
  rw [e1, abs_div, abs_neg, abs_of_pos h2π, div_le_iff₀ h2π, one_mul]
  rw [e2] at h
  linarith

/-- The difference quotients of the cosine velocity are at least `-1`. -/
theorem neg_le_cosineVelocity_sub {a b : ℝ} (hab : a ≤ b) :
    -(1 * (b - a)) ≤ cosineVelocity b - cosineVelocity a := by
  have h := abs_cosineVelocity_sub_le b a
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h
  linarith [neg_abs_le (cosineVelocity b - cosineVelocity a)]

theorem abs_cosinePotential_le (z : ℝ) : |cosinePotential z| ≤ 1 / (4 * π ^ 2) := by
  have hd : 0 < 4 * π ^ 2 := by positivity
  rw [cosinePotential, abs_div, abs_of_pos hd]
  exact (div_le_div_iff_of_pos_right hd).2 (Real.abs_cos_le_one _)

theorem cosinePotential_periodic : Function.Periodic cosinePotential 1 := by
  intro z
  simp only [cosinePotential]
  rw [show 2 * π * (z + 1) = 2 * π * z + 2 * π by ring, Real.cos_add_two_pi]

theorem continuous_cosinePotential : Continuous cosinePotential := by
  unfold cosinePotential
  fun_prop

theorem cosinePotential_neg (z : ℝ) : cosinePotential (-z) = cosinePotential z := by
  simp only [cosinePotential, mul_neg, Real.cos_neg]

theorem cosinePotential_zero : cosinePotential 0 = 1 / (4 * π ^ 2) := by
  rw [cosinePotential, mul_zero, Real.cos_zero]

theorem cosinePotential_half : cosinePotential (1 / 2) = -(1 / (4 * π ^ 2)) := by
  rw [cosinePotential, show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi, neg_div]

/-- **The breaking time of the cosine example is `1`.**  The cosine velocity satisfies the
hypotheses of `burgers_exponent_transition` with `L = 1`, `m = 1` and `y₀ = 0`.  Hence every
periodic Hopf–Lax velocity at time `t > 0` has the exponents `ζ_p = p` if `t < 1` and
`ζ_p = min p 1` if `t > 1`. -/
theorem cosine_exponent_transition {t : ℝ} (ht : 0 < t) {y : ℝ → ℝ}
    (hsel : IsHopfLaxSelection cosinePotential t y) (hy : ∀ x, y (x + 1) = y x + 1) :
    (t < 1 → HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => p)) ∧
      (1 < t →
        HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => min p 1)) := by
  have h := burgers_exponent_transition (L := 1) (m := 1) (y₀ := 0) abs_cosinePotential_le
    hasDerivAt_cosinePotential abs_cosineVelocity_sub_le
    (fun a b hab => neg_le_cosineVelocity_sub hab) one_pos hasDerivAt_cosineVelocity_zero ht hsel
    hy
  rw [div_one] at h
  exact h

/-- Periodic Hopf–Lax selections for the cosine potential exist at every positive time. -/
theorem exists_cosine_selection {t : ℝ} (ht : 0 < t) :
    ∃ y : ℝ → ℝ, IsHopfLaxSelection cosinePotential t y ∧ ∀ x, y (x + 1) = y x + 1 :=
  exists_isHopfLaxSelection_periodic continuous_cosinePotential abs_cosinePotential_le
    cosinePotential_periodic ht

/-! ### The preshock coefficients -/

/-- The third derivative of the cosine velocity at the preshock point `0` is `4π²`. -/
theorem iteratedDeriv_three_cosineVelocity : iteratedDeriv 3 cosineVelocity 0 = 4 * π ^ 2 := by
  have h1 : deriv cosineVelocity = fun z => -Real.cos (2 * π * z) :=
    funext deriv_cosineVelocity
  have h2 : deriv (fun z => -Real.cos (2 * π * z)) = fun z => 2 * π * Real.sin (2 * π * z) := by
    funext z
    have h : HasDerivAt (fun z => -Real.cos (2 * π * z)) (2 * π * Real.sin (2 * π * z)) z :=
      (((hasDerivAt_id' z).const_mul (2 * π)).cos).neg.congr_deriv (by ring)
    exact h.deriv
  have h3 : deriv (fun z => 2 * π * Real.sin (2 * π * z)) =
      fun z => 4 * π ^ 2 * Real.cos (2 * π * z) := by
    funext z
    have h : HasDerivAt (fun z => 2 * π * Real.sin (2 * π * z))
        (4 * π ^ 2 * Real.cos (2 * π * z)) z :=
      ((((hasDerivAt_id' z).const_mul (2 * π)).sin).const_mul (2 * π)).congr_deriv (by ring)
    exact h.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3]
  simp only [mul_zero, Real.cos_zero, mul_one]

/-- **Preshock coefficients of the cosine example.**  With `m = 1`, the cubic coefficient
`b = u₀'''(0)/6` equals `2π²/3`, and the preshock length scale `(m⁴/b)^(1/3)` equals
`(3/(2π²))^(1/3)`. -/
theorem cosine_preshock_coefficients :
    iteratedDeriv 3 cosineVelocity 0 / 6 = 2 * π ^ 2 / 3 ∧
      ((1 : ℝ) ^ 4 / (iteratedDeriv 3 cosineVelocity 0 / 6)) ^ (1 / 3 : ℝ) =
        (3 / (2 * π ^ 2)) ^ (1 / 3 : ℝ) := by
  have hb : iteratedDeriv 3 cosineVelocity 0 / 6 = 2 * π ^ 2 / 3 := by
    rw [iteratedDeriv_three_cosineVelocity]
    ring
  refine ⟨hb, ?_⟩
  rw [hb, one_pow, one_div_div]

/-! ### The range of the potential and the bifractal threshold -/

/-- **Range of the cosine potential**: `sup ψ - inf ψ = 1/(2π²)`. -/
theorem cosinePotential_sSup_sub_sInf :
    sSup (range cosinePotential) - sInf (range cosinePotential) = 1 / (2 * π ^ 2) := by
  have hmax : IsGreatest (range cosinePotential) (1 / (4 * π ^ 2)) := by
    refine ⟨⟨0, cosinePotential_zero⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (le_abs_self _).trans (abs_cosinePotential_le z)
  have hmin : IsLeast (range cosinePotential) (-(1 / (4 * π ^ 2))) := by
    refine ⟨⟨1 / 2, cosinePotential_half⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact neg_le_of_abs_le (abs_cosinePotential_le z)
  rw [hmax.csSup_eq, hmin.csInf_eq]
  ring

/-- **The bifractal threshold of the cosine example**: with `a = 1/2` and `b = 0`, the sufficient
time `1/(8 (ψ b - ψ a))` of `burgers_bifractal` is `π²/4`. -/
theorem cosine_bifractal_threshold :
    1 / (8 * (cosinePotential 0 - cosinePotential (1 / 2))) = π ^ 2 / 4 := by
  have e : 8 * (cosinePotential 0 - cosinePotential (1 / 2)) = 4 / π ^ 2 := by
    rw [cosinePotential_zero, cosinePotential_half]
    ring
  rw [e, one_div_div]

/-- No choice of `a` and `b` gives a sufficient time below `π²/4`. -/
theorem cosine_bifractal_threshold_le {a b : ℝ} (hab : cosinePotential a < cosinePotential b) :
    π ^ 2 / 4 ≤ 1 / (8 * (cosinePotential b - cosinePotential a)) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hd : 0 < cosinePotential b - cosinePotential a := sub_pos.2 hab
  have hb := (le_abs_self _).trans (abs_cosinePotential_le b)
  have ha := neg_le_of_abs_le (abs_cosinePotential_le a)
  have hle : cosinePotential b - cosinePotential a ≤ 2 / (4 * π ^ 2) := by
    have e : 2 / (4 * π ^ 2) = 1 / (4 * π ^ 2) + 1 / (4 * π ^ 2) := by ring
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc π ^ 2 / 4 * (8 * (cosinePotential b - cosinePotential a))
      ≤ π ^ 2 / 4 * (8 * (2 / (4 * π ^ 2))) := by gcongr
    _ = π ^ 2 / π ^ 2 := by ring
    _ = 1 := div_self (pow_ne_zero 2 hπ)

/-- **Bifractality of the cosine example after `π²/4`.**  For `t > π²/4` every periodic Hopf–Lax
velocity of the cosine potential has the exponents `min p 1`, unbounded flatness and a signed
third moment at most `-c ℓ` at small scales (`burgers_bifractal` with `a = 1/2`, `b = 0`). -/
theorem cosine_bifractal {t : ℝ} (ht : π ^ 2 / 4 < t) {y : ℝ → ℝ}
    (hsel : IsHopfLaxSelection cosinePotential t y) (hy : ∀ x, y (x + 1) = y x + 1) :
    HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => min p 1) ∧
      Tendsto (fun ℓ => structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 4 ℓ /
        structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 2 ℓ ^ 2)
        (𝓝[>] 0) atTop ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ ℓ in 𝓝[>] 0,
        ∫ x, increment (hopfLaxVelocity t y) ℓ x ^ 3 ∂unitMeasure ≤ -(c * ℓ) := by
  have hlt : cosinePotential (1 / 2) < cosinePotential 0 := by
    rw [cosinePotential_zero, cosinePotential_half]
    have : 0 < 1 / (4 * π ^ 2) := by positivity
    linarith
  exact burgers_bifractal abs_cosinePotential_le cosinePotential_periodic hlt
    (by rw [cosine_bifractal_threshold]; exact ht) hsel hy

/-! ### Minimisers after the breaking time -/

/-- **After the breaking time no characteristic starts at an integer.**  For `t > 1`, no
Hopf–Lax selection of the cosine potential at time `t` takes an integer value. -/
theorem cosine_selection_ne_int {t : ℝ} (ht : 1 < t) {y : ℝ → ℝ}
    (hsel : IsHopfLaxSelection cosinePotential t y) (x : ℝ) (n : ℤ) : y x ≠ n := by
  have ht0 : 0 < t := by linarith
  obtain ⟨s, hs⟩ := exists_second_difference_lt_of_hasDerivAt hasDerivAt_cosinePotential
    (hasDerivAt_cosineVelocity_int n) ht0 (by rw [one_mul]; exact ht)
  exact hsel.ne_of_second_difference_lt ht0 hs x

/-- For `t > 1`, no Hopf–Lax selection of the cosine potential at time `t` takes the value `0`. -/
theorem cosine_selection_ne_zero {t : ℝ} (ht : 1 < t) {y : ℝ → ℝ}
    (hsel : IsHopfLaxSelection cosinePotential t y) (x : ℝ) : y x ≠ 0 := by
  have h := cosine_selection_ne_int ht hsel x 0
  rwa [Int.cast_zero] at h

/-- **Minimisers at `x = 0` come in pairs.**  For every `t`, `z` minimises
`w ↦ ψ w + w²/(2t)` if and only if `-z` does. -/
theorem cosine_isMinimiser_neg_iff (t z : ℝ) :
    (∀ w, cosinePotential z + z ^ 2 / (2 * t) ≤ cosinePotential w + w ^ 2 / (2 * t)) ↔
      ∀ w, cosinePotential (-z) + (-z) ^ 2 / (2 * t) ≤ cosinePotential w + w ^ 2 / (2 * t) := by
  rw [cosinePotential_neg, neg_sq]

/-- **Two minimisers at `x = 0` after the breaking time.**  For `t > 1` and a Hopf–Lax selection
`y` of the cosine potential, `y 0` and `-(y 0)` are distinct minimisers of the Hopf–Lax
functional at `x = 0`. -/
theorem cosine_two_minimisers {t : ℝ} (ht : 1 < t) {y : ℝ → ℝ}
    (hsel : IsHopfLaxSelection cosinePotential t y) :
    y 0 ≠ -y 0 ∧
      (∀ w, cosinePotential (y 0) + (0 - y 0) ^ 2 / (2 * t) ≤
        cosinePotential w + (0 - w) ^ 2 / (2 * t)) ∧
      ∀ w, cosinePotential (-y 0) + (0 - -y 0) ^ 2 / (2 * t) ≤
        cosinePotential w + (0 - w) ^ 2 / (2 * t) := by
  refine ⟨fun h => cosine_selection_ne_zero ht hsel 0 (by linarith), hsel 0, fun w => ?_⟩
  have e : (0 - -y 0) ^ 2 = (0 - y 0) ^ 2 := by ring
  rw [cosinePotential_neg, e]
  exact hsel 0 w

end Intermittency
