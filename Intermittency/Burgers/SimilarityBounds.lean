/-
Intermittency/Burgers/SimilarityBounds.lean

Uniform bounds near the preshock in the similarity variables: the characteristic map, its
growth before and after breaking, the location of the feet of minimisers, and the domination of
the rescaled velocity increments.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.SimilarityConvergence
public import Intermittency.Burgers.SimilarityLimits

/-!
# Uniform bounds near the preshock

Write `t = 1/m + θ`, `r = √|θ|`, `x = x₁(t) + r³ X` and `σ = (y(x) - y₁) / r` for the rescaled foot
of the Hopf–Lax selection `y`.  The characteristic relation `x = y + t u₀(y)` becomes
`X = Φ_θ(σ)` with the characteristic map

`charMap ψ m y₁ r t e σ = -m e σ + t Q'(r σ) / r³`,

where `e = sgn θ` and `Q'(s) = u₀(y₁ + s) - u₀(y₁) + m s`.  This file proves that `Φ_θ` grows
like the limit cubic, uniformly for small `θ`:

* before breaking, `Φ_θ(σ₂) - Φ_θ(σ₁) ≥ c (σ₂ - σ₁)(1 + σ₁² + σ₂²)` on the whole range of the
  feet of one period (`charMap_growth_before`);
* after breaking, the derivative of `Φ_θ` is at least `c (1 + σ²)` on each of the two branches
  `|σ| ≥ (9/10) σ₀` within the same range (`charMap_deriv_after`), and every selected foot lies
  on one of them (`chord`), i.e. `s² ≥ (81/100) σ₀² θ`;
* the feet of one period stay away from the neighbouring preshocks (`feet_range`).

`SimilarityDomination` turns the derivative bound after breaking into the growth bound on each
branch (`charMap_growth_right`, `charMap_growth_left`).  With the cube estimates of
`SimilarityProfiles` these bounds give the uniform domination of the rescaled velocity increments
(`exists_velocity_cube_bound_before`, `exists_velocity_cube_bound_after`), the jump across the
shock included.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency.Similarity

/-- Growth of a function whose derivative is at least `c (1 + σ²)` on an interval. -/
theorem growth_of_deriv_ge {f f' : ℝ → ℝ} {a b c σ₁ σ₂ : ℝ} (hc : 0 ≤ c)
    (hf : ∀ σ ∈ Icc a b, HasDerivAt f (f' σ) σ) (hf' : ∀ σ ∈ Icc a b, c * (1 + σ ^ 2) ≤ f' σ)
    (h1 : σ₁ ∈ Icc a b) (h2 : σ₂ ∈ Icc a b) (h12 : σ₁ ≤ σ₂) :
    c / 6 * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤ f σ₂ - f σ₁ := by
  have hd : ∀ σ ∈ Icc a b, HasDerivAt (fun σ => f σ - c * (σ + σ ^ 3 / 3))
      (f' σ - c * (1 + σ ^ 2)) σ := by
    intro σ hσ
    have h3 := (hf σ hσ).sub
      (((hasDerivAt_id' σ).add ((hasDerivAt_pow 3 σ).div_const 3)).const_mul c)
    rw [show (3 : ℕ) - 1 = 2 from rfl] at h3
    refine h3.congr_deriv ?_
    push_cast
    ring
  have hmono : MonotoneOn (fun σ => f σ - c * (σ + σ ^ 3 / 3)) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt
    · exact fun σ hσ => (hd σ (interior_subset hσ)).differentiableAt.differentiableWithinAt
    · intro σ hσ
      rw [(hd σ (interior_subset hσ)).deriv]
      linarith [hf' σ (interior_subset hσ)]
  have key : f σ₁ - c * (σ₁ + σ₁ ^ 3 / 3) ≤ f σ₂ - c * (σ₂ + σ₂ ^ 3 / 3) := hmono h1 h2 h12
  have k1 : 0 ≤ c * (σ₂ - σ₁) * (σ₁ + σ₂) ^ 2 :=
    mul_nonneg (mul_nonneg hc (sub_nonneg.mpr h12)) (sq_nonneg _)
  have k2 : 0 ≤ c * (σ₂ - σ₁) := mul_nonneg hc (sub_nonneg.mpr h12)
  nlinarith [key, k1, k2]

/-- A number at distance at least `r` from `0` and at most `1 - r` in absolute value is at
distance at least `r` from every integer. -/
theorem le_abs_sub_int {s r : ℝ} (h1 : r ≤ |s|) (h2 : |s| ≤ 1 - r) (k : ℤ) : r ≤ |s - k| := by
  have h3 := abs_le.mp h2
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by
      have : k ≤ -1 := by omega
      exact_mod_cast this
    rw [le_abs]
    left
    linarith [h3.1]
  · rw [hk, Int.cast_zero, sub_zero]
    exact h1
  · have hk' : (1 : ℝ) ≤ k := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    rw [le_abs]
    right
    linarith [h3.2]

/-- `(a + b)³ ≤ 4 (a³ + b³)` for `a, b ≥ 0`. -/
theorem add_pow_three_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

/-- A minimiser of the Hopf–Lax functional, shifted by a period of the potential, is a
minimiser at the shifted point. -/
theorem isMinimiser_shift {ψ : ℝ → ℝ} {k t x y : ℝ} (hψk : ∀ z, ψ (z + k) = ψ z)
    (hy : ∀ z, ψ y + (x - y) ^ 2 / (2 * t) ≤ ψ z + (x - z) ^ 2 / (2 * t)) :
    ∀ z, ψ (y + k) + (x + k - (y + k)) ^ 2 / (2 * t) ≤ ψ z + (x + k - z) ^ 2 / (2 * t) := by
  intro z
  have h1 := hy (z - k)
  have e1 : x + k - (y + k) = x - y := by ring
  have e2 : x + k - z = x - (z - k) := by ring
  have e3 : ψ z = ψ (z - k) := by rw [← hψk (z - k), sub_add_cancel]
  rw [e1, e2, e3, hψk]
  exact h1

/-- The rescaled velocity increment in terms of the rescaled feet. -/
theorem velocity_increment_eq {t r X ξ y₁ x₁ : ℝ} {Y : ℝ → ℝ} (ht : t ≠ 0) (hr : r ≠ 0) :
    r⁻¹ * (hopfLaxVelocity t Y (x₁ + r ^ 3 * (X + ξ)) - hopfLaxVelocity t Y (x₁ + r ^ 3 * X)) =
      (r ^ 2 * ξ - ((Y (x₁ + r ^ 3 * (X + ξ)) - y₁) / r - (Y (x₁ + r ^ 3 * X) - y₁) / r)) / t := by
  unfold hopfLaxVelocity
  field_simp
  ring

/-- The cubed bound for the rescaled velocity increment, from the one for the rescaled feet. -/
theorem velocity_cube_bound {r t ξ X Δσ D₀ m : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 < t)
    (hinvt : 1 / t ≤ 2 * m) (hξ : 0 ≤ ξ) (hΔ : 0 ≤ Δσ) (hX : |X| ≤ 1 / (2 * r ^ 3))
    (hD : Δσ ^ 3 * (1 + |X|) ^ 2 ≤ D₀) :
    |(r ^ 2 * ξ - Δσ) / t| ^ 3 * (1 + |X|) ^ 2 ≤ 32 * m ^ 3 * (9 / 4 * ξ ^ 3 + D₀) := by
  have hm : 0 < m := by
    have : 0 < 1 / t := by positivity
    linarith
  have hr3 : 0 < r ^ 3 := by positivity
  have h1 : |(r ^ 2 * ξ - Δσ) / t| ≤ 2 * m * (r ^ 2 * ξ + Δσ) := by
    rw [abs_div, abs_of_pos ht, div_eq_mul_one_div, mul_comm]
    have h2 : |r ^ 2 * ξ - Δσ| ≤ r ^ 2 * ξ + Δσ := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg r]
    calc 1 / t * |r ^ 2 * ξ - Δσ| ≤ 2 * m * |r ^ 2 * ξ - Δσ| :=
          mul_le_mul_of_nonneg_right hinvt (abs_nonneg _)
      _ ≤ 2 * m * (r ^ 2 * ξ + Δσ) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h3 : |(r ^ 2 * ξ - Δσ) / t| ^ 3 ≤ (2 * m) ^ 3 * (4 * ((r ^ 2 * ξ) ^ 3 + Δσ ^ 3)) := by
    calc |(r ^ 2 * ξ - Δσ) / t| ^ 3 ≤ (2 * m * (r ^ 2 * ξ + Δσ)) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 3
      _ = (2 * m) ^ 3 * (r ^ 2 * ξ + Δσ) ^ 3 := by ring
      _ ≤ (2 * m) ^ 3 * (4 * ((r ^ 2 * ξ) ^ 3 + Δσ ^ 3)) :=
          mul_le_mul_of_nonneg_left (add_pow_three_le (by positivity) hΔ) (by positivity)
  have h4 : (r ^ 2 * ξ) ^ 3 * (1 + |X|) ^ 2 ≤ 9 / 4 * ξ ^ 3 := by
    have a1 : r ^ 3 * (1 + |X|) ≤ 3 / 2 := by
      have a2 : r ^ 3 * |X| ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hX hr3.le
        calc r ^ 3 * |X| ≤ r ^ 3 * (1 / (2 * r ^ 3)) := this
          _ = 1 / 2 := by field_simp
      have a3 : r ^ 3 ≤ 1 := pow_le_one₀ hr.le hr1
      nlinarith
    have a4 : (r ^ 3 * (1 + |X|)) ^ 2 ≤ (3 / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) a1 2
    calc (r ^ 2 * ξ) ^ 3 * (1 + |X|) ^ 2 = ξ ^ 3 * (r ^ 3 * (1 + |X|)) ^ 2 := by ring
      _ ≤ ξ ^ 3 * (3 / 2) ^ 2 := mul_le_mul_of_nonneg_left a4 (by positivity)
      _ = 9 / 4 * ξ ^ 3 := by ring
  calc |(r ^ 2 * ξ - Δσ) / t| ^ 3 * (1 + |X|) ^ 2
      ≤ (2 * m) ^ 3 * (4 * ((r ^ 2 * ξ) ^ 3 + Δσ ^ 3)) * (1 + |X|) ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 32 * m ^ 3 * ((r ^ 2 * ξ) ^ 3 * (1 + |X|) ^ 2 + Δσ ^ 3 * (1 + |X|) ^ 2) := by ring
    _ ≤ 32 * m ^ 3 * (9 / 4 * ξ ^ 3 + D₀) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith

/-- The jump case after breaking: if the two feet lie on different branches, then both the
increment of the rescaled feet and the position are bounded. -/
theorem jump_bound {g A' ξ σ₀ X₁ σ₁ σ₂ Φa Φb : ℝ} (hg : 0 < g) (hξ : 0 ≤ ξ) (hσ₀ : 0 ≤ σ₀)
    (h1 : σ₁ ≤ -(9 / 10 * σ₀)) (h2 : 9 / 10 * σ₀ ≤ σ₂) (hΦa : |Φa| ≤ A') (hΦb : |Φb| ≤ A')
    (hg1 : g * (-(9 / 10 * σ₀) - σ₁) ≤ Φa - X₁) (hg2 : g * (σ₂ - 9 / 10 * σ₀) ≤ X₁ + ξ - Φb) :
    (σ₂ - σ₁) ^ 3 * (1 + |X₁|) ^ 2 ≤
      (9 / 5 * σ₀ + 2 * (2 * A' + ξ) / g) ^ 3 * (1 + A' + ξ) ^ 2 := by
  have ha := abs_le.mp hΦa
  have hb := abs_le.mp hΦb
  have k1 : 0 ≤ g * (-(9 / 10 * σ₀) - σ₁) := mul_nonneg hg.le (by linarith)
  have k2 : 0 ≤ g * (σ₂ - 9 / 10 * σ₀) := mul_nonneg hg.le (by linarith)
  have hX1 : X₁ ≤ A' := by linarith
  have hX2 : -A' - ξ ≤ X₁ := by linarith
  have hA' : 0 ≤ A' := (abs_nonneg _).trans hΦa
  have habs : |X₁| ≤ A' + ξ := by
    rw [abs_le]
    constructor <;> linarith
  have k3 : -(9 / 10 * σ₀) - σ₁ ≤ (2 * A' + ξ) / g := by
    rw [le_div_iff₀ hg]
    linarith
  have k4 : σ₂ - 9 / 10 * σ₀ ≤ (2 * A' + ξ) / g := by
    rw [le_div_iff₀ hg]
    linarith
  have hd0 : 0 ≤ σ₂ - σ₁ := by linarith
  have hd : σ₂ - σ₁ ≤ 9 / 5 * σ₀ + 2 * (2 * A' + ξ) / g := by
    have : 2 * (2 * A' + ξ) / g = 2 * ((2 * A' + ξ) / g) := by ring
    rw [this]
    linarith
  have hd3 := pow_le_pow_left₀ hd0 hd 3
  have hX3 : (1 + |X₁|) ^ 2 ≤ (1 + A' + ξ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact mul_le_mul hd3 hX3 (by positivity) (pow_nonneg (by linarith) 3)

namespace PreshockSetting

variable {ψ : ℝ → ℝ} {m y₁ : ℝ}

/-- The characteristic map in the similarity variables, `Φ(σ) = -m e σ + t Q'(r σ) / r³`. -/
noncomputable def charMap (ψ : ℝ → ℝ) (m y₁ r t e σ : ℝ) : ℝ :=
  -(m * e * σ) + t * gapDeriv ψ m y₁ (r * σ) / r ^ 3

theorem hasDerivAt_charMap (h : PreshockSetting ψ m y₁) {r : ℝ} (hr : r ≠ 0) (t e σ : ℝ) :
    HasDerivAt (charMap ψ m y₁ r t e)
      (-(m * e) + t * (deriv (deriv ψ) (y₁ + r * σ) + m) / r ^ 2) σ := by
  have h1 := (h.hasDerivAt_gapDeriv (r * σ)).comp σ ((hasDerivAt_id' σ).const_mul r)
  have h2 := (((hasDerivAt_id' σ).const_mul (m * e)).neg).add ((h1.const_mul t).div_const (r ^ 3))
  show HasDerivAt (fun σ => -(m * e * σ) + t * gapDeriv ψ m y₁ (r * σ) / r ^ 3) _ σ
  refine h2.congr_deriv ?_
  field_simp

/-- The `C¹` modulus of the initial velocity. -/
theorem abs_deriv_sub_le (h : PreshockSetting ψ m y₁) {B₂ : ℝ}
    (hB₂ : ∀ z, |deriv (deriv ψ) z| ≤ B₂) (a c : ℝ) :
    |deriv ψ a - deriv ψ c| ≤ B₂ * |a - c| := by
  have hB0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  have key := abs_le_mul_pow_of_deriv (f := fun s => deriv ψ (c + s) - deriv ψ c)
    (f' := fun s => deriv (deriv ψ) (c + s)) (δ := |a - c|) (n := 0) hB0
    (fun s _ => ((h.hasDerivAt1 (c + s)).comp_const_add c s).sub_const _) (by simp)
    (fun s _ => by simpa using hB₂ (c + s)) (le_refl _)
  simpa using key

/-- **Characteristic relation in the similarity variables.**  The rescaled foot
`σ = (y(x) - y₁) / r` of the selection at `x = x₁(t) + r³ X` solves `Φ(σ) = X`. -/
theorem charMap_foot (h : PreshockSetting ψ m y₁) {t r e X : ℝ} {Y : ℝ → ℝ} (ht : 0 < t)
    (hr : 0 < r) (hθ : t - 1 / m = e * r ^ 2) (hY : IsHopfLaxSelection ψ t Y) :
    charMap ψ m y₁ r t e ((Y (preshockPath ψ y₁ t + r ^ 3 * X) - y₁) / r) = X := by
  have hm := h.m_pos
  obtain ⟨x, hx⟩ : ∃ x, x = preshockPath ψ y₁ t + r ^ 3 * X := ⟨_, rfl⟩
  rw [← hx]
  have hv := hY.velocity_eq_initial h.hasDerivAt0 x
  rw [hopfLaxVelocity, div_eq_iff ht.ne'] at hv
  obtain ⟨y, hy⟩ : ∃ y, y = Y x := ⟨_, rfl⟩
  rw [← hy] at hv ⊢
  have hrs : r * ((y - y₁) / r) = y - y₁ := by field_simp
  have hθ' : t * m = 1 + m * e * r ^ 2 := by
    have h1 : m * (t - 1 / m) = m * (e * r ^ 2) := by rw [hθ]
    have h2 : m * (1 / m) = 1 := by field_simp
    calc t * m = m * (t - 1 / m) + m * (1 / m) := by ring
      _ = m * (e * r ^ 2) + 1 := by rw [h1, h2]
      _ = 1 + m * e * r ^ 2 := by ring
  have hx' : x = y₁ + t * deriv ψ y₁ + r ^ 3 * X := by rw [hx, preshockPath]
  have key : t * gapDeriv ψ m y₁ (y - y₁) = r ^ 3 * X + m * e * r ^ 2 * (y - y₁) := by
    unfold gapDeriv
    rw [show y₁ + (y - y₁) = y by ring]
    linear_combination (-1 : ℝ) * hv + hx' + (y - y₁) * hθ'
  unfold charMap
  rw [hrs, key]
  field_simp
  ring

/-- Lower bound `Q''(s) ≥ c₁ s²` on the range of the feet of one period. -/
theorem deriv2_lower {δ η r₀ η_g s : ℝ}
    (hT : ∀ s, |s| ≤ δ →
      |deriv (deriv ψ) (y₁ + s) + m - 3 * preshockCoeff ψ y₁ * s ^ 2| ≤ η * s ^ 2)
    (hgap : ∀ z, (∀ k : ℤ, r₀ ≤ |z - (y₁ + k)|) → η_g ≤ deriv (deriv ψ) z + m)
    (hr₀ : 0 ≤ r₀) (hr₀δ : r₀ ≤ δ) (hηg : 0 ≤ η_g) (hs : |s| ≤ 1 - r₀) :
    min (3 * preshockCoeff ψ y₁ - η) η_g * s ^ 2 ≤ deriv (deriv ψ) (y₁ + s) + m := by
  rcases le_or_gt |s| δ with h1 | h1
  · have h2 := abs_le.mp (hT s h1)
    have h3 : min (3 * preshockCoeff ψ y₁ - η) η_g * s ^ 2 ≤
        (3 * preshockCoeff ψ y₁ - η) * s ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg s)
    nlinarith [h2.1]
  · have hk : ∀ k : ℤ, r₀ ≤ |y₁ + s - (y₁ + k)| := by
      intro k
      rw [show y₁ + s - (y₁ + k) = s - k by ring]
      exact le_abs_sub_int (by linarith) hs k
    have h2 := hgap (y₁ + s) hk
    have hs1 : s ^ 2 ≤ 1 := by
      have h4 : |s| ≤ 1 := by linarith
      have h5 : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s]
      rwa [sq_abs] at h5
    have h3 : min (3 * preshockCoeff ψ y₁ - η) η_g * s ^ 2 ≤ η_g * s ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg s)
    nlinarith [mul_nonneg hηg (sub_nonneg.mpr hs1)]

/-- Cubic upper bound for `Q'`. -/
theorem abs_gapDeriv_le (h : PreshockSetting ψ m y₁) {δ η B₂ s : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hT : ∀ s, |s| ≤ δ → |gapDeriv ψ m y₁ s - preshockCoeff ψ y₁ * s ^ 3| ≤ η * |s| ^ 3)
    (hB₂ : ∀ z, |deriv (deriv ψ) z| ≤ B₂) :
    |gapDeriv ψ m y₁ s| ≤ (preshockCoeff ψ y₁ + η + (B₂ + m) / δ ^ 2) * |s| ^ 3 := by
  have hb := h.b_pos
  have hm := h.m_pos
  have hB0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  have h4 : 0 ≤ (B₂ + m) / δ ^ 2 * |s| ^ 3 := by positivity
  rcases le_or_gt |s| δ with h1 | h1
  · have h2 := hT s h1
    have h3 : |gapDeriv ψ m y₁ s| ≤ |preshockCoeff ψ y₁ * s ^ 3| + η * |s| ^ 3 := by
      have := abs_sub_abs_le_abs_sub (gapDeriv ψ m y₁ s) (preshockCoeff ψ y₁ * s ^ 3)
      linarith
    rw [abs_mul, abs_of_pos hb, abs_pow] at h3
    nlinarith
  · have h2 : |gapDeriv ψ m y₁ s| ≤ (B₂ + m) * |s| := by
      have h5 := h.abs_deriv_sub_le hB₂ (y₁ + s) y₁
      rw [show y₁ + s - y₁ = s by ring] at h5
      unfold gapDeriv
      calc |deriv ψ (y₁ + s) - deriv ψ y₁ + m * s|
          ≤ |deriv ψ (y₁ + s) - deriv ψ y₁| + |m * s| := abs_add_le _ _
        _ ≤ B₂ * |s| + m * |s| := by rw [abs_mul, abs_of_pos hm]; linarith
        _ = (B₂ + m) * |s| := by ring
    have h3 : (B₂ + m) * |s| ≤ (B₂ + m) / δ ^ 2 * |s| ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h5 : δ ^ 2 ≤ |s| ^ 2 := pow_le_pow_left₀ hδ.le h1.le 2
      have h6 : 0 ≤ (B₂ + m) * |s| := by positivity
      have h7 := mul_le_mul_of_nonneg_left h5 h6
      calc (B₂ + m) * |s| * δ ^ 2 ≤ (B₂ + m) * |s| * |s| ^ 2 := h7
        _ = (B₂ + m) * |s| ^ 3 := by ring
    have h5 : 0 ≤ (preshockCoeff ψ y₁ + η) * |s| ^ 3 := by positivity
    nlinarith

/-- Bound for the characteristic map by the cubic majorant. -/
theorem abs_charMap_le {r t e σ C₃ : ℝ} (hm : 0 < m) (hr : 0 < r) (ht : 0 ≤ t) (he : |e| = 1)
    (hC : 0 ≤ C₃) (hg : |gapDeriv ψ m y₁ (r * σ)| ≤ C₃ * |r * σ| ^ 3) :
    |charMap ψ m y₁ r t e σ| ≤ (m + t * C₃) * (1 + σ ^ 2) * (1 + |σ|) := by
  unfold charMap
  have h1 : |t * gapDeriv ψ m y₁ (r * σ) / r ^ 3| ≤ t * C₃ * |σ| ^ 3 := by
    rw [abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (by positivity : 0 < r ^ 3),
      div_le_iff₀ (by positivity)]
    rw [abs_mul, abs_of_pos hr, mul_pow] at hg
    calc t * |gapDeriv ψ m y₁ (r * σ)| ≤ t * (C₃ * (r ^ 3 * |σ| ^ 3)) :=
          mul_le_mul_of_nonneg_left hg ht
      _ = t * C₃ * |σ| ^ 3 * r ^ 3 := by ring
  have h2 : |-(m * e * σ)| = m * |σ| := by
    rw [abs_neg, abs_mul, abs_mul, he, abs_of_pos hm, mul_one]
  have h3 : |σ| ≤ (1 + σ ^ 2) * (1 + |σ|) := by nlinarith [abs_nonneg σ, sq_nonneg σ]
  have h4 : |σ| ^ 3 ≤ (1 + σ ^ 2) * (1 + |σ|) := by
    nlinarith [abs_nonneg σ, sq_abs σ, sq_nonneg σ]
  have h5 := mul_le_mul_of_nonneg_left h3 hm.le
  have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg ht hC)
  calc |-(m * e * σ) + t * gapDeriv ψ m y₁ (r * σ) / r ^ 3|
      ≤ |-(m * e * σ)| + |t * gapDeriv ψ m y₁ (r * σ) / r ^ 3| := abs_add_le _ _
    _ ≤ m * |σ| + t * C₃ * |σ| ^ 3 := by rw [h2]; linarith
    _ ≤ m * ((1 + σ ^ 2) * (1 + |σ|)) + t * C₃ * ((1 + σ ^ 2) * (1 + |σ|)) := by linarith
    _ = (m + t * C₃) * (1 + σ ^ 2) * (1 + |σ|) := by ring

/-- **Localisation of the minimisers at the preshock point.**  A minimiser of the Hopf–Lax
functional at `x₁(t)` lies within `r (1 + m² / c)` of `y₁`. -/
theorem abs_minimiser_sub_le (h : PreshockSetting ψ m y₁) {B c t r e y : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hc : 0 < c)
    (hQc : ∀ s, |s| ≤ Real.sqrt (8 * B / m) + 2 / m * |deriv ψ y₁| + 1 →
      c * s ^ 4 ≤ quarticGap ψ m y₁ s)
    (ht : 0 < t) (ht2 : t ≤ 2 / m) (hinvt : 1 / t ≤ 2 * m) (hr : 0 < r) (hr1 : r ≤ 1)
    (he : |e| = 1) (hθ : t - 1 / m = e * r ^ 2)
    (hy : ∀ z, ψ y + (preshockPath ψ y₁ t - y) ^ 2 / (2 * t) ≤
      ψ z + (preshockPath ψ y₁ t - z) ^ 2 / (2 * t)) :
    |y - y₁| ≤ r * (1 + m ^ 2 / c) := by
  have hy' : ∀ z, ψ y + (preshockPath ψ y₁ t + r ^ 3 * 0 - y) ^ 2 / (2 * t) ≤
      ψ z + (preshockPath ψ y₁ t + r ^ 3 * 0 - z) ^ 2 / (2 * t) := by
    intro z
    rw [mul_zero, add_zero]
    exact hy z
  have h1 := h.abs_foot_sub_le hB ht ht2 hr hr1 hy'
  rw [abs_zero, add_zero] at h1
  have hV := h.scaled_min ht hr hθ hy' 0
  have hrσ : r * ((y - y₁) / r) = y - y₁ := by field_simp
  have hQ : c * (r * ((y - y₁) / r)) ^ 4 ≤ quarticGap ψ m y₁ (r * ((y - y₁) / r)) := by
    rw [hrσ]
    exact hQc _ (by linarith)
  have h2 := h.abs_scaled_foot_le hc ht hinvt hr he hQ hV
  rw [abs_zero, mul_zero, add_zero] at h2
  calc |y - y₁| = |r * ((y - y₁) / r)| := by rw [hrσ]
    _ = r * |(y - y₁) / r| := by rw [abs_mul, abs_of_pos hr]
    _ ≤ r * (1 + m ^ 2 / c) := mul_le_mul_of_nonneg_left h2 hr.le

/-- Feet close to `y₁ + k` belong to points close to `x₁(t) + k`. -/
theorem abs_sub_preshockPath_le (h : PreshockSetting ψ m y₁) {t B₂ k x : ℝ} {Y : ℝ → ℝ}
    (hY : IsHopfLaxSelection ψ t Y) (ht : 0 < t) (hB₂ : ∀ z, |deriv (deriv ψ) z| ≤ B₂)
    (hk : deriv ψ (y₁ + k) = deriv ψ y₁) :
    |x - (preshockPath ψ y₁ t + k)| ≤ (1 + t * B₂) * |Y x - (y₁ + k)| := by
  have hv := hY.velocity_eq_initial h.hasDerivAt0 x
  rw [hopfLaxVelocity, div_eq_iff ht.ne'] at hv
  have hL := h.abs_deriv_sub_le hB₂ (Y x) (y₁ + k)
  have e1 : x - (preshockPath ψ y₁ t + k) =
      (Y x - (y₁ + k)) + t * (deriv ψ (Y x) - deriv ψ (y₁ + k)) := by
    rw [preshockPath, hk]
    linear_combination hv
  rw [e1]
  calc _ ≤ |Y x - (y₁ + k)| + |t * (deriv ψ (Y x) - deriv ψ (y₁ + k))| := abs_add_le _ _
    _ ≤ |Y x - (y₁ + k)| + t * (B₂ * |Y x - (y₁ + k)|) := by
        rw [abs_mul, abs_of_pos ht]
        have := mul_le_mul_of_nonneg_left hL ht.le
        linarith
    _ = (1 + t * B₂) * |Y x - (y₁ + k)| := by ring

/-- **The feet of one period.**  If the minimisers at `x₁(t) ± 1` are localised near `y₁ ± 1`,
then the feet of the points of `[x₁(t) - 1/2, x₁(t) + 3/4]` stay at distance at least `r₀` from
the neighbouring preshocks `y₁ ± 1`. -/
theorem feet_range (h : PreshockSetting ψ m y₁) {t B₂ r₀ x : ℝ} {Y : ℝ → ℝ}
    (hY : IsHopfLaxSelection ψ t Y) (ht : 0 < t) (hB₂ : ∀ z, |deriv (deriv ψ) z| ≤ B₂)
    (hr₀ : (1 + t * B₂) * r₀ < 1 / 4)
    (hlocP : |Y (preshockPath ψ y₁ t + 1) - 1 - y₁| < r₀)
    (hlocM : |Y (preshockPath ψ y₁ t - 1) + 1 - y₁| < r₀)
    (hx₁ : preshockPath ψ y₁ t - 1 / 2 ≤ x) (hx₂ : x ≤ preshockPath ψ y₁ t + 3 / 4) :
    y₁ - 1 + r₀ ≤ Y x ∧ Y x ≤ y₁ + 1 - r₀ := by
  have hB0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  have hpos : 0 < 1 + t * B₂ := by positivity
  have hmono := hY.monotone ht
  constructor
  · by_contra hcon
    push Not at hcon
    have h1 : Y (preshockPath ψ y₁ t - 1) ≤ Y x := hmono (by linarith)
    have h2 := abs_lt.mp hlocM
    have h3 : |Y x - (y₁ + -1)| < r₀ := by
      rw [abs_lt]
      constructor <;> linarith
    have hk : deriv ψ (y₁ + -1) = deriv ψ y₁ := by
      rw [← sub_eq_add_neg]
      exact h.periodic1.sub_eq y₁
    have h4 := h.abs_sub_preshockPath_le (x := x) hY ht hB₂ hk
    have h5 : (1 + t * B₂) * |Y x - (y₁ + -1)| < 1 / 4 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left h3 hpos) hr₀.le
    have h6 := abs_lt.mp (lt_of_le_of_lt h4 h5)
    linarith [h6.1, h6.2]
  · by_contra hcon
    push Not at hcon
    have h1 : Y x ≤ Y (preshockPath ψ y₁ t + 1) := hmono (by linarith)
    have h2 := abs_lt.mp hlocP
    have h3 : |Y x - (y₁ + 1)| < r₀ := by
      rw [abs_lt]
      constructor <;> linarith
    have hk : deriv ψ (y₁ + 1) = deriv ψ y₁ := h.periodic1 y₁
    have h4 := h.abs_sub_preshockPath_le (x := x) hY ht hB₂ hk
    have h5 : (1 + t * B₂) * |Y x - (y₁ + 1)| < 1 / 4 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left h3 hpos) hr₀.le
    have h6 := abs_lt.mp (lt_of_le_of_lt h4 h5)
    linarith [h6.1, h6.2]

theorem abs_mul_le_iff_mem_Icc {r σ L : ℝ} (hr : 0 < r) :
    |r * σ| ≤ L ↔ σ ∈ Icc (-(L / r)) (L / r) := by
  rw [abs_mul, abs_of_pos hr, mem_Icc, ← abs_le, le_div_iff₀ hr, mul_comm]

/-- **Growth of the characteristic map before breaking**, on the range of the feet of one
period. -/
theorem charMap_growth_before (h : PreshockSetting ψ m y₁) {t r c₁ r₀ : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hc₁ : 0 ≤ c₁)
    (hQ : ∀ s, |s| ≤ 1 - r₀ → c₁ * s ^ 2 ≤ deriv (deriv ψ) (y₁ + s) + m)
    {σ₁ σ₂ : ℝ} (h1 : |r * σ₁| ≤ 1 - r₀) (h2 : |r * σ₂| ≤ 1 - r₀) (h12 : σ₁ ≤ σ₂) :
    min m (t * c₁) / 6 * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤
      charMap ψ m y₁ r t (-1) σ₂ - charMap ψ m y₁ r t (-1) σ₁ := by
  have hm := h.m_pos
  refine growth_of_deriv_ge (le_min hm.le (mul_nonneg ht.le hc₁))
    (fun σ _ => h.hasDerivAt_charMap hr.ne' t (-1) σ) ?_
    ((abs_mul_le_iff_mem_Icc hr).mp h1) ((abs_mul_le_iff_mem_Icc hr).mp h2) h12
  intro σ hσ
  have h3 := hQ (r * σ) ((abs_mul_le_iff_mem_Icc hr).mpr hσ)
  have h4 : t * (c₁ * σ ^ 2) ≤ t * (deriv (deriv ψ) (y₁ + r * σ) + m) / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h3 ht.le
    calc t * (c₁ * σ ^ 2) * r ^ 2 = t * (c₁ * (r * σ) ^ 2) := by ring
      _ ≤ _ := this
  have h5 : min m (t * c₁) * (1 + σ ^ 2) ≤ m + t * c₁ * σ ^ 2 := by
    have a1 : min m (t * c₁) ≤ m := min_le_left _ _
    have a2 : min m (t * c₁) ≤ t * c₁ := min_le_right _ _
    nlinarith [sq_nonneg σ]
  linarith

/-- Lower bound for the derivative of the characteristic map after breaking, on the two
branches `|σ| ≥ (9/10) σ₀`. -/
theorem charMap_deriv_after (h : PreshockSetting ψ m y₁) {t r δ η η_g r₀ σ : ℝ}
    (ht : 1 / m ≤ t) (hr : 0 < r) (hr1 : r ≤ 1) (hrg : m * r ^ 2 ≤ η_g / (2 * m))
    (hη : η ≤ preshockCoeff ψ y₁ / 2) (hηg : 0 < η_g)
    (hT : ∀ s, |s| ≤ δ →
      |deriv (deriv ψ) (y₁ + s) + m - 3 * preshockCoeff ψ y₁ * s ^ 2| ≤ η * s ^ 2)
    (hgap : ∀ s, δ < |s| → |s| ≤ 1 - r₀ → η_g ≤ deriv (deriv ψ) (y₁ + s) + m)
    (hσ₀ : 9 / 10 * sigmaZero m (preshockCoeff ψ y₁) ≤ |σ|) (hσ : |r * σ| ≤ 1 - r₀)
    (hr₀ : 0 ≤ r₀) :
    min (min (preshockCoeff ψ y₁ / (2 * m)) (81 / 200 * m)) (η_g / (4 * m)) * (1 + σ ^ 2) ≤
      -(m * 1) + t * (deriv (deriv ψ) (y₁ + r * σ) + m) / r ^ 2 := by
  have hm := h.m_pos
  have hb := h.b_pos
  obtain ⟨b, hbdef⟩ : ∃ b, b = preshockCoeff ψ y₁ := ⟨_, rfl⟩
  rw [← hbdef] at hb hT hη hσ₀ ⊢
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = min (min (b / (2 * m)) (81 / 200 * m)) (η_g / (4 * m)) :=
    ⟨_, rfl⟩
  rw [← hc₂]
  have hc1 : c₂ ≤ b / (2 * m) := by rw [hc₂]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c₂ ≤ 81 / 200 * m := by rw [hc₂]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c₂ ≤ η_g / (4 * m) := by rw [hc₂]; exact min_le_right _ _
  have hc0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = deriv (deriv ψ) (y₁ + r * σ) + m := ⟨_, rfl⟩
  rw [← hQ]
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have htm : 1 ≤ t * m := by
    rw [div_le_iff₀ hm] at ht
    linarith
  rcases le_or_gt |r * σ| δ with h1 | h1
  · -- Taylor region
    have h2 := abs_le.mp (hT (r * σ) h1)
    rw [← hQ] at h2
    have h3 : 5 / 2 * b * (r * σ) ^ 2 ≤ Q := by
      have := mul_le_mul_of_nonneg_right hη (sq_nonneg (r * σ))
      linarith [h2.1]
    have h4 : t * (5 / 2 * b * σ ^ 2) ≤ t * Q / r ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h3 ht0.le
      calc t * (5 / 2 * b * σ ^ 2) * r ^ 2 = t * (5 / 2 * b * (r * σ) ^ 2) := by ring
        _ ≤ t * Q := this
    have hσ2 : 81 / 100 * m ^ 2 ≤ b * σ ^ 2 := by
      have hs0 := sigmaZero_pos hm hb
      have hbs := b_mul_sigmaZero_sq (m := m) hb
      have a1 : (9 / 10 * sigmaZero m b) ^ 2 ≤ σ ^ 2 := by
        rw [← sq_abs σ]
        exact pow_le_pow_left₀ (by positivity) hσ₀ 2
      have a2 := mul_le_mul_of_nonneg_left a1 hb.le
      linarith [a2, hbs]
    have hw : 81 / 100 * m ≤ b * σ ^ 2 / m := by
      rw [le_div_iff₀ hm]
      linarith [hσ2]
    have h5 : 5 / 2 * (b * σ ^ 2 / m) ≤ t * (5 / 2 * b * σ ^ 2) := by
      have a1 := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ b * σ ^ 2)
      have a2 : 1 / m * (b * σ ^ 2) = b * σ ^ 2 / m := by ring
      linarith [a1, a2]
    have h6 : c₂ * σ ^ 2 ≤ b * σ ^ 2 / m / 2 := by
      have := mul_le_mul_of_nonneg_right hc1 (sq_nonneg σ)
      calc c₂ * σ ^ 2 ≤ b / (2 * m) * σ ^ 2 := this
        _ = b * σ ^ 2 / m / 2 := by ring
    have h7 : c₂ * (1 + σ ^ 2) = c₂ + c₂ * σ ^ 2 := by ring
    rw [h7]
    linarith [h4, h5, h6, hc2, hw]
  · -- gap region
    have h2 : η_g ≤ Q := by
      rw [hQ]
      exact hgap (r * σ) h1 hσ
    have hrσ1 : (r * σ) ^ 2 ≤ 1 := by
      have a1 : |r * σ| ≤ 1 := by linarith
      have a2 : |r * σ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (r * σ)]
      rwa [sq_abs] at a2
    have hr2 : 0 < r ^ 2 := by positivity
    have hr21 : r ^ 2 ≤ 1 := by nlinarith
    have key : c₂ * (1 + σ ^ 2) * r ^ 2 ≤ (-(m * 1)) * r ^ 2 + t * Q := by
      have a0 : (1 + σ ^ 2) * r ^ 2 ≤ 2 := by
        have : (1 + σ ^ 2) * r ^ 2 = r ^ 2 + (r * σ) ^ 2 := by ring
        linarith
      have a1 : c₂ * (1 + σ ^ 2) * r ^ 2 ≤ c₂ * 2 := by
        have := mul_le_mul_of_nonneg_left a0 hc0
        calc c₂ * (1 + σ ^ 2) * r ^ 2 = c₂ * ((1 + σ ^ 2) * r ^ 2) := by ring
          _ ≤ c₂ * 2 := this
      have a2 : c₂ * 2 ≤ η_g / (2 * m) := by
        have := mul_le_mul_of_nonneg_right hc3 (by norm_num : (0 : ℝ) ≤ 2)
        calc c₂ * 2 ≤ η_g / (4 * m) * 2 := this
          _ = η_g / (2 * m) := by ring
      have a3 : m * r ^ 2 ≤ η_g / (2 * m) := hrg
      have a4 : η_g / m ≤ t * Q := by
        rw [div_le_iff₀ hm]
        calc η_g = 1 * η_g := (one_mul _).symm
          _ ≤ t * m * Q := mul_le_mul htm h2 hηg.le (by positivity)
          _ = t * Q * m := by ring
      have a5 : η_g / (2 * m) + η_g / (2 * m) = η_g / m := by ring
      linarith [a1, a2, a3, a4, a5]
    have k : c₂ * (1 + σ ^ 2) + m * 1 ≤ t * Q / r ^ 2 := by
      rw [le_div_iff₀ hr2]
      linarith [key]
    linarith [k]

/-- **The chord argument.**  After breaking, every minimiser of the scaled functional lies on one
of the two branches `|σ| ≥ (9/10) σ₀`: equivalently `s² ≥ (81/100) σ₀² θ` for the selected
feet `s = y - y₁`. -/
theorem chord (h : PreshockSetting ψ m y₁) {t r X σ η δ : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hη0 : 0 ≤ η)
    (hT : ∀ s, |s| ≤ δ → |quarticGap ψ m y₁ s - preshockCoeff ψ y₁ / 4 * s ^ 4| ≤ η * s ^ 4)
    (hrσ₀ : r * sigmaZero m (preshockCoeff ψ y₁) ≤ δ)
    (hη : η ≤ preshockCoeff ψ y₁ * (19 / 100) ^ 2 / 64)
    (ht' : |1 / t - m| ≤ m * (19 / 100) ^ 2 / 32)
    (hV : ∀ τ, scaledFunctional ψ m y₁ r t 1 X σ ≤ scaledFunctional ψ m y₁ r t 1 X τ) :
    9 / 10 * sigmaZero m (preshockCoeff ψ y₁) ≤ |σ| := by
  have hm := h.m_pos
  have hb := h.b_pos
  obtain ⟨b, hbdef⟩ : ∃ b, b = preshockCoeff ψ y₁ := ⟨_, rfl⟩
  rw [← hbdef] at hb hT hrσ₀ hη ⊢
  obtain ⟨σ₀, hσ₀def⟩ : ∃ σ₀, σ₀ = sigmaZero m b := ⟨_, rfl⟩
  rw [← hσ₀def] at hrσ₀ ⊢
  have hσ₀ : 0 < σ₀ := by rw [hσ₀def]; exact sigmaZero_pos hm hb
  have hbσ : b * σ₀ ^ 2 = m ^ 2 := by rw [hσ₀def]; exact b_mul_sigmaZero_sq hb
  by_contra hcon
  push Not at hcon
  have hσlt := abs_lt.mp (lt_of_lt_of_le hcon (by nlinarith : 9 / 10 * σ₀ ≤ σ₀))
  -- the functional without the linear term
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun τ => scaledFunctional ψ m y₁ r t 1 0 τ := ⟨_, rfl⟩
  have hVH : ∀ τ, scaledFunctional ψ m y₁ r t 1 X τ = H τ - X / t * τ := by
    intro τ
    simp only [hH, scaledFunctional]
    ring
  have hV' : ∀ τ, H σ - X / t * σ ≤ H τ - X / t * τ := by
    intro τ
    rw [← hVH, ← hVH]
    exact hV τ
  -- closeness to the limit
  obtain ⟨E, hE⟩ : ∃ E, E = η * σ₀ ^ 4 + m / 2 * |1 / t - m| * σ₀ ^ 2 := ⟨_, rfl⟩
  have hclose : ∀ τ, |τ| ≤ σ₀ → |H τ - limitFunctional m b 1 0 τ| ≤ E := by
    intro τ hτ
    have hrτ : |r * τ| ≤ δ := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul_of_nonneg_left hτ hr.le).trans hrσ₀
    have h1 := h.abs_scaledFunctional_sub_le (η := η) (δ := δ) (X := 0) (e := 1)
      (by rw [← hbdef]; exact hT) hr ht
      (by norm_num) hrτ
    rw [← hbdef, abs_zero, zero_mul, zero_mul, add_zero] at h1
    have h2 : τ ^ 4 ≤ σ₀ ^ 4 := by
      calc τ ^ 4 = |τ| ^ 4 := (Even.pow_abs ⟨2, by norm_num⟩ τ).symm
        _ ≤ σ₀ ^ 4 := pow_le_pow_left₀ (abs_nonneg τ) hτ 4
    have h3 : τ ^ 2 ≤ σ₀ ^ 2 := by
      calc τ ^ 2 = |τ| ^ 2 := (sq_abs τ).symm
        _ ≤ σ₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg τ) hτ 2
    rw [hH, hE]
    calc _ ≤ η * τ ^ 4 + m / 2 * |1 / t - m| * τ ^ 2 := h1
      _ ≤ η * σ₀ ^ 4 + m / 2 * |1 / t - m| * σ₀ ^ 2 := by
          have a1 := mul_le_mul_of_nonneg_left h2 hη0
          have a2 := mul_le_mul_of_nonneg_left h3
            (by positivity : (0 : ℝ) ≤ m / 2 * |1 / t - m|)
          linarith
  have c1 := abs_le.mp (hclose σ (by linarith [abs_lt.mpr hσlt]))
  have c2 := abs_le.mp (hclose σ₀ (by rw [abs_of_pos hσ₀]))
  have c3 := abs_le.mp (hclose (-σ₀) (by rw [abs_neg, abs_of_pos hσ₀]))
  -- the convexity inequality
  have k1 := mul_le_mul_of_nonneg_left (hV' (-σ₀)) (by linarith : (0 : ℝ) ≤ σ₀ - σ)
  have k2 := mul_le_mul_of_nonneg_left (hV' σ₀) (by linarith : (0 : ℝ) ≤ σ₀ + σ)
  have hconv : 2 * σ₀ * H σ ≤ (σ₀ - σ) * H (-σ₀) + (σ₀ + σ) * H σ₀ := by linarith [k1, k2]
  -- the limit chord
  have hlim : (σ₀ - σ) * limitFunctional m b 1 0 (-σ₀) + (σ₀ + σ) * limitFunctional m b 1 0 σ₀ -
      2 * σ₀ * limitFunctional m b 1 0 σ = -(2 * σ₀) * (b / 4) * (σ₀ ^ 2 - σ ^ 2) ^ 2 := by
    unfold limitFunctional
    rw [← hbσ]
    ring
  have k3 : (σ₀ - σ) * H (-σ₀) ≤ (σ₀ - σ) * (limitFunctional m b 1 0 (-σ₀) + E) :=
    mul_le_mul_of_nonneg_left (by linarith [c3.2]) (by linarith)
  have k4 : (σ₀ + σ) * H σ₀ ≤ (σ₀ + σ) * (limitFunctional m b 1 0 σ₀ + E) :=
    mul_le_mul_of_nonneg_left (by linarith [c2.2]) (by linarith)
  have k5 : 2 * σ₀ * (limitFunctional m b 1 0 σ - E) ≤ 2 * σ₀ * H σ :=
    mul_le_mul_of_nonneg_left (by linarith [c1.1]) (by positivity)
  have key : 2 * σ₀ * (b / 4 * (σ₀ ^ 2 - σ ^ 2) ^ 2) ≤ 2 * σ₀ * (2 * E) := by
    linarith [hconv, hlim, k3, k4, k5]
  have key' : b / 4 * (σ₀ ^ 2 - σ ^ 2) ^ 2 ≤ 2 * E :=
    le_of_mul_le_mul_left key (by positivity)
  -- the contradiction
  have hE2 : 2 * E ≤ (19 / 100) ^ 2 * b * σ₀ ^ 4 / 16 := by
    rw [hE]
    have a1 : η * σ₀ ^ 4 ≤ b * (19 / 100) ^ 2 / 64 * σ₀ ^ 4 :=
      mul_le_mul_of_nonneg_right hη (by positivity)
    have a2 : m / 2 * |1 / t - m| * σ₀ ^ 2 ≤ m / 2 * (m * (19 / 100) ^ 2 / 32) * σ₀ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left ht' (by positivity)
    have a3 : m / 2 * (m * (19 / 100) ^ 2 / 32) * σ₀ ^ 2 =
        (19 / 100) ^ 2 / 64 * (m ^ 2 * σ₀ ^ 2) := by
      ring
    have a4 : m ^ 2 * σ₀ ^ 2 = b * σ₀ ^ 4 := by rw [← hbσ]; ring
    linarith [a1, a2, a3, a4]
  have hgap : 19 / 100 * σ₀ ^ 2 ≤ σ₀ ^ 2 - σ ^ 2 := by
    have a1 : σ ^ 2 ≤ (9 / 10 * σ₀) ^ 2 := by
      calc σ ^ 2 = |σ| ^ 2 := (sq_abs σ).symm
        _ ≤ (9 / 10 * σ₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg σ) hcon.le 2
    have a2 : (9 / 10 * σ₀) ^ 2 = 81 / 100 * σ₀ ^ 2 := by ring
    linarith [a1, a2]
  have hgap2 : (19 / 100 * σ₀ ^ 2) ^ 2 ≤ (σ₀ ^ 2 - σ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hgap 2
  have hσ4 : 0 < b * σ₀ ^ 4 := by positivity
  have k6 := mul_le_mul_of_nonneg_left hgap2 (by positivity : (0 : ℝ) ≤ b / 4)
  have k7 : b / 4 * (19 / 100 * σ₀ ^ 2) ^ 2 = (19 / 100) ^ 2 / 4 * (b * σ₀ ^ 4) := by ring
  have k8 : (19 / 100) ^ 2 * b * σ₀ ^ 4 / 16 = (19 / 100) ^ 2 / 16 * (b * σ₀ ^ 4) := by ring
  linarith [key', hE2, k6, k7, k8]

end PreshockSetting

end Intermittency.Similarity
