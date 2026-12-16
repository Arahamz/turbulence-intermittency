/-
Intermittency/Burgers/SimilarityDomination.lean

Uniform domination of the rescaled velocity increments near the preshock, before and after
breaking, over one full period of the flow.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.SimilarityBounds

/-!
# Uniform domination near the preshock

Let `t = 1/m + θ`, `r = √|θ|` and `x₁(t) = y₁ + t u₀(y₁)`.  For a fixed separation `ξ ≥ 0` and
every point `x = x₁(t) + r³ X` of the period window `|X| ≤ 1 / (2 r³)` the rescaled increment

`Δ = r⁻¹ (u(x₁(t) + r³ (X + ξ), t) - u(x₁(t) + r³ X, t))`

obeys the uniform bound `|Δ|³ (1 + |X|)² ≤ K`, i.e. `|Δ| ≤ K^{1/3} (1 + |X|)^{-2/3}`, for all small
`θ` of either sign (`exists_velocity_cube_bound_before`, `exists_velocity_cube_bound_after`).
After breaking the bound includes the jump across the shock.  The constant depends only on the
initial data and on `ξ`, and the bound holds for every Hopf–Lax selection.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency.Similarity

/-- Elementary facts on `t = 1/m + e r²` for small `r`. -/
theorem time_facts_of_eq {m t e r : ℝ} (hm : 0 < m) (he : |e| = 1) (hθ : t - 1 / m = e * r ^ 2)
    (hr : 0 < r) (hr1 : r < 1) (hr2 : r < 1 / (2 * m)) :
    0 < t ∧ t ≤ 2 / m ∧ 1 / t ≤ 2 * m ∧ 1 / (2 * m) ≤ t := by
  have hr' : r ^ 2 < r := by nlinarith
  have hθ' : |e * r ^ 2| < 1 / (2 * m) := by
    rw [abs_mul, he, one_mul, abs_of_pos (by positivity)]
    linarith
  have ht : t = 1 / m + e * r ^ 2 := by linarith
  obtain ⟨h1, h2, h3⟩ := time_facts hm hθ'
  rw [← ht] at h1 h2 h3
  refine ⟨h1, h2, h3, ?_⟩
  have h4 := (abs_lt.mp hθ').1
  have e1 : 1 / m - 1 / (2 * m) = 1 / (2 * m) := by ring
  linarith

/-- A minimiser at `x + k`, shifted back by a period `k` of the potential, is a minimiser at
`x`. -/
theorem minimiser_sub_period {ψ : ℝ → ℝ} {k t x y : ℝ} (hψk : ∀ z, ψ (z + k) = ψ z)
    (hy : ∀ z, ψ y + (x + k - y) ^ 2 / (2 * t) ≤ ψ z + (x + k - z) ^ 2 / (2 * t)) :
    ∀ z, ψ (y - k) + (x - (y - k)) ^ 2 / (2 * t) ≤ ψ z + (x - z) ^ 2 / (2 * t) := by
  intro z
  have h1 := hy (z + k)
  have e1 : x + k - y = x - (y - k) := by ring
  have e2 : x + k - (z + k) = x - z := by ring
  have e3 : ψ y = ψ (y - k) := by rw [← hψk (y - k), sub_add_cancel]
  rw [e1, e2, e3, hψk] at h1
  exact h1

/-- Points of the period window and their shifts by `r³ ξ` stay in `[x₁ - 1/2, x₁ + 3/4]`. -/
theorem window_facts {r X ξ x₁ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hξ : 0 ≤ ξ)
    (hrξ : r < 1 / (4 * (ξ + 1))) (hX : |X| ≤ 1 / (2 * r ^ 3)) :
    x₁ - 1 / 2 ≤ x₁ + r ^ 3 * X ∧ x₁ + r ^ 3 * X ≤ x₁ + 3 / 4 ∧
      x₁ - 1 / 2 ≤ x₁ + r ^ 3 * (X + ξ) ∧ x₁ + r ^ 3 * (X + ξ) ≤ x₁ + 3 / 4 ∧
      x₁ + r ^ 3 * X ≤ x₁ + r ^ 3 * (X + ξ) := by
  have hr3 : 0 < r ^ 3 := by positivity
  have hXw : r ^ 3 * |X| ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hX hr3.le
    calc r ^ 3 * |X| ≤ r ^ 3 * (1 / (2 * r ^ 3)) := this
      _ = 1 / 2 := by field_simp
  have k1 : -(r ^ 3 * |X|) ≤ r ^ 3 * X := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le X) hr3.le
    linarith
  have k2 : r ^ 3 * X ≤ r ^ 3 * |X| := mul_le_mul_of_nonneg_left (le_abs_self X) hr3.le
  have a1 : r * (4 * (ξ + 1)) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hrξ
  have a2 : r ^ 3 ≤ r := pow_le_of_le_one hr.le hr1.le (by norm_num)
  have a3 : r ^ 3 * ξ ≤ r * ξ := mul_le_mul_of_nonneg_right a2 hξ
  have a4 : r ^ 3 * ξ ≤ 1 / 4 := by nlinarith
  have a5 : 0 ≤ r ^ 3 * ξ := mul_nonneg hr3.le hξ
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩ <;> nlinarith

/-- Smallness facts for `t = 1/m + r²` used after breaking. -/
theorem small_r_facts {m t r δ σ₀ η_g : ℝ} (hm : 0 < m) (hσ₀ : 0 < σ₀) (hr : 0 < r)
    (hr1 : r < 1) (hθ : t - 1 / m = 1 * r ^ 2) (ht0 : 0 < t) (hinvt : 1 / t ≤ 2 * m)
    (hr4 : r < δ / (σ₀ + 1)) (hr5 : r < 1 / (2 * (σ₀ + 1)))
    (hr6 : r < (19 / 100) ^ 2 / (64 * m)) (hr7 : r < η_g / (2 * m) / m) :
    1 / m ≤ t ∧ r * σ₀ ≤ δ ∧ r * σ₀ ≤ 1 / 2 ∧ |1 / t - m| ≤ m * (19 / 100) ^ 2 / 32 ∧
      m * r ^ 2 ≤ η_g / (2 * m) := by
  have k2 : r ^ 2 ≤ r := by nlinarith
  refine ⟨by linarith [sq_nonneg r], ?_, ?_, ?_, ?_⟩
  · have := (lt_div_iff₀ (by positivity : (0 : ℝ) < σ₀ + 1)).mp hr4
    nlinarith
  · have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (σ₀ + 1))).mp hr5
    nlinarith
  · have hθ' : t * m = 1 + m * r ^ 2 := by
      have k : m * (1 / m) = 1 := mul_one_div_cancel hm.ne'
      linear_combination m * hθ + k
    have k : 1 / t * t = 1 := one_div_mul_cancel ht0.ne'
    have hinv : 1 / t - m = -(m * r ^ 2) * (1 / t) := by
      linear_combination (-(1 / t)) * hθ' + m * k
    rw [hinv, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < m * r ^ 2),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / t)]
    have k1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 64 * m)).mp hr6
    have k3 : m * r ^ 2 * (1 / t) ≤ m * r ^ 2 * (2 * m) :=
      mul_le_mul_of_nonneg_left hinvt (by positivity)
    have k4 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 2 * m ^ 2)
    have k5 := mul_lt_mul_of_pos_left k1 (by positivity : (0 : ℝ) < m / 32)
    linarith
  · have k1 := (lt_div_iff₀ hm).mp hr7
    have := mul_le_mul_of_nonneg_left k2 hm.le
    linarith

/-- The cube bound from the two branches of the characteristic map, the jump included. -/
theorem cube_bound_of_branches {Φ : ℝ → ℝ} {g A A' σ₀ ξ X σa σb : ℝ} (hg : 0 < g)
    (hξ : 0 ≤ ξ) (hσ₀ : 0 < σ₀) (hσab : σa ≤ σb) (hca : 9 / 10 * σ₀ ≤ |σa|)
    (hcb : 9 / 10 * σ₀ ≤ |σb|) (hΦa : Φ σa = X) (hΦb : Φ σb = X + ξ)
    (hXa : |X| ≤ A * (1 + σa ^ 2) * (1 + |σa|))
    (hR : ∀ σ₁, 9 / 10 * σ₀ ≤ σ₁ → σ₁ ≤ σb →
      g * (σb - σ₁) * (1 + σ₁ ^ 2 + σb ^ 2) ≤ Φ σb - Φ σ₁)
    (hL : ∀ σ₂, σa ≤ σ₂ → σ₂ ≤ -(9 / 10 * σ₀) →
      g * (σ₂ - σa) * (1 + σa ^ 2 + σ₂ ^ 2) ≤ Φ σ₂ - Φ σa)
    (hA1 : |Φ (-(9 / 10 * σ₀))| ≤ A') (hA2 : |Φ (9 / 10 * σ₀)| ≤ A') :
    (σb - σa) ^ 3 * (1 + |X|) ^ 2 ≤
      max ((2 + 4 * A ^ 2) / g ^ 3 * ξ ^ 3)
        ((9 / 5 * σ₀ + 2 * (2 * A' + ξ) / g) ^ 3 * (1 + A' + ξ) ^ 2) := by
  rcases le_or_gt (9 / 10 * σ₀) σa with ha | ha
  · -- both feet on the right branch
    have hg' := hR σa ha hσab
    rw [hΦa, hΦb] at hg'
    have k := cube_mul_sq_le_of_growth hg hσab hg' (Or.inl rfl) hXa
    rw [show X + ξ - X = ξ by ring] at k
    exact k.trans (le_max_left _ _)
  · have ha' : σa ≤ -(9 / 10 * σ₀) := by
      rcases le_abs.mp hca with h1 | h1 <;> linarith
    rcases le_or_gt σb (-(9 / 10 * σ₀)) with hb' | hb'
    · -- both feet on the left branch
      have hg' := hL σb hσab hb'
      rw [hΦa, hΦb] at hg'
      have k := cube_mul_sq_le_of_growth hg hσab hg' (Or.inl rfl) hXa
      rw [show X + ξ - X = ξ by ring] at k
      exact k.trans (le_max_left _ _)
    · -- the jump across the shock
      have hb'' : 9 / 10 * σ₀ ≤ σb := by
        rcases le_abs.mp hcb with h1 | h1 <;> linarith
      have hg1 := hL (-(9 / 10 * σ₀)) ha' le_rfl
      have hg2 := hR (9 / 10 * σ₀) le_rfl hb''
      rw [hΦa] at hg1
      rw [hΦb] at hg2
      have k1 : g * (-(9 / 10 * σ₀) - σa) ≤ Φ (-(9 / 10 * σ₀)) - X := by
        have : 0 ≤ g * (-(9 / 10 * σ₀) - σa) := mul_nonneg hg.le (by linarith)
        exact le_trans (le_mul_of_one_le_right this
          (by nlinarith [sq_nonneg σa, sq_nonneg (9 / 10 * σ₀)])) hg1
      have k2 : g * (σb - 9 / 10 * σ₀) ≤ X + ξ - Φ (9 / 10 * σ₀) := by
        have : 0 ≤ g * (σb - 9 / 10 * σ₀) := mul_nonneg hg.le (by linarith)
        exact le_trans (le_mul_of_one_le_right this
          (by nlinarith [sq_nonneg σb, sq_nonneg (9 / 10 * σ₀)])) hg2
      exact (jump_bound hg hξ hσ₀.le ha' hb'' hA1 hA2 k1 k2).trans (le_max_right _ _)

namespace PreshockSetting

variable {ψ : ℝ → ℝ} {m y₁ : ℝ}

/-- **The feet of one period.**  For small `|θ| = r²` the feet of the points of
`[x₁(t) - 1/2, x₁(t) + 3/4]` lie within `1 - r₀` of `y₁`, uniformly in the selection. -/
theorem exists_feet_bound (h : PreshockSetting ψ m y₁) :
    ∃ r₀ > 0, r₀ ≤ 1 / 8 ∧ ∃ ρ > 0, ∀ r t e : ℝ, ∀ Y : ℝ → ℝ, 0 < r → r < ρ → |e| = 1 →
      t - 1 / m = e * r ^ 2 → IsHopfLaxSelection ψ t Y → ∀ x,
      preshockPath ψ y₁ t - 1 / 2 ≤ x → x ≤ preshockPath ψ y₁ t + 3 / 4 →
      |Y x - y₁| ≤ 1 - r₀ := by
  have hm := h.m_pos
  obtain ⟨B₀, hB₀⟩ := h.exists_bound0
  obtain ⟨B₂, hB₂⟩ := h.exists_bound2
  have hB₂0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  obtain ⟨c₄, hc₄, hQc⟩ := h.exists_quarticGap_ge
    (S₀ := Real.sqrt (8 * B₀ / m) + 2 / m * |deriv ψ y₁| + 1) (by positivity)
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀ : ℝ, r₀ = 1 / (8 * (1 + 2 / m * B₂)) := ⟨_, rfl⟩
  have hpos : 0 < 1 + 2 / m * B₂ := by positivity
  have hr₀ : 0 < r₀ := by rw [hr₀def]; positivity
  have hr₀B : (1 + 2 / m * B₂) * r₀ = 1 / 8 := by
    rw [hr₀def, mul_one_div, div_eq_iff (by positivity)]
    ring
  have hr₀8 : r₀ ≤ 1 / 8 := by
    have : 1 * r₀ ≤ (1 + 2 / m * B₂) * r₀ :=
      mul_le_mul_of_nonneg_right (by linarith [hpos, (by positivity : 0 ≤ 2 / m * B₂)]) hr₀.le
    linarith
  refine ⟨r₀, hr₀, hr₀8, min (min 1 (1 / (2 * m))) (r₀ / (1 + m ^ 2 / c₄)), by positivity, ?_⟩
  intro r t e Y hr hrρ he hθ hY x hx1 hx2
  obtain ⟨hrA, hr3⟩ := lt_min_iff.mp hrρ
  obtain ⟨hr1, hr2⟩ := lt_min_iff.mp hrA
  obtain ⟨ht0, ht2, hinvt, -⟩ := time_facts_of_eq hm he hθ hr hr1 hr2
  have hloc : ∀ k : ℝ, (∀ z, ψ (z + k) = ψ z) →
      |Y (preshockPath ψ y₁ t + k) - k - y₁| < r₀ := by
    intro k hk
    have hmin := minimiser_sub_period hk (hY (preshockPath ψ y₁ t + k))
    have h1 := h.abs_minimiser_sub_le hB₀ hc₄ hQc ht0 ht2 hinvt hr hr1.le he hθ hmin
    have h2 : r * (1 + m ^ 2 / c₄) < r₀ := by
      rwa [lt_div_iff₀ (by positivity)] at hr3
    linarith
  have hP : |Y (preshockPath ψ y₁ t + 1) - 1 - y₁| < r₀ := hloc 1 h.periodic
  have hM : |Y (preshockPath ψ y₁ t - 1) + 1 - y₁| < r₀ := by
    have hk : ∀ z, ψ (z + -1) = ψ z := fun z => by
      rw [← sub_eq_add_neg]
      exact h.periodic.sub_eq z
    have := hloc (-1) hk
    rwa [← sub_eq_add_neg, sub_neg_eq_add] at this
  have hr₀' : (1 + t * B₂) * r₀ < 1 / 4 := by
    have : (1 + t * B₂) * r₀ ≤ (1 + 2 / m * B₂) * r₀ := by
      apply mul_le_mul_of_nonneg_right _ hr₀.le
      have := mul_le_mul_of_nonneg_right ht2 hB₂0
      linarith
    linarith
  obtain ⟨k1, k2⟩ := h.feet_range hY ht0 hB₂ hr₀' hP hM hx1 hx2
  rw [abs_le]
  constructor <;> linarith

/-- **Uniform domination before breaking.**  For `t = 1/m - r²` with `r` small, the rescaled
velocity increments over the period window satisfy `|Δ|³ (1 + |X|)² ≤ K`. -/
theorem exists_velocity_cube_bound_before (h : PreshockSetting ψ m y₁) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∃ ρ > 0, ∃ K, ∀ r t : ℝ, ∀ Y : ℝ → ℝ, ∀ X : ℝ, 0 < r → r < ρ → t - 1 / m = -1 * r ^ 2 →
      IsHopfLaxSelection ψ t Y → |X| ≤ 1 / (2 * r ^ 3) →
      |r⁻¹ * (hopfLaxVelocity t Y (preshockPath ψ y₁ t + r ^ 3 * (X + ξ)) -
        hopfLaxVelocity t Y (preshockPath ψ y₁ t + r ^ 3 * X))| ^ 3 * (1 + |X|) ^ 2 ≤ K := by
  have hm := h.m_pos
  have hb := h.b_pos
  obtain ⟨r₀, hr₀, hr₀8, ρ₁, hρ₁, hfeet⟩ := h.exists_feet_bound
  obtain ⟨B₂, hB₂⟩ := h.exists_bound2
  have hB₂0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  obtain ⟨δ, hδ, hT⟩ := h.taylor (η := preshockCoeff ψ y₁) hb
  have hr₁ : 0 < min δ r₀ := lt_min hδ hr₀
  obtain ⟨η_g, hηg, hgap⟩ := h.exists_gap hr₁ (by linarith [min_le_right δ r₀])
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ,
      c₁ = min (3 * preshockCoeff ψ y₁ - preshockCoeff ψ y₁) η_g := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by rw [hc₁def]; exact lt_min (by linarith) hηg
  have hQ : ∀ s, |s| ≤ 1 - r₀ → c₁ * s ^ 2 ≤ deriv (deriv ψ) (y₁ + s) + m := by
    intro s hs
    rw [hc₁def]
    exact deriv2_lower (fun s hs => (hT s hs).1) hgap hr₁.le (min_le_left _ _) hηg.le
      (by linarith [min_le_right δ r₀])
  obtain ⟨C₃, hC₃def⟩ : ∃ C₃ : ℝ,
      C₃ = preshockCoeff ψ y₁ + preshockCoeff ψ y₁ + (B₂ + m) / δ ^ 2 := ⟨_, rfl⟩
  have hC₃ : 0 ≤ C₃ := by rw [hC₃def]; positivity
  have hgd : ∀ s, |gapDeriv ψ m y₁ s| ≤ C₃ * |s| ^ 3 := by
    intro s
    rw [hC₃def]
    exact h.abs_gapDeriv_le hδ hb.le (fun s hs => (hT s hs).2.1) hB₂
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = m + 2 / m * C₃ := ⟨_, rfl⟩
  obtain ⟨cg, hcgdef⟩ : ∃ cg : ℝ, cg = min m (c₁ / (2 * m)) / 6 := ⟨_, rfl⟩
  have hcg : 0 < cg := by rw [hcgdef]; positivity
  refine ⟨min ρ₁ (min (min 1 (1 / (2 * m))) (1 / (4 * (ξ + 1)))), by positivity,
    32 * m ^ 3 * (9 / 4 * ξ ^ 3 + (2 + 4 * A ^ 2) / cg ^ 3 * ξ ^ 3), ?_⟩
  intro r t Y X hr hrρ hθ hY hX
  obtain ⟨hrρ₁, hrB⟩ := lt_min_iff.mp hrρ
  obtain ⟨hrA, hr3⟩ := lt_min_iff.mp hrB
  obtain ⟨hr1, hr2⟩ := lt_min_iff.mp hrA
  have he : |(-1 : ℝ)| = 1 := by norm_num
  obtain ⟨ht0, ht2, hinvt, ht1⟩ := time_facts_of_eq hm he hθ hr hr1 hr2
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = preshockPath ψ y₁ t := ⟨_, rfl⟩
  obtain ⟨w1, w2, w3, w4, w5⟩ := window_facts (x₁ := x₁) hr hr1 hξ hr3 hX
  obtain ⟨xa, hxa⟩ : ∃ xa, xa = x₁ + r ^ 3 * X := ⟨_, rfl⟩
  obtain ⟨xb, hxb⟩ : ∃ xb, xb = x₁ + r ^ 3 * (X + ξ) := ⟨_, rfl⟩
  rw [← hxa] at w1 w2 w5
  rw [← hxb] at w3 w4 w5
  have hfa : |Y xa - y₁| ≤ 1 - r₀ := by
    have := hfeet r t (-1) Y hr hrρ₁ he hθ hY xa
    rw [← hx₁] at this
    exact this w1 w2
  have hfb : |Y xb - y₁| ≤ 1 - r₀ := by
    have := hfeet r t (-1) Y hr hrρ₁ he hθ hY xb
    rw [← hx₁] at this
    exact this w3 w4
  obtain ⟨σa, hσa⟩ : ∃ σa, σa = (Y xa - y₁) / r := ⟨_, rfl⟩
  obtain ⟨σb, hσb⟩ : ∃ σb, σb = (Y xb - y₁) / r := ⟨_, rfl⟩
  have hrσa : r * σa = Y xa - y₁ := by rw [hσa]; field_simp
  have hrσb : r * σb = Y xb - y₁ := by rw [hσb]; field_simp
  have hσab : σa ≤ σb := by
    rw [hσa, hσb]
    exact div_le_div_of_nonneg_right (by linarith [hY.monotone ht0 w5]) hr.le
  have hΦa : charMap ψ m y₁ r t (-1) σa = X := by
    rw [hσa, hxa, hx₁]
    exact h.charMap_foot ht0 hr hθ hY
  have hΦb : charMap ψ m y₁ r t (-1) σb = X + ξ := by
    rw [hσb, hxb, hx₁]
    exact h.charMap_foot ht0 hr hθ hY
  have hgrow := h.charMap_growth_before ht0 hr hc₁.le hQ (by rw [hrσa]; exact hfa)
    (by rw [hrσb]; exact hfb) hσab
  rw [hΦa, hΦb] at hgrow
  have hcgle : cg ≤ min m (t * c₁) / 6 := by
    rw [hcgdef]
    have a1 := mul_le_mul_of_nonneg_right ht1 hc₁.le
    have a2 : c₁ / (2 * m) = 1 / (2 * m) * c₁ := by ring
    have a3 : c₁ / (2 * m) ≤ t * c₁ := by linarith
    have := min_le_min_left m a3
    linarith
  have hgrow' : cg * (σb - σa) * (1 + σa ^ 2 + σb ^ 2) ≤ X + ξ - X := by
    have k : 0 ≤ (σb - σa) * (1 + σa ^ 2 + σb ^ 2) := mul_nonneg (by linarith) (by positivity)
    have := mul_le_mul_of_nonneg_right hcgle k
    calc cg * (σb - σa) * (1 + σa ^ 2 + σb ^ 2) = cg * ((σb - σa) * (1 + σa ^ 2 + σb ^ 2)) := by
          ring
      _ ≤ min m (t * c₁) / 6 * ((σb - σa) * (1 + σa ^ 2 + σb ^ 2)) := this
      _ = min m (t * c₁) / 6 * (σb - σa) * (1 + σa ^ 2 + σb ^ 2) := by ring
      _ ≤ X + ξ - X := hgrow
  have hbound : |X| ≤ A * (1 + σa ^ 2) * (1 + |σa|) := by
    have k := abs_charMap_le hm hr ht0.le he hC₃ (hgd (r * σa))
    rw [hΦa] at k
    have k2 : m + t * C₃ ≤ A := by
      rw [hAdef]
      have := mul_le_mul_of_nonneg_right ht2 hC₃
      linarith
    have k3 : 0 ≤ (1 + σa ^ 2) * (1 + |σa|) := by positivity
    calc |X| ≤ (m + t * C₃) * (1 + σa ^ 2) * (1 + |σa|) := k
      _ = (m + t * C₃) * ((1 + σa ^ 2) * (1 + |σa|)) := by ring
      _ ≤ A * ((1 + σa ^ 2) * (1 + |σa|)) := mul_le_mul_of_nonneg_right k2 k3
      _ = A * (1 + σa ^ 2) * (1 + |σa|) := by ring
  have hcube := cube_mul_sq_le_of_growth hcg hσab hgrow' (Or.inl rfl) hbound
  rw [show X + ξ - X = ξ by ring] at hcube
  rw [velocity_increment_eq (y₁ := y₁) ht0.ne' hr.ne', ← hx₁, ← hxa, ← hxb, ← hσa, ← hσb]
  exact velocity_cube_bound hr hr1.le ht0 hinvt hξ (sub_nonneg.mpr hσab) hX hcube

/-- Growth of the characteristic map on the right branch after breaking. -/
theorem charMap_growth_right (h : PreshockSetting ψ m y₁) {r t c₂ σ₀ r₀ σ₁ σ₂ : ℝ}
    (hr : 0 < r) (hσ₀ : 0 < σ₀) (hc₂ : 0 ≤ c₂)
    (hderiv : ∀ σ, 9 / 10 * σ₀ ≤ |σ| → |r * σ| ≤ 1 - r₀ →
      c₂ * (1 + σ ^ 2) ≤ -(m * 1) + t * (deriv (deriv ψ) (y₁ + r * σ) + m) / r ^ 2)
    (h1 : 9 / 10 * σ₀ ≤ σ₁) (h12 : σ₁ ≤ σ₂) (h2 : r * σ₂ ≤ 1 - r₀) :
    c₂ / 6 * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤
      charMap ψ m y₁ r t 1 σ₂ - charMap ψ m y₁ r t 1 σ₁ := by
  have hb2 : σ₂ ≤ (1 - r₀) / r := by rw [le_div_iff₀ hr]; linarith
  refine growth_of_deriv_ge (a := 9 / 10 * σ₀) (b := (1 - r₀) / r)
    (f' := fun σ => -(m * 1) + t * (deriv (deriv ψ) (y₁ + r * σ) + m) / r ^ 2) hc₂
    (fun σ _ => h.hasDerivAt_charMap hr.ne' t 1 σ) ?_ ⟨h1, h12.trans hb2⟩
    ⟨h1.trans h12, hb2⟩ h12
  intro σ hσ
  have hσpos : 0 ≤ σ := by linarith [hσ.1]
  apply hderiv σ
  · rw [abs_of_nonneg hσpos]
    exact hσ.1
  · rw [abs_of_nonneg (mul_nonneg hr.le hσpos)]
    have := (le_div_iff₀ hr).mp hσ.2
    linarith

/-- Growth of the characteristic map on the left branch after breaking. -/
theorem charMap_growth_left (h : PreshockSetting ψ m y₁) {r t c₂ σ₀ r₀ σ₁ σ₂ : ℝ}
    (hr : 0 < r) (hσ₀ : 0 < σ₀) (hc₂ : 0 ≤ c₂)
    (hderiv : ∀ σ, 9 / 10 * σ₀ ≤ |σ| → |r * σ| ≤ 1 - r₀ →
      c₂ * (1 + σ ^ 2) ≤ -(m * 1) + t * (deriv (deriv ψ) (y₁ + r * σ) + m) / r ^ 2)
    (h1 : -(1 - r₀) ≤ r * σ₁) (h12 : σ₁ ≤ σ₂) (h2 : σ₂ ≤ -(9 / 10 * σ₀)) :
    c₂ / 6 * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤
      charMap ψ m y₁ r t 1 σ₂ - charMap ψ m y₁ r t 1 σ₁ := by
  have e : -((1 - r₀) / r) = (-(1 - r₀)) / r := by ring
  have ha1 : -((1 - r₀) / r) ≤ σ₁ := by
    rw [e, div_le_iff₀ hr]
    linarith
  refine growth_of_deriv_ge (a := -((1 - r₀) / r)) (b := -(9 / 10 * σ₀))
    (f' := fun σ => -(m * 1) + t * (deriv (deriv ψ) (y₁ + r * σ) + m) / r ^ 2) hc₂
    (fun σ _ => h.hasDerivAt_charMap hr.ne' t 1 σ) ?_ ⟨ha1, h12.trans h2⟩
    ⟨ha1.trans h12, h2⟩ h12
  intro σ hσ
  have hσneg : σ ≤ 0 := by linarith [hσ.2]
  apply hderiv σ
  · rw [abs_of_nonpos hσneg]
    linarith [hσ.2]
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr.le hσneg)]
    have k := hσ.1
    rw [e, div_le_iff₀ hr] at k
    linarith

/-- **Uniform domination after breaking**, the jump across the shock included.  For
`t = 1/m + r²` with `r` small, the rescaled velocity increments over the period window satisfy
`|Δ|³ (1 + |X|)² ≤ K`. -/
theorem exists_velocity_cube_bound_after (h : PreshockSetting ψ m y₁) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∃ ρ > 0, ∃ K, ∀ r t : ℝ, ∀ Y : ℝ → ℝ, ∀ X : ℝ, 0 < r → r < ρ → t - 1 / m = 1 * r ^ 2 →
      IsHopfLaxSelection ψ t Y → |X| ≤ 1 / (2 * r ^ 3) →
      |r⁻¹ * (hopfLaxVelocity t Y (preshockPath ψ y₁ t + r ^ 3 * (X + ξ)) -
        hopfLaxVelocity t Y (preshockPath ψ y₁ t + r ^ 3 * X))| ^ 3 * (1 + |X|) ^ 2 ≤ K := by
  have hm := h.m_pos
  have hb := h.b_pos
  obtain ⟨r₀, hr₀, hr₀8, ρ₁, hρ₁, hfeet⟩ := h.exists_feet_bound
  obtain ⟨B₂, hB₂⟩ := h.exists_bound2
  have hB₂0 : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = preshockCoeff ψ y₁ * (19 / 100) ^ 2 / 64 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hη2 : η ≤ preshockCoeff ψ y₁ / 2 := by rw [hηdef]; linarith only [hb]
  obtain ⟨δ, hδ, hT⟩ := h.taylor hη
  have hr₁ : 0 < min δ r₀ := lt_min hδ hr₀
  obtain ⟨η_g, hηg, hgap⟩ := h.exists_gap hr₁ (by linarith [min_le_right δ r₀])
  have hgap' : ∀ s, δ < |s| → |s| ≤ 1 - r₀ → η_g ≤ deriv (deriv ψ) (y₁ + s) + m := by
    intro s hs1 hs2
    refine hgap (y₁ + s) fun k => ?_
    rw [show y₁ + s - (y₁ + k) = s - k by ring]
    exact le_abs_sub_int (by linarith [min_le_left δ r₀]) (by linarith [min_le_right δ r₀]) k
  obtain ⟨C₃, hC₃def⟩ : ∃ C₃ : ℝ, C₃ = preshockCoeff ψ y₁ + η + (B₂ + m) / δ ^ 2 := ⟨_, rfl⟩
  have hC₃ : 0 ≤ C₃ := by rw [hC₃def]; positivity
  have hgd : ∀ s, |gapDeriv ψ m y₁ s| ≤ C₃ * |s| ^ 3 := by
    intro s
    rw [hC₃def]
    exact h.abs_gapDeriv_le hδ hη.le (fun s hs => (hT s hs).2.1) hB₂
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = m + 2 / m * C₃ := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [hAdef]; positivity
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂ : ℝ,
      c₂ = min (min (preshockCoeff ψ y₁ / (2 * m)) (81 / 200 * m)) (η_g / (4 * m)) :=
    ⟨_, rfl⟩
  have hc₂ : 0 < c₂ := by rw [hc₂def]; positivity
  have hg : 0 < c₂ / 6 := by positivity
  obtain ⟨σ₀, hσ₀def⟩ : ∃ σ₀ : ℝ, σ₀ = sigmaZero m (preshockCoeff ψ y₁) := ⟨_, rfl⟩
  have hσ₀ : 0 < σ₀ := by rw [hσ₀def]; exact sigmaZero_pos hm hb
  obtain ⟨A', hA'def⟩ : ∃ A' : ℝ, A' = A * (1 + σ₀ ^ 2) * (1 + σ₀) := ⟨_, rfl⟩
  refine ⟨min ρ₁ (min (min 1 (1 / (2 * m))) (min (1 / (4 * (ξ + 1))) (min (δ / (σ₀ + 1))
    (min (1 / (2 * (σ₀ + 1))) (min ((19 / 100) ^ 2 / (64 * m)) (η_g / (2 * m) / m)))))),
    by positivity, 32 * m ^ 3 * (9 / 4 * ξ ^ 3 + max ((2 + 4 * A ^ 2) / (c₂ / 6) ^ 3 * ξ ^ 3)
      ((9 / 5 * σ₀ + 2 * (2 * A' + ξ) / (c₂ / 6)) ^ 3 * (1 + A' + ξ) ^ 2)), ?_⟩
  intro r t Y X hr hrρ hθ hY hX
  obtain ⟨hrρ₁, hrB⟩ := lt_min_iff.mp hrρ
  obtain ⟨hrA, hrC⟩ := lt_min_iff.mp hrB
  obtain ⟨hr1, hr2⟩ := lt_min_iff.mp hrA
  obtain ⟨hr3, hrD⟩ := lt_min_iff.mp hrC
  obtain ⟨hr4, hrE⟩ := lt_min_iff.mp hrD
  obtain ⟨hr5, hrF⟩ := lt_min_iff.mp hrE
  obtain ⟨hr6, hr7⟩ := lt_min_iff.mp hrF
  have he : |(1 : ℝ)| = 1 := abs_one
  obtain ⟨ht0, ht2, hinvt, -⟩ := time_facts_of_eq hm he hθ hr hr1 hr2
  obtain ⟨htm, hrσ₀, hrσ₀', ht', hmr⟩ :=
    small_r_facts hm hσ₀ hr hr1 hθ ht0 hinvt hr4 hr5 hr6 hr7
  obtain ⟨x₁, hx₁⟩ : ∃ x₁, x₁ = preshockPath ψ y₁ t := ⟨_, rfl⟩
  obtain ⟨w1, w2, w3, w4, w5⟩ := window_facts (x₁ := x₁) hr hr1 hξ hr3 hX
  obtain ⟨xa, hxa⟩ : ∃ xa, xa = x₁ + r ^ 3 * X := ⟨_, rfl⟩
  obtain ⟨xb, hxb⟩ : ∃ xb, xb = x₁ + r ^ 3 * (X + ξ) := ⟨_, rfl⟩
  rw [← hxa] at w1 w2 w5
  rw [← hxb] at w3 w4 w5
  have hfa : |Y xa - y₁| ≤ 1 - r₀ := by
    have := hfeet r t 1 Y hr hrρ₁ he hθ hY xa
    rw [← hx₁] at this
    exact this w1 w2
  have hfb : |Y xb - y₁| ≤ 1 - r₀ := by
    have := hfeet r t 1 Y hr hrρ₁ he hθ hY xb
    rw [← hx₁] at this
    exact this w3 w4
  obtain ⟨σa, hσa⟩ : ∃ σa, σa = (Y xa - y₁) / r := ⟨_, rfl⟩
  obtain ⟨σb, hσb⟩ : ∃ σb, σb = (Y xb - y₁) / r := ⟨_, rfl⟩
  have hrσa : r * σa = Y xa - y₁ := by rw [hσa]; field_simp
  have hrσb : r * σb = Y xb - y₁ := by rw [hσb]; field_simp
  have hσab : σa ≤ σb := by
    rw [hσa, hσb]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hY.monotone ht0 w5) y₁) hr.le
  have hΦa : charMap ψ m y₁ r t 1 σa = X := by
    rw [hσa, hxa, hx₁]
    exact h.charMap_foot ht0 hr hθ hY
  have hΦb : charMap ψ m y₁ r t 1 σb = X + ξ := by
    rw [hσb, hxb, hx₁]
    exact h.charMap_foot ht0 hr hθ hY
  -- every selected foot lies on one of the two branches
  have hca : 9 / 10 * σ₀ ≤ |σa| := by
    rw [hσ₀def, hσa, hxa, hx₁]
    exact h.chord ht0 hr hη.le (fun s hs => (hT s hs).2.2) (by rw [← hσ₀def]; exact hrσ₀)
      hηdef.le ht' (h.scaled_min ht0 hr hθ (hY (preshockPath ψ y₁ t + r ^ 3 * X)))
  have hcb : 9 / 10 * σ₀ ≤ |σb| := by
    rw [hσ₀def, hσb, hxb, hx₁]
    exact h.chord ht0 hr hη.le (fun s hs => (hT s hs).2.2) (by rw [← hσ₀def]; exact hrσ₀)
      hηdef.le ht' (h.scaled_min ht0 hr hθ (hY (preshockPath ψ y₁ t + r ^ 3 * (X + ξ))))
  -- the lower bound for the derivative of the characteristic map on the branches
  have hderiv : ∀ σ, 9 / 10 * σ₀ ≤ |σ| → |r * σ| ≤ 1 - r₀ →
      c₂ * (1 + σ ^ 2) ≤ -(m * 1) + t * (deriv (deriv ψ) (y₁ + r * σ) + m) / r ^ 2 := by
    intro σ hσ1 hσ2
    rw [hc₂def]
    exact h.charMap_deriv_after htm hr hr1.le hmr hη2 hηg (fun s hs => (hT s hs).1) hgap'
      (by rw [← hσ₀def]; exact hσ1) hσ2 hr₀.le
  -- the cubic majorant of the characteristic map
  have hΦbd : ∀ σ, |charMap ψ m y₁ r t 1 σ| ≤ A * (1 + σ ^ 2) * (1 + |σ|) := by
    intro σ
    have k := abs_charMap_le hm hr ht0.le he hC₃ (hgd (r * σ))
    have k2 : m + t * C₃ ≤ A := by
      rw [hAdef]
      have := mul_le_mul_of_nonneg_right ht2 hC₃
      linarith only [this]
    have k3 : 0 ≤ (1 + σ ^ 2) * (1 + |σ|) := by positivity
    calc |charMap ψ m y₁ r t 1 σ| ≤ (m + t * C₃) * (1 + σ ^ 2) * (1 + |σ|) := k
      _ = (m + t * C₃) * ((1 + σ ^ 2) * (1 + |σ|)) := by ring
      _ ≤ A * ((1 + σ ^ 2) * (1 + |σ|)) := mul_le_mul_of_nonneg_right k2 k3
      _ = A * (1 + σ ^ 2) * (1 + |σ|) := by ring
  have hΦ0 : ∀ σ, |σ| ≤ σ₀ → |charMap ψ m y₁ r t 1 σ| ≤ A' := by
    intro σ hσ
    have k1 : σ ^ 2 ≤ σ₀ ^ 2 := by
      calc σ ^ 2 = |σ| ^ 2 := (sq_abs σ).symm
        _ ≤ σ₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg σ) hσ 2
    rw [hA'def]
    calc |charMap ψ m y₁ r t 1 σ| ≤ A * (1 + σ ^ 2) * (1 + |σ|) := hΦbd σ
      _ ≤ A * (1 + σ₀ ^ 2) * (1 + σ₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [k1]) hA)
          (by linarith only [hσ]) (by positivity) (by positivity)
  have hXa : |X| ≤ A * (1 + σa ^ 2) * (1 + |σa|) := by
    have := hΦbd σa
    rwa [hΦa] at this
  have hrσa' := abs_le.mp (show |r * σa| ≤ 1 - r₀ by rw [hrσa]; exact hfa)
  have hrσb' := abs_le.mp (show |r * σb| ≤ 1 - r₀ by rw [hrσb]; exact hfb)
  have h9 : 9 / 10 * σ₀ ≤ σ₀ := by linarith only [hσ₀]
  have hcube := cube_bound_of_branches (Φ := charMap ψ m y₁ r t 1) (A := A) (A' := A') hg hξ
    hσ₀ hσab hca hcb hΦa hΦb hXa
    (fun σ₁ h1 h12 => h.charMap_growth_right hr hσ₀ hc₂.le hderiv h1 h12 hrσb'.2)
    (fun σ₂ h12 h2 => h.charMap_growth_left hr hσ₀ hc₂.le hderiv hrσa'.1 h12 h2)
    (hΦ0 _ (by rw [abs_neg, abs_of_pos (by positivity)]; exact h9))
    (hΦ0 _ (by rw [abs_of_pos (by positivity)]; exact h9))
  rw [velocity_increment_eq (y₁ := y₁) ht0.ne' hr.ne', ← hx₁, ← hxa, ← hxb, ← hσa, ← hσb]
  exact velocity_cube_bound hr hr1.le ht0 hinvt hξ (sub_nonneg.mpr hσab) hX hcube

end PreshockSetting

end Intermittency.Similarity
