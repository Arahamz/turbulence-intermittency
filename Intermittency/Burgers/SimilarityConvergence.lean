/-
Intermittency/Burgers/SimilarityConvergence.lean

Convergence of the rescaled Hopf--Lax velocity to the profiles of the cubic normal form on both
sides of the breaking time.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.SimilaritySetting

/-!
# Profile convergence near the breaking time

In the setting `PreshockSetting ψ m y₁`, let `t* = 1/m`, `θ = t - t*`, and let `Y t` be any
Hopf–Lax selection at each time `t > 0`.  In the similarity variables
`x = x₁(t) + |θ|^(3/2) X`, `y = y₁ + |θ|^(1/2) σ`, the rescaled foot
`σ_θ(X) = |θ|^(-1/2) (Y t x - y₁)` minimises the scaled Hopf–Lax functional, which converges
locally uniformly to the quartic `W(σ) = (b/4) σ⁴ ± (m²/2) σ² - m X σ`.  Its unique minimiser is
`σ₋(X)` before breaking and, for `X ≠ 0`, `σ₊(X)` after breaking; the quadratic growth of `W`
at the minimiser and a uniform bound on `σ_θ` give the convergence of the minimisers, and the
identity `u - u₀(y₁) = (x - x₁(t) - (y - y₁)) / t` gives that of the velocity:

* `tendsto_profile_before`: `|θ|^(-1/2) (u(x₁(t) + |θ|^(3/2) X, t) - u₀(y₁)) → U₋(X)` as
  `θ → 0⁻`, for every `X`;
* `tendsto_profile_after`: the same limit is `U₊(X)` as `θ → 0⁺`, for every `X ≠ 0`.

The selection need not commute with the unit translation.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency.Similarity

/-- A quartic inequality bounds its variable. -/
theorem abs_le_of_quartic_le {c A A' σ : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (h : c * σ ^ 4 ≤ A * σ ^ 2 + A' * |σ|) : |σ| ≤ 1 + (A + A') / c := by
  have hq : 0 ≤ (A + A') / c := by positivity
  rcases le_or_gt |σ| 1 with h1 | h1
  · linarith
  · have hsq : |σ| ≤ σ ^ 2 := by nlinarith [sq_abs σ]
    have hpos : 0 < σ ^ 2 := by nlinarith [sq_abs σ]
    have h2 : A * σ ^ 2 + A' * |σ| ≤ (A + A') * σ ^ 2 := by nlinarith
    have h3 : c * σ ^ 2 ≤ A + A' := by
      have h5 : c * σ ^ 2 * σ ^ 2 ≤ (A + A') * σ ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h5 hpos
    have h4 : σ ^ 2 ≤ (A + A') / c := by
      rw [le_div_iff₀ hc]
      linarith
    linarith

theorem rpow_three_halves {ε : ℝ} (hε : 0 ≤ ε) : ε ^ (3 / 2 : ℝ) = Real.sqrt ε ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε]
  norm_num

theorem rpow_neg_half {ε : ℝ} (hε : 0 ≤ ε) : ε ^ (-(1 / 2 : ℝ)) = (Real.sqrt ε)⁻¹ := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hε]

/-- Along a filter converging to `0`, `|θ|` is eventually small. -/
theorem eventually_abs_lt_of_le_nhds {l : Filter ℝ} (hl : l ≤ 𝓝 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ θ in l, |θ| < ρ := by
  have h0 : |(0 : ℝ)| < ρ := by simpa using hρ
  exact hl ((continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds h0))

/-- Elementary bound used for the closeness of the scaled functional to its limit. -/
theorem quartic_poly_le {η m X K τ d : ℝ} (hη : 0 ≤ η) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hτ : |τ| ≤ K) :
    η * τ ^ 4 + m / 2 * d * τ ^ 2 + |X| * d * |τ| ≤
      η * K ^ 4 + d * (m / 2 * K ^ 2 + |X| * K) := by
  have hK : 0 ≤ K := (abs_nonneg τ).trans hτ
  have hτ4 : τ ^ 4 ≤ K ^ 4 := by
    have e4 : τ ^ 4 = |τ| ^ 4 := by
      rw [pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ τ ^ 4)]
    rw [e4]
    exact pow_le_pow_left₀ (abs_nonneg τ) hτ 4
  have hτ2 : τ ^ 2 ≤ K ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg τ) hτ 2
  have e1 : η * τ ^ 4 ≤ η * K ^ 4 := mul_le_mul_of_nonneg_left hτ4 hη
  have e2 : m / 2 * d * τ ^ 2 ≤ m / 2 * d * K ^ 2 :=
    mul_le_mul_of_nonneg_left hτ2 (by positivity)
  have e3 : |X| * d * |τ| ≤ |X| * d * K := mul_le_mul_of_nonneg_left hτ (by positivity)
  have e5 : d * (m / 2 * K ^ 2 + |X| * K) = m / 2 * d * K ^ 2 + |X| * d * K := by ring
  linarith

/-- Argmin estimate: quadratic growth of `W` at `σ*`, minimality of `σ` for `V` and closeness of
`V` and `W` at both points give `κ (σ - σ*)² ≤ 2 E`. -/
theorem sq_sub_le_of_close {V W : ℝ → ℝ} {κ E σ σs : ℝ}
    (hgrow : κ * (σ - σs) ^ 2 ≤ W σ - W σs) (hmin : V σ ≤ V σs)
    (h1 : |V σ - W σ| ≤ E) (h2 : |V σs - W σs| ≤ E) : κ * (σ - σs) ^ 2 ≤ 2 * E := by
  have a := abs_le.mp h1
  have c := abs_le.mp h2
  linarith [a.1, c.2]

/-- Elementary facts on the time `t = 1/m + θ` for `|θ| < 1/(2m)`. -/
theorem time_facts {m θ : ℝ} (hm : 0 < m) (hθ : |θ| < 1 / (2 * m)) :
    0 < 1 / m + θ ∧ 1 / m + θ ≤ 2 / m ∧ 1 / (1 / m + θ) ≤ 2 * m := by
  have h1 := abs_lt.mp hθ
  have e1 : 1 / (2 * m) = 1 / m / 2 := by field_simp
  have hm1 : 0 < 1 / m := by positivity
  have htpos : 1 / (2 * m) < 1 / m + θ := by rw [e1] at h1 ⊢; linarith [h1.1]
  refine ⟨lt_trans (by positivity) htpos, ?_, ?_⟩
  · have e2 : 2 / m = 1 / m + 1 / m := by ring
    rw [e1] at h1
    linarith [h1.2]
  · rw [div_le_iff₀ (lt_trans (by positivity) htpos)]
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * m)).mp htpos
    linarith

namespace PreshockSetting

variable {ψ : ℝ → ℝ} {m y₁ : ℝ}

/-- The foot of a Hopf–Lax minimiser near the preshock stays in a bounded set. -/
theorem abs_foot_sub_le (h : PreshockSetting ψ m y₁) {B t r X y : ℝ} (hB : ∀ x, |ψ x| ≤ B)
    (ht : 0 < t) (ht2 : t ≤ 2 / m) (hr : 0 < r) (hr1 : r ≤ 1)
    (hy : ∀ z, ψ y + (preshockPath ψ y₁ t + r ^ 3 * X - y) ^ 2 / (2 * t) ≤
      ψ z + (preshockPath ψ y₁ t + r ^ 3 * X - z) ^ 2 / (2 * t)) :
    |y - y₁| ≤ Real.sqrt (8 * B / m) + 2 / m * |deriv ψ y₁| + |X| := by
  have hm := h.m_pos
  set x := preshockPath ψ y₁ t + r ^ 3 * X with hx
  have h1 : (x - y) ^ 2 ≤ 4 * B * t := by
    have k1 := hy x
    have k2 := abs_le.mp (hB x)
    have k3 := abs_le.mp (hB y)
    have k4 : (x - x) ^ 2 / (2 * t) = 0 := by simp
    rw [k4] at k1
    have k5 : (x - y) ^ 2 / (2 * t) ≤ 2 * B := by linarith
    rw [div_le_iff₀ (by positivity)] at k5
    linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h2 : |x - y| ≤ Real.sqrt (8 * B / m) := by
    refine Real.abs_le_sqrt (h1.trans ?_)
    calc 4 * B * t ≤ 4 * B * (2 / m) := mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ = 8 * B / m := by ring
  have h3 : |x - y₁| ≤ 2 / m * |deriv ψ y₁| + |X| := by
    have e4 : x - y₁ = t * deriv ψ y₁ + r ^ 3 * X := by
      rw [hx, preshockPath]
      ring
    rw [e4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (by positivity : 0 < r ^ 3)]
    have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr.le hr1
    have e5 : t * |deriv ψ y₁| ≤ 2 / m * |deriv ψ y₁| :=
      mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
    have e6 : r ^ 3 * |X| ≤ 1 * |X| := mul_le_mul_of_nonneg_right hr3 (abs_nonneg X)
    linarith
  have h4 : |y - y₁| ≤ |x - y| + |x - y₁| := by
    have := abs_sub_le y x y₁
    rw [abs_sub_comm y x] at this
    exact this
  linarith

/-- The rescaled foot of a minimiser is bounded in terms of the quartic lower bound `c`. -/
theorem abs_scaled_foot_le (h : PreshockSetting ψ m y₁) {c t r e X σ : ℝ} (hc : 0 < c)
    (ht : 0 < t) (hinvt : 1 / t ≤ 2 * m) (hr : 0 < r) (he : |e| = 1)
    (hQ : c * (r * σ) ^ 4 ≤ quarticGap ψ m y₁ (r * σ))
    (hV : scaledFunctional ψ m y₁ r t e X σ ≤ scaledFunctional ψ m y₁ r t e X 0) :
    |σ| ≤ 1 + (m ^ 2 + 2 * m * |X|) / c := by
  have hm := h.m_pos
  have eV0 : scaledFunctional ψ m y₁ r t e X 0 = 0 := by
    simp [scaledFunctional, quarticGap_zero]
  rw [eV0] at hV
  unfold scaledFunctional at hV
  have hr4 : 0 < r ^ 4 := by positivity
  have e2 : c * σ ^ 4 ≤ quarticGap ψ m y₁ (r * σ) / r ^ 4 := by
    rw [le_div_iff₀ hr4]
    calc c * σ ^ 4 * r ^ 4 = c * (r * σ) ^ 4 := by ring
      _ ≤ _ := hQ
  have e3 : m * e / (2 * t) * σ ^ 2 ≤ m ^ 2 * σ ^ 2 := by
    have h5 : m * e / (2 * t) ≤ |m * e / (2 * t)| := le_abs_self _
    rw [abs_div, abs_mul, he, abs_of_pos hm, abs_of_pos (by positivity : 0 < 2 * t)] at h5
    have h6 : m * 1 / (2 * t) = m / 2 * (1 / t) := by ring
    rw [h6] at h5
    have h7 : m / 2 * (1 / t) ≤ m / 2 * (2 * m) := mul_le_mul_of_nonneg_left hinvt (by positivity)
    have h8 : m * e / (2 * t) ≤ m ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h8 (sq_nonneg σ)
  have e4 : X / t * σ ≤ 2 * m * |X| * |σ| := by
    have h5 : X / t * σ ≤ |X / t * σ| := le_abs_self _
    rw [abs_mul, abs_div, abs_of_pos ht] at h5
    have h6 : |X| / t * |σ| = |X| * (1 / t) * |σ| := by ring
    have h7 : |X| * (1 / t) * |σ| ≤ |X| * (2 * m) * |σ| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg σ)
      exact mul_le_mul_of_nonneg_left hinvt (abs_nonneg X)
    linarith
  have key : c * σ ^ 4 ≤ m ^ 2 * σ ^ 2 + 2 * m * |X| * |σ| := by linarith
  exact abs_le_of_quartic_le hc (by positivity) (by positivity) key

/-- **Convergence of the rescaled minimisers.**  Let `l` be a filter of time differences `θ`
converging to `0` with `θ = e |θ| ≠ 0` eventually, where `|e| = 1`, and let `σ*` be a critical
point of the limit functional (`b σ*³ - e m² σ* = m X`) at which it grows quadratically
(`b σ*² - e m² > 0`).  Then the rescaled feet of every family of Hopf–Lax selections converge to
`σ*`. -/
theorem tendsto_scaled_foot (h : PreshockSetting ψ m y₁) {Y : ℝ → ℝ → ℝ}
    (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) {l : Filter ℝ} {e X σs : ℝ}
    (he : |e| = 1) (hl : l ≤ 𝓝 0) (hsign : ∀ᶠ θ in l, θ ≠ 0 ∧ θ = e * |θ|)
    (hσs : preshockCoeff ψ y₁ * σs ^ 3 - e * m ^ 2 * σs = m * X)
    (hκ : 0 < preshockCoeff ψ y₁ * σs ^ 2 - e * m ^ 2) :
    Tendsto (fun θ => (Y (1 / m + θ) (preshockPath ψ y₁ (1 / m + θ) +
      Real.sqrt |θ| ^ 3 * X) - y₁) / Real.sqrt |θ|) l (𝓝 σs) := by
  have hm := h.m_pos
  have hb : 0 < preshockCoeff ψ y₁ := h.b_pos
  obtain ⟨B, hB⟩ := h.exists_bound0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hS₀pos : 0 < Real.sqrt (8 * B / m) + 2 / m * |deriv ψ y₁| + |X| + 1 := by positivity
  obtain ⟨c, hc, hQc⟩ := h.exists_quarticGap_ge hS₀pos
  have hκpos : 0 < (preshockCoeff ψ y₁ * σs ^ 2 - e * m ^ 2) / 2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + (m ^ 2 + 2 * m * |X|) / c + |σs| := ⟨_, rfl⟩
  have hq : 0 ≤ (m ^ 2 + 2 * m * |X|) / c := by positivity
  have hKpos : 0 < K := by rw [hK]; linarith [abs_nonneg σs]
  rw [Metric.tendsto_nhds]
  intro ε' hε'
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = (preshockCoeff ψ y₁ * σs ^ 2 - e * m ^ 2) / 2 := ⟨_, rfl⟩
  rw [← hκdef] at hκpos
  obtain ⟨η, hη⟩ : ∃ η, η = κ * ε' ^ 2 / (8 * (K ^ 4 + 1)) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  have hηK : η * K ^ 4 ≤ κ * ε' ^ 2 / 8 := by
    have e1 : η * (K ^ 4 + 1) = κ * ε' ^ 2 / 8 := by
      rw [hη]
      field_simp
    nlinarith
  obtain ⟨δ, hδ, hT⟩ := h.taylor hηpos
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = m / 2 * K ^ 2 + |X| * K := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  obtain ⟨ρ₂, hρ₂⟩ : ∃ ρ₂, ρ₂ = κ * ε' ^ 2 / (8 * (A₁ + 1)) := ⟨_, rfl⟩
  have hρ₂pos : 0 < ρ₂ := by rw [hρ₂]; positivity
  have hρA : ρ₂ * A₁ ≤ κ * ε' ^ 2 / 8 := by
    rw [hρ₂, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ κ * ε' ^ 2 := by positivity
    nlinarith
  -- eventually conditions
  have hcont : Tendsto (fun θ : ℝ => 1 / (1 / m + θ)) (𝓝 0) (𝓝 m) := by
    have h1 : ContinuousAt (fun θ : ℝ => 1 / (1 / m + θ)) 0 := by
      apply ContinuousAt.div continuousAt_const (continuousAt_const.add continuousAt_id)
      simp [hm.ne']
    have h2 : 1 / (1 / m + 0) = m := by simp
    have := h1.tendsto
    rwa [h2] at this
  have hev1 := eventually_abs_lt_of_le_nhds hl (ρ := min (1 / (2 * m)) (min 1 ((δ / K) ^ 2)))
    (by positivity)
  have hev2 : ∀ᶠ θ in l, |1 / (1 / m + θ) - m| < ρ₂ := by
    have := (hcont.mono_left hl).eventually (Metric.ball_mem_nhds m hρ₂pos)
    filter_upwards [this] with θ hθ
    rwa [Real.dist_eq] at hθ
  filter_upwards [hsign, hev1, hev2] with θ ⟨hθ0, hθe⟩ hθ1 hθ2
  have habs : 0 < |θ| := abs_pos.mpr hθ0
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt |θ| := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr habs
  have hr2 : r ^ 2 = |θ| := by rw [hr]; exact Real.sq_sqrt habs.le
  rw [← hr]
  have hθa : |θ| < 1 / (2 * m) := lt_of_lt_of_le hθ1 (min_le_left _ _)
  have hθb : |θ| < 1 := lt_of_lt_of_le hθ1 ((min_le_right _ _).trans (min_le_left _ _))
  have hθc : |θ| < (δ / K) ^ 2 :=
    lt_of_lt_of_le hθ1 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨htpos, ht_hi, hinvt⟩ := time_facts hm hθa
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / m + θ := ⟨_, rfl⟩
  rw [← ht] at hθ2 htpos ht_hi hinvt ⊢
  have hr1 : r ≤ 1 := by
    rw [hr]
    calc Real.sqrt |θ| ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hθb.le
      _ = 1 := Real.sqrt_one
  have hrδ : r * K ≤ δ := by
    have : r < δ / K := by
      rw [hr]
      calc Real.sqrt |θ| < Real.sqrt ((δ / K) ^ 2) := Real.sqrt_lt_sqrt habs.le hθc
        _ = δ / K := Real.sqrt_sq (by positivity)
    rw [lt_div_iff₀ hKpos] at this
    exact this.le
  have hθer : t - 1 / m = e * r ^ 2 := by
    rw [ht, hr2]
    linarith
  -- the selected foot
  obtain ⟨y, hy⟩ : ∃ y, y = Y t (preshockPath ψ y₁ t + r ^ 3 * X) := ⟨_, rfl⟩
  rw [← hy]
  have hmin : ∀ z, ψ y + (preshockPath ψ y₁ t + r ^ 3 * X - y) ^ 2 / (2 * t) ≤
      ψ z + (preshockPath ψ y₁ t + r ^ 3 * X - z) ^ 2 / (2 * t) := by
    rw [hy]
    exact fun z => hY t htpos _ z
  have hV := fun τ => h.scaled_min htpos hrpos hθer hmin τ
  have hyS := h.abs_foot_sub_le hB htpos ht_hi hrpos hr1 hmin
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (y - y₁) / r := ⟨_, rfl⟩
  rw [← hσ] at hV ⊢
  have hrσ : r * σ = y - y₁ := by
    rw [hσ]
    field_simp
  have hQσ : c * (r * σ) ^ 4 ≤ quarticGap ψ m y₁ (r * σ) := by
    rw [hrσ]
    exact hQc _ (by linarith)
  have hσK : |σ| ≤ K := by
    have := h.abs_scaled_foot_le hc htpos hinvt hrpos he hQσ (hV 0)
    rw [hK]
    linarith [abs_nonneg σs]
  have hσsK : |σs| ≤ K := by
    rw [hK]
    linarith
  have hclose : ∀ τ, |τ| ≤ K →
      |scaledFunctional ψ m y₁ r t e X τ - limitFunctional m (preshockCoeff ψ y₁) e X τ| ≤
        κ * ε' ^ 2 / 4 := by
    intro τ hτ
    have hrτ : |r * τ| ≤ δ := by
      rw [abs_mul, abs_of_pos hrpos]
      calc r * |τ| ≤ r * K := mul_le_mul_of_nonneg_left hτ hrpos.le
        _ ≤ δ := hrδ
    have h1 := h.abs_scaledFunctional_sub_le (X := X) (e := e) (fun s hs => (hT s hs).2.2)
      hrpos htpos he hrτ
    have h2 := quartic_poly_le (X := X) hηpos.le hm.le (abs_nonneg (1 / t - m)) hτ
    have h3 : |1 / t - m| * A₁ ≤ ρ₂ * A₁ := mul_le_mul_of_nonneg_right hθ2.le hA₁0
    rw [← hA₁] at h2
    linarith
  have hgrow : κ * (σ - σs) ^ 2 ≤ limitFunctional m (preshockCoeff ψ y₁) e X σ -
      limitFunctional m (preshockCoeff ψ y₁) e X σs := by
    rw [hκdef]
    exact limitFunctional_growth hb hσs σ
  have key := sq_sub_le_of_close hgrow (hV σs) (hclose σ hσK) (hclose σs hσsK)
  have hsq' : (σ - σs) ^ 2 < ε' ^ 2 := by
    have h1 : (σ - σs) ^ 2 ≤ ε' ^ 2 / 2 := by
      have : κ * (σ - σs) ^ 2 ≤ κ * (ε' ^ 2 / 2) := by linarith
      exact le_of_mul_le_mul_left this hκpos
    have : 0 < ε' ^ 2 := by positivity
    linarith
  rw [Real.dist_eq]
  exact abs_lt_of_sq_lt_sq hsq' hε'.le

/-- **Convergence of the rescaled velocity**, on either side of the breaking time.  Under the
hypotheses of `tendsto_scaled_foot`,
`|θ|^(-1/2) (u(x₁(t) + |θ|^(3/2) X, t) - u₀(y₁)) → -m σ*`. -/
theorem tendsto_scaled_velocity (h : PreshockSetting ψ m y₁) {Y : ℝ → ℝ → ℝ}
    (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) {l : Filter ℝ} {e X σs : ℝ}
    (he : |e| = 1) (hl : l ≤ 𝓝 0) (hsign : ∀ᶠ θ in l, θ ≠ 0 ∧ θ = e * |θ|)
    (hσs : preshockCoeff ψ y₁ * σs ^ 3 - e * m ^ 2 * σs = m * X)
    (hκ : 0 < preshockCoeff ψ y₁ * σs ^ 2 - e * m ^ 2) :
    Tendsto (fun θ => |θ| ^ (-(1 / 2 : ℝ)) *
        (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))
          (preshockPath ψ y₁ (1 / m + θ) + |θ| ^ (3 / 2 : ℝ) * X) - deriv ψ y₁))
      l (𝓝 (-m * σs)) := by
  have hm := h.m_pos
  have hσ := h.tendsto_scaled_foot hY he hl hsign hσs hκ
  have hsq : Tendsto (fun θ : ℝ => Real.sqrt |θ|) l (𝓝 0) := by
    have : Tendsto (fun θ : ℝ => Real.sqrt |θ|) (𝓝 0) (𝓝 0) :=
      (Real.continuous_sqrt.comp continuous_abs).tendsto' 0 0 (by simp)
    exact this.mono_left hl
  have ht : Tendsto (fun θ : ℝ => 1 / m + θ) l (𝓝 (1 / m)) := by
    have : Tendsto (fun θ : ℝ => 1 / m + θ) (𝓝 0) (𝓝 (1 / m)) :=
      (continuous_const.add continuous_id).tendsto' 0 (1 / m) (by simp)
    exact this.mono_left hl
  have hlim0 : Tendsto (fun θ => (Real.sqrt |θ| ^ 2 * X - (Y (1 / m + θ)
      (preshockPath ψ y₁ (1 / m + θ) + Real.sqrt |θ| ^ 3 * X) - y₁) / Real.sqrt |θ|) /
        (1 / m + θ)) l (𝓝 (((0 : ℝ) ^ 2 * X - σs) / (1 / m))) :=
    (((hsq.pow 2).mul_const X).sub hσ).div ht (by positivity)
  have hval : ((0 : ℝ) ^ 2 * X - σs) / (1 / m) = -m * σs := by
    rw [show (0 : ℝ) ^ 2 * X - σs = -σs by ring, div_div_eq_mul_div, div_one]
    ring
  rw [hval] at hlim0
  refine hlim0.congr' ?_
  filter_upwards [hsign, eventually_abs_lt_of_le_nhds hl (ρ := 1 / m) (by positivity)]
    with θ ⟨hθ0, _⟩ hθm
  have habs : 0 < |θ| := abs_pos.mpr hθ0
  have hr : Real.sqrt |θ| ≠ 0 := (Real.sqrt_pos.mpr habs).ne'
  have htpos : 1 / m + θ ≠ 0 := by
    have := (abs_lt.mp hθm).1
    linarith
  rw [rpow_neg_half habs.le, rpow_three_halves habs.le, hopfLaxVelocity, preshockPath]
  generalize Y (1 / m + θ) (y₁ + (1 / m + θ) * deriv ψ y₁ + Real.sqrt |θ| ^ 3 * X) = yy
  generalize Real.sqrt |θ| = r at hr ⊢
  generalize 1 / m + θ = t at htpos ⊢
  field_simp
  ring


/-- **G1, before breaking.**  For every `X`,
`|θ|^(-1/2) (u(x₁(t) + |θ|^(3/2) X, t) - u₀(y₁)) → U₋(X)` as `θ → 0⁻`, where `t = 1/m + θ`,
`u(·, t)` is the Hopf–Lax velocity of an arbitrary selection, `x₁(t) = y₁ + t u₀(y₁)` and
`U₋ = -m σ₋` is the profile of the cubic normal form before breaking. -/
theorem tendsto_profile_before (h : PreshockSetting ψ m y₁) {Y : ℝ → ℝ → ℝ}
    (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) (X : ℝ) :
    Tendsto (fun θ => |θ| ^ (-(1 / 2 : ℝ)) *
        (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))
          (preshockPath ψ y₁ (1 / m + θ) + |θ| ^ (3 / 2 : ℝ) * X) - deriv ψ y₁))
      (𝓝[<] 0) (𝓝 (profileMinus m (preshockCoeff ψ y₁) X)) := by
  have hm := h.m_pos
  have hb := h.b_pos
  set b := preshockCoeff ψ y₁
  have hc := cubicMinus_sigmaMinus hm hb X
  unfold cubicMinus at hc
  refine h.tendsto_scaled_velocity hY (e := -1) (by norm_num) nhdsWithin_le_nhds ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < 0)
    exact ⟨hθ.ne, by rw [abs_of_neg hθ]; ring⟩
  · have hmb : m * (b / m) = b := by field_simp
    calc b * sigmaMinus m b X ^ 3 - -1 * m ^ 2 * sigmaMinus m b X
        = m * (b / m) * sigmaMinus m b X ^ 3 + m * (m * sigmaMinus m b X) := by rw [hmb]; ring
      _ = m * (b / m * sigmaMinus m b X ^ 3 + m * sigmaMinus m b X) := by ring
      _ = m * X := by rw [hc]
  · have : 0 ≤ b * sigmaMinus m b X ^ 2 := by positivity
    nlinarith

/-- **G1, after breaking.**  For every `X ≠ 0`,
`|θ|^(-1/2) (u(x₁(t) + |θ|^(3/2) X, t) - u₀(y₁)) → U₊(X)` as `θ → 0⁺`, where `U₊ = -m σ₊` is
the profile of the cubic normal form after breaking. -/
theorem tendsto_profile_after (h : PreshockSetting ψ m y₁) {Y : ℝ → ℝ → ℝ}
    (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) {X : ℝ} (hX : X ≠ 0) :
    Tendsto (fun θ => |θ| ^ (-(1 / 2 : ℝ)) *
        (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))
          (preshockPath ψ y₁ (1 / m + θ) + |θ| ^ (3 / 2 : ℝ) * X) - deriv ψ y₁))
      (𝓝[>] 0) (𝓝 (profilePlus m (preshockCoeff ψ y₁) X)) := by
  have hm := h.m_pos
  have hb := h.b_pos
  set b := preshockCoeff ψ y₁
  have hc := cubicPlus_sigmaPlus hm hb hX
  unfold cubicPlus at hc
  refine h.tendsto_scaled_velocity hY (e := 1) (by norm_num) nhdsWithin_le_nhds ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
    exact ⟨hθ.ne', by rw [abs_of_pos hθ]; ring⟩
  · have hmb : m * (b / m) = b := by field_simp
    calc b * sigmaPlus m b X ^ 3 - 1 * m ^ 2 * sigmaPlus m b X
        = m * (b / m) * sigmaPlus m b X ^ 3 - m * (m * sigmaPlus m b X) := by rw [hmb]; ring
      _ = m * (b / m * sigmaPlus m b X ^ 3 - m * sigmaPlus m b X) := by ring
      _ = m * X := by rw [hc]
  · have := sq_lt_sigmaPlus hm hb hX
    linarith

end PreshockSetting

end Intermittency.Similarity
