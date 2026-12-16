/-
Intermittency/Burgers/Similarity.lean

Similarity near the breaking time for a single nondegenerate preshock: convergence of the
rescaled velocity to the profiles `U₋` and `U₊`, collapse of the structure functions onto the
similarity functions `Φ_p^±`, and the flatness of the velocity increments in the joint limit.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Moments
public import Intermittency.Burgers.ShockFormation
public import Intermittency.Burgers.CubeRoot
public import Intermittency.Burgers.SimilarityCollapse
public import Intermittency.Burgers.SimilarityProperties

/-!
# Similarity near the breaking time

Let `ψ` be a `1`-periodic potential of class `C⁴` with initial velocity `u₀ = ψ'`, and suppose
that `-u₀'` attains its maximum `m > 0` only at the points `y₁ + ℤ`, with `u₀'''(y₁) > 0`
(`PreshockSetting ψ m y₁`, a single nondegenerate preshock in a period).  The breaking time is
`t* = 1/m`; we write `θ = t - t*`, `x₁(t) = y₁ + t u₀(y₁)` (`preshockPath`) and
`b = u₀'''(y₁)/6` (`preshockCoeff`).  The velocity is `u(x, t) = (x - y(x, t))/t` for an
arbitrary Hopf–Lax selection `y(·, t)` (`hopfLaxVelocity`).

* `PreshockSetting.similarity_before`: as `θ → 0⁻`, for every `X`,
  `|θ|^{-1/2} (u(x₁(t) + |θ|^{3/2} X, t) - u₀(y₁)) → U₋(X)`, and for `p > 3/2`, `ξ > 0`,
  `S_p(ξ |θ|^{3/2}, t) / (ξ |θ|^{3/2})^{1 + p/3} → Φ_p^-(ξ)`.
* `PreshockSetting.similarity_after`: the same as `θ → 0⁺`, with `U₊` (for `X ≠ 0`) and `Φ_p^+`.

The selection is arbitrary at every time: two Hopf–Lax selections at the same time differ only
on a countable set (`countable_setOf_selection_ne`), which does not change the spatial integrals.

The profiles are `U± = -m σ±` (`profileMinus`, `profilePlus`) and
`Φ_p^±(ξ) = ξ^{-1-p/3} ∫ |U±(X + ξ) - U±(X)|^p dX` (`collapseFn`); their properties are in
`SimilarityProperties` and their limits as `ξ → ∞` and `ξ → 0⁺` in `SimilarityLimits`.

The last section derives the flatness in the joint limit,
`ℓ S_4(ℓ, t) / S_2(ℓ, t)² → R^±(ξ) = Φ_4^±(ξ) / Φ_2^±(ξ)²`, with `R^±(ξ) → I_4 / I_2²` as
`ξ → ∞`, `R^+(ξ) → 1` and `R^-(ξ)/ξ → ∫ |U₋'|⁴ / (∫ |U₋'|²)²` as `ξ → 0⁺`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency.Similarity

namespace PreshockSetting

variable {ψ : ℝ → ℝ} {m y₁ : ℝ}

/-- **Similarity before breaking** (`θ → 0⁻`).  For a single nondegenerate preshock and every
family of Hopf–Lax selections, the rescaled velocity converges to `U₋` at every `X`, and for
`p > 3/2` and `ξ > 0` the compensated structure function at `ℓ = ξ |θ|^{3/2}` converges to
`Φ_p^-(ξ)`. -/
theorem similarity_before (h : PreshockSetting ψ m y₁) {Y : ℝ → ℝ → ℝ}
    (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) :
    (∀ X : ℝ, Tendsto (fun θ => |θ| ^ (-(1 / 2 : ℝ)) *
        (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))
          (preshockPath ψ y₁ (1 / m + θ) + |θ| ^ (3 / 2 : ℝ) * X) - deriv ψ y₁))
        (𝓝[<] 0) (𝓝 (profileMinus m (preshockCoeff ψ y₁) X))) ∧
    ∀ p ξ : ℝ, 3 / 2 < p → 0 < ξ →
      Tendsto (fun θ => structureFunction unitMeasure
          (increment (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ)))) p (ξ * |θ| ^ (3 / 2 : ℝ)) /
          (ξ * |θ| ^ (3 / 2 : ℝ)) ^ (1 + p / 3)) (𝓝[<] 0)
        (𝓝 (collapseFn (profileMinus m (preshockCoeff ψ y₁)) p ξ)) :=
  ⟨fun X => h.tendsto_profile_before hY X,
    fun _ _ hp hξ => h.tendsto_structureFunction_before hY hp hξ⟩

/-- **Similarity after breaking** (`θ → 0⁺`).  For a single nondegenerate preshock and every
family of Hopf–Lax selections, the rescaled velocity converges to `U₊` at every `X ≠ 0`, and
for `p > 3/2` and `ξ > 0` the compensated structure function at `ℓ = ξ |θ|^{3/2}` converges to
`Φ_p^+(ξ)`. -/
theorem similarity_after (h : PreshockSetting ψ m y₁) {Y : ℝ → ℝ → ℝ}
    (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) :
    (∀ X : ℝ, X ≠ 0 → Tendsto (fun θ => |θ| ^ (-(1 / 2 : ℝ)) *
        (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))
          (preshockPath ψ y₁ (1 / m + θ) + |θ| ^ (3 / 2 : ℝ) * X) - deriv ψ y₁))
        (𝓝[>] 0) (𝓝 (profilePlus m (preshockCoeff ψ y₁) X))) ∧
    ∀ p ξ : ℝ, 3 / 2 < p → 0 < ξ →
      Tendsto (fun θ => structureFunction unitMeasure
          (increment (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ)))) p (ξ * |θ| ^ (3 / 2 : ℝ)) /
          (ξ * |θ| ^ (3 / 2 : ℝ)) ^ (1 + p / 3)) (𝓝[>] 0)
        (𝓝 (collapseFn (profilePlus m (preshockCoeff ψ y₁)) p ξ)) :=
  ⟨fun _ hX => h.tendsto_profile_after hY hX,
    fun _ _ hp hξ => h.tendsto_structureFunction_after hY hp hξ⟩

end PreshockSetting

/-! ### Flatness in the joint limit -/

/-- From the collapse at orders `2` and `4` to the flatness: if
`S_p(ℓ) / ℓ^{1 + p/3} → Φ_p` for `p = 2, 4` along `l`, with `ℓ > 0` and `Φ_2 ≠ 0`, then
`ℓ S_4(ℓ) / S_2(ℓ)² → Φ_4 / Φ_2²`. -/
theorem tendsto_flatness_of {l : Filter ℝ} {ℓ S₂ S₄ : ℝ → ℝ} {Φ₂ Φ₄ : ℝ}
    (hℓ : ∀ᶠ θ in l, 0 < ℓ θ)
    (h₄ : Tendsto (fun θ => S₄ θ / ℓ θ ^ (1 + 4 / 3 : ℝ)) l (𝓝 Φ₄))
    (h₂ : Tendsto (fun θ => S₂ θ / ℓ θ ^ (1 + 2 / 3 : ℝ)) l (𝓝 Φ₂)) (hΦ : Φ₂ ≠ 0) :
    Tendsto (fun θ => ℓ θ * S₄ θ / S₂ θ ^ 2) l (𝓝 (Φ₄ / Φ₂ ^ 2)) := by
  refine (h₄.div (h₂.pow 2) (pow_ne_zero 2 hΦ)).congr' ?_
  filter_upwards [hℓ] with θ hθ
  simp only [Pi.div_apply]
  have k0 : ℓ θ ^ ((1 : ℝ) + (1 + 4 / 3)) = ℓ θ * ℓ θ ^ (1 + 4 / 3 : ℝ) := by
    rw [Real.rpow_add hθ, Real.rpow_one]
  have k1 : (ℓ θ ^ (1 + 2 / 3 : ℝ)) ^ 2 = ℓ θ * ℓ θ ^ (1 + 4 / 3 : ℝ) := by
    rw [← k0, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le]
    norm_num
  have hE : ℓ θ ^ (1 + 4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
  have hℓ0 : ℓ θ ≠ 0 := hθ.ne'
  rw [div_pow, k1]
  rcases eq_or_ne (S₂ θ) 0 with h0 | h0
  · simp [h0]
  · field_simp

namespace PreshockSetting

variable {ψ : ℝ → ℝ} {m y₁ : ℝ}

/-- **Flatness before breaking.**  For `ξ > 0` and `ℓ = ξ |θ|^{3/2}`,
`ℓ S_4(ℓ, t* + θ) / S_2(ℓ, t* + θ)² → Φ_4^-(ξ) / Φ_2^-(ξ)²` as `θ → 0⁻`. -/
theorem tendsto_flatness_before (h : PreshockSetting ψ m y₁) {Y : ℝ → ℝ → ℝ}
    (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun θ => ξ * |θ| ^ (3 / 2 : ℝ) *
        structureFunction unitMeasure (increment (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))))
          4 (ξ * |θ| ^ (3 / 2 : ℝ)) /
        structureFunction unitMeasure (increment (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))))
          2 (ξ * |θ| ^ (3 / 2 : ℝ)) ^ 2) (𝓝[<] 0)
      (𝓝 (collapseFn (profileMinus m (preshockCoeff ψ y₁)) 4 ξ /
        collapseFn (profileMinus m (preshockCoeff ψ y₁)) 2 ξ ^ 2)) := by
  refine tendsto_flatness_of ?_ (h.tendsto_structureFunction_before hY (by norm_num) hξ)
    (h.tendsto_structureFunction_before hY (by norm_num) hξ)
    (collapseFn_profileMinus_pos h.m_pos h.b_pos (by norm_num) hξ).ne'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : θ < 0 := hθ
  have : 0 < |θ| := abs_pos.mpr hθ'.ne
  positivity

/-- **Flatness after breaking.**  For `ξ > 0` and `ℓ = ξ |θ|^{3/2}`,
`ℓ S_4(ℓ, t* + θ) / S_2(ℓ, t* + θ)² → Φ_4^+(ξ) / Φ_2^+(ξ)²` as `θ → 0⁺`. -/
theorem tendsto_flatness_after (h : PreshockSetting ψ m y₁) {Y : ℝ → ℝ → ℝ}
    (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun θ => ξ * |θ| ^ (3 / 2 : ℝ) *
        structureFunction unitMeasure (increment (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))))
          4 (ξ * |θ| ^ (3 / 2 : ℝ)) /
        structureFunction unitMeasure (increment (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))))
          2 (ξ * |θ| ^ (3 / 2 : ℝ)) ^ 2) (𝓝[>] 0)
      (𝓝 (collapseFn (profilePlus m (preshockCoeff ψ y₁)) 4 ξ /
        collapseFn (profilePlus m (preshockCoeff ψ y₁)) 2 ξ ^ 2)) := by
  refine tendsto_flatness_of ?_ (h.tendsto_structureFunction_after hY (by norm_num) hξ)
    (h.tendsto_structureFunction_after hY (by norm_num) hξ)
    (collapseFn_profilePlus_pos h.m_pos h.b_pos (by norm_num) hξ).ne'
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : 0 < θ := hθ
  have : 0 < |θ| := abs_pos.mpr hθ'.ne'
  positivity

end PreshockSetting

variable {m b : ℝ}

/-- The ratio of two limits of the form `c^4 A₄` and `(c^2 A₂)²`. -/
theorem tendsto_ratio_of_tendsto {l : Filter ℝ} {F₂ F₄ : ℝ → ℝ} {c A₂ A₄ : ℝ} (hc : 0 < c)
    (hA : 0 < A₂) (h₄ : Tendsto F₄ l (𝓝 (c ^ (4 : ℝ) * A₄)))
    (h₂ : Tendsto F₂ l (𝓝 (c ^ (2 : ℝ) * A₂))) :
    Tendsto (fun ξ => F₄ ξ / F₂ ξ ^ 2) l (𝓝 (A₄ / A₂ ^ 2)) := by
  have hne : (c ^ (2 : ℝ) * A₂) ^ 2 ≠ 0 := by positivity
  have h := h₄.div (h₂.pow 2) hne
  have e : c ^ (4 : ℝ) * A₄ / (c ^ (2 : ℝ) * A₂) ^ 2 = A₄ / A₂ ^ 2 := by
    rw [Real.rpow_ofNat, Real.rpow_ofNat, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e] at h
  exact h

/-- **Flatness ratio before breaking at large separations.**
`R^-(ξ) = Φ_4^-(ξ) / Φ_2^-(ξ)² → I_4 / I_2²` as `ξ → ∞`. -/
theorem tendsto_flatnessRatio_profileMinus_atTop (hm : 0 < m) (hb : 0 < b) :
    Tendsto (fun ξ => collapseFn (profileMinus m b) 4 ξ / collapseFn (profileMinus m b) 2 ξ ^ 2)
      atTop (𝓝 ((∫ X, |cbrt (X + 1) - cbrt X| ^ (4 : ℝ)) /
        (∫ X, |cbrt (X + 1) - cbrt X| ^ (2 : ℝ)) ^ 2)) :=
  tendsto_ratio_of_tendsto (by positivity) (integral_cbrt_increment_pos (by norm_num))
    (tendsto_collapseFn_profileMinus_atTop hm hb (by norm_num))
    (tendsto_collapseFn_profileMinus_atTop hm hb (by norm_num))

/-- **Flatness ratio after breaking at large separations.**
`R^+(ξ) = Φ_4^+(ξ) / Φ_2^+(ξ)² → I_4 / I_2²` as `ξ → ∞`. -/
theorem tendsto_flatnessRatio_profilePlus_atTop (hm : 0 < m) (hb : 0 < b) :
    Tendsto (fun ξ => collapseFn (profilePlus m b) 4 ξ / collapseFn (profilePlus m b) 2 ξ ^ 2)
      atTop (𝓝 ((∫ X, |cbrt (X + 1) - cbrt X| ^ (4 : ℝ)) /
        (∫ X, |cbrt (X + 1) - cbrt X| ^ (2 : ℝ)) ^ 2)) :=
  tendsto_ratio_of_tendsto (by positivity) (integral_cbrt_increment_pos (by norm_num))
    (tendsto_collapseFn_profilePlus_atTop hm hb (by norm_num))
    (tendsto_collapseFn_profilePlus_atTop hm hb (by norm_num))

/-- **Flatness ratio after breaking at small separations.**
`R^+(ξ) = Φ_4^+(ξ) / Φ_2^+(ξ)² → 1` as `ξ → 0⁺`: the jump of `U₊` dominates. -/
theorem tendsto_flatnessRatio_profilePlus_zero (hm : 0 < m) (hb : 0 < b) :
    Tendsto (fun ξ => collapseFn (profilePlus m b) 4 ξ / collapseFn (profilePlus m b) 2 ξ ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
  have h4 := tendsto_collapseFn_profilePlus_zero hm hb (p := 4) (by norm_num)
  have h2 := tendsto_collapseFn_profilePlus_zero hm hb (p := 2) (by norm_num)
  have hJ : 0 < 2 * m ^ 2 / Real.sqrt b := by positivity
  have hne : ((2 * m ^ 2 / Real.sqrt b) ^ (2 : ℝ)) ^ 2 ≠ 0 := by positivity
  have h := h4.div (h2.pow 2) hne
  have e : (2 * m ^ 2 / Real.sqrt b) ^ (4 : ℝ) / ((2 * m ^ 2 / Real.sqrt b) ^ (2 : ℝ)) ^ 2 =
      1 := by
    rw [Real.rpow_ofNat, Real.rpow_ofNat, div_eq_one_iff_eq (by positivity)]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have hξ' : 0 < ξ := hξ
  have k : (ξ ^ (-(2 / 3) : ℝ)) ^ 2 = ξ ^ (-(4 / 3) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ'.le]
    norm_num
  simp only [Pi.div_apply]
  rw [div_pow, k, div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hξ' _).ne']

/-- **Flatness ratio before breaking at small separations.**
`R^-(ξ) / ξ → ∫ |U₋'|⁴ / (∫ |U₋'|²)²` as `ξ → 0⁺`: the profile before breaking is smooth. -/
theorem tendsto_flatnessRatio_profileMinus_zero (hm : 0 < m) (hb : 0 < b) :
    Tendsto (fun ξ => collapseFn (profileMinus m b) 4 ξ /
        collapseFn (profileMinus m b) 2 ξ ^ 2 / ξ)
      (𝓝[>] 0) (𝓝 ((∫ X, |deriv (profileMinus m b) X| ^ (4 : ℝ)) /
        (∫ X, |deriv (profileMinus m b) X| ^ (2 : ℝ)) ^ 2)) := by
  have h4 := tendsto_collapseFn_profileMinus_zero hm hb (p := 4) (by norm_num)
  have h2 := tendsto_collapseFn_profileMinus_zero hm hb (p := 2) (by norm_num)
  have hJ := integral_deriv_profileMinus_pos hm hb (p := 2) (by norm_num)
  refine (h4.div (h2.pow 2) (pow_ne_zero 2 hJ.ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have hξ' : 0 < ξ := hξ
  have k1 : (ξ ^ (2 * 2 / 3 - 1 : ℝ)) ^ 2 = ξ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ'.le]
    norm_num
  have k2 : ξ ^ (2 * 4 / 3 - 1 : ℝ) = ξ ^ (2 / 3 : ℝ) * ξ := by
    rw [← Real.rpow_add_one hξ'.ne']
    norm_num
  have hE : ξ ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hξ' _).ne'
  have hξ0 : ξ ≠ 0 := hξ'.ne'
  simp only [Pi.div_apply]
  rw [div_pow, k1, k2]
  rcases eq_or_ne (collapseFn (profileMinus m b) 2 ξ) 0 with h0 | h0
  · simp [h0]
  · field_simp

end Intermittency.Similarity
