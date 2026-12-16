/-
Intermittency/Burgers/SimilarityLimits.lean

Limits of the collapse functions of the two similarity profiles at large and at small
separations.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.SimilarityProfiles

/-!
# Limits of the collapse functions

Let `U₋ = profileMinus m b` and `U₊ = profilePlus m b` be the two similarity profiles and
`Φ_p^± = collapseFn U_± p`.  For `p > 3/2` this file proves

* `Φ_p^±(ξ) → a^p I_p` as `ξ → ∞`, with `a = (m⁴ / b)^(1/3)` and
  `I_p = ∫ |∛(X + 1) - ∛X|^p dX`, the constant of the preshock spectrum;
* `Φ_p^-(ξ) / ξ^(2p/3 - 1) → ∫ |U₋'|^p` as `ξ → 0⁺`, since `U₋` is smooth;
* `Φ_p^+(ξ) / ξ^(-p/3) → (2 m² / √b)^p` as `ξ → 0⁺`, the contribution of the jump
  `U₊(0⁻) - U₊(0⁺) = 2 m² / √b` of the profile after breaking.

The large-separation limit uses the rescaling `X = ξ Z`, under which the profiles become the
roots of `(b/m) τ³ ± m μ² τ = Z` with `μ = ξ^(-1/3) → 0`, and dominated convergence with the
integrable majorant `(1 + |Z|)^(-2p/3)`.

## Main statements

* `tendsto_collapseFn_profileMinus_atTop`, `tendsto_collapseFn_profilePlus_atTop`;
* `tendsto_collapseFn_profileMinus_zero`;
* `tendsto_collapseFn_profilePlus_zero`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency.Similarity

variable {m b : ℝ}

/-! ### Elementary estimates -/

/-- A cubed bound `d³ (1 + |X|)² ≤ C` gives the power bound
`d^p ≤ C^(p/3) (1 + |X|)^(-2p/3)`. -/
theorem rpow_le_of_cube_mul_sq_le {d C X p : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p)
    (h : d ^ 3 * (1 + |X|) ^ 2 ≤ C) :
    d ^ p ≤ C ^ (p / 3) * (1 + |X|) ^ (-(2 * p / 3)) := by
  have h1 : 0 < 1 + |X| := by positivity
  have hC : 0 ≤ C := le_trans (by positivity) h
  have h2 : d ^ 3 ≤ C * ((1 + |X|) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h
  have e1 : d ^ p = (d ^ 3) ^ (p / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
    congr 1
    push_cast
    ring
  have e2 : (C * ((1 + |X|) ^ 2)⁻¹) ^ (p / 3) =
      C ^ (p / 3) * (1 + |X|) ^ (-(2 * p / 3)) := by
    rw [Real.mul_rpow hC (by positivity), Real.inv_rpow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul h1.le, ← Real.rpow_neg h1.le]
    congr 2
    push_cast
    ring
  rw [e1, ← e2]
  exact Real.rpow_le_rpow (by positivity) h2 (by positivity)

/-- Variant of `rpow_le_of_cube_mul_sq_le` with a bound `K ξ³`. -/
theorem rpow_le_of_cube_mul_sq_le' {d K ξ X p : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hξ : 0 ≤ ξ) (h : d ^ 3 * (1 + |X|) ^ 2 ≤ K * ξ ^ 3) :
    d ^ p ≤ K ^ (p / 3) * ξ ^ p * (1 + |X|) ^ (-(2 * p / 3)) := by
  have h1 := rpow_le_of_cube_mul_sq_le hd hp h
  have e : (K * ξ ^ 3) ^ (p / 3) = K ^ (p / 3) * ξ ^ p := by
    rw [Real.mul_rpow hK (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hξ]
    congr 2
    push_cast
    ring
  rwa [e] at h1

/-- The majorant `(1 + |X|)^(-r)` is integrable on the line for `r > 1`. -/
theorem integrable_one_add_abs_rpow {r : ℝ} (hr : 1 < r) :
    Integrable (fun X : ℝ => (1 + |X|) ^ (-r)) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h

theorem ae_ne_real (a : ℝ) : ∀ᵐ Z ∂(volume : Measure ℝ), Z ≠ a := by
  rw [ae_iff]
  simp [measure_singleton]

/-! ### Increments of the roots -/

/-- The constant in the increment bounds of the two roots. -/
noncomputable def incrementConst (m b : ℝ) : ℝ :=
  4 * ((2 + 4 * (b / m + m) ^ 2) / cubicGrowth m b ^ 3 + 2 / cubicGrowth m b)

theorem incrementConst_nonneg (hm : 0 < m) (hb : 0 < b) : 0 ≤ incrementConst m b := by
  have := cubicGrowth_pos hm hb
  unfold incrementConst
  positivity

/-- Increment bounds from the growth of a cubic. -/
theorem increment_le_of_growth (hm : 0 < m) (hb : 0 < b) {σ₁ σ₂ X ξ : ℝ} (hξ : 0 < ξ)
    (h12 : σ₁ ≤ σ₂) (hg : cubicGrowth m b * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤ ξ)
    (hX : |X| ≤ (b / m + m) * (1 + σ₁ ^ 2) * (1 + |σ₁|)) :
    (σ₂ - σ₁) ^ 3 * (1 + |X|) ^ 2 ≤ incrementConst m b / 4 * ξ ^ 3 ∧
      (σ₂ - σ₁) ^ 3 ≤ incrementConst m b / 4 * ξ := by
  have hc := cubicGrowth_pos hm hb
  have hg0 : cubicGrowth m b * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤ ξ - 0 := by
    rw [sub_zero]
    exact hg
  have h1 := cube_mul_sq_le_of_growth hc h12 hg0 (Or.inl rfl) hX
  have h2 := cube_le_of_growth hc h12 hg0
  rw [sub_zero] at h1 h2
  have hK1 : 0 ≤ (2 + 4 * (b / m + m) ^ 2) / cubicGrowth m b ^ 3 := by positivity
  have hK2 : 0 ≤ 2 / cubicGrowth m b := by positivity
  have hK : incrementConst m b / 4 =
      (2 + 4 * (b / m + m) ^ 2) / cubicGrowth m b ^ 3 + 2 / cubicGrowth m b := by
    unfold incrementConst
    ring
  rw [hK]
  constructor
  · calc _ ≤ (2 + 4 * (b / m + m) ^ 2) / cubicGrowth m b ^ 3 * ξ ^ 3 := h1
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
  · calc _ ≤ 2 * ξ / cubicGrowth m b := h2
      _ = 2 / cubicGrowth m b * ξ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hξ.le
        linarith

/-- Increment bounds for the root before breaking. -/
theorem sigmaMinus_increment_le (hm : 0 < m) (hb : 0 < b) (X : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    (sigmaMinus m b (X + ξ) - sigmaMinus m b X) ^ 3 * (1 + |X|) ^ 2 ≤
        incrementConst m b * ξ ^ 3 ∧
      (sigmaMinus m b (X + ξ) - sigmaMinus m b X) ^ 3 ≤ incrementConst m b * ξ := by
  have h12 : sigmaMinus m b X ≤ sigmaMinus m b (X + ξ) :=
    (sigmaMinus_strictMono hm hb).monotone (by linarith)
  have hg := cubicMinus_growth hm hb h12
  rw [cubicMinus_sigmaMinus hm hb, cubicMinus_sigmaMinus hm hb, add_sub_cancel_left] at hg
  have hX : |X| ≤ (b / m + m) * (1 + sigmaMinus m b X ^ 2) * (1 + |sigmaMinus m b X|) := by
    have := abs_cubicMinus_le hm hb (sigmaMinus m b X)
    rwa [cubicMinus_sigmaMinus hm hb] at this
  obtain ⟨h1, h2⟩ := increment_le_of_growth hm hb hξ h12 hg hX
  have hK := incrementConst_nonneg hm hb
  have hd : 0 ≤ (sigmaMinus m b (X + ξ) - sigmaMinus m b X) ^ 3 :=
    pow_nonneg (sub_nonneg.mpr h12) 3
  have hξ3 : 0 < ξ ^ 3 := by positivity
  constructor
  · calc _ ≤ incrementConst m b / 4 * ξ ^ 3 := h1
      _ ≤ incrementConst m b * ξ ^ 3 := by nlinarith
  · calc _ ≤ incrementConst m b / 4 * ξ := h2
      _ ≤ incrementConst m b * ξ := by nlinarith

/-- Increment bounds for the root after breaking on its positive branch. -/
theorem sigmaPlus_increment_le_of_pos (hm : 0 < m) (hb : 0 < b) {X ξ : ℝ} (hX : 0 < X)
    (hξ : 0 < ξ) :
    (sigmaPlus m b (X + ξ) - sigmaPlus m b X) ^ 3 * (1 + |X|) ^ 2 ≤
        incrementConst m b / 4 * ξ ^ 3 ∧
      (sigmaPlus m b (X + ξ) - sigmaPlus m b X) ^ 3 ≤ incrementConst m b / 4 * ξ := by
  obtain ⟨h0, -⟩ := sigmaPlus_spec_of_pos (m := m) (b := b) hm hb hX
  have h12 : sigmaPlus m b X ≤ sigmaPlus m b (X + ξ) := sigmaPlus_monotone hm hb (by linarith)
  have hsq := (sq_lt_sigmaPlus (m := m) (b := b) hm hb hX.ne').le
  have hg := cubicPlus_growth hm hb h0 h12 hsq
  rw [cubicPlus_sigmaPlus hm hb (add_pos hX hξ).ne', cubicPlus_sigmaPlus hm hb hX.ne',
    add_sub_cancel_left] at hg
  have hX' : |X| ≤ (b / m + m) * (1 + sigmaPlus m b X ^ 2) * (1 + |sigmaPlus m b X|) := by
    have := abs_cubicPlus_le hm hb (sigmaPlus m b X)
    rwa [cubicPlus_sigmaPlus hm hb hX.ne'] at this
  exact increment_le_of_growth hm hb hξ h12 hg hX'

/-- Increment bounds for the root after breaking away from the jump. -/
theorem sigmaPlus_increment_le (hm : 0 < m) (hb : 0 < b) {X ξ : ℝ} (hξ : 0 < ξ)
    (hX : 0 < X ∨ X + ξ < 0) :
    (sigmaPlus m b (X + ξ) - sigmaPlus m b X) ^ 3 * (1 + |X|) ^ 2 ≤
        incrementConst m b * ξ ^ 3 ∧
      (sigmaPlus m b (X + ξ) - sigmaPlus m b X) ^ 3 ≤ incrementConst m b * ξ := by
  have hK := incrementConst_nonneg hm hb
  have hξ3 : 0 < ξ ^ 3 := by positivity
  rcases hX with hX | hX
  · obtain ⟨h1, h2⟩ := sigmaPlus_increment_le_of_pos hm hb hX hξ
    have h12 : sigmaPlus m b X ≤ sigmaPlus m b (X + ξ) :=
      sigmaPlus_monotone hm hb (by linarith)
    constructor
    · calc _ ≤ incrementConst m b / 4 * ξ ^ 3 := h1
        _ ≤ incrementConst m b * ξ ^ 3 := by nlinarith
    · calc _ ≤ incrementConst m b / 4 * ξ := h2
        _ ≤ incrementConst m b * ξ := by nlinarith
  · obtain ⟨X', hX'⟩ : ∃ X', X' = -X - ξ := ⟨_, rfl⟩
    have hX'pos : 0 < X' := by rw [hX']; linarith
    obtain ⟨h1, h2⟩ := sigmaPlus_increment_le_of_pos hm hb hX'pos hξ
    have e1 : sigmaPlus m b (X + ξ) - sigmaPlus m b X =
        sigmaPlus m b (X' + ξ) - sigmaPlus m b X' := by
      have a1 : X' + ξ = -X := by rw [hX']; ring
      have a2 : X' = -(X + ξ) := by rw [hX']; ring
      rw [a1, a2, sigmaPlus_neg, sigmaPlus_neg]
      ring
    rw [e1]
    have h12 : sigmaPlus m b X' ≤ sigmaPlus m b (X' + ξ) :=
      sigmaPlus_monotone hm hb (by linarith)
    have hd : 0 ≤ (sigmaPlus m b (X' + ξ) - sigmaPlus m b X') ^ 3 :=
      pow_nonneg (sub_nonneg.mpr h12) 3
    have habs : 1 + |X| ≤ (1 + |X'|) + ξ := by
      have a3 : X = -(X' + ξ) := by rw [hX']; ring
      have a4 := abs_add_le X' ξ
      rw [abs_of_pos hξ] at a4
      rw [a3, abs_neg]
      linarith
    have hsq : (1 + |X|) ^ 2 ≤ 2 * (1 + |X'|) ^ 2 + 2 * ξ ^ 2 := by
      have a5 : 0 ≤ 1 + |X| := by positivity
      have a6 := pow_le_pow_left₀ a5 habs 2
      nlinarith [sq_nonneg (1 + |X'| - ξ)]
    constructor
    · have a7 := mul_le_mul_of_nonneg_left hsq hd
      have a8 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * ξ ^ 2)
      calc _ ≤ (sigmaPlus m b (X' + ξ) - sigmaPlus m b X') ^ 3 *
            (2 * (1 + |X'|) ^ 2 + 2 * ξ ^ 2) := a7
        _ = 2 * ((sigmaPlus m b (X' + ξ) - sigmaPlus m b X') ^ 3 * (1 + |X'|) ^ 2) +
            2 * ξ ^ 2 * (sigmaPlus m b (X' + ξ) - sigmaPlus m b X') ^ 3 := by ring
        _ ≤ 2 * (incrementConst m b / 4 * ξ ^ 3) +
            2 * ξ ^ 2 * (incrementConst m b / 4 * ξ) := by linarith
        _ = incrementConst m b * ξ ^ 3 := by ring
    · calc _ ≤ incrementConst m b / 4 * ξ := h2
        _ ≤ incrementConst m b * ξ := by nlinarith

/-! ### The profile before breaking is differentiable -/

theorem continuous_sigmaMinus (hm : 0 < m) (hb : 0 < b) : Continuous (sigmaMinus m b) :=
  (sigmaMinus_strictMono hm hb).monotone.continuous_of_surjective fun σ =>
    ⟨cubicMinus m b σ, (sigmaMinus_eq_iff hm hb).mpr rfl⟩

theorem hasDerivAt_cubicMinus (m b σ : ℝ) :
    HasDerivAt (cubicMinus m b) (3 * (b / m) * σ ^ 2 + m) σ := by
  have h := ((hasDerivAt_pow 3 σ).const_mul (b / m)).add ((hasDerivAt_id' σ).const_mul m)
  rw [show (3 : ℕ) - 1 = 2 from rfl] at h
  refine h.congr_deriv ?_
  push_cast
  ring

theorem hasDerivAt_sigmaMinus (hm : 0 < m) (hb : 0 < b) (X : ℝ) :
    HasDerivAt (sigmaMinus m b) (3 * (b / m) * sigmaMinus m b X ^ 2 + m)⁻¹ X :=
  HasDerivAt.of_local_left_inverse (continuous_sigmaMinus hm hb).continuousAt
    (hasDerivAt_cubicMinus m b _) (by positivity)
    (Eventually.of_forall fun Y => cubicMinus_sigmaMinus hm hb Y)

/-- The profile before breaking is differentiable, with
`U₋'(X) = -m / (3 (b/m) σ₋(X)² + m)`. -/
theorem hasDerivAt_profileMinus (hm : 0 < m) (hb : 0 < b) (X : ℝ) :
    HasDerivAt (profileMinus m b) (-m * (3 * (b / m) * sigmaMinus m b X ^ 2 + m)⁻¹) X :=
  (hasDerivAt_sigmaMinus hm hb X).const_mul (-m)

/-! ### Small separations before breaking -/

theorem collapseFn_div_eq (U : ℝ → ℝ) {p ξ : ℝ} (hξ : 0 < ξ) :
    collapseFn U p ξ / ξ ^ (2 * p / 3 - 1) = ∫ X, |ξ⁻¹ * (U (X + ξ) - U X)| ^ p := by
  have e1 : ∀ X, |ξ⁻¹ * (U (X + ξ) - U X)| ^ p = ξ ^ (-p) * |U (X + ξ) - U X| ^ p := by
    intro X
    rw [abs_mul, abs_inv, abs_of_pos hξ, Real.mul_rpow (by positivity) (abs_nonneg _),
      Real.inv_rpow hξ.le, Real.rpow_neg hξ.le]
  simp_rw [e1]
  rw [integral_const_mul, collapseFn, mul_div_right_comm, ← Real.rpow_sub hξ]
  congr 2
  ring

/-- **Small separations before breaking.**  For `p > 3/2`,
`Φ_p^-(ξ) / ξ^(2p/3 - 1) → ∫ |U₋'|^p` as `ξ → 0⁺`: the profile before breaking is smooth and
the structure functions of order `p` are dominated by its gradient. -/
theorem tendsto_collapseFn_profileMinus_zero (hm : 0 < m) (hb : 0 < b) {p : ℝ}
    (hp : 3 / 2 < p) :
    Tendsto (fun ξ => collapseFn (profileMinus m b) p ξ / ξ ^ (2 * p / 3 - 1)) (𝓝[>] 0)
      (𝓝 (∫ X, |deriv (profileMinus m b) X| ^ p)) := by
  have hp0 : 0 ≤ p := by linarith
  have hUm : Measurable (profileMinus m b) :=
    (continuous_const.mul (continuous_sigmaMinus hm hb)).measurable
  have hK0 := incrementConst_nonneg hm hb
  have hlim : Tendsto (fun ξ => ∫ X, |ξ⁻¹ * (profileMinus m b (X + ξ) - profileMinus m b X)| ^ p)
      (𝓝[>] 0) (𝓝 (∫ X, |deriv (profileMinus m b) X| ^ p)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun X => m ^ p * (incrementConst m b ^ (p / 3) * (1 + |X|) ^ (-(2 * p / 3)))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun ξ => (by fun_prop :
        Measurable fun X => |ξ⁻¹ * (profileMinus m b (X + ξ) - profileMinus m b X)| ^ p)
          |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hξ' : 0 < ξ := hξ
      refine Eventually.of_forall fun X => ?_
      obtain ⟨h1, -⟩ := sigmaMinus_increment_le hm hb X hξ'
      have h12 : sigmaMinus m b X ≤ sigmaMinus m b (X + ξ) :=
        (sigmaMinus_strictMono hm hb).monotone (by linarith)
      have hΔ0 : 0 ≤ sigmaMinus m b (X + ξ) - sigmaMinus m b X := sub_nonneg.mpr h12
      have hd0 : 0 ≤ ξ⁻¹ * (sigmaMinus m b (X + ξ) - sigmaMinus m b X) :=
        mul_nonneg (inv_nonneg.mpr hξ'.le) hΔ0
      have e : ξ⁻¹ * (profileMinus m b (X + ξ) - profileMinus m b X) =
          -(m * (ξ⁻¹ * (sigmaMinus m b (X + ξ) - sigmaMinus m b X))) := by
        simp only [profileMinus]
        ring
      have h2 : (ξ⁻¹ * (sigmaMinus m b (X + ξ) - sigmaMinus m b X)) ^ 3 * (1 + |X|) ^ 2 ≤
          incrementConst m b := by
        have e2 : (ξ⁻¹ * (sigmaMinus m b (X + ξ) - sigmaMinus m b X)) ^ 3 * (1 + |X|) ^ 2 =
            (ξ ^ 3)⁻¹ * ((sigmaMinus m b (X + ξ) - sigmaMinus m b X) ^ 3 * (1 + |X|) ^ 2) := by
          rw [mul_pow, inv_pow]
          ring
        rw [e2, inv_mul_le_iff₀ (by positivity)]
        calc _ ≤ incrementConst m b * ξ ^ 3 := h1
          _ = ξ ^ 3 * incrementConst m b := mul_comm _ _
      rw [e, abs_neg, abs_of_nonneg (mul_nonneg hm.le hd0), Real.norm_eq_abs,
        abs_of_nonneg (by positivity), Real.mul_rpow hm.le hd0]
      exact mul_le_mul_of_nonneg_left (rpow_le_of_cube_mul_sq_le hd0 hp0 h2) (by positivity)
    · exact ((integrable_one_add_abs_rpow (by linarith)).const_mul _).const_mul _
    · refine Eventually.of_forall fun X => ?_
      have h := (hasDerivAt_profileMinus hm hb X).tendsto_slope_zero_right
      simp only [smul_eq_mul] at h
      rw [(hasDerivAt_profileMinus hm hb X).deriv]
      exact h.abs.rpow_const (Or.inr hp0)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact (collapseFn_div_eq _ hξ).symm

/-! ### Small separations after breaking -/

theorem sigmaZero_lt_sigmaPlus (hm : 0 < m) (hb : 0 < b) {ξ : ℝ} (hξ : 0 < ξ) :
    sigmaZero m b < sigmaPlus m b ξ ∧ sigmaPlus m b ξ - sigmaZero m b ≤ ξ / (2 * m) := by
  obtain ⟨h0, h1⟩ := sigmaPlus_spec_of_pos (m := m) (b := b) hm hb hξ
  have hsq := sq_lt_sigmaPlus (m := m) (b := b) hm hb hξ.ne'
  have hσ₀ := sigmaZero_pos hm hb
  have hb0 := b_mul_sigmaZero_sq (m := m) hb
  have e := cubicPlus_sub m b (sigmaZero m b) (sigmaPlus m b ξ)
  rw [h1, cubicPlus_sigmaZero hm hb, sub_zero] at e
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sigmaPlus m b ξ := ⟨_, rfl⟩
  obtain ⟨σ₀, hσ₀'⟩ : ∃ σ₀, σ₀ = sigmaZero m b := ⟨_, rfl⟩
  rw [← hσ, ← hσ₀'] at e ⊢
  rw [← hσ] at h0 hsq
  rw [← hσ₀'] at hσ₀ hb0
  have hlt : σ₀ < σ := by
    by_contra hcon
    push Not at hcon
    have : σ ^ 2 ≤ σ₀ ^ 2 := pow_le_pow_left₀ h0.le hcon 2
    nlinarith
  refine ⟨hlt, ?_⟩
  have k1 : b / m * σ₀ ^ 2 = m := by
    rw [div_mul_eq_mul_div, hb0, sq, mul_div_assoc, div_self hm.ne', mul_one]
  have k2 : 3 * σ₀ ^ 2 ≤ σ₀ ^ 2 + σ₀ * σ + σ ^ 2 := by nlinarith
  have k3 : 3 * m ≤ b / m * (σ₀ ^ 2 + σ₀ * σ + σ ^ 2) := by
    calc 3 * m = b / m * (3 * σ₀ ^ 2) := by linear_combination (-3) * k1
      _ ≤ _ := mul_le_mul_of_nonneg_left k2 (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have k4 : (σ - σ₀) * (2 * m) ≤ (σ - σ₀) * (b / m * (σ₀ ^ 2 + σ₀ * σ + σ ^ 2) - m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

theorem abs_sigmaPlus_le (hm : 0 < m) (hb : 0 < b) {ξ Y : ℝ} (hY : |Y| ≤ ξ) :
    |sigmaPlus m b Y| ≤ sigmaPlus m b ξ := by
  have h := abs_le.mp hY
  have h1 : sigmaPlus m b Y ≤ sigmaPlus m b ξ := sigmaPlus_monotone hm hb h.2
  have h2 : sigmaPlus m b (-ξ) ≤ sigmaPlus m b Y := sigmaPlus_monotone hm hb h.1
  rw [sigmaPlus_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem profilePlus_increment_eq (m b X ξ : ℝ) :
    |profilePlus m b (X + ξ) - profilePlus m b X| =
      |m * (sigmaPlus m b (X + ξ) - sigmaPlus m b X)| := by
  rw [← abs_neg]
  congr 1
  simp only [profilePlus]
  ring

theorem profilePlus_increment_le_of_mem (hm : 0 < m) (hb : 0 < b) {p ξ X : ℝ} (hp : 0 ≤ p)
    (hξ : 0 < ξ) (hX : X ∈ Icc (-ξ) 0) :
    |profilePlus m b (X + ξ) - profilePlus m b X| ^ p ≤ (2 * m * sigmaPlus m b ξ) ^ p := by
  have h1 : sigmaPlus m b X ≤ sigmaPlus m b (X + ξ) := sigmaPlus_monotone hm hb (by linarith)
  have a1 := abs_le.mp (abs_sigmaPlus_le (m := m) (b := b) hm hb
    (show |X + ξ| ≤ ξ by rw [abs_le]; constructor <;> linarith [hX.1, hX.2]))
  have a2 := abs_le.mp (abs_sigmaPlus_le (m := m) (b := b) hm hb
    (show |X| ≤ ξ by rw [abs_le]; constructor <;> linarith [hX.1, hX.2]))
  rw [profilePlus_increment_eq, abs_of_nonneg (mul_nonneg hm.le (sub_nonneg.mpr h1))]
  apply Real.rpow_le_rpow (mul_nonneg hm.le (sub_nonneg.mpr h1)) _ hp
  nlinarith

theorem le_profilePlus_increment_of_mem (hm : 0 < m) (hb : 0 < b) {p ξ X : ℝ} (hp : 0 ≤ p)
    (hX : X ∈ Ioo (-ξ) 0) :
    (2 * m * sigmaZero m b) ^ p ≤ |profilePlus m b (X + ξ) - profilePlus m b X| ^ p := by
  have h1 : sigmaPlus m b X ≤ sigmaPlus m b (X + ξ) :=
    sigmaPlus_monotone hm hb (by linarith [hX.2, hX.1])
  have a1 := (sigmaZero_lt_sigmaPlus (m := m) (b := b) hm hb
    (show 0 < X + ξ by linarith [hX.1])).1
  have a2 := (sigmaZero_lt_sigmaPlus (m := m) (b := b) hm hb (show 0 < -X by linarith [hX.2])).1
  rw [sigmaPlus_neg] at a2
  have hσ₀ := sigmaZero_pos hm hb
  rw [profilePlus_increment_eq, abs_of_nonneg (mul_nonneg hm.le (sub_nonneg.mpr h1))]
  apply Real.rpow_le_rpow (by positivity) _ hp
  nlinarith

theorem profilePlus_increment_le_of_not_mem (hm : 0 < m) (hb : 0 < b) {p ξ X : ℝ} (hp : 0 ≤ p)
    (hξ : 0 < ξ) (hX : X ∉ Icc (-ξ) 0) :
    |profilePlus m b (X + ξ) - profilePlus m b X| ^ p ≤
      m ^ p * (incrementConst m b ^ (p / 3) * ξ ^ p * (1 + |X|) ^ (-(2 * p / 3))) := by
  have hX' : 0 < X ∨ X + ξ < 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hX
    rcases hX with h | h
    · right; linarith
    · left; exact h
  have h1 : sigmaPlus m b X ≤ sigmaPlus m b (X + ξ) := sigmaPlus_monotone hm hb (by linarith)
  have hd0 : 0 ≤ sigmaPlus m b (X + ξ) - sigmaPlus m b X := sub_nonneg.mpr h1
  obtain ⟨k1, -⟩ := sigmaPlus_increment_le hm hb hξ hX'
  rw [profilePlus_increment_eq, abs_of_nonneg (mul_nonneg hm.le hd0), Real.mul_rpow hm.le hd0]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_of_cube_mul_sq_le' hd0 hp (incrementConst_nonneg hm hb) hξ.le k1) (by positivity)

theorem measurable_profilePlus (hm : 0 < m) (hb : 0 < b) : Measurable (profilePlus m b) :=
  measurable_const.mul (sigmaPlus_monotone hm hb).measurable

theorem integrable_profilePlus_increment (hm : 0 < m) (hb : 0 < b) {p ξ : ℝ} (hp : 3 / 2 < p)
    (hξ : 0 < ξ) :
    Integrable fun X => |profilePlus m b (X + ξ) - profilePlus m b X| ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hUm := measurable_profilePlus hm hb
  refine Integrable.mono' (g := fun X => m ^ p * (incrementConst m b ^ (p / 3) * ξ ^ p *
      (1 + |X|) ^ (-(2 * p / 3))) +
        (Icc (-ξ) 0).indicator (fun _ => (2 * m * sigmaPlus m b ξ) ^ p) X)
    ?_ ?_ ?_
  · refine Integrable.add ?_ ?_
    · exact ((integrable_one_add_abs_rpow (by linarith)).const_mul _).const_mul _
    · exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  · exact (by fun_prop : Measurable fun X => |profilePlus m b (X + ξ) - profilePlus m b X| ^ p)
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun X => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hσξ : 0 < sigmaPlus m b ξ := (sigmaPlus_spec_of_pos (m := m) (b := b) hm hb hξ).1
    by_cases hX : X ∈ Icc (-ξ) 0
    · rw [indicator_of_mem hX]
      have := profilePlus_increment_le_of_mem hm hb hp0 hξ hX
      have : 0 ≤ m ^ p * (incrementConst m b ^ (p / 3) * ξ ^ p * (1 + |X|) ^ (-(2 * p / 3))) := by
        have := incrementConst_nonneg hm hb
        positivity
      linarith
    · rw [indicator_of_notMem hX, add_zero]
      exact profilePlus_increment_le_of_not_mem hm hb hp0 hξ hX

theorem tendsto_sigmaPlus_zero (hm : 0 < m) (hb : 0 < b) :
    Tendsto (sigmaPlus m b) (𝓝[>] 0) (𝓝 (sigmaZero m b)) := by
  have hup : Tendsto (fun ξ : ℝ => sigmaZero m b + ξ / (2 * m)) (𝓝[>] 0) (𝓝 (sigmaZero m b)) := by
    have : Tendsto (fun ξ : ℝ => sigmaZero m b + ξ / (2 * m)) (𝓝 0)
        (𝓝 (sigmaZero m b + 0 / (2 * m))) :=
      ((continuous_const.add (continuous_id.div_const _)).tendsto 0)
    rw [zero_div, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact (sigmaZero_lt_sigmaPlus hm hb hξ).1.le
  · filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have := (sigmaZero_lt_sigmaPlus hm hb hξ).2
    linarith

/-- **Small separations after breaking.**  For `p > 3/2`,
`Φ_p^+(ξ) / ξ^(-p/3) → (2 m² / √b)^p` as `ξ → 0⁺`: the structure functions of the profile after
breaking are dominated by its jump `2 m² / √b` at `X = 0`. -/
theorem tendsto_collapseFn_profilePlus_zero (hm : 0 < m) (hb : 0 < b) {p : ℝ} (hp : 3 / 2 < p) :
    Tendsto (fun ξ => collapseFn (profilePlus m b) p ξ / ξ ^ (-(p / 3))) (𝓝[>] 0)
      (𝓝 ((2 * m ^ 2 / Real.sqrt b) ^ p)) := by
  have hp0 : 0 ≤ p := by linarith
  have hσ₀ := sigmaZero_pos hm hb
  have hK0 := incrementConst_nonneg hm hb
  -- the jump part
  have hJ : Tendsto (fun ξ => ξ⁻¹ *
      ∫ X in Icc (-ξ) 0, |profilePlus m b (X + ξ) - profilePlus m b X| ^ p) (𝓝[>] 0)
      (𝓝 ((2 * m * sigmaZero m b) ^ p)) := by
    have hup : Tendsto (fun ξ => (2 * m * sigmaPlus m b ξ) ^ p) (𝓝[>] 0)
        (𝓝 ((2 * m * sigmaZero m b) ^ p)) :=
      ((tendsto_const_nhds.mul (tendsto_sigmaPlus_zero hm hb))).rpow_const (Or.inr hp0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hξ' : 0 < ξ := hξ
      have hint := (integrable_profilePlus_increment hm hb hp hξ').integrableOn (s := Icc (-ξ) 0)
      have h1 : ∫ X in Ioo (-ξ) 0, (2 * m * sigmaZero m b) ^ p ≤
          ∫ X in Ioo (-ξ) 0, |profilePlus m b (X + ξ) - profilePlus m b X| ^ p :=
        setIntegral_mono_on (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (hint.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
          fun X hX => le_profilePlus_increment_of_mem hm hb hp0 hX
      have h2 : ∫ X in Ioo (-ξ) 0, |profilePlus m b (X + ξ) - profilePlus m b X| ^ p ≤
          ∫ X in Icc (-ξ) 0, |profilePlus m b (X + ξ) - profilePlus m b X| ^ p :=
        setIntegral_mono_set hint (Eventually.of_forall fun X => by positivity)
          (Eventually.of_forall fun X hX => Ioo_subset_Icc_self hX)
      rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul] at h1
      have e : max (0 - -ξ) 0 = ξ := by rw [zero_sub, neg_neg, max_eq_left hξ'.le]
      rw [e] at h1
      rw [le_inv_mul_iff₀ hξ']
      linarith
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hξ' : 0 < ξ := hξ
      have hint := (integrable_profilePlus_increment hm hb hp hξ').integrableOn (s := Icc (-ξ) 0)
      have h1 : ∫ X in Icc (-ξ) 0, |profilePlus m b (X + ξ) - profilePlus m b X| ^ p ≤
          ∫ X in Icc (-ξ) 0, (2 * m * sigmaPlus m b ξ) ^ p :=
        setIntegral_mono_on hint continuous_const.integrableOn_Icc measurableSet_Icc
          fun X hX => profilePlus_increment_le_of_mem hm hb hp0 hξ' hX
      rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul] at h1
      have e : max (0 - -ξ) 0 = ξ := by rw [zero_sub, neg_neg, max_eq_left hξ'.le]
      rw [e] at h1
      rw [inv_mul_le_iff₀ hξ']
      exact h1
  -- the remaining part
  obtain ⟨J, hJdef⟩ : ∃ J, J = ∫ X : ℝ, (1 + |X|) ^ (-(2 * p / 3)) := ⟨_, rfl⟩
  have hR : Tendsto (fun ξ => ξ⁻¹ *
      ∫ X in (Icc (-ξ) 0)ᶜ, |profilePlus m b (X + ξ) - profilePlus m b X| ^ p) (𝓝[>] 0)
      (𝓝 0) := by
    have hlim : Tendsto (fun ξ : ℝ => ξ ^ (p - 1) * (m ^ p * (incrementConst m b ^ (p / 3) * J)))
        (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun ξ : ℝ => ξ ^ (p - 1) * (m ^ p * (incrementConst m b ^ (p / 3) * J)))
          (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (p - 1) * (m ^ p * (incrementConst m b ^ (p / 3) * J)))) :=
        ((Real.continuousAt_rpow_const 0 (p - 1) (Or.inr (by linarith))).tendsto.mul_const
          (m ^ p * (incrementConst m b ^ (p / 3) * J))).mono_left nhdsWithin_le_nhds
      rwa [Real.zero_rpow (by linarith), zero_mul] at h
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hξ' : 0 < ξ := hξ
      exact mul_nonneg (inv_nonneg.mpr hξ'.le)
        (setIntegral_nonneg measurableSet_Icc.compl fun X _ => by positivity)
    · filter_upwards [self_mem_nhdsWithin] with ξ hξ
      have hξ' : 0 < ξ := hξ
      have hint := (integrable_profilePlus_increment hm hb hp hξ').integrableOn
        (s := (Icc (-ξ) 0)ᶜ)
      have hgi : Integrable fun X : ℝ => m ^ p * (incrementConst m b ^ (p / 3) * ξ ^ p *
          (1 + |X|) ^ (-(2 * p / 3))) :=
        ((integrable_one_add_abs_rpow (by linarith)).const_mul _).const_mul _
      have h1 := setIntegral_mono_on hint hgi.integrableOn measurableSet_Icc.compl
        fun X hX => profilePlus_increment_le_of_not_mem hm hb hp0 hξ' hX
      have h2 := setIntegral_le_integral (s := (Icc (-ξ) 0)ᶜ) hgi
        (Eventually.of_forall fun X => by positivity)
      have e1 : ∫ X : ℝ, m ^ p * (incrementConst m b ^ (p / 3) * ξ ^ p *
          (1 + |X|) ^ (-(2 * p / 3))) = ξ ^ p * (m ^ p * (incrementConst m b ^ (p / 3) * J)) := by
        rw [integral_const_mul, integral_const_mul, hJdef]
        ring
      rw [e1] at h2
      have e2 : ξ ^ (p - 1) = ξ⁻¹ * ξ ^ p := by
        rw [Real.rpow_sub_one hξ'.ne', div_eq_inv_mul]
      rw [e2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hξ'.le)
  have hsum := hJ.add hR
  rw [add_zero] at hsum
  have hval : (2 * m * sigmaZero m b) ^ p = (2 * m ^ 2 / Real.sqrt b) ^ p := by
    congr 1
    unfold sigmaZero
    ring
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have hξ' : 0 < ξ := hξ
  rw [← mul_add, integral_add_compl measurableSet_Icc
    (integrable_profilePlus_increment hm hb hp hξ'), collapseFn, mul_div_right_comm,
    ← Real.rpow_sub hξ', show (-1 - p / 3 - -(p / 3)) = (-1 : ℝ) by ring, Real.rpow_neg_one]

/-! ### Large separations -/

theorem collapseFn_eq_rescaled {σ : ℝ → ℝ} (hm : 0 < m) {p ξ : ℝ} (hξ : 0 < ξ) :
    collapseFn (fun X => -m * σ X) p ξ = m ^ p * ∫ Z, |ξ ^ (-(1 / 3 : ℝ)) *
      σ ((Z + 1) / (ξ ^ (-(1 / 3 : ℝ))) ^ 3) - ξ ^ (-(1 / 3 : ℝ)) *
        σ (Z / (ξ ^ (-(1 / 3 : ℝ))) ^ 3)| ^ p := by
  have hμ3 : (ξ ^ (-(1 / 3 : ℝ))) ^ 3 = ξ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
    norm_num [Real.rpow_neg_one]
  have hμp : (ξ ^ (-(1 / 3 : ℝ))) ^ p = ξ ^ (-1 - p / 3) * ξ := by
    rw [← Real.rpow_mul hξ.le, ← Real.rpow_add_one hξ.ne']
    congr 1
    ring
  simp_rw [hμ3, div_inv_eq_mul]
  have e1 : ∀ Z, |ξ ^ (-(1 / 3 : ℝ)) * σ ((Z + 1) * ξ) - ξ ^ (-(1 / 3 : ℝ)) * σ (Z * ξ)| ^ p =
      (ξ ^ (-(1 / 3 : ℝ))) ^ p * |σ (ξ * Z + ξ) - σ (ξ * Z)| ^ p := by
    intro Z
    have a1 : (Z + 1) * ξ = ξ * Z + ξ := by ring
    have a2 : Z * ξ = ξ * Z := mul_comm _ _
    rw [a1, a2, ← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      abs_of_pos (Real.rpow_pos_of_pos hξ _)]
  simp_rw [e1]
  rw [integral_const_mul, hμp]
  have e2 := Measure.integral_comp_mul_left (fun X => |-m * σ (X + ξ) - -m * σ X| ^ p) ξ
  rw [abs_inv, abs_of_pos hξ, smul_eq_mul] at e2
  have e3 : ∀ Z, |-m * σ (ξ * Z + ξ) - -m * σ (ξ * Z)| ^ p =
      m ^ p * |σ (ξ * Z + ξ) - σ (ξ * Z)| ^ p := by
    intro Z
    rw [show -m * σ (ξ * Z + ξ) - -m * σ (ξ * Z) = -(m * (σ (ξ * Z + ξ) - σ (ξ * Z))) by ring,
      abs_neg, abs_mul, abs_of_pos hm, Real.mul_rpow hm.le (abs_nonneg _)]
  simp_rw [e3] at e2
  rw [integral_const_mul] at e2
  have e4 : ∫ X, |-m * σ (X + ξ) - -m * σ X| ^ p =
      ξ * (m ^ p * ∫ Z, |σ (ξ * Z + ξ) - σ (ξ * Z)| ^ p) := by
    rw [e2, ← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul]
  simp only [collapseFn]
  rw [e4]
  ring

/-- **Large separations, general form.**  Let `σ` be monotone with `σ 0 = 0`, solving
`(b/m) σ³ + e m σ = X` for `X ≠ 0` with `|e| = 1`, and with increments bounded as in
`sigmaPlus_increment_le` away from `[-ξ, 0]`.  Then the collapse function of `U = -m σ`
converges to `a^p I_p` as `ξ → ∞`. -/
theorem tendsto_collapseFn_atTop_of_cubic {σ : ℝ → ℝ} {e p K : ℝ} (hm : 0 < m) (hb : 0 < b)
    (hp : 3 / 2 < p) (he : |e| = 1) (hmono : Monotone σ) (h0 : σ 0 = 0)
    (heq : ∀ X, X ≠ 0 → b / m * σ X ^ 3 + e * m * σ X = X) (hK : 0 ≤ K)
    (hdom : ∀ X ξ, 0 < ξ → (0 < X ∨ X + ξ < 0) →
      (σ (X + ξ) - σ X) ^ 3 * (1 + |X|) ^ 2 ≤ K * ξ ^ 3 ∧ (σ (X + ξ) - σ X) ^ 3 ≤ K * ξ) :
    Tendsto (collapseFn (fun X => -m * σ X) p) atTop
      (𝓝 (((m ^ 4 / b) ^ (1 / 3 : ℝ)) ^ p * ∫ X, |cbrt (X + 1) - cbrt X| ^ p)) := by
  have hp0 : 0 ≤ p := by linarith
  have hσm : Measurable σ := hmono.measurable
  -- the cubic bound
  have hcub : ∀ X, b / m * |σ X| ^ 3 ≤ |X| + m * |σ X| := by
    intro X
    rcases eq_or_ne X 0 with hX | hX
    · rw [hX, h0]
      simp
    · have h1 := heq X hX
      have h2 : b / m * |σ X| ^ 3 = |b / m * σ X ^ 3| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < b / m), pow_abs]
      have h3 : b / m * σ X ^ 3 = X - e * m * σ X := by linarith
      have h4 : |e * m * σ X| = m * |σ X| := by
        rw [abs_mul, abs_mul, he, abs_of_pos hm, one_mul]
      rw [h2, h3]
      calc |X - e * m * σ X| ≤ |X| + |e * m * σ X| := abs_sub _ _
        _ = |X| + m * |σ X| := by rw [h4]
  -- bounds for the rescaled root
  have hρbound : ∀ μ W, 0 < μ → μ ≤ 1 → |μ * σ (W / μ ^ 3)| ≤ 1 + m / b * (|W| + m) := by
    intro μ W hμ hμ1
    apply abs_le_of_cube_le hm hb (abs_nonneg W)
    have h1 := hcub (W / μ ^ 3)
    have hμ3 : 0 < μ ^ 3 := by positivity
    have e1 : |W / μ ^ 3| = |W| / μ ^ 3 := by rw [abs_div, abs_of_pos hμ3]
    rw [e1] at h1
    obtain ⟨s, hs⟩ : ∃ s, s = σ (W / μ ^ 3) := ⟨_, rfl⟩
    rw [← hs] at h1 ⊢
    rw [abs_mul, abs_of_pos hμ]
    have h2 : μ ^ 3 * (b / m * |s| ^ 3) ≤ μ ^ 3 * (|W| / μ ^ 3 + m * |s|) :=
      mul_le_mul_of_nonneg_left h1 hμ3.le
    have h3 : μ ^ 3 * (|W| / μ ^ 3 + m * |s|) = |W| + m * (μ ^ 3 * |s|) := by
      field_simp
    have h4 : μ ^ 3 * |s| ≤ μ * |s| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg s)
      calc μ ^ 3 ≤ μ ^ 1 := pow_le_pow_of_le_one hμ.le hμ1 (by norm_num)
        _ = μ := pow_one μ
    have h5 : b / m * (μ * |s|) ^ 3 = μ ^ 3 * (b / m * |s| ^ 3) := by ring
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left h4 hm.le
    linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + m / b * (1 + m) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  -- domination of the rescaled increments
  have hdomρ : ∀ μ Z, 0 < μ → μ ≤ 1 →
      0 ≤ μ * σ ((Z + 1) / μ ^ 3) - μ * σ (Z / μ ^ 3) ∧
      (μ * σ ((Z + 1) / μ ^ 3) - μ * σ (Z / μ ^ 3)) ^ 3 * (1 + |Z|) ^ 2 ≤
        4 * K + 32 * R ^ 3 := by
    intro μ Z hμ hμ1
    have hμ3 : 0 < μ ^ 3 := by positivity
    have hmono' : σ (Z / μ ^ 3) ≤ σ ((Z + 1) / μ ^ 3) :=
      hmono (div_le_div_of_nonneg_right (by linarith) hμ3.le)
    have hd0 : 0 ≤ μ * σ ((Z + 1) / μ ^ 3) - μ * σ (Z / μ ^ 3) := by
      rw [← mul_sub]
      exact mul_nonneg hμ.le (sub_nonneg.mpr hmono')
    refine ⟨hd0, ?_⟩
    by_cases hgood : 0 < Z ∨ Z + 1 < 0
    · have hX : 0 < Z / μ ^ 3 ∨ Z / μ ^ 3 + 1 / μ ^ 3 < 0 := by
        rcases hgood with h | h
        · left
          positivity
        · right
          rw [← add_div]
          exact div_neg_of_neg_of_pos h hμ3
      obtain ⟨k1, k2⟩ := hdom (Z / μ ^ 3) (1 / μ ^ 3) (by positivity) hX
      have e1 : Z / μ ^ 3 + 1 / μ ^ 3 = (Z + 1) / μ ^ 3 := by rw [add_div]
      rw [e1] at k1 k2
      obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = σ ((Z + 1) / μ ^ 3) - σ (Z / μ ^ 3) := ⟨_, rfl⟩
      rw [← hΔ] at k1 k2
      have hd : μ * σ ((Z + 1) / μ ^ 3) - μ * σ (Z / μ ^ 3) = μ * Δ := by
        rw [hΔ]
        ring
      rw [hd] at hd0 ⊢
      have hd3 : 0 ≤ (μ * Δ) ^ 3 := pow_nonneg hd0 3
      have k3 : (μ * Δ) ^ 3 ≤ K := by
        have := mul_le_mul_of_nonneg_left k2 hμ3.le
        calc (μ * Δ) ^ 3 = μ ^ 3 * Δ ^ 3 := by ring
          _ ≤ μ ^ 3 * (K * (1 / μ ^ 3)) := this
          _ = K := by
            rw [mul_comm K, ← mul_assoc, mul_one_div_cancel hμ3.ne', one_mul]
      have k4 : (μ * Δ) ^ 3 * Z ^ 2 ≤ K := by
        have e2 : |Z / μ ^ 3| = |Z| / μ ^ 3 := by rw [abs_div, abs_of_pos hμ3]
        rw [e2] at k1
        have e3 : (μ * Δ) ^ 3 * (μ ^ 3 + |Z|) ^ 2 =
            μ ^ 9 * (Δ ^ 3 * (1 + |Z| / μ ^ 3) ^ 2) := by
          field_simp
        have e4 : μ ^ 9 * (K * (1 / μ ^ 3) ^ 3) = K := by
          field_simp
        have k6 : (μ * Δ) ^ 3 * (μ ^ 3 + |Z|) ^ 2 ≤ K := by
          rw [e3]
          calc _ ≤ μ ^ 9 * (K * (1 / μ ^ 3) ^ 3) := mul_le_mul_of_nonneg_left k1 (by positivity)
            _ = K := e4
        have k7 : Z ^ 2 ≤ (μ ^ 3 + |Z|) ^ 2 := by
          rw [← sq_abs Z]
          exact pow_le_pow_left₀ (abs_nonneg Z) (by linarith) 2
        calc (μ * Δ) ^ 3 * Z ^ 2 ≤ (μ * Δ) ^ 3 * (μ ^ 3 + |Z|) ^ 2 :=
              mul_le_mul_of_nonneg_left k7 hd3
          _ ≤ K := k6
      have k5 : (1 + |Z|) ^ 2 ≤ 2 + 2 * Z ^ 2 := by
        nlinarith [sq_abs Z, sq_nonneg (1 - |Z|)]
      calc (μ * Δ) ^ 3 * (1 + |Z|) ^ 2 ≤ (μ * Δ) ^ 3 * (2 + 2 * Z ^ 2) :=
            mul_le_mul_of_nonneg_left k5 hd3
        _ = 2 * (μ * Δ) ^ 3 + 2 * ((μ * Δ) ^ 3 * Z ^ 2) := by ring
        _ ≤ 2 * K + 2 * K := by linarith
        _ ≤ 4 * K + 32 * R ^ 3 := by nlinarith [pow_nonneg hR0 3]
    · rw [not_or, not_lt, not_lt] at hgood
      obtain ⟨hZ2, hZ1⟩ := hgood
      have habs1 : |Z + 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have habs2 : |Z| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have a1 := hρbound μ (Z + 1) hμ hμ1
      have a2 := hρbound μ Z hμ hμ1
      have b1 : 1 + m / b * (|Z + 1| + m) ≤ R := by
        rw [hR]
        have : m / b * (|Z + 1| + m) ≤ m / b * (1 + m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have b2 : 1 + m / b * (|Z| + m) ≤ R := by
        rw [hR]
        have : m / b * (|Z| + m) ≤ m / b * (1 + m) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have c1 := abs_le.mp (a1.trans b1)
      have c2 := abs_le.mp (a2.trans b2)
      have hd2 : μ * σ ((Z + 1) / μ ^ 3) - μ * σ (Z / μ ^ 3) ≤ 2 * R := by linarith
      have hd3 := pow_le_pow_left₀ hd0 hd2 3
      have hZabs : (1 + |Z|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg Z]
      calc _ ≤ (2 * R) ^ 3 * 4 := mul_le_mul hd3 hZabs (by positivity) (by positivity)
        _ = 32 * R ^ 3 := by ring
        _ ≤ 4 * K + 32 * R ^ 3 := by linarith
  -- pointwise convergence of the rescaled root
  have hlimρ : ∀ Z, Z ≠ 0 →
      Tendsto (fun μ => μ * σ (Z / μ ^ 3)) (𝓝[>] 0) (𝓝 (cbrt (m / b * Z))) := by
    intro Z hZ
    have hsmall : Tendsto (fun μ => μ ^ 2 * (μ * σ (Z / μ ^ 3))) (𝓝[>] 0) (𝓝 0) := by
      have hlim0 : Tendsto (fun μ : ℝ => μ ^ 2 * (1 + m / b * (|Z| + m))) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun μ : ℝ => μ ^ 2 * (1 + m / b * (|Z| + m))) (𝓝 0)
            (𝓝 (0 ^ 2 * (1 + m / b * (|Z| + m)))) :=
          ((continuous_pow 2).mul continuous_const).tendsto 0
        rw [zero_pow two_ne_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim0
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with μ hμ
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hρbound μ Z hμ.1 hμ.2.le) (by positivity)
    have hcube : Tendsto (fun μ => (μ * σ (Z / μ ^ 3)) ^ 3) (𝓝[>] 0) (𝓝 (m / b * Z)) := by
      have hlim2 : Tendsto (fun μ => m / b * Z - m / b * e * m * (μ ^ 2 * (μ * σ (Z / μ ^ 3))))
          (𝓝[>] 0) (𝓝 (m / b * Z - m / b * e * m * 0)) :=
        tendsto_const_nhds.sub (hsmall.const_mul _)
      rw [mul_zero, sub_zero] at hlim2
      refine hlim2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      have hμ' : 0 < μ := hμ
      have hμ3 : 0 < μ ^ 3 := by positivity
      have h1 := heq (Z / μ ^ 3) (div_ne_zero hZ hμ3.ne')
      obtain ⟨s, hs⟩ : ∃ s, s = σ (Z / μ ^ 3) := ⟨_, rfl⟩
      rw [← hs] at h1 ⊢
      have h2 : b / m * s ^ 3 = Z / μ ^ 3 - e * m * s := by linarith
      have h3 : μ ^ 3 * (Z / μ ^ 3) = Z := by field_simp
      have hmb : m / b * (b / m) = 1 := by field_simp
      calc m / b * Z - m / b * e * m * (μ ^ 2 * (μ * s))
          = m / b * (μ ^ 3 * (Z / μ ^ 3) - e * m * μ ^ 3 * s) := by rw [h3]; ring
        _ = m / b * (μ ^ 3 * (Z / μ ^ 3 - e * m * s)) := by ring
        _ = m / b * (μ ^ 3 * (b / m * s ^ 3)) := by rw [h2]
        _ = (m / b * (b / m)) * (μ * s) ^ 3 := by ring
        _ = (μ * s) ^ 3 := by rw [hmb, one_mul]
    refine ((continuous_cbrt.tendsto _).comp hcube).congr fun μ => ?_
    simp only [Function.comp_apply, cbrt_pow_three']
  -- dominated convergence
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ X, |cbrt (X + 1) - cbrt X| ^ p := ⟨_, rfl⟩
  rw [← hI]
  have hlimF : Tendsto (fun μ => ∫ Z, |μ * σ ((Z + 1) / μ ^ 3) - μ * σ (Z / μ ^ 3)| ^ p)
      (𝓝[>] 0) (𝓝 (∫ Z, |cbrt (m / b * (Z + 1)) - cbrt (m / b * Z)| ^ p)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun Z => (4 * K + 32 * R ^ 3) ^ (p / 3) * (1 + |Z|) ^ (-(2 * p / 3))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun μ => (by fun_prop :
        Measurable fun Z => |μ * σ ((Z + 1) / μ ^ 3) - μ * σ (Z / μ ^ 3)| ^ p)
          |>.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with μ hμ
      refine Eventually.of_forall fun Z => ?_
      obtain ⟨hd0, hd⟩ := hdomρ μ Z hμ.1 hμ.2.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hd0]
      exact rpow_le_of_cube_mul_sq_le hd0 hp0 hd
    · exact (integrable_one_add_abs_rpow (by linarith)).const_mul _
    · filter_upwards [ae_ne_real 0, ae_ne_real (-1)] with Z hZ0 hZ1
      have h1 : Z + 1 ≠ 0 := fun h => hZ1 (by linarith)
      exact (((hlimρ (Z + 1) h1).sub (hlimρ Z hZ0)).abs).rpow_const (Or.inr hp0)
  have hval : ∫ Z, |cbrt (m / b * (Z + 1)) - cbrt (m / b * Z)| ^ p =
      ((m / b) ^ (1 / 3 : ℝ)) ^ p * I := by
    rw [hI, ← integral_const_mul]
    congr 1
    funext Z
    rw [cbrt_mul_of_nonneg (by positivity), cbrt_mul_of_nonneg (by positivity), ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity), Real.mul_rpow (by positivity) (abs_nonneg _)]
  rw [hval] at hlimF
  have hμlim : Tendsto (fun ξ : ℝ => ξ ^ (-(1 / 3 : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_neg_atTop (by norm_num), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with ξ hξ
    exact Real.rpow_pos_of_pos hξ _
  have hc1 : (m ^ 4 / b) ^ (1 / 3 : ℝ) = m * (m / b) ^ (1 / 3 : ℝ) := by
    have e : m ^ 4 / b = m ^ 3 * (m / b) := by ring
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    norm_num
  have hconst : m ^ p * (((m / b) ^ (1 / 3 : ℝ)) ^ p * I) =
      ((m ^ 4 / b) ^ (1 / 3 : ℝ)) ^ p * I := by
    rw [hc1, Real.mul_rpow hm.le (by positivity)]
    ring
  have h := (hlimF.comp hμlim).const_mul (m ^ p)
  rw [hconst] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ξ hξ
  exact (collapseFn_eq_rescaled hm hξ).symm

/-- **Large separations before breaking.**  For `p > 3/2`, `Φ_p^-(ξ) → a^p I_p` as `ξ → ∞`,
with `a = (m⁴ / b)^(1/3)` and `I_p = ∫ |∛(X + 1) - ∛X|^p dX`: at separations large compared
with the inner scale the profile before breaking looks like the cube-root cusp of the
preshock. -/
theorem tendsto_collapseFn_profileMinus_atTop (hm : 0 < m) (hb : 0 < b) {p : ℝ}
    (hp : 3 / 2 < p) :
    Tendsto (collapseFn (profileMinus m b) p) atTop
      (𝓝 (((m ^ 4 / b) ^ (1 / 3 : ℝ)) ^ p * ∫ X, |cbrt (X + 1) - cbrt X| ^ p)) := by
  refine tendsto_collapseFn_atTop_of_cubic (σ := sigmaMinus m b) (e := 1) hm hb hp
    (by norm_num) (sigmaMinus_strictMono hm hb).monotone ?_ ?_ (incrementConst_nonneg hm hb) ?_
  · exact (sigmaMinus_eq_iff hm hb).mpr (by simp [cubicMinus])
  · intro X _
    have := cubicMinus_sigmaMinus hm hb X
    unfold cubicMinus at this
    linarith
  · intro X ξ hξ _
    exact sigmaMinus_increment_le hm hb X hξ

/-- **Large separations after breaking.**  For `p > 3/2`, `Φ_p^+(ξ) → a^p I_p` as `ξ → ∞`. -/
theorem tendsto_collapseFn_profilePlus_atTop (hm : 0 < m) (hb : 0 < b) {p : ℝ}
    (hp : 3 / 2 < p) :
    Tendsto (collapseFn (profilePlus m b) p) atTop
      (𝓝 (((m ^ 4 / b) ^ (1 / 3 : ℝ)) ^ p * ∫ X, |cbrt (X + 1) - cbrt X| ^ p)) := by
  refine tendsto_collapseFn_atTop_of_cubic (σ := sigmaPlus m b) (e := -1) hm hb hp
    (by norm_num) (sigmaPlus_monotone hm hb) sigmaPlus_zero ?_ (incrementConst_nonneg hm hb) ?_
  · intro X hX
    have := cubicPlus_sigmaPlus hm hb hX
    unfold cubicPlus at this
    linarith
  · intro X ξ hξ hX
    exact sigmaPlus_increment_le hm hb hξ hX

end Intermittency.Similarity
