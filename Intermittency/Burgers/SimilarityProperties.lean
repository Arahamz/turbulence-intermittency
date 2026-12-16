/-
Intermittency/Burgers/SimilarityProperties.lean

Properties of the similarity profiles `U₋` and `U₊` that the running text of the section on
similarity near the breaking time states: the defining cubics, the jump of `U₊`, the cube-root
asymptotics, and the finiteness and positivity of the similarity functions `Φ_p^±`.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.SimilarityLimits

/-!
# Properties of the similarity profiles

With `σ₋` and `σ₊` the roots of the cubic normal form and `U± = -m σ±`:

* `sigmaMinus_isRoot`: `σ₋(X)` is the real root of `(b/m) σ³ + m σ = X`;
* `sigmaPlus_isRoot`: for `X ≠ 0`, `σ₊(X)` is the root of `(b/m) σ³ - m σ = X` with the sign
  of `X`;
* `profilePlus_jump`: `U₊` has one-sided limits `± m² / √b` at `X = 0`, a jump of `2 m² / √b`;
  at the point itself `U₊(0) = 0` (`profilePlus_zero`), and the value there does not affect the
  similarity functions (`collapseFn_congr_of_ne_zero`);
* `isEquivalent_profileMinus`, `isEquivalent_profilePlus`: `U±(X) ∼ -a ∛X` as `|X| → ∞`, with
  `a = (m⁴/b)^{1/3}`;
* `integrable_profileMinus_increment` (with `integrable_profilePlus_increment`) and
  `collapseFn_profileMinus_pos`, `collapseFn_profilePlus_pos`: for `p > 3/2` and `ξ > 0` the
  integral defining `Φ_p^±(ξ)` is finite and `Φ_p^±(ξ) > 0`;
* `integrable_cbrt_increment`, `integral_cbrt_increment_pos`, `integrable_deriv_profileMinus`,
  `integral_deriv_profileMinus_pos`: the limits `I_p = ∫ |∛(X + 1) - ∛X|^p` and
  `∫ |U₋'|^p` of `SimilarityLimits` are finite and positive for `p > 3/2`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency.Similarity

variable {m b : ℝ}

/-! ### The roots of the cubic normal form -/

/-- `σ₋(X)` is the real root of `(b/m) σ³ + m σ = X`, and it is the only real root. -/
theorem sigmaMinus_isRoot (hm : 0 < m) (hb : 0 < b) (X : ℝ) :
    b / m * sigmaMinus m b X ^ 3 + m * sigmaMinus m b X = X ∧
      ∀ σ : ℝ, b / m * σ ^ 3 + m * σ = X → σ = sigmaMinus m b X :=
  ⟨cubicMinus_sigmaMinus hm hb X, fun _ hσ => ((sigmaMinus_eq_iff hm hb).mpr hσ).symm⟩

/-- For `X ≠ 0`, `σ₊(X)` is a root of `(b/m) σ³ - m σ = X` with the sign of `X`, and it is the
only root with this sign. -/
theorem sigmaPlus_isRoot (hm : 0 < m) (hb : 0 < b) {X : ℝ} (hX : X ≠ 0) :
    b / m * sigmaPlus m b X ^ 3 - m * sigmaPlus m b X = X ∧ 0 < sigmaPlus m b X * X ∧
      ∀ σ : ℝ, b / m * σ ^ 3 - m * σ = X → 0 < σ * X → σ = sigmaPlus m b X := by
  refine ⟨cubicPlus_sigmaPlus hm hb hX, ?_, fun σ hσ hσX => ?_⟩
  · rcases hX.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (sigmaPlus_spec_of_neg hm hb h).1 h
    · exact mul_pos (sigmaPlus_spec_of_pos hm hb h).1 h
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hσX with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (sigmaPlus_eq_of_pos hm hb h2 h1 hσ).symm
    · exact (sigmaPlus_eq_of_neg hm hb h2 h1 hσ).symm

/-! ### The jump of `U₊` -/

/-- The convention at the shock: `U₊(0) = 0`, the mean of the one-sided limits. -/
theorem profilePlus_zero : profilePlus m b 0 = 0 := by
  simp [profilePlus, sigmaPlus_zero]

/-- The values of a profile at the single point `X = 0` do not affect its similarity
functions. -/
theorem collapseFn_congr_of_ne_zero {U V : ℝ → ℝ} (hUV : ∀ X, X ≠ 0 → U X = V X) (p ξ : ℝ) :
    collapseFn U p ξ = collapseFn V p ξ := by
  unfold collapseFn
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_real 0, ae_ne_real (-ξ)] with X h0 h1
  have h2 : X + ξ ≠ 0 := fun h => h1 (by linarith)
  rw [hUV X h0, hUV (X + ξ) h2]

/-- The right limit of `U₊` at `X = 0` is `-m² / √b`. -/
theorem tendsto_profilePlus_right (hm : 0 < m) (hb : 0 < b) :
    Tendsto (profilePlus m b) (𝓝[>] 0) (𝓝 (-(m ^ 2 / Real.sqrt b))) := by
  have h := (tendsto_sigmaPlus_zero hm hb).const_mul (-m)
  have e : -m * sigmaZero m b = -(m ^ 2 / Real.sqrt b) := by
    unfold sigmaZero
    ring
  rw [e] at h
  exact h

/-- The left limit of `U₊` at `X = 0` is `m² / √b`. -/
theorem tendsto_profilePlus_left (hm : 0 < m) (hb : 0 < b) :
    Tendsto (profilePlus m b) (𝓝[<] 0) (𝓝 (m ^ 2 / Real.sqrt b)) := by
  have hneg : Tendsto (fun X : ℝ => -X) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with X hX
      exact neg_pos.mpr hX
  have h := ((tendsto_profilePlus_right hm hb).comp hneg).neg
  rw [neg_neg] at h
  refine h.congr fun X => ?_
  simp only [Function.comp_apply, profilePlus, sigmaPlus_neg]
  ring

/-- **The jump of `U₊` at `X = 0`.**  `U₊(X) → m²/√b` as `X → 0⁻` and `U₊(X) → -m²/√b` as
`X → 0⁺`, so that `U₊` has a jump of size `2 m² / √b` at `X = 0`. -/
theorem profilePlus_jump (hm : 0 < m) (hb : 0 < b) :
    Tendsto (profilePlus m b) (𝓝[<] 0) (𝓝 (m ^ 2 / Real.sqrt b)) ∧
      Tendsto (profilePlus m b) (𝓝[>] 0) (𝓝 (-(m ^ 2 / Real.sqrt b))) ∧
      m ^ 2 / Real.sqrt b - -(m ^ 2 / Real.sqrt b) = 2 * m ^ 2 / Real.sqrt b :=
  ⟨tendsto_profilePlus_left hm hb, tendsto_profilePlus_right hm hb, by ring⟩

/-! ### Cube-root asymptotics -/

/-- A root of `(b/m) σ³ + e m σ = X`, `|e| = 1`, grows like a cube root:
`σ(X) / ∛X → (m/b)^{1/3}` as `|X| → ∞`. -/
theorem tendsto_div_cbrt_of_cubic {σ : ℝ → ℝ} {e : ℝ} (hm : 0 < m) (hb : 0 < b) (he : |e| = 1)
    (heq : ∀ X, X ≠ 0 → b / m * σ X ^ 3 + e * m * σ X = X) :
    Tendsto (fun X => σ X / cbrt X) (cocompact ℝ) (𝓝 ((m / b) ^ (1 / 3 : ℝ))) := by
  have hl : Tendsto (fun X : ℝ => |X|) (cocompact ℝ) atTop := by
    exact (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun X => Real.norm_eq_abs X
  have h1 : ∀ᶠ X in cocompact ℝ, 1 ≤ |X| := hl.eventually_ge_atTop 1
  -- `1 / ∛X² → 0`
  have hg : Tendsto (fun X => 1 / cbrt X ^ 2) (cocompact ℝ) (𝓝 0) := by
    have hsq : Tendsto (fun X : ℝ => 1 / X ^ 2) (cocompact ℝ) (𝓝 0) := by
      have h2 : Tendsto (fun X : ℝ => |X| ^ 2) (cocompact ℝ) atTop :=
        (tendsto_pow_atTop two_ne_zero).comp hl
      refine (tendsto_inv_atTop_zero.comp h2).congr fun X => ?_
      simp only [Function.comp_apply, sq_abs, one_div]
    have h' := (continuous_cbrt.tendsto 0).comp hsq
    rw [cbrt_zero] at h'
    refine h'.congr fun X => ?_
    simp only [Function.comp_apply]
    refine cbrt_eq_iff.mpr ?_
    calc (1 / cbrt X ^ 2) ^ 3 = 1 / (cbrt X ^ 3) ^ 2 := by ring
      _ = 1 / X ^ 2 := by rw [cbrt_pow_three]
  -- the rescaled equation
  have hkey : ∀ X, 1 ≤ |X| → b / m * (σ X / cbrt X) ^ 3 +
      e * m * (σ X / cbrt X) * (1 / cbrt X ^ 2) = 1 ∧
      0 ≤ 1 / cbrt X ^ 2 ∧ 1 / cbrt X ^ 2 ≤ 1 := by
    intro X hX
    have hX0 : X ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hX
      linarith
    have h := heq X hX0
    have hc3 := cbrt_pow_three X
    obtain ⟨c, hc⟩ : ∃ c, c = cbrt X := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = σ X := ⟨_, rfl⟩
    rw [← hc] at hc3 ⊢
    rw [← hs] at h ⊢
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0] at hc3
      exact hX0 (by rw [← hc3]; ring)
    have hc1 : 1 ≤ c ^ 2 := by
      have k : 1 ≤ |c| := by
        by_contra hk
        push Not at hk
        have k1 : |c| ^ 3 ≤ |c| := pow_le_of_le_one (abs_nonneg c) hk.le (by norm_num)
        have k2 : |c| ^ 3 = |X| := by rw [← hc3, abs_pow]
        linarith
      nlinarith [sq_abs c]
    refine ⟨?_, by positivity, ?_⟩
    · have e1 : b / m * (s / c) ^ 3 + e * m * (s / c) * (1 / c ^ 2) =
          (b / m * s ^ 3 + e * m * s) / c ^ 3 := by ring
      rw [e1, h, ← hc3, div_self (pow_ne_zero 3 hc0)]
    · rw [div_le_one (by positivity)]
      exact hc1
  -- a bound for the rescaled root
  have hbound : ∀ X, 1 ≤ |X| → |σ X / cbrt X| ≤ 1 + m / b * (1 + m) := by
    intro X hX
    obtain ⟨k1, k2, k3⟩ := hkey X hX
    obtain ⟨f, hf⟩ : ∃ f, f = σ X / cbrt X := ⟨_, rfl⟩
    obtain ⟨g, hg'⟩ : ∃ g, g = 1 / cbrt X ^ 2 := ⟨_, rfl⟩
    rw [← hf, ← hg'] at k1
    rw [← hg'] at k2 k3
    rw [← hf]
    apply abs_le_of_cube_le hm hb zero_le_one
    have e1 : b / m * f ^ 3 = 1 - e * m * f * g := by linarith
    have e2 : b / m * |f| ^ 3 = |1 - e * m * f * g| := by
      rw [← e1, abs_mul, abs_of_pos (div_pos hb hm), abs_pow]
    have e3 : |e * m * f * g| ≤ m * |f| := by
      rw [abs_mul, abs_mul, abs_mul, he, abs_of_pos hm, abs_of_nonneg k2, one_mul]
      exact mul_le_of_le_one_right (by positivity) k3
    rw [e2]
    calc |1 - e * m * f * g| ≤ |1| + |e * m * f * g| := abs_sub _ _
      _ ≤ 1 + m * |f| := by rw [abs_one]; linarith
  -- the limit
  have hfg : Tendsto (fun X => σ X / cbrt X * (1 / cbrt X ^ 2)) (cocompact ℝ) (𝓝 0) := by
    have hF : Tendsto (fun X => (1 + m / b * (1 + m)) * (1 / cbrt X ^ 2)) (cocompact ℝ)
        (𝓝 0) := by
      simpa using hg.const_mul (1 + m / b * (1 + m))
    refine squeeze_zero_norm' ?_ hF
    filter_upwards [h1] with X hX
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkey X hX).2.1]
    exact mul_le_mul_of_nonneg_right (hbound X hX) (hkey X hX).2.1
  have hcube : Tendsto (fun X => (σ X / cbrt X) ^ 3) (cocompact ℝ) (𝓝 (m / b)) := by
    have h := (hfg.const_mul (e * m)).const_sub 1 |>.const_mul (m / b)
    rw [mul_zero, sub_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [h1] with X hX
    have k := (hkey X hX).1
    have hmb : m / b * (b / m) = 1 := by field_simp
    linear_combination -(m / b) * k + (σ X / cbrt X) ^ 3 * hmb
  have h' := (continuous_cbrt.tendsto _).comp hcube
  rw [cbrt_of_nonneg (div_pos hm hb).le] at h'
  refine h'.congr fun X => ?_
  simp only [Function.comp_apply, cbrt_pow_three']

/-- The coefficient of the cube-root law: `(m⁴/b)^{1/3} = m (m/b)^{1/3}`. -/
theorem cubeRootCoeff_eq (hm : 0 < m) (hb : 0 < b) :
    (m ^ 4 / b) ^ (1 / 3 : ℝ) = m * (m / b) ^ (1 / 3 : ℝ) := by
  have e : m ^ 4 / b = m ^ 3 * (m / b) := by ring
  rw [e, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
  norm_num

/-- From the cube-root growth of `σ` to the asymptotics of `U = -m σ`. -/
theorem isEquivalent_of_tendsto_div_cbrt {σ : ℝ → ℝ} (hm : 0 < m) (hb : 0 < b)
    (h : Tendsto (fun X => σ X / cbrt X) (cocompact ℝ) (𝓝 ((m / b) ^ (1 / 3 : ℝ)))) :
    Asymptotics.IsEquivalent (cocompact ℝ) (fun X => -m * σ X)
      (fun X => -((m ^ 4 / b) ^ (1 / 3 : ℝ)) * cbrt X) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hq : 0 < (m / b) ^ (1 / 3 : ℝ) := by positivity
  have h2 := h.const_mul ((m / b) ^ (1 / 3 : ℝ))⁻¹
  rw [inv_mul_cancel₀ hq.ne'] at h2
  refine h2.congr' ?_
  have hl : Tendsto (fun X : ℝ => |X|) (cocompact ℝ) atTop := by
    exact (tendsto_norm_cocompact_atTop (E := ℝ)).congr fun X => Real.norm_eq_abs X
  filter_upwards [hl.eventually_ge_atTop 1] with X hX
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hX
    linarith
  have hc0 : cbrt X ≠ 0 := by
    intro h0
    have := cbrt_pow_three X
    rw [h0] at this
    exact hX0 (by rw [← this]; ring)
  simp only [Pi.div_apply]
  rw [cubeRootCoeff_eq hm hb]
  field_simp

/-- **Cube-root asymptotics of `U₋`.**  `U₋(X) ∼ -a ∛X` as `|X| → ∞`, with
`a = (m⁴/b)^{1/3}`. -/
theorem isEquivalent_profileMinus (hm : 0 < m) (hb : 0 < b) :
    Asymptotics.IsEquivalent (cocompact ℝ) (profileMinus m b)
      (fun X => -((m ^ 4 / b) ^ (1 / 3 : ℝ)) * cbrt X) := by
  refine isEquivalent_of_tendsto_div_cbrt hm hb ?_
  refine tendsto_div_cbrt_of_cubic (e := 1) hm hb (by norm_num) fun X _ => ?_
  have := cubicMinus_sigmaMinus hm hb X
  unfold cubicMinus at this
  linarith

/-- **Cube-root asymptotics of `U₊`.**  `U₊(X) ∼ -a ∛X` as `|X| → ∞`, with
`a = (m⁴/b)^{1/3}`. -/
theorem isEquivalent_profilePlus (hm : 0 < m) (hb : 0 < b) :
    Asymptotics.IsEquivalent (cocompact ℝ) (profilePlus m b)
      (fun X => -((m ^ 4 / b) ^ (1 / 3 : ℝ)) * cbrt X) := by
  refine isEquivalent_of_tendsto_div_cbrt hm hb ?_
  refine tendsto_div_cbrt_of_cubic (e := -1) hm hb (by norm_num) fun X hX => ?_
  have := cubicPlus_sigmaPlus hm hb hX
  unfold cubicPlus at this
  linarith

/-! ### Finiteness and positivity of the similarity functions -/

/-- A nonnegative integrable function that is positive on a nonempty open interval has a
positive integral. -/
theorem integral_pos_of_pos_on_Ioo {f : ℝ → ℝ} {a c : ℝ} (hac : a < c) (hf : ∀ X, 0 ≤ f X)
    (hfi : Integrable f) (hpos : ∀ X ∈ Ioo a c, 0 < f X) : 0 < ∫ X, f X := by
  rw [integral_pos_iff_support_of_nonneg hf hfi]
  have h1 : Ioo a c ⊆ Function.support f := fun X hX => (hpos X hX).ne'
  have h2 : 0 < volume (Ioo a c) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact h2.trans_le (measure_mono h1)

/-- **`Φ_p^-` is finite**: for `p > 3/2` and `ξ > 0` the increments of `U₋` are `p`-integrable. -/
theorem integrable_profileMinus_increment (hm : 0 < m) (hb : 0 < b) {p ξ : ℝ} (hp : 3 / 2 < p)
    (hξ : 0 < ξ) :
    Integrable fun X => |profileMinus m b (X + ξ) - profileMinus m b X| ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hK0 := incrementConst_nonneg hm hb
  have hUm : Measurable (profileMinus m b) :=
    (continuous_const.mul (continuous_sigmaMinus hm hb)).measurable
  refine Integrable.mono' (g := fun X => m ^ p * ((incrementConst m b * ξ ^ 3) ^ (p / 3) *
      (1 + |X|) ^ (-(2 * p / 3)))) ?_ ?_ ?_
  · exact ((integrable_one_add_abs_rpow (by linarith)).const_mul _).const_mul _
  · exact (by fun_prop : Measurable fun X => |profileMinus m b (X + ξ) - profileMinus m b X| ^ p)
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun X => ?_
    obtain ⟨h1, -⟩ := sigmaMinus_increment_le hm hb X hξ
    have h12 : sigmaMinus m b X ≤ sigmaMinus m b (X + ξ) :=
      (sigmaMinus_strictMono hm hb).monotone (by linarith)
    have hΔ0 : 0 ≤ sigmaMinus m b (X + ξ) - sigmaMinus m b X := sub_nonneg.mpr h12
    have e : profileMinus m b (X + ξ) - profileMinus m b X =
        -(m * (sigmaMinus m b (X + ξ) - sigmaMinus m b X)) := by
      simp only [profileMinus]
      ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg hm.le hΔ0), Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Real.mul_rpow hm.le hΔ0]
    exact mul_le_mul_of_nonneg_left (rpow_le_of_cube_mul_sq_le hΔ0 hp0 h1) (by positivity)

/-- **`Φ_p^-` is positive** for `p > 3/2` and `ξ > 0`. -/
theorem collapseFn_profileMinus_pos (hm : 0 < m) (hb : 0 < b) {p ξ : ℝ} (hp : 3 / 2 < p)
    (hξ : 0 < ξ) : 0 < collapseFn (profileMinus m b) p ξ := by
  unfold collapseFn
  refine mul_pos (Real.rpow_pos_of_pos hξ _) ?_
  refine integral_pos_of_pos_on_Ioo (a := -ξ) (c := 0) (by linarith) (fun X => by positivity)
    (integrable_profileMinus_increment hm hb hp hξ) fun X _ => ?_
  have h12 : sigmaMinus m b X < sigmaMinus m b (X + ξ) :=
    sigmaMinus_strictMono hm hb (by linarith)
  have hne : profileMinus m b (X + ξ) - profileMinus m b X ≠ 0 := by
    simp only [profileMinus]
    intro h0
    have h3 : m * (sigmaMinus m b (X + ξ) - sigmaMinus m b X) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp h3 with h | h
    · exact hm.ne' h
    · linarith
  exact Real.rpow_pos_of_pos (abs_pos.mpr hne) _

/-- **`Φ_p^+` is positive** for `p > 3/2` and `ξ > 0`. -/
theorem collapseFn_profilePlus_pos (hm : 0 < m) (hb : 0 < b) {p ξ : ℝ} (hp : 3 / 2 < p)
    (hξ : 0 < ξ) : 0 < collapseFn (profilePlus m b) p ξ := by
  unfold collapseFn
  refine mul_pos (Real.rpow_pos_of_pos hξ _) ?_
  refine integral_pos_of_pos_on_Ioo (a := -ξ) (c := 0) (by linarith) (fun X => by positivity)
    (integrable_profilePlus_increment hm hb hp hξ) fun X hX => ?_
  have h1 := (sigmaPlus_spec_of_neg (m := m) (b := b) hm hb hX.2).1
  have h2 := (sigmaPlus_spec_of_pos (m := m) (b := b) hm hb
    (show 0 < X + ξ by linarith [hX.1])).1
  have hne : profilePlus m b (X + ξ) - profilePlus m b X ≠ 0 := by
    simp only [profilePlus]
    intro h0
    have h3 : m * (sigmaPlus m b (X + ξ) - sigmaPlus m b X) = 0 := by linear_combination -h0
    rcases mul_eq_zero.mp h3 with h | h
    · exact hm.ne' h
    · linarith
  exact Real.rpow_pos_of_pos (abs_pos.mpr hne) _

/-! ### The limits `I_p` and `∫ |U₋'|^p` -/

/-- The increments of the cube root are positive and decay like `(1 + |X|)^{-2/3}`:
`(∛(X + 1) - ∛X)³ (1 + |X|)² ≤ 64`. -/
theorem cbrt_increment_cube_le (X : ℝ) :
    0 < cbrt (X + 1) - cbrt X ∧ (cbrt (X + 1) - cbrt X) ^ 3 * (1 + |X|) ^ 2 ≤ 64 := by
  obtain ⟨s, hs⟩ : ∃ s, s = cbrt (X + 1) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = cbrt X := ⟨_, rfl⟩
  have hs3 : s ^ 3 = X + 1 := by rw [hs, cbrt_pow_three]
  have ht3 : t ^ 3 = X := by rw [ht, cbrt_pow_three]
  rw [← hs, ← ht]
  have hst : t < s := pow_three_strictMono.lt_iff_lt.mp (by rw [hs3, ht3]; linarith)
  have hd : 0 < s - t := sub_pos.mpr hst
  have hQ : (s - t) * (s ^ 2 + s * t + t ^ 2) = 1 := by
    have e : (s - t) * (s ^ 2 + s * t + t ^ 2) = s ^ 3 - t ^ 3 := by ring
    rw [e, hs3, ht3]
    ring
  have hX1 : 1 + |X| ≤ 2 * (|s| ^ 3 + |t| ^ 3) := by
    have a1 : |X| = |t| ^ 3 := by rw [← ht3, abs_pow]
    have a2 : |X + 1| = |s| ^ 3 := by rw [← hs3, abs_pow]
    have a3 : (1 : ℝ) ≤ |X + 1| + |X| := by
      calc (1 : ℝ) = |(X + 1) - X| := by norm_num
        _ ≤ |X + 1| + |X| := abs_sub _ _
    have a4 := pow_nonneg (abs_nonneg s) 3
    linarith
  have hX2 : (1 + |X|) ^ 2 ≤ 64 * (s ^ 2 + s * t + t ^ 2) ^ 3 := by
    have b0 : ∀ r : ℝ, (|r| ^ 3) ^ 2 = r ^ 6 := by
      intro r
      rw [← pow_mul]
      exact Even.pow_abs ⟨3, rfl⟩ r
    have b1 : (|s| ^ 3 + |t| ^ 3) ^ 2 ≤ 2 * (s ^ 6 + t ^ 6) := by
      nlinarith [sq_nonneg (|s| ^ 3 - |t| ^ 3), b0 s, b0 t]
    have b2 : s ^ 6 + t ^ 6 ≤ (s ^ 2 + t ^ 2) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg t))
        (add_nonneg (sq_nonneg s) (sq_nonneg t))]
    have b3 : s ^ 2 + t ^ 2 ≤ 2 * (s ^ 2 + s * t + t ^ 2) := by nlinarith [sq_nonneg (s + t)]
    have b4 : (s ^ 2 + t ^ 2) ^ 3 ≤ (2 * (s ^ 2 + s * t + t ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) b3 3
    calc (1 + |X|) ^ 2 ≤ (2 * (|s| ^ 3 + |t| ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hX1 2
      _ = 4 * (|s| ^ 3 + |t| ^ 3) ^ 2 := by ring
      _ ≤ 4 * (2 * (s ^ 6 + t ^ 6)) := by linarith [b1]
      _ ≤ 8 * (s ^ 2 + t ^ 2) ^ 3 := by linarith [b2]
      _ ≤ 8 * (2 * (s ^ 2 + s * t + t ^ 2)) ^ 3 := by linarith [b4]
      _ = 64 * (s ^ 2 + s * t + t ^ 2) ^ 3 := by ring
  refine ⟨hd, ?_⟩
  calc (s - t) ^ 3 * (1 + |X|) ^ 2 ≤ (s - t) ^ 3 * (64 * (s ^ 2 + s * t + t ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hX2 (pow_nonneg hd.le 3)
    _ = 64 * ((s - t) * (s ^ 2 + s * t + t ^ 2)) ^ 3 := by ring
    _ = 64 := by rw [hQ]; norm_num

/-- **`I_p` is finite**: `|∛(X + 1) - ∛X|^p` is integrable for `p > 3/2`. -/
theorem integrable_cbrt_increment {p : ℝ} (hp : 3 / 2 < p) :
    Integrable fun X => |cbrt (X + 1) - cbrt X| ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hc : Measurable cbrt := continuous_cbrt.measurable
  refine Integrable.mono' (g := fun X => (64 : ℝ) ^ (p / 3) * (1 + |X|) ^ (-(2 * p / 3)))
    ((integrable_one_add_abs_rpow (by linarith)).const_mul _) ?_ ?_
  · exact (by fun_prop : Measurable fun X => |cbrt (X + 1) - cbrt X| ^ p).aestronglyMeasurable
  · refine Eventually.of_forall fun X => ?_
    obtain ⟨h0, h1⟩ := cbrt_increment_cube_le X
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos h0]
    exact rpow_le_of_cube_mul_sq_le h0.le hp0 h1

/-- **`I_p` is positive** for `p > 3/2`. -/
theorem integral_cbrt_increment_pos {p : ℝ} (hp : 3 / 2 < p) :
    0 < ∫ X, |cbrt (X + 1) - cbrt X| ^ p :=
  integral_pos_of_pos_on_Ioo (a := 0) (c := 1) one_pos (fun X => by positivity)
    (integrable_cbrt_increment hp) fun X _ =>
      Real.rpow_pos_of_pos (abs_pos.mpr (cbrt_increment_cube_le X).1.ne') _

/-- The derivative of `U₋` decays like `(1 + |X|)^{-2/3}`. -/
theorem abs_deriv_profileMinus_rpow_le (hm : 0 < m) (hb : 0 < b) {p : ℝ} (hp : 0 ≤ p)
    (X : ℝ) :
    |deriv (profileMinus m b) X| ^ p ≤
      m ^ p * (incrementConst m b ^ (p / 3) * (1 + |X|) ^ (-(2 * p / 3))) := by
  have hK0 := incrementConst_nonneg hm hb
  have hlim : Tendsto (fun ξ => |ξ⁻¹ * (profileMinus m b (X + ξ) - profileMinus m b X)| ^ p)
      (𝓝[>] 0) (𝓝 (|deriv (profileMinus m b) X| ^ p)) := by
    have h := (hasDerivAt_profileMinus hm hb X).tendsto_slope_zero_right
    simp only [smul_eq_mul] at h
    rw [(hasDerivAt_profileMinus hm hb X).deriv]
    exact h.abs.rpow_const (Or.inr hp)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  have hξ' : 0 < ξ := hξ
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
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg hm.le hd0), Real.mul_rpow hm.le hd0]
  exact mul_le_mul_of_nonneg_left (rpow_le_of_cube_mul_sq_le hd0 hp h2) (by positivity)

/-- **`∫ |U₋'|^p` is finite** for `p > 3/2`. -/
theorem integrable_deriv_profileMinus (hm : 0 < m) (hb : 0 < b) {p : ℝ} (hp : 3 / 2 < p) :
    Integrable fun X => |deriv (profileMinus m b) X| ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hK0 := incrementConst_nonneg hm hb
  have hd : Measurable (deriv (profileMinus m b)) := measurable_deriv _
  refine Integrable.mono' (g := fun X => m ^ p * (incrementConst m b ^ (p / 3) *
      (1 + |X|) ^ (-(2 * p / 3)))) ?_ ?_ ?_
  · exact ((integrable_one_add_abs_rpow (by linarith)).const_mul _).const_mul _
  · exact (by fun_prop : Measurable fun X => |deriv (profileMinus m b) X| ^ p)
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun X => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact abs_deriv_profileMinus_rpow_le hm hb hp0 X

/-- **`∫ |U₋'|^p` is positive** for `p > 3/2`. -/
theorem integral_deriv_profileMinus_pos (hm : 0 < m) (hb : 0 < b) {p : ℝ} (hp : 3 / 2 < p) :
    0 < ∫ X, |deriv (profileMinus m b) X| ^ p := by
  refine integral_pos_of_pos_on_Ioo (a := 0) (c := 1) one_pos (fun X => by positivity)
    (integrable_deriv_profileMinus hm hb hp) fun X _ => ?_
  rw [(hasDerivAt_profileMinus hm hb X).deriv]
  have h0 : 0 < 3 * (b / m) * sigmaMinus m b X ^ 2 + m := by positivity
  have hne : -m * (3 * (b / m) * sigmaMinus m b X ^ 2 + m)⁻¹ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hm.ne') (inv_ne_zero h0.ne')
  exact Real.rpow_pos_of_pos (abs_pos.mpr hne) _

end Intermittency.Similarity
