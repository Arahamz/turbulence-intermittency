/-
Intermittency/Burgers/SimilarityCollapse.lean

Collapse of the structure functions near the preshock onto the similarity functions: for
`ℓ = ξ |θ|^{3/2}` the ratio `S_p(ℓ, t* + θ) / ℓ^{1 + p/3}` tends to `Φ_p^±(ξ)` as `θ → 0^±`.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Moments
public import Intermittency.Burgers.SimilarityDomination

/-!
# Collapse of the structure functions near the preshock

The proof has three steps.

* The structure functions do not depend on the Hopf–Lax selection: two selections at the same
  time differ only on a countable set (`countable_setOf_selection_ne`), because the open intervals
  between their values at distinct points are disjoint.  We may therefore use a selection that
  commutes with the unit translation, whose velocity is `1`-periodic.
* For a `1`-periodic velocity the period integral may be taken over the window
  `[x₁(t) - 1/2, x₁(t) + 1/2]`, and the substitution `x = x₁(t) + |θ|^{3/2} X` turns
  `S_p(ℓ, t) / ℓ^{1 + p/3}` into `ξ^{-1-p/3} ∫ 1_W(X) |V_θ(X + ξ) - V_θ(X)|^p dX`, where `V_θ` is
  the rescaled velocity and `W` the rescaled window (`integral_rescaled_eq`).
* The profile limits of `SimilarityConvergence` give the pointwise limit, and the uniform bounds
  of `SimilarityDomination` give the integrable majorant `C (1 + |X|)^{-2p/3}`, `p > 3/2`.
  Dominated convergence concludes (`tendsto_structureFunction_before`,
  `tendsto_structureFunction_after`).
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency.Similarity

/-- Cross monotonicity of Hopf–Lax minimisers: the value at `x` of one selection lies below the
value at any `x' > x` of another selection at the same time. -/
theorem selection_le_of_lt {ψ : ℝ → ℝ} {t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hf : IsHopfLaxSelection ψ t f) (hg : IsHopfLaxSelection ψ t g) {x x' : ℝ}
    (hxx' : x < x') : f x ≤ g x' := by
  have h1 := hf x (g x')
  have h2 := hg x' (f x)
  have h2t : 0 < 2 * t := by positivity
  have h3 : (x - f x) ^ 2 / (2 * t) + (x' - g x') ^ 2 / (2 * t) ≤
      (x - g x') ^ 2 / (2 * t) + (x' - f x) ^ 2 / (2 * t) := by linarith
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right h2t] at h3
  by_contra hcon
  push Not at hcon
  nlinarith [mul_pos (sub_pos.mpr hxx') (sub_pos.mpr hcon)]

/-- **Two Hopf–Lax selections at the same positive time differ only on a countable set.** -/
theorem countable_setOf_selection_ne {ψ : ℝ → ℝ} {t : ℝ} {y y' : ℝ → ℝ} (ht : 0 < t)
    (hy : IsHopfLaxSelection ψ t y) (hy' : IsHopfLaxSelection ψ t y') :
    {x | y x ≠ y' x}.Countable := by
  have key : ∀ a b : ℝ, a < b → max (y a) (y' a) ≤ min (y b) (y' b) := fun a b hab =>
    max_le (le_min (selection_le_of_lt ht hy hy hab) (selection_le_of_lt ht hy hy' hab))
      (le_min (selection_le_of_lt ht hy' hy hab) (selection_le_of_lt ht hy' hy' hab))
  refine Set.PairwiseDisjoint.countable_of_isOpen
    (s := fun x => Ioo (min (y x) (y' x)) (max (y x) (y' x))) ?_ (fun x _ => isOpen_Ioo) ?_
  · intro x _ x' _ hne
    show Disjoint (Ioo (min (y x) (y' x)) (max (y x) (y' x)))
      (Ioo (min (y x') (y' x')) (max (y x') (y' x')))
    refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact lt_irrefl z (hz1.2.trans ((key x x' hlt).trans_lt hz2.1))
    · exact lt_irrefl z (hz2.2.trans ((key x' x hlt).trans_lt hz1.1))
  · intro x hx
    exact Set.nonempty_Ioo.mpr (min_lt_max.mpr hx)

/-- **The structure functions do not depend on the Hopf–Lax selection.** -/
theorem integral_increment_selection_eq {ψ : ℝ → ℝ} {t : ℝ} {y y' : ℝ → ℝ} (ht : 0 < t)
    (hy : IsHopfLaxSelection ψ t y) (hy' : IsHopfLaxSelection ψ t y') (p ℓ : ℝ) :
    ∫ x in (0 : ℝ)..1, |hopfLaxVelocity t y (x + ℓ) - hopfLaxVelocity t y x| ^ p =
      ∫ x in (0 : ℝ)..1, |hopfLaxVelocity t y' (x + ℓ) - hopfLaxVelocity t y' x| ^ p := by
  have hS := countable_setOf_selection_ne ht hy hy'
  have hS' := hS.preimage (add_left_injective ℓ)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hS.ae_notMem volume, hS'.ae_notMem volume] with x h1 h2 _
  simp only [mem_ofPred_eq, not_not, mem_preimage] at h1 h2
  simp only [hopfLaxVelocity, h1, h2]

/-- **Rescaling of a periodic structure function** over the period window centred at `x₁`:
with `c = ε^{3/2}` and `ℓ = ξ c`,
`(∫₀¹ |u(x + ℓ) - u(x)|^p dx) / ℓ^{1 + p/3} = ξ^{-1-p/3} ∫ 1_W(X) |V(X + ξ) - V(X)|^p dX`,
where `V(X) = ε^{-1/2} (u(x₁ + c X) - u₁)` and `W = (-1/(2c), 1/(2c)]`. -/
theorem integral_rescaled_eq {u : ℝ → ℝ} (hu : Function.Periodic u 1) {p ξ ε x₁ u₁ : ℝ}
    (hξ : 0 < ξ) (hε : 0 < ε) :
    (∫ x in (0 : ℝ)..1, |u (x + ξ * ε ^ (3 / 2 : ℝ)) - u x| ^ p) /
        (ξ * ε ^ (3 / 2 : ℝ)) ^ (1 + p / 3) =
      ξ ^ (-1 - p / 3) * ∫ X, indicator (Ioc (-(1 / (2 * ε ^ (3 / 2 : ℝ))))
        (1 / (2 * ε ^ (3 / 2 : ℝ)))) (fun X => |ε ^ (-(1 / 2 : ℝ)) *
          (u (x₁ + ε ^ (3 / 2 : ℝ) * (X + ξ)) - u₁) -
          ε ^ (-(1 / 2 : ℝ)) * (u (x₁ + ε ^ (3 / 2 : ℝ) * X) - u₁)| ^ p) X := by
  obtain ⟨c, hc⟩ : ∃ c, c = ε ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = ε ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; positivity
  have hqinv : ε ^ (-(1 / 2 : ℝ)) = q⁻¹ := by rw [hq, Real.rpow_neg hε.le]
  rw [← hc, hqinv]
  -- the periodic shift to the window centred at `x₁`
  have hper : Function.Periodic (fun x => |u (x + ξ * c) - u x| ^ p) 1 := by
    intro x
    simp only
    rw [show x + 1 + ξ * c = x + ξ * c + 1 by ring, hu, hu]
  have h1 := hper.intervalIntegral_add_eq 0 (x₁ - 1 / 2)
  rw [zero_add] at h1
  rw [h1]
  -- the change of variables `x = x₁ + c X`
  have h2 := intervalIntegral.integral_comp_add_mul (fun x => |u (x + ξ * c) - u x| ^ p)
    hcpos.ne' x₁ (a := -(1 / (2 * c))) (b := 1 / (2 * c))
  have e0 : c * (1 / (2 * c)) = 1 / 2 := by
    rw [mul_one_div, div_eq_iff (by positivity)]
    ring
  have e1 : x₁ + c * -(1 / (2 * c)) = x₁ - 1 / 2 := by rw [mul_neg, e0]; ring
  have e2 : x₁ + c * (1 / (2 * c)) = x₁ - 1 / 2 + 1 := by rw [e0]; ring
  rw [e1, e2] at h2
  have h3 : ∫ x in x₁ - 1 / 2..x₁ - 1 / 2 + 1, |u (x + ξ * c) - u x| ^ p =
      c * ∫ X in -(1 / (2 * c))..1 / (2 * c), |u (x₁ + c * X + ξ * c) - u (x₁ + c * X)| ^ p := by
    rw [h2, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
  have hab : -(1 / (2 * c)) ≤ 1 / (2 * c) := by
    have : 0 < 1 / (2 * c) := by positivity
    linarith
  rw [h3, intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  -- pointwise comparison of the integrands
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Ioc (-(1 / (2 * c))) (1 / (2 * c)) := ⟨_, rfl⟩
  rw [← hS]
  have hpt : ∀ X, S.indicator (fun X => |u (x₁ + c * X + ξ * c) - u (x₁ + c * X)| ^ p) X =
      q ^ p * S.indicator (fun X => |q⁻¹ * (u (x₁ + c * (X + ξ)) - u₁) -
        q⁻¹ * (u (x₁ + c * X) - u₁)| ^ p) X := by
    intro X
    by_cases hX : X ∈ S
    · rw [indicator_of_mem hX, indicator_of_mem hX]
      have e3 : q⁻¹ * (u (x₁ + c * (X + ξ)) - u₁) - q⁻¹ * (u (x₁ + c * X) - u₁) =
          q⁻¹ * (u (x₁ + c * X + ξ * c) - u (x₁ + c * X)) := by
        rw [show x₁ + c * (X + ξ) = x₁ + c * X + ξ * c by ring]
        ring
      rw [e3, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_inv, abs_of_pos hqpos,
        Real.inv_rpow hqpos.le, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hqpos p).ne',
        one_mul]
    · rw [indicator_of_notMem hX, indicator_of_notMem hX, mul_zero]
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul]
  generalize (∫ X, S.indicator (fun X => |q⁻¹ * (u (x₁ + c * (X + ξ)) - u₁) -
    q⁻¹ * (u (x₁ + c * X) - u₁)| ^ p) X) = I
  -- the powers
  have e5 : c ^ (p / 3) = q ^ p := by
    rw [hc, hq, ← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le]
    congr 1
    ring
  have e6 : (ξ * c) ^ (1 + p / 3) = ξ ^ (1 + p / 3) * (c * q ^ p) := by
    rw [Real.mul_rpow hξ.le hcpos.le, Real.rpow_add hcpos, Real.rpow_one, e5]
  have e7 : ξ ^ (-1 - p / 3) = (ξ ^ (1 + p / 3))⁻¹ := by
    rw [show -1 - p / 3 = -(1 + p / 3) by ring, Real.rpow_neg hξ.le]
  have hA : 0 < ξ ^ (1 + p / 3) := Real.rpow_pos_of_pos hξ _
  have hB : 0 < c * q ^ p := mul_pos hcpos (Real.rpow_pos_of_pos hqpos _)
  rw [e6, e7, eq_comm, eq_div_iff (mul_pos hA hB).ne']
  have k : (ξ ^ (1 + p / 3))⁻¹ * ξ ^ (1 + p / 3) = 1 := inv_mul_cancel₀ hA.ne'
  linear_combination (c * q ^ p * I) * k

/-- The rescaled velocity `V_θ(X) = |θ|^{-1/2} (u(x₁(t) + |θ|^{3/2} X, t) - u₀(y₁))` at
`t = 1/m + θ`, for a family `Y` of Hopf–Lax selections. -/
noncomputable def scaledVelocity (ψ : ℝ → ℝ) (m y₁ : ℝ) (Y : ℝ → ℝ → ℝ) (θ X : ℝ) : ℝ :=
  |θ| ^ (-(1 / 2 : ℝ)) * (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))
    (preshockPath ψ y₁ (1 / m + θ) + |θ| ^ (3 / 2 : ℝ) * X) - deriv ψ y₁)

namespace PreshockSetting

variable {ψ : ℝ → ℝ} {m y₁ : ℝ}

/-- **Collapse of the structure functions, general form.**  Along a filter `l` at `0` avoiding
`0`, if the rescaled increments are uniformly dominated over the period window and converge
almost everywhere to the increments of a profile `U`, then
`S_p(ξ |θ|^{3/2}, t) / (ξ |θ|^{3/2})^{1 + p/3} → Φ_p(ξ)` for every family of Hopf–Lax
selections. -/
theorem tendsto_structureFunction_of (h : PreshockSetting ψ m y₁) {l : Filter ℝ}
    [l.IsCountablyGenerated] (hl : l ≤ 𝓝 0) (hl0 : ∀ᶠ θ in l, θ ≠ 0) {U : ℝ → ℝ}
    {p ξ K : ℝ} (hp : 3 / 2 < p) (hξ : 0 < ξ)
    (hdom : ∀ᶠ θ in l, ∀ Y : ℝ → ℝ, IsHopfLaxSelection ψ (1 / m + θ) Y → ∀ X : ℝ,
      |X| ≤ 1 / (2 * Real.sqrt |θ| ^ 3) →
      |(Real.sqrt |θ|)⁻¹ * (hopfLaxVelocity (1 / m + θ) Y
          (preshockPath ψ y₁ (1 / m + θ) + Real.sqrt |θ| ^ 3 * (X + ξ)) -
        hopfLaxVelocity (1 / m + θ) Y
          (preshockPath ψ y₁ (1 / m + θ) + Real.sqrt |θ| ^ 3 * X))| ^ 3 *
        (1 + |X|) ^ 2 ≤ K)
    (hlim : ∀ Y : ℝ → ℝ → ℝ, (∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) →
      ∀ᵐ X, Tendsto (fun θ => scaledVelocity ψ m y₁ Y θ (X + ξ) -
        scaledVelocity ψ m y₁ Y θ X) l (𝓝 (U (X + ξ) - U X)))
    {Y : ℝ → ℝ → ℝ} (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) :
    Tendsto (fun θ => structureFunction unitMeasure
        (increment (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ)))) p (ξ * |θ| ^ (3 / 2 : ℝ)) /
        (ξ * |θ| ^ (3 / 2 : ℝ)) ^ (1 + p / 3)) l (𝓝 (collapseFn U p ξ)) := by
  have hm := h.m_pos
  obtain ⟨B₀, hB₀⟩ := h.exists_bound0
  -- a family of selections commuting with the unit translation
  have hex : ∀ t, 0 < t → ∃ y : ℝ → ℝ, IsHopfLaxSelection ψ t y ∧ ∀ x, y (x + 1) = y x + 1 :=
    fun t ht => exists_isHopfLaxSelection_periodic h.continuous0 hB₀ h.periodic ht
  choose! Y₀ hY₀ hY₀per using hex
  have hp0 : 0 ≤ p := by linarith
  have hsmall : ∀ᶠ θ in l, θ ≠ 0 ∧ |θ| < 1 / (2 * m) :=
    hl0.and (eventually_abs_lt_of_le_nhds hl (by positivity))
  set F : ℝ → ℝ → ℝ := fun θ X => indicator (Ioc (-(1 / (2 * |θ| ^ (3 / 2 : ℝ))))
      (1 / (2 * |θ| ^ (3 / 2 : ℝ))))
      (fun X => |scaledVelocity ψ m y₁ Y₀ θ (X + ξ) - scaledVelocity ψ m y₁ Y₀ θ X| ^ p) X
    with hF
  -- the structure function in the similarity variables
  have heq : ∀ᶠ θ in l, ξ ^ (-1 - p / 3) * ∫ X, F θ X =
      structureFunction unitMeasure (increment (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ))))
        p (ξ * |θ| ^ (3 / 2 : ℝ)) / (ξ * |θ| ^ (3 / 2 : ℝ)) ^ (1 + p / 3) := by
    filter_upwards [hsmall] with θ hθ
    have ht := (time_facts hm hθ.2).1
    have hε : 0 < |θ| := abs_pos.mpr hθ.1
    rw [structureFunction_unit, integral_increment_selection_eq ht (hY _ ht) (hY₀ _ ht),
      integral_rescaled_eq (hopfLaxVelocity_periodic (t := 1 / m + θ) (hY₀per _ ht))
        (x₁ := preshockPath ψ y₁ (1 / m + θ)) (u₁ := deriv ψ y₁) hξ hε]
    simp only [hF, scaledVelocity]
  -- dominated convergence
  have hlimF : Tendsto (fun θ => ∫ X, F θ X) l (𝓝 (∫ X, |U (X + ξ) - U X| ^ p)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun X => (max K 0) ^ (p / 3) * (1 + |X|) ^ (-(2 * p / 3))) ?_ ?_ ?_ ?_
    · -- measurability
      filter_upwards [hsmall] with θ hθ
      have ht := (time_facts hm hθ.2).1
      have hu := (hY₀ _ ht).measurable ht
      refine (Measurable.indicator ?_ measurableSet_Ioc).aestronglyMeasurable
      unfold scaledVelocity
      fun_prop
    · -- the majorant
      filter_upwards [hsmall, hdom] with θ hθ hd
      have ht := (time_facts hm hθ.2).1
      refine Eventually.of_forall fun X => ?_
      have hb0 : 0 ≤ (max K 0) ^ (p / 3) * (1 + |X|) ^ (-(2 * p / 3)) := by positivity
      by_cases hXw : X ∈ Ioc (-(1 / (2 * |θ| ^ (3 / 2 : ℝ)))) (1 / (2 * |θ| ^ (3 / 2 : ℝ)))
      · simp only [hF]
        rw [indicator_of_mem hXw, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hX' : |X| ≤ 1 / (2 * Real.sqrt |θ| ^ 3) := by
          rw [← rpow_three_halves (abs_nonneg θ)]
          exact abs_le.mpr ⟨by linarith [hXw.1], hXw.2⟩
        have key := hd (Y₀ (1 / m + θ)) (hY₀ _ ht) X hX'
        have e : scaledVelocity ψ m y₁ Y₀ θ (X + ξ) - scaledVelocity ψ m y₁ Y₀ θ X =
            (Real.sqrt |θ|)⁻¹ * (hopfLaxVelocity (1 / m + θ) (Y₀ (1 / m + θ))
              (preshockPath ψ y₁ (1 / m + θ) + Real.sqrt |θ| ^ 3 * (X + ξ)) -
            hopfLaxVelocity (1 / m + θ) (Y₀ (1 / m + θ))
              (preshockPath ψ y₁ (1 / m + θ) + Real.sqrt |θ| ^ 3 * X)) := by
          unfold scaledVelocity
          rw [rpow_neg_half (abs_nonneg θ), rpow_three_halves (abs_nonneg θ)]
          ring
        rw [e]
        exact rpow_le_of_cube_mul_sq_le (abs_nonneg _) hp0 (key.trans (le_max_left K 0))
      · simp only [hF]
        rw [indicator_of_notMem hXw, norm_zero]
        exact hb0
    · exact (integrable_one_add_abs_rpow (by linarith)).const_mul _
    · -- the pointwise limit
      filter_upwards [hlim Y₀ hY₀] with X hX
      have hc0 : Tendsto (fun θ : ℝ => |θ| ^ (3 / 2 : ℝ)) l (𝓝 0) := by
        have := (continuous_abs.tendsto (0 : ℝ)).rpow_const
          (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 2))
        rw [abs_zero, Real.zero_rpow (by norm_num)] at this
        exact this.mono_left hl
      have hwin : ∀ᶠ θ in l,
          X ∈ Ioc (-(1 / (2 * |θ| ^ (3 / 2 : ℝ)))) (1 / (2 * |θ| ^ (3 / 2 : ℝ))) := by
        filter_upwards [hc0.eventually
          (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (|X| + 1)))), hl0] with θ h1 h2
        have hpos : 0 < |θ| ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr h2) _
        have h3 : |X| < 1 / (2 * |θ| ^ (3 / 2 : ℝ)) := by
          rw [lt_div_iff₀ (by positivity)]
          rw [lt_div_iff₀ (by positivity)] at h1
          nlinarith [abs_nonneg X]
        exact ⟨by linarith [neg_abs_le X], (le_abs_self X).trans h3.le⟩
      refine ((hX.abs).rpow_const (Or.inr hp0)).congr' ?_
      filter_upwards [hwin] with θ hθ
      simp only [hF]
      rw [indicator_of_mem hθ]
  exact (hlimF.const_mul (ξ ^ (-1 - p / 3))).congr' heq

/-- **Collapse of the structure functions before breaking** (`θ → 0⁻`).  For `p > 3/2`,
`ξ > 0` and every family of Hopf–Lax selections,
`S_p(ξ |θ|^{3/2}, t* + θ) / (ξ |θ|^{3/2})^{1 + p/3} → Φ_p^-(ξ)`. -/
theorem tendsto_structureFunction_before (h : PreshockSetting ψ m y₁) {Y : ℝ → ℝ → ℝ}
    (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) {p ξ : ℝ} (hp : 3 / 2 < p)
    (hξ : 0 < ξ) :
    Tendsto (fun θ => structureFunction unitMeasure
        (increment (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ)))) p (ξ * |θ| ^ (3 / 2 : ℝ)) /
        (ξ * |θ| ^ (3 / 2 : ℝ)) ^ (1 + p / 3)) (𝓝[<] 0)
      (𝓝 (collapseFn (profileMinus m (preshockCoeff ψ y₁)) p ξ)) := by
  obtain ⟨ρ, hρ, K, hK⟩ := h.exists_velocity_cube_bound_before hξ.le
  refine h.tendsto_structureFunction_of (K := K) nhdsWithin_le_nhds ?_ hp hξ ?_ ?_ hY
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact ne_of_lt hθ
  · have h1 : ∀ᶠ θ in 𝓝[<] (0 : ℝ), |θ| < ρ ^ 2 :=
      eventually_abs_lt_of_le_nhds nhdsWithin_le_nhds (by positivity)
    filter_upwards [h1, self_mem_nhdsWithin] with θ hθρ hθneg Y' hY' X hX
    have hθ0 : θ < 0 := hθneg
    have hr : 0 < Real.sqrt |θ| := Real.sqrt_pos.mpr (abs_pos.mpr hθ0.ne)
    have hrρ : Real.sqrt |θ| < ρ := by
      rw [show ρ = Real.sqrt (ρ ^ 2) from (Real.sqrt_sq hρ.le).symm]
      exact Real.sqrt_lt_sqrt (abs_nonneg θ) hθρ
    have ht : 1 / m + θ - 1 / m = -1 * Real.sqrt |θ| ^ 2 := by
      rw [Real.sq_sqrt (abs_nonneg θ), abs_of_neg hθ0]
      ring
    exact hK (Real.sqrt |θ|) (1 / m + θ) Y' X hr hrρ ht hY' hX
  · intro Y' hY'
    refine Eventually.of_forall fun X => ?_
    exact (h.tendsto_profile_before hY' (X + ξ)).sub (h.tendsto_profile_before hY' X)

/-- **Collapse of the structure functions after breaking** (`θ → 0⁺`).  For `p > 3/2`,
`ξ > 0` and every family of Hopf–Lax selections,
`S_p(ξ |θ|^{3/2}, t* + θ) / (ξ |θ|^{3/2})^{1 + p/3} → Φ_p^+(ξ)`. -/
theorem tendsto_structureFunction_after (h : PreshockSetting ψ m y₁) {Y : ℝ → ℝ → ℝ}
    (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) {p ξ : ℝ} (hp : 3 / 2 < p)
    (hξ : 0 < ξ) :
    Tendsto (fun θ => structureFunction unitMeasure
        (increment (hopfLaxVelocity (1 / m + θ) (Y (1 / m + θ)))) p (ξ * |θ| ^ (3 / 2 : ℝ)) /
        (ξ * |θ| ^ (3 / 2 : ℝ)) ^ (1 + p / 3)) (𝓝[>] 0)
      (𝓝 (collapseFn (profilePlus m (preshockCoeff ψ y₁)) p ξ)) := by
  obtain ⟨ρ, hρ, K, hK⟩ := h.exists_velocity_cube_bound_after hξ.le
  refine h.tendsto_structureFunction_of (K := K) nhdsWithin_le_nhds ?_ hp hξ ?_ ?_ hY
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    exact ne_of_gt hθ
  · have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), |θ| < ρ ^ 2 :=
      eventually_abs_lt_of_le_nhds nhdsWithin_le_nhds (by positivity)
    filter_upwards [h1, self_mem_nhdsWithin] with θ hθρ hθpos Y' hY' X hX
    have hθ0 : 0 < θ := hθpos
    have hr : 0 < Real.sqrt |θ| := Real.sqrt_pos.mpr (abs_pos.mpr hθ0.ne')
    have hrρ : Real.sqrt |θ| < ρ := by
      rw [show ρ = Real.sqrt (ρ ^ 2) from (Real.sqrt_sq hρ.le).symm]
      exact Real.sqrt_lt_sqrt (abs_nonneg θ) hθρ
    have ht : 1 / m + θ - 1 / m = 1 * Real.sqrt |θ| ^ 2 := by
      rw [Real.sq_sqrt (abs_nonneg θ), abs_of_pos hθ0]
      ring
    exact hK (Real.sqrt |θ|) (1 / m + θ) Y' X hr hrρ ht hY' hX
  · intro Y' hY'
    filter_upwards [ae_ne_real 0, ae_ne_real (-ξ)] with X hX0 hXξ
    have hXξ' : X + ξ ≠ 0 := fun h0 => hXξ (by linarith)
    exact (h.tendsto_profile_after hY' hXξ').sub (h.tendsto_profile_after hY' hX0)

end PreshockSetting

end Intermittency.Similarity
