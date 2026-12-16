/-
Intermittency/Burgers/SimilaritySetting.lean

The setting of the similarity analysis near the breaking time: a smooth periodic potential with
one nondegenerate point of maximum compression per period, Taylor bounds at that point, and the
Hopf–Lax functional written around the preshock.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.ShockFormation
public import Intermittency.Burgers.SimilarityProfiles

/-!
# The setting of the similarity analysis

`PreshockSetting ψ m y₁` collects the hypotheses of the similarity analysis: the potential `ψ`
is four times continuously differentiable and `1`-periodic, `u₀ = ψ'`, the compression
`-u₀'` is at most `m > 0`, it equals `m` exactly at the points `y₁ + k` (`k ∈ ℤ`), and the
nondegeneracy coefficient `b = u₀'''(y₁) / 6` (`preshockCoeff`) is positive.  The breaking time
is `1 / m` and the preshock moves along `x₁(t) = y₁ + t u₀(y₁)` (`preshockPath`).

The main tool is the *quartic gap*
`Q(s) = ψ(y₁ + s) - ψ(y₁) - u₀(y₁) s + (m / 2) s²` (`quarticGap`):

* `PreshockSetting.taylor`: `Q''(s) = 3 b s² + o(s²)`, `Q'(s) = b s³ + o(s³)` and
  `Q(s) = (b / 4) s⁴ + o(s⁴)`, uniformly for small `s`;
* `PreshockSetting.quarticGap_pos`: `Q(s) > 0` for `s ≠ 0`, and `Q` is monotone on each side of
  `0`; `PreshockSetting.exists_quarticGap_ge`: `Q(s) ≥ c s⁴` on bounded sets;
* `PreshockSetting.exists_gap`: away from `y₁ + ℤ` the compression is bounded away from `m`;
* `PreshockSetting.hopfLax_sub_eq`: the Hopf–Lax functional at time `t` and position `x`,
  measured from its value at `y₁`, equals `Q(s) - m (t - 1/m) s² / (2 t) - (x - x₁(t)) s / t`;
* `PreshockSetting.scaled_min`: hence, in the similarity variables `s = r σ`,
  `x = x₁(t) + r³ X` with `t - 1/m = e r²`, a Hopf–Lax minimiser minimises the functional
  `scaledFunctional`, which converges to the quartic `limitFunctional`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency.Similarity

/-- **The setting near a nondegenerate preshock.**  The potential `ψ` is `C⁴` and `1`-periodic,
`u₀ = ψ'`, `-m ≤ u₀'` everywhere with `m > 0`, `u₀' = -m` exactly on `y₁ + ℤ`, and
`u₀'''(y₁) > 0`. -/
structure PreshockSetting (ψ : ℝ → ℝ) (m y₁ : ℝ) : Prop where
  /-- The potential is four times continuously differentiable. -/
  contDiff : ContDiff ℝ 4 ψ
  /-- The potential is `1`-periodic. -/
  periodic : Function.Periodic ψ 1
  /-- The maximum compression is positive. -/
  m_pos : 0 < m
  /-- The compression `-u₀'` is at most `m`. -/
  neg_le : ∀ y, -m ≤ deriv (deriv ψ) y
  /-- The maximum compression is attained at `y₁`. -/
  eq_at : deriv (deriv ψ) y₁ = -m
  /-- The maximum compression is attained only on `y₁ + ℤ`. -/
  eq_only : ∀ y, deriv (deriv ψ) y = -m → ∃ k : ℤ, y = y₁ + k
  /-- Nondegeneracy: `u₀'''(y₁) > 0`. -/
  third_pos : 0 < deriv (deriv (deriv (deriv ψ))) y₁

/-- The nondegeneracy coefficient `b = u₀'''(y₁) / 6` of the preshock. -/
noncomputable def preshockCoeff (ψ : ℝ → ℝ) (y₁ : ℝ) : ℝ :=
  deriv (deriv (deriv (deriv ψ))) y₁ / 6

/-- The position `x₁(t) = y₁ + t u₀(y₁)` of the characteristic from `y₁` at time `t`. -/
noncomputable def preshockPath (ψ : ℝ → ℝ) (y₁ t : ℝ) : ℝ := y₁ + t * deriv ψ y₁

/-- The quartic gap `Q(s) = ψ(y₁ + s) - ψ(y₁) - u₀(y₁) s + (m / 2) s²`. -/
noncomputable def quarticGap (ψ : ℝ → ℝ) (m y₁ s : ℝ) : ℝ :=
  ψ (y₁ + s) - ψ y₁ - deriv ψ y₁ * s + m / 2 * s ^ 2

/-- Integration of a bound on the derivative along the segment from `0`: if `f 0 = 0` and
`|f'(r)| ≤ K |r|ⁿ` for `|r| ≤ δ`, then `|f s| ≤ K |s|ⁿ⁺¹` for `|s| ≤ δ`. -/
theorem abs_le_mul_pow_of_deriv {f f' : ℝ → ℝ} {δ K : ℝ} {n : ℕ} (hK : 0 ≤ K)
    (hf : ∀ r, |r| ≤ δ → HasDerivAt f (f' r) r) (h0 : f 0 = 0)
    (hb : ∀ r, |r| ≤ δ → |f' r| ≤ K * |r| ^ n) {s : ℝ} (hs : |s| ≤ δ) :
    |f s| ≤ K * |s| ^ (n + 1) := by
  have hmem : ∀ r ∈ uIcc 0 s, |r| ≤ |s| := by
    intro r hr
    rcases le_total 0 s with h | h
    · rw [uIcc_of_le h] at hr
      rw [abs_of_nonneg hr.1, abs_of_nonneg h]
      exact hr.2
    · rw [uIcc_of_ge h] at hr
      rw [abs_of_nonpos hr.2, abs_of_nonpos h]
      linarith [hr.1]
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (s := uIcc 0 s) (x := 0) (y := s) (C := K * |s| ^ n)
    (fun r hr => (hf r ((hmem r hr).trans hs)).hasDerivWithinAt)
    (fun r hr => by
      rw [Real.norm_eq_abs]
      exact (hb r ((hmem r hr).trans hs)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) (hmem r hr) n) hK))
    (convex_uIcc 0 s) left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at key
  calc |f s| ≤ K * |s| ^ n * |s| := key
    _ = K * |s| ^ (n + 1) := by ring

/-- The triangle inequality for two differences. -/
theorem abs_sub_sub_le (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b,
    neg_abs_le c, le_abs_self c]

namespace PreshockSetting

variable {ψ : ℝ → ℝ} {m y₁ : ℝ}

/-! ### Derivatives -/

theorem differentiable_chain (h : PreshockSetting ψ m y₁) :
    Differentiable ℝ ψ ∧ Differentiable ℝ (deriv ψ) ∧ Differentiable ℝ (deriv (deriv ψ)) ∧
      Differentiable ℝ (deriv (deriv (deriv ψ))) ∧
        Continuous (deriv (deriv (deriv (deriv ψ)))) := by
  have h4 : ContDiff ℝ (3 + 1) ψ := h.contDiff
  obtain ⟨d0, -, c3⟩ := contDiff_succ_iff_deriv.mp h4
  have c3' : ContDiff ℝ (2 + 1) (deriv ψ) := c3
  obtain ⟨d1, -, c2⟩ := contDiff_succ_iff_deriv.mp c3'
  have c2' : ContDiff ℝ (1 + 1) (deriv (deriv ψ)) := c2
  obtain ⟨d2, -, c1⟩ := contDiff_succ_iff_deriv.mp c2'
  exact ⟨d0, d1, d2, c1.differentiable one_ne_zero, c1.continuous_deriv le_rfl⟩

theorem hasDerivAt0 (h : PreshockSetting ψ m y₁) (y : ℝ) : HasDerivAt ψ (deriv ψ y) y :=
  (h.differentiable_chain.1 y).hasDerivAt

theorem hasDerivAt1 (h : PreshockSetting ψ m y₁) (y : ℝ) :
    HasDerivAt (deriv ψ) (deriv (deriv ψ) y) y :=
  (h.differentiable_chain.2.1 y).hasDerivAt

theorem hasDerivAt2 (h : PreshockSetting ψ m y₁) (y : ℝ) :
    HasDerivAt (deriv (deriv ψ)) (deriv (deriv (deriv ψ)) y) y :=
  (h.differentiable_chain.2.2.1 y).hasDerivAt

theorem hasDerivAt3 (h : PreshockSetting ψ m y₁) (y : ℝ) :
    HasDerivAt (deriv (deriv (deriv ψ))) (deriv (deriv (deriv (deriv ψ))) y) y :=
  (h.differentiable_chain.2.2.2.1 y).hasDerivAt

theorem continuous0 (h : PreshockSetting ψ m y₁) : Continuous ψ :=
  h.differentiable_chain.1.continuous

theorem continuous1 (h : PreshockSetting ψ m y₁) : Continuous (deriv ψ) :=
  h.differentiable_chain.2.1.continuous

theorem continuous2 (h : PreshockSetting ψ m y₁) : Continuous (deriv (deriv ψ)) :=
  h.differentiable_chain.2.2.1.continuous

theorem continuous4 (h : PreshockSetting ψ m y₁) :
    Continuous (deriv (deriv (deriv (deriv ψ)))) :=
  h.differentiable_chain.2.2.2.2

theorem b_pos (h : PreshockSetting ψ m y₁) : 0 < preshockCoeff ψ y₁ := by
  unfold preshockCoeff
  linarith [h.third_pos]

theorem periodic1 (h : PreshockSetting ψ m y₁) : Function.Periodic (deriv ψ) 1 := by
  intro x
  have : (fun z => ψ (z + 1)) = ψ := funext h.periodic
  rw [← deriv_comp_add_const, this]

theorem periodic2 (h : PreshockSetting ψ m y₁) : Function.Periodic (deriv (deriv ψ)) 1 := by
  intro x
  have : (fun z => deriv ψ (z + 1)) = deriv ψ := funext h.periodic1
  rw [← deriv_comp_add_const, this]

/-- `u₀''(y₁) = 0`, since `u₀'` is minimal at `y₁`. -/
theorem deriv3_eq_zero (h : PreshockSetting ψ m y₁) : deriv (deriv (deriv ψ)) y₁ = 0 := by
  have hmin : IsLocalMin (deriv (deriv ψ)) y₁ := Filter.Eventually.of_forall fun y => by
    rw [h.eq_at]
    exact h.neg_le y
  exact hmin.hasDerivAt_eq_zero (h.hasDerivAt2 y₁)

theorem exists_bound0 (h : PreshockSetting ψ m y₁) : ∃ B, ∀ x, |ψ x| ≤ B :=
  exists_abs_le_of_periodic h.continuous0 h.periodic

theorem exists_bound1 (h : PreshockSetting ψ m y₁) : ∃ B, ∀ x, |deriv ψ x| ≤ B :=
  exists_abs_le_of_periodic h.continuous1 h.periodic1

theorem exists_bound2 (h : PreshockSetting ψ m y₁) : ∃ B, ∀ x, |deriv (deriv ψ) x| ≤ B :=
  exists_abs_le_of_periodic h.continuous2 h.periodic2

/-! ### The quartic gap and its derivatives -/

/-- The derivative of the quartic gap, `Q'(s) = u₀(y₁ + s) - u₀(y₁) + m s`. -/
noncomputable def gapDeriv (ψ : ℝ → ℝ) (m y₁ s : ℝ) : ℝ := deriv ψ (y₁ + s) - deriv ψ y₁ + m * s

theorem hasDerivAt_quarticGap (h : PreshockSetting ψ m y₁) (s : ℝ) :
    HasDerivAt (quarticGap ψ m y₁) (gapDeriv ψ m y₁ s) s := by
  have h1 := (h.hasDerivAt0 (y₁ + s)).comp_const_add y₁ s
  have h2 := (hasDerivAt_id' s).const_mul (deriv ψ y₁)
  have h3 := (hasDerivAt_pow 2 s).const_mul (m / 2)
  have h4 := ((h1.sub_const (ψ y₁)).sub h2).add h3
  unfold quarticGap gapDeriv
  convert h4 using 1
  push_cast
  ring

theorem hasDerivAt_gapDeriv (h : PreshockSetting ψ m y₁) (s : ℝ) :
    HasDerivAt (gapDeriv ψ m y₁) (deriv (deriv ψ) (y₁ + s) + m) s := by
  have h1 := (h.hasDerivAt1 (y₁ + s)).comp_const_add y₁ s
  have h2 := (hasDerivAt_id' s).const_mul m
  have h4 := (h1.sub_const (deriv ψ y₁)).add h2
  unfold gapDeriv
  convert h4 using 1
  ring

theorem quarticGap_zero : quarticGap ψ m y₁ 0 = 0 := by
  simp [quarticGap]

theorem gapDeriv_zero : gapDeriv ψ m y₁ 0 = 0 := by
  simp [gapDeriv]

/-- **Taylor bounds at the preshock.**  For every `η > 0` there is `δ > 0` such that, for
`|s| ≤ δ`, `|Q''(s) - 3 b s²| ≤ η s²`, `|Q'(s) - b s³| ≤ η |s|³` and
`|Q(s) - (b / 4) s⁴| ≤ η s⁴`. -/
theorem taylor (h : PreshockSetting ψ m y₁) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s, |s| ≤ δ →
      |deriv (deriv ψ) (y₁ + s) + m - 3 * preshockCoeff ψ y₁ * s ^ 2| ≤ η * s ^ 2 ∧
      |gapDeriv ψ m y₁ s - preshockCoeff ψ y₁ * s ^ 3| ≤ η * |s| ^ 3 ∧
      |quarticGap ψ m y₁ s - preshockCoeff ψ y₁ / 4 * s ^ 4| ≤ η * s ^ 4 := by
  set b := preshockCoeff ψ y₁ with hb
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.continuousAt_iff.mp (h.continuous4.continuousAt (x := y₁)) η hη
  set δ := δ₀ / 2 with hδdef
  have hδpos : 0 < δ := by positivity
  -- the fourth derivative is close to `6 b`
  have hd4 : ∀ r, |r| ≤ δ →
      |deriv (deriv (deriv (deriv ψ))) (y₁ + r) - 6 * b| ≤ η * |r| ^ 0 := by
    intro r hr
    have hr' : dist (y₁ + r) y₁ < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left]
      linarith
    have := hδ hr'
    rw [Real.dist_eq] at this
    rw [pow_zero, mul_one, hb, preshockCoeff]
    have e : 6 * (deriv (deriv (deriv (deriv ψ))) y₁ / 6) =
        deriv (deriv (deriv (deriv ψ))) y₁ := by ring
    rw [e]
    exact this.le
  -- third derivative
  have hE3 : ∀ r, |r| ≤ δ →
      |deriv (deriv (deriv ψ)) (y₁ + r) - 6 * b * r| ≤ η * |r| ^ (0 + 1) := by
    intro r hr
    refine abs_le_mul_pow_of_deriv (f := fun r => deriv (deriv (deriv ψ)) (y₁ + r) - 6 * b * r)
      (f' := fun r => deriv (deriv (deriv (deriv ψ))) (y₁ + r) - 6 * b) hη.le
      (fun r _ => ?_) (by simp [h.deriv3_eq_zero]) hd4 hr
    have h1 := (h.hasDerivAt3 (y₁ + r)).comp_const_add y₁ r
    have h2 := (hasDerivAt_id' r).const_mul (6 * b)
    convert h1.sub h2 using 1
    ring
  -- second derivative
  have hE2 : ∀ r, |r| ≤ δ →
      |deriv (deriv ψ) (y₁ + r) + m - 3 * b * r ^ 2| ≤ η * |r| ^ (0 + 1 + 1) := by
    intro r hr
    refine abs_le_mul_pow_of_deriv (f := fun r => deriv (deriv ψ) (y₁ + r) + m - 3 * b * r ^ 2)
      (f' := fun r => deriv (deriv (deriv ψ)) (y₁ + r) - 6 * b * r) hη.le
      (fun r _ => ?_) (by simp [h.eq_at]) hE3 hr
    have h1 := (h.hasDerivAt2 (y₁ + r)).comp_const_add y₁ r
    have h2 := (hasDerivAt_pow 2 r).const_mul (3 * b)
    convert (h1.add_const m).sub h2 using 1
    push_cast
    ring
  -- first derivative
  have hE1 : ∀ r, |r| ≤ δ →
      |gapDeriv ψ m y₁ r - b * r ^ 3| ≤ η * |r| ^ (0 + 1 + 1 + 1) := by
    intro r hr
    refine abs_le_mul_pow_of_deriv (f := fun r => gapDeriv ψ m y₁ r - b * r ^ 3)
      (f' := fun r => deriv (deriv ψ) (y₁ + r) + m - 3 * b * r ^ 2) hη.le
      (fun r _ => ?_) (by simp [gapDeriv_zero]) hE2 hr
    have h2 := (hasDerivAt_pow 3 r).const_mul b
    convert (h.hasDerivAt_gapDeriv r).sub h2 using 1
    push_cast
    ring
  -- the gap itself
  have hE0 : ∀ r, |r| ≤ δ →
      |quarticGap ψ m y₁ r - b / 4 * r ^ 4| ≤ η * |r| ^ (0 + 1 + 1 + 1 + 1) := by
    intro r hr
    refine abs_le_mul_pow_of_deriv (f := fun r => quarticGap ψ m y₁ r - b / 4 * r ^ 4)
      (f' := fun r => gapDeriv ψ m y₁ r - b * r ^ 3) hη.le
      (fun r _ => ?_) (by simp [quarticGap_zero]) hE1 hr
    have h2 := (hasDerivAt_pow 4 r).const_mul (b / 4)
    convert (h.hasDerivAt_quarticGap r).sub h2 using 1
    push_cast
    ring
  refine ⟨δ, hδpos, fun s hs => ⟨?_, ?_, ?_⟩⟩
  · have := hE2 s hs
    rwa [show 0 + 1 + 1 = 2 by rfl, sq_abs] at this
  · exact hE1 s hs
  · have := hE0 s hs
    have e4 : |s| ^ 4 = s ^ 4 := by
      rw [pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 4)]
    rwa [show 0 + 1 + 1 + 1 + 1 = 4 by rfl, e4] at this

/-! ### Positivity of the quartic gap -/

theorem gapDeriv_monotone (h : PreshockSetting ψ m y₁) : Monotone (gapDeriv ψ m y₁) := by
  refine monotone_of_deriv_nonneg (fun s => (h.hasDerivAt_gapDeriv s).differentiableAt) ?_
  intro s
  rw [(h.hasDerivAt_gapDeriv s).deriv]
  linarith [h.neg_le (y₁ + s)]

/-- On an open unit interval avoiding the integers, the compression is strictly below `m`. -/
theorem deriv2_add_m_pos (h : PreshockSetting ψ m y₁) {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) :
    0 < deriv (deriv ψ) (y₁ + s) + m := by
  rcases (h.neg_le (y₁ + s)).lt_or_eq with h1 | h1
  · linarith
  · obtain ⟨k, hk⟩ := h.eq_only (y₁ + s) h1.symm
    exact absurd (by linarith : s = k) (hs k)

theorem gapDeriv_strictMonoOn (h : PreshockSetting ψ m y₁) {a : ℤ} :
    StrictMonoOn (gapDeriv ψ m y₁) (Icc (a : ℝ) (a + 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s _ => (h.hasDerivAt_gapDeriv s).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(h.hasDerivAt_gapDeriv s).deriv]
  refine h.deriv2_add_m_pos fun k hk => ?_
  have h1 : (a : ℝ) < k := hk ▸ hs.1
  have h2 : (k : ℝ) < a + 1 := hk ▸ hs.2
  have h1' : a < k := by exact_mod_cast h1
  have h2' : k < a + 1 := by exact_mod_cast h2
  omega

/-- `Q'(s) > 0` for `s > 0`. -/
theorem gapDeriv_pos (h : PreshockSetting ψ m y₁) {s : ℝ} (hs : 0 < s) :
    0 < gapDeriv ψ m y₁ s := by
  have hsm := h.gapDeriv_strictMonoOn (a := 0)
  push_cast at hsm
  rcases le_or_gt s 1 with h1 | h1
  · have := hsm ⟨le_rfl, by norm_num⟩ ⟨hs.le, by linarith⟩ hs
    rwa [gapDeriv_zero] at this
  · have := hsm ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ zero_lt_one
    rw [gapDeriv_zero] at this
    exact this.trans_le (h.gapDeriv_monotone h1.le)

/-- `Q'(s) < 0` for `s < 0`. -/
theorem gapDeriv_neg (h : PreshockSetting ψ m y₁) {s : ℝ} (hs : s < 0) :
    gapDeriv ψ m y₁ s < 0 := by
  have hsm := h.gapDeriv_strictMonoOn (a := -1)
  push_cast at hsm
  rcases le_or_gt (-1) s with h1 | h1
  · have := hsm ⟨h1, by linarith⟩ ⟨by norm_num, by norm_num⟩ hs
    rwa [gapDeriv_zero] at this
  · have := hsm ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (-1 : ℝ) < 0)
    rw [gapDeriv_zero] at this
    exact (h.gapDeriv_monotone h1.le).trans_lt this

theorem quarticGap_strictMonoOn (h : PreshockSetting ψ m y₁) :
    StrictMonoOn (quarticGap ψ m y₁) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun s _ => (h.hasDerivAt_quarticGap s).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Ici] at hs
  rw [(h.hasDerivAt_quarticGap s).deriv]
  exact h.gapDeriv_pos hs

theorem quarticGap_strictAntiOn (h : PreshockSetting ψ m y₁) :
    StrictAntiOn (quarticGap ψ m y₁) (Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0)
    (fun s _ => (h.hasDerivAt_quarticGap s).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Iic] at hs
  rw [(h.hasDerivAt_quarticGap s).deriv]
  exact h.gapDeriv_neg hs

/-- **The quartic gap is positive away from `0`.** -/
theorem quarticGap_pos (h : PreshockSetting ψ m y₁) {s : ℝ} (hs : s ≠ 0) :
    0 < quarticGap ψ m y₁ s := by
  rcases hs.lt_or_gt with hs | hs
  · have := h.quarticGap_strictAntiOn (show s ∈ Iic (0 : ℝ) from hs.le)
      (show (0 : ℝ) ∈ Iic (0 : ℝ) from le_rfl) hs
    rwa [quarticGap_zero] at this
  · have := h.quarticGap_strictMonoOn (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl)
      (show s ∈ Ici (0 : ℝ) from hs.le) hs
    rwa [quarticGap_zero] at this

theorem quarticGap_nonneg (h : PreshockSetting ψ m y₁) (s : ℝ) : 0 ≤ quarticGap ψ m y₁ s := by
  rcases eq_or_ne s 0 with hs | hs
  · rw [hs, quarticGap_zero]
  · exact (h.quarticGap_pos hs).le

/-- **Quartic lower bound on bounded sets**: for every `S₀ > 0` there is `c > 0` with
`Q(s) ≥ c s⁴` for `|s| ≤ S₀`. -/
theorem exists_quarticGap_ge (h : PreshockSetting ψ m y₁) {S₀ : ℝ} (hS : 0 < S₀) :
    ∃ c > 0, ∀ s, |s| ≤ S₀ → c * s ^ 4 ≤ quarticGap ψ m y₁ s := by
  have hb := h.b_pos
  obtain ⟨δ, hδ, hT⟩ := h.taylor (η := preshockCoeff ψ y₁ / 8) (by positivity)
  set q₀ := min (quarticGap ψ m y₁ δ) (quarticGap ψ m y₁ (-δ)) with hq₀
  have hq₀pos : 0 < q₀ :=
    lt_min (h.quarticGap_pos hδ.ne') (h.quarticGap_pos (by linarith))
  refine ⟨min (preshockCoeff ψ y₁ / 8) (q₀ / S₀ ^ 4), lt_min (by positivity) (by positivity),
    fun s hs => ?_⟩
  rcases le_or_gt |s| δ with h1 | h1
  · have := (hT s h1).2.2
    have e := (abs_le.mp this).1
    have : preshockCoeff ψ y₁ / 8 * s ^ 4 ≤ quarticGap ψ m y₁ s := by
      nlinarith [pow_two_nonneg (s ^ 2)]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans this
  · have hq : q₀ ≤ quarticGap ψ m y₁ s := by
      rcases le_or_gt 0 s with h2 | h2
      · rw [abs_of_nonneg h2] at h1
        exact (min_le_left _ _).trans (h.quarticGap_strictMonoOn.le_iff_le
          (show δ ∈ Ici (0 : ℝ) from hδ.le) (show s ∈ Ici (0 : ℝ) from h2) |>.mpr h1.le)
      · rw [abs_of_neg h2] at h1
        exact (min_le_right _ _).trans (h.quarticGap_strictAntiOn.le_iff_ge
          (show -δ ∈ Iic (0 : ℝ) by simp only [mem_Iic]; linarith)
          (show s ∈ Iic (0 : ℝ) from h2.le) |>.mpr (by linarith))
    have hs4 : s ^ 4 ≤ S₀ ^ 4 := by
      have e4 : s ^ 4 = |s| ^ 4 := by
        rw [pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s ^ 4)]
      rw [e4]
      exact pow_le_pow_left₀ (abs_nonneg s) hs 4
    have : q₀ / S₀ ^ 4 * s ^ 4 ≤ q₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hs4 hq₀pos.le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (this.trans hq)

/-- **Uniform gap away from the preshock**: for `0 < r ≤ 1/2` there is `η > 0` such that
`u₀'(z) + m ≥ η` whenever `z` is at distance at least `r` from every point of `y₁ + ℤ`. -/
theorem exists_gap (h : PreshockSetting ψ m y₁) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    ∃ η > 0, ∀ z, (∀ k : ℤ, r ≤ |z - (y₁ + k)|) → η ≤ deriv (deriv ψ) z + m := by
  have hne : (Icc r (1 - r)).Nonempty := ⟨r, le_rfl, by linarith⟩
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_Icc (a := r) (b := 1 - r)).exists_isMinOn hne
    (f := fun w => deriv (deriv ψ) (y₁ + w) + m)
    ((h.continuous2.comp (continuous_const.add continuous_id)).add continuous_const).continuousOn
  refine ⟨deriv (deriv ψ) (y₁ + w₀) + m, ?_, fun z hz => ?_⟩
  · refine h.deriv2_add_m_pos fun k hk => ?_
    have h1 : (0 : ℝ) < k := by rw [← hk]; linarith [hw₀.1]
    have h2 : (k : ℝ) < 1 := by rw [← hk]; linarith [hw₀.2]
    have h1' : 0 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  · set w := Int.fract (z - y₁) with hw
    have hz1 := hz ⌊z - y₁⌋
    have hz2 := hz (⌊z - y₁⌋ + 1)
    have e1 : z - (y₁ + ⌊z - y₁⌋) = w := by rw [hw, ← Int.self_sub_floor]; ring
    have e2 : z - (y₁ + ((⌊z - y₁⌋ + 1 : ℤ) : ℝ)) = w - 1 := by
      rw [hw, ← Int.self_sub_floor]; push_cast; ring
    rw [e1, abs_of_nonneg (Int.fract_nonneg _)] at hz1
    rw [e2, abs_of_neg (by linarith [Int.fract_lt_one (z - y₁)])] at hz2
    have hwI : w ∈ Icc r (1 - r) := ⟨hz1, by linarith⟩
    have hper : deriv (deriv ψ) z = deriv (deriv ψ) (y₁ + w) := by
      have := h.periodic2.int_mul ⌊z - y₁⌋ (y₁ + w)
      rw [mul_one] at this
      rw [← this]
      congr 1
      rw [hw, ← Int.self_sub_floor]
      ring
    rw [hper]
    exact hmin hwI

/-! ### The Hopf–Lax functional around the preshock -/

/-- **The Hopf–Lax functional around the preshock.**  For `t ≠ 0`, the Hopf–Lax functional at
`y₁ + s`, measured from its value at `y₁`, is
`Q(s) - m (t - 1/m) s² / (2 t) - (x - x₁(t)) s / t`. -/
theorem hopfLax_sub_eq (h : PreshockSetting ψ m y₁) {t : ℝ} (ht : t ≠ 0) (x s : ℝ) :
    (ψ (y₁ + s) + (x - (y₁ + s)) ^ 2 / (2 * t)) - (ψ y₁ + (x - y₁) ^ 2 / (2 * t)) =
      quarticGap ψ m y₁ s - m * (t - 1 / m) / (2 * t) * s ^ 2 -
        (x - preshockPath ψ y₁ t) / t * s := by
  have hm := h.m_pos.ne'
  unfold quarticGap preshockPath
  field_simp
  ring

/-- The Hopf–Lax functional in the similarity variables:
`V(τ) = Q(r τ) / r⁴ - m e τ² / (2 t) - X τ / t`. -/
noncomputable def scaledFunctional (ψ : ℝ → ℝ) (m y₁ r t e X τ : ℝ) : ℝ :=
  quarticGap ψ m y₁ (r * τ) / r ^ 4 - m * e / (2 * t) * τ ^ 2 - X / t * τ

/-- The limit of the scaled functional: `W(τ) = (b / 4) τ⁴ - m² e τ² / 2 - m X τ`. -/
noncomputable def limitFunctional (m b e X τ : ℝ) : ℝ :=
  b / 4 * τ ^ 4 - m ^ 2 * e / 2 * τ ^ 2 - m * X * τ

/-- **Minimisers in the similarity variables.**  Let `t > 0`, `r > 0`, `t - 1/m = e r²`, and let
`y` minimise the Hopf–Lax functional at `x = x₁(t) + r³ X`.  Then `σ = (y - y₁) / r` minimises
the scaled functional. -/
theorem scaled_min (h : PreshockSetting ψ m y₁) {t r e X y : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hθ : t - 1 / m = e * r ^ 2)
    (hy : ∀ z, ψ y + (preshockPath ψ y₁ t + r ^ 3 * X - y) ^ 2 / (2 * t) ≤
      ψ z + (preshockPath ψ y₁ t + r ^ 3 * X - z) ^ 2 / (2 * t)) (τ : ℝ) :
    scaledFunctional ψ m y₁ r t e X ((y - y₁) / r) ≤ scaledFunctional ψ m y₁ r t e X τ := by
  set x := preshockPath ψ y₁ t + r ^ 3 * X with hx
  have h1 := hy (y₁ + r * τ)
  have e1 := h.hopfLax_sub_eq ht.ne' x (r * τ)
  have e2 := h.hopfLax_sub_eq ht.ne' x (y - y₁)
  rw [add_sub_cancel] at e2
  have hxx : x - preshockPath ψ y₁ t = r ^ 3 * X := by rw [hx]; ring
  rw [hθ, hxx] at e1 e2
  have key : quarticGap ψ m y₁ (y - y₁) - m * (e * r ^ 2) / (2 * t) * (y - y₁) ^ 2 -
      r ^ 3 * X / t * (y - y₁) ≤
      quarticGap ψ m y₁ (r * τ) - m * (e * r ^ 2) / (2 * t) * (r * τ) ^ 2 -
      r ^ 3 * X / t * (r * τ) := by
    rw [← e1, ← e2]
    linarith
  have hr4 : 0 < r ^ 4 := by positivity
  unfold scaledFunctional
  have ey : r * ((y - y₁) / r) = y - y₁ := by field_simp
  rw [ey]
  have lhs : quarticGap ψ m y₁ (y - y₁) / r ^ 4 - m * e / (2 * t) * ((y - y₁) / r) ^ 2 -
      X / t * ((y - y₁) / r) =
      (quarticGap ψ m y₁ (y - y₁) - m * (e * r ^ 2) / (2 * t) * (y - y₁) ^ 2 -
        r ^ 3 * X / t * (y - y₁)) / r ^ 4 := by
    field_simp
  have rhs : quarticGap ψ m y₁ (r * τ) / r ^ 4 - m * e / (2 * t) * τ ^ 2 - X / t * τ =
      (quarticGap ψ m y₁ (r * τ) - m * (e * r ^ 2) / (2 * t) * (r * τ) ^ 2 -
        r ^ 3 * X / t * (r * τ)) / r ^ 4 := by
    field_simp
  rw [lhs, rhs]
  exact div_le_div_of_nonneg_right key hr4.le

/-- **Quadratic growth of the limit functional** at a critical point `σ*`
(`b σ*³ - e m² σ* = m X`): `W(τ) - W(σ*) ≥ (b σ*² - e m²) (τ - σ*)² / 2`. -/
theorem limitFunctional_growth {m b e X σs : ℝ} (hb : 0 < b)
    (hσ : b * σs ^ 3 - e * m ^ 2 * σs = m * X) (τ : ℝ) :
    (b * σs ^ 2 - e * m ^ 2) / 2 * (τ - σs) ^ 2 ≤
      limitFunctional m b e X τ - limitFunctional m b e X σs := by
  have e1 : limitFunctional m b e X τ - limitFunctional m b e X σs =
      (τ - σs) ^ 2 / 4 * (b * (τ + σs) ^ 2 + 2 * b * σs ^ 2 - 2 * e * m ^ 2) := by
    unfold limitFunctional
    have : m * X = b * σs ^ 3 - e * m ^ 2 * σs := hσ.symm
    have e2 : m * X * τ = (b * σs ^ 3 - e * m ^ 2 * σs) * τ := by rw [this]
    have e3 : m * X * σs = (b * σs ^ 3 - e * m ^ 2 * σs) * σs := by rw [this]
    rw [e2, e3]
    ring
  rw [e1]
  have : 0 ≤ (τ - σs) ^ 2 / 4 * (b * (τ + σs) ^ 2) := by positivity
  nlinarith

/-- **The scaled functional is close to its limit.**  If `|r τ| ≤ δ` with `δ` from `taylor` for
`η`, `|e| = 1` and `t > 0`, then
`|V(τ) - W(τ)| ≤ η τ⁴ + (m / 2) |1/t - m| τ² + |X| |1/t - m| |τ|`. -/
theorem abs_scaledFunctional_sub_le (h : PreshockSetting ψ m y₁) {η δ r t e X τ : ℝ}
    (hT : ∀ s, |s| ≤ δ →
      |quarticGap ψ m y₁ s - preshockCoeff ψ y₁ / 4 * s ^ 4| ≤ η * s ^ 4)
    (hr : 0 < r) (ht : 0 < t) (he : |e| = 1) (hrτ : |r * τ| ≤ δ) :
    |scaledFunctional ψ m y₁ r t e X τ - limitFunctional m (preshockCoeff ψ y₁) e X τ| ≤
      η * τ ^ 4 + m / 2 * |1 / t - m| * τ ^ 2 + |X| * |1 / t - m| * |τ| := by
  have hm := h.m_pos
  have hr4 : 0 < r ^ 4 := by positivity
  have h1 : |quarticGap ψ m y₁ (r * τ) / r ^ 4 - preshockCoeff ψ y₁ / 4 * τ ^ 4| ≤ η * τ ^ 4 := by
    have := hT (r * τ) hrτ
    have e : quarticGap ψ m y₁ (r * τ) / r ^ 4 - preshockCoeff ψ y₁ / 4 * τ ^ 4 =
        (quarticGap ψ m y₁ (r * τ) - preshockCoeff ψ y₁ / 4 * (r * τ) ^ 4) / r ^ 4 := by
      field_simp
    rw [e, abs_div, abs_of_pos hr4, div_le_iff₀ hr4]
    calc _ ≤ η * (r * τ) ^ 4 := this
      _ = η * τ ^ 4 * r ^ 4 := by ring
  have h2 : |m * e / (2 * t) * τ ^ 2 - m ^ 2 * e / 2 * τ ^ 2| = m / 2 * |1 / t - m| * τ ^ 2 := by
    have e : m * e / (2 * t) * τ ^ 2 - m ^ 2 * e / 2 * τ ^ 2 =
        e * (m / 2 * (1 / t - m) * τ ^ 2) := by
      field_simp
    rw [e, abs_mul, he, one_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg τ),
      abs_of_pos (by positivity : 0 < m / 2)]
  have h3 : |X / t * τ - m * X * τ| = |X| * |1 / t - m| * |τ| := by
    have e : X / t * τ - m * X * τ = X * (1 / t - m) * τ := by
      field_simp
    rw [e, abs_mul, abs_mul]
  unfold scaledFunctional limitFunctional
  have e : quarticGap ψ m y₁ (r * τ) / r ^ 4 - m * e / (2 * t) * τ ^ 2 - X / t * τ -
      (preshockCoeff ψ y₁ / 4 * τ ^ 4 - m ^ 2 * e / 2 * τ ^ 2 - m * X * τ) =
      (quarticGap ψ m y₁ (r * τ) / r ^ 4 - preshockCoeff ψ y₁ / 4 * τ ^ 4) -
        (m * e / (2 * t) * τ ^ 2 - m ^ 2 * e / 2 * τ ^ 2) - (X / t * τ - m * X * τ) := by ring
  rw [e]
  refine (abs_sub_sub_le _ _ _).trans ?_
  rw [h2, h3]
  linarith

end PreshockSetting

end Intermittency.Similarity
