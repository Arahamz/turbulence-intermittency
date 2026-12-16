/-
Intermittency/OneScale.lean

The Kolmogorov member of the realising family, and why its one-scale laws are not the increment
laws of a single random field.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Realization
public import Intermittency.Exponents

/-!
# One-scale statistics of the Kolmogorov realisation

For the Kolmogorov exponents `ζ_p = p / 3` the realising family of `Intermittency.Realization` is
explicit.  At every intercept `τ ≥ 0` the least dominating slope is `1 / 3`, so the profile is the
constant `ℓ^(1/3)` on `[0, 1]`, the profile moments are `M_p(ℓ) = ℓ^(p/3)`, and the bias parameter
`ℓ / M_3(ℓ)` of the sign variable equals `1`.  On the unit square the variable `X_ℓ` therefore takes
only the two values `-2 A ℓ^(1/3)` and `A ℓ^(1/3)`.

The main result, `not_k41_increment_laws`, shows that these one-scale laws are not the laws of the
increments of one random field `u`.  If `δ_ℓ u(x)` and `δ_ℓ u(x + ℓ)` both had the law of `X_ℓ`,
then `δ_{2ℓ} u(x) = δ_ℓ u(x) + δ_ℓ u(x + ℓ)` would take its values in `A ℓ^(1/3) {-4, -1, 2}`.
This set does not meet the set `A (2ℓ)^(1/3) {-2, 1}` that carries the law of `X_{2ℓ}`, because
`1 < 2^(1/3) < 2`.  Only the separations `ℓ` and `2ℓ` at one point `x` are used.  No measurability
of the field beyond almost-everywhere measurability of each `u x` is needed, and the measure need
not be a probability measure.  The realisation theorem is therefore a statement about one-scale
statistics only.

## Main results

* `sInf_dominatingSlopes_k41`, `profile_k41_of_nonneg`, `profileMoment_k41`, `bias_k41`: the
  Kolmogorov profile.
* `ae_realization_k41_mem`: the two values of the Kolmogorov realisation.
* `increment_double`: the increment over `2ℓ` is the sum of two adjacent increments over `ℓ`.
* `not_k41_increment_laws`: three increment laws at one point are incompatible.
* `not_forall_k41_increment_law`: no field has the Kolmogorov one-scale laws as increment laws.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-- For the Kolmogorov exponents the least dominating slope at every intercept `τ ≥ 0` is
`1 / 3`. -/
theorem sInf_dominatingSlopes_k41 {τ : ℝ} (hτ : 0 ≤ τ) :
    sInf (dominatingSlopes k41 τ) = 1 / 3 := by
  refine IsLeast.csInf_eq ⟨⟨by norm_num, fun p _ => ?_⟩, fun h hh => ?_⟩
  · simp only [k41]
    linarith
  · by_contra hlt
    have hd : 0 < 1 / 3 - h := by linarith [not_le.1 hlt]
    have hp : 0 ≤ (τ + 1) / (1 / 3 - h) := by positivity
    have h1 := hh.2 _ hp
    simp only [k41] at h1
    have h2 : (τ + 1) / (1 / 3 - h) / 3 - (τ + 1) / (1 / 3 - h) * h =
        (τ + 1) / (1 / 3 - h) * (1 / 3 - h) := by ring
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    linarith

/-- The Kolmogorov profile is constant on `[0, 1]`: `profile k41 ℓ u = ℓ^(1/3)`. -/
theorem profile_k41_of_nonneg {ℓ u : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    profile k41 ℓ u = ℓ ^ (1 / 3 : ℝ) := by
  have hτ : 0 ≤ Real.log u / Real.log ℓ :=
    div_nonneg_of_nonpos (Real.log_nonpos hu0 hu1) (Real.log_neg hℓ0 hℓ1).le
  have hne : (dominatingSlopes k41 (Real.log u / Real.log ℓ)).Nonempty :=
    ⟨1 / 3, by norm_num, fun p _ => by simp only [k41]; linarith⟩
  rw [profile, amplitude_of_nonempty hne, sInf_dominatingSlopes_k41 hτ]

/-- The Kolmogorov profile moments are pure powers: `M_p(ℓ) = ℓ^(p/3)`. -/
theorem profileMoment_k41 {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (p : ℝ) :
    profileMoment k41 p ℓ = ℓ ^ (p / 3) := by
  have h : EqOn (fun u => profile k41 ℓ u ^ p) (fun _ => ℓ ^ (p / 3)) (uIcc 0 1) := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    show profile k41 ℓ u ^ p = ℓ ^ (p / 3)
    rw [profile_k41_of_nonneg hℓ0 hℓ1 hu.1 hu.2, ← Real.rpow_mul hℓ0.le]
    congr 1
    ring
  rw [profileMoment, intervalIntegral.integral_congr h, intervalIntegral.integral_const]
  simp

/-- For the Kolmogorov exponents the bias parameter `ℓ / M_3(ℓ)` of the sign variable is `1`. -/
theorem bias_k41 {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) : ℓ / profileMoment k41 3 ℓ = 1 := by
  rw [profileMoment_k41 hℓ0 hℓ1, show (3 : ℝ) / 3 = 1 by norm_num, Real.rpow_one,
    div_self hℓ0.ne']

/-- With bias `1` the sign variable takes only the values `-2` (for `v ≤ 1/3`) and `1`. -/
private theorem signVariable_one {v : ℝ} (hv : v ≤ 1) :
    signVariable 1 v = if v ≤ 1 / 3 then -2 else 1 := by
  by_cases h : v ≤ 1 / 3
  · have h' : v ≤ (1 + 1) / 6 := by linarith
    simp only [signVariable, h, h', ↓reduceIte]
  · have h' : v ≤ (2 + 1) / 3 := by linarith
    simp only [signVariable, h, h', ↓reduceIte]

/-- On the unit square the Kolmogorov realisation is `A ℓ^(1/3)` times the sign variable with
bias `1`. -/
theorem realization_k41 {A ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) {z : ℝ × ℝ} (hz0 : 0 ≤ z.1)
    (hz1 : z.1 ≤ 1) : realization k41 A ℓ z = A * ℓ ^ (1 / 3 : ℝ) * signVariable 1 z.2 := by
  rw [realization, profile_k41_of_nonneg hℓ0 hℓ1 hz0 hz1, bias_k41 hℓ0 hℓ1]

/-- The complement of the unit square is a null set for `squareMeasure`. -/
private theorem squareMeasure_compl_unitSquare :
    squareMeasure (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)ᶜ = 0 := by
  have h : unitMeasure (Ioc (0 : ℝ) 1)ᶜ = 0 := by
    rw [unitMeasure, Measure.restrict_apply measurableSet_Ioc.compl, compl_inter_self,
      measure_empty]
  rw [compl_prod_eq_union]
  refine measure_union_null ?_ ?_
  · rw [squareMeasure, Measure.prod_prod, h, zero_mul]
  · rw [squareMeasure, Measure.prod_prod, h, mul_zero]

/-- **The Kolmogorov realisation takes two values**: almost surely `X_ℓ = -2 A ℓ^(1/3)` or
`X_ℓ = A ℓ^(1/3)`. -/
theorem ae_realization_k41_mem {A ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ∀ᵐ z ∂squareMeasure, realization k41 A ℓ z ∈
      ({-2 * (A * ℓ ^ (1 / 3 : ℝ)), A * ℓ ^ (1 / 3 : ℝ)} : Set ℝ) := by
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) squareMeasure_compl_unitSquare
  intro hmem
  obtain ⟨⟨h1, h2⟩, ⟨-, h4⟩⟩ := hmem
  refine hz ?_
  rw [realization_k41 hℓ0 hℓ1 h1.le h2, signVariable_one h4, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  by_cases h : z.2 ≤ 1 / 3
  · left
    simp only [h, ↓reduceIte]
    ring
  · right
    simp only [h, ↓reduceIte]
    ring

/-- Two random variables with the same law: an almost sure property of one transfers to the
other. -/
private theorem ae_mem_of_map_eq {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {Q : Measure Ω'} {f : Ω → ℝ} {g : Ω' → ℝ} (hf : AEMeasurable f P)
    (hg : AEMeasurable g Q) (hfg : P.map f = Q.map g) {S : Set ℝ} (hS : MeasurableSet S)
    (h : ∀ᵐ ω ∂Q, g ω ∈ S) : ∀ᵐ ω ∂P, f ω ∈ S := by
  have h' : ∀ᵐ y ∂Q.map g, y ∈ S := (ae_map_iff hg (p := fun y => y ∈ S) hS).2 h
  rw [← hfg] at h'
  exact (ae_map_iff hf (p := fun y => y ∈ S) hS).1 h'

/-- **Adjacent increments.**  The increment over `2ℓ` is the sum of the increments over the two
adjacent intervals of length `ℓ`: `δ_{2ℓ} u(x) = δ_ℓ u(x) + δ_ℓ u(x + ℓ)`. -/
theorem increment_double (u : ℝ → ℝ) (ℓ x : ℝ) :
    increment u (2 * ℓ) x = increment u ℓ x + increment u ℓ (x + ℓ) := by
  simp only [increment]
  rw [show x + 2 * ℓ = x + ℓ + ℓ by ring]
  ring

/-- **The Kolmogorov one-scale laws are not increment laws.**  Let `A ≠ 0`, `0 < ℓ < 1/2`, and
let `u` be a random field on any measure space whose values `u x` are almost everywhere
measurable.  Then the increments `δ_ℓ u(x)`, `δ_ℓ u(x + ℓ)` and `δ_{2ℓ} u(x)` at one point `x`
cannot have the laws of `X_ℓ`, `X_ℓ` and `X_{2ℓ}`, where `X = realization k41 A`: the sum
`δ_ℓ u(x) + δ_ℓ u(x + ℓ) = δ_{2ℓ} u(x)` would take its values in `A ℓ^(1/3) {-4, -1, 2}`, which
does not meet `A (2ℓ)^(1/3) {-2, 1}`. -/
theorem not_k41_increment_laws {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {A : ℝ}
    (hA : A ≠ 0) {u : ℝ → Ω → ℝ} (hu : ∀ x, AEMeasurable (u x) P) (x : ℝ) {ℓ : ℝ}
    (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1 / 2) :
    ¬ (P.map (fun ω => u (x + ℓ) ω - u x ω) = squareMeasure.map (realization k41 A ℓ) ∧
      P.map (fun ω => u (x + ℓ + ℓ) ω - u (x + ℓ) ω) = squareMeasure.map (realization k41 A ℓ) ∧
      P.map (fun ω => u (x + 2 * ℓ) ω - u x ω) =
        squareMeasure.map (realization k41 A (2 * ℓ))) := by
  rintro ⟨h1, h2, h3⟩
  rw [show x + ℓ + ℓ = x + 2 * ℓ by ring] at h2
  have hℓ1' : ℓ < 1 := by linarith
  have h2ℓ0 : 0 < 2 * ℓ := by positivity
  have h2ℓ1 : 2 * ℓ < 1 := by linarith
  set a := A * ℓ ^ (1 / 3 : ℝ) with ha_def
  set c := (2 : ℝ) ^ (1 / 3 : ℝ) with hc_def
  have hb : A * (2 * ℓ) ^ (1 / 3 : ℝ) = c * a := by
    rw [Real.mul_rpow (by norm_num) hℓ0.le, ha_def, hc_def]
    ring
  have ha : a ≠ 0 := mul_ne_zero hA (Real.rpow_pos_of_pos hℓ0 _).ne'
  have hc1 : 1 < c := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hc2 : c < 2 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num)
      (show (1 / 3 : ℝ) < 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hXm : AEMeasurable (realization k41 A ℓ) squareMeasure :=
    (measurable_realization A hℓ0 hℓ1'.le).aemeasurable
  have hX2m : AEMeasurable (realization k41 A (2 * ℓ)) squareMeasure :=
    (measurable_realization A h2ℓ0 h2ℓ1.le).aemeasurable
  have hS : MeasurableSet ({-2 * a, a} : Set ℝ) := (measurableSet_singleton a).insert (-2 * a)
  have hS2 : MeasurableSet ({-2 * (c * a), c * a} : Set ℝ) :=
    (measurableSet_singleton (c * a)).insert (-2 * (c * a))
  have hX : ∀ᵐ z ∂squareMeasure, realization k41 A ℓ z ∈ ({-2 * a, a} : Set ℝ) :=
    ae_realization_k41_mem hℓ0 hℓ1'
  have hX2 : ∀ᵐ z ∂squareMeasure,
      realization k41 A (2 * ℓ) z ∈ ({-2 * (c * a), c * a} : Set ℝ) := by
    have h := ae_realization_k41_mem (A := A) h2ℓ0 h2ℓ1
    rwa [hb] at h
  have e1 := ae_mem_of_map_eq ((hu _).sub (hu _)) hXm h1 hS hX
  have e2 := ae_mem_of_map_eq ((hu _).sub (hu _)) hXm h2 hS hX
  have e3 := ae_mem_of_map_eq ((hu _).sub (hu _)) hX2m h3 hS2 hX2
  have hy : (0 < a ∧ a < c * a ∧ c * a < 2 * a) ∨ (a < 0 ∧ c * a < a ∧ 2 * a < c * a) := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact Or.inr ⟨h, by nlinarith, by nlinarith⟩
    · exact Or.inl ⟨h, by nlinarith, by nlinarith⟩
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [e1, e2, e3] with ω f1 f2 f3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Pi.sub_apply] at f1 f2 f3
    rcases hy with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;> rcases f1 with f1 | f1 <;>
      rcases f2 with f2 | f2 <;> rcases f3 with f3 | f3 <;> linarith
  have hP : P = 0 := ae_eq_bot.1 (eventually_false_iff_eq_bot.1 hfalse)
  have hu1 : (squareMeasure.map (realization k41 A ℓ)) univ = 1 := by
    rw [Measure.map_apply (measurable_realization A hℓ0 hℓ1'.le) MeasurableSet.univ,
      preimage_univ, measure_univ]
  rw [← h1, hP, Measure.map_zero] at hu1
  simp at hu1

/-- **No field has the Kolmogorov one-scale laws as increment laws.**  For `c > 0` let
`X = realization k41 ((c/2)^(1/3))` be the Kolmogorov family of the realisation theorem (with
`E X_ℓ³ = -c ℓ`).  For any measure `P` and any field `u` with almost everywhere measurable values
it is false that `δ_ℓ u(x) = u(x + ℓ) - u(x)` has the law of `X_ℓ` for every `x` and every
`0 < ℓ < 1/2`. -/
theorem not_forall_k41_increment_law {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {c : ℝ} (hc : 0 < c) (u : ℝ → Ω → ℝ) (hu : ∀ x, AEMeasurable (u x) P) :
    ¬ ∀ x ℓ : ℝ, 0 < ℓ → ℓ < 1 / 2 →
      P.map (fun ω => u (x + ℓ) ω - u x ω) =
        squareMeasure.map (realization k41 ((c / 2) ^ (1 / 3 : ℝ)) ℓ) := by
  intro h
  have hA : (c / 2) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  exact not_k41_increment_laws hA hu 0 (ℓ := 1 / 8) (by norm_num) (by norm_num)
    ⟨h 0 (1 / 8) (by norm_num) (by norm_num), h (0 + 1 / 8) (1 / 8) (by norm_num) (by norm_num),
      h 0 (2 * (1 / 8)) (by norm_num) (by norm_num)⟩

end Intermittency
