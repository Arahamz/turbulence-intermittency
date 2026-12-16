/-
Intermittency/PowerLaws.lean

Exact power laws at two separations with common prefactors force a real-analytic exponent
function, which therefore has neither a corner nor a plateau at positive orders.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib

/-!
# Exact power laws and analytic exponents

The exponents of the realisation theorem are logarithmic limits, and they can have corners and
plateaux.  Exact power laws impose more.  Suppose that the absolute moments of two random
variables `X` and `X'` follow exact power laws at two separations `0 < ℓ < ℓ'` with the same
prefactors `A p > 0`:

  `∫ |X|^p = A p ℓ ^ ζ p`  and  `∫ |X'|^p = A p ℓ' ^ ζ p`  for every `p > 0`.

* `analyticOnNhd_integral_abs_rpow`: if `|X|^p` is integrable for every `p > 0`, the function
  `p ↦ ∫ |X|^p` is real-analytic on `(0, ∞)`.  On the set `{X ≠ 0}` the integrand is
  `exp (p log |X|)`, so this function is the moment-generating function of `log |X|` there.
* `analyticOnNhd_of_exact_power_laws`: `ζ` is real-analytic on `(0, ∞)`, because
  `ζ p = (log ∫ |X'|^p - log ∫ |X|^p) / (log ℓ' - log ℓ)`.
* `differentiableAt_of_exact_power_laws`, `not_eqOn_min_one_of_exact_power_laws`: `ζ` has no
  corner at a positive order; in particular it does not agree with the Burgers exponents
  `min p 1` on `(0, ∞)`.
* `eq_of_eqOn_Icc_of_exact_power_laws`: if `ζ` is constant on an interval `[a, b]` with
  `0 < a < b`, it is constant on `(0, ∞)` (identity theorem).

The variables need not be bounded, nonzero or defined on probability spaces: the positivity of
the prescribed moments already makes every `|X|^p` with `p > 0` integrable, with positive
integral.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- **The absolute moments are real-analytic in the order.**  If `|X|^p` is integrable for every
`p > 0`, then `p ↦ ∫ |X|^p` is real-analytic on `(0, ∞)`.  No boundedness and no finiteness of
the measure are needed.  On `{X ≠ 0}` the integrand is `exp (p log |X|)`, so the function is the
moment-generating function of `log |X|` with respect to the restriction of the measure to
`{X ≠ 0}`. -/
theorem analyticOnNhd_integral_abs_rpow {μ : Measure Ω} {X : Ω → ℝ}
    (hint : ∀ p : ℝ, 0 < p → Integrable (fun ω => |X ω| ^ p) μ) :
    AnalyticOnNhd ℝ (fun p : ℝ => ∫ ω, |X ω| ^ p ∂μ) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun ω => |X ω|) μ := by
    simpa only [Real.rpow_one] using (hint 1 one_pos).aestronglyMeasurable
  have hs : NullMeasurableSet {ω | X ω ≠ 0} μ := by
    have e : {ω | X ω ≠ 0} = (fun ω => |X ω|) ⁻¹' {0}ᶜ := by
      ext ω
      simp
    rw [e]
    exact hmeas.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0).compl
  have hexp : ∀ p : ℝ, ∀ ω ∈ {ω | X ω ≠ 0}, |X ω| ^ p = Real.exp (p * Real.log |X ω|) :=
    fun p ω hω => by rw [Real.rpow_def_of_pos (abs_pos.mpr hω), mul_comm]
  have hEq : ∀ p : ℝ, p ≠ 0 → ∫ ω, |X ω| ^ p ∂μ =
      ProbabilityTheory.mgf (fun ω => Real.log |X ω|) (μ.restrict {ω | X ω ≠ 0}) p := by
    intro p hp
    have h1 : ∫ ω in {ω | X ω ≠ 0}, |X ω| ^ p ∂μ = ∫ ω, |X ω| ^ p ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω => by
        have h0 : X ω = 0 := by simpa using hω
        rw [h0, abs_zero, Real.zero_rpow hp]
    rw [← h1, setIntegral_congr_fun₀ hs (hexp p)]
    rfl
  have hsub : Ioi (0 : ℝ) ⊆ interior (ProbabilityTheory.integrableExpSet
      (fun ω => Real.log |X ω|) (μ.restrict {ω | X ω ≠ 0})) := by
    refine isOpen_Ioi.subset_interior_iff.mpr fun p hp => ?_
    show Integrable (fun ω => Real.exp (p * Real.log |X ω|)) (μ.restrict {ω | X ω ≠ 0})
    refine (hint p hp).restrict.congr ?_
    filter_upwards [ae_restrict_mem₀ hs] with ω hω
    exact hexp p ω hω
  intro p hp
  refine (ProbabilityTheory.analyticAt_mgf (hsub hp)).congr ?_
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < p from hp)] with q hq
  exact (hEq q (mem_Ioi.mp hq).ne').symm

/-- **Exact power laws force analytic exponents.**  Let `0 < ℓ < ℓ'` and `A, ζ : ℝ → ℝ` with
`A p > 0` for `p > 0`.  If `X` and `X'` satisfy the exact power laws
`∫ |X|^p ∂μ = A p ℓ ^ ζ p` and `∫ |X'|^p ∂μ' = A p ℓ' ^ ζ p` for every `p > 0`, then `ζ` is
real-analytic on `(0, ∞)`.  The hypotheses that `X` and `X'` are bounded and not almost surely
zero, and that `μ` and `μ'` are probability measures, are not needed. -/
theorem analyticOnNhd_of_exact_power_laws {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → ℝ}
    {X' : Ω' → ℝ} {ℓ ℓ' : ℝ} {A ζ : ℝ → ℝ} (hℓ : 0 < ℓ) (hℓℓ' : ℓ < ℓ')
    (hA : ∀ p, 0 < p → 0 < A p)
    (hX : ∀ p, 0 < p → ∫ ω, |X ω| ^ p ∂μ = A p * ℓ ^ ζ p)
    (hX' : ∀ p, 0 < p → ∫ ω, |X' ω| ^ p ∂μ' = A p * ℓ' ^ ζ p) :
    AnalyticOnNhd ℝ ζ (Ioi 0) := by
  have hℓ' : 0 < ℓ' := hℓ.trans hℓℓ'
  have hpos : ∀ p : ℝ, 0 < p → 0 < ∫ ω, |X ω| ^ p ∂μ := fun p hp => by
    rw [hX p hp]
    exact mul_pos (hA p hp) (Real.rpow_pos_of_pos hℓ _)
  have hpos' : ∀ p : ℝ, 0 < p → 0 < ∫ ω, |X' ω| ^ p ∂μ' := fun p hp => by
    rw [hX' p hp]
    exact mul_pos (hA p hp) (Real.rpow_pos_of_pos hℓ' _)
  have hF := analyticOnNhd_integral_abs_rpow fun p hp =>
    Integrable.of_integral_ne_zero (hpos p hp).ne'
  have hF' := analyticOnNhd_integral_abs_rpow fun p hp =>
    Integrable.of_integral_ne_zero (hpos' p hp).ne'
  have hlog : Real.log ℓ' - Real.log ℓ ≠ 0 := (sub_pos.mpr (Real.log_lt_log hℓ hℓℓ')).ne'
  have key : ∀ p : ℝ, 0 < p → ζ p = (Real.log (∫ ω, |X' ω| ^ p ∂μ') -
      Real.log (∫ ω, |X ω| ^ p ∂μ)) / (Real.log ℓ' - Real.log ℓ) := fun p hp => by
    rw [hX p hp, hX' p hp, Real.log_mul (hA p hp).ne' (Real.rpow_pos_of_pos hℓ' _).ne',
      Real.log_mul (hA p hp).ne' (Real.rpow_pos_of_pos hℓ _).ne', Real.log_rpow hℓ',
      Real.log_rpow hℓ, eq_div_iff hlog]
    ring
  intro p hp
  have hp' : (0 : ℝ) < p := hp
  have han : AnalyticAt ℝ (fun q : ℝ => (Real.log (∫ ω, |X' ω| ^ q ∂μ') -
      Real.log (∫ ω, |X ω| ^ q ∂μ)) / (Real.log ℓ' - Real.log ℓ)) p :=
    (((hF' p hp).log (hpos' p hp')).sub ((hF p hp).log (hpos p hp'))).div_const
  refine han.congr ?_
  filter_upwards [Ioi_mem_nhds hp'] with q hq
  exact (key q hq).symm

/-- Under exact power laws (as in `analyticOnNhd_of_exact_power_laws`), `ζ` is differentiable at
every positive order. -/
theorem differentiableAt_of_exact_power_laws {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → ℝ}
    {X' : Ω' → ℝ} {ℓ ℓ' : ℝ} {A ζ : ℝ → ℝ} (hℓ : 0 < ℓ) (hℓℓ' : ℓ < ℓ')
    (hA : ∀ p, 0 < p → 0 < A p)
    (hX : ∀ p, 0 < p → ∫ ω, |X ω| ^ p ∂μ = A p * ℓ ^ ζ p)
    (hX' : ∀ p, 0 < p → ∫ ω, |X' ω| ^ p ∂μ' = A p * ℓ' ^ ζ p) {p : ℝ} (hp : 0 < p) :
    DifferentiableAt ℝ ζ p :=
  (analyticOnNhd_of_exact_power_laws hℓ hℓℓ' hA hX hX' p hp).differentiableAt

/-- The Burgers exponent function `min p 1` has a corner at `p = 1`. -/
private theorem not_differentiableAt_min_one : ¬ DifferentiableAt ℝ (fun p : ℝ => min p 1) 1 := by
  intro hd
  have h1 : HasDerivWithinAt (fun p : ℝ => min p 1) 0 (Ici 1) 1 :=
    (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr_of_mem
      (fun x hx => min_eq_right (mem_Ici.mp hx)) (mem_Ici.mpr le_rfl)
  have h2 : HasDerivWithinAt (fun p : ℝ => min p 1) 1 (Iic 1) 1 :=
    (hasDerivWithinAt_id (1 : ℝ) (Iic 1)).congr_of_mem
      (fun x hx => min_eq_left (mem_Iic.mp hx)) (mem_Iic.mpr le_rfl)
  have e1 := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h1
  have e2 := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h2
  rw [e1] at e2
  exact zero_ne_one e2

/-- **No corner.**  Under exact power laws (as in `analyticOnNhd_of_exact_power_laws`), the
exponent function does not agree with the Burgers exponents `min p 1` on `(0, ∞)`. -/
theorem not_eqOn_min_one_of_exact_power_laws {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → ℝ}
    {X' : Ω' → ℝ} {ℓ ℓ' : ℝ} {A ζ : ℝ → ℝ} (hℓ : 0 < ℓ) (hℓℓ' : ℓ < ℓ')
    (hA : ∀ p, 0 < p → 0 < A p)
    (hX : ∀ p, 0 < p → ∫ ω, |X ω| ^ p ∂μ = A p * ℓ ^ ζ p)
    (hX' : ∀ p, 0 < p → ∫ ω, |X' ω| ^ p ∂μ' = A p * ℓ' ^ ζ p) :
    ¬ EqOn ζ (fun p => min p 1) (Ioi 0) := by
  intro heq
  apply not_differentiableAt_min_one
  refine (differentiableAt_of_exact_power_laws hℓ hℓℓ' hA hX hX' one_pos).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with q hq
  exact (heq hq).symm

/-- **No plateau.**  Under exact power laws (as in `analyticOnNhd_of_exact_power_laws`), if `ζ`
is constant on an interval `[a, b]` with `0 < a < b`, then it takes the same value at every
positive order. -/
theorem eq_of_eqOn_Icc_of_exact_power_laws {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → ℝ}
    {X' : Ω' → ℝ} {ℓ ℓ' : ℝ} {A ζ : ℝ → ℝ} (hℓ : 0 < ℓ) (hℓℓ' : ℓ < ℓ')
    (hA : ∀ p, 0 < p → 0 < A p)
    (hX : ∀ p, 0 < p → ∫ ω, |X ω| ^ p ∂μ = A p * ℓ ^ ζ p)
    (hX' : ∀ p, 0 < p → ∫ ω, |X' ω| ^ p ∂μ' = A p * ℓ' ^ ζ p) {a b c : ℝ} (ha : 0 < a)
    (hab : a < b) (hconst : ∀ p ∈ Icc a b, ζ p = c) {p : ℝ} (hp : 0 < p) : ζ p = c := by
  have hmid : (a + b) / 2 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
  have han := analyticOnNhd_of_exact_power_laws hℓ hℓℓ' hA hX hX'
  have heq := han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := c))
    isPreconnected_Ioi hmid ?_
  · exact heq (mem_Ioi.mpr hp)
  · filter_upwards [Icc_mem_nhds (show a < (a + b) / 2 by linarith)
      (show (a + b) / 2 < b by linarith)] with q hq
    exact hconst q hq

end Intermittency
