/-
Intermittency/Scaling.lean

Scaling exponents defined as logarithmic limits, and the rules for computing them
(uniqueness, products and quotients, powers, comparison, bounds with a logarithmic factor,
finite sums of powers).

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib

/-!
# Scaling exponents

The physicists' statement "`f ℓ` scales like `ℓ ^ ζ` as `ℓ → 0`" is made precise by
`Intermittency.HasScalingExponent f ζ`, which says that the logarithmic slope
`log (f ℓ) / log ℓ` converges to `ζ` as `ℓ → 0⁺`.

This is a *logarithmic* scaling exponent: for eventually positive `f` it means exactly
`f ℓ = ℓ ^ (ζ + o(1))` (see `HasScalingExponent.eventually_le_rpow`,
`HasScalingExponent.eventually_rpow_le` and `hasScalingExponent_of_forall_bounds`).  It is weaker
than `f ℓ ≍ ℓ ^ ζ`: logarithmic corrections such as `ℓ ^ ζ * |log ℓ| ^ 100` are allowed.

Three conventions of Lean's real numbers must be kept in mind when reading statements:
`Real.log 0 = 0` (so the zero function has exponent `0`), `Real.log (-x) = Real.log x`, and the
Bochner integral of a non-integrable function is `0`.  For this reason the theorems about
structure functions carry explicit integrability and positivity hypotheses.

This file develops the elementary calculus of scaling exponents:

* `hasScalingExponent_rpow`: a pure power law `ℓ ^ a` has exponent `a`;
* `hasScalingExponent_of_bounds`: two-sided bounds `c ℓ^a ≤ f ℓ ≤ C ℓ^a` give exponent `a`;
* `HasScalingExponent.le_of_le`: comparison of exponents;
* `HasScalingExponent.mul`, `HasScalingExponent.rpow_const`: algebra of exponents;
* `HasScalingExponent.tendsto_atTop_of_neg`: a nonnegative quantity with negative exponent
  blows up at small scales;
* `hasScalingExponent_add_rpow`, `hasScalingExponent_sum_rpow`: a nonempty finite sum of power
  laws with strictly positive coefficients scales with the smallest exponent;
* `hasScalingExponent_of_bounds_log`: logarithmic corrections do not change the exponent.
-/

@[expose] public section

open Filter Topology Set

namespace Intermittency

/-- `f` has small-scale (logarithmic) scaling exponent `ζ`: the logarithmic quotient
`log (f ℓ) / log ℓ` tends to `ζ` as `ℓ → 0⁺`.  For eventually positive `f` this is equivalent to
`f ℓ = ℓ ^ (ζ + o(1))`.  Lean's logarithm is total (`Real.log 0 = 0`,
`Real.log (-x) = Real.log x`), so the definition also admits zero and negative values of `f`:
the zero function has exponent `0`, and `ℓ ↦ -ℓ ^ 2` has exponent `2`.  Statements with a
physical interpretation therefore carry positivity hypotheses. -/
def HasScalingExponent (f : ℝ → ℝ) (ζ : ℝ) : Prop :=
  Tendsto (fun ℓ => Real.log (f ℓ) / Real.log ℓ) (𝓝[>] 0) (𝓝 ζ)

/-- Small positive scales: eventually `0 < ℓ < 1`. -/
theorem eventually_small : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, 0 < ℓ ∧ ℓ < 1 :=
  Ioo_mem_nhdsGT zero_lt_one

/-- Small positive scales: eventually `0 < ℓ < δ` for any `δ > 0`. -/
theorem eventually_lt_of_pos {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, 0 < ℓ ∧ ℓ < δ :=
  Ioo_mem_nhdsGT hδ

/-- At small positive scales `log ℓ < 0`. -/
theorem eventually_log_neg : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, Real.log ℓ < 0 :=
  eventually_small.mono fun _ h => Real.log_neg h.1 h.2

/-- `c / log ℓ → 0` as `ℓ → 0⁺`. -/
theorem tendsto_const_div_log (c : ℝ) :
    Tendsto (fun ℓ : ℝ => c / Real.log ℓ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero

/-- `a + c / log ℓ → a` as `ℓ → 0⁺`. -/
theorem tendsto_add_const_div_log (a c : ℝ) :
    Tendsto (fun ℓ : ℝ => a + c / Real.log ℓ) (𝓝[>] 0) (𝓝 a) := by
  simpa using (tendsto_const_nhds (x := a)).add (tendsto_const_div_log c)

namespace HasScalingExponent

variable {f g : ℝ → ℝ} {a b ζ ζ' : ℝ}

/-- The scaling exponent is unique. -/
theorem unique (h : HasScalingExponent f ζ) (h' : HasScalingExponent f ζ') : ζ = ζ' :=
  tendsto_nhds_unique h h'

/-- The scaling exponent only depends on the germ of `f` at `0⁺`. -/
theorem congr' (h : HasScalingExponent f ζ) (hfg : f =ᶠ[𝓝[>] 0] g) :
    HasScalingExponent g ζ := by
  refine Tendsto.congr' ?_ h
  filter_upwards [hfg] with ℓ hℓ
  rw [hℓ]

/-- Exponents add under multiplication. -/
theorem mul (hf : HasScalingExponent f a) (hg : HasScalingExponent g b)
    (hf0 : ∀ᶠ ℓ in 𝓝[>] 0, f ℓ ≠ 0) (hg0 : ∀ᶠ ℓ in 𝓝[>] 0, g ℓ ≠ 0) :
    HasScalingExponent (fun ℓ => f ℓ * g ℓ) (a + b) := by
  refine Tendsto.congr' ?_ (hf.add hg)
  filter_upwards [hf0, hg0] with ℓ h1 h2
  rw [Real.log_mul h1 h2, add_div]

/-- Exponents subtract under division. -/
theorem div (hf : HasScalingExponent f a) (hg : HasScalingExponent g b)
    (hf0 : ∀ᶠ ℓ in 𝓝[>] 0, f ℓ ≠ 0) (hg0 : ∀ᶠ ℓ in 𝓝[>] 0, g ℓ ≠ 0) :
    HasScalingExponent (fun ℓ => f ℓ / g ℓ) (a - b) := by
  refine Tendsto.congr' ?_ (hf.sub hg)
  filter_upwards [hf0, hg0] with ℓ h1 h2
  rw [Real.log_div h1 h2, sub_div]

/-- Exponents scale under real powers. -/
theorem rpow_const (hf : HasScalingExponent f a) (r : ℝ) (hf0 : ∀ᶠ ℓ in 𝓝[>] 0, 0 < f ℓ) :
    HasScalingExponent (fun ℓ => f ℓ ^ r) (r * a) := by
  refine Tendsto.congr' ?_ (hf.const_mul r)
  filter_upwards [hf0] with ℓ h
  rw [Real.log_rpow h, mul_div_assoc]

/-- Comparison of exponents: if `0 < f ≤ C * g` at small scales (with `C > 0`), then the exponent
of `f` is at least the exponent of `g` (smaller functions decay faster). -/
theorem le_of_le {C : ℝ} (hf : HasScalingExponent f a) (hg : HasScalingExponent g b)
    (hC : 0 < C) (h : ∀ᶠ ℓ in 𝓝[>] 0, 0 < f ℓ ∧ f ℓ ≤ C * g ℓ) : b ≤ a := by
  have hlim : Tendsto (fun ℓ : ℝ => Real.log (g ℓ) / Real.log ℓ + Real.log C / Real.log ℓ)
      (𝓝[>] 0) (𝓝 b) := by
    simpa using hg.add (tendsto_const_div_log (Real.log C))
  refine le_of_tendsto_of_tendsto hlim hf ?_
  filter_upwards [h, eventually_log_neg] with ℓ hℓ hlog
  have hg0 : 0 < g ℓ := by
    by_contra hneg
    have : C * g ℓ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC.le (not_lt.mp hneg)
    linarith [hℓ.1, hℓ.2]
  have h1 : Real.log (f ℓ) ≤ Real.log (g ℓ) + Real.log C := by
    rw [← Real.log_mul hg0.ne' hC.ne', mul_comm]
    exact Real.log_le_log hℓ.1 hℓ.2
  rw [← add_div]
  exact div_le_div_of_nonpos_of_le hlog.le h1

/-- A nonnegative quantity with a negative scaling exponent blows up at small scales. -/
theorem tendsto_atTop_of_neg (hf : HasScalingExponent f a) (ha : a < 0)
    (hf0 : ∀ᶠ ℓ in 𝓝[>] 0, 0 ≤ f ℓ) : Tendsto f (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun ℓ => Real.log (f ℓ)) (𝓝[>] 0) atTop := by
    have h := Filter.Tendsto.neg_mul_atBot ha hf Real.tendsto_log_nhdsGT_zero
    refine h.congr' ?_
    filter_upwards [eventually_log_neg] with ℓ hℓ
    exact div_mul_cancel₀ _ hℓ.ne
  rw [tendsto_atTop]
  intro B
  filter_upwards [hlog.eventually_gt_atTop (Real.log (max B 1)), hf0] with ℓ h1 h2
  have hB : (0 : ℝ) < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpos : 0 < f ℓ := by
    rcases h2.eq_or_lt with h0 | h0
    · have h3 : (0 : ℝ) ≤ Real.log (max B 1) := Real.log_nonneg (le_max_right _ _)
      rw [← h0, Real.log_zero] at h1
      linarith
    · exact h0
  exact (le_max_left B 1).trans ((Real.log_lt_log_iff hB hpos).1 h1).le

/-- If `f` has exponent `ζ` and `e < ζ`, then `f ℓ ≤ ℓ ^ e` at small scales. -/
theorem eventually_le_rpow (hf : HasScalingExponent f ζ) {e : ℝ} (he : e < ζ) :
    ∀ᶠ ℓ in 𝓝[>] 0, f ℓ ≤ ℓ ^ e := by
  filter_upwards [hf.eventually_const_lt he, eventually_small] with ℓ h hs
  have hlog : Real.log ℓ < 0 := Real.log_neg hs.1 hs.2
  have hpos : 0 < ℓ ^ e := Real.rpow_pos_of_pos hs.1 e
  rcases le_or_gt (f ℓ) 0 with h0 | h0
  · exact h0.trans hpos.le
  · have h1 : Real.log (f ℓ) < e * Real.log ℓ := (lt_div_iff_of_neg hlog).mp h
    rw [← Real.log_rpow hs.1] at h1
    exact ((Real.log_lt_log_iff h0 hpos).mp h1).le

/-- If an eventually positive `f` has exponent `ζ` and `ζ < e`, then `ℓ ^ e ≤ f ℓ` at small
scales. -/
theorem eventually_rpow_le (hf : HasScalingExponent f ζ) {e : ℝ} (he : ζ < e)
    (hpos : ∀ᶠ ℓ in 𝓝[>] 0, 0 < f ℓ) : ∀ᶠ ℓ in 𝓝[>] 0, ℓ ^ e ≤ f ℓ := by
  filter_upwards [hf.eventually_lt_const he, eventually_small, hpos] with ℓ h hs h0
  have hlog : Real.log ℓ < 0 := Real.log_neg hs.1 hs.2
  have h1 : e * Real.log ℓ < Real.log (f ℓ) := (div_lt_iff_of_neg hlog).mp h
  rw [← Real.log_rpow hs.1] at h1
  exact ((Real.log_lt_log_iff (Real.rpow_pos_of_pos hs.1 e) h0).mp h1).le

/-- A nonnegative quantity that stays bounded at small scales has a nonnegative exponent. -/
theorem nonneg_of_le {C : ℝ} (hf : HasScalingExponent f ζ) (hnn : ∀ᶠ ℓ in 𝓝[>] 0, 0 ≤ f ℓ)
    (h : ∀ᶠ ℓ in 𝓝[>] 0, f ℓ ≤ C) : 0 ≤ ζ := by
  refine le_of_tendsto_of_tendsto (tendsto_const_div_log (Real.log (max C 1))) hf ?_
  filter_upwards [hnn, h, eventually_log_neg] with ℓ h0 h1 hlog
  have hC1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  have hlogC : 0 ≤ Real.log (max C 1) := Real.log_nonneg hC1
  refine div_le_div_of_nonpos_of_le hlog.le ?_
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    exact hlogC
  · exact Real.log_le_log h0 (h1.trans (le_max_left _ _))

end HasScalingExponent

/-- A pure power law `ℓ ^ a` has scaling exponent `a`. -/
theorem hasScalingExponent_rpow (a : ℝ) : HasScalingExponent (fun ℓ => ℓ ^ a) a := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_small] with ℓ hℓ
  have hlog : Real.log ℓ ≠ 0 := (Real.log_neg hℓ.1 hℓ.2).ne
  rw [Real.log_rpow hℓ.1, mul_div_assoc, div_self hlog, mul_one]

/-- A function converging to a positive constant has scaling exponent `0`. -/
theorem hasScalingExponent_zero_of_tendsto {g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 c)) : HasScalingExponent g 0 :=
  ((Real.continuousAt_log hc.ne').tendsto.comp hg).div_atBot Real.tendsto_log_nhdsGT_zero

/-- **Two-sided power-law bounds determine the exponent.** If `c ℓ^a ≤ f ℓ ≤ C ℓ^a` for all small
`ℓ > 0` with `c > 0`, then `f` has scaling exponent `a`. -/
theorem hasScalingExponent_of_bounds {f : ℝ → ℝ} {a c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ^ a ≤ f ℓ ∧ f ℓ ≤ C * ℓ ^ a) : HasScalingExponent f a := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_add_const_div_log a (Real.log C)) (tendsto_add_const_div_log a (Real.log c)) ?_ ?_
  · filter_upwards [h, eventually_small] with ℓ hℓ hs
    have hpos : 0 < ℓ ^ a := Real.rpow_pos_of_pos hs.1 a
    have hlog : Real.log ℓ < 0 := Real.log_neg hs.1 hs.2
    have hf : 0 < f ℓ := lt_of_lt_of_le (mul_pos hc hpos) hℓ.1
    have hC : 0 < C := by
      by_contra hC
      have : C * ℓ ^ a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hC) hpos.le
      linarith [hℓ.2]
    have h1 : Real.log (f ℓ) ≤ Real.log C + a * Real.log ℓ := by
      rw [← Real.log_rpow hs.1, ← Real.log_mul hC.ne' hpos.ne']
      exact Real.log_le_log hf hℓ.2
    have h2 : a + Real.log C / Real.log ℓ = (Real.log C + a * Real.log ℓ) / Real.log ℓ := by
      rw [add_div, mul_div_assoc, div_self hlog.ne, mul_one, add_comm]
    rw [h2]
    exact div_le_div_of_nonpos_of_le hlog.le h1
  · filter_upwards [h, eventually_small] with ℓ hℓ hs
    have hpos : 0 < ℓ ^ a := Real.rpow_pos_of_pos hs.1 a
    have hlog : Real.log ℓ < 0 := Real.log_neg hs.1 hs.2
    have h1 : Real.log c + a * Real.log ℓ ≤ Real.log (f ℓ) := by
      rw [← Real.log_rpow hs.1, ← Real.log_mul hc.ne' hpos.ne']
      exact Real.log_le_log (mul_pos hc hpos) hℓ.1
    have h2 : a + Real.log c / Real.log ℓ = (Real.log c + a * Real.log ℓ) / Real.log ℓ := by
      rw [add_div, mul_div_assoc, div_self hlog.ne, mul_one, add_comm]
    rw [h2]
    exact div_le_div_of_nonpos_of_le hlog.le h1

/-- **Characterisation of the logarithmic exponent by power bounds**: if for every `η > 0`,
`ℓ ^ (ζ + η) ≤ f ℓ ≤ ℓ ^ (ζ - η)` at small scales, then `f` has scaling exponent `ζ`. -/
theorem hasScalingExponent_of_forall_bounds {f : ℝ → ℝ} {ζ : ℝ}
    (h : ∀ η > 0, ∀ᶠ ℓ in 𝓝[>] 0, ℓ ^ (ζ + η) ≤ f ℓ ∧ f ℓ ≤ ℓ ^ (ζ - η)) :
    HasScalingExponent f ζ := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hη : 0 < (ζ - a) / 2 := by linarith
    filter_upwards [h _ hη, eventually_small] with ℓ hℓ hs
    have hlog : Real.log ℓ < 0 := Real.log_neg hs.1 hs.2
    have hf : 0 < f ℓ := lt_of_lt_of_le (Real.rpow_pos_of_pos hs.1 _) hℓ.1
    have h1 : Real.log (f ℓ) ≤ (ζ - (ζ - a) / 2) * Real.log ℓ := by
      rw [← Real.log_rpow hs.1]
      exact Real.log_le_log hf hℓ.2
    rw [lt_div_iff_of_neg hlog]
    nlinarith
  · have hη : 0 < (b - ζ) / 2 := by linarith
    filter_upwards [h _ hη, eventually_small] with ℓ hℓ hs
    have hlog : Real.log ℓ < 0 := Real.log_neg hs.1 hs.2
    have h1 : (ζ + (b - ζ) / 2) * Real.log ℓ ≤ Real.log (f ℓ) := by
      rw [← Real.log_rpow hs.1]
      exact Real.log_le_log (Real.rpow_pos_of_pos hs.1 _) hℓ.1
    rw [div_lt_iff_of_neg hlog]
    nlinarith

/-- **A sum of two power laws scales with the smaller exponent**:
`A ℓ^α + B ℓ^β` has scaling exponent `min α β` (for `A, B > 0`). -/
theorem hasScalingExponent_add_rpow {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (α β : ℝ) :
    HasScalingExponent (fun ℓ => A * ℓ ^ α + B * ℓ ^ β) (min α β) := by
  rcases le_total α β with hαβ | hβα
  · rw [min_eq_left hαβ]
    refine hasScalingExponent_of_bounds (c := A) (C := A + B) hA ?_
    filter_upwards [eventually_small] with ℓ hℓ
    have hα : 0 < ℓ ^ α := Real.rpow_pos_of_pos hℓ.1 α
    have hβ : 0 < ℓ ^ β := Real.rpow_pos_of_pos hℓ.1 β
    have hle : ℓ ^ β ≤ ℓ ^ α := Real.rpow_le_rpow_of_exponent_ge hℓ.1 hℓ.2.le hαβ
    constructor
    · nlinarith [mul_pos hB hβ]
    · nlinarith [mul_le_mul_of_nonneg_left hle hB.le]
  · rw [min_eq_right hβα]
    refine hasScalingExponent_of_bounds (c := B) (C := A + B) hB ?_
    filter_upwards [eventually_small] with ℓ hℓ
    have hα : 0 < ℓ ^ α := Real.rpow_pos_of_pos hℓ.1 α
    have hβ : 0 < ℓ ^ β := Real.rpow_pos_of_pos hℓ.1 β
    have hle : ℓ ^ α ≤ ℓ ^ β := Real.rpow_le_rpow_of_exponent_ge hℓ.1 hℓ.2.le hβα
    constructor
    · nlinarith [mul_pos hA hα]
    · nlinarith [mul_le_mul_of_nonneg_left hle hA.le]

/-- **A nonempty finite sum of power laws with strictly positive coefficients scales with the
smallest exponent.**  One reading is the multifractal (Frisch–Parisi) formula for finitely many
singularity strengths: if `S_p(ℓ) = ∑ i, w i * ℓ ^ (F i + p * h i)`, as when increments of size
`ℓ ^ h i` occur with probability `w i * ℓ ^ F i`, then `ζ_p = min i, (F i + p * h i)`.  (An
identity for the moments alone does not identify such populations.) -/
theorem hasScalingExponent_sum_rpow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w e : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    HasScalingExponent (fun ℓ => ∑ i ∈ s, w i * ℓ ^ e i) (s.inf' hs e) := by
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_mem_eq_inf' hs e
  rw [hmin]
  have hle : ∀ i ∈ s, e i₀ ≤ e i := fun i hi => by
    rw [← hmin]
    exact Finset.inf'_le e hi
  refine hasScalingExponent_of_bounds (c := w i₀) (C := ∑ i ∈ s, w i) (hw i₀ hi₀) ?_
  filter_upwards [eventually_small] with ℓ hℓ
  constructor
  · exact Finset.single_le_sum (f := fun i => w i * ℓ ^ e i)
      (fun i hi => (mul_pos (hw i hi) (Real.rpow_pos_of_pos hℓ.1 _)).le) hi₀
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hℓ.1 hℓ.2.le (hle i hi)) (hw i hi).le

/-- **Squeeze lemma for scaling exponents.** -/
theorem HasScalingExponent.squeeze {f g h : ℝ → ℝ} {a : ℝ} (hg : HasScalingExponent g a)
    (hh : HasScalingExponent h a) (hb : ∀ᶠ ℓ in 𝓝[>] 0, 0 < g ℓ ∧ g ℓ ≤ f ℓ ∧ f ℓ ≤ h ℓ) :
    HasScalingExponent f a := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hg ?_ ?_
  · filter_upwards [hb, eventually_log_neg] with ℓ hℓ hlog
    exact div_le_div_of_nonpos_of_le hlog.le
      (Real.log_le_log (hℓ.1.trans_le hℓ.2.1) hℓ.2.2)
  · filter_upwards [hb, eventually_log_neg] with ℓ hℓ hlog
    exact div_le_div_of_nonpos_of_le hlog.le (Real.log_le_log hℓ.1 hℓ.2.1)

/-- Logarithmic corrections are invisible to the scaling exponent: `1 + |log ℓ|` has
exponent `0`. -/
theorem hasScalingExponent_one_add_abs_log :
    HasScalingExponent (fun ℓ => 1 + |Real.log ℓ|) 0 := by
  have h1 : Tendsto (fun ℓ : ℝ => 1 + -Real.log ℓ) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have h2 := (Real.tendsto_pow_log_div_mul_add_atTop (-1) 1 1 (by norm_num)).comp h1
  refine h2.congr' ?_
  filter_upwards [eventually_log_neg] with ℓ hlog
  simp only [Function.comp_apply, pow_one]
  rw [abs_of_neg hlog, show (-1 : ℝ) * (1 + -Real.log ℓ) + 1 = Real.log ℓ by ring]

/-- **Power-law bounds up to a logarithmic factor determine the exponent**: if
`c ℓ^a ≤ f ℓ ≤ C (1 + |log ℓ|) ℓ^a` at small scales, with `c > 0`, then `f` has scaling
exponent `a`. -/
theorem hasScalingExponent_of_bounds_log {f : ℝ → ℝ} {a c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ^ a ≤ f ℓ ∧ f ℓ ≤ C * (1 + |Real.log ℓ|) * ℓ ^ a) :
    HasScalingExponent f a := by
  have hC' : 0 < |C| + 1 := by positivity
  have hg : HasScalingExponent (fun ℓ : ℝ => c * ℓ ^ a) a :=
    hasScalingExponent_of_bounds hc (Eventually.of_forall fun ℓ => ⟨le_rfl, le_rfl⟩)
  have hC : HasScalingExponent (fun ℓ : ℝ => (|C| + 1) * ℓ ^ a) a :=
    hasScalingExponent_of_bounds hC' (Eventually.of_forall fun ℓ => ⟨le_rfl, le_rfl⟩)
  have hh : HasScalingExponent (fun ℓ : ℝ => (1 + |Real.log ℓ|) * ((|C| + 1) * ℓ ^ a)) (0 + a) :=
    hasScalingExponent_one_add_abs_log.mul hC
      (Eventually.of_forall fun ℓ => by positivity)
      (by
        filter_upwards [eventually_small] with ℓ hs
        exact (mul_pos hC' (Real.rpow_pos_of_pos hs.1 a)).ne')
  rw [zero_add] at hh
  refine hg.squeeze hh ?_
  filter_upwards [h, eventually_small] with ℓ hℓ hs
  have hpos : 0 < ℓ ^ a := Real.rpow_pos_of_pos hs.1 a
  refine ⟨mul_pos hc hpos, hℓ.1, hℓ.2.trans ?_⟩
  have h1 : (0 : ℝ) ≤ (1 + |Real.log ℓ|) * ℓ ^ a := by positivity
  nlinarith [le_abs_self C]

end Intermittency
