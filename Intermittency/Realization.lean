/-
Intermittency/Realization.lean

The converse: every concave nondecreasing function with zeta_0 = 0 and zeta_3 <= 1 is the
exponent function of a bounded, centred family whose third moment equals -c l at every
scale; the resulting characterisation.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Universal

/-!
# The moment constraints are sharp: a realisation theorem

`Intermittency.Universal` shows that the exponent function `ζ` of a bounded family of random
variables obeying a signed third-moment law is concave and nondecreasing on `[0, ∞)`, vanishes at
`0` and satisfies `ζ 3 ≤ 1`.  This file proves the converse: **every** such function is the
exponent function of an explicit uniformly bounded, centred family of random variables obeying an
exact law `E (X_ℓ)³ = -c ℓ`.

Consequently (`exponents_characterization`) the four conditions

* `ζ` concave on `[0, ∞)`,
* `ζ` nondecreasing on `[0, ∞)`,
* `ζ 0 = 0`,
* `ζ 3 ≤ 1`

characterise exactly the exponent functions of uniformly bounded, centred families of
real random variables satisfying an exact signed third-moment law at small scales.  These
statistical constraints alone therefore do not determine the exponents: Kolmogorov's `p / 3` and
every anomalous exponent function in this class are equally compatible with them.

**Scope.**  The realisation is at the level of one-scale statistics: a family of random variables
indexed by the scale `ℓ`.  No spatial homogeneity, no increment-additivity relation
(`δ_{ℓ+ℓ'} u = δ_ℓ u + δ_ℓ' u ∘ shift`) and no fluid equation is imposed, and the family is not
claimed to be the family of increments of a velocity field.  Further constraints are known under
dynamical or regularity assumptions; none of them is formalised here.

## Construction

Let `u` be uniform on `(0, 1]` and write `u = ℓ ^ τ` with `τ ≥ 0`, so that for `τ₀ ≥ 0` the event
`τ ≥ τ₀` has probability `ℓ ^ τ₀`.  Put `Y_ℓ = ℓ ^ G(τ)`, where `G(τ)` is the least slope `h ≥ 0`
such that the line `p ↦ τ + p h` dominates `ζ` (and `Y_ℓ = 0` if there is no such slope).  For
`0 < ℓ < 1` and every `p > 0`, a supporting line of `ζ` at `p` gives the lower bound
`E Y_ℓ^p ≥ ℓ ^ ζ(p)`, and integrating the pointwise bound `Y_ℓ^p ≤ min (1, ℓ ^ ζ(p) / u)` gives
the upper bound up to a logarithmic factor.  The order `p = 0` is separate: `E |X|^0 = 1`.
Finally `Y_ℓ` is multiplied by an independent bounded centred variable whose third moment is
tuned, scale by scale, so that `E (X_ℓ)³ = -c ℓ`; its absolute moments do not depend on the
scale, so the exponents are unchanged.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### Supporting lines of a concave nondecreasing function -/

/-- A concave nondecreasing function on `[0, ∞)` has, at every `p > 0`, a supporting line with
nonnegative slope. -/
theorem exists_supporting_line {ζ : ℝ → ℝ} (hc : ConcaveOn ℝ (Ici 0) ζ)
    (hm : MonotoneOn ζ (Ici 0)) {p : ℝ} (hp : 0 < p) :
    ∃ h, 0 ≤ h ∧ ∀ q, 0 ≤ q → ζ q ≤ ζ p + h * (q - p) := by
  set S : Set ℝ := (fun q => (ζ q - ζ p) / (q - p)) '' Ioi p with hS
  have hmem : ∀ q, p < q → (ζ q - ζ p) / (q - p) ∈ S := fun q hq => mem_image_of_mem _ hq
  have hne : S.Nonempty := ⟨_, hmem (p + 1) (by linarith)⟩
  have hbdd : BddAbove S := by
    refine ⟨(ζ p - ζ 0) / p, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hq' : p < q := hq
    have h3 := three_point hc (x := 0) (y := p) (z := q) (by simp)
      (mem_Ici.mpr (hp.le.trans hq'.le)) hp.le hq'.le
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith
  refine ⟨sSup S, ?_, fun q hq => ?_⟩
  · have h2 : 0 ≤ (ζ (p + 1) - ζ p) / (p + 1 - p) := by
      have := hm (mem_Ici.mpr hp.le) (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ p + 1))
        (by linarith : p ≤ p + 1)
      apply div_nonneg <;> linarith
    exact h2.trans (le_csSup hbdd (hmem (p + 1) (by linarith)))
  · rcases lt_trichotomy q p with hqp | rfl | hqp
    · have hle : sSup S ≤ (ζ p - ζ q) / (p - q) := by
        refine csSup_le hne ?_
        rintro _ ⟨q', hq', rfl⟩
        have hq'' : p < q' := hq'
        have h3 := three_point hc (x := q) (y := p) (z := q') (mem_Ici.mpr hq)
          (mem_Ici.mpr (hp.le.trans hq''.le)) hqp.le hq''.le
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      rw [le_div_iff₀ (by linarith)] at hle
      nlinarith
    · simp
    · have h1 : (ζ q - ζ p) / (q - p) ≤ sSup S := le_csSup hbdd (hmem q hqp)
      rw [div_le_iff₀ (by linarith)] at h1
      linarith

/-! ### Dominating slopes -/

/-- The slopes `h ≥ 0` for which the line `p ↦ τ + p h` dominates `ζ` on `[0, ∞)`. -/
def dominatingSlopes (ζ : ℝ → ℝ) (τ : ℝ) : Set ℝ :=
  {h | 0 ≤ h ∧ ∀ p, 0 ≤ p → ζ p ≤ τ + p * h}

variable {ζ : ℝ → ℝ}

theorem dominatingSlopes_mono {τ τ' : ℝ} (h : τ ≤ τ') :
    dominatingSlopes ζ τ ⊆ dominatingSlopes ζ τ' :=
  fun _ hx => ⟨hx.1, fun p hp => (hx.2 p hp).trans (by linarith)⟩

theorem bddBelow_dominatingSlopes (ζ : ℝ → ℝ) (τ : ℝ) : BddBelow (dominatingSlopes ζ τ) :=
  ⟨0, fun _ hh => hh.1⟩

theorem sInf_dominatingSlopes_nonneg (ζ : ℝ → ℝ) (τ : ℝ) : 0 ≤ sInf (dominatingSlopes ζ τ) :=
  Real.sInf_nonneg fun _ hh => hh.1

/-- The set of dominating slopes is closed: when it is nonempty, its infimum is a dominating
slope. -/
theorem sInf_mem_dominatingSlopes {τ : ℝ} (hne : (dominatingSlopes ζ τ).Nonempty) :
    sInf (dominatingSlopes ζ τ) ∈ dominatingSlopes ζ τ := by
  refine ⟨sInf_dominatingSlopes_nonneg ζ τ, fun p hp => ?_⟩
  rcases hp.eq_or_lt with rfl | hp
  · obtain ⟨h, hh⟩ := hne
    have := hh.2 0 le_rfl
    linarith
  · have h1 : (ζ p - τ) / p ≤ sInf (dominatingSlopes ζ τ) :=
      le_csInf hne fun h hh => by
        rw [div_le_iff₀ hp]
        have := hh.2 p hp.le
        linarith
    rw [div_le_iff₀ hp] at h1
    linarith

/-! ### The amplitude as a function of the codimension coordinate -/

open Classical in
/-- The amplitude `ℓ ^ G(τ)`, where `G(τ)` is the least dominating slope at intercept `τ`; it is
`0` when no line with intercept `τ` dominates `ζ`. -/
noncomputable def amplitude (ζ : ℝ → ℝ) (ℓ τ : ℝ) : ℝ :=
  if (dominatingSlopes ζ τ).Nonempty then ℓ ^ sInf (dominatingSlopes ζ τ) else 0

theorem amplitude_of_nonempty {τ : ℝ} (hne : (dominatingSlopes ζ τ).Nonempty) (ℓ : ℝ) :
    amplitude ζ ℓ τ = ℓ ^ sInf (dominatingSlopes ζ τ) := by
  simp only [amplitude, hne, ↓reduceIte]

theorem amplitude_of_empty {τ : ℝ} (hne : ¬ (dominatingSlopes ζ τ).Nonempty) (ℓ : ℝ) :
    amplitude ζ ℓ τ = 0 := by
  simp only [amplitude, hne, ↓reduceIte]

theorem amplitude_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (τ : ℝ) : 0 ≤ amplitude ζ ℓ τ := by
  by_cases hne : (dominatingSlopes ζ τ).Nonempty
  · rw [amplitude_of_nonempty hne]
    exact Real.rpow_nonneg hℓ _
  · rw [amplitude_of_empty hne]

theorem amplitude_le_one {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (τ : ℝ) : amplitude ζ ℓ τ ≤ 1 := by
  by_cases hne : (dominatingSlopes ζ τ).Nonempty
  · rw [amplitude_of_nonempty hne]
    exact Real.rpow_le_one hℓ0 hℓ1 (sInf_dominatingSlopes_nonneg ζ τ)
  · rw [amplitude_of_empty hne]
    exact zero_le_one

theorem amplitude_ge {ℓ h₀ τ₀ τ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hh : h₀ ∈ dominatingSlopes ζ τ₀) (hτ : τ₀ ≤ τ) : ℓ ^ h₀ ≤ amplitude ζ ℓ τ := by
  have hmem : h₀ ∈ dominatingSlopes ζ τ := dominatingSlopes_mono hτ hh
  rw [amplitude_of_nonempty ⟨h₀, hmem⟩]
  exact Real.rpow_le_rpow_of_exponent_ge hℓ0 hℓ1 (csInf_le (bddBelow_dominatingSlopes ζ τ) hmem)

theorem amplitude_mono {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) : Monotone (amplitude ζ ℓ) := by
  intro τ τ' hττ'
  by_cases hne : (dominatingSlopes ζ τ).Nonempty
  · have h1 := amplitude_ge hℓ0 hℓ1 (sInf_mem_dominatingSlopes hne) hττ'
    rwa [← amplitude_of_nonempty hne] at h1
  · rw [amplitude_of_empty hne]
    exact amplitude_nonneg hℓ0.le τ'

theorem amplitude_rpow_le {ℓ p : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hp : 0 < p) (τ : ℝ) :
    amplitude ζ ℓ τ ^ p ≤ ℓ ^ (ζ p - τ) := by
  by_cases hne : (dominatingSlopes ζ τ).Nonempty
  · rw [amplitude_of_nonempty hne, ← Real.rpow_mul hℓ0.le]
    refine Real.rpow_le_rpow_of_exponent_ge hℓ0 hℓ1 ?_
    have := (sInf_mem_dominatingSlopes hne).2 p hp.le
    linarith
  · rw [amplitude_of_empty hne, Real.zero_rpow hp.ne']
    exact (Real.rpow_pos_of_pos hℓ0 _).le

/-! ### The profile on the unit interval -/

/-- The profile `u ↦ ℓ ^ G(τ)` with `u = ℓ ^ τ`, i.e. `τ = log u / log ℓ`. -/
noncomputable def profile (ζ : ℝ → ℝ) (ℓ u : ℝ) : ℝ :=
  amplitude ζ ℓ (Real.log u / Real.log ℓ)

theorem measurable_profile {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) : Measurable (profile ζ ℓ) :=
  (amplitude_mono hℓ0 hℓ1).measurable.comp (Real.measurable_log.div_const _)

theorem profile_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (u : ℝ) : 0 ≤ profile ζ ℓ u :=
  amplitude_nonneg hℓ _

theorem profile_le_one {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (u : ℝ) : profile ζ ℓ u ≤ 1 :=
  amplitude_le_one hℓ0 hℓ1 _

theorem profile_rpow_le {ℓ p u : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hp : 0 < p) (hu : 0 < u) :
    profile ζ ℓ u ^ p ≤ ℓ ^ ζ p * u⁻¹ := by
  have hne : Real.log ℓ ≠ 0 := (Real.log_neg hℓ0 hℓ1).ne
  have h1 := amplitude_rpow_le (ζ := ζ) hℓ0 hℓ1.le hp (Real.log u / Real.log ℓ)
  have e : Real.log ℓ * (Real.log u / Real.log ℓ) = Real.log u := by field_simp
  have h2 : ℓ ^ (Real.log u / Real.log ℓ) = u := by
    rw [Real.rpow_def_of_pos hℓ0, e, Real.exp_log hu]
  rw [Real.rpow_sub hℓ0, h2, div_eq_mul_inv] at h1
  exact h1

theorem profile_ge {ℓ h₀ τ₀ u : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1)
    (hh : h₀ ∈ dominatingSlopes ζ τ₀) (hu0 : 0 < u) (hu : u ≤ ℓ ^ τ₀) :
    ℓ ^ h₀ ≤ profile ζ ℓ u := by
  have hlog : Real.log ℓ < 0 := Real.log_neg hℓ0 hℓ1
  refine amplitude_ge hℓ0 hℓ1.le hh ?_
  rw [le_div_iff_of_neg hlog, ← Real.log_rpow hℓ0]
  exact Real.log_le_log hu0 hu

/-- The moment of order `p` of the profile. -/
noncomputable def profileMoment (ζ : ℝ → ℝ) (p ℓ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, profile ζ ℓ u ^ p

theorem intervalIntegrable_profile_rpow {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) {p : ℝ}
    (hp : 0 ≤ p) (a b : ℝ) : IntervalIntegrable (fun u => profile ζ ℓ u ^ p) volume a b :=
  intervalIntegrable_of_bounded ((measurable_profile hℓ0 hℓ1).pow_const p) (C := 1)
    (fun u => by
      rw [abs_of_nonneg (Real.rpow_nonneg (profile_nonneg hℓ0.le u) p)]
      exact Real.rpow_le_one (profile_nonneg hℓ0.le u) (profile_le_one hℓ0.le hℓ1 u) hp) a b

theorem profileMoment_ge {ℓ h₀ τ₀ p : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1)
    (hh : h₀ ∈ dominatingSlopes ζ τ₀) (hτ₀ : 0 ≤ τ₀) (hp : 0 ≤ p) :
    ℓ ^ (τ₀ + p * h₀) ≤ profileMoment ζ p ℓ := by
  have ha0 : 0 < ℓ ^ τ₀ := Real.rpow_pos_of_pos hℓ0 τ₀
  have ha1 : ℓ ^ τ₀ ≤ 1 := Real.rpow_le_one hℓ0.le hℓ1.le hτ₀
  have hint := intervalIntegrable_profile_rpow (ζ := ζ) hℓ0 hℓ1.le hp
  have h1 : ∫ u in (0 : ℝ)..ℓ ^ τ₀, profile ζ ℓ u ^ p ≤ profileMoment ζ p ℓ :=
    intervalIntegral.integral_mono_interval le_rfl ha0.le ha1
      (ae_of_all _ fun u => Real.rpow_nonneg (profile_nonneg hℓ0.le u) p) (hint 0 1)
  have h2 : ∫ _u in (0 : ℝ)..ℓ ^ τ₀, (ℓ ^ h₀) ^ p ≤ ∫ u in (0 : ℝ)..ℓ ^ τ₀, profile ζ ℓ u ^ p :=
    intervalIntegral.integral_mono_on_of_le_Ioo ha0.le intervalIntegrable_const (hint 0 _)
      fun u hu => Real.rpow_le_rpow (Real.rpow_nonneg hℓ0.le _)
        (profile_ge hℓ0 hℓ1 hh hu.1 hu.2.le) hp
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  have e : ℓ ^ (τ₀ + p * h₀) = ℓ ^ τ₀ * (ℓ ^ h₀) ^ p := by
    rw [← Real.rpow_mul hℓ0.le, ← Real.rpow_add hℓ0]
    congr 1
    ring
  rw [e]
  exact h2.trans h1

theorem profileMoment_le {ℓ p : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hp : 0 < p) (hζp : 0 ≤ ζ p) :
    profileMoment ζ p ℓ ≤ (1 + ζ p * |Real.log ℓ|) * ℓ ^ ζ p := by
  have hlog : Real.log ℓ < 0 := Real.log_neg hℓ0 hℓ1
  have ha0 : 0 < ℓ ^ ζ p := Real.rpow_pos_of_pos hℓ0 _
  have ha1 : ℓ ^ ζ p ≤ 1 := Real.rpow_le_one hℓ0.le hℓ1.le hζp
  have hint := intervalIntegrable_profile_rpow (ζ := ζ) hℓ0 hℓ1.le hp.le
  have hsplit : profileMoment ζ p ℓ = (∫ u in (0 : ℝ)..ℓ ^ ζ p, profile ζ ℓ u ^ p) +
      ∫ u in (ℓ ^ ζ p)..1, profile ζ ℓ u ^ p :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 _) (hint _ 1)).symm
  have h1 : ∫ u in (0 : ℝ)..ℓ ^ ζ p, profile ζ ℓ u ^ p ≤ ∫ _u in (0 : ℝ)..ℓ ^ ζ p, (1 : ℝ) :=
    intervalIntegral.integral_mono_on ha0.le (hint 0 _) intervalIntegrable_const
      fun u _ => Real.rpow_le_one (profile_nonneg hℓ0.le u) (profile_le_one hℓ0.le hℓ1.le u) hp.le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
  have hinv : IntervalIntegrable (fun u : ℝ => ℓ ^ ζ p * u⁻¹) volume (ℓ ^ ζ p) 1 :=
    (intervalIntegrable_inv_iff.mpr (Or.inr (by
      rw [uIcc_of_le ha1]
      exact fun h => absurd h.1 (not_le.mpr ha0)))).const_mul _
  have h2 : ∫ u in (ℓ ^ ζ p)..1, profile ζ ℓ u ^ p ≤ ∫ u in (ℓ ^ ζ p)..1, ℓ ^ ζ p * u⁻¹ :=
    intervalIntegral.integral_mono_on ha1 (hint _ 1) hinv
      fun u hu => profile_rpow_le hℓ0 hℓ1 hp (ha0.trans_le hu.1)
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 one_pos, one_div, Real.log_inv,
    Real.log_rpow hℓ0] at h2
  rw [hsplit, abs_of_neg hlog]
  nlinarith [h1, h2]

/-- Two-sided bounds for the nonnegative profile `Y_ℓ`, for `ζ` concave and nondecreasing on
`[0, ∞)` with `ζ 0 = 0`, `p > 0` and `0 < ℓ < 1`:
`ℓ^ζ(p) ≤ E Y_ℓ^p ≤ (1 + ζ(p)) (1 + |log ℓ|) ℓ^ζ(p)`. -/
theorem profileMoment_bounds (hc : ConcaveOn ℝ (Ici 0) ζ) (hm : MonotoneOn ζ (Ici 0))
    (h0 : ζ 0 = 0) {p ℓ : ℝ} (hp : 0 < p) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ℓ ^ ζ p ≤ profileMoment ζ p ℓ ∧
      profileMoment ζ p ℓ ≤ (1 + ζ p) * (1 + |Real.log ℓ|) * ℓ ^ ζ p := by
  have hζp : 0 ≤ ζ p := by
    have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hp.le) hp.le
    linarith
  obtain ⟨h₀, hh₀, hsup⟩ := exists_supporting_line hc hm hp
  have hτ₀ : 0 ≤ ζ p - p * h₀ := by
    have := hsup 0 le_rfl
    rw [h0] at this
    linarith
  have hmem : h₀ ∈ dominatingSlopes ζ (ζ p - p * h₀) :=
    ⟨hh₀, fun q hq => by
      have := hsup q hq
      linarith⟩
  constructor
  · have := profileMoment_ge hℓ0 hℓ1 hmem hτ₀ hp.le
    rwa [show ζ p - p * h₀ + p * h₀ = ζ p by ring] at this
  · refine (profileMoment_le hℓ0 hℓ1 hp hζp).trans ?_
    have hpos : 0 < ℓ ^ ζ p := Real.rpow_pos_of_pos hℓ0 _
    have habs := abs_nonneg (Real.log ℓ)
    have : 1 + ζ p * |Real.log ℓ| ≤ (1 + ζ p) * (1 + |Real.log ℓ|) := by nlinarith
    exact mul_le_mul_of_nonneg_right this hpos.le

/-! ### The sign variable -/

/-- A bounded random variable on the unit interval (`v` uniform on `(0, 1]`).  For `0 ≤ s ≤ 1`
it equals `-2` on `(0, (1 + s) / 6]`, `2` on `((1 + s) / 6, 1 / 3]`, `1` on
`(1 / 3, (2 + s) / 3]` and `-1` on `((2 + s) / 3, 1]`, and it has mean `0` and third moment
`-2 s`.  Its absolute value (`2` with probability `1/3`, `1` with probability `2/3`) does not
depend on `s`. -/
noncomputable def signVariable (s v : ℝ) : ℝ :=
  if v ≤ 1 / 3 then (if v ≤ (1 + s) / 6 then -2 else 2) else (if v ≤ (2 + s) / 3 then 1 else -1)

theorem measurable_signVariable (s : ℝ) : Measurable (signVariable s) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const)
    (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const)

theorem abs_signVariable (s v : ℝ) : |signVariable s v| = if v ≤ 1 / 3 then 2 else 1 := by
  unfold signVariable
  split_ifs <;> norm_num

theorem abs_signVariable_le (s v : ℝ) : |signVariable s v| ≤ 2 := by
  rw [abs_signVariable]
  split_ifs <;> norm_num

/-- The absolute moments of the sign variable do not depend on `s`. -/
theorem integral_abs_signVariable_rpow (s p : ℝ) :
    ∫ v in (0 : ℝ)..1, |signVariable s v| ^ p = (2 ^ p + 2) / 3 := by
  have h13 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h31 : (1 / 3 : ℝ) ≤ 1 := by norm_num
  have hA : EqOn (fun _ : ℝ => (2 : ℝ) ^ p) (fun v => |signVariable s v| ^ p)
      (uIoo 0 (1 / 3)) := by
    intro v hv
    rw [uIoo_of_le h13] at hv
    have h1 : v ≤ 1 / 3 := hv.2.le
    simp only [abs_signVariable, h1, ↓reduceIte]
  have hB : EqOn (fun _ : ℝ => (1 : ℝ)) (fun v => |signVariable s v| ^ p) (uIoo (1 / 3) 1) := by
    intro v hv
    rw [uIoo_of_le h31] at hv
    have h1 : ¬ v ≤ 1 / 3 := not_le.mpr hv.1
    simp only [abs_signVariable, h1, ↓reduceIte, Real.one_rpow]
  have hIA : IntervalIntegrable (fun v => |signVariable s v| ^ p) volume 0 (1 / 3) :=
    intervalIntegrable_const.congr_uIoo hA
  have hIB : IntervalIntegrable (fun v => |signVariable s v| ^ p) volume (1 / 3) 1 :=
    intervalIntegrable_const.congr_uIoo hB
  rw [← intervalIntegral.integral_add_adjacent_intervals hIA hIB,
    ← intervalIntegral.integral_congr_uIoo hA, ← intervalIntegral.integral_congr_uIoo hB]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The law of the sign variable: for `0 ≤ s ≤ 1` it takes the values `-2`, `2`, `1`, `-1` with
probabilities `(1 + s) / 6`, `(1 - s) / 6`, `(1 + s) / 3`, `(1 - s) / 3`. -/
theorem integral_comp_signVariable (F : ℝ → ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ v in (0 : ℝ)..1, F (signVariable s v) =
      (1 + s) / 6 * F (-2) + (1 - s) / 6 * F 2 + (1 + s) / 3 * F 1 + (1 - s) / 3 * F (-1) := by
  have h01 : (0 : ℝ) ≤ (1 + s) / 6 := by linarith
  have h12 : (1 + s) / 6 ≤ 1 / 3 := by linarith
  have h23 : (1 / 3 : ℝ) ≤ (2 + s) / 3 := by linarith
  have h34 : (2 + s) / 3 ≤ 1 := by linarith
  have hA : EqOn (fun _ : ℝ => F (-2)) (fun v => F (signVariable s v))
      (uIoo 0 ((1 + s) / 6)) := by
    intro v hv
    rw [uIoo_of_le h01] at hv
    have h1 : v ≤ 1 / 3 := hv.2.le.trans h12
    have h2 : v ≤ (1 + s) / 6 := hv.2.le
    simp only [signVariable, h1, h2, ↓reduceIte]
  have hB : EqOn (fun _ : ℝ => F 2) (fun v => F (signVariable s v))
      (uIoo ((1 + s) / 6) (1 / 3)) := by
    intro v hv
    rw [uIoo_of_le h12] at hv
    have h1 : v ≤ 1 / 3 := hv.2.le
    have h2 : ¬ v ≤ (1 + s) / 6 := not_le.mpr hv.1
    simp only [signVariable, h1, h2, ↓reduceIte]
  have hC : EqOn (fun _ : ℝ => F 1) (fun v => F (signVariable s v))
      (uIoo (1 / 3) ((2 + s) / 3)) := by
    intro v hv
    rw [uIoo_of_le h23] at hv
    have h1 : ¬ v ≤ 1 / 3 := not_le.mpr hv.1
    have h2 : v ≤ (2 + s) / 3 := hv.2.le
    simp only [signVariable, h1, h2, ↓reduceIte]
  have hD : EqOn (fun _ : ℝ => F (-1)) (fun v => F (signVariable s v))
      (uIoo ((2 + s) / 3) 1) := by
    intro v hv
    rw [uIoo_of_le h34] at hv
    have h1 : ¬ v ≤ 1 / 3 := not_le.mpr (lt_of_le_of_lt h23 hv.1)
    have h2 : ¬ v ≤ (2 + s) / 3 := not_le.mpr hv.1
    simp only [signVariable, h1, h2, ↓reduceIte]
  have hIA : IntervalIntegrable (fun v => F (signVariable s v)) volume 0 ((1 + s) / 6) :=
    intervalIntegrable_const.congr_uIoo hA
  have hIB : IntervalIntegrable (fun v => F (signVariable s v)) volume ((1 + s) / 6) (1 / 3) :=
    intervalIntegrable_const.congr_uIoo hB
  have hIC : IntervalIntegrable (fun v => F (signVariable s v)) volume (1 / 3) ((2 + s) / 3) :=
    intervalIntegrable_const.congr_uIoo hC
  have hID : IntervalIntegrable (fun v => F (signVariable s v)) volume ((2 + s) / 3) 1 :=
    intervalIntegrable_const.congr_uIoo hD
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hIA.trans hIB).trans hIC) hID,
    ← intervalIntegral.integral_add_adjacent_intervals (hIA.trans hIB) hIC,
    ← intervalIntegral.integral_add_adjacent_intervals hIA hIB,
    ← intervalIntegral.integral_congr_uIoo hA, ← intervalIntegral.integral_congr_uIoo hB,
    ← intervalIntegral.integral_congr_uIoo hC, ← intervalIntegral.integral_congr_uIoo hD]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The sign variable is centred. -/
theorem integral_signVariable {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ v in (0 : ℝ)..1, signVariable s v = 0 := by
  have h := integral_comp_signVariable (fun w => w) hs0 hs1
  rw [h]
  ring

/-- The third moment of the sign variable is `-2 s`. -/
theorem integral_signVariable_cube {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∫ v in (0 : ℝ)..1, signVariable s v ^ 3 = -(2 * s) := by
  have h := integral_comp_signVariable (fun w => w ^ 3) hs0 hs1
  rw [h]
  ring

/-! ### The realising family on the unit square -/

/-- The unit square with Lebesgue measure. -/
noncomputable def squareMeasure : Measure (ℝ × ℝ) := unitMeasure.prod unitMeasure

instance : IsProbabilityMeasure squareMeasure := by
  unfold squareMeasure
  infer_instance

/-- The realising family: amplitude `A`, profile in the first coordinate, and in the second
coordinate an independent centred four-point variable whose signed third moment is chosen at
each separation to give `E (X_ℓ)³ = -2 A³ ℓ` for `0 < ℓ < 1` (under the hypotheses of
`integral_realization_cube`: `ζ` concave and nondecreasing on `[0, ∞)` with `ζ 0 = 0` and
`ζ 3 ≤ 1`). -/
noncomputable def realization (ζ : ℝ → ℝ) (A ℓ : ℝ) (z : ℝ × ℝ) : ℝ :=
  A * profile ζ ℓ z.1 * signVariable (ℓ / profileMoment ζ 3 ℓ) z.2

theorem measurable_realization (A : ℝ) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    Measurable (realization ζ A ℓ) :=
  (measurable_const.mul ((measurable_profile hℓ0 hℓ1).comp measurable_fst)).mul
    ((measurable_signVariable _).comp measurable_snd)

theorem abs_realization {A : ℝ} (hA : 0 ≤ A) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (z : ℝ × ℝ) :
    |realization ζ A ℓ z| =
      A * profile ζ ℓ z.1 * |signVariable (ℓ / profileMoment ζ 3 ℓ) z.2| := by
  rw [realization, abs_mul, abs_of_nonneg (mul_nonneg hA (profile_nonneg hℓ0 _))]

theorem abs_realization_le {A : ℝ} (hA : 0 ≤ A) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (z : ℝ × ℝ) : |realization ζ A ℓ z| ≤ 2 * A := by
  rw [abs_realization hA hℓ0]
  have h1 : A * profile ζ ℓ z.1 ≤ A := mul_le_of_le_one_right hA (profile_le_one hℓ0 hℓ1 _)
  have h2 := abs_signVariable_le (ℓ / profileMoment ζ 3 ℓ) z.2
  have h3 : 0 ≤ A * profile ζ ℓ z.1 := mul_nonneg hA (profile_nonneg hℓ0 _)
  nlinarith [abs_nonneg (signVariable (ℓ / profileMoment ζ 3 ℓ) z.2)]

/-- The absolute structure functions of the realising family. -/
theorem structureFunction_realization {A : ℝ} (hA : 0 ≤ A) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (p : ℝ) :
    structureFunction squareMeasure (realization ζ A) p ℓ =
      A ^ p * profileMoment ζ p ℓ * ((2 ^ p + 2) / 3) := by
  have h1 : ∀ z : ℝ × ℝ, |realization ζ A ℓ z| ^ p =
      A ^ p * profile ζ ℓ z.1 ^ p * |signVariable (ℓ / profileMoment ζ 3 ℓ) z.2| ^ p := fun z => by
    rw [abs_realization hA hℓ0, Real.mul_rpow (mul_nonneg hA (profile_nonneg hℓ0 _))
      (abs_nonneg _), Real.mul_rpow hA (profile_nonneg hℓ0 _)]
  simp only [structureFunction, absMoment, h1]
  rw [squareMeasure, integral_prod_mul (fun u => A ^ p * profile ζ ℓ u ^ p)
      (fun v => |signVariable (ℓ / profileMoment ζ 3 ℓ) v| ^ p), integral_unitMeasure,
    integral_unitMeasure, intervalIntegral.integral_const_mul, integral_abs_signVariable_rpow]
  simp [profileMoment]

theorem realization_hasScalingExponent (hc : ConcaveOn ℝ (Ici 0) ζ) (hm : MonotoneOn ζ (Ici 0))
    (h0 : ζ 0 = 0) {A : ℝ} (hA : 0 < A) {p : ℝ} (hp : 0 ≤ p) :
    HasScalingExponent (structureFunction squareMeasure (realization ζ A) p) (ζ p) := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [h0]
    exact structureFunction_zero_hasScalingExponent _
  · have hAp : 0 < A ^ p := Real.rpow_pos_of_pos hA p
    have hκ : 0 < ((2 : ℝ) ^ p + 2) / 3 := by positivity
    refine hasScalingExponent_of_bounds_log (c := A ^ p * (((2 : ℝ) ^ p + 2) / 3))
      (C := A ^ p * (((2 : ℝ) ^ p + 2) / 3) * (1 + ζ p)) (by positivity) ?_
    filter_upwards [eventually_small] with ℓ hs
    rw [structureFunction_realization hA.le hs.1.le]
    obtain ⟨hlow, hup⟩ := profileMoment_bounds hc hm h0 hp hs.1 hs.2
    constructor
    · calc A ^ p * (((2 : ℝ) ^ p + 2) / 3) * ℓ ^ ζ p
          = A ^ p * ℓ ^ ζ p * (((2 : ℝ) ^ p + 2) / 3) := by ring
        _ ≤ A ^ p * profileMoment ζ p ℓ * (((2 : ℝ) ^ p + 2) / 3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hAp.le) hκ.le
    · calc A ^ p * profileMoment ζ p ℓ * (((2 : ℝ) ^ p + 2) / 3)
          ≤ A ^ p * ((1 + ζ p) * (1 + |Real.log ℓ|) * ℓ ^ ζ p) * (((2 : ℝ) ^ p + 2) / 3) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup hAp.le) hκ.le
        _ = A ^ p * (((2 : ℝ) ^ p + 2) / 3) * (1 + ζ p) * (1 + |Real.log ℓ|) * ℓ ^ ζ p := by ring

/-- The realising family has exponent function `ζ`. -/
theorem realization_hasExponents (hc : ConcaveOn ℝ (Ici 0) ζ) (hm : MonotoneOn ζ (Ici 0))
    (h0 : ζ 0 = 0) {A : ℝ} (hA : 0 < A) : HasExponents squareMeasure (realization ζ A) ζ where
  measurable := by
    filter_upwards [eventually_small] with ℓ hs
    exact (measurable_realization A hs.1 hs.2.le).aestronglyMeasurable
  integrable := fun p hp => by
    filter_upwards [eventually_small] with ℓ hs
    exact integrable_abs_rpow_of_bounded
      (measurable_realization A hs.1 hs.2.le).aestronglyMeasurable hp
      (ae_of_all _ (abs_realization_le hA.le hs.1.le hs.2.le))
  exponent := fun p hp => realization_hasScalingExponent hc hm h0 hA hp

/-- The sign-bias parameter `ℓ / E (profile³)` of the realising family lies in `(0, 1]`. -/
theorem bias_mem (hc : ConcaveOn ℝ (Ici 0) ζ) (hm : MonotoneOn ζ (Ici 0)) (h0 : ζ 0 = 0)
    (h3 : ζ 3 ≤ 1) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    0 < profileMoment ζ 3 ℓ ∧ 0 ≤ ℓ / profileMoment ζ 3 ℓ ∧ ℓ / profileMoment ζ 3 ℓ ≤ 1 := by
  have hPM := (profileMoment_bounds hc hm h0 (by norm_num : (0 : ℝ) < 3) hℓ0 hℓ1).1
  have hℓle : ℓ ≤ ℓ ^ ζ 3 := by
    have := Real.rpow_le_rpow_of_exponent_ge hℓ0 hℓ1.le h3
    rwa [Real.rpow_one] at this
  have hPMpos : 0 < profileMoment ζ 3 ℓ := lt_of_lt_of_le hℓ0 (hℓle.trans hPM)
  exact ⟨hPMpos, div_nonneg hℓ0.le hPMpos.le, (div_le_one hPMpos).mpr (hℓle.trans hPM)⟩

/-- **The realising family is centred**: `E X_ℓ = 0` for `0 < ℓ < 1`. -/
theorem integral_realization (hc : ConcaveOn ℝ (Ici 0) ζ) (hm : MonotoneOn ζ (Ici 0))
    (h0 : ζ 0 = 0) (h3 : ζ 3 ≤ 1) (A : ℝ) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ∫ z, realization ζ A ℓ z ∂squareMeasure = 0 := by
  obtain ⟨-, hs0, hs1⟩ := bias_mem hc hm h0 h3 hℓ0 hℓ1
  simp only [realization]
  rw [squareMeasure, integral_prod_mul (fun u => A * profile ζ ℓ u)
      (fun v => signVariable (ℓ / profileMoment ζ 3 ℓ) v), integral_unitMeasure,
    integral_unitMeasure, integral_signVariable hs0 hs1, mul_zero]

/-- **The exact flux law of the realising family**: `E (X_ℓ)³ = -2 A³ ℓ` for `0 < ℓ < 1`. -/
theorem integral_realization_cube (hc : ConcaveOn ℝ (Ici 0) ζ) (hm : MonotoneOn ζ (Ici 0))
    (h0 : ζ 0 = 0) (h3 : ζ 3 ≤ 1) (A : ℝ) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ∫ z, realization ζ A ℓ z ^ 3 ∂squareMeasure = -(2 * A ^ 3 * ℓ) := by
  obtain ⟨hPMpos, hs0, hs1⟩ := bias_mem hc hm h0 h3 hℓ0 hℓ1
  have hfun : ∀ z : ℝ × ℝ, realization ζ A ℓ z ^ 3 =
      A ^ 3 * profile ζ ℓ z.1 ^ (3 : ℝ) * signVariable (ℓ / profileMoment ζ 3 ℓ) z.2 ^ 3 := by
    intro z
    have h : profile ζ ℓ z.1 ^ (3 : ℝ) = profile ζ ℓ z.1 ^ 3 := by
      rw [← Real.rpow_natCast]
      norm_num
    rw [h, realization, mul_pow, mul_pow]
  simp only [hfun]
  rw [squareMeasure, integral_prod_mul (fun u => A ^ 3 * profile ζ ℓ u ^ (3 : ℝ))
      (fun v => signVariable (ℓ / profileMoment ζ 3 ℓ) v ^ 3), integral_unitMeasure,
    integral_unitMeasure, intervalIntegral.integral_const_mul,
    integral_signVariable_cube hs0 hs1]
  have hne : profileMoment ζ 3 ℓ ≠ 0 := hPMpos.ne'
  show A ^ 3 * profileMoment ζ 3 ℓ * -(2 * (ℓ / profileMoment ζ 3 ℓ)) = -(2 * A ^ 3 * ℓ)
  field_simp

/-! ### The realisation and characterisation theorems -/

/-- **Realisation theorem.**  Let `ζ` be concave and nondecreasing on `[0, ∞)` with `ζ 0 = 0` and
`ζ 3 ≤ 1`, and let `c > 0`.  Then there is a family `X_ℓ` of random variables on the unit square
such that, for all `0 < ℓ < 1`:

* `X_ℓ` is measurable and bounded uniformly in the scale;
* `X_ℓ` is centred: `E X_ℓ = 0`;
* the exact flux law `E (X_ℓ)³ = -c ℓ` holds;

and whose structure functions have exactly the exponents `ζ p`, for every real `p ≥ 0`. -/
theorem exists_realization (hc : ConcaveOn ℝ (Ici 0) ζ) (hm : MonotoneOn ζ (Ici 0))
    (h0 : ζ 0 = 0) (h3 : ζ 3 ≤ 1) {c : ℝ} (hcpos : 0 < c) :
    ∃ (X : ℝ → ℝ × ℝ → ℝ) (M : ℝ), HasExponents squareMeasure X ζ ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → Measurable (X ℓ)) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∀ ω, |X ℓ ω| ≤ M) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ∂squareMeasure = 0) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ^ 3 ∂squareMeasure = -(c * ℓ)) := by
  have hc2 : 0 < c / 2 := by positivity
  have hA : 0 < (c / 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hc2 _
  have hA3 : ((c / 2) ^ (1 / 3 : ℝ)) ^ 3 = c / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc2.le]
    norm_num
  refine ⟨realization ζ ((c / 2) ^ (1 / 3 : ℝ)), 2 * (c / 2) ^ (1 / 3 : ℝ),
    realization_hasExponents hc hm h0 hA, fun ℓ h1 h2 => measurable_realization _ h1 h2.le,
    fun ℓ h1 h2 ω => abs_realization_le hA.le h1.le h2.le ω,
    fun ℓ h1 h2 => integral_realization hc hm h0 h3 _ h1 h2, fun ℓ h1 h2 => ?_⟩
  rw [integral_realization_cube hc hm h0 h3 _ h1 h2, hA3]
  ring

/-- The realisation theorem in Kolmogorov's normalisation: for `ε > 0` the family is centred,
bounded, and satisfies `E (X_ℓ)³ = -(4/5) ε ℓ` exactly, for every `0 < ℓ < 1`. -/
theorem exists_realization_fourFifths (hc : ConcaveOn ℝ (Ici 0) ζ) (hm : MonotoneOn ζ (Ici 0))
    (h0 : ζ 0 = 0) (h3 : ζ 3 ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (X : ℝ → ℝ × ℝ → ℝ) (M : ℝ), HasExponents squareMeasure X ζ ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∀ ω, |X ℓ ω| ≤ M) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ∂squareMeasure = 0) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ^ 3 ∂squareMeasure = -(4 / 5) * ε * ℓ) := by
  obtain ⟨X, M, hX, -, hbdd, hmean, hflux⟩ :=
    exists_realization hc hm h0 h3 (show (0 : ℝ) < 4 / 5 * ε by positivity)
  refine ⟨X, M, hX, hbdd, hmean, fun ℓ h1 h2 => ?_⟩
  rw [hflux ℓ h1 h2]
  ring

/-- **Necessity of the four conditions**, on an arbitrary probability space. -/
theorem HasExponents.constraints {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → ℝ} (hX : HasExponents μ X ζ) {M c : ℝ} (hc : 0 < c)
    (hbdd : ∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂μ, |X ℓ ω| ≤ M)
    (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ ω, X ℓ ω ^ 3 ∂μ|) :
    ConcaveOn ℝ (Ici 0) ζ ∧ MonotoneOn ζ (Ici 0) ∧ ζ 0 = 0 ∧ ζ 3 ≤ 1 :=
  ⟨hX.concaveOn, hX.monotoneOn_of_bounded hbdd, hX.zero, hX.three_le_one_of_flux hc hflux⟩

/-- **Characterisation of the exponent functions of bounded families with a flux law.**  A
function `ζ` is the exponent function of a uniformly bounded, centred family of real random
variables satisfying an exact signed third-moment law `E (X_ℓ)³ = -c ℓ` at small scales if and
only if it is concave and nondecreasing on `[0, ∞)`, `ζ 0 = 0` and `ζ 3 ≤ 1`.

No spatial homogeneity, increment-additivity relation or fluid equation is imposed on the family:
this is a statement about one-scale statistics.  It shows that the moment inequalities, the
boundedness and the flux law do not, by themselves, single out an exponent function. -/
theorem exponents_characterization (ζ : ℝ → ℝ) :
    (∃ (X : ℝ → ℝ × ℝ → ℝ) (M c : ℝ), 0 < c ∧ HasExponents squareMeasure X ζ ∧
        (∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂squareMeasure, |X ℓ ω| ≤ M) ∧
        (∀ᶠ ℓ in 𝓝[>] 0, ∫ ω, X ℓ ω ∂squareMeasure = 0) ∧
        (∀ᶠ ℓ in 𝓝[>] 0, ∫ ω, X ℓ ω ^ 3 ∂squareMeasure = -(c * ℓ))) ↔
      ConcaveOn ℝ (Ici 0) ζ ∧ MonotoneOn ζ (Ici 0) ∧ ζ 0 = 0 ∧ ζ 3 ≤ 1 := by
  constructor
  · rintro ⟨X, M, c, hc, hX, hbdd, -, hflux⟩
    refine hX.constraints hc hbdd ?_
    filter_upwards [hflux, eventually_small] with ℓ hℓ hs
    rw [hℓ, abs_neg, abs_of_pos (mul_pos hc hs.1)]
  · rintro ⟨hc, hm, h0, h3⟩
    obtain ⟨X, M, hX, -, hbdd, hmean, hflux⟩ := exists_realization hc hm h0 h3 one_pos
    refine ⟨X, M, 1, one_pos, hX, ?_, ?_, ?_⟩
    · filter_upwards [eventually_small] with ℓ hs
      exact ae_of_all _ (hbdd ℓ hs.1 hs.2)
    · filter_upwards [eventually_small] with ℓ hs
      exact hmean ℓ hs.1 hs.2
    · filter_upwards [eventually_small] with ℓ hs
      exact hflux ℓ hs.1 hs.2

end Intermittency
