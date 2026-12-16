/-
Intermittency/SupportingLines.lean

Facts about the construction of section 3 that the paper states in passing: the sets of
dominating slopes, the monotonicity of the amplitude in the uniform variable, the law of the
codimension coordinate, the exponents as the lower envelope of the supporting lines, and the
local slope of log-corrected power laws.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.TailLaw

/-!
# Supporting lines and the amplitude of the realisation theorem

Let `ζ` be concave and nondecreasing on `[0, ∞)`.  The construction of section 3 uses the set
`H(τ) = dominatingSlopes ζ τ` of slopes `h ≥ 0` for which the line `q ↦ τ + q h` dominates `ζ`,
its least element `G(τ)`, the amplitude `Y_ℓ(u) = ℓ ^ G(τ(u))` (`profile`) of a uniform variable
`u ∈ (0, 1]`, and the coordinate `τ(u) = log u / log ℓ`.  This file proves the facts about them
that the paper states without a separate proof.

* **The sets `H(τ)`.**  `H(τ)` is closed (`isClosed_dominatingSlopes`), contains every number
  larger than one of its elements (`mem_dominatingSlopes_of_le`) and grows with `τ`
  (`dominatingSlopes_mono`).  Hence `G(τ) ∈ H(τ)` whenever `H(τ)` is nonempty
  (`sInf_mem_dominatingSlopes`), `H(τ) = [G(τ), ∞)` (`dominatingSlopes_eq_Ici`), and `G` is
  nonincreasing (`sInf_dominatingSlopes_le_of_le`, `antitoneOn_sInf_dominatingSlopes`).
* **The amplitude.**  For `0 < ℓ ≤ 1`, `Y_ℓ` is a nonincreasing function of `u`
  (`antitoneOn_profile`, `antitoneOn_profile_Ioc`), hence measurable (`measurable_profile`).
* **The codimension coordinate.**  `u = ℓ ^ τ(u)` (`rpow_log_div_log_eq`), and for `0 < ℓ < 1`
  and `s ≥ 0`, `P(τ(u) ≥ s) = ℓ ^ s` (`unitMeasure_le_log_div_log`,
  `unitMeasure_real_le_log_div_log`).
* **The lower envelope.**  For `p > 0`, `ζ_p = min_τ [τ + p G(τ)]`
  (`isLeast_add_mul_sInf_dominatingSlopes`).
* **Log-corrected slopes.**  `f x = A x^α (-log x + K)` has local slope
  `ℓ f'(ℓ) / f(ℓ) = α - 1 / (-log ℓ + K)` (`logCorrected_local_slope_rpow`; the case `α = 3/2` is
  `logCorrected_local_slope`).  For the Burgers exponents `min p 1` the first amplitude moment
  `M(ℓ) = ℓ (1 + |log ℓ|)` has local slope `1 - 1 / (1 + |log ℓ|) < 1`
  (`profileMoment_min_one_local_slope`, `profileMoment_min_one_local_slope_lt_one`), while its
  scaling exponent is `1` (`hasScalingExponent_profileMoment_min_one`).
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

variable {ζ : ℝ → ℝ}

/-! ### The sets of dominating slopes -/

/-- **The set `H(τ)` of dominating slopes is closed.** -/
theorem isClosed_dominatingSlopes (ζ : ℝ → ℝ) (τ : ℝ) : IsClosed (dominatingSlopes ζ τ) := by
  have h : dominatingSlopes ζ τ = Ici 0 ∩ ⋂ p ∈ Ici (0 : ℝ), {h : ℝ | ζ p ≤ τ + p * h} := by
    ext h
    simp [dominatingSlopes]
  rw [h]
  exact isClosed_Ici.inter (isClosed_biInter fun p _ =>
    isClosed_le continuous_const (continuous_const.add (continuous_const.mul continuous_id)))

/-- **`H(τ)` contains every number larger than one of its elements.** -/
theorem mem_dominatingSlopes_of_le {τ h h' : ℝ} (hh : h ∈ dominatingSlopes ζ τ) (hle : h ≤ h') :
    h' ∈ dominatingSlopes ζ τ :=
  ⟨hh.1.trans hle, fun p hp => (hh.2 p hp).trans (by linarith [mul_le_mul_of_nonneg_left hle hp])⟩

/-- **A nonempty `H(τ)` is the half-line `[G(τ), ∞)`**, where `G(τ) = inf H(τ)`. -/
theorem dominatingSlopes_eq_Ici {τ : ℝ} (hne : (dominatingSlopes ζ τ).Nonempty) :
    dominatingSlopes ζ τ = Ici (sInf (dominatingSlopes ζ τ)) := by
  ext h
  exact ⟨fun hh => csInf_le (bddBelow_dominatingSlopes ζ τ) hh,
    fun hh => mem_dominatingSlopes_of_le (sInf_mem_dominatingSlopes hne) hh⟩

/-- **The least dominating slope is nonincreasing.**  If `τ ≤ τ'` and `H(τ)` is nonempty, then
`G(τ') ≤ G(τ)`. -/
theorem sInf_dominatingSlopes_le_of_le {τ τ' : ℝ} (hττ' : τ ≤ τ')
    (hne : (dominatingSlopes ζ τ).Nonempty) :
    sInf (dominatingSlopes ζ τ') ≤ sInf (dominatingSlopes ζ τ) :=
  csInf_le_csInf (bddBelow_dominatingSlopes ζ τ') hne (dominatingSlopes_mono hττ')

/-- `G` is nonincreasing on the intercepts `τ` with nonempty `H(τ)`. -/
theorem antitoneOn_sInf_dominatingSlopes :
    AntitoneOn (fun τ => sInf (dominatingSlopes ζ τ)) {τ | (dominatingSlopes ζ τ).Nonempty} :=
  fun _ hτ _ _ hττ' => sInf_dominatingSlopes_le_of_le hττ' hτ

/-! ### The amplitude as a function of the uniform variable -/

/-- **The amplitude `Y_ℓ` is a nonincreasing function of `u`.**  For `0 < ℓ ≤ 1` the profile
`u ↦ ℓ ^ G(log u / log ℓ)` is nonincreasing on `(0, ∞)`. -/
theorem antitoneOn_profile {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    AntitoneOn (profile ζ ℓ) (Ioi 0) := fun _ hu _ _ huv =>
  amplitude_mono hℓ0 hℓ1
    (div_le_div_of_nonpos_of_le (Real.log_nonpos hℓ0.le hℓ1) (Real.log_le_log hu huv))

/-- For `0 < ℓ ≤ 1` the amplitude `Y_ℓ` is a nonincreasing function of `u ∈ (0, 1]`. -/
theorem antitoneOn_profile_Ioc {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    AntitoneOn (profile ζ ℓ) (Ioc 0 1) :=
  (antitoneOn_profile hℓ0 hℓ1).mono Ioc_subset_Ioi_self

/-! ### The codimension coordinate -/

/-- The coordinate `τ(u) = log u / log ℓ` satisfies `u = ℓ ^ τ(u)` for `u > 0`, `ℓ > 0` and
`ℓ ≠ 1`. -/
theorem rpow_log_div_log_eq {ℓ u : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≠ 1) (hu : 0 < u) :
    ℓ ^ (Real.log u / Real.log ℓ) = u := by
  have hne : Real.log ℓ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hℓ0 hℓ1
  rw [Real.rpow_def_of_pos hℓ0, mul_div_cancel₀ _ hne, Real.exp_log hu]

/-- **The law of the codimension coordinate.**  For `0 < ℓ < 1`, `u` uniform on `(0, 1]` and
`τ(u) = log u / log ℓ`, so that `u = ℓ ^ τ(u)`, the event `τ(u) ≥ s` has probability `ℓ ^ s` for
every `s ≥ 0`. -/
theorem unitMeasure_le_log_div_log {ℓ s : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hs : 0 ≤ s) :
    unitMeasure {u | s ≤ Real.log u / Real.log ℓ} = ENNReal.ofReal (ℓ ^ s) := by
  have hlog : Real.log ℓ < 0 := Real.log_neg hℓ0 hℓ1
  have hpow1 : ℓ ^ s ≤ 1 := Real.rpow_le_one hℓ0.le hℓ1.le hs
  have hset : {u | s ≤ Real.log u / Real.log ℓ} ∩ Ioc 0 1 = Ioc 0 (ℓ ^ s) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨h, hu0, -⟩
      refine ⟨hu0, ?_⟩
      rw [le_div_iff_of_neg hlog, ← Real.log_rpow hℓ0] at h
      exact (Real.log_le_log_iff hu0 (Real.rpow_pos_of_pos hℓ0 s)).mp h
    · rintro ⟨hu0, hu⟩
      refine ⟨?_, hu0, hu.trans hpow1⟩
      rw [le_div_iff_of_neg hlog, ← Real.log_rpow hℓ0]
      exact Real.log_le_log hu0 hu
  rw [unitMeasure, Measure.restrict_apply' measurableSet_Ioc, hset, Real.volume_Ioc, sub_zero]

/-- The law of the codimension coordinate, as a real number: `P(τ(u) ≥ s) = ℓ ^ s` for
`0 < ℓ < 1` and `s ≥ 0`. -/
theorem unitMeasure_real_le_log_div_log {ℓ s : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hs : 0 ≤ s) :
    unitMeasure.real {u | s ≤ Real.log u / Real.log ℓ} = ℓ ^ s := by
  rw [measureReal_def, unitMeasure_le_log_div_log hℓ0 hℓ1 hs,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hℓ0.le s)]

/-! ### The exponents as the lower envelope of the supporting lines -/

/-- **The exponents are the lower envelope of the supporting lines.**  Let `ζ` be concave and
nondecreasing on `[0, ∞)` with `ζ 0 ≥ 0` (in the paper `ζ 0 = 0`), and let `p > 0`.  Then
`ζ p = min_τ [τ + p G(τ)]`, where `τ` runs over the intercepts `τ ≥ 0` with nonempty `H(τ)` and
`G(τ) = inf H(τ)` is the least dominating slope.  The minimum is attained at the intercept
`τ = ζ p - p h` of a supporting line at `p` with slope `h ≥ 0`. -/
theorem isLeast_add_mul_sInf_dominatingSlopes (hc : ConcaveOn ℝ (Ici 0) ζ)
    (hm : MonotoneOn ζ (Ici 0)) (h0 : 0 ≤ ζ 0) {p : ℝ} (hp : 0 < p) :
    IsLeast {v | ∃ τ, 0 ≤ τ ∧ (dominatingSlopes ζ τ).Nonempty ∧
      v = τ + p * sInf (dominatingSlopes ζ τ)} (ζ p) := by
  obtain ⟨h, hh, hsup⟩ := exists_supporting_line hc hm hp
  have hτ : 0 ≤ ζ p - p * h := by
    have := hsup 0 le_rfl
    linarith
  have hmem : h ∈ dominatingSlopes ζ (ζ p - p * h) :=
    ⟨hh, fun q hq => by
      have := hsup q hq
      linarith⟩
  have hle : ∀ τ, (dominatingSlopes ζ τ).Nonempty →
      ζ p ≤ τ + p * sInf (dominatingSlopes ζ τ) :=
    fun τ hne => (sInf_mem_dominatingSlopes hne).2 p hp.le
  refine ⟨⟨ζ p - p * h, hτ, ⟨h, hmem⟩, ?_⟩, ?_⟩
  · have h1 := hle _ ⟨h, hmem⟩
    have h2 : sInf (dominatingSlopes ζ (ζ p - p * h)) ≤ h :=
      csInf_le (bddBelow_dominatingSlopes ζ _) hmem
    have h3 := mul_le_mul_of_nonneg_left h2 hp.le
    linarith
  · rintro _ ⟨τ, -, hne, rfl⟩
    exact hle τ hne

/-! ### Local slopes of log-corrected power laws -/

/-- **Local slope of a log-corrected power law.**  If `f x = A x^α (-log x + K)` near `ℓ > 0`,
with `A ≠ 0` and `-log ℓ + K > 0`, then the local slope is
`ℓ f'(ℓ) / f(ℓ) = α - 1 / (-log ℓ + K)`.  The case `α = 3/2` is `logCorrected_local_slope`. -/
theorem logCorrected_local_slope_rpow {f : ℝ → ℝ} {A K α ℓ : ℝ} (hA : A ≠ 0) (hℓ : 0 < ℓ)
    (hK : 0 < -Real.log ℓ + K)
    (hf : ∀ᶠ x in 𝓝 ℓ, f x = A * x ^ α * (-Real.log x + K)) :
    ℓ * deriv f ℓ / f ℓ = α - 1 / (-Real.log ℓ + K) := by
  have hd : HasDerivAt (fun x => A * x ^ α * (-Real.log x + K))
      (A * (α * ℓ ^ (α - 1)) * (-Real.log ℓ + K) + A * ℓ ^ α * -ℓ⁻¹) ℓ :=
    ((Real.hasDerivAt_rpow_const (Or.inl hℓ.ne')).const_mul A).mul
      ((Real.hasDerivAt_log hℓ.ne').neg.add_const K)
  rw [(hd.congr_of_eventuallyEq hf).deriv, hf.self_of_nhds]
  have h1 : ℓ ^ (α - 1) = ℓ ^ α / ℓ := Real.rpow_sub_one hℓ.ne' _
  have h2 : ℓ ^ α ≠ 0 := (Real.rpow_pos_of_pos hℓ _).ne'
  have h3 : ℓ ≠ 0 := hℓ.ne'
  have h4 : -Real.log ℓ + K ≠ 0 := hK.ne'
  rw [h1]
  field_simp
  ring

/-- **The local slope of the first Burgers amplitude moment.**  For the Burgers exponents
`ζ p = min p 1` and `0 < ℓ < 1`, the first amplitude moment `M(ℓ) = ℓ (1 + |log ℓ|)`
(`profileMoment_min_one`) has local slope `ℓ M'(ℓ) / M(ℓ) = 1 - 1 / (1 + |log ℓ|)`. -/
theorem profileMoment_min_one_local_slope {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ℓ * deriv (fun x => profileMoment (fun p => min p 1) 1 x) ℓ /
        profileMoment (fun p => min p 1) 1 ℓ = 1 - 1 / (1 + |Real.log ℓ|) := by
  have hlog : Real.log ℓ < 0 := Real.log_neg hℓ0 hℓ1
  have hf : ∀ᶠ x in 𝓝 ℓ, profileMoment (fun p => min p 1) 1 x =
      1 * x ^ (1 : ℝ) * (-Real.log x + 1) := by
    filter_upwards [Ioo_mem_nhds hℓ0 hℓ1] with x hx
    rw [profileMoment_min_one hx.1 hx.2, Real.rpow_one, one_mul,
      abs_of_neg (Real.log_neg hx.1 hx.2)]
    ring
  rw [logCorrected_local_slope_rpow one_ne_zero hℓ0 (by linarith) hf, abs_of_neg hlog]
  ring

/-- **The local slope of the first Burgers amplitude moment stays below the exponent.**  For
`0 < ℓ < 1`, `ℓ M'(ℓ) / M(ℓ) < 1`, while `M` has scaling exponent `1`
(`hasScalingExponent_profileMoment_min_one`). -/
theorem profileMoment_min_one_local_slope_lt_one {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ℓ * deriv (fun x => profileMoment (fun p => min p 1) 1 x) ℓ /
        profileMoment (fun p => min p 1) 1 ℓ < 1 := by
  rw [profileMoment_min_one_local_slope hℓ0 hℓ1]
  have : 0 < 1 / (1 + |Real.log ℓ|) := by positivity
  linarith

/-- **The first Burgers amplitude moment has scaling exponent `1`.**  The logarithmic factor of
`M(ℓ) = ℓ (1 + |log ℓ|)` does not change the exponent `ζ 1 = 1`. -/
theorem hasScalingExponent_profileMoment_min_one :
    HasScalingExponent (fun ℓ => profileMoment (fun p => min p 1) 1 ℓ) 1 := by
  refine hasScalingExponent_of_bounds_log (c := 1) (C := 1) one_pos ?_
  filter_upwards [eventually_small] with ℓ hs
  rw [profileMoment_min_one hs.1 hs.2, Real.rpow_one, one_mul, one_mul]
  exact ⟨le_mul_of_one_le_right hs.1.le (le_add_of_nonneg_right (abs_nonneg _)),
    (mul_comm _ _).le⟩

end Intermittency
