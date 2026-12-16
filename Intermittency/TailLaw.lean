/-
Intermittency/TailLaw.lean

The exact tail law of the constructed amplitude, the formula of the exponents in terms of the tail
exponent, and the tail exponents of the classical exponent functions.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Realization
public import Intermittency.Models

/-!
# The probability of large amplitudes

For an exponent function `ζ` and a slope `h`, let `C(h) = sup_{q ≥ 0} (ζ q - q h)`
(`tailExponent`) when this supremum is finite (`BddAbove (tailValues ζ h)`).  The amplitude
`Y_ℓ = profile ζ ℓ` of the realisation theorem (`Intermittency.Realization`) obeys an exact tail
law, and `C` can be computed for the classical exponent functions.

* `tail_law`, `tail_law_of_not_bddAbove`: for `ζ 0 = 0`, `0 < ℓ < 1` and `h ≥ 0`, the probability
  that `Y_ℓ ≥ ℓ ^ h` is `ℓ ^ C(h)` when `C(h)` is finite and `0` otherwise.  No concavity is needed.
* `tailExponent_nonneg`, `tailExponent_antitone`: `C ≥ 0` and `C` is nonincreasing.
* `isLeast_mul_add_tailExponent`: for `ζ` concave and nondecreasing on `[0, ∞)` and `p > 0`,
  `ζ p = min (p h + C(h))` over the slopes `h ≥ 0` with finite `C(h)`.
* `tail_bounds_realization`: the tail of `|X_ℓ| = A Y_ℓ |Z|`, with `1 ≤ |Z| ≤ 2`, lies between the
  tails of `Y_ℓ` at the thresholds `y / A` and `y / (2 A)`.
* The tail exponents and the amplitudes for the Kolmogorov exponents (`tailExponent_k41`,
  `profile_k41`), the β-model (`tailExponent_betaModel`, `profile_betaModel`), the Burgers
  exponents `min p 1` (`tailExponent_min_one`, `profile_min_one`) and the She–Leveque exponents
  (`tailExponent_sheLeveque`, `tailExponent_sheLeveque_of_ge`, `profile_sheLeveque_le`).  The
  largest She–Leveque amplitude `ℓ ^ (1/9)` has probability exactly `ℓ ^ 2`
  (`unitMeasure_profile_sheLeveque_eq`).
* `profileMoment_min_one`: for the Burgers exponents the first amplitude moment carries a
  logarithmic factor, `ℓ (1 + |log ℓ|)`.
* `absMoment_four_le_of_flux`, `flatness_le_of_flux`: a bounded random variable with
  `c ℓ ≤ |E X³|` has flatness at most `M³ / (c ℓ)`.
* `tailExponent_preshock`: for the exponents `min p (1 + p/3)` at the breaking time,
  `C(h) = (3/2) (1 - h)` for `1/3 ≤ h ≤ 1`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### The tail exponent -/

/-- The values `ζ q - q h` for `q ≥ 0`; their supremum is the exponent `C(h)` of the tail law. -/
def tailValues (ζ : ℝ → ℝ) (h : ℝ) : Set ℝ := (fun q => ζ q - q * h) '' Ici 0

/-- `C(h) = sup_{q ≥ 0} (ζ q - q h)` when the supremum is finite. -/
noncomputable def tailExponent (ζ : ℝ → ℝ) (h : ℝ) : ℝ := sSup (tailValues ζ h)

variable {ζ : ℝ → ℝ}

theorem mem_tailValues {h q : ℝ} (hq : 0 ≤ q) : ζ q - q * h ∈ tailValues ζ h :=
  mem_image_of_mem _ hq

theorem tailValues_nonempty (ζ : ℝ → ℝ) (h : ℝ) : (tailValues ζ h).Nonempty :=
  ⟨_, mem_tailValues (ζ := ζ) (h := h) (q := 0) le_rfl⟩

theorem mem_upperBounds_tailValues {h τ : ℝ} :
    τ ∈ upperBounds (tailValues ζ h) ↔ ∀ q, 0 ≤ q → ζ q - q * h ≤ τ := by
  constructor
  · exact fun hτ q hq => hτ (mem_tailValues hq)
  · rintro hτ _ ⟨q, hq, rfl⟩
    exact hτ q hq

theorem bddAbove_tailValues_iff {h : ℝ} :
    BddAbove (tailValues ζ h) ↔ ∃ τ, ∀ q, 0 ≤ q → ζ q - q * h ≤ τ :=
  ⟨fun ⟨τ, hτ⟩ => ⟨τ, mem_upperBounds_tailValues.mp hτ⟩,
    fun ⟨τ, hτ⟩ => ⟨τ, mem_upperBounds_tailValues.mpr hτ⟩⟩

theorem le_tailExponent {h q : ℝ} (hb : BddAbove (tailValues ζ h)) (hq : 0 ≤ q) :
    ζ q - q * h ≤ tailExponent ζ h :=
  le_csSup hb (mem_tailValues hq)

theorem tailExponent_le_iff {h τ : ℝ} (hb : BddAbove (tailValues ζ h)) :
    tailExponent ζ h ≤ τ ↔ ∀ q, 0 ≤ q → ζ q - q * h ≤ τ := by
  rw [tailExponent, csSup_le_iff hb (tailValues_nonempty ζ h), ← mem_upperBounds]
  exact mem_upperBounds_tailValues

/-- If `c` bounds `ζ q - q h` for `q ≥ 0` and the bound is attained, then `C(h) = c`. -/
theorem tailExponent_eq_of_attained {h c q₀ : ℝ} (hle : ∀ q, 0 ≤ q → ζ q - q * h ≤ c)
    (hq₀ : 0 ≤ q₀) (heq : ζ q₀ - q₀ * h = c) :
    BddAbove (tailValues ζ h) ∧ tailExponent ζ h = c := by
  have hg : IsGreatest (tailValues ζ h) c := by
    refine ⟨?_, mem_upperBounds_tailValues.mpr hle⟩
    rw [← heq]
    exact mem_tailValues hq₀
  exact ⟨hg.bddAbove, hg.csSup_eq⟩

/-- If `c` bounds `ζ q - q h` for `q ≥ 0` and the bound is approached, then `C(h) = c`. -/
theorem tailExponent_eq_of_approached {h c : ℝ} (hle : ∀ q, 0 ≤ q → ζ q - q * h ≤ c)
    (happ : ∀ w < c, ∃ q, 0 ≤ q ∧ w < ζ q - q * h) :
    BddAbove (tailValues ζ h) ∧ tailExponent ζ h = c := by
  refine ⟨⟨c, mem_upperBounds_tailValues.mpr hle⟩,
    csSup_eq_of_forall_le_of_forall_lt_exists_gt (tailValues_nonempty ζ h)
      (mem_upperBounds_tailValues.mpr hle) fun w hw => ?_⟩
  obtain ⟨q, hq, hlt⟩ := happ w hw
  exact ⟨_, mem_tailValues hq, hlt⟩

theorem not_bddAbove_tailValues {h : ℝ} (hub : ∀ τ, ∃ q, 0 ≤ q ∧ τ < ζ q - q * h) :
    ¬ BddAbove (tailValues ζ h) := fun hb => by
  obtain ⟨τ, hτ⟩ := bddAbove_tailValues_iff.mp hb
  obtain ⟨q, hq, hlt⟩ := hub τ
  exact (hτ q hq).not_gt hlt

/-- A linear lower bound `b + q m ≤ ζ q - q h` with `m > 0` makes `C(h)` infinite. -/
theorem not_bddAbove_tailValues_of_linear {h b m : ℝ} (hm : 0 < m)
    (hlow : ∀ q, 0 ≤ q → b + q * m ≤ ζ q - q * h) : ¬ BddAbove (tailValues ζ h) := by
  refine not_bddAbove_tailValues fun τ => ⟨(|τ - b| + 1) / m, by positivity, ?_⟩
  have h1 := hlow ((|τ - b| + 1) / m) (by positivity)
  rw [div_mul_cancel₀ _ hm.ne'] at h1
  linarith [le_abs_self (τ - b)]

/-- `C(h) ≥ 0` when `ζ 0 = 0` (take `q = 0`). -/
theorem tailExponent_nonneg (h0 : ζ 0 = 0) {h : ℝ} (hb : BddAbove (tailValues ζ h)) :
    0 ≤ tailExponent ζ h := by
  have h1 := le_tailExponent (q := 0) hb le_rfl
  rwa [h0, zero_mul, sub_zero] at h1

/-- **The tail exponent is nonincreasing.**  If `h ≤ h'` and `C(h)` is finite, then `C(h')` is
finite and `C(h') ≤ C(h)`. -/
theorem tailExponent_antitone {h h' : ℝ} (hhh : h ≤ h') (hb : BddAbove (tailValues ζ h)) :
    BddAbove (tailValues ζ h') ∧ tailExponent ζ h' ≤ tailExponent ζ h := by
  have key : ∀ q, 0 ≤ q → ζ q - q * h' ≤ tailExponent ζ h := fun q hq => by
    have h1 := le_tailExponent hb hq
    have h2 := mul_le_mul_of_nonneg_left hhh hq
    linarith
  have hb' : BddAbove (tailValues ζ h') := bddAbove_tailValues_iff.mpr ⟨_, key⟩
  exact ⟨hb', (tailExponent_le_iff hb').mpr key⟩

/-! ### Dominating slopes and the tail law -/

theorem mem_dominatingSlopes_iff {τ h : ℝ} :
    h ∈ dominatingSlopes ζ τ ↔ 0 ≤ h ∧ ∀ q, 0 ≤ q → ζ q - q * h ≤ τ := by
  constructor
  · rintro ⟨hh, hq⟩
    exact ⟨hh, fun q hq' => by linarith [hq q hq']⟩
  · rintro ⟨hh, hq⟩
    exact ⟨hh, fun q hq' => by linarith [hq q hq']⟩

/-- A slope `h` dominates `ζ` at intercept `τ` exactly when `h ≥ 0`, `C(h)` is finite and
`C(h) ≤ τ`. -/
theorem mem_dominatingSlopes_iff_tailExponent {τ h : ℝ} :
    h ∈ dominatingSlopes ζ τ ↔ 0 ≤ h ∧ BddAbove (tailValues ζ h) ∧ tailExponent ζ h ≤ τ := by
  rw [mem_dominatingSlopes_iff]
  constructor
  · rintro ⟨hh, hq⟩
    have hb : BddAbove (tailValues ζ h) := bddAbove_tailValues_iff.mpr ⟨τ, hq⟩
    exact ⟨hh, hb, (tailExponent_le_iff hb).mpr hq⟩
  · rintro ⟨hh, hb, hC⟩
    exact ⟨hh, (tailExponent_le_iff hb).mp hC⟩

/-- A least dominating slope `G` gives the amplitude `ℓ ^ G`. -/
theorem profile_eq_of_isLeast {ℓ u G : ℝ}
    (hG : IsLeast (dominatingSlopes ζ (Real.log u / Real.log ℓ)) G) : profile ζ ℓ u = ℓ ^ G := by
  rw [profile, amplitude_of_nonempty ⟨G, hG.1⟩, hG.csInf_eq]

/-- The least dominating slope, from the tail exponents. -/
theorem isLeast_dominatingSlopes {τ G : ℝ} (hG0 : 0 ≤ G) (hGb : BddAbove (tailValues ζ G))
    (hGτ : tailExponent ζ G ≤ τ)
    (hlow : ∀ h, 0 ≤ h → h < G → BddAbove (tailValues ζ h) → τ < tailExponent ζ h) :
    IsLeast (dominatingSlopes ζ τ) G := by
  refine ⟨mem_dominatingSlopes_iff_tailExponent.mpr ⟨hG0, hGb, hGτ⟩, fun h hh => ?_⟩
  obtain ⟨hh0, hhb, hhτ⟩ := mem_dominatingSlopes_iff_tailExponent.mp hh
  by_contra hlt
  exact (hlow h hh0 (not_le.mp hlt) hhb).not_ge hhτ

/-- The amplitude is at least `ℓ ^ h` exactly when `h` is a dominating slope. -/
theorem rpow_le_amplitude_iff {ℓ h τ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ℓ ^ h ≤ amplitude ζ ℓ τ ↔ h ∈ dominatingSlopes ζ τ := by
  by_cases hne : (dominatingSlopes ζ τ).Nonempty
  · rw [amplitude_of_nonempty hne, Real.rpow_le_rpow_left_iff_of_base_lt_one hℓ0 hℓ1]
    refine ⟨fun hG => ?_, fun hh => csInf_le (bddBelow_dominatingSlopes ζ τ) hh⟩
    have hmem := sInf_mem_dominatingSlopes hne
    refine ⟨hmem.1.trans hG, fun p hp => (hmem.2 p hp).trans ?_⟩
    linarith [mul_le_mul_of_nonneg_left hG hp]
  · rw [amplitude_of_empty hne]
    exact ⟨fun h1 => absurd h1 (not_le.mpr (Real.rpow_pos_of_pos hℓ0 h)),
      fun hh => absurd ⟨h, hh⟩ hne⟩

theorem rpow_le_profile_iff {ℓ h u : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ℓ ^ h ≤ profile ζ ℓ u ↔ h ∈ dominatingSlopes ζ (Real.log u / Real.log ℓ) :=
  rpow_le_amplitude_iff hℓ0 hℓ1

private theorem log_div_log_nonneg {ℓ u : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hu : u ∈ Ioc 0 1) :
    0 ≤ Real.log u / Real.log ℓ :=
  div_nonneg_of_nonpos (Real.log_nonpos hu.1.le hu.2) (Real.log_neg hℓ0 hℓ1).le

private theorem le_log_div_log_iff {ℓ u c : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hu : 0 < u) :
    c ≤ Real.log u / Real.log ℓ ↔ u ≤ ℓ ^ c := by
  rw [le_div_iff_of_neg (Real.log_neg hℓ0 hℓ1), ← Real.log_rpow hℓ0,
    Real.log_le_log_iff hu (Real.rpow_pos_of_pos hℓ0 c)]

private theorem rpow_log_div_log {ℓ u : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hu : 0 < u) :
    ℓ ^ (Real.log u / Real.log ℓ) = u := by
  have hne : Real.log ℓ ≠ 0 := (Real.log_neg hℓ0 hℓ1).ne
  rw [Real.rpow_def_of_pos hℓ0, mul_div_cancel₀ _ hne, Real.exp_log hu]

/-- **The exact tail law, finite case.**  Let `ζ 0 = 0`, `0 < ℓ < 1` and `h ≥ 0`, and suppose
that `C(h) = sup_{q ≥ 0} (ζ q - q h)` is finite.  Then the amplitude `Y_ℓ`, for `u` uniform on
`(0, 1]`, satisfies `P (Y_ℓ ≥ ℓ ^ h) = ℓ ^ C(h)`.  No concavity of `ζ` is needed. -/
theorem tail_law (h0 : ζ 0 = 0) {ℓ h : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hh : 0 ≤ h)
    (hb : BddAbove (tailValues ζ h)) :
    unitMeasure {u | ℓ ^ h ≤ profile ζ ℓ u} = ENNReal.ofReal (ℓ ^ tailExponent ζ h) := by
  have hpow1 : ℓ ^ tailExponent ζ h ≤ 1 :=
    Real.rpow_le_one hℓ0.le hℓ1.le (tailExponent_nonneg h0 hb)
  have hset : {u | ℓ ^ h ≤ profile ζ ℓ u} ∩ Ioc 0 1 = Ioc 0 (ℓ ^ tailExponent ζ h) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, rpow_le_profile_iff hℓ0 hℓ1,
      mem_dominatingSlopes_iff_tailExponent]
    constructor
    · rintro ⟨⟨-, -, hC⟩, hu0, -⟩
      exact ⟨hu0, (le_log_div_log_iff hℓ0 hℓ1 hu0).mp hC⟩
    · rintro ⟨hu0, hu⟩
      exact ⟨⟨hh, hb, (le_log_div_log_iff hℓ0 hℓ1 hu0).mpr hu⟩, hu0, hu.trans hpow1⟩
  rw [unitMeasure, Measure.restrict_apply' measurableSet_Ioc, hset, Real.volume_Ioc, sub_zero]

/-- **The exact tail law, infinite case.**  If `ζ q - q h` is unbounded above on `q ≥ 0`
(`C(h) = ∞`), then the amplitude never reaches `ℓ ^ h`: `P (Y_ℓ ≥ ℓ ^ h) = 0`, in agreement with
the convention `ℓ ^ ∞ = 0`. -/
theorem tail_law_of_not_bddAbove {ℓ h : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1)
    (hb : ¬ BddAbove (tailValues ζ h)) :
    unitMeasure {u | ℓ ^ h ≤ profile ζ ℓ u} = 0 := by
  have hempty : {u | ℓ ^ h ≤ profile ζ ℓ u} = ∅ := by
    ext u
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hu
    exact hb (mem_dominatingSlopes_iff_tailExponent.mp ((rpow_le_profile_iff hℓ0 hℓ1).mp hu)).2.1
  rw [hempty, measure_empty]

/-! ### The exponents in terms of the tail exponent -/

/-- `ζ p ≤ p h + C(h)` for every `p ≥ 0` and every slope `h` with finite `C(h)`. -/
theorem le_mul_add_tailExponent {p h : ℝ} (hp : 0 ≤ p) (hb : BddAbove (tailValues ζ h)) :
    ζ p ≤ p * h + tailExponent ζ h := by
  have := le_tailExponent hb hp
  linarith

/-- For `ζ` concave and nondecreasing on `[0, ∞)` and `p > 0`, the slope `h ≥ 0` of a supporting
line at `p` has finite `C(h)` and `ζ p = p h + C(h)`. -/
theorem exists_eq_mul_add_tailExponent (hc : ConcaveOn ℝ (Ici 0) ζ) (hm : MonotoneOn ζ (Ici 0))
    {p : ℝ} (hp : 0 < p) :
    ∃ h, 0 ≤ h ∧ BddAbove (tailValues ζ h) ∧ ζ p = p * h + tailExponent ζ h := by
  obtain ⟨h, hh, hsup⟩ := exists_supporting_line hc hm hp
  obtain ⟨hb, hC⟩ := tailExponent_eq_of_attained (ζ := ζ) (h := h) (c := ζ p - p * h)
    (fun q hq => by linarith [hsup q hq]) hp.le rfl
  exact ⟨h, hh, hb, by rw [hC]; ring⟩

/-- **The exponents are recovered from the tail exponent.**  For `ζ` concave and nondecreasing on
`[0, ∞)` and `p > 0`, `ζ p` is the least value of `p h + C(h)` over the slopes `h ≥ 0` with finite
`C(h)`: `ζ p = min_{h ≥ 0} (p h + C(h))`. -/
theorem isLeast_mul_add_tailExponent (hc : ConcaveOn ℝ (Ici 0) ζ) (hm : MonotoneOn ζ (Ici 0))
    {p : ℝ} (hp : 0 < p) :
    IsLeast ((fun h => p * h + tailExponent ζ h) '' {h | 0 ≤ h ∧ BddAbove (tailValues ζ h)})
      (ζ p) := by
  obtain ⟨h, hh, hb, heq⟩ := exists_eq_mul_add_tailExponent hc hm hp
  refine ⟨⟨h, ⟨hh, hb⟩, heq.symm⟩, ?_⟩
  rintro _ ⟨h', ⟨-, hb'⟩, rfl⟩
  exact le_mul_add_tailExponent hp.le hb'

/-! ### The tail of the constructed increments -/

/-- **Tail bounds for the constructed increments.**  For `A > 0` and `ℓ ≥ 0`, the increment
`X_ℓ = A Y_ℓ Z` satisfies `|X_ℓ| = A Y_ℓ |Z|` with `1 ≤ |Z| ≤ 2`, so that for every `y`,
`P (Y_ℓ ≥ y / A) ≤ P (|X_ℓ| ≥ y) ≤ P (Y_ℓ ≥ y / (2 A))`. -/
theorem tail_bounds_realization {A ℓ : ℝ} (hA : 0 < A) (hℓ : 0 ≤ ℓ) (y : ℝ) :
    unitMeasure {u | y / A ≤ profile ζ ℓ u} ≤ squareMeasure {z | y ≤ |realization ζ A ℓ z|} ∧
      squareMeasure {z | y ≤ |realization ζ A ℓ z|} ≤
        unitMeasure {u | y / (2 * A) ≤ profile ζ ℓ u} := by
  have hprod : ∀ S : Set ℝ, squareMeasure (S ×ˢ univ) = unitMeasure S := fun S => by
    rw [squareMeasure, Measure.prod_prod, measure_univ, mul_one]
  have hZ : ∀ v : ℝ, 1 ≤ |signVariable (ℓ / profileMoment ζ 3 ℓ) v| ∧
      |signVariable (ℓ / profileMoment ζ 3 ℓ) v| ≤ 2 := fun v => by
    rw [abs_signVariable]
    split_ifs <;> norm_num
  constructor
  · rw [← hprod]
    refine measure_mono fun z hz => ?_
    have hz1 : y / A ≤ profile ζ ℓ z.1 := (mem_prod.mp hz).1
    have hY : 0 ≤ profile ζ ℓ z.1 := profile_nonneg hℓ z.1
    have h1 : y ≤ profile ζ ℓ z.1 * A := (div_le_iff₀ hA).mp hz1
    have h2 := mul_nonneg (mul_nonneg hA.le hY) (sub_nonneg.mpr (hZ z.2).1)
    show y ≤ |realization ζ A ℓ z|
    rw [abs_realization hA.le hℓ]
    nlinarith
  · rw [← hprod]
    refine measure_mono fun z hz => ?_
    have hz' : y ≤ |realization ζ A ℓ z| := hz
    rw [abs_realization hA.le hℓ] at hz'
    have hY : 0 ≤ profile ζ ℓ z.1 := profile_nonneg hℓ z.1
    have h2 := mul_nonneg (mul_nonneg hA.le hY) (sub_nonneg.mpr (hZ z.2).2)
    refine mem_prod.mpr ⟨?_, mem_univ _⟩
    show y / (2 * A) ≤ profile ζ ℓ z.1
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-! ### Example: Kolmogorov's exponents -/

private theorem k41_sub_mul (q h : ℝ) : k41 q - q * h = q * (1 / 3 - h) := by
  simp only [k41]
  ring

/-- For `ζ p = p / 3` and `h ≥ 1/3`, `C(h) = 0`. -/
theorem tailExponent_k41 {h : ℝ} (hh : 1 / 3 ≤ h) :
    BddAbove (tailValues k41 h) ∧ tailExponent k41 h = 0 :=
  tailExponent_eq_of_attained (q₀ := 0)
    (fun q hq => by
      rw [k41_sub_mul]
      nlinarith [mul_nonneg hq (sub_nonneg.mpr hh)])
    le_rfl (by rw [k41_sub_mul]; ring)

/-- For `ζ p = p / 3` and `h < 1/3`, `C(h) = ∞`. -/
theorem not_bddAbove_tailValues_k41 {h : ℝ} (hh : h < 1 / 3) :
    ¬ BddAbove (tailValues k41 h) :=
  not_bddAbove_tailValues_of_linear (b := 0) (m := 1 / 3 - h) (by linarith) fun q _ => by
    rw [k41_sub_mul]
    linarith

/-- **Kolmogorov's exponents: a deterministic amplitude.**  For `ζ p = p / 3`, `0 < ℓ < 1` and
`u ∈ (0, 1]`, the amplitude is `Y_ℓ = ℓ ^ (1/3)`. -/
theorem profile_k41 {ℓ u : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hu : u ∈ Ioc 0 1) :
    profile k41 ℓ u = ℓ ^ (1 / 3 : ℝ) := by
  obtain ⟨hb, hC⟩ := tailExponent_k41 (le_refl (1 / 3 : ℝ))
  refine profile_eq_of_isLeast (isLeast_dominatingSlopes (by norm_num) hb ?_ ?_)
  · rw [hC]
    exact log_div_log_nonneg hℓ0 hℓ1 hu
  · intro h _ hlt hb'
    exact absurd hb' (not_bddAbove_tailValues_k41 hlt)

/-! ### Example: the β-model -/

private theorem betaModel_sub_mul {D q : ℝ} (hq : q ≠ 0) (h : ℝ) :
    betaModel D q - q * h = 3 - D - q * (h - (D - 2) / 3) := by
  rw [betaModel, ite_eq_right hq]
  ring

/-- For the β-model with `D ≤ 3` and `h ≥ (D - 2)/3`, `C(h) = 3 - D` (approached as `q → 0⁺`). -/
theorem tailExponent_betaModel {D h : ℝ} (hD3 : D ≤ 3) (hh : (D - 2) / 3 ≤ h) :
    BddAbove (tailValues (betaModel D) h) ∧ tailExponent (betaModel D) h = 3 - D := by
  refine tailExponent_eq_of_approached (fun q hq => ?_) (fun w hw => ?_)
  · rcases hq.eq_or_lt with rfl | hq'
    · rw [betaModel_zero]
      linarith
    · rw [betaModel_sub_mul hq'.ne']
      nlinarith [mul_nonneg hq'.le (sub_nonneg.mpr hh)]
  · have hd0 : 0 ≤ h - (D - 2) / 3 := sub_nonneg.mpr hh
    have hq0 : 0 < (3 - D - w) / (h - (D - 2) / 3 + 1) := div_pos (by linarith) (by linarith)
    refine ⟨(3 - D - w) / (h - (D - 2) / 3 + 1), hq0.le, ?_⟩
    rw [betaModel_sub_mul hq0.ne']
    have h1 : (3 - D - w) / (h - (D - 2) / 3 + 1) * (h - (D - 2) / 3 + 1) = 3 - D - w :=
      div_mul_cancel₀ _ (by linarith)
    nlinarith

/-- For the β-model with `D ≤ 3` and `h < (D - 2)/3`, `C(h) = ∞`. -/
theorem not_bddAbove_tailValues_betaModel {D h : ℝ} (hD3 : D ≤ 3) (hh : h < (D - 2) / 3) :
    ¬ BddAbove (tailValues (betaModel D) h) :=
  not_bddAbove_tailValues_of_linear (b := 0) (m := (D - 2) / 3 - h) (by linarith) fun q hq => by
    rcases hq.eq_or_lt with rfl | hq'
    · rw [betaModel_zero]
      simp
    · rw [betaModel_sub_mul hq'.ne']
      linarith

/-- **The β-model: an on–off amplitude.**  For `2 ≤ D ≤ 3`, `0 < ℓ < 1` and `u ∈ (0, 1]`, the
amplitude equals `ℓ ^ ((D - 2)/3)` on the event `u ≤ ℓ ^ (3 - D)`, of probability `ℓ ^ (3 - D)`,
and `0` otherwise. -/
theorem profile_betaModel {D ℓ u : ℝ} (hD2 : 2 ≤ D) (hD3 : D ≤ 3) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1)
    (hu : u ∈ Ioc 0 1) :
    profile (betaModel D) ℓ u = if u ≤ ℓ ^ (3 - D) then ℓ ^ ((D - 2) / 3) else 0 := by
  split_ifs with hle
  · obtain ⟨hb, hC⟩ := tailExponent_betaModel hD3 (le_refl ((D - 2) / 3))
    refine profile_eq_of_isLeast (isLeast_dominatingSlopes (by linarith) hb ?_ ?_)
    · rw [hC]
      exact (le_log_div_log_iff hℓ0 hℓ1 hu.1).mpr hle
    · intro h _ hlt hb'
      exact absurd hb' (not_bddAbove_tailValues_betaModel hD3 hlt)
  · rw [profile, amplitude_of_empty]
    rintro ⟨h, hh⟩
    obtain ⟨-, hb, hC⟩ := mem_dominatingSlopes_iff_tailExponent.mp hh
    rcases lt_or_ge h ((D - 2) / 3) with hlt | hge
    · exact not_bddAbove_tailValues_betaModel hD3 hlt hb
    · rw [(tailExponent_betaModel hD3 hge).2] at hC
      exact hle ((le_log_div_log_iff hℓ0 hℓ1 hu.1).mp hC)

/-! ### Example: the Burgers exponents -/

/-- For `ζ p = min p 1` and `h ≥ 0`, `C(h) = max (1 - h) 0`. -/
theorem tailExponent_min_one {h : ℝ} (hh : 0 ≤ h) :
    BddAbove (tailValues (fun p => min p 1) h) ∧
      tailExponent (fun p => min p 1) h = max (1 - h) 0 := by
  rcases le_total h 1 with hh1 | hh1
  · rw [max_eq_left (by linarith)]
    refine tailExponent_eq_of_attained (q₀ := 1) (fun q hq => ?_) zero_le_one (by simp)
    rcases le_total q 1 with hq1 | hq1
    · have := min_le_left q 1
      nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hh1)]
    · have := min_le_right q 1
      nlinarith [mul_nonneg (sub_nonneg.mpr hq1) hh]
  · rw [max_eq_right (by linarith)]
    refine tailExponent_eq_of_attained (q₀ := 0) (fun q hq => ?_) le_rfl
      (by rw [min_eq_left zero_le_one]; ring)
    have := min_le_left q 1
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hh1)]

/-- **The Burgers exponents: a shock amplitude.**  For `ζ p = min p 1`, `0 < ℓ < 1` and
`u ∈ (0, 1]`, the amplitude is `Y_ℓ = min 1 (ℓ / u)`. -/
theorem profile_min_one {ℓ u : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (hu : u ∈ Ioc 0 1) :
    profile (fun p => min p 1) ℓ u = min 1 (ℓ / u) := by
  have hτ0 := log_div_log_nonneg hℓ0 hℓ1 hu
  have hℓτ := rpow_log_div_log hℓ0 hℓ1 hu.1
  have hG : IsLeast (dominatingSlopes (fun p => min p 1) (Real.log u / Real.log ℓ))
      (max (1 - Real.log u / Real.log ℓ) 0) := by
    obtain ⟨hb, hC⟩ :=
      tailExponent_min_one (h := max (1 - Real.log u / Real.log ℓ) 0) (le_max_right _ _)
    refine isLeast_dominatingSlopes (le_max_right _ _) hb ?_ ?_
    · rw [hC, max_le_iff]
      rcases le_total (Real.log u / Real.log ℓ) 1 with hτ1 | hτ1
      · rw [max_eq_left (by linarith)]
        constructor <;> linarith
      · rw [max_eq_right (by linarith)]
        constructor <;> linarith
    · intro h hh0 hlt _
      rw [(tailExponent_min_one hh0).2]
      have h1 : h < 1 - Real.log u / Real.log ℓ := by
        rcases lt_max_iff.mp hlt with h1 | h1
        · exact h1
        · linarith
      exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  rw [profile_eq_of_isLeast hG]
  rcases le_total (Real.log u / Real.log ℓ) 1 with hτ1 | hτ1
  · have hℓu : ℓ ≤ u := by
      have := (Real.rpow_le_rpow_left_iff_of_base_lt_one hℓ0 hℓ1).mpr hτ1
      rwa [Real.rpow_one, hℓτ] at this
    rw [max_eq_left (by linarith), Real.rpow_sub hℓ0, Real.rpow_one, hℓτ,
      min_eq_right ((div_le_one hu.1).mpr hℓu)]
  · have huℓ : u ≤ ℓ := by
      have := (Real.rpow_le_rpow_left_iff_of_base_lt_one hℓ0 hℓ1).mpr hτ1
      rwa [Real.rpow_one, hℓτ] at this
    rw [max_eq_right (by linarith), Real.rpow_zero, min_eq_left ((one_le_div hu.1).mpr huℓ)]

/-- **A logarithmic factor in the amplitude moments.**  For the Burgers exponents `min p 1` and
`0 < ℓ < 1`, the first moment of the amplitude is `ℓ (1 + |log ℓ|)`. -/
theorem profileMoment_min_one {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    profileMoment (fun p => min p 1) 1 ℓ = ℓ * (1 + |Real.log ℓ|) := by
  have hint := intervalIntegrable_profile_rpow (ζ := fun p => min p 1) hℓ0 hℓ1.le
    (p := 1) zero_le_one
  have h1 : ∫ u in (0 : ℝ)..ℓ, profile (fun p => min p 1) ℓ u ^ (1 : ℝ) =
      ∫ _u in (0 : ℝ)..ℓ, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_uIoo fun u hu => ?_
    rw [uIoo_of_le hℓ0.le] at hu
    show profile (fun p => min p 1) ℓ u ^ (1 : ℝ) = 1
    rw [Real.rpow_one, profile_min_one hℓ0 hℓ1 ⟨hu.1, hu.2.le.trans hℓ1.le⟩,
      min_eq_left ((one_le_div hu.1).mpr hu.2.le)]
  have h2 : ∫ u in ℓ..1, profile (fun p => min p 1) ℓ u ^ (1 : ℝ) = ∫ u in ℓ..1, ℓ * u⁻¹ := by
    refine intervalIntegral.integral_congr_uIoo fun u hu => ?_
    rw [uIoo_of_le hℓ1.le] at hu
    have hu0 : 0 < u := hℓ0.trans hu.1
    show profile (fun p => min p 1) ℓ u ^ (1 : ℝ) = ℓ * u⁻¹
    rw [Real.rpow_one, profile_min_one hℓ0 hℓ1 ⟨hu0, hu.2.le⟩,
      min_eq_right ((div_le_one hu0).mpr hu.1.le), div_eq_mul_inv]
  rw [profileMoment, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 ℓ) (hint ℓ 1), h1,
    h2, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hℓ0 one_pos, smul_eq_mul, sub_zero, mul_one, one_div, Real.log_inv,
    abs_of_neg (Real.log_neg hℓ0 hℓ1)]
  ring

/-! ### Example: the She–Leveque exponents -/

private theorem log_three_halves_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)

/-- With `κ = (1/3) log (3/2)`, `ζ q - q h = 2 - 2 exp (-κ q) - q (h - 1/9)` for She–Leveque. -/
private theorem sheLeveque_sub_mul {κ : ℝ} (hκ : κ = 1 / 3 * Real.log (3 / 2)) (q h : ℝ) :
    sheLeveque q - q * h = 2 - 2 * Real.exp (-(κ * q)) - q * (h - 1 / 9) := by
  have e : (2 / 3 : ℝ) ^ (q / 3) = Real.exp (-(κ * q)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
      show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv, hκ]
    congr 1
    ring
  rw [sheLeveque, e]
  ring

/-- For the She–Leveque exponents and `h < 1/9`, `C(h) = ∞`. -/
theorem not_bddAbove_tailValues_sheLeveque {h : ℝ} (hh : h < 1 / 9) :
    ¬ BddAbove (tailValues sheLeveque h) :=
  not_bddAbove_tailValues_of_linear (b := 0) (m := 1 / 9 - h) (by linarith) fun q hq => by
    rw [sheLeveque_sub_mul rfl]
    have h1 : Real.exp (-(1 / 3 * Real.log (3 / 2) * q)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (mul_nonneg (by norm_num) log_three_halves_pos.le) hq))
    linarith

/-- **The tail exponent of the She–Leveque exponents.**  Let `a = (2/3) log (3/2)` and
`σ = (h - 1/9) / a`.  For `1/9 ≤ h ≤ 1/9 + a`, `C(h) = 2 (1 - σ + σ log σ)`, with the convention
`0 log 0 = 0` (Lean's `Real.log 0 = 0`).  At `h = 1/9` the value `2` is approached as `q → ∞`;
for `h > 1/9` it is attained at `q = -log σ / κ`, `κ = (1/3) log (3/2)`. -/
theorem tailExponent_sheLeveque {h a σ : ℝ} (ha : a = 2 / 3 * Real.log (3 / 2))
    (hσ : σ = (h - 1 / 9) / a) (hh1 : 1 / 9 ≤ h) (hh2 : h ≤ 1 / 9 + a) :
    BddAbove (tailValues sheLeveque h) ∧
      tailExponent sheLeveque h = 2 * (1 - σ + σ * Real.log σ) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / 3 * Real.log (3 / 2) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact mul_pos (by norm_num) log_three_halves_pos
  have hκne : κ ≠ 0 := hκ0.ne'
  have ha2 : a = 2 * κ := by
    rw [ha, hκ]
    ring
  have ha0 : 0 < a := by
    rw [ha2]
    positivity
  have hs : h - 1 / 9 = 2 * κ * σ := by
    have := div_mul_cancel₀ (h - 1 / 9) ha0.ne'
    rw [← hσ, ha2] at this
    linarith
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    exact div_nonneg (by linarith) ha0.le
  have hσ1 : σ ≤ 1 := by
    rw [hσ, div_le_one ha0]
    linarith
  rcases hσ0.eq_or_lt with hσz | hσpos
  · -- `h = 1/9`: the supremum `2` is approached but not attained
    subst hσz
    have hh0 : h - 1 / 9 = 0 := by rw [hs, mul_zero]
    rw [show (2 : ℝ) * (1 - 0 + 0 * Real.log 0) = 2 by simp]
    refine tailExponent_eq_of_approached (fun q _ => ?_) (fun w hw => ?_)
    · rw [sheLeveque_sub_mul hκ, hh0, mul_zero, sub_zero]
      linarith [Real.exp_pos (-(κ * q))]
    · refine ⟨|Real.log ((2 - w) / 4)| / κ, div_nonneg (abs_nonneg _) hκ0.le, ?_⟩
      rw [sheLeveque_sub_mul hκ, hh0, mul_zero, sub_zero, mul_div_cancel₀ _ hκne]
      have hexp : Real.exp (-|Real.log ((2 - w) / 4)|) ≤ (2 - w) / 4 :=
        calc Real.exp (-|Real.log ((2 - w) / 4)|) ≤ Real.exp (Real.log ((2 - w) / 4)) :=
              Real.exp_le_exp.mpr (neg_abs_le _)
          _ = (2 - w) / 4 := Real.exp_log (by linarith)
      linarith
  · -- `1/9 < h ≤ 1/9 + a`: the supremum is attained at `q₀ = -log σ / κ`
    have hσne : σ ≠ 0 := hσpos.ne'
    have hlogσ : Real.log σ ≤ 0 := Real.log_nonpos hσ0 hσ1
    refine tailExponent_eq_of_attained (q₀ := -Real.log σ / κ) (fun q hq => ?_)
      (div_nonneg (neg_nonneg.mpr hlogσ) hκ0.le) ?_
    · rw [sheLeveque_sub_mul hκ, hs]
      have h1 : σ * Real.exp (-(κ * q) - Real.log σ) = Real.exp (-(κ * q)) := by
        rw [Real.exp_sub, Real.exp_log hσpos, mul_div_cancel₀ _ hσne]
      have h2 := Real.add_one_le_exp (-(κ * q) - Real.log σ)
      have h3 := mul_le_mul_of_nonneg_left h2 hσpos.le
      linarith
    · rw [sheLeveque_sub_mul hκ, hs, mul_div_cancel₀ _ hκne, neg_neg, Real.exp_log hσpos]
      have e2 : -Real.log σ / κ * (2 * κ * σ) = -(2 * σ * Real.log σ) := by
        rw [div_mul_eq_mul_div, div_eq_iff hκne]
        ring
      rw [e2]
      ring

/-- For the She–Leveque exponents and `h ≥ 1/9 + a`, `a = (2/3) log (3/2)`, `C(h) = 0`. -/
theorem tailExponent_sheLeveque_of_ge {h a : ℝ} (ha : a = 2 / 3 * Real.log (3 / 2))
    (hh : 1 / 9 + a ≤ h) :
    BddAbove (tailValues sheLeveque h) ∧ tailExponent sheLeveque h = 0 := by
  refine tailExponent_eq_of_attained (q₀ := 0) (fun q hq => ?_) le_rfl (by simp [sheLeveque_zero])
  rw [sheLeveque_sub_mul rfl]
  have h1 := Real.add_one_le_exp (-(1 / 3 * Real.log (3 / 2) * q))
  have h2 : q * a ≤ q * (h - 1 / 9) := mul_le_mul_of_nonneg_left (by linarith) hq
  rw [ha] at h2
  linarith

/-- For the She–Leveque exponents, `C(1/9) = 2`. -/
theorem tailExponent_sheLeveque_one_ninth :
    BddAbove (tailValues sheLeveque (1 / 9)) ∧ tailExponent sheLeveque (1 / 9) = 2 := by
  have h := tailExponent_sheLeveque (h := 1 / 9) (a := 2 / 3 * Real.log (3 / 2)) (σ := 0) rfl
    (by simp) le_rfl (by linarith [log_three_halves_pos])
  rwa [show (2 : ℝ) * (1 - 0 + 0 * Real.log 0) = 2 by simp] at h

/-- **The largest She–Leveque amplitude.**  For `0 < ℓ < 1`, the amplitude never exceeds
`ℓ ^ (1/9)`. -/
theorem profile_sheLeveque_le {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (u : ℝ) :
    profile sheLeveque ℓ u ≤ ℓ ^ (1 / 9 : ℝ) := by
  rw [profile]
  by_cases hne : (dominatingSlopes sheLeveque (Real.log u / Real.log ℓ)).Nonempty
  · rw [amplitude_of_nonempty hne]
    refine Real.rpow_le_rpow_of_exponent_ge hℓ0 hℓ1.le (le_csInf hne fun h hh => ?_)
    obtain ⟨-, hb, -⟩ := mem_dominatingSlopes_iff_tailExponent.mp hh
    by_contra hlt
    exact not_bddAbove_tailValues_sheLeveque (not_le.mp hlt) hb
  · rw [amplitude_of_empty hne]
    exact (Real.rpow_pos_of_pos hℓ0 _).le

/-- **The filaments of the She–Leveque model.**  For `0 < ℓ < 1`, the largest amplitude
`ℓ ^ (1/9)` has probability exactly `ℓ ^ 2`. -/
theorem unitMeasure_profile_sheLeveque_eq {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    unitMeasure {u | profile sheLeveque ℓ u = ℓ ^ (1 / 9 : ℝ)} = ENNReal.ofReal (ℓ ^ (2 : ℝ)) := by
  have hset : {u | profile sheLeveque ℓ u = ℓ ^ (1 / 9 : ℝ)} =
      {u | ℓ ^ (1 / 9 : ℝ) ≤ profile sheLeveque ℓ u} := by
    ext u
    simp only [mem_ofPred_eq]
    exact ⟨fun h => h.ge, fun h => le_antisymm (profile_sheLeveque_le hℓ0 hℓ1 u) h⟩
  obtain ⟨hb, hC⟩ := tailExponent_sheLeveque_one_ninth
  rw [hset, tail_law sheLeveque_zero hℓ0 hℓ1 (by norm_num) hb, hC]

/-! ### The flatness of bounded families with a flux law -/

/-- **A flux law bounds the flatness of a bounded random variable.**  If `|X| ≤ M` almost
everywhere and `c ℓ ≤ |E X³|` with `c, ℓ > 0`, then `S₄ ≤ M³ / (c ℓ) · S₂²`: indeed
`S₄ ≤ M² S₂` and `c ℓ ≤ E |X|³ ≤ M S₂`.  For a bounded family with `E X_ℓ³ = -c ℓ`, the flatness
`S₄ / S₂²` therefore grows at most like `ℓ⁻¹`. -/
theorem absMoment_four_le_of_flux {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {M c ℓ : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hflux : c * ℓ ≤ |∫ ω, X ω ^ 3 ∂μ|) :
    absMoment μ X 4 ≤ M ^ 3 / (c * ℓ) * absMoment μ X 2 ^ 2 := by
  have h4 := absMoment_le_of_bounded hX (p := 2) (q := 4) (by norm_num) (by norm_num) hbdd
  have h3 := absMoment_le_of_bounded hX (p := 2) (q := 3) (by norm_num) (by norm_num) hbdd
  rw [show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two] at h4
  rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at h3
  have hS3 : c * ℓ ≤ M * absMoment μ X 2 :=
    (hflux.trans (abs_integral_cube_le_absMoment X)).trans h3
  have hS2 := absMoment_nonneg (μ := μ) X 2
  have hcl : 0 < c * ℓ := mul_pos hc hℓ
  rw [div_mul_eq_mul_div, le_div_iff₀ hcl]
  calc absMoment μ X 4 * (c * ℓ) ≤ M ^ 2 * absMoment μ X 2 * (c * ℓ) :=
        mul_le_mul_of_nonneg_right h4 hcl.le
    _ ≤ M ^ 2 * absMoment μ X 2 * (M * absMoment μ X 2) :=
        mul_le_mul_of_nonneg_left hS3 (mul_nonneg (sq_nonneg M) hS2)
    _ = M ^ 3 * absMoment μ X 2 ^ 2 := by ring

/-- **The flatness bound.**  Under the hypotheses of `absMoment_four_le_of_flux`, the second
moment is positive and the flatness satisfies `S₄ / S₂² ≤ M³ / (c ℓ)`. -/
theorem flatness_le_of_flux {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) {M c ℓ : ℝ}
    (hbdd : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hflux : c * ℓ ≤ |∫ ω, X ω ^ 3 ∂μ|) :
    absMoment μ X 4 / absMoment μ X 2 ^ 2 ≤ M ^ 3 / (c * ℓ) := by
  have hS3 : c * ℓ ≤ M * absMoment μ X 2 := by
    have h := absMoment_ge_of_flux_of_bounded hX (p := 2) (by norm_num) (by norm_num) hbdd hflux
    rwa [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at h
  have hS2 : 0 < absMoment μ X 2 := by
    rcases (absMoment_nonneg (μ := μ) X 2).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hS3
      exact absurd hS3 (not_le.mpr (mul_pos hc hℓ))
    · exact h0
  rw [div_le_iff₀ (pow_pos hS2 2)]
  exact absMoment_four_le_of_flux hX hbdd hc hℓ hflux

/-! ### The two-class exponents at the breaking time -/

/-- **The tail exponent at the breaking time.**  For the exponents `ζ p = min p (1 + p/3)` of a
nondegenerate preshock and `1/3 ≤ h ≤ 1`, `C(h) = (3/2) (1 - h)`, attained at `q = 3/2`. -/
theorem tailExponent_preshock {h : ℝ} (hh1 : 1 / 3 ≤ h) (hh2 : h ≤ 1) :
    BddAbove (tailValues (fun p => min p (1 + p / 3)) h) ∧
      tailExponent (fun p => min p (1 + p / 3)) h = 3 / 2 * (1 - h) := by
  refine tailExponent_eq_of_attained (q₀ := 3 / 2) (fun q _ => ?_) (by norm_num) ?_
  · rcases le_total q (3 / 2) with hq | hq
    · have := min_le_left q (1 + q / 3)
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hh2)]
    · have := min_le_right q (1 + q / 3)
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hh1)]
  · rw [min_eq_left (by norm_num)]
    ring

end Intermittency
