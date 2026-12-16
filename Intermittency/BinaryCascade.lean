/-
Intermittency/BinaryCascade.lean

The cascade on the unit interval of figure 4: the binary digits of a uniform point are independent
fair digits, and the multipliers 7/5 and 3/5 that they select are independent, have mean one and
have the joint law of the i.i.d. model of the cascade theorem.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Cascade

/-!
# The binary cascade of figure 4

Figure 4 of the paper shows a cascade on the unit interval with scale ratio `λ = 2`.  The
`(i+1)`-th binary digit of a uniform `x` determines the multiplier `W_i(x)`, which is `7/5` for
the digit `0` and `3/5` for the digit `1`.  The caption states that these multipliers are
independent and have mean one.  This file proves it, with `x` uniform on `(0, 1]`
(`unitMeasure`).

* `binaryDigit i x = ⌊2^(i+1) x⌋ mod 2` and `binaryMultiplier i x`; `fairDigitLaw` is the law
  of a fair digit and `binaryMultiplierLaw = (1/2) (δ_(7/5) + δ_(3/5))` the law of a multiplier.
* `volume_digitCylinder`: the points of `[0, 1)` whose first `n` digits lie in prescribed sets
  `t 0, …, t (n-1)` form a set of measure `∏_(i<n) P(t i)`, with `P = fairDigitLaw`.
  `unitMeasure_preimage_pi_binaryDigits` extends this to any finite set of digits.
* `unitMeasure_binaryDigit_eq_zero`, `unitMeasure_binaryDigit_eq_one`: each digit is `0` with
  probability `1/2` and `1` with probability `1/2`.
* `map_binaryDigits`, `iIndepFun_binaryDigit`: the digits are independent fair digits.
* `iIndepFun_binaryMultiplier`, `integral_binaryMultiplier`: the multipliers are independent and
  have mean one.
* `map_binaryMultipliers`: the joint law of the multipliers is the i.i.d. law
  `iidMeasure binaryMultiplierLaw` of the cascade theorem (`Intermittency.Cascade`).

The proof uses the self-similarity of the binary expansion.  On `[0, 1/2)` the first digit is
`0` and the later digits are those of `2 x`; on `[1/2, 1)` the first digit is `1` and the later
digits are those of `2 x - 1`.  Both maps halve the Lebesgue measure, so each prescribed digit
contributes a factor `1/2` for each allowed value.
-/

@[expose] public section

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Intermittency

/-! ### Binary digits and multipliers -/

/-- The `(i+1)`-th binary digit of `x`, `⌊2^(i+1) x⌋ mod 2`.  For `x ∈ [0, 1)` it is the digit
`d_(i+1)` of the binary expansion `x = ∑_(k ≥ 1) d_k 2^(-k)` that does not end in ones. -/
noncomputable def binaryDigit (i : ℕ) (x : ℝ) : ℕ := ⌊2 ^ (i + 1) * x⌋₊ % 2

/-- The multiplier `W_i(x)` selected by the `(i+1)`-th binary digit of `x`: `7/5` for the
digit `0` and `3/5` for the digit `1`. -/
noncomputable def binaryMultiplier (i : ℕ) (x : ℝ) : ℝ :=
  if binaryDigit i x = 0 then 7 / 5 else 3 / 5

/-- The law of a fair binary digit: `0` and `1`, each with probability `1/2`. -/
noncomputable def fairDigitLaw : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

/-- The law of a multiplier of the binary cascade: `7/5` and `3/5`, each with probability
`1/2`. -/
noncomputable def binaryMultiplierLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac (7 / 5) + Measure.dirac (3 / 5))

open Classical in
/-- The fair digit law gives the mass `1/2` to each of the digits `0` and `1`. -/
theorem fairDigitLaw_apply (B : Set ℕ) :
    fairDigitLaw B = (if 0 ∈ B then 2⁻¹ else 0) + (if 1 ∈ B then 2⁻¹ else 0) := by
  by_cases h0 : 0 ∈ B <;> by_cases h1 : 1 ∈ B <;>
    simp [fairDigitLaw, h0, h1]

instance : IsProbabilityMeasure fairDigitLaw :=
  ⟨by rw [fairDigitLaw_apply]; simp [ENNReal.inv_two_add_inv_two]⟩

theorem measurable_binaryDigit (i : ℕ) : Measurable (binaryDigit i) := by
  have h : Measurable fun x : ℝ => ⌊(2 : ℝ) ^ (i + 1) * x⌋₊ :=
    Nat.measurable_floor.comp (measurable_const_mul _)
  exact (measurable_from_nat (f := fun n : ℕ => n % 2)).comp h

theorem measurable_binaryDigits : Measurable fun x i => binaryDigit i x :=
  measurable_pi_iff.mpr measurable_binaryDigit

theorem measurable_binaryMultiplier (i : ℕ) : Measurable (binaryMultiplier i) :=
  (measurable_from_nat (f := fun d : ℕ => if d = 0 then (7 / 5 : ℝ) else 3 / 5)).comp
    (measurable_binaryDigit i)

/-- A binary digit is `0` or `1`. -/
theorem binaryDigit_lt_two (i : ℕ) (x : ℝ) : binaryDigit i x < 2 :=
  Nat.mod_lt _ two_pos

/-! ### Self-similarity of the binary expansion -/

/-- The digits of `x` after the first are the digits of `2 x`. -/
theorem binaryDigit_succ (i : ℕ) (x : ℝ) : binaryDigit (i + 1) x = binaryDigit i (2 * x) := by
  unfold binaryDigit
  rw [show (2 : ℝ) ^ (i + 1 + 1) * x = 2 ^ (i + 1) * (2 * x) by ring]

/-- The binary digits are `1`-periodic on `[0, ∞)`. -/
theorem binaryDigit_add_one (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    binaryDigit i (x + 1) = binaryDigit i x := by
  have h : (2 : ℝ) ^ (i + 1) * (x + 1) = 2 ^ (i + 1) * x + ((2 ^ i * 2 : ℕ) : ℝ) := by
    push_cast
    ring
  unfold binaryDigit
  rw [h, Nat.floor_add_natCast (by positivity), Nat.add_mul_mod_self_right]

/-- For `x ≥ 1/2` the digits of `x` after the first are the digits of `2 x - 1`. -/
theorem binaryDigit_succ_of_le (i : ℕ) {x : ℝ} (hx : 1 / 2 ≤ x) :
    binaryDigit (i + 1) x = binaryDigit i (2 * x - 1) := by
  rw [binaryDigit_succ, ← binaryDigit_add_one i (by linarith : (0 : ℝ) ≤ 2 * x - 1),
    sub_add_cancel]

/-- The first digit is `0` for `x < 1/2`. -/
theorem binaryDigit_zero_eq_zero {x : ℝ} (hx : x < 1 / 2) : binaryDigit 0 x = 0 := by
  have hf : ⌊(2 : ℝ) * x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  unfold binaryDigit
  rw [show (2 : ℝ) ^ (0 + 1) * x = 2 * x by ring, hf]

/-- The first digit is `1` for `1/2 ≤ x < 1`. -/
theorem binaryDigit_zero_eq_one {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x < 1) : binaryDigit 0 x = 1 := by
  have hf : ⌊(2 : ℝ) * x⌋₊ = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  unfold binaryDigit
  rw [show (2 : ℝ) ^ (0 + 1) * x = 2 * x by ring, hf]

/-- The map `x ↦ 2 x` halves the Lebesgue measure. -/
theorem volume_preimage_two_mul (S : Set ℝ) :
    volume ((fun x => 2 * x) ⁻¹' S) = 2⁻¹ * volume S := by
  rw [Real.volume_preimage_mul_left two_ne_zero, abs_inv, abs_two,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The map `x ↦ 2 x - 1` halves the Lebesgue measure. -/
theorem volume_preimage_two_mul_sub_one (S : Set ℝ) :
    volume ((fun x => 2 * x - 1) ⁻¹' S) = 2⁻¹ * volume S := by
  have h : (fun x : ℝ => 2 * x - 1) ⁻¹' S = (fun x => 2 * x) ⁻¹' ((fun y => y + -1) ⁻¹' S) := by
    ext x
    simp [sub_eq_add_neg]
  rw [h, volume_preimage_two_mul, measure_preimage_add_right]

/-! ### Cylinder sets of the binary digits -/

/-- **The measure of a cylinder of binary digits.**  The points of `[0, 1)` whose first `n`
binary digits lie in prescribed sets `t 0, …, t (n-1)` form a set of Lebesgue measure
`∏_(i<n) P(t i)`, where `P = fairDigitLaw` is the law of a fair digit. -/
theorem volume_digitCylinder (n : ℕ) (t : ℕ → Set ℕ) :
    volume (Ico 0 1 ∩ (fun x i => binaryDigit i x) ⁻¹' Set.pi ↑(Finset.range n) t) =
      ∏ i ∈ Finset.range n, fairDigitLaw (t i) := by
  classical
  induction n generalizing t with
  | zero => simp [Real.volume_Ico]
  | succ n ih =>
    obtain ⟨E, hE⟩ : ∃ E : Set ℝ, E = Ico 0 1 ∩
        (fun x i => binaryDigit i x) ⁻¹' Set.pi ↑(Finset.range n) (fun i => t (i + 1)) :=
      ⟨_, rfl⟩
    have hvE : volume E = ∏ i ∈ Finset.range n, fairDigitLaw (t (i + 1)) := by
      rw [hE]
      exact ih _
    have hmem : ∀ y, y ∈ E ↔ (0 ≤ y ∧ y < 1) ∧ ∀ i < n, binaryDigit i y ∈ t (i + 1) := by
      intro y
      simp [hE]
    have hleft : (Ico 0 1 ∩ (fun x i => binaryDigit i x) ⁻¹' Set.pi ↑(Finset.range (n + 1)) t) ∩
        Iio (1 / 2) = if 0 ∈ t 0 then (fun x => 2 * x) ⁻¹' E else ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Ico, mem_preimage, Set.mem_pi, Finset.coe_range, mem_Iio]
      split_ifs with h0
      · rw [mem_preimage, hmem]
        constructor
        · rintro ⟨⟨⟨hx0, -⟩, hd⟩, hx⟩
          refine ⟨⟨by linarith, by linarith⟩, fun i hi => ?_⟩
          rw [← binaryDigit_succ]
          exact hd (i + 1) (by omega)
        · rintro ⟨⟨hx0, hx1⟩, hd⟩
          refine ⟨⟨⟨by linarith, by linarith⟩, fun i hi => ?_⟩, by linarith⟩
          rcases i with _ | i
          · rw [binaryDigit_zero_eq_zero (by linarith)]
            exact h0
          · rw [binaryDigit_succ]
            exact hd i (by omega)
      · simp only [mem_empty_iff_false, iff_false]
        rintro ⟨⟨-, hd⟩, hx⟩
        have h := hd 0 (by omega)
        rw [binaryDigit_zero_eq_zero hx] at h
        exact h0 h
    have hright : (Ico 0 1 ∩ (fun x i => binaryDigit i x) ⁻¹' Set.pi ↑(Finset.range (n + 1)) t) \
        Iio (1 / 2) = if 1 ∈ t 0 then (fun x => 2 * x - 1) ⁻¹' E else ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_inter_iff, mem_Ico, mem_preimage, Set.mem_pi,
        Finset.coe_range, mem_Iio, not_lt]
      split_ifs with h1
      · rw [mem_preimage, hmem]
        constructor
        · rintro ⟨⟨⟨-, hx1⟩, hd⟩, hx⟩
          refine ⟨⟨by linarith, by linarith⟩, fun i hi => ?_⟩
          rw [← binaryDigit_succ_of_le i hx]
          exact hd (i + 1) (by omega)
        · rintro ⟨⟨hx0, hx1⟩, hd⟩
          have hx : 1 / 2 ≤ x := by linarith
          refine ⟨⟨⟨by linarith, by linarith⟩, fun i hi => ?_⟩, hx⟩
          rcases i with _ | i
          · rw [binaryDigit_zero_eq_one hx (by linarith)]
            exact h1
          · rw [binaryDigit_succ_of_le i hx]
            exact hd i (by omega)
      · simp only [mem_empty_iff_false, iff_false]
        rintro ⟨⟨⟨-, hx1⟩, hd⟩, hx⟩
        have h := hd 0 (by omega)
        rw [binaryDigit_zero_eq_one hx hx1] at h
        exact h1 h
    rw [← measure_inter_add_sdiff _ measurableSet_Iio, hleft, hright, Finset.prod_range_succ',
      ← hvE, fairDigitLaw_apply (t 0)]
    by_cases h0 : 0 ∈ t 0 <;> by_cases h1 : 1 ∈ t 0 <;>
      simp only [h0, h1, ↓reduceIte, measure_empty, volume_preimage_two_mul,
        volume_preimage_two_mul_sub_one] <;> ring

/-- The uniform measure on `(0, 1]` is also the uniform measure on `[0, 1)`. -/
theorem unitMeasure_eq_restrict_Ico : unitMeasure = volume.restrict (Ico 0 1) :=
  (Measure.restrict_congr_set Ico_ae_eq_Ioc).symm

/-- **Finitely many prescribed binary digits.**  For a finite set `s` of indices and sets
`t i ⊆ ℕ`, the probability that the digit `i` of a uniform `x ∈ (0, 1]` lies in `t i` for every
`i ∈ s` is `∏_(i ∈ s) P(t i)`, with `P = fairDigitLaw`. -/
theorem unitMeasure_preimage_pi_binaryDigits (s : Finset ℕ) (t : ℕ → Set ℕ) :
    unitMeasure ((fun x i => binaryDigit i x) ⁻¹' Set.pi ↑s t) = ∏ i ∈ s, fairDigitLaw (t i) := by
  classical
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  have hset : (fun x i => binaryDigit i x) ⁻¹' Set.pi ↑s t =
      (fun x i => binaryDigit i x) ⁻¹' Set.pi ↑(Finset.range n)
        (fun i => if i ∈ s then t i else univ) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h i _
      split_ifs with hi
      · exact h i hi
      · exact mem_univ _
    · intro h i hi
      have h' := h i (hn hi)
      rwa [ite_eq_left hi] at h'
  rw [unitMeasure_eq_restrict_Ico, Measure.restrict_apply' measurableSet_Ico, hset, inter_comm,
    volume_digitCylinder]
  calc ∏ i ∈ Finset.range n, fairDigitLaw (if i ∈ s then t i else univ)
      = ∏ i ∈ s, fairDigitLaw (if i ∈ s then t i else univ) :=
        (Finset.prod_subset hn fun i _ hi => by simp [hi]).symm
    _ = ∏ i ∈ s, fairDigitLaw (t i) := Finset.prod_congr rfl fun i hi => by simp [hi]

/-! ### The digits are independent fair digits -/

/-- **The binary digits of a uniform point are independent fair digits**: their joint law is
the infinite product of the fair digit law. -/
theorem map_binaryDigits :
    unitMeasure.map (fun x i => binaryDigit i x) = Measure.infinitePi fun _ => fairDigitLaw := by
  refine Measure.eq_infinitePi _ fun s t _ => ?_
  rw [Measure.map_apply measurable_binaryDigits
    (MeasurableSet.pi (Finset.countable_toSet s) fun _ _ => .of_discrete)]
  exact unitMeasure_preimage_pi_binaryDigits s t

/-- Each binary digit of a uniform point has the fair digit law. -/
theorem map_binaryDigit (i : ℕ) : unitMeasure.map (binaryDigit i) = fairDigitLaw := by
  have h := congrArg (Measure.map fun ω : ℕ → ℕ => ω i) map_binaryDigits
  rwa [Measure.map_map (measurable_pi_apply i) measurable_binaryDigits,
    Measure.infinitePi_map_eval] at h

/-- **Each binary digit is `0` with probability `1/2`.** -/
theorem unitMeasure_binaryDigit_eq_zero (i : ℕ) :
    unitMeasure {x | binaryDigit i x = 0} = 1 / 2 := by
  have h := congrArg (fun μ : Measure ℕ => μ {0}) (map_binaryDigit i)
  simp only [Measure.map_apply (measurable_binaryDigit i) (measurableSet_singleton 0)] at h
  rw [show {x | binaryDigit i x = 0} = binaryDigit i ⁻¹' {0} from rfl, h, fairDigitLaw_apply]
  simp

/-- **Each binary digit is `1` with probability `1/2`.** -/
theorem unitMeasure_binaryDigit_eq_one (i : ℕ) :
    unitMeasure {x | binaryDigit i x = 1} = 1 / 2 := by
  have h := congrArg (fun μ : Measure ℕ => μ {1}) (map_binaryDigit i)
  simp only [Measure.map_apply (measurable_binaryDigit i) (measurableSet_singleton 1)] at h
  rw [show {x | binaryDigit i x = 1} = binaryDigit i ⁻¹' {1} from rfl, h, fairDigitLaw_apply]
  simp

/-- **The binary digits of a uniform point are independent.** -/
theorem iIndepFun_binaryDigit : iIndepFun binaryDigit unitMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_binaryDigit, map_binaryDigits]
  simp_rw [map_binaryDigit]

/-! ### The multipliers -/

/-- The fair digit law is carried to the multiplier law by the map `0 ↦ 7/5`, `d ↦ 3/5` for
`d ≠ 0`. -/
theorem map_fairDigitLaw :
    fairDigitLaw.map (fun d : ℕ => if d = 0 then (7 / 5 : ℝ) else 3 / 5) = binaryMultiplierLaw := by
  rw [fairDigitLaw, Measure.map_smul _ measurable_from_nat.aemeasurable,
    Measure.map_add _ _ measurable_from_nat, Measure.map_dirac, Measure.map_dirac]
  simp only [↓reduceIte, one_ne_zero]
  rfl

instance : IsProbabilityMeasure binaryMultiplierLaw := by
  rw [← map_fairDigitLaw]
  infer_instance

/-- **The multipliers are independent.** -/
theorem iIndepFun_binaryMultiplier : iIndepFun binaryMultiplier unitMeasure :=
  iIndepFun_binaryDigit.comp (fun _ d => if d = 0 then (7 / 5 : ℝ) else 3 / 5)
    fun _ => measurable_from_nat

/-- Each multiplier has the law `binaryMultiplierLaw`: `7/5` and `3/5` with probability `1/2`
each. -/
theorem map_binaryMultiplier (i : ℕ) :
    unitMeasure.map (binaryMultiplier i) = binaryMultiplierLaw := by
  rw [show binaryMultiplier i =
      (fun d : ℕ => if d = 0 then (7 / 5 : ℝ) else 3 / 5) ∘ binaryDigit i from rfl,
    ← Measure.map_map measurable_from_nat (measurable_binaryDigit i), map_binaryDigit,
    map_fairDigitLaw]

/-- **The multipliers have mean one**: `E W_i = (7/5 + 3/5) / 2 = 1`. -/
theorem integral_binaryMultiplier (i : ℕ) : ∫ x, binaryMultiplier i x ∂unitMeasure = 1 := by
  have h := integral_map (μ := unitMeasure) (measurable_binaryMultiplier i).aemeasurable
    (f := fun y : ℝ => y) aestronglyMeasurable_id
  rw [map_binaryMultiplier] at h
  have hint : ∀ a : ℝ, Integrable (fun y : ℝ => y) (Measure.dirac a) :=
    fun a => integrable_dirac (by simp)
  refine h.symm.trans ?_
  rw [binaryMultiplierLaw, integral_smul_measure, integral_add_measure (hint _) (hint _),
    integral_dirac, integral_dirac]
  norm_num

/-- **The joint law of the multipliers is the i.i.d. model of the cascade theorem**: the
sequence `(W_0, W_1, …)` has the law `iidMeasure binaryMultiplierLaw` of `Intermittency.Cascade`,
with `binaryMultiplierLaw = (1/2) (δ_(7/5) + δ_(3/5))`. -/
theorem map_binaryMultipliers :
    unitMeasure.map (fun x i => binaryMultiplier i x) = iidMeasure binaryMultiplierLaw := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map measurable_binaryMultiplier).mp
    iIndepFun_binaryMultiplier]
  simp_rw [map_binaryMultiplier]
  rfl

end Intermittency
