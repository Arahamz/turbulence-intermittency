/-
Intermittency/Exponents.lean

Flux-admissible and admissible exponent functions: the cross-order inequality, the two-
sided bounds and their sharpness, rigidity, the growth of the anomaly and saturation.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib

/-!
# Admissible exponent functions: the geometry of the constraints

`Intermittency.Moments` shows that the exponents `ζ_p` of any random field form a concave function
of `p`, with `ζ_0 = 0`, and that they are nondecreasing when the velocity is bounded.

Kolmogorov's 4/5 law is a statement about the *signed* third moment.  For the *absolute*
structure functions studied here it yields only the inequality `ζ_3 ≤ 1` (`FluxAdmissible`).  The
equality `ζ_3 = 1` (`Admissible`) is an additional hypothesis, the *absolute third-order
normalisation*.  Under an exact signed third-order law it holds exactly when the cancellation
ratio `|E X_ℓ³| / E |X_ℓ|³` has logarithmic scaling exponent zero, for example when this ratio is
bounded below by a positive constant.  (A non-vanishing conventional skewness
`E X³ / (E X²)^(3/2)` is *not* sufficient.)

This file is pure convex analysis: it extracts everything that follows from these facts.

* `FluxAdmissible`: concave on `[0, ∞)`, `ζ 0 = 0`, `ζ 3 ≤ 1`;
* `FluxAdmissible.le_k41`: K41 is an upper bound above order `3`;
* `FluxAdmissible.cross_order`: an anomaly below order `3` forces a quantitative anomaly above;
* `Admissible`: concave on `[0, ∞)`, `ζ 0 = 0`, `ζ 3 = 1`;
* `Admissible.k41_le`: K41 is a lower bound below order `3`;
* `Admissible.bowtie`: with monotonicity, `min (p/3) 1 ≤ ζ p ≤ max (p/3) 1`;
* `Admissible.eq_k41_of_eq_low`, `Admissible.eq_k41_of_eq_high`: rigidity, i.e. one non-anomalous
  order forces K41 on a whole interval;
* `Admissible.lt_k41_of_gt_low`: an anomaly below order `3` forces a strict anomaly at every
  order above `3`;
* `Admissible.anomaly_linear_growth`: the anomaly `p/3 - ζ p` grows at least linearly;
* `ratio_anti`: `ζ_p / p` is nonincreasing;
* `monotoneOn_of_concaveOn_of_nonneg`: a nonnegative concave exponent function is nondecreasing;
* `eq_const_of_two_constraints`: two opposite inequalities force a constant tail `ζ p = c` for
  `p ≥ a` (the mechanism behind the Burgers exponents).

The names `FluxAdmissible` and `Admissible` refer to these sets of constraints only; they are not
claims of physical admissibility (monotonicity, for instance, is a separate hypothesis).
-/

@[expose] public section

open Set

namespace Intermittency

/-- The three-point (chord) inequality for a concave function on the real line. -/
theorem three_point {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f) {x y z : ℝ}
    (hx : x ∈ s) (hz : z ∈ s) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - y) * f x + (y - x) * f z ≤ (z - x) * f y := by
  rcases eq_or_lt_of_le (hxy.trans hyz) with hxz | hxz
  · have hyx : y = x := le_antisymm (hyz.trans hxz.ge) hxy
    rw [hyx, ← hxz]
    simp
  · have hzx : 0 < z - x := sub_pos.mpr hxz
    have h := hf.2 hx hz (div_nonneg (sub_nonneg.mpr hyz) hzx.le)
      (div_nonneg (sub_nonneg.mpr hxy) hzx.le)
      (show (z - y) / (z - x) + (y - x) / (z - x) = 1 by field_simp; ring)
    have hy : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [hy] at h
    simp only [smul_eq_mul] at h
    have h' := mul_le_mul_of_nonneg_left h hzx.le
    have h'' : (z - x) * ((z - y) / (z - x) * f x + (y - x) / (z - x) * f z) =
        (z - y) * f x + (y - x) * f z := by
      field_simp
    rw [h''] at h'
    exact h'

/-- `ζ_p / p` is nonincreasing: for a concave `ζ` on `[0, ∞)` with `ζ 0 ≥ 0` and `0 < p ≤ q`,
`ζ q / q ≤ ζ p / p`. -/
theorem ratio_anti {ζ : ℝ → ℝ} (hζ : ConcaveOn ℝ (Ici 0) ζ) (h0 : 0 ≤ ζ 0) {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) : ζ q / q ≤ ζ p / p := by
  have hq : 0 < q := hp.trans_le hpq
  have h3 := three_point hζ (x := 0) (y := p) (z := q) (by simp) (mem_Ici.mpr hq.le) hp.le hpq
  rw [div_le_div_iff₀ hq hp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpq) h0]

/-- **A nonnegative concave exponent function is nondecreasing.**  If `ζ` is concave on `[0, ∞)`
and `ζ p ≥ 0` for all `p ≥ 0` (which holds as soon as all moments stay bounded at small scales),
then `ζ` is nondecreasing.  This strengthens Frisch's boundedness argument. -/
theorem monotoneOn_of_concaveOn_of_nonneg {ζ : ℝ → ℝ} (hζ : ConcaveOn ℝ (Ici 0) ζ)
    (hnn : ∀ p, 0 ≤ p → 0 ≤ ζ p) : MonotoneOn ζ (Ici 0) := by
  intro x hx y hy hxy
  by_contra hcon
  have hlt : ζ y < ζ x := not_le.mp hcon
  have hdpos : 0 < ζ x - ζ y := sub_pos.mpr hlt
  have hy0 : (0 : ℝ) ≤ y := hy
  have hζy : 0 ≤ ζ y := hnn y hy0
  have hq : 0 ≤ (y - x) * ζ y / (ζ x - ζ y) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) hζy) hdpos.le
  have hzy : y ≤ y + (y - x) * ζ y / (ζ x - ζ y) + 1 := by linarith
  have hz0 : (0 : ℝ) ≤ y + (y - x) * ζ y / (ζ x - ζ y) + 1 := hy0.trans hzy
  have h3 := three_point hζ (x := x) (y := y) (z := y + (y - x) * ζ y / (ζ x - ζ y) + 1) hx
    (mem_Ici.mpr hz0) hxy hzy
  have hζz := hnn _ hz0
  have h4 : (y + (y - x) * ζ y / (ζ x - ζ y) + 1 - y) * (ζ x - ζ y) =
      (y - x) * ζ y + (ζ x - ζ y) := by
    field_simp
    ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hζz]

/-- A *flux-admissible* exponent function: concave on `[0, ∞)`, vanishing at `0`, with
`ζ 3 ≤ 1`.  The inequality `ζ 3 ≤ 1` is what a signed third-order flux law (Kolmogorov's 4/5 law)
implies for the exponents of the absolute structure functions.  It is an inequality between
exponents: it does not assert `S_3 ≥ c ℓ`. -/
structure FluxAdmissible (ζ : ℝ → ℝ) : Prop where
  /-- Concavity (Hölder's inequality). -/
  concave : ConcaveOn ℝ (Ici 0) ζ
  /-- The moment of order zero is `1`. -/
  zero : ζ 0 = 0
  /-- The exponent inequality implied by a signed third-order flux law. -/
  three_le : ζ 3 ≤ 1

namespace FluxAdmissible

variable {ζ : ℝ → ℝ}

/-- **K41 is an upper bound above order three**: `ζ p ≤ p / 3` for `p ≥ 3`.  The proof uses
concavity, `ζ 0 = 0` and the flux inequality `ζ 3 ≤ 1`; the equality `ζ 3 = 1` is not needed. -/
theorem le_k41 (h : FluxAdmissible ζ) {p : ℝ} (hp : 3 ≤ p) : ζ p ≤ p / 3 := by
  have h3 := three_point h.concave (x := 0) (y := 3) (z := p) (by simp)
    (mem_Ici.mpr (by linarith)) (by norm_num) hp
  rw [h.zero] at h3
  nlinarith [h.three_le, mul_le_mul_of_nonneg_left h.three_le (by linarith : (0 : ℝ) ≤ p - 0)]

/-- **Cross-order inequality.**  For `0 ≤ a < 3 < b`, the anomaly per unit order above three
dominates the anomaly per unit order below three:
`(ζ a - a/3) / (3 - a) ≤ (b/3 - ζ b) / (b - 3)`. -/
theorem cross_order (h : FluxAdmissible ζ) {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < 3) (hb : 3 < b) :
    (ζ a - a / 3) / (3 - a) ≤ (b / 3 - ζ b) / (b - 3) := by
  have h3 := three_point h.concave (x := a) (y := 3) (z := b) (mem_Ici.mpr ha0)
    (mem_Ici.mpr (by linarith)) ha.le hb.le
  have hba : 0 ≤ b - a := by linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h.three_le hba]

/-- **A second-order anomaly forces high-order anomalies.**  If `ζ 2 > 2/3`, then for every
`p > 3`, `ζ p ≤ p/3 - (p - 3) (ζ 2 - 2/3) < p/3`. -/
theorem le_k41_sub_of_two (h : FluxAdmissible ζ) {p : ℝ} (hp : 3 < p) :
    ζ p ≤ p / 3 - (p - 3) * (ζ 2 - 2 / 3) := by
  have hc := h.cross_order (a := 2) (b := p) (by norm_num) (by norm_num) hp
  have hpos : 0 < p - 3 := by linarith
  rw [show (3 : ℝ) - 2 = 1 by norm_num, div_one, le_div_iff₀ hpos] at hc
  linarith

end FluxAdmissible

/-- An *admissible* (third-order normalised) exponent function: concave on `[0, ∞)`, vanishing
at `0`, and satisfying the absolute third-order normalisation `ζ 3 = 1`.  (The 4/5 law alone gives
`ζ 3 ≤ 1`; equality holds exactly when the cancellation ratio `|E X³| / E |X|³` has scaling
exponent zero.) -/
structure Admissible (ζ : ℝ → ℝ) : Prop where
  /-- Concavity (Hölder's inequality). -/
  concave : ConcaveOn ℝ (Ici 0) ζ
  /-- The moment of order zero is `1`. -/
  zero : ζ 0 = 0
  /-- The absolute third-order normalisation. -/
  three : ζ 3 = 1

namespace Admissible

variable {ζ : ℝ → ℝ}

/-- An admissible exponent function is flux-admissible. -/
theorem fluxAdmissible (h : Admissible ζ) : FluxAdmissible ζ :=
  ⟨h.concave, h.zero, h.three.le⟩

/-- Below order three, K41 is a lower bound: `p / 3 ≤ ζ p` for `0 ≤ p ≤ 3`. -/
theorem k41_le (h : Admissible ζ) {p : ℝ} (hp0 : 0 ≤ p) (hp3 : p ≤ 3) : p / 3 ≤ ζ p := by
  have h3 := three_point h.concave (x := 0) (y := p) (z := 3) (by simp) (by simp) hp0 hp3
  rw [h.zero, h.three] at h3
  linarith

/-- Above order three, K41 is an upper bound: `ζ p ≤ p / 3` for `p ≥ 3`. -/
theorem le_k41 (h : Admissible ζ) {p : ℝ} (hp : 3 ≤ p) : ζ p ≤ p / 3 := by
  have h3 := three_point h.concave (x := 0) (y := 3) (z := p) (by simp)
    (mem_Ici.mpr (by linarith)) (by norm_num) hp
  rw [h.zero, h.three] at h3
  linarith

/-- For bounded velocities (monotone exponents), `1 ≤ ζ p` above order three. -/
theorem one_le (h : Admissible ζ) (hmono : MonotoneOn ζ (Ici 0)) {p : ℝ} (hp : 3 ≤ p) :
    1 ≤ ζ p := by
  have := hmono (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3)) (mem_Ici.mpr (by linarith)) hp
  rwa [h.three] at this

/-- For bounded velocities (monotone exponents), `ζ p ≤ 1` below order three. -/
theorem le_one (h : Admissible ζ) (hmono : MonotoneOn ζ (Ici 0)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp3 : p ≤ 3) : ζ p ≤ 1 := by
  have := hmono (mem_Ici.mpr hp0) (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3)) hp3
  rwa [h.three] at this

/-- **The bow-tie.**  Every admissible monotone exponent function lies between the K41 line `p/3`
and the constant `1`: `min (p/3) 1 ≤ ζ p ≤ max (p/3) 1`. -/
theorem bowtie (h : Admissible ζ) (hmono : MonotoneOn ζ (Ici 0)) {p : ℝ} (hp : 0 ≤ p) :
    min (p / 3) 1 ≤ ζ p ∧ ζ p ≤ max (p / 3) 1 := by
  rcases le_total p 3 with hp3 | hp3
  · exact ⟨(min_le_left _ _).trans (h.k41_le hp hp3),
      (h.le_one hmono hp hp3).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (h.one_le hmono hp3),
      (h.le_k41 hp3).trans (le_max_left _ _)⟩

/-- **Rigidity below order three.**  If `ζ` agrees with K41 at a single order `p₀ ∈ (0, 3)`, then
it agrees with K41 on the whole interval `[0, 3]`. -/
theorem eq_k41_of_eq_low (h : Admissible ζ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₀' : p₀ < 3)
    (heq : ζ p₀ = p₀ / 3) {p : ℝ} (hp0 : 0 ≤ p) (hp3 : p ≤ 3) : ζ p = p / 3 := by
  refine le_antisymm ?_ (h.k41_le hp0 hp3)
  rcases le_total p p₀ with hpp | hpp
  · have h3 := three_point h.concave (x := p) (y := p₀) (z := 3) (mem_Ici.mpr hp0) (by simp)
      hpp hp₀'.le
    rw [h.three, heq] at h3
    have hpos : 0 < 3 - p₀ := by linarith
    nlinarith
  · have h3 := three_point h.concave (x := 0) (y := p₀) (z := p) (by simp) (mem_Ici.mpr hp0)
      hp₀.le hpp
    rw [h.zero, heq] at h3
    nlinarith

/-- **Rigidity above order three.**  If `ζ` agrees with K41 at a single order `p₀ > 3`, then it
agrees with K41 on the whole interval `[0, p₀]`.  (The exponents may still depart from K41 above
`p₀`: `ζ p = min (p / 3) 2` agrees with K41 up to order six.) -/
theorem eq_k41_of_eq_high (h : Admissible ζ) {p₀ : ℝ} (hp₀ : 3 < p₀) (heq : ζ p₀ = p₀ / 3)
    {p : ℝ} (hp0 : 0 ≤ p) (hpp : p ≤ p₀) : ζ p = p / 3 := by
  have hp₀0 : 0 < p₀ := by linarith
  have hmem : p₀ ∈ Ici (0 : ℝ) := mem_Ici.mpr hp₀0.le
  refine le_antisymm ?_ ?_
  · rcases le_total p 3 with hp3 | hp3
    · have h3 := three_point h.concave (x := p) (y := 3) (z := p₀) (mem_Ici.mpr hp0) hmem
        hp3 hp₀.le
      rw [h.three, heq] at h3
      have hpos : 0 < p₀ - 3 := by linarith
      nlinarith
    · exact h.le_k41 hp3
  · have h3 := three_point h.concave (x := 0) (y := p) (z := p₀) (by simp) hmem hp0 hpp
    rw [h.zero, heq] at h3
    nlinarith

/-- **An anomaly below order three forces a strict anomaly at every order above three.** -/
theorem lt_k41_of_gt_low (h : Admissible ζ) {p₁ : ℝ} (hp₁ : 0 ≤ p₁) (hp₁' : p₁ ≤ 3)
    (hgt : p₁ / 3 < ζ p₁) {p : ℝ} (hp : 3 < p) : ζ p < p / 3 := by
  refine lt_of_le_of_ne (h.le_k41 hp.le) fun heq => ?_
  have := h.eq_k41_of_eq_high hp heq hp₁ (hp₁'.trans hp.le)
  linarith

/-- **The anomaly grows at least linearly.**  If `ζ p₁ < p₁ / 3` for some `p₁ > 3`, then for all
`p ≥ p₁` the deviation from K41 satisfies
`p / 3 - ζ p ≥ (p - 3) / (p₁ - 3) * (p₁ / 3 - ζ p₁)`. -/
theorem anomaly_linear_growth (h : Admissible ζ) {p₁ p : ℝ} (hp₁ : 3 < p₁) (hp : p₁ ≤ p) :
    (p - 3) / (p₁ - 3) * (p₁ / 3 - ζ p₁) ≤ p / 3 - ζ p := by
  have h3 := three_point h.concave (x := 3) (y := p₁) (z := p) (by simp)
    (mem_Ici.mpr (by linarith)) hp₁.le hp
  rw [h.three] at h3
  have hpos : 0 < p₁ - 3 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith

/-- Strict anomaly propagates upwards: if `ζ p₁ < p₁ / 3` for some `p₁ > 3`, then `ζ p < p / 3`
for every `p ≥ p₁`. -/
theorem lt_k41_of_lt_high (h : Admissible ζ) {p₁ p : ℝ} (hp₁ : 3 < p₁) (hlt : ζ p₁ < p₁ / 3)
    (hp : p₁ ≤ p) : ζ p < p / 3 := by
  have hg := h.anomaly_linear_growth hp₁ hp
  have hpos : 0 < (p - 3) / (p₁ - 3) * (p₁ / 3 - ζ p₁) := by
    apply mul_pos
    · apply div_pos <;> linarith
    · linarith
  linarith

end Admissible

/-- **Two opposite inequalities force a constant tail.**  Let `ζ` be concave and nondecreasing
on `[0, ∞)`.  If `c ≤ ζ a` and `ζ b ≤ c` for some `a < b`, then `ζ p = c` for every `p ≥ a`.
Orders below `a` are not determined.

In the Burgers setting the one-sided (Oleinik) estimate gives `ζ 1 ≥ 1` and a shock gives
`ζ p ≤ 1`, whence the tail `ζ p = 1` for `p ≥ 1`.  An abstract signed-flux hypothesis supplies
only the second kind of inequality (`ζ 3 ≤ 1`); no first-order lower bound follows from it. -/
theorem eq_const_of_two_constraints {ζ : ℝ → ℝ} (hζ : ConcaveOn ℝ (Ici 0) ζ)
    (hmono : MonotoneOn ζ (Ici 0)) {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (h1 : c ≤ ζ a)
    (h2 : ζ b ≤ c) {p : ℝ} (hp : a ≤ p) : ζ p = c := by
  have hamem : a ∈ Ici (0 : ℝ) := mem_Ici.mpr ha
  have hbmem : b ∈ Ici (0 : ℝ) := mem_Ici.mpr (ha.trans hab.le)
  have hpmem : p ∈ Ici (0 : ℝ) := mem_Ici.mpr (ha.trans hp)
  have hab' : ζ a ≤ ζ b := hmono hamem hbmem hab.le
  have hζa : ζ a = c := le_antisymm (hab'.trans h2) h1
  have hζb : ζ b = c := le_antisymm h2 (h1.trans hab')
  rcases le_total p b with hpb | hbp
  · exact le_antisymm ((hmono hpmem hbmem hpb).trans h2) (h1.trans (hmono hamem hpmem hp))
  · refine le_antisymm ?_ (hζb.ge.trans (hmono hbmem hpmem hbp))
    have h3 := three_point hζ (x := a) (y := b) (z := p) hamem hpmem hab.le hbp
    rw [hζa, hζb] at h3
    have hpos : 0 < b - a := sub_pos.mpr hab
    nlinarith

/-! ### Examples of admissible exponent functions -/

/-- The Kolmogorov 1941 exponents `ζ p = p / 3`. -/
noncomputable def k41 (p : ℝ) : ℝ := p / 3

theorem k41_admissible : Admissible k41 where
  concave := ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => by
    simp only [k41, smul_eq_mul]
    exact le_of_eq (by ring)⟩
  zero := by simp [k41]
  three := by norm_num [k41]

theorem k41_monotone : Monotone k41 := fun x y h => by
  simp only [k41]
  linarith

/-- The "pure shock" exponents: `ζ 0 = 0` and `ζ p = 1` for `p > 0` (a step function). -/
noncomputable def shockExponent (p : ℝ) : ℝ := if p = 0 then 0 else 1

theorem shockExponent_admissible : Admissible shockExponent where
  concave := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, shockExponent]
    rw [mem_Ici] at hx hy
    have hle : ∀ p : ℝ, (if p = 0 then (0 : ℝ) else 1) ≤ 1 := fun p => by
      split_ifs <;> norm_num
    by_cases hne : a * x + b * y = 0
    · have hax : a * x = 0 :=
        le_antisymm (by linarith [mul_nonneg hb hy]) (mul_nonneg ha hx)
      have hby : b * y = 0 :=
        le_antisymm (by linarith [mul_nonneg ha hx]) (mul_nonneg hb hy)
      have h1 : a * (if x = 0 then (0 : ℝ) else 1) = 0 := by
        rcases mul_eq_zero.mp hax with h | h <;> simp [h]
      have h2 : b * (if y = 0 then (0 : ℝ) else 1) = 0 := by
        rcases mul_eq_zero.mp hby with h | h <;> simp [h]
      rw [h1, h2, add_zero]
      simp [hne]
    · have h1 := mul_le_mul_of_nonneg_left (hle x) ha
      have h2 := mul_le_mul_of_nonneg_left (hle y) hb
      simp only [hne, ↓reduceIte]
      linarith
  zero := by simp [shockExponent]
  three := by norm_num [shockExponent]

theorem shockExponent_monotoneOn : MonotoneOn shockExponent (Ici 0) := by
  intro x hx y _ hxy
  rw [mem_Ici] at hx
  simp only [shockExponent]
  by_cases hx0 : x = 0
  · by_cases hy0 : y = 0 <;> simp [hx0, hy0]
  · have hy0 : y ≠ 0 := by
      have : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      exact (this.trans_le hxy).ne'
    simp [hx0, hy0]

/-- **The bow-tie is sharp.**  Both sides of the bow-tie are attained by admissible monotone
exponent functions: the K41 line by `k41` and the constant `1` by `shockExponent`. -/
theorem bowtie_sharp {p : ℝ} (hp : 0 < p) :
    (∃ ζ, Admissible ζ ∧ MonotoneOn ζ (Ici 0) ∧ ζ p = p / 3) ∧
      ∃ ζ, Admissible ζ ∧ MonotoneOn ζ (Ici 0) ∧ ζ p = 1 :=
  ⟨⟨k41, k41_admissible, k41_monotone.monotoneOn _, rfl⟩,
    ⟨shockExponent, shockExponent_admissible, shockExponent_monotoneOn, by
      simp [shockExponent, hp.ne']⟩⟩

end Intermittency
