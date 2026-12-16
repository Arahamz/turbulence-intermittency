/-
Intermittency/Burgers/SimilarityProfiles.lean

The limiting velocity profiles of the cubic normal form near the breaking time: the roots of the
two cubics, their monotonicity and growth bounds, and the collapse functions.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.CubeRoot

/-!
# The profiles of the cubic normal form

Near a nondegenerate preshock, with `m` the maximum compression and `b = u₀'''(y₁) / 6`, the
characteristic relation becomes, in the similarity variables, one of the two cubics

* `cubicMinus m b σ = (b / m) σ³ + m σ` before the breaking time;
* `cubicPlus m b σ = (b / m) σ³ - m σ` after the breaking time.

This file defines their roots and the limiting profiles:

* `sigmaMinus m b X`: the unique real root of `cubicMinus m b σ = X`;
* `sigmaPlus m b X`: for `X ≠ 0`, the root of `cubicPlus m b σ = X` with the sign of `X` (the
  largest root for `X > 0`, the smallest for `X < 0`); `sigmaPlus m b 0 = 0`;
* `profileMinus m b X = -m σ₋(X)` and `profilePlus m b X = -m σ₊(X)`;
* `collapseFn U p ξ = ξ^(-1 - p/3) ∫ |U (X + ξ) - U X|^p dX`, the collapse function of the
  structure functions.

It also proves the properties of the real cube root `cbrt` used below (`cbrt_pow_three`,
`cbrt_eq_iff`, `continuous_cbrt`) and the growth bounds that control the roots
(`cubicMinus_growth`, `cubicPlus_growth`, `cube_mul_sq_le_of_growth`).
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency.Similarity

/-! ### The real cube root -/

theorem cbrt_of_nonneg {r : ℝ} (hr : 0 ≤ r) : cbrt r = r ^ (1 / 3 : ℝ) := ite_eq_left hr

theorem cbrt_of_neg {r : ℝ} (hr : r < 0) : cbrt r = -((-r) ^ (1 / 3 : ℝ)) :=
  ite_eq_right (not_le.mpr hr)

/-- The cube of the real cube root. -/
theorem cbrt_pow_three (r : ℝ) : cbrt r ^ 3 = r := by
  rcases le_or_gt 0 r with h | h
  · rw [cbrt_of_nonneg h, ← Real.rpow_natCast, ← Real.rpow_mul h]
    norm_num
  · rw [cbrt_of_neg h, Odd.neg_pow (by decide), ← Real.rpow_natCast,
      ← Real.rpow_mul (by linarith)]
    norm_num

theorem pow_three_strictMono : StrictMono fun x : ℝ => x ^ 3 :=
  Odd.strictMono_pow (by decide)

/-- `cbrt r` is the unique real number whose cube is `r`. -/
theorem cbrt_eq_iff {r x : ℝ} : cbrt r = x ↔ x ^ 3 = r := by
  constructor
  · rintro rfl
    exact cbrt_pow_three r
  · intro h
    apply pow_three_strictMono.injective
    simp only [cbrt_pow_three, h]

theorem cbrt_pow_three' (x : ℝ) : cbrt (x ^ 3) = x := cbrt_eq_iff.mpr rfl

theorem cbrt_le_cbrt {r s : ℝ} : cbrt r ≤ cbrt s ↔ r ≤ s := by
  rw [← pow_three_strictMono.le_iff_le]
  simp only [cbrt_pow_three]

theorem cbrt_zero : cbrt 0 = 0 := cbrt_eq_iff.mpr (by norm_num)

theorem cbrt_neg (r : ℝ) : cbrt (-r) = -cbrt r :=
  cbrt_eq_iff.mpr (by rw [Odd.neg_pow (by decide), cbrt_pow_three])

theorem cbrt_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (r : ℝ) :
    cbrt (c * r) = c ^ (1 / 3 : ℝ) * cbrt r := by
  rw [cbrt_eq_iff, mul_pow, cbrt_pow_three, ← Real.rpow_natCast, ← Real.rpow_mul hc]
  norm_num

/-- The real cube root is continuous. -/
theorem continuous_cbrt : Continuous cbrt := by
  have hf : Continuous fun r : ℝ => r ^ (1 / 3 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have hg : Continuous fun r : ℝ => -((-r) ^ (1 / 3 : ℝ)) := (hf.comp continuous_neg).neg
  have h := Continuous.if_le hf hg (continuous_const (y := (0 : ℝ))) continuous_id
    (fun x hx => by
      simp only [id] at hx
      subst hx
      rw [neg_zero, Real.zero_rpow (by norm_num), neg_zero])
  exact h

/-! ### The two cubics -/

/-- The cubic of the normal form before the breaking time, `σ ↦ (b / m) σ³ + m σ`. -/
noncomputable def cubicMinus (m b σ : ℝ) : ℝ := b / m * σ ^ 3 + m * σ

/-- The cubic of the normal form after the breaking time, `σ ↦ (b / m) σ³ - m σ`. -/
noncomputable def cubicPlus (m b σ : ℝ) : ℝ := b / m * σ ^ 3 - m * σ

theorem cubicMinus_sub (m b σ₁ σ₂ : ℝ) :
    cubicMinus m b σ₂ - cubicMinus m b σ₁ =
      (σ₂ - σ₁) * (b / m * (σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2) + m) := by
  unfold cubicMinus
  ring

theorem cubicPlus_sub (m b σ₁ σ₂ : ℝ) :
    cubicPlus m b σ₂ - cubicPlus m b σ₁ =
      (σ₂ - σ₁) * (b / m * (σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2) - m) := by
  unfold cubicPlus
  ring

theorem cubicPlus_neg (m b σ : ℝ) : cubicPlus m b (-σ) = -cubicPlus m b σ := by
  unfold cubicPlus
  ring

variable {m b : ℝ}

theorem continuous_cubicMinus : Continuous (cubicMinus m b) := by
  unfold cubicMinus
  fun_prop

theorem continuous_cubicPlus : Continuous (cubicPlus m b) := by
  unfold cubicPlus
  fun_prop

/-- The growth constant of the two cubics. -/
noncomputable def cubicGrowth (m b : ℝ) : ℝ := min (b / (3 * m)) m

theorem cubicGrowth_pos (hm : 0 < m) (hb : 0 < b) : 0 < cubicGrowth m b :=
  lt_min (by positivity) hm

/-- **Growth of the cubic before breaking.** -/
theorem cubicMinus_growth (hm : 0 < m) (hb : 0 < b) {σ₁ σ₂ : ℝ} (h : σ₁ ≤ σ₂) :
    cubicGrowth m b * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤
      cubicMinus m b σ₂ - cubicMinus m b σ₁ := by
  rw [cubicMinus_sub]
  have hc1 : cubicGrowth m b ≤ b / (3 * m) := min_le_left _ _
  have hc2 : cubicGrowth m b ≤ m := min_le_right _ _
  have hc0 := cubicGrowth_pos hm hb
  have hS : σ₁ ^ 2 + σ₂ ^ 2 ≤ 2 * (σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2) := by nlinarith [sq_nonneg (σ₁ + σ₂)]
  have hbm : b / (3 * m) * 2 ≤ b / m := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hm]
    nlinarith
  have key : cubicGrowth m b * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤
      b / m * (σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2) + m := by
    have e1 : cubicGrowth m b * (σ₁ ^ 2 + σ₂ ^ 2) ≤ b / (3 * m) * (σ₁ ^ 2 + σ₂ ^ 2) :=
      mul_le_mul_of_nonneg_right hc1 (by positivity)
    have e2 : b / (3 * m) * (σ₁ ^ 2 + σ₂ ^ 2) ≤ b / (3 * m) * (2 * (σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2)) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have e3 : 0 ≤ σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2 := by nlinarith [sq_nonneg (σ₁ + σ₂)]
    have e4 : b / (3 * m) * (2 * (σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2)) ≤
        b / m * (σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2) := by
      rw [← mul_assoc, mul_comm (b / (3 * m)) 2, mul_comm 2 (b / (3 * m))]
      exact mul_le_mul_of_nonneg_right hbm e3
    nlinarith
  have hd : 0 ≤ σ₂ - σ₁ := sub_nonneg.mpr h
  calc cubicGrowth m b * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2)
      = (σ₂ - σ₁) * (cubicGrowth m b * (1 + σ₁ ^ 2 + σ₂ ^ 2)) := by ring
    _ ≤ (σ₂ - σ₁) * (b / m * (σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2) + m) :=
      mul_le_mul_of_nonneg_left key hd

/-- **Growth of the cubic after breaking**, on the branch `σ ≥ m / √b`. -/
theorem cubicPlus_growth (hm : 0 < m) (hb : 0 < b) {σ₁ σ₂ : ℝ} (h0 : 0 < σ₁) (h : σ₁ ≤ σ₂)
    (hσ₁ : m ^ 2 ≤ b * σ₁ ^ 2) :
    cubicGrowth m b * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤
      cubicPlus m b σ₂ - cubicPlus m b σ₁ := by
  rw [cubicPlus_sub]
  have hc1 : cubicGrowth m b ≤ b / (3 * m) := min_le_left _ _
  have hc2 : cubicGrowth m b ≤ m := min_le_right _ _
  have hc0 := cubicGrowth_pos hm hb
  have h12 : σ₁ ^ 2 ≤ σ₁ * σ₂ := by nlinarith
  have h22 : σ₁ ^ 2 ≤ σ₂ ^ 2 := by nlinarith
  set S := σ₁ ^ 2 + σ₁ * σ₂ + σ₂ ^ 2 with hSdef
  have hS3 : 3 * m ^ 2 ≤ b * S := by nlinarith
  have hS2 : σ₁ ^ 2 + σ₂ ^ 2 ≤ S := by nlinarith
  -- `b / m * S - m ≥ b / (3 m) * S + m`
  have key1 : b / (3 * m) * S + m ≤ b / m * S - m := by
    have e : b / m * S - m - (b / (3 * m) * S + m) = (2 * (b * S) - 6 * m ^ 2) / (3 * m) := by
      field_simp
      ring
    have : 0 ≤ (2 * (b * S) - 6 * m ^ 2) / (3 * m) := div_nonneg (by linarith) (by positivity)
    linarith
  have key : cubicGrowth m b * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤ b / m * S - m := by
    have e1 : cubicGrowth m b * (σ₁ ^ 2 + σ₂ ^ 2) ≤ b / (3 * m) * S :=
      (mul_le_mul_of_nonneg_right hc1 (by positivity)).trans
        (mul_le_mul_of_nonneg_left hS2 (by positivity))
    nlinarith
  have hd : 0 ≤ σ₂ - σ₁ := sub_nonneg.mpr h
  calc cubicGrowth m b * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2)
      = (σ₂ - σ₁) * (cubicGrowth m b * (1 + σ₁ ^ 2 + σ₂ ^ 2)) := by ring
    _ ≤ (σ₂ - σ₁) * (b / m * S - m) := mul_le_mul_of_nonneg_left key hd

/-! ### Bounds from growth -/

/-- **Hölder bound from growth.**  If `c (σ₂ - σ₁) (1 + σ₁² + σ₂²) ≤ X₂ - X₁` with `σ₁ ≤ σ₂`, then
`(σ₂ - σ₁)³ ≤ 2 (X₂ - X₁) / c`. -/
theorem cube_le_of_growth {c σ₁ σ₂ X₁ X₂ : ℝ} (hc : 0 < c) (h12 : σ₁ ≤ σ₂)
    (hg : c * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤ X₂ - X₁) :
    (σ₂ - σ₁) ^ 3 ≤ 2 * (X₂ - X₁) / c := by
  rw [le_div_iff₀ hc]
  have hd : 0 ≤ σ₂ - σ₁ := sub_nonneg.mpr h12
  have h1 : (σ₂ - σ₁) ^ 2 ≤ 2 * (1 + σ₁ ^ 2 + σ₂ ^ 2) := by nlinarith [sq_nonneg (σ₁ + σ₂)]
  have h2 : (σ₂ - σ₁) ^ 3 * c ≤ 2 * (c * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc.le hd)
    nlinarith
  linarith

/-- **Decay bound from growth.**  If `c (σ₂ - σ₁) (1 + σ₁² + σ₂²) ≤ X₂ - X₁` with `σ₁ ≤ σ₂` and
`|X| ≤ A (1 + σ²) (1 + |σ|)` at `(σ, X) = (σ₁, X₁)`, then
`(σ₂ - σ₁)³ (1 + |X₁|)² ≤ (2 + 4 A²) / c³ · (X₂ - X₁)³`. -/
theorem cube_mul_sq_le_of_growth {c A σ₁ σ₂ X₁ X₂ σ X : ℝ} (hc : 0 < c)
    (h12 : σ₁ ≤ σ₂) (hg : c * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) ≤ X₂ - X₁)
    (hσ : σ = σ₁ ∨ σ = σ₂) (hX : |X| ≤ A * (1 + σ ^ 2) * (1 + |σ|)) :
    (σ₂ - σ₁) ^ 3 * (1 + |X|) ^ 2 ≤ (2 + 4 * A ^ 2) / c ^ 3 * (X₂ - X₁) ^ 3 := by
  set d := σ₂ - σ₁ with hd_def
  have hd : 0 ≤ d := sub_nonneg.mpr h12
  set w := 1 + σ ^ 2 with hw_def
  have hw1 : 1 ≤ w := by nlinarith [sq_nonneg σ]
  -- `d w ≤ (X₂ - X₁) / c`
  have hdw : d * w ≤ (X₂ - X₁) / c := by
    rw [le_div_iff₀ hc]
    have : w ≤ 1 + σ₁ ^ 2 + σ₂ ^ 2 := by
      rcases hσ with h | h <;> (rw [hw_def, h]; nlinarith [sq_nonneg σ₁, sq_nonneg σ₂])
    nlinarith [mul_le_mul_of_nonneg_left this hd]
  have hdw0 : 0 ≤ d * w := by positivity
  -- `(1 + |X|)² ≤ (2 + 4 A²) w³`
  have habs : (1 + |σ|) ^ 2 ≤ 2 * w := by
    nlinarith [sq_abs σ, sq_nonneg (1 - |σ|)]
  have hXw : (1 + |X|) ^ 2 ≤ (2 + 4 * A ^ 2) * w ^ 3 := by
    have e1 : (1 + |X|) ^ 2 ≤ 2 + 2 * |X| ^ 2 := by nlinarith [sq_nonneg (1 - |X|)]
    have e2 : |X| ^ 2 ≤ (A * w * (1 + |σ|)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg X) hX 2
    have e3 : (A * w * (1 + |σ|)) ^ 2 ≤ A ^ 2 * w ^ 2 * (2 * w) := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left habs (by positivity)
    have e4 : (2 : ℝ) ≤ 2 * w ^ 3 := by nlinarith [pow_le_pow_left₀ zero_le_one hw1 3]
    nlinarith
  have hcube : (d * w) ^ 3 ≤ ((X₂ - X₁) / c) ^ 3 := pow_le_pow_left₀ hdw0 hdw 3
  calc d ^ 3 * (1 + |X|) ^ 2 ≤ d ^ 3 * ((2 + 4 * A ^ 2) * w ^ 3) :=
        mul_le_mul_of_nonneg_left hXw (by positivity)
    _ = (2 + 4 * A ^ 2) * (d * w) ^ 3 := by ring
    _ ≤ (2 + 4 * A ^ 2) * ((X₂ - X₁) / c) ^ 3 :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = (2 + 4 * A ^ 2) / c ^ 3 * (X₂ - X₁) ^ 3 := by rw [div_pow]; ring

/-- A cubic bound on a real number from a cubic inequality. -/
theorem abs_le_of_cube_le {σ A : ℝ} (hm : 0 < m) (hb : 0 < b) (hA : 0 ≤ A)
    (h : b / m * |σ| ^ 3 ≤ A + m * |σ|) : |σ| ≤ 1 + m / b * (A + m) := by
  have h0 : 0 ≤ m / b * (A + m) := by positivity
  rcases le_or_gt |σ| 1 with h1 | h1
  · linarith
  · have h2 : A + m * |σ| ≤ (A + m) * |σ| := by nlinarith
    have h3 : b / m * |σ| ^ 2 ≤ A + m := by
      have h4 : b / m * |σ| ^ 3 ≤ (A + m) * |σ| := h.trans h2
      have h5 : 0 < |σ| := by linarith
      nlinarith
    have h6 : |σ| ^ 2 ≤ m / b * (A + m) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]
      rw [div_mul_eq_mul_div, div_le_iff₀ hm] at h3
      linarith
    nlinarith

/-- The cubic bound `|X| ≤ A (1 + σ²) (1 + |σ|)` for both cubics, with `A = b / m + m`. -/
theorem abs_cubicMinus_le (hm : 0 < m) (hb : 0 < b) (σ : ℝ) :
    |cubicMinus m b σ| ≤ (b / m + m) * (1 + σ ^ 2) * (1 + |σ|) := by
  unfold cubicMinus
  have h1 : |b / m * σ ^ 3 + m * σ| ≤ b / m * |σ| ^ 3 + m * |σ| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < b / m), abs_of_pos hm]
  have h2 : |σ| ^ 3 ≤ (1 + σ ^ 2) * (1 + |σ|) := by
    nlinarith [sq_abs σ, abs_nonneg σ]
  have h3 : |σ| ≤ (1 + σ ^ 2) * (1 + |σ|) := by
    nlinarith [sq_abs σ, abs_nonneg σ, sq_nonneg σ]
  have : 0 < b / m := by positivity
  nlinarith

theorem abs_cubicPlus_le (hm : 0 < m) (hb : 0 < b) (σ : ℝ) :
    |cubicPlus m b σ| ≤ (b / m + m) * (1 + σ ^ 2) * (1 + |σ|) := by
  unfold cubicPlus
  have h1 : |b / m * σ ^ 3 - m * σ| ≤ b / m * |σ| ^ 3 + m * |σ| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < b / m), abs_of_pos hm]
  have h2 : |σ| ^ 3 ≤ (1 + σ ^ 2) * (1 + |σ|) := by
    nlinarith [sq_abs σ, abs_nonneg σ]
  have h3 : |σ| ≤ (1 + σ ^ 2) * (1 + |σ|) := by
    nlinarith [sq_abs σ, abs_nonneg σ, sq_nonneg σ]
  have : 0 < b / m := by positivity
  nlinarith

/-! ### The root before breaking -/

theorem exists_cubicMinus_eq (hm : 0 < m) (hb : 0 < b) (X : ℝ) : ∃ σ, cubicMinus m b σ = X := by
  set R := |X| / m with hR
  have hR0 : 0 ≤ R := by positivity
  have hmR : m * R = |X| := by
    rw [hR]
    field_simp
  have h3 : 0 ≤ b / m * R ^ 3 := by positivity
  have h1 : cubicMinus m b (-R) ≤ X := by
    have e : cubicMinus m b (-R) = -(b / m * R ^ 3) - m * R := by
      unfold cubicMinus
      ring
    rw [e]
    linarith [neg_abs_le X]
  have h2 : X ≤ cubicMinus m b R := by
    unfold cubicMinus
    linarith [le_abs_self X]
  obtain ⟨σ, -, hσ⟩ :=
    intermediate_value_Icc (by linarith) continuous_cubicMinus.continuousOn ⟨h1, h2⟩
  exact ⟨σ, hσ⟩

/-- The root `σ₋(X)` of the cubic normal form before breaking: the unique real solution of
`(b / m) σ³ + m σ = X`. -/
noncomputable def sigmaMinus (m b X : ℝ) : ℝ :=
  Classical.epsilon fun σ => cubicMinus m b σ = X

theorem cubicMinus_sigmaMinus (hm : 0 < m) (hb : 0 < b) (X : ℝ) :
    cubicMinus m b (sigmaMinus m b X) = X :=
  Classical.epsilon_spec (exists_cubicMinus_eq hm hb X)

theorem cubicMinus_strictMono (hm : 0 < m) (hb : 0 < b) : StrictMono (cubicMinus m b) := by
  intro σ₁ σ₂ h
  have := cubicMinus_growth hm hb h.le
  have hc := cubicGrowth_pos hm hb
  have : 0 < cubicGrowth m b * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) := by
    have : 0 < σ₂ - σ₁ := sub_pos.mpr h
    positivity
  linarith

/-- Uniqueness of the root before breaking. -/
theorem sigmaMinus_eq_iff (hm : 0 < m) (hb : 0 < b) {X σ : ℝ} :
    sigmaMinus m b X = σ ↔ cubicMinus m b σ = X := by
  constructor
  · rintro rfl
    exact cubicMinus_sigmaMinus hm hb X
  · intro h
    apply (cubicMinus_strictMono hm hb).injective
    rw [cubicMinus_sigmaMinus hm hb, h]

theorem sigmaMinus_strictMono (hm : 0 < m) (hb : 0 < b) : StrictMono (sigmaMinus m b) := by
  intro X₁ X₂ h
  rw [← (cubicMinus_strictMono hm hb).lt_iff_lt, cubicMinus_sigmaMinus hm hb,
    cubicMinus_sigmaMinus hm hb]
  exact h

/-! ### The root after breaking -/

/-- The value `m / √b`, where `cubicPlus m b` vanishes; `±σ₀` are the one-sided limits of
`σ₊` at `0`. -/
noncomputable def sigmaZero (m b : ℝ) : ℝ := m / Real.sqrt b

theorem sigmaZero_pos (hm : 0 < m) (hb : 0 < b) : 0 < sigmaZero m b :=
  div_pos hm (Real.sqrt_pos.mpr hb)

theorem b_mul_sigmaZero_sq (hb : 0 < b) : b * sigmaZero m b ^ 2 = m ^ 2 := by
  rw [sigmaZero, div_pow, Real.sq_sqrt hb.le]
  field_simp

theorem cubicPlus_sigmaZero (hm : 0 < m) (hb : 0 < b) : cubicPlus m b (sigmaZero m b) = 0 := by
  have h := b_mul_sigmaZero_sq (m := m) hb
  unfold cubicPlus
  have e : b / m * sigmaZero m b ^ 3 - m * sigmaZero m b =
      sigmaZero m b * (b * sigmaZero m b ^ 2 - m ^ 2) / m := by
    field_simp
  rw [e, h, sub_self, mul_zero, zero_div]

/-- A positive value of the cubic after breaking at a positive point forces `b σ² > m²`. -/
theorem sq_lt_of_cubicPlus_pos (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    (h : 0 < cubicPlus m b σ) : m ^ 2 < b * σ ^ 2 := by
  unfold cubicPlus at h
  have e : b / m * σ ^ 3 - m * σ = σ * (b * σ ^ 2 - m ^ 2) / m := by
    field_simp
  rw [e] at h
  have h1 : 0 < σ * (b * σ ^ 2 - m ^ 2) := by
    have := mul_pos h hm
    rwa [div_mul_cancel₀ _ hm.ne'] at this
  have h2 : 0 < b * σ ^ 2 - m ^ 2 := (mul_pos_iff_of_pos_left hσ).mp h1
  linarith

theorem exists_cubicPlus_eq_pos (hm : 0 < m) (hb : 0 < b) {X : ℝ} (hX : 0 < X) :
    ∃ σ, 0 < σ ∧ cubicPlus m b σ = X := by
  set σ₀ := sigmaZero m b
  have hσ₀ : 0 < σ₀ := sigmaZero_pos hm hb
  have hσ₀sq : b * σ₀ ^ 2 = m ^ 2 := b_mul_sigmaZero_sq hb
  have h0 : cubicPlus m b σ₀ = 0 := cubicPlus_sigmaZero hm hb
  set R := 1 + 2 * m ^ 2 / b + 2 * m * X / b with hR
  have hA : 0 ≤ 2 * m ^ 2 / b := by positivity
  have hB : 0 ≤ 2 * m * X / b := by positivity
  have hR1 : 1 ≤ R := by linarith
  have hbR1 : 2 * m ^ 2 ≤ b * R := by
    have : b * (2 * m ^ 2 / b) = 2 * m ^ 2 := by field_simp
    nlinarith
  have hbR2 : 2 * m * X ≤ b * R := by
    have : b * (2 * m * X / b) = 2 * m * X := by field_simp
    nlinarith
  have hRR : R ≤ R ^ 2 := by nlinarith
  have hRσ : σ₀ ≤ R := by
    by_contra hcon
    push Not at hcon
    have e1 : σ₀ ^ 2 ≤ R := by nlinarith
    nlinarith
  have hRX : X ≤ cubicPlus m b R := by
    unfold cubicPlus
    have e : b / m * R ^ 3 - m * R = (b * R ^ 3 - m ^ 2 * R) / m := by
      field_simp
    rw [e, le_div_iff₀ hm]
    have e2 : 2 * m ^ 2 * R ^ 2 ≤ b * R ^ 3 := by nlinarith
    have e3 : m ^ 2 * R ≤ m ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hRR (by positivity)
    have e4 : R ≤ R ^ 3 := by nlinarith
    have e5 : b * R ≤ b * R ^ 3 := mul_le_mul_of_nonneg_left e4 hb.le
    nlinarith
  obtain ⟨σ, hσI, hσ⟩ :=
    intermediate_value_Icc hRσ continuous_cubicPlus.continuousOn ⟨by rw [h0]; exact hX.le, hRX⟩
  exact ⟨σ, lt_of_lt_of_le hσ₀ hσI.1, hσ⟩

/-- The root `σ₊(X)` of the cubic normal form after breaking: for `X > 0` the positive root of
`(b / m) σ³ - m σ = X`, for `X < 0` the negative root, and `0` at `X = 0`. -/
noncomputable def sigmaPlus (m b X : ℝ) : ℝ :=
  if 0 < X then Classical.epsilon (fun σ => 0 < σ ∧ cubicPlus m b σ = X)
  else if X < 0 then -Classical.epsilon (fun σ => 0 < σ ∧ cubicPlus m b σ = -X)
  else 0

theorem sigmaPlus_zero : sigmaPlus m b 0 = 0 := by
  simp [sigmaPlus]

theorem sigmaPlus_spec_of_pos (hm : 0 < m) (hb : 0 < b) {X : ℝ} (hX : 0 < X) :
    0 < sigmaPlus m b X ∧ cubicPlus m b (sigmaPlus m b X) = X := by
  rw [sigmaPlus, ite_eq_left hX]
  exact Classical.epsilon_spec (exists_cubicPlus_eq_pos hm hb hX)

theorem sigmaPlus_neg (X : ℝ) : sigmaPlus m b (-X) = -sigmaPlus m b X := by
  rcases lt_trichotomy X 0 with h | h | h
  · have h' : 0 < -X := neg_pos.mpr h
    rw [sigmaPlus, ite_eq_left h', sigmaPlus, ite_eq_right (not_lt.mpr h.le), ite_eq_left h,
      neg_neg]
  · subst h
    simp [sigmaPlus]
  · have h1 : ¬ 0 < -X := not_lt.mpr (neg_nonpos.mpr h.le)
    have h2 : -X < 0 := neg_neg_iff_pos.mpr h
    rw [sigmaPlus, ite_eq_right h1, ite_eq_left h2, sigmaPlus, ite_eq_left h]
    simp only [neg_neg]

theorem sigmaPlus_spec_of_neg (hm : 0 < m) (hb : 0 < b) {X : ℝ} (hX : X < 0) :
    sigmaPlus m b X < 0 ∧ cubicPlus m b (sigmaPlus m b X) = X := by
  have h := sigmaPlus_spec_of_pos (m := m) (b := b) hm hb (neg_pos.mpr hX)
  have e : sigmaPlus m b X = -sigmaPlus m b (-X) := by
    rw [sigmaPlus_neg, neg_neg]
  rw [e, cubicPlus_neg, h.2, neg_neg]
  exact ⟨neg_neg_iff_pos.mpr h.1, rfl⟩

/-- The root after breaking solves the cubic for `X ≠ 0`. -/
theorem cubicPlus_sigmaPlus (hm : 0 < m) (hb : 0 < b) {X : ℝ} (hX : X ≠ 0) :
    cubicPlus m b (sigmaPlus m b X) = X := by
  rcases hX.lt_or_gt with h | h
  · exact (sigmaPlus_spec_of_neg hm hb h).2
  · exact (sigmaPlus_spec_of_pos hm hb h).2

/-- The root after breaking lies on the outer branches: `b σ₊(X)² > m²` for `X ≠ 0`. -/
theorem sq_lt_sigmaPlus (hm : 0 < m) (hb : 0 < b) {X : ℝ} (hX : X ≠ 0) :
    m ^ 2 < b * sigmaPlus m b X ^ 2 := by
  rcases hX.lt_or_gt with h | h
  · have h1 := sigmaPlus_spec_of_pos (m := m) (b := b) hm hb (neg_pos.mpr h)
    have h2 := sq_lt_of_cubicPlus_pos hm h1.1 (by rw [h1.2]; exact neg_pos.mpr h)
    have e : sigmaPlus m b X = -sigmaPlus m b (-X) := by rw [sigmaPlus_neg, neg_neg]
    rw [e, neg_sq]
    exact h2
  · have h1 := sigmaPlus_spec_of_pos (m := m) (b := b) hm hb h
    exact sq_lt_of_cubicPlus_pos hm h1.1 (by rw [h1.2]; exact h)

/-- Uniqueness of the root after breaking: a root with the sign of `X` is `σ₊(X)`. -/
theorem sigmaPlus_eq_of_pos (hm : 0 < m) (hb : 0 < b) {X σ : ℝ} (hX : 0 < X) (hσ : 0 < σ)
    (h : cubicPlus m b σ = X) : sigmaPlus m b X = σ := by
  obtain ⟨h1, h2⟩ := sigmaPlus_spec_of_pos (m := m) (b := b) hm hb hX
  set σ' := sigmaPlus m b X
  have k1 := sq_lt_of_cubicPlus_pos hm h1 (by rw [h2]; exact hX)
  have k2 := sq_lt_of_cubicPlus_pos hm hσ (by rw [h]; exact hX)
  have hsub := cubicPlus_sub m b σ' σ
  rw [h, h2, sub_self] at hsub
  have hfac : 0 < b / m * (σ' ^ 2 + σ' * σ + σ ^ 2) - m := by
    have e : b / m * (σ' ^ 2 + σ' * σ + σ ^ 2) - m =
        (b * σ' ^ 2 + b * (σ' * σ) + b * σ ^ 2 - m ^ 2) / m := by
      field_simp
    rw [e]
    apply div_pos _ hm
    have : 0 < b * (σ' * σ) := by positivity
    nlinarith
  rcases mul_eq_zero.mp hsub.symm with h3 | h3
  · linarith
  · linarith

theorem sigmaPlus_eq_of_neg (hm : 0 < m) (hb : 0 < b) {X σ : ℝ} (hX : X < 0) (hσ : σ < 0)
    (h : cubicPlus m b σ = X) : sigmaPlus m b X = σ := by
  have h1 := sigmaPlus_eq_of_pos (m := m) (b := b) hm hb (neg_pos.mpr hX) (neg_pos.mpr hσ)
    (by rw [cubicPlus_neg, h])
  rw [← neg_neg X, sigmaPlus_neg, h1, neg_neg]

/-- On the positive branch the cubic after breaking is strictly increasing. -/
theorem cubicPlus_lt_cubicPlus (hm : 0 < m) (hb : 0 < b) {σ₁ σ₂ : ℝ} (h0 : 0 < σ₁)
    (h : σ₁ < σ₂) (hσ₁ : m ^ 2 ≤ b * σ₁ ^ 2) : cubicPlus m b σ₁ < cubicPlus m b σ₂ := by
  have := cubicPlus_growth hm hb h0 h.le hσ₁
  have hc := cubicGrowth_pos hm hb
  have : 0 < cubicGrowth m b * (σ₂ - σ₁) * (1 + σ₁ ^ 2 + σ₂ ^ 2) := by
    have : 0 < σ₂ - σ₁ := sub_pos.mpr h
    positivity
  linarith

/-- `σ₊` is nondecreasing. -/
theorem sigmaPlus_monotone (hm : 0 < m) (hb : 0 < b) : Monotone (sigmaPlus m b) := by
  -- positive side
  have hpos : ∀ X₁ X₂, 0 < X₁ → X₁ ≤ X₂ → sigmaPlus m b X₁ ≤ sigmaPlus m b X₂ := by
    intro X₁ X₂ h1 h12
    obtain ⟨a1, a2⟩ := sigmaPlus_spec_of_pos (m := m) (b := b) hm hb h1
    obtain ⟨b1, b2⟩ := sigmaPlus_spec_of_pos (m := m) (b := b) hm hb (lt_of_lt_of_le h1 h12)
    by_contra hcon
    push Not at hcon
    have k := sq_lt_of_cubicPlus_pos hm b1 (by rw [b2]; linarith)
    have := cubicPlus_lt_cubicPlus hm hb b1 hcon k.le
    rw [a2, b2] at this
    linarith
  intro X₁ X₂ h12
  rcases lt_trichotomy X₁ 0 with h1 | h1 | h1
  · rcases lt_trichotomy X₂ 0 with h2 | h2 | h2
    · -- both negative: use oddness
      have := hpos (-X₂) (-X₁) (neg_pos.mpr h2) (neg_le_neg h12)
      rw [sigmaPlus_neg, sigmaPlus_neg] at this
      linarith
    · rw [h2, sigmaPlus_zero]
      exact (sigmaPlus_spec_of_neg hm hb h1).1.le
    · exact (sigmaPlus_spec_of_neg hm hb h1).1.le.trans (sigmaPlus_spec_of_pos hm hb h2).1.le
  · rw [h1, sigmaPlus_zero]
    rcases h12.lt_or_eq with h | h
    · rw [h1] at h
      exact (sigmaPlus_spec_of_pos hm hb h).1.le
    · rw [← h, h1, sigmaPlus_zero]
  · exact hpos X₁ X₂ h1 h12

/-! ### The profiles and the collapse functions -/

/-- The limiting velocity profile before breaking, `U₋(X) = -m σ₋(X)`. -/
noncomputable def profileMinus (m b X : ℝ) : ℝ := -m * sigmaMinus m b X

/-- The limiting velocity profile after breaking, `U₊(X) = -m σ₊(X)`. -/
noncomputable def profilePlus (m b X : ℝ) : ℝ := -m * sigmaPlus m b X

/-- The collapse function `Φ_p(ξ) = ξ^(-1 - p/3) ∫_ℝ |U (X + ξ) - U X|^p dX` of a profile `U`. -/
noncomputable def collapseFn (U : ℝ → ℝ) (p ξ : ℝ) : ℝ :=
  ξ ^ (-1 - p / 3) * ∫ X, |U (X + ξ) - U X| ^ p

end Intermittency.Similarity
