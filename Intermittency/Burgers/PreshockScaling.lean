/-
Intermittency/Burgers/PreshockScaling.lean

The structure functions of a periodic velocity profile with cube-root singularities: their
limits at small separations, the exponents min(p, 1 + p/3), the flatness and the consequences.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.CubeRoot
public import Intermittency.Universal
public import Intermittency.Scaling
public import Intermittency.Moments

/-!
# Structure functions at the breaking time

Let `u` be a continuous `1`-periodic profile with cube-root singularities at the points `x i`
(`CubeRootProfile u x a`), and let `S_p(ℓ) = ∫₀¹ |u (y + ℓ) - u y|^p dy` be its structure
functions.  Put `I_p = ∫_ℝ |cbrt (X + 1) - cbrt X|^p dX` (`cubeRootIntegral`).  This file proves
Theorem 7.2 of the manuscript from the fields of `CubeRootProfile` alone.  All limits are taken as
`ℓ → 0⁺`.

* `integrable_cubeRootIntegrand`, `cubeRootIntegral_pos`: `I_p` is finite and positive for
  `p > 3/2`;
* `tendsto_structureFunction_div_rpow`, `integral_abs_deriv_rpow_pos`: for `0 ≤ p < 3/2`,
  `S_p(ℓ) / ℓ^p → ∫₀¹ |u'|^p`, and the limit is positive;
* `tendsto_structureFunction_three_halves`: `S_{3/2}(ℓ) / (ℓ^{3/2} |log ℓ|) → 2 ∑ᵢ (aᵢ/3)^{3/2}`;
* `tendsto_structureFunction_div_rpow_of_lt`: for `p > 3/2`,
  `S_p(ℓ) / ℓ^{1 + p/3} → I_p ∑ᵢ aᵢ^p`;
* `tendsto_integral_increment_cube`: `ℓ^{-2} ∫₀¹ (δ_ℓ u)³ → -I_3 ∑ᵢ aᵢ³`;
* `hasExponents`: the increments have the exponents `ζ_p = min (p, 1 + p/3)` for all `p ≥ 0`;
* `tendsto_mul_flatness`, `flatness_limit_pos`, `tendsto_flatness_atTop`:
  `ℓ S_4(ℓ) / S_2(ℓ)² → I_4 ∑ᵢ aᵢ⁴ / (I_2 ∑ᵢ aᵢ²)² > 0`, so the flatness grows like `ℓ^{-1}`;
* the consequences stated after the theorem: the exponents lie between `min (p, 1)` and `p`
  (`min_one_le_min_one_add_div_three`), they are concave and nondecreasing with `ζ_3 = 2`
  (`concaveOn_min_one_add_div_three`, `monotone_min_one_add_div_three`,
  `min_one_add_div_three_three`), the signed third moment is negative at small separations
  (`eventually_integral_increment_cube_neg`), so that no flux bound `c ℓ ≤ |∫₀¹ (δ_ℓ u)³|` holds
  (`not_exists_flux_bound`), and `S_{3/2}(ℓ) / ℓ^{3/2} → ∞`, so that no bound
  `S_{3/2}(ℓ) ≤ C ℓ^{3/2}` holds (`tendsto_structureFunction_three_halves_div_rpow_atTop`,
  `not_exists_structureFunction_three_halves_le`).

The proof follows the manuscript.  A unit window is split into the neighbourhoods of the singular
points and a remainder on which `|δ_ℓ u| ≤ C ℓ`.  Near a singular point the substitution
`y = xᵢ + ℓ X` and dominated convergence give the orders above `3/2`.  For the orders below `3/2`
dominated convergence applies to the difference quotients `δ_ℓ u / ℓ → u'`.  For the order `3/2`
the substitution `r = δ ℓ^θ` turns the logarithmic integral into an average over `θ ∈ (0, 1)`, to
which dominated convergence applies again.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### The real cube root -/

theorem cbrt_of_nonneg {r : ℝ} (hr : 0 ≤ r) : cbrt r = r ^ (1 / 3 : ℝ) := by
  simp only [cbrt, hr, ↓reduceIte]

theorem cbrt_of_neg {r : ℝ} (hr : r < 0) : cbrt r = -((-r) ^ (1 / 3 : ℝ)) := by
  simp only [cbrt, not_le.mpr hr, ↓reduceIte]

@[simp]
theorem cbrt_zero : cbrt 0 = 0 := by
  rw [cbrt_of_nonneg le_rfl, Real.zero_rpow (by norm_num)]

theorem rpow_one_third_pow_three {t : ℝ} (ht : 0 ≤ t) : (t ^ (1 / 3 : ℝ)) ^ 3 = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

/-- The cube of the cube root. -/
theorem cbrt_pow_three (r : ℝ) : cbrt r ^ 3 = r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [cbrt_of_nonneg hr, rpow_one_third_pow_three hr]
  · rw [cbrt_of_neg hr, neg_pow, rpow_one_third_pow_three (by linarith)]
    ring

theorem abs_cbrt (r : ℝ) : |cbrt r| = |r| ^ (1 / 3 : ℝ) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [cbrt_of_nonneg hr, abs_of_nonneg hr, abs_of_nonneg (Real.rpow_nonneg hr _)]
  · rw [cbrt_of_neg hr, abs_neg, abs_of_neg hr,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]

/-- The cube root is strictly increasing. -/
theorem cbrt_strictMono : StrictMono cbrt := by
  intro r s hrs
  by_contra h
  have h3 := (Odd.strictMono_pow (R := ℝ) (n := 3) ⟨1, by norm_num⟩).monotone (not_lt.mp h)
  simp only [cbrt_pow_three] at h3
  linarith

/-- The cube root is continuous. -/
theorem continuous_cbrt : Continuous cbrt := by
  have h : cbrt = fun r => if (0 : ℝ) ≤ r then r ^ (1 / 3 : ℝ) else -((-r) ^ (1 / 3 : ℝ)) := rfl
  rw [h]
  refine Continuous.if_le (Real.continuous_rpow_const (by norm_num))
    ((Real.continuous_rpow_const (by norm_num)).comp continuous_neg).neg continuous_const
    continuous_id fun r hr => ?_
  rw [← hr, neg_zero, Real.zero_rpow (by norm_num), neg_zero]

/-- Homogeneity of the cube root under nonnegative factors. -/
theorem cbrt_mul_of_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (r : ℝ) :
    cbrt (ℓ * r) = ℓ ^ (1 / 3 : ℝ) * cbrt r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [cbrt_of_nonneg (mul_nonneg hℓ hr), cbrt_of_nonneg hr, Real.mul_rpow hℓ hr]
  · rcases hℓ.eq_or_lt with rfl | hℓ'
    · rw [zero_mul, cbrt_zero, Real.zero_rpow (by norm_num), zero_mul]
    · rw [cbrt_of_neg (mul_neg_of_pos_of_neg hℓ' hr), cbrt_of_neg hr,
        show -(ℓ * r) = ℓ * (-r) by ring, Real.mul_rpow hℓ (by linarith)]
      ring

theorem cbrt_ne_zero {r : ℝ} (hr : r ≠ 0) : cbrt r ≠ 0 := by
  intro h
  have h3 := cbrt_pow_three r
  rw [h] at h3
  norm_num at h3
  exact hr h3.symm

/-- The gap `cbrt (X + 1) - cbrt X` is positive. -/
theorem cbrt_gap_pos (X : ℝ) : 0 < cbrt (X + 1) - cbrt X :=
  sub_pos.mpr (cbrt_strictMono (by linarith))

/-- The gap `cbrt (X + 1) - cbrt X` decays like `|X|^(-2/3)`, in the polynomial form
`(cbrt (X + 1) - cbrt X)³ (1 + |X|)² ≤ 40`. -/
theorem cbrt_gap_pow_three_mul_le (X : ℝ) :
    (cbrt (X + 1) - cbrt X) ^ 3 * (1 + |X|) ^ 2 ≤ 40 := by
  set A := cbrt (X + 1) with hAdef
  set B := cbrt X with hBdef
  have hA : A ^ 3 = X + 1 := cbrt_pow_three _
  have hB : B ^ 3 = X := cbrt_pow_three _
  have hpos : 0 < A - B := cbrt_gap_pos X
  have hQ : (A - B) * (A ^ 2 + A * B + B ^ 2) = 1 := by
    have : (A - B) * (A ^ 2 + A * B + B ^ 2) = A ^ 3 - B ^ 3 := by ring
    rw [this, hA, hB]
    ring
  set Q := A ^ 2 + A * B + B ^ 2 with hQdef
  have hQ2 : (A ^ 2 + B ^ 2) / 2 ≤ Q := by nlinarith [sq_nonneg (A + B)]
  have hAB0 : 0 ≤ (A ^ 2 + B ^ 2) / 2 := by positivity
  have hQ3 : ((A ^ 2 + B ^ 2) / 2) ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ hAB0 hQ2 3
  have h6 : A ^ 6 + B ^ 6 ≤ (A ^ 2 + B ^ 2) ^ 3 := by
    nlinarith [mul_nonneg (pow_nonneg (sq_nonneg A) 2) (sq_nonneg B),
      mul_nonneg (sq_nonneg A) (pow_nonneg (sq_nonneg B) 2)]
  have hA6 : A ^ 6 = (X + 1) ^ 2 := by rw [show A ^ 6 = (A ^ 3) ^ 2 by ring, hA]
  have hB6 : B ^ 6 = X ^ 2 := by rw [show B ^ 6 = (B ^ 3) ^ 2 by ring, hB]
  have hX : (1 + |X|) ^ 2 ≤ 5 * ((X + 1) ^ 2 + X ^ 2) := by
    rcases le_or_gt 0 X with h | h
    · rw [abs_of_nonneg h]
      nlinarith
    · rw [abs_of_neg h]
      nlinarith [sq_nonneg (3 * X + 2)]
  have hmain : (1 + |X|) ^ 2 ≤ 40 * Q ^ 3 := by
    have : ((A ^ 2 + B ^ 2) / 2) ^ 3 = (A ^ 2 + B ^ 2) ^ 3 / 8 := by ring
    rw [this] at hQ3
    nlinarith
  have h1 : (A - B) ^ 3 * Q ^ 3 = 1 := by
    rw [← mul_pow, hQ, one_pow]
  have hc : 0 ≤ (A - B) ^ 3 := pow_nonneg hpos.le 3
  calc (A - B) ^ 3 * (1 + |X|) ^ 2 ≤ (A - B) ^ 3 * (40 * Q ^ 3) :=
        mul_le_mul_of_nonneg_left hmain hc
    _ = 40 := by rw [mul_left_comm, h1, mul_one]

/-- The bound `|cbrt (X + 1) - cbrt X| ^ p ≤ 40^(p/3) (1 + |X|)^(-2p/3)` for `p ≥ 0`. -/
theorem abs_cbrt_gap_rpow_le {p : ℝ} (hp : 0 ≤ p) (X : ℝ) :
    |cbrt (X + 1) - cbrt X| ^ p ≤ 40 ^ (p / 3) * (1 + |X|) ^ (-(2 * p / 3)) := by
  have hφ := cbrt_gap_pos X
  have hX : 0 < 1 + |X| := by positivity
  have hX2 : 0 < (1 + |X|) ^ 2 := by positivity
  have h3 : (cbrt (X + 1) - cbrt X) ^ 3 ≤ 40 / (1 + |X|) ^ 2 := by
    rw [le_div_iff₀ hX2]
    exact cbrt_gap_pow_three_mul_le X
  rw [abs_of_pos hφ]
  have hpow : (cbrt (X + 1) - cbrt X) ^ p = ((cbrt (X + 1) - cbrt X) ^ 3) ^ (p / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hφ.le]
    congr 1
    push_cast
    ring
  rw [hpow]
  calc ((cbrt (X + 1) - cbrt X) ^ 3) ^ (p / 3) ≤ (40 / (1 + |X|) ^ 2) ^ (p / 3) :=
        Real.rpow_le_rpow (pow_nonneg hφ.le 3) h3 (by positivity)
    _ = 40 ^ (p / 3) * (1 + |X|) ^ (-(2 * p / 3)) := by
        have e : ((2 : ℕ) : ℝ) * (p / 3) = 2 * p / 3 := by push_cast; ring
        rw [Real.div_rpow (by norm_num) hX2.le, ← Real.rpow_natCast, ← Real.rpow_mul hX.le, e,
          Real.rpow_neg hX.le, div_eq_mul_inv]

/-! ### The constant `I_p` -/

/-- The constant `I_p = ∫_ℝ (cbrt (X + 1) - cbrt X)^p dX` (the integrand is positive). -/
noncomputable def cubeRootIntegral (p : ℝ) : ℝ := ∫ X, |cbrt (X + 1) - cbrt X| ^ p

theorem continuous_cbrt_gap : Continuous fun X : ℝ => cbrt (X + 1) - cbrt X :=
  (continuous_cbrt.comp (continuous_id.add continuous_const)).sub continuous_cbrt

/-- The weight `(1 + |X|)^(-s)` is integrable on the line for `s > 1`. -/
theorem integrable_one_add_abs_rpow_neg {s : ℝ} (hs : 1 < s) :
    Integrable (fun X : ℝ => (1 + |X|) ^ (-s)) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := s)
    (by rw [Module.finrank_self]; exact_mod_cast hs)
  simpa only [Real.norm_eq_abs] using h

/-- **The integral `I_p` converges for `p > 3/2`.** -/
theorem integrable_cubeRootIntegrand {p : ℝ} (hp : 3 / 2 < p) :
    Integrable (fun X : ℝ => |cbrt (X + 1) - cbrt X| ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  refine Integrable.mono' ((integrable_one_add_abs_rpow_neg (s := 2 * p / 3)
    (by linarith)).const_mul (40 ^ (p / 3))) ?_ (ae_of_all _ fun X => ?_)
  · exact ((continuous_abs.comp continuous_cbrt_gap).measurable.pow_const p).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact abs_cbrt_gap_rpow_le hp0 X

/-- **The constant `I_p` is positive for `p > 3/2`.** -/
theorem cubeRootIntegral_pos {p : ℝ} (hp : 3 / 2 < p) : 0 < cubeRootIntegral p := by
  rw [cubeRootIntegral, integral_pos_iff_support_of_nonneg
    (fun X => Real.rpow_nonneg (abs_nonneg _) _) (integrable_cubeRootIntegrand hp)]
  have hsupp : Function.support (fun X : ℝ => |cbrt (X + 1) - cbrt X| ^ p) = univ :=
    eq_univ_of_forall fun X =>
      (Real.rpow_pos_of_pos (abs_pos.mpr (cbrt_gap_pos X).ne') p).ne'
  rw [hsupp, Real.volume_univ]
  exact ENNReal.zero_lt_top

/-! ### Splitting a period into neighbourhoods of the singular points and a remainder -/

/-- The open `δ`-neighbourhood of the translates `x₀ + k`, `k ∈ ℤ`. -/
def latticeNbhd (x₀ δ : ℝ) : Set ℝ := ⋃ k : ℤ, Ioo (x₀ + k - δ) (x₀ + k + δ)

/-- The points at distance at least `δ` from every point `x i + k`. -/
def farSet {N : ℕ} (x : Fin N → ℝ) (δ : ℝ) : Set ℝ := ⋂ i, (latticeNbhd (x i) δ)ᶜ

theorem measurableSet_latticeNbhd (x₀ δ : ℝ) : MeasurableSet (latticeNbhd x₀ δ) :=
  (isOpen_iUnion fun _ => isOpen_Ioo).measurableSet

theorem measurableSet_farSet {N : ℕ} (x : Fin N → ℝ) (δ : ℝ) : MeasurableSet (farSet x δ) :=
  MeasurableSet.iInter fun i => (measurableSet_latticeNbhd (x i) δ).compl

theorem mem_latticeNbhd {x₀ δ y : ℝ} :
    y ∈ latticeNbhd x₀ δ ↔ ∃ k : ℤ, |y - (x₀ + k)| < δ := by
  simp only [latticeNbhd, mem_iUnion, mem_Ioo, abs_lt]
  constructor <;> rintro ⟨k, h1, h2⟩ <;> exact ⟨k, by linarith, by linarith⟩

theorem mem_farSet {N : ℕ} {x : Fin N → ℝ} {δ y : ℝ} :
    y ∈ farSet x δ ↔ ∀ i (k : ℤ), δ ≤ |y - (x i + k)| := by
  simp only [farSet, mem_iInter, mem_compl_iff, mem_latticeNbhd, not_exists, not_lt]

theorem add_one_mem_latticeNbhd {x₀ δ y : ℝ} :
    y + 1 ∈ latticeNbhd x₀ δ ↔ y ∈ latticeNbhd x₀ δ := by
  simp only [mem_latticeNbhd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    have e : y - (x₀ + ((k - 1 : ℤ) : ℝ)) = y + 1 - (x₀ + k) := by push_cast; ring
    rwa [e]
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    have e : y + 1 - (x₀ + ((k + 1 : ℤ) : ℝ)) = y - (x₀ + k) := by push_cast; ring
    rwa [e]

/-- Inside the window of length one centred at `x₀`, the lattice neighbourhood is the interval
`(x₀ - δ, x₀ + δ)`. -/
theorem mem_latticeNbhd_iff_of_abs_le {x₀ δ y : ℝ} (hδ : δ ≤ 1 / 2) (hy : |y - x₀| ≤ 1 / 2) :
    y ∈ latticeNbhd x₀ δ ↔ |y - x₀| < δ := by
  rw [mem_latticeNbhd]
  constructor
  · rintro ⟨k, hk⟩
    rw [abs_lt] at hk
    rw [abs_le] at hy
    have hk1 : (k : ℝ) < 1 := by linarith [hk.1, hy.2]
    have hk2 : (-1 : ℝ) < k := by linarith [hk.2, hy.1]
    have h1 : k < 1 := by exact_mod_cast hk1
    have h2 : -1 < k := by exact_mod_cast hk2
    obtain rfl : k = 0 := by omega
    rw [abs_lt]
    push_cast at hk
    constructor <;> linarith [hk.1, hk.2]
  · intro h
    exact ⟨0, by simpa using h⟩

/-- Two lattice neighbourhoods of separated points are disjoint. -/
theorem eq_of_mem_latticeNbhd {N : ℕ} {x : Fin N → ℝ} {δ : ℝ}
    (hsep : ∀ i j (k : ℤ), (i ≠ j ∨ k ≠ 0) → 4 * δ < |x i + k - x j|) {i j : Fin N} {y : ℝ}
    (hi : y ∈ latticeNbhd (x i) δ) (hj : y ∈ latticeNbhd (x j) δ) : i = j := by
  by_contra hij
  obtain ⟨k, hk⟩ := mem_latticeNbhd.mp hi
  obtain ⟨m, hm⟩ := mem_latticeNbhd.mp hj
  have h := hsep i j (k - m) (Or.inl hij)
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg _) hk
  have e : x i + ((k - m : ℤ) : ℝ) - x j = (y - (x j + m)) - (y - (x i + k)) := by
    push_cast
    ring
  have h2 : |x i + ((k - m : ℤ) : ℝ) - x j| < 2 * δ := by
    rw [e]
    calc _ ≤ |y - (x j + m)| + |y - (x i + k)| := abs_sub _ _
      _ < δ + δ := add_lt_add hm hk
      _ = 2 * δ := by ring
  linarith

/-- Pointwise splitting of a function into its parts near the singular points and far from
them. -/
theorem sum_indicator_add_indicator_farSet {N : ℕ} {x : Fin N → ℝ} {δ : ℝ}
    (hsep : ∀ i j (k : ℤ), (i ≠ j ∨ k ≠ 0) → 4 * δ < |x i + k - x j|) (F : ℝ → ℝ) (y : ℝ) :
    ∑ i, (latticeNbhd (x i) δ).indicator F y + (farSet x δ).indicator F y = F y := by
  by_cases hy : y ∈ farSet x δ
  · have hy' : ∀ i, y ∉ latticeNbhd (x i) δ := by
      simpa only [farSet, mem_iInter, mem_compl_iff] using hy
    have h0 : ∀ i, (latticeNbhd (x i) δ).indicator F y = 0 := fun i =>
      indicator_of_notMem (hy' i) F
    simp only [h0, Finset.sum_const_zero, zero_add, indicator_of_mem hy]
  · have hex : ∃ i, y ∈ latticeNbhd (x i) δ := by
      by_contra h
      exact hy (by
        simp only [farSet, mem_iInter, mem_compl_iff]
        exact fun i hi => h ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := hex
    rw [indicator_of_notMem hy, add_zero, Finset.sum_eq_single i, indicator_of_mem hi]
    · intro j _ hji
      exact indicator_of_notMem (fun hj => hji (eq_of_mem_latticeNbhd hsep hj hi)) F
    · intro h
      exact absurd (Finset.mem_univ i) h

/-- By periodicity, the integral over a period of the part of `F` near the translates of `x₀`
is the integral of `F` over `(x₀ - δ, x₀ + δ)`. -/
theorem integral_indicator_latticeNbhd {x₀ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) {F : ℝ → ℝ}
    (hper : Function.Periodic F 1) (hF : IntervalIntegrable F volume (x₀ - δ) (x₀ + δ)) :
    IntervalIntegrable ((latticeNbhd x₀ δ).indicator F) volume 0 1 ∧
      ∫ y in (0 : ℝ)..1, (latticeNbhd x₀ δ).indicator F y = ∫ y in (x₀ - δ)..(x₀ + δ), F y := by
  set G := (latticeNbhd x₀ δ).indicator F with hGdef
  have hGper : Function.Periodic G 1 := fun y => by
    by_cases hy : y ∈ latticeNbhd x₀ δ
    · rw [hGdef, indicator_of_mem hy, indicator_of_mem (add_one_mem_latticeNbhd.mpr hy), hper y]
    · rw [hGdef, indicator_of_notMem hy,
        indicator_of_notMem (fun h => hy (add_one_mem_latticeNbhd.mp h))]
  have hEq : EqOn G ((Ioo (x₀ - δ) (x₀ + δ)).indicator F) (Ioc (x₀ - 1 / 2) (x₀ + 1 / 2)) := by
    intro y hy
    have hy' : |y - x₀| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have hiff : y ∈ latticeNbhd x₀ δ ↔ y ∈ Ioo (x₀ - δ) (x₀ + δ) := by
      rw [mem_latticeNbhd_iff_of_abs_le hδ2 hy', mem_Ioo, abs_lt]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases h : y ∈ Ioo (x₀ - δ) (x₀ + δ)
    · rw [hGdef, indicator_of_mem (hiff.mpr h), indicator_of_mem h]
    · rw [hGdef, indicator_of_notMem (fun h' => h (hiff.mp h')), indicator_of_notMem h]
  have hsub : Ioo (x₀ - δ) (x₀ + δ) ⊆ Ioc (x₀ - 1 / 2) (x₀ + 1 / 2) :=
    Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by linarith) (by linarith))
  have hIoc : IntegrableOn G (Ioc (x₀ - 1 / 2) (x₀ + 1 / 2)) := by
    have h1 : Integrable ((Ioo (x₀ - δ) (x₀ + δ)).indicator F) := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact hF.1.mono_set Ioo_subset_Ioc_self
    exact h1.integrableOn.congr_fun hEq.symm measurableSet_Ioc
  have e1 : x₀ - 1 / 2 + 1 = x₀ + 1 / 2 := by ring
  have hint : IntervalIntegrable G volume (x₀ - 1 / 2) (x₀ - 1 / 2 + 1) := by
    rw [e1, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hIoc
  refine ⟨hGper.intervalIntegrable one_ne_zero hint 0 1, ?_⟩
  have h0 := hGper.intervalIntegral_add_eq 0 (x₀ - 1 / 2)
  rw [zero_add, e1] at h0
  rw [h0, intervalIntegral.integral_of_le (by linarith),
    setIntegral_congr_fun measurableSet_Ioc hEq, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr hsub,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- **Splitting a period.**  Let the points `x i` be `4δ`-separated modulo `1`, and let `F` be
`1`-periodic, measurable, integrable near each `x i` and bounded on the set `farSet x δ` of points
at distance at least `δ` from all `x i + k`.  Then
`∫₀¹ F = ∑ᵢ ∫_{xᵢ-δ}^{xᵢ+δ} F + ∫₀¹ 1_{farSet} F`. -/
theorem integral_eq_sum_add_farSet {N : ℕ} {x : Fin N → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ i j (k : ℤ), (i ≠ j ∨ k ≠ 0) → 4 * δ < |x i + k - x j|)
    {F : ℝ → ℝ} (hper : Function.Periodic F 1) (hmeas : AEStronglyMeasurable F volume)
    (hnear : ∀ i, IntervalIntegrable F volume (x i - δ) (x i + δ)) {B : ℝ}
    (hfar : ∀ y ∈ farSet x δ, |F y| ≤ B) :
    ∫ y in (0 : ℝ)..1, F y =
      (∑ i, ∫ y in (x i - δ)..(x i + δ), F y) + ∫ y in (0 : ℝ)..1, (farSet x δ).indicator F y := by
  have hδ2 : ∀ i : Fin N, δ ≤ 1 / 2 := fun i => by
    have h := hsep i i 1 (Or.inr one_ne_zero)
    rw [Int.cast_one, add_sub_cancel_left, abs_one] at h
    linarith
  have hnearI := fun i => integral_indicator_latticeNbhd hδ (hδ2 i) hper (hnear i)
  have hfarI : IntervalIntegrable ((farSet x δ).indicator F) volume 0 1 := by
    refine IntervalIntegrable.mono_fun' (g := fun _ => |B|) intervalIntegrable_const
      ((hmeas.indicator (measurableSet_farSet x δ)).restrict) (ae_of_all _ fun y => ?_)
    show ‖(farSet x δ).indicator F y‖ ≤ |B|
    by_cases hy : y ∈ farSet x δ
    · rw [indicator_of_mem hy, Real.norm_eq_abs]
      exact (hfar y hy).trans (le_abs_self B)
    · rw [indicator_of_notMem hy, norm_zero]
      exact abs_nonneg B
  have hsumI :
      IntervalIntegrable (fun y => ∑ i, (latticeNbhd (x i) δ).indicator F y) volume 0 1 := by
    have h := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) Finset.univ
      (f := fun i => (latticeNbhd (x i) δ).indicator F) fun i _ => (hnearI i).1
    convert h using 1
    funext y
    rw [Finset.sum_apply]
  calc ∫ y in (0 : ℝ)..1, F y
      = ∫ y in (0 : ℝ)..1, (∑ i, (latticeNbhd (x i) δ).indicator F y +
          (farSet x δ).indicator F y) := by
        congr 1
        funext y
        rw [sum_indicator_add_indicator_farSet hsep]
    _ = (∑ i, ∫ y in (0 : ℝ)..1, (latticeNbhd (x i) δ).indicator F y) +
          ∫ y in (0 : ℝ)..1, (farSet x δ).indicator F y := by
        rw [intervalIntegral.integral_add hsumI hfarI,
          intervalIntegral.integral_finsetSum fun i _ => (hnearI i).1]
    _ = _ := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => (hnearI i).2

/-- The part of `F` far from the singular points has integral at most `B` in absolute value. -/
theorem abs_integral_indicator_farSet_le {N : ℕ} {x : Fin N → ℝ} {δ : ℝ} {F : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hfar : ∀ y ∈ farSet x δ, |F y| ≤ B) :
    |∫ y in (0 : ℝ)..1, (farSet x δ).indicator F y| ≤ B := by
  have hB' : ∀ y ∈ uIoc (0 : ℝ) 1, ‖(farSet x δ).indicator F y‖ ≤ B := fun y _ => by
    by_cases hy : y ∈ farSet x δ
    · rw [indicator_of_mem hy, Real.norm_eq_abs]
      exact hfar y hy
    · rw [indicator_of_notMem hy, norm_zero]
      exact hB
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hB'
  rwa [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h

/-! ### Bounds for the increments of a cube-root profile -/

/-- The uniform bounds of a cube-root profile for fixed constants `δ` and `C`: the content of the
field `CubeRootProfile.bounds`. -/
structure CubeRootBounds {N : ℕ} (u : ℝ → ℝ) (x : Fin N → ℝ) (δ C : ℝ) : Prop where
  pos : 0 < δ
  nonneg : 0 ≤ C
  sep : ∀ i j (k : ℤ), (i ≠ j ∨ k ≠ 0) → 4 * δ < |x i + k - x j|
  deriv_le : ∀ i r, 0 < |r| → |r| ≤ 2 * δ → |deriv u (x i + r)| ≤ C * |r| ^ (-(2 / 3) : ℝ)
  holder : ∀ i y y', |y - x i| ≤ 2 * δ → |y' - x i| ≤ 2 * δ →
    |u y - u y'| ≤ 6 * C * |y - y'| ^ (1 / 3 : ℝ)
  deriv_le_far : ∀ y, (∀ i (k : ℤ), δ / 2 ≤ |y - (x i + k)|) → |deriv u y| ≤ C

theorem CubeRootProfile.exists_bounds {N : ℕ} {u : ℝ → ℝ} {x a : Fin N → ℝ}
    (hu : CubeRootProfile u x a) : ∃ δ C, CubeRootBounds u x δ C := by
  obtain ⟨δ, C, h1, h2, h3, h4, h5, h6⟩ := hu.bounds
  exact ⟨δ, C, h1, h2, h3, h4, h5, h6⟩

/-- If `0 < a ≤ 3 b`, then `b^(-2/3) ≤ 3 a^(-2/3)`. -/
theorem rpow_neg_two_thirds_le_three_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ 3 * b) :
    b ^ (-(2 / 3) : ℝ) ≤ 3 * a ^ (-(2 / 3) : ℝ) := by
  have hb : 0 < b := by linarith
  have h1 : (3 * b) ^ (-(2 / 3) : ℝ) ≤ a ^ (-(2 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)
  rw [Real.mul_rpow (by norm_num) hb.le] at h1
  have h3 : (3 : ℝ)⁻¹ ≤ (3 : ℝ) ^ (-(2 / 3) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hbpos : 0 ≤ b ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hb.le _
  calc b ^ (-(2 / 3) : ℝ) = 3 * ((3 : ℝ)⁻¹ * b ^ (-(2 / 3) : ℝ)) := by ring
    _ ≤ 3 * ((3 : ℝ) ^ (-(2 / 3) : ℝ) * b ^ (-(2 / 3) : ℝ)) := by gcongr
    _ ≤ 3 * a ^ (-(2 / 3) : ℝ) := by gcongr

/-- `ℓ^(1/3) = ℓ · ℓ^(-2/3)` for `ℓ > 0`. -/
theorem rpow_one_third_eq_mul {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ℓ ^ (1 / 3 : ℝ) = ℓ * ℓ ^ (-(2 / 3) : ℝ) := by
  rw [show (1 / 3 : ℝ) = 1 + (-(2 / 3)) by norm_num, Real.rpow_add hℓ, Real.rpow_one]

namespace CubeRootBounds

variable {N : ℕ} {u : ℝ → ℝ} {x a : Fin N → ℝ} {δ C : ℝ}

theorem delta_le_quarter (hb : CubeRootBounds u x δ C) (i : Fin N) : δ < 1 / 4 := by
  have h := hb.sep i i 1 (Or.inr one_ne_zero)
  rw [Int.cast_one, add_sub_cancel_left, abs_one] at h
  linarith

/-- Away from the singular points, `|δ_ℓ u| ≤ C ℓ` (`eq:outer` in the manuscript). -/
theorem abs_increment_le_of_mem_farSet (hu : CubeRootProfile u x a)
    (hb : CubeRootBounds u x δ C) {y ℓ : ℝ} (hy : y ∈ farSet x δ) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ δ / 2) : |u (y + ℓ) - u y| ≤ C * ℓ := by
  rw [← hu.integral_deriv y (y + ℓ)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := y + ℓ) (C := C)
    (f := deriv u) fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      rw [Real.norm_eq_abs]
      refine hb.deriv_le_far t fun i k => ?_
      have h1 := (mem_farSet.mp hy) i k
      have h2 : |y - (x i + k)| ≤ |t - (x i + k)| + |t - y| := by
        calc |y - (x i + k)| = |(t - (x i + k)) - (t - y)| := by congr 1; ring
          _ ≤ |t - (x i + k)| + |t - y| := abs_sub _ _
      have h3 : |t - y| ≤ ℓ := by
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      linarith
  rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hℓ0] at h

/-- The Hölder bound near a singular point: `|δ_ℓ u (xᵢ + r)| ≤ 6 C ℓ^(1/3)`. -/
theorem abs_increment_le_holder (hb : CubeRootBounds u x δ C) (i : Fin N) {r ℓ : ℝ}
    (hr : |r| ≤ δ) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ δ) :
    |u (x i + r + ℓ) - u (x i + r)| ≤ 6 * C * ℓ ^ (1 / 3 : ℝ) := by
  have h := hb.holder i (x i + r + ℓ) (x i + r) ?_ ?_
  · rwa [show x i + r + ℓ - (x i + r) = ℓ by ring, abs_of_nonneg hℓ0] at h
  · rw [show x i + r + ℓ - x i = r + ℓ by ring]
    calc |r + ℓ| ≤ |r| + |ℓ| := abs_add_le _ _
      _ ≤ 2 * δ := by rw [abs_of_nonneg hℓ0]; linarith
  · rw [show x i + r - x i = r by ring]
    linarith [hb.pos]

/-- The derivative bound near a singular point: if `2 ℓ ≤ |r| ≤ δ`, then
`|δ_ℓ u (xᵢ + r)| ≤ ℓ C (|r|/2)^(-2/3)`. -/
theorem abs_increment_le_of_two_mul_le (hu : CubeRootProfile u x a)
    (hb : CubeRootBounds u x δ C) (i : Fin N) {r ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (h2ℓ : 2 * ℓ ≤ |r|)
    (hr : |r| ≤ δ) :
    |u (x i + r + ℓ) - u (x i + r)| ≤ ℓ * (C * (|r| / 2) ^ (-(2 / 3) : ℝ)) := by
  rw [← hu.integral_deriv (x i + r) (x i + r + ℓ)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x i + r)
    (b := x i + r + ℓ) (C := C * (|r| / 2) ^ (-(2 / 3) : ℝ)) (f := deriv u) fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      rw [Real.norm_eq_abs]
      have hℓpos : 0 < ℓ := by linarith [ht.1, ht.2]
      have hr0 : 0 < |r| / 2 := by linarith
      have ht' : t = x i + (t - x i) := by ring
      have hs1 : |r| / 2 ≤ |t - x i| := by
        have h1 : |r| ≤ |t - x i| + |t - x i - r| := by
          calc |r| = |(t - x i) - (t - x i - r)| := by congr 1; ring
            _ ≤ |t - x i| + |t - x i - r| := abs_sub _ _
        have h2 : |t - x i - r| ≤ ℓ := by
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2]
        linarith
      have hs2 : |t - x i| ≤ 2 * δ := by
        have h1 : |t - x i| ≤ |r| + |t - x i - r| := by
          calc |t - x i| = |r + (t - x i - r)| := by congr 1; ring
            _ ≤ |r| + |t - x i - r| := abs_add_le _ _
        have h2 : |t - x i - r| ≤ ℓ := by
          rw [abs_le]
          constructor <;> linarith [ht.1, ht.2]
        linarith
      rw [ht']
      calc |deriv u (x i + (t - x i))| ≤ C * |t - x i| ^ (-(2 / 3) : ℝ) :=
            hb.deriv_le i (t - x i) (by linarith) hs2
        _ ≤ C * (|r| / 2) ^ (-(2 / 3) : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr0 hs1 (by norm_num))
              hb.nonneg
  rwa [Real.norm_eq_abs, show x i + r + ℓ - (x i + r) = ℓ by ring, abs_of_nonneg hℓ0,
    mul_comm] at h

/-- **The master bound near a singular point**: for `0 < ℓ ≤ δ/2` and `|r| ≤ δ`,
`|δ_ℓ u (xᵢ + r)| ≤ 20 C ℓ (ℓ + |r|)^(-2/3)`. -/
theorem abs_increment_le (hu : CubeRootProfile u x a) (hb : CubeRootBounds u x δ C)
    (i : Fin N) {r ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ δ / 2) (hr : |r| ≤ δ) :
    |u (x i + r + ℓ) - u (x i + r)| ≤ 20 * C * ℓ * (ℓ + |r|) ^ (-(2 / 3) : ℝ) := by
  have hδ := hb.pos
  have hC := hb.nonneg
  have hpos : 0 < ℓ + |r| := by positivity
  have hw : 0 ≤ (ℓ + |r|) ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg hpos.le _
  rcases lt_or_ge |r| (2 * ℓ) with h | h
  · have h1 := hb.abs_increment_le_holder i hr hℓ0.le (by linarith)
    have h2 : ℓ ^ (-(2 / 3) : ℝ) ≤ 3 * (ℓ + |r|) ^ (-(2 / 3) : ℝ) :=
      rpow_neg_two_thirds_le_three_mul hpos (by linarith)
    rw [rpow_one_third_eq_mul hℓ0] at h1
    calc _ ≤ 6 * C * (ℓ * ℓ ^ (-(2 / 3) : ℝ)) := h1
      _ ≤ 6 * C * (ℓ * (3 * (ℓ + |r|) ^ (-(2 / 3) : ℝ))) := by gcongr
      _ = 18 * C * ℓ * (ℓ + |r|) ^ (-(2 / 3) : ℝ) := by ring
      _ ≤ 20 * C * ℓ * (ℓ + |r|) ^ (-(2 / 3) : ℝ) := by
        have : 0 ≤ C * ℓ * (ℓ + |r|) ^ (-(2 / 3) : ℝ) := by positivity
        nlinarith
  · have h1 := abs_increment_le_of_two_mul_le hu hb i hℓ0.le h hr
    have h2 : (|r| / 2) ^ (-(2 / 3) : ℝ) ≤ 3 * (ℓ + |r|) ^ (-(2 / 3) : ℝ) :=
      rpow_neg_two_thirds_le_three_mul hpos (by linarith)
    calc _ ≤ ℓ * (C * (|r| / 2) ^ (-(2 / 3) : ℝ)) := h1
      _ ≤ ℓ * (C * (3 * (ℓ + |r|) ^ (-(2 / 3) : ℝ))) := by gcongr
      _ = 3 * C * ℓ * (ℓ + |r|) ^ (-(2 / 3) : ℝ) := by ring
      _ ≤ 20 * C * ℓ * (ℓ + |r|) ^ (-(2 / 3) : ℝ) := by
        have : 0 ≤ C * ℓ * (ℓ + |r|) ^ (-(2 / 3) : ℝ) := by positivity
        nlinarith

/-- The rescaled increment near a singular point is bounded by an integrable weight:
`|δ_ℓ u (xᵢ + ℓ X)| / ℓ^(1/3) ≤ 20 C (1 + |X|)^(-2/3)` for `ℓ |X| ≤ δ`. -/
theorem abs_rescaled_increment_le (hu : CubeRootProfile u x a) (hb : CubeRootBounds u x δ C)
    (i : Fin N) {ℓ X : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ δ / 2) (hX : ℓ * |X| ≤ δ) :
    |(u (x i + ℓ * X + ℓ) - u (x i + ℓ * X)) / ℓ ^ (1 / 3 : ℝ)| ≤
      20 * C * (1 + |X|) ^ (-(2 / 3) : ℝ) := by
  have hX' : |ℓ * X| ≤ δ := by rwa [abs_mul, abs_of_pos hℓ0]
  have h := hb.abs_increment_le hu i hℓ0 hℓ hX'
  have hℓ3 : 0 < ℓ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  rw [abs_div, abs_of_pos hℓ3, div_le_iff₀ hℓ3]
  have e : ℓ + |ℓ * X| = ℓ * (1 + |X|) := by rw [abs_mul, abs_of_pos hℓ0]; ring
  rw [e, Real.mul_rpow hℓ0.le (by positivity)] at h
  calc _ ≤ 20 * C * ℓ * (ℓ ^ (-(2 / 3) : ℝ) * (1 + |X|) ^ (-(2 / 3) : ℝ)) := h
    _ = 20 * C * (1 + |X|) ^ (-(2 / 3) : ℝ) * (ℓ * ℓ ^ (-(2 / 3) : ℝ)) := by ring
    _ = 20 * C * (1 + |X|) ^ (-(2 / 3) : ℝ) * ℓ ^ (1 / 3 : ℝ) := by
        rw [rpow_one_third_eq_mul hℓ0]

/-- The difference quotient near a singular point:
`|δ_ℓ u (xᵢ + r) / ℓ| ≤ 20 C (ℓ + |r|)^(-2/3)`. -/
theorem abs_increment_div_le (hu : CubeRootProfile u x a) (hb : CubeRootBounds u x δ C)
    (i : Fin N) {r ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ δ / 2) (hr : |r| ≤ δ) :
    |(u (x i + r + ℓ) - u (x i + r)) / ℓ| ≤ 20 * C * (ℓ + |r|) ^ (-(2 / 3) : ℝ) := by
  rw [abs_div, abs_of_pos hℓ0, div_le_iff₀ hℓ0]
  have h := hb.abs_increment_le hu i hℓ0 hℓ hr
  linarith

end CubeRootBounds

/-! ### Pointwise limits at small separations -/

namespace CubeRootProfile

variable {N : ℕ} {u : ℝ → ℝ} {x a : Fin N → ℝ}

/-- The derivative of a `1`-periodic profile is `1`-periodic. -/
theorem deriv_periodic (hu : CubeRootProfile u x a) : Function.Periodic (deriv u) 1 := fun y => by
  have h := deriv_comp_add_const u 1 y
  have e : (fun z => u (z + 1)) = u := funext hu.periodic
  rw [e] at h
  exact h.symm

/-- The profile is measurable. -/
theorem measurable (hu : CubeRootProfile u x a) : Measurable u := hu.continuous.measurable

/-- The cube-root law along rays: `(u (xᵢ + ℓ X) - u xᵢ) / ℓ^(1/3) → -aᵢ cbrt X`. -/
theorem tendsto_increment_rescaled (hu : CubeRootProfile u x a) (i : Fin N) (X : ℝ) :
    Tendsto (fun ℓ => (u (x i + ℓ * X) - u (x i)) / ℓ ^ (1 / 3 : ℝ)) (𝓝[>] 0)
      (𝓝 (-a i * cbrt X)) := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp only [mul_zero, add_zero, sub_self, zero_div, cbrt_zero]
    exact tendsto_const_nhds
  have hmap : Tendsto (fun ℓ : ℝ => ℓ * X) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun ℓ : ℝ => ℓ * X) (𝓝 0) (𝓝 (0 * X)) := tendsto_id.mul_const X
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
      exact mul_ne_zero (ne_of_gt hℓ) hX
  have h1 := ((hu.tendsto_increment i).comp hmap).mul_const (-a i * cbrt X)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have hℓ' : (0 : ℝ) < ℓ := hℓ
  have hc : cbrt X ≠ 0 := cbrt_ne_zero hX
  have ha : a i ≠ 0 := (hu.a_pos i).ne'
  have hl : ℓ ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hℓ' _).ne'
  simp only [Function.comp, cbrt_mul_of_nonneg hℓ'.le]
  field_simp

/-- The rescaled increment near a singular point converges:
`(u (xᵢ + ℓ X + ℓ) - u (xᵢ + ℓ X)) / ℓ^(1/3) → -aᵢ (cbrt (X + 1) - cbrt X)`. -/
theorem tendsto_rescaled_increment (hu : CubeRootProfile u x a) (i : Fin N) (X : ℝ) :
    Tendsto (fun ℓ => (u (x i + ℓ * X + ℓ) - u (x i + ℓ * X)) / ℓ ^ (1 / 3 : ℝ)) (𝓝[>] 0)
      (𝓝 (-a i * (cbrt (X + 1) - cbrt X))) := by
  have h := (hu.tendsto_increment_rescaled i (X + 1)).sub (hu.tendsto_increment_rescaled i X)
  rw [show -a i * cbrt (X + 1) - -a i * cbrt X = -a i * (cbrt (X + 1) - cbrt X) by ring] at h
  refine h.congr fun ℓ => ?_
  rw [show x i + ℓ * X + ℓ = x i + ℓ * (X + 1) by ring]
  ring

/-- At a point that is not singular, the difference quotients converge to the derivative. -/
theorem tendsto_slope (hu : CubeRootProfile u x a) {y : ℝ} (hy : ∀ i (k : ℤ), y ≠ x i + k) :
    Tendsto (fun ℓ => (u (y + ℓ) - u y) / ℓ) (𝓝[>] 0) (𝓝 (deriv u y)) := by
  refine (hu.differentiableAt y hy).hasDerivAt.tendsto_slope_zero_right.congr fun ℓ => ?_
  rw [smul_eq_mul, inv_mul_eq_div]

/-- The law `u' ∼ -(aᵢ/3) |r|^(-2/3)` seen from a moving base point: if `ρ ℓ → 0⁺` and
`ℓ / ρ ℓ → 0`, then `ρ^(2/3) u' (xᵢ + ς ρ + ℓ σ) → -aᵢ/3` for `|ς| = 1`. -/
theorem tendsto_rpow_mul_deriv (hu : CubeRootProfile u x a) (i : Fin N) {ρ : ℝ → ℝ}
    (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0)) (hρpos : ∀ᶠ ℓ in 𝓝[>] 0, 0 < ρ ℓ)
    (hratio : Tendsto (fun ℓ => ℓ / ρ ℓ) (𝓝[>] 0) (𝓝 0)) {ς : ℝ} (hς : |ς| = 1) (σ : ℝ) :
    Tendsto (fun ℓ => ρ ℓ ^ (2 / 3 : ℝ) * deriv u (x i + ς * ρ ℓ + ℓ * σ)) (𝓝[>] 0)
      (𝓝 (-(a i / 3))) := by
  have hς0 : ς ≠ 0 := by
    intro h
    rw [h, abs_zero] at hς
    norm_num at hς
  have hw : Tendsto (fun ℓ => ς + σ * (ℓ / ρ ℓ)) (𝓝[>] 0) (𝓝 ς) := by
    simpa using tendsto_const_nhds.add (hratio.const_mul σ)
  have hteq : ∀ᶠ ℓ in 𝓝[>] 0, ς * ρ ℓ + ℓ * σ = ρ ℓ * (ς + σ * (ℓ / ρ ℓ)) := by
    filter_upwards [hρpos] with ℓ hℓ
    field_simp
  have ht0 : Tendsto (fun ℓ => ς * ρ ℓ + ℓ * σ) (𝓝[>] 0) (𝓝 0) := by
    have h := hρ.mul hw
    rw [zero_mul] at h
    exact h.congr' (hteq.mono fun ℓ h => h.symm)
  have htne : ∀ᶠ ℓ in 𝓝[>] 0, ς * ρ ℓ + ℓ * σ ≠ 0 := by
    filter_upwards [hteq, hρpos, hw.eventually_ne hς0] with ℓ h1 h2 h3
    rw [h1]
    exact mul_ne_zero h2.ne' h3
  have ht : Tendsto (fun ℓ => ς * ρ ℓ + ℓ * σ) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, htne⟩
  have h1 := (hu.tendsto_deriv i).comp ht
  have hW := hw.abs.rpow_const (p := (-(2 / 3) : ℝ)) (Or.inl (by rw [hς]; exact one_ne_zero))
  rw [hς, Real.one_rpow] at hW
  have h2 := (h1.mul_const (-(a i / 3))).mul hW
  rw [one_mul, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [hteq, hρpos, hw.eventually_ne hς0] with ℓ h1 h2 h3
  simp only [Function.comp]
  have hw0 : 0 < |ς + σ * (ℓ / ρ ℓ)| := abs_pos.mpr h3
  have ha : a i ≠ 0 := (hu.a_pos i).ne'
  have hR : 0 < ρ ℓ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos h2 _
  have hWp : 0 < |ς + σ * (ℓ / ρ ℓ)| ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hw0 _
  rw [add_assoc (x i) (ς * ρ ℓ) (ℓ * σ), h1, abs_mul, abs_of_pos h2,
    Real.mul_rpow h2.le hw0.le, Real.rpow_neg h2.le]
  generalize deriv u (x i + ρ ℓ * (ς + σ * (ℓ / ρ ℓ))) = D
  generalize |ς + σ * (ℓ / ρ ℓ)| ^ (-(2 / 3) : ℝ) = W at hWp ⊢
  generalize ρ ℓ ^ (2 / 3 : ℝ) = R at hR ⊢
  field_simp

end CubeRootProfile

/-! ### Orders above `3/2` -/

namespace CubeRootProfile

variable {N : ℕ} {u : ℝ → ℝ} {x a : Fin N → ℝ}

/-- The substitution `y = x₀ + ℓ X` near a singular point, for a function `Ψ` that is positively
homogeneous of degree `p`. -/
theorem integral_near_eq {Ψ : ℝ → ℝ} {p : ℝ} (hΨh : ∀ c t, 0 ≤ c → Ψ (c * t) = c ^ p * Ψ t)
    (x₀ δ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ y in (x₀ - δ)..(x₀ + δ), Ψ (u (y + ℓ) - u y) =
      ℓ ^ (1 + p / 3) * ∫ X in (-δ / ℓ)..(δ / ℓ),
        Ψ ((u (x₀ + ℓ * X + ℓ) - u (x₀ + ℓ * X)) / ℓ ^ (1 / 3 : ℝ)) := by
  have hℓ3 : 0 < ℓ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hℓ _
  have h1 : ∫ y in (x₀ - δ)..(x₀ + δ), Ψ (u (y + ℓ) - u y) =
      ∫ r in (-δ)..δ, Ψ (u (x₀ + r + ℓ) - u (x₀ + r)) := by
    rw [intervalIntegral.integral_comp_add_left (fun y => Ψ (u (y + ℓ) - u y)) x₀,
      sub_eq_add_neg]
  have h2 : ∫ r in (-δ)..δ, Ψ (u (x₀ + r + ℓ) - u (x₀ + r)) =
      ℓ * ∫ X in (-δ / ℓ)..(δ / ℓ), Ψ (u (x₀ + ℓ * X + ℓ) - u (x₀ + ℓ * X)) := by
    rw [intervalIntegral.integral_comp_mul_left (fun r => Ψ (u (x₀ + r + ℓ) - u (x₀ + r)))
      hℓ.ne', smul_eq_mul, show ℓ * (-δ / ℓ) = -δ by field_simp,
      show ℓ * (δ / ℓ) = δ by field_simp, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]
  have h3 : ∀ X, Ψ (u (x₀ + ℓ * X + ℓ) - u (x₀ + ℓ * X)) =
      ℓ ^ (p / 3) * Ψ ((u (x₀ + ℓ * X + ℓ) - u (x₀ + ℓ * X)) / ℓ ^ (1 / 3 : ℝ)) := fun X => by
    have h := hΨh (ℓ ^ (1 / 3 : ℝ)) ((u (x₀ + ℓ * X + ℓ) - u (x₀ + ℓ * X)) / ℓ ^ (1 / 3 : ℝ))
      hℓ3.le
    rw [mul_div_cancel₀ _ hℓ3.ne', ← Real.rpow_mul hℓ.le,
      show (1 / 3 : ℝ) * p = p / 3 by ring] at h
    exact h
  have h4 : ∫ X in (-δ / ℓ)..(δ / ℓ), Ψ (u (x₀ + ℓ * X + ℓ) - u (x₀ + ℓ * X)) =
      ∫ X in (-δ / ℓ)..(δ / ℓ),
        ℓ ^ (p / 3) * Ψ ((u (x₀ + ℓ * X + ℓ) - u (x₀ + ℓ * X)) / ℓ ^ (1 / 3 : ℝ)) :=
    intervalIntegral.integral_congr fun X _ => h3 X
  rw [h1, h2, h4, intervalIntegral.integral_const_mul, ← mul_assoc, Real.rpow_add hℓ,
    Real.rpow_one]

/-- Dominated convergence for the rescaled increments near a singular point. -/
theorem tendsto_integral_rescaled (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) (i : Fin N) {p : ℝ} (hp : 3 / 2 < p) {Ψ : ℝ → ℝ}
    (hΨc : Continuous Ψ) (hΨb : ∀ t, |Ψ t| ≤ |t| ^ p) :
    Tendsto (fun ℓ => ∫ X in (-δ / ℓ)..(δ / ℓ),
        Ψ ((u (x i + ℓ * X + ℓ) - u (x i + ℓ * X)) / ℓ ^ (1 / 3 : ℝ))) (𝓝[>] 0)
      (𝓝 (∫ X, Ψ (-a i * (cbrt (X + 1) - cbrt X)))) := by
  have hδ := hb.pos
  have hC := hb.nonneg
  have hp0 : 0 ≤ p := by linarith
  have huc := hu.continuous
  have hcont : ∀ ℓ, Continuous fun X =>
      Ψ ((u (x i + ℓ * X + ℓ) - u (x i + ℓ * X)) / ℓ ^ (1 / 3 : ℝ)) := fun ℓ => by
    fun_prop
  have hEq : (fun ℓ => ∫ X, (Ioc (-δ / ℓ) (δ / ℓ)).indicator (fun X =>
        Ψ ((u (x i + ℓ * X + ℓ) - u (x i + ℓ * X)) / ℓ ^ (1 / 3 : ℝ))) X) =ᶠ[𝓝[>] 0]
      fun ℓ => ∫ X in (-δ / ℓ)..(δ / ℓ),
        Ψ ((u (x i + ℓ * X + ℓ) - u (x i + ℓ * X)) / ℓ ^ (1 / 3 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    have hℓ' : (0 : ℝ) < ℓ := hℓ
    have hdl : 0 < δ / ℓ := div_pos hδ hℓ'
    rw [intervalIntegral.integral_of_le (by rw [neg_div]; linarith),
      integral_indicator measurableSet_Ioc]
  refine Tendsto.congr' hEq ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun X => (20 * C) ^ p * (1 + |X|) ^ (-(2 * p / 3))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun ℓ =>
      ((hcont ℓ).measurable.indicator measurableSet_Ioc).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with ℓ hℓ
    refine ae_of_all _ fun X => ?_
    by_cases hX : X ∈ Ioc (-δ / ℓ) (δ / ℓ)
    · rw [indicator_of_mem hX, Real.norm_eq_abs]
      have hXl : ℓ * |X| ≤ δ := by
        have h1 : |X| ≤ δ / ℓ := by
          rw [neg_div] at hX
          exact abs_le.mpr ⟨hX.1.le, hX.2⟩
        rwa [le_div_iff₀ hℓ.1, mul_comm] at h1
      have hgX := hb.abs_rescaled_increment_le hu i hℓ.1 hℓ.2.le hXl
      calc |Ψ ((u (x i + ℓ * X + ℓ) - u (x i + ℓ * X)) / ℓ ^ (1 / 3 : ℝ))|
          ≤ |(u (x i + ℓ * X + ℓ) - u (x i + ℓ * X)) / ℓ ^ (1 / 3 : ℝ)| ^ p := hΨb _
        _ ≤ (20 * C * (1 + |X|) ^ (-(2 / 3) : ℝ)) ^ p :=
            Real.rpow_le_rpow (abs_nonneg _) hgX hp0
        _ = (20 * C) ^ p * (1 + |X|) ^ (-(2 * p / 3)) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
            congr 2
            ring
    · rw [indicator_of_notMem hX, norm_zero]
      positivity
  · exact (integrable_one_add_abs_rpow_neg (s := 2 * p / 3) (by linarith)).const_mul _
  · refine ae_of_all _ fun X => ?_
    have hev : (fun ℓ => Ψ ((u (x i + ℓ * X + ℓ) - u (x i + ℓ * X)) / ℓ ^ (1 / 3 : ℝ))) =ᶠ[𝓝[>] 0]
        fun ℓ => (Ioc (-δ / ℓ) (δ / ℓ)).indicator (fun X =>
          Ψ ((u (x i + ℓ * X + ℓ) - u (x i + ℓ * X)) / ℓ ^ (1 / 3 : ℝ))) X := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / (|X| + 1) by positivity)] with ℓ hℓ
      have h1 : ℓ * (|X| + 1) < δ := (lt_div_iff₀ (by positivity)).mp hℓ.2
      have h2 : |X| < δ / ℓ := by
        rw [lt_div_iff₀ hℓ.1]
        nlinarith [abs_nonneg X]
      have hmem : X ∈ Ioc (-δ / ℓ) (δ / ℓ) := by
        rw [neg_div]
        exact ⟨by linarith [neg_abs_le X], by linarith [le_abs_self X]⟩
      rw [indicator_of_mem hmem]
    exact Tendsto.congr' hev ((hΨc.tendsto _).comp (hu.tendsto_rescaled_increment i X))

/-- The part far from the singular points is at most `(C ℓ)^p`. -/
theorem abs_integral_far_le (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) {p : ℝ} (hp0 : 0 ≤ p) {Ψ : ℝ → ℝ}
    (hΨb : ∀ t, |Ψ t| ≤ |t| ^ p) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ δ / 2) :
    |∫ y in (0 : ℝ)..1, (farSet x δ).indicator (fun y => Ψ (u (y + ℓ) - u y)) y| ≤
      (C * ℓ) ^ p :=
  abs_integral_indicator_farSet_le (Real.rpow_nonneg (mul_nonneg hb.nonneg hℓ0) _) fun _ hy =>
    (hΨb _).trans (Real.rpow_le_rpow (abs_nonneg _)
      (hb.abs_increment_le_of_mem_farSet hu hy hℓ0 hℓ) hp0)

theorem continuous_comp_increment (hu : CubeRootProfile u x a) {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (ℓ : ℝ) : Continuous fun y => Ψ (u (y + ℓ) - u y) :=
  hΨc.comp ((hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous)

theorem periodic_comp_increment (hu : CubeRootProfile u x a) (Ψ : ℝ → ℝ) (ℓ : ℝ) :
    Function.Periodic (fun y => Ψ (u (y + ℓ) - u y)) 1 := fun y => by
  simp only
  rw [show y + 1 + ℓ = (y + ℓ) + 1 by ring, hu.periodic, hu.periodic]

/-- The splitting of a period, applied to `Ψ (δ_ℓ u)`. -/
theorem integral_comp_increment_eq (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) {p : ℝ} (hp0 : 0 ≤ p) {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ)
    (hΨb : ∀ t, |Ψ t| ≤ |t| ^ p) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ δ / 2) :
    ∫ y in (0 : ℝ)..1, Ψ (u (y + ℓ) - u y) =
      (∑ i, ∫ y in (x i - δ)..(x i + δ), Ψ (u (y + ℓ) - u y)) +
        ∫ y in (0 : ℝ)..1, (farSet x δ).indicator (fun y => Ψ (u (y + ℓ) - u y)) y := by
  have hcont := hu.continuous_comp_increment hΨc ℓ
  exact integral_eq_sum_add_farSet hb.pos hb.sep (hu.periodic_comp_increment Ψ ℓ)
    hcont.aestronglyMeasurable (fun i => hcont.intervalIntegrable _ _) (B := (C * ℓ) ^ p)
    fun y hy => (hΨb _).trans (Real.rpow_le_rpow (abs_nonneg _)
      (hb.abs_increment_le_of_mem_farSet hu hy hℓ0 hℓ) hp0)

/-- **Orders above `3/2`, general form.**  For a continuous function `Ψ` that is positively
homogeneous of degree `p > 3/2` and satisfies `|Ψ t| ≤ |t|^p`,
`ℓ^(-1-p/3) ∫₀¹ Ψ (δ_ℓ u) → ∑ᵢ ∫_ℝ Ψ (-aᵢ (cbrt (X + 1) - cbrt X)) dX`. -/
theorem tendsto_integral_comp_increment (hu : CubeRootProfile u x a) {p : ℝ} (hp : 3 / 2 < p)
    {Ψ : ℝ → ℝ} (hΨc : Continuous Ψ) (hΨh : ∀ c t, 0 ≤ c → Ψ (c * t) = c ^ p * Ψ t)
    (hΨb : ∀ t, |Ψ t| ≤ |t| ^ p) :
    Tendsto (fun ℓ => (∫ y in (0 : ℝ)..1, Ψ (u (y + ℓ) - u y)) / ℓ ^ (1 + p / 3)) (𝓝[>] 0)
      (𝓝 (∑ i, ∫ X, Ψ (-a i * (cbrt (X + 1) - cbrt X)))) := by
  obtain ⟨δ, C, hb⟩ := hu.exists_bounds
  have hδ := hb.pos
  have hC := hb.nonneg
  have hp0 : 0 ≤ p := by linarith
  have hRlim : Tendsto (fun ℓ => (∫ y in (0 : ℝ)..1,
      (farSet x δ).indicator (fun y => Ψ (u (y + ℓ) - u y)) y) / ℓ ^ (1 + p / 3)) (𝓝[>] 0)
      (𝓝 0) := by
    have hs : 0 < 2 * p / 3 - 1 := by linarith
    have hpow : Tendsto (fun ℓ : ℝ => C ^ p * ℓ ^ (2 * p / 3 - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hs.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rw [Real.zero_rpow hs.ne'] at h
      simpa using h.const_mul (C ^ p)
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with ℓ hℓ
    have h1 := hu.abs_integral_far_le hb hp0 hΨb hℓ.1.le hℓ.2.le
    have hpos : 0 < ℓ ^ (1 + p / 3) := Real.rpow_pos_of_pos hℓ.1 _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    refine h1.trans (le_of_eq ?_)
    rw [Real.mul_rpow hC hℓ.1.le, mul_assoc, ← Real.rpow_add hℓ.1]
    congr 2
    ring
  have hnear : ∀ i, Tendsto (fun ℓ =>
      (∫ y in (x i - δ)..(x i + δ), Ψ (u (y + ℓ) - u y)) / ℓ ^ (1 + p / 3)) (𝓝[>] 0)
      (𝓝 (∫ X, Ψ (-a i * (cbrt (X + 1) - cbrt X)))) := fun i => by
    refine (hu.tendsto_integral_rescaled hb i hp hΨc hΨb).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    have hℓ' : (0 : ℝ) < ℓ := hℓ
    rw [integral_near_eq hΨh (x i) δ hℓ',
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hℓ' _).ne']
  have hsum := (tendsto_finsetSum Finset.univ fun i _ => hnear i).add hRlim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with ℓ hℓ
  rw [hu.integral_comp_increment_eq hb hp0 hΨc hΨb hℓ.1.le hℓ.2.le, add_div, Finset.sum_div]

/-- **Theorem 7.2(iii).**  For `p > 3/2`, `S_p(ℓ) / ℓ^(1 + p/3) → I_p ∑ᵢ aᵢ^p` as `ℓ → 0⁺`. -/
theorem tendsto_structureFunction_div_rpow_of_lt (hu : CubeRootProfile u x a) {p : ℝ}
    (hp : 3 / 2 < p) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment u) p ℓ / ℓ ^ (1 + p / 3))
      (𝓝[>] 0) (𝓝 (cubeRootIntegral p * ∑ i, a i ^ p)) := by
  have hp0 : 0 ≤ p := by linarith
  have h := hu.tendsto_integral_comp_increment hp (Ψ := fun t => |t| ^ p)
    ((Real.continuous_rpow_const hp0).comp continuous_abs)
    (fun c t hc => by
      rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg t)])
    (fun t => by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)])
  have hlim : ∑ i, ∫ X, (fun t : ℝ => |t| ^ p) (-a i * (cbrt (X + 1) - cbrt X)) =
      cubeRootIntegral p * ∑ i, a i ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∀ X, (fun t : ℝ => |t| ^ p) (-a i * (cbrt (X + 1) - cbrt X)) =
        a i ^ p * |cbrt (X + 1) - cbrt X| ^ p := fun X => by
      simp only
      rw [abs_mul, abs_neg, abs_of_pos (hu.a_pos i),
        Real.mul_rpow (hu.a_pos i).le (abs_nonneg _)]
    simp_rw [e]
    rw [integral_const_mul, cubeRootIntegral, mul_comm]
  rw [hlim] at h
  refine h.congr fun ℓ => ?_
  rw [structureFunction_unit]

/-- **Theorem 7.2(iv).**  The signed third moment has order `ℓ²`:
`ℓ^(-2) ∫₀¹ (δ_ℓ u)³ → -I_3 ∑ᵢ aᵢ³`. -/
theorem tendsto_integral_increment_cube (hu : CubeRootProfile u x a) :
    Tendsto (fun ℓ => (∫ y in (0 : ℝ)..1, (u (y + ℓ) - u y) ^ 3) / ℓ ^ 2) (𝓝[>] 0)
      (𝓝 (-(cubeRootIntegral 3 * ∑ i, a i ^ 3))) := by
  have e3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have h := hu.tendsto_integral_comp_increment (p := 3) (by norm_num) (Ψ := fun t => t ^ 3)
    (continuous_pow 3)
    (fun c t hc => by
      rw [e3, Real.rpow_natCast, mul_pow])
    (fun t => by
      rw [abs_pow, e3, Real.rpow_natCast])
  have hlim : ∑ i, ∫ X, (fun t : ℝ => t ^ 3) (-a i * (cbrt (X + 1) - cbrt X)) =
      -(cubeRootIntegral 3 * ∑ i, a i ^ 3) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∀ X, (fun t : ℝ => t ^ 3) (-a i * (cbrt (X + 1) - cbrt X)) =
        -(a i ^ 3) * |cbrt (X + 1) - cbrt X| ^ (3 : ℝ) := fun X => by
      simp only
      rw [abs_of_pos (cbrt_gap_pos X), e3, Real.rpow_natCast]
      ring
    simp_rw [e]
    rw [integral_const_mul, cubeRootIntegral]
    ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  rw [show (1 + 3 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

end CubeRootProfile

/-! ### Orders below `3/2` -/

/-- `|r|^s` is integrable on bounded intervals for `s > -1`. -/
theorem intervalIntegrable_abs_rpow {s : ℝ} (hs : -1 < s) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => |r| ^ s) volume a b := by
  have hpos : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun r : ℝ => |r| ^ s) volume 0 c := by
    intro c hc
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mp
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hs)
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mpr
      (h.congr_fun (fun r hr => ?_) measurableSet_Ioc)
    simp only [abs_of_pos hr.1]
  have hall : ∀ c : ℝ, IntervalIntegrable (fun r : ℝ => |r| ^ s) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact hpos c hc
    · have h := hpos (-c) (by linarith)
      rw [IntervalIntegrable.iff_comp_neg] at h
      simpa only [abs_neg, neg_zero, neg_neg] using h
  exact (hall a).symm.trans (hall b)

/-- `|y - x₀|^s` is integrable on `[x₀ - δ, x₀ + δ]` for `s > -1`. -/
theorem intervalIntegrable_abs_sub_rpow {s : ℝ} (hs : -1 < s) (x₀ δ : ℝ) :
    IntervalIntegrable (fun y : ℝ => |y - x₀| ^ s) volume (x₀ - δ) (x₀ + δ) := by
  have h := (intervalIntegrable_abs_rpow hs (-δ) δ).comp_sub_right x₀
  rwa [show -δ + x₀ = x₀ - δ by ring, show δ + x₀ = x₀ + δ by ring] at h

namespace CubeRootProfile

variable {N : ℕ} {u : ℝ → ℝ} {x a : Fin N → ℝ}

/-- Points near a singular point, other than the singular point itself, are not singular. -/
theorem not_singular_of_near {δ C : ℝ} (hb : CubeRootBounds u x δ C) (i : Fin N) {y : ℝ}
    (hy : |y - x i| ≤ δ) (hyi : y ≠ x i) : ∀ j (k : ℤ), y ≠ x j + k := by
  intro j k hjk
  by_cases h : j = i ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Int.cast_zero, add_zero] at hjk
    exact hyi hjk
  · have h' : j ≠ i ∨ k ≠ 0 := by tauto
    have h2 := hb.sep j i k h'
    rw [← hjk] at h2
    linarith [hb.pos]

/-- Points far from the singular points are not singular. -/
theorem not_singular_of_mem_farSet {δ C : ℝ} (hb : CubeRootBounds u x δ C) {y : ℝ}
    (hy : y ∈ farSet x δ) : ∀ j (k : ℤ), y ≠ x j + k := by
  intro j k hjk
  have h := (mem_farSet.mp hy) j k
  rw [hjk, sub_self, abs_zero] at h
  linarith [hb.pos]

/-- The derivative bound in the form used for integrability: `|u' y|^p ≤ C^p |y - xᵢ|^(-2p/3)`. -/
theorem abs_deriv_rpow_le {δ C : ℝ} (hb : CubeRootBounds u x δ C) (i : Fin N) {p : ℝ}
    (hp0 : 0 ≤ p) {y : ℝ} (hy : |y - x i| ≤ δ) (hyi : y ≠ x i) :
    |deriv u y| ^ p ≤ C ^ p * |y - x i| ^ (-(2 * p / 3)) := by
  have hr : 0 < |y - x i| := abs_pos.mpr (sub_ne_zero.mpr hyi)
  have h := hb.deriv_le i (y - x i) hr (by linarith [hb.pos])
  rw [show x i + (y - x i) = y by ring] at h
  calc |deriv u y| ^ p ≤ (C * |y - x i| ^ (-(2 / 3) : ℝ)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h hp0
    _ = C ^ p * |y - x i| ^ (-(2 * p / 3)) := by
        rw [Real.mul_rpow hb.nonneg (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
        congr 2
        ring

/-- The difference quotients near a singular point are dominated by `(20 C)^p |y - xᵢ|^(-2p/3)`. -/
theorem abs_increment_div_rpow_le (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) (i : Fin N) {p : ℝ} (hp0 : 0 ≤ p) {y ℓ : ℝ} (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ δ / 2) (hy : |y - x i| ≤ δ) (hyi : y ≠ x i) :
    |(u (y + ℓ) - u y) / ℓ| ^ p ≤ (20 * C) ^ p * |y - x i| ^ (-(2 * p / 3)) := by
  have hr : 0 < |y - x i| := abs_pos.mpr (sub_ne_zero.mpr hyi)
  have h := hb.abs_increment_div_le hu i hℓ0 hℓ hy
  rw [show x i + (y - x i) = y by ring] at h
  have h2 : (ℓ + |y - x i|) ^ (-(2 / 3) : ℝ) ≤ |y - x i| ^ (-(2 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hr (by linarith) (by norm_num)
  have h3 : |(u (y + ℓ) - u y) / ℓ| ≤ 20 * C * |y - x i| ^ (-(2 / 3) : ℝ) :=
    h.trans (mul_le_mul_of_nonneg_left h2 (by linarith [hb.nonneg]))
  calc |(u (y + ℓ) - u y) / ℓ| ^ p ≤ (20 * C * |y - x i| ^ (-(2 / 3) : ℝ)) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h3 hp0
    _ = (20 * C) ^ p * |y - x i| ^ (-(2 * p / 3)) := by
        rw [Real.mul_rpow (by linarith [hb.nonneg]) (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul hr.le]
        congr 2
        ring

theorem ae_ne (x₀ : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x₀ :=
  compl_mem_ae_iff.mpr (measure_singleton x₀)

theorem abs_sub_le_of_mem_uIoc {x₀ δ y : ℝ} (hδ : 0 < δ) (hy : y ∈ uIoc (x₀ - δ) (x₀ + δ)) :
    |y - x₀| ≤ δ := by
  rw [uIoc_of_le (by linarith)] at hy
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2]

/-- The derivative to the power `p < 3/2` is integrable near each singular point. -/
theorem intervalIntegrable_abs_deriv_rpow {δ C : ℝ} (hb : CubeRootBounds u x δ C) (i : Fin N)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 3 / 2) :
    IntervalIntegrable (fun y => |deriv u y| ^ p) volume (x i - δ) (x i + δ) := by
  refine IntervalIntegrable.mono_fun'
    ((intervalIntegrable_abs_sub_rpow (s := -(2 * p / 3)) (by linarith) (x i) δ).const_mul
      (C ^ p))
    (((measurable_deriv u).abs.pow_const p).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae (ae_ne (x i))]
    with y hy hyi
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact abs_deriv_rpow_le hb i hp0 (abs_sub_le_of_mem_uIoc hb.pos hy) hyi

/-- Dominated convergence of the difference quotients near a singular point. -/
theorem tendsto_integral_near_div (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) (i : Fin N) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 3 / 2) :
    Tendsto (fun ℓ => ∫ y in (x i - δ)..(x i + δ), |(u (y + ℓ) - u y) / ℓ| ^ p) (𝓝[>] 0)
      (𝓝 (∫ y in (x i - δ)..(x i + δ), |deriv u y| ^ p)) := by
  have hδ := hb.pos
  have hcont : ∀ ℓ, Continuous fun y => |(u (y + ℓ) - u y) / ℓ| ^ p := fun ℓ =>
    hu.continuous_comp_increment ((Real.continuous_rpow_const hp0).comp
      (continuous_abs.comp (continuous_id.div_const ℓ))) ℓ
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun y => (20 * C) ^ p * |y - x i| ^ (-(2 * p / 3)))
    (Eventually.of_forall fun ℓ => (hcont ℓ).aestronglyMeasurable) ?_
    ((intervalIntegrable_abs_sub_rpow (s := -(2 * p / 3)) (by linarith) (x i) δ).const_mul _)
    ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with ℓ hℓ
    filter_upwards [ae_ne (x i)] with y hyi hy
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hu.abs_increment_div_rpow_le hb i hp0 hℓ.1 hℓ.2.le
      (abs_sub_le_of_mem_uIoc hδ hy) hyi
  · filter_upwards [ae_ne (x i)] with y hyi hy
    exact ((Real.continuous_rpow_const hp0).comp continuous_abs).continuousAt.tendsto.comp
      (hu.tendsto_slope (not_singular_of_near hb i (abs_sub_le_of_mem_uIoc hδ hy) hyi))

/-- Dominated convergence of the difference quotients far from the singular points. -/
theorem tendsto_integral_far_div (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) {p : ℝ} (hp0 : 0 ≤ p) :
    Tendsto (fun ℓ => ∫ y in (0 : ℝ)..1,
        (farSet x δ).indicator (fun y => |(u (y + ℓ) - u y) / ℓ| ^ p) y) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..1, (farSet x δ).indicator (fun y => |deriv u y| ^ p) y)) := by
  have hδ := hb.pos
  have hcont : ∀ ℓ, Continuous fun y => |(u (y + ℓ) - u y) / ℓ| ^ p := fun ℓ =>
    hu.continuous_comp_increment ((Real.continuous_rpow_const hp0).comp
      (continuous_abs.comp (continuous_id.div_const ℓ))) ℓ
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C ^ p)
    (Eventually.of_forall fun ℓ =>
      ((hcont ℓ).measurable.indicator (measurableSet_farSet x δ)).aestronglyMeasurable) ?_
    intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with ℓ hℓ
    refine ae_of_all _ fun y _ => ?_
    by_cases hy : y ∈ farSet x δ
    · rw [indicator_of_mem hy, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have h := hb.abs_increment_le_of_mem_farSet hu hy hℓ.1.le hℓ.2.le
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0
      rw [abs_div, abs_of_pos hℓ.1, div_le_iff₀ hℓ.1]
      exact h
    · rw [indicator_of_notMem hy, norm_zero]
      exact Real.rpow_nonneg hb.nonneg _
  · refine ae_of_all _ fun y _ => ?_
    by_cases hy : y ∈ farSet x δ
    · simp only [indicator_of_mem hy]
      exact ((Real.continuous_rpow_const hp0).comp continuous_abs).continuousAt.tendsto.comp
        (hu.tendsto_slope (not_singular_of_mem_farSet hb hy))
    · simp only [indicator_of_notMem hy]
      exact tendsto_const_nhds

/-- The splitting of a period, applied to `|u'|^p` for `p < 3/2`. -/
theorem integral_abs_deriv_rpow_eq (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 3 / 2) :
    ∫ y in (0 : ℝ)..1, |deriv u y| ^ p =
      (∑ i, ∫ y in (x i - δ)..(x i + δ), |deriv u y| ^ p) +
        ∫ y in (0 : ℝ)..1, (farSet x δ).indicator (fun y => |deriv u y| ^ p) y := by
  refine integral_eq_sum_add_farSet hb.pos hb.sep (fun y => by rw [hu.deriv_periodic y])
    (((measurable_deriv u).abs.pow_const p).aestronglyMeasurable)
    (fun i => intervalIntegrable_abs_deriv_rpow hb i hp0 hp) (B := C ^ p) fun y hy => ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  refine Real.rpow_le_rpow (abs_nonneg _) (hb.deriv_le_far y fun i k => ?_) hp0
  have h := (mem_farSet.mp hy) i k
  linarith [hb.pos]

/-- The splitting of a period, applied to `|δ_ℓ u / ℓ|^p`. -/
theorem integral_abs_increment_div_rpow_eq (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) {p : ℝ} (hp0 : 0 ≤ p) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ δ / 2) :
    ∫ y in (0 : ℝ)..1, |(u (y + ℓ) - u y) / ℓ| ^ p =
      (∑ i, ∫ y in (x i - δ)..(x i + δ), |(u (y + ℓ) - u y) / ℓ| ^ p) +
        ∫ y in (0 : ℝ)..1, (farSet x δ).indicator (fun y => |(u (y + ℓ) - u y) / ℓ| ^ p) y := by
  have hΨ : Continuous fun t : ℝ => |t / ℓ| ^ p :=
    (Real.continuous_rpow_const hp0).comp (continuous_abs.comp (continuous_id.div_const ℓ))
  have hcont := hu.continuous_comp_increment hΨ ℓ
  refine integral_eq_sum_add_farSet hb.pos hb.sep
    (hu.periodic_comp_increment (fun t => |t / ℓ| ^ p) ℓ)
    hcont.aestronglyMeasurable (fun i => hcont.intervalIntegrable _ _) (B := C ^ p)
    fun y hy => ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0
  rw [abs_div, abs_of_pos hℓ0, div_le_iff₀ hℓ0]
  exact hb.abs_increment_le_of_mem_farSet hu hy hℓ0.le hℓ

/-- **Theorem 7.2(i), the limit.**  For `0 ≤ p < 3/2`, `S_p(ℓ) / ℓ^p → ∫₀¹ |u'|^p`. -/
theorem tendsto_structureFunction_div_rpow (hu : CubeRootProfile u x a) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < 3 / 2) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment u) p ℓ / ℓ ^ p) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..1, |deriv u y| ^ p)) := by
  obtain ⟨δ, C, hb⟩ := hu.exists_bounds
  have hδ := hb.pos
  have hsum := (tendsto_finsetSum Finset.univ fun i _ =>
    hu.tendsto_integral_near_div hb i hp0 hp).add (hu.tendsto_integral_far_div hb hp0)
  rw [← hu.integral_abs_deriv_rpow_eq hb hp0 hp] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with ℓ hℓ
  rw [← hu.integral_abs_increment_div_rpow_eq hb hp0 hℓ.1 hℓ.2.le, structureFunction_unit,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [abs_div, abs_of_pos hℓ.1, Real.div_rpow (abs_nonneg _) hℓ.1.le]

/-- **Theorem 7.2(i), positivity.**  The limit `∫₀¹ |u'|^p` is positive: the derivative does not
vanish near a singular point. -/
theorem integral_abs_deriv_rpow_pos (hu : CubeRootProfile u x a) (hN : 0 < N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < 3 / 2) : 0 < ∫ y in (0 : ℝ)..1, |deriv u y| ^ p := by
  obtain ⟨δ, C, hb⟩ := hu.exists_bounds
  have hδ := hb.pos
  set i : Fin N := ⟨0, hN⟩
  -- the derivative does not vanish on a punctured neighbourhood of `x i`
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      deriv u (x i + r) / (-(a i / 3) * |r| ^ (-(2 / 3) : ℝ)) ≠ 0 :=
    (hu.tendsto_deriv i).eventually_ne one_ne_zero
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  set ε' := min ε δ with hε'
  have hε'0 : 0 < ε' := lt_min hε hδ
  have hnz : ∀ r ∈ Ioo (0 : ℝ) ε', deriv u (x i + r) ≠ 0 := by
    intro r hr h0
    have hr1 : dist r 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact lt_of_lt_of_le hr.2 (min_le_left _ _)
    exact hεP hr1 (ne_of_gt hr.1) (by rw [h0, zero_div])
  have hint := intervalIntegrable_abs_deriv_rpow hb i hp0 hp
  have hint' : IntervalIntegrable (fun y => |deriv u y| ^ p) volume (x i) (x i + ε') :=
    hint.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) (by linarith [min_le_right ε δ]))
  have hpos1 : 0 < ∫ y in (x i)..(x i + ε'), |deriv u y| ^ p := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hint' (fun y hy => ?_) (by linarith)
    have h := hnz (y - x i) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [show x i + (y - x i) = y by ring] at h
    exact Real.rpow_pos_of_pos (abs_pos.mpr h) p
  have hle1 : ∫ y in (x i)..(x i + ε'), |deriv u y| ^ p ≤
      ∫ y in (x i - δ)..(x i + δ), |deriv u y| ^ p :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by linarith [min_le_right ε δ])
      (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _) hint
  have hle2 : ∫ y in (x i - δ)..(x i + δ), |deriv u y| ^ p ≤
      ∑ j, ∫ y in (x j - δ)..(x j + δ), |deriv u y| ^ p :=
    Finset.single_le_sum (f := fun j => ∫ y in (x j - δ)..(x j + δ), |deriv u y| ^ p)
      (fun j _ => intervalIntegral.integral_nonneg (by linarith)
        fun y _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
  have hfar : 0 ≤ ∫ y in (0 : ℝ)..1, (farSet x δ).indicator (fun y => |deriv u y| ^ p) y :=
    intervalIntegral.integral_nonneg zero_le_one fun y _ =>
      indicator_nonneg (fun y _ => Real.rpow_nonneg (abs_nonneg _) _) y
  rw [hu.integral_abs_deriv_rpow_eq hb hp0 hp]
  linarith

end CubeRootProfile

/-! ### The order `3/2` -/

/-- The integrand of the order `3/2` on one side (`ς = ±1`) of the point `x₀`:
`|δ_ℓ u (x₀ + ς r) / ℓ|^(3/2)`. -/
noncomputable def halfIntegrand (u : ℝ → ℝ) (x₀ ς ℓ r : ℝ) : ℝ :=
  |(u (x₀ + ς * r + ℓ) - u (x₀ + ς * r)) / ℓ| ^ (3 / 2 : ℝ)

theorem halfIntegrand_nonneg (u : ℝ → ℝ) (x₀ ς ℓ r : ℝ) : 0 ≤ halfIntegrand u x₀ ς ℓ r :=
  Real.rpow_nonneg (abs_nonneg _) _

theorem continuous_halfIntegrand {u : ℝ → ℝ} (hu : Continuous u) (x₀ ς ℓ : ℝ) :
    Continuous (halfIntegrand u x₀ ς ℓ) :=
  (Real.continuous_rpow_const (by norm_num)).comp (continuous_abs.comp
    (((hu.comp (by fun_prop : Continuous fun r : ℝ => x₀ + ς * r + ℓ)).sub
      (hu.comp (by fun_prop : Continuous fun r : ℝ => x₀ + ς * r))).div_const ℓ))

/-- The integral over `(x₀ - δ, x₀ + δ)` of `|δ_ℓ u|^(3/2)` in terms of the two half integrands. -/
theorem integral_near_three_halves {u : ℝ → ℝ} (hu : Continuous u) (x₀ δ : ℝ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    ∫ y in (x₀ - δ)..(x₀ + δ), |u (y + ℓ) - u y| ^ (3 / 2 : ℝ) =
      ℓ ^ (3 / 2 : ℝ) * ((∫ r in (0 : ℝ)..δ, halfIntegrand u x₀ 1 ℓ r) +
        ∫ r in (0 : ℝ)..δ, halfIntegrand u x₀ (-1) ℓ r) := by
  have hc : Continuous fun r => |u (x₀ + r + ℓ) - u (x₀ + r)| ^ (3 / 2 : ℝ) :=
    (Real.continuous_rpow_const (by norm_num)).comp (continuous_abs.comp
      ((hu.comp (by fun_prop : Continuous fun r : ℝ => x₀ + r + ℓ)).sub
        (hu.comp (by fun_prop : Continuous fun r : ℝ => x₀ + r))))
  have h1 : ∫ y in (x₀ - δ)..(x₀ + δ), |u (y + ℓ) - u y| ^ (3 / 2 : ℝ) =
      ∫ r in (-δ)..δ, |u (x₀ + r + ℓ) - u (x₀ + r)| ^ (3 / 2 : ℝ) := by
    rw [intervalIntegral.integral_comp_add_left
      (fun y => |u (y + ℓ) - u y| ^ (3 / 2 : ℝ)) x₀, sub_eq_add_neg]
  have h3 : ∫ r in (0 : ℝ)..δ, |u (x₀ + -r + ℓ) - u (x₀ + -r)| ^ (3 / 2 : ℝ) =
      ∫ r in (-δ)..0, |u (x₀ + r + ℓ) - u (x₀ + r)| ^ (3 / 2 : ℝ) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := δ)
      (fun r => |u (x₀ + r + ℓ) - u (x₀ + r)| ^ (3 / 2 : ℝ))
    rw [neg_zero] at h
    exact h
  have e : ∀ ς r, |u (x₀ + ς * r + ℓ) - u (x₀ + ς * r)| ^ (3 / 2 : ℝ) =
      ℓ ^ (3 / 2 : ℝ) * halfIntegrand u x₀ ς ℓ r := fun ς r => by
    have hl : ℓ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hℓ _).ne'
    unfold halfIntegrand
    rw [abs_div, abs_of_pos hℓ, Real.div_rpow (abs_nonneg _) hℓ.le]
    field_simp
  have h4 : ∫ r in (0 : ℝ)..δ, |u (x₀ + -r + ℓ) - u (x₀ + -r)| ^ (3 / 2 : ℝ) =
      ℓ ^ (3 / 2 : ℝ) * ∫ r in (0 : ℝ)..δ, halfIntegrand u x₀ (-1) ℓ r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ => by rw [← e (-1) r, neg_one_mul]
  have h5 : ∫ r in (0 : ℝ)..δ, |u (x₀ + r + ℓ) - u (x₀ + r)| ^ (3 / 2 : ℝ) =
      ℓ ^ (3 / 2 : ℝ) * ∫ r in (0 : ℝ)..δ, halfIntegrand u x₀ 1 ℓ r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ => by rw [← e 1 r, one_mul]
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-δ) 0)
    (hc.intervalIntegrable 0 δ), ← h3, h4, h5]
  ring

/-- **The substitution `r = δ ℓ^θ`**: `∫_{δℓ}^{δ} H(r) dr = -log ℓ ∫₀¹ r H(r) dθ`. -/
theorem integral_halfIntegrand_eq {u : ℝ → ℝ} (hu : Continuous u) (x₀ ς δ : ℝ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    ∫ r in (δ * ℓ)..δ, halfIntegrand u x₀ ς ℓ r =
      -Real.log ℓ * ∫ θ in (0 : ℝ)..1, δ * Real.exp (θ * Real.log ℓ) *
        halfIntegrand u x₀ ς ℓ (δ * Real.exp (θ * Real.log ℓ)) := by
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun θ => δ * Real.exp (θ * Real.log ℓ))
      (δ * Real.exp (θ * Real.log ℓ) * Real.log ℓ) θ := by
    intro θ _
    have h := (((hasDerivAt_id' θ).mul_const (Real.log ℓ)).exp).const_mul δ
    exact h.congr_deriv (by ring)
  have hcv := intervalIntegral.integral_comp_mul_deriv hderiv
    (by fun_prop : Continuous fun θ => δ * Real.exp (θ * Real.log ℓ) * Real.log ℓ).continuousOn
    (continuous_halfIntegrand hu x₀ ς ℓ)
  simp only [Function.comp_apply, zero_mul, Real.exp_zero, mul_one, one_mul,
    Real.exp_log hℓ] at hcv
  rw [intervalIntegral.integral_symm δ (δ * ℓ), ← hcv, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  congr 1
  funext θ
  ring

/-- `δ ℓ^θ → 0` as `ℓ → 0⁺`, for `θ > 0`. -/
theorem tendsto_mul_exp_mul_log {δ θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun ℓ => δ * Real.exp (θ * Real.log ℓ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.tendsto_exp_atBot.comp
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hθ)).const_mul δ
  rw [mul_zero] at h
  exact h

/-- `ℓ / (δ ℓ^θ) → 0` as `ℓ → 0⁺`, for `θ < 1`. -/
theorem tendsto_div_mul_exp_mul_log {δ θ : ℝ} (hθ : θ < 1) :
    Tendsto (fun ℓ => ℓ / (δ * Real.exp (θ * Real.log ℓ))) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.tendsto_exp_atBot.comp
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (by linarith : (0 : ℝ) < 1 - θ))).div_const δ
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have hℓ' : (0 : ℝ) < ℓ := hℓ
  simp only [Function.comp_apply]
  rw [sub_mul, one_mul, Real.exp_sub, Real.exp_log hℓ', div_div, mul_comm (Real.exp _) δ]

namespace CubeRootProfile

variable {N : ℕ} {u : ℝ → ℝ} {x a : Fin N → ℝ}

/-- The difference quotient as an average of the derivative. -/
theorem increment_div_eq_integral (hu : CubeRootProfile u x a) (z : ℝ) {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    (u (z + ℓ) - u z) / ℓ = ∫ σ in (0 : ℝ)..1, deriv u (z + ℓ * σ) := by
  rw [intervalIntegral.integral_comp_add_mul (deriv u) hℓ z, mul_zero, add_zero, mul_one,
    hu.integral_deriv, smul_eq_mul, div_eq_inv_mul]

/-- The half integrand of order `3/2` is at most `(20 C)^(3/2) / (ℓ + r)`. -/
theorem halfIntegrand_le (hu : CubeRootProfile u x a) {δ C : ℝ} (hb : CubeRootBounds u x δ C)
    (i : Fin N) {ς : ℝ} (hς : |ς| = 1) {ℓ r : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ δ / 2) (hr0 : 0 ≤ r)
    (hr : r ≤ δ) :
    halfIntegrand u (x i) ς ℓ r ≤ (20 * C) ^ (3 / 2 : ℝ) * (ℓ + r)⁻¹ := by
  have hsr : |ς * r| = r := by rw [abs_mul, hς, one_mul, abs_of_nonneg hr0]
  have h := hb.abs_increment_div_le hu i hℓ0 hℓ (by rw [hsr]; exact hr)
  rw [hsr] at h
  have hpos : 0 < ℓ + r := by linarith
  calc halfIntegrand u (x i) ς ℓ r ≤ (20 * C * (ℓ + r) ^ (-(2 / 3) : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) h (by norm_num)
    _ = (20 * C) ^ (3 / 2 : ℝ) * (ℓ + r)⁻¹ := by
        rw [Real.mul_rpow (by linarith [hb.nonneg]) (Real.rpow_nonneg hpos.le _),
          ← Real.rpow_mul hpos.le, show (-(2 / 3) : ℝ) * (3 / 2) = -1 by norm_num,
          Real.rpow_neg_one]

/-- Dominated convergence in the inner average: if `ρ ℓ → 0⁺` and `ℓ / ρ ℓ → 0`, then
`ρ^(2/3) δ_ℓ u (xᵢ + ς ρ) / ℓ → -aᵢ/3`. -/
theorem tendsto_rpow_mul_increment_div (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) (i : Fin N) {ρ : ℝ → ℝ}
    (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0)) (hρpos : ∀ᶠ ℓ in 𝓝[>] 0, 0 < ρ ℓ)
    (hratio : Tendsto (fun ℓ => ℓ / ρ ℓ) (𝓝[>] 0) (𝓝 0)) {ς : ℝ} (hς : |ς| = 1) :
    Tendsto (fun ℓ => ρ ℓ ^ (2 / 3 : ℝ) * ((u (x i + ς * ρ ℓ + ℓ) - u (x i + ς * ρ ℓ)) / ℓ))
      (𝓝[>] 0) (𝓝 (-(a i / 3))) := by
  have hδ := hb.pos
  have hC := hb.nonneg
  have hEq : (fun ℓ => ∫ σ in (0 : ℝ)..1, ρ ℓ ^ (2 / 3 : ℝ) * deriv u (x i + ς * ρ ℓ + ℓ * σ))
      =ᶠ[𝓝[>] 0]
      fun ℓ => ρ ℓ ^ (2 / 3 : ℝ) * ((u (x i + ς * ρ ℓ + ℓ) - u (x i + ς * ρ ℓ)) / ℓ) := by
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    rw [intervalIntegral.integral_const_mul, hu.increment_div_eq_integral _ (ne_of_gt hℓ)]
  refine Tendsto.congr' hEq ?_
  have hc : -(a i / 3) = ∫ σ in (0 : ℝ)..1, -(a i / 3) := by simp
  rw [hc]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 3 * C)
    ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun ℓ => (((measurable_deriv u).comp
      (by fun_prop : Measurable fun σ : ℝ => x i + ς * ρ ℓ + ℓ * σ)).const_mul
        _).aestronglyMeasurable
  · filter_upwards [hratio.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
      hρ.eventually_lt_const hδ, hρpos, self_mem_nhdsWithin] with ℓ h1 h2 h3 h4
    refine ae_of_all _ fun σ hσ => ?_
    rw [uIoc_of_le zero_le_one] at hσ
    have hℓ' : (0 : ℝ) < ℓ := h4
    have hℓρ : ℓ < ρ ℓ / 2 := by
      have := (div_lt_iff₀ h3).mp h1
      linarith
    have hςρ : |ς * ρ ℓ| = ρ ℓ := by rw [abs_mul, hς, one_mul, abs_of_pos h3]
    have hℓσ : |ℓ * σ| ≤ ℓ := by
      rw [abs_mul, abs_of_pos hℓ', abs_of_pos hσ.1]
      nlinarith [hσ.2]
    have ht1 : ρ ℓ / 2 ≤ |ς * ρ ℓ + ℓ * σ| := by
      have h := abs_sub (ς * ρ ℓ + ℓ * σ) (ℓ * σ)
      rw [add_sub_cancel_right, hςρ] at h
      linarith
    have ht2 : |ς * ρ ℓ + ℓ * σ| ≤ 2 * δ := by
      have h := abs_add_le (ς * ρ ℓ) (ℓ * σ)
      rw [hςρ] at h
      linarith
    have hd := hb.deriv_le i (ς * ρ ℓ + ℓ * σ) (by linarith) ht2
    have hm : |ς * ρ ℓ + ℓ * σ| ^ (-(2 / 3) : ℝ) ≤ (ρ ℓ / 2) ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) ht1 (by norm_num)
    have hh : (ρ ℓ / 2) ^ (-(2 / 3) : ℝ) ≤ 3 * ρ ℓ ^ (-(2 / 3) : ℝ) :=
      rpow_neg_two_thirds_le_three_mul h3 (by linarith)
    have hρρ : ρ ℓ ^ (2 / 3 : ℝ) * ρ ℓ ^ (-(2 / 3) : ℝ) = 1 := by
      rw [Real.rpow_neg h3.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos h3 _).ne']
    have hR : 0 ≤ ρ ℓ ^ (2 / 3 : ℝ) := Real.rpow_nonneg h3.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hR, add_assoc]
    calc ρ ℓ ^ (2 / 3 : ℝ) * |deriv u (x i + (ς * ρ ℓ + ℓ * σ))|
        ≤ ρ ℓ ^ (2 / 3 : ℝ) * (C * (3 * ρ ℓ ^ (-(2 / 3) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (hd.trans ?_) hR
          exact mul_le_mul_of_nonneg_left (hm.trans hh) hC
      _ = 3 * C * (ρ ℓ ^ (2 / 3 : ℝ) * ρ ℓ ^ (-(2 / 3) : ℝ)) := by ring
      _ = 3 * C := by rw [hρρ, mul_one]
  · exact ae_of_all _ fun σ _ => hu.tendsto_rpow_mul_deriv i hρ hρpos hratio hς σ

/-- **One side of a singular point at the order `3/2`**:
`|log ℓ|⁻¹ ∫₀^δ |δ_ℓ u (xᵢ + ς r) / ℓ|^(3/2) dr → (aᵢ/3)^(3/2)`. -/
theorem tendsto_integral_halfIntegrand (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) (i : Fin N) {ς : ℝ} (hς : |ς| = 1) :
    Tendsto (fun ℓ => (∫ r in (0 : ℝ)..δ, halfIntegrand u (x i) ς ℓ r) / |Real.log ℓ|)
      (𝓝[>] 0) (𝓝 ((a i / 3) ^ (3 / 2 : ℝ))) := by
  have hδ := hb.pos
  have hC := hb.nonneg
  have hδ4 : δ < 1 / 4 := hb.delta_le_quarter i
  have hK0 : 0 ≤ (20 * C) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hcont := fun ℓ => continuous_halfIntegrand hu.continuous (x i) ς ℓ
  -- the part `0 ≤ r ≤ δ ℓ` is bounded, hence negligible against `|log ℓ|`
  have hfirst : Tendsto (fun ℓ => (∫ r in (0 : ℝ)..(δ * ℓ), halfIntegrand u (x i) ς ℓ r) /
      |Real.log ℓ|) (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun ℓ => |Real.log ℓ|) (𝓝[>] 0) atTop :=
      tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hup : Tendsto (fun ℓ => δ * (20 * C) ^ (3 / 2 : ℝ) / |Real.log ℓ|) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
      have hℓ' : (0 : ℝ) < ℓ := hℓ
      exact div_nonneg (intervalIntegral.integral_nonneg (by positivity)
        fun r _ => halfIntegrand_nonneg _ _ _ _ _) (abs_nonneg _)
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with ℓ hℓ
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      have hδℓ : δ * ℓ ≤ δ := mul_le_of_le_one_right hδ.le (by linarith [hℓ.2])
      calc ∫ r in (0 : ℝ)..(δ * ℓ), halfIntegrand u (x i) ς ℓ r
          ≤ ∫ r in (0 : ℝ)..(δ * ℓ), (20 * C) ^ (3 / 2 : ℝ) * ℓ⁻¹ := by
            refine intervalIntegral.integral_mono_on (mul_pos hδ hℓ.1).le
              ((hcont ℓ).intervalIntegrable _ _) intervalIntegrable_const fun r hr => ?_
            refine (hu.halfIntegrand_le hb i hς hℓ.1 hℓ.2.le hr.1 (hr.2.trans hδℓ)).trans ?_
            exact mul_le_mul_of_nonneg_left (inv_anti₀ hℓ.1 (by linarith [hr.1])) hK0
        _ = δ * (20 * C) ^ (3 / 2 : ℝ) * (ℓ * ℓ⁻¹) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
            ring
        _ = δ * (20 * C) ^ (3 / 2 : ℝ) := by rw [mul_inv_cancel₀ hℓ.1.ne', mul_one]
  -- the part `δ ℓ ≤ r ≤ δ`, after the substitution `r = δ ℓ^θ`
  have hsecond : Tendsto (fun ℓ => ∫ θ in (0 : ℝ)..1, δ * Real.exp (θ * Real.log ℓ) *
      halfIntegrand u (x i) ς ℓ (δ * Real.exp (θ * Real.log ℓ))) (𝓝[>] 0)
      (𝓝 ((a i / 3) ^ (3 / 2 : ℝ))) := by
    have hlim : (a i / 3) ^ (3 / 2 : ℝ) = ∫ θ in (0 : ℝ)..1, (a i / 3) ^ (3 / 2 : ℝ) := by simp
    rw [hlim]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (20 * C) ^ (3 / 2 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun ℓ =>
        ((by fun_prop : Continuous fun θ => δ * Real.exp (θ * Real.log ℓ)).mul
          ((hcont ℓ).comp (by fun_prop : Continuous fun θ =>
            δ * Real.exp (θ * Real.log ℓ)))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with ℓ hℓ
      refine ae_of_all _ fun θ hθ => ?_
      rw [uIoc_of_le zero_le_one] at hθ
      have hL : Real.log ℓ < 0 := Real.log_neg hℓ.1 (by linarith [hℓ.2])
      have hE : Real.exp (θ * Real.log ℓ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ.1.le hL.le)
      have hρ0 : 0 < δ * Real.exp (θ * Real.log ℓ) := mul_pos hδ (Real.exp_pos _)
      have hρδ : δ * Real.exp (θ * Real.log ℓ) ≤ δ := by nlinarith
      have hH := hu.halfIntegrand_le hb i hς hℓ.1 hℓ.2.le hρ0.le hρδ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ0.le (halfIntegrand_nonneg _ _ _ _ _))]
      calc δ * Real.exp (θ * Real.log ℓ) *
            halfIntegrand u (x i) ς ℓ (δ * Real.exp (θ * Real.log ℓ))
          ≤ δ * Real.exp (θ * Real.log ℓ) *
            ((20 * C) ^ (3 / 2 : ℝ) * (ℓ + δ * Real.exp (θ * Real.log ℓ))⁻¹) :=
            mul_le_mul_of_nonneg_left hH hρ0.le
        _ = (20 * C) ^ (3 / 2 : ℝ) * (δ * Real.exp (θ * Real.log ℓ) /
            (ℓ + δ * Real.exp (θ * Real.log ℓ))) := by ring
        _ ≤ (20 * C) ^ (3 / 2 : ℝ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hK0
            rw [div_le_one (by linarith [hℓ.1])]
            linarith [hℓ.1]
        _ = (20 * C) ^ (3 / 2 : ℝ) := mul_one _
    · filter_upwards [ae_ne (1 : ℝ)] with θ hθ1 hθ
      rw [uIoc_of_le zero_le_one] at hθ
      have hθ' : θ < 1 := lt_of_le_of_ne hθ.2 hθ1
      have hρ := tendsto_mul_exp_mul_log (δ := δ) hθ.1
      have hratio := tendsto_div_mul_exp_mul_log (δ := δ) hθ'
      have hρpos : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < δ * Real.exp (θ * Real.log ℓ) :=
        Eventually.of_forall fun ℓ => mul_pos hδ (Real.exp_pos _)
      have hin := hu.tendsto_rpow_mul_increment_div hb i hρ hρpos hratio hς
      have hout := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp
        continuous_abs).continuousAt.tendsto.comp hin
      have hval : |(-(a i / 3))| ^ (3 / 2 : ℝ) = (a i / 3) ^ (3 / 2 : ℝ) := by
        rw [abs_neg, abs_of_pos (by linarith [hu.a_pos i])]
      simp only [Function.comp_def, hval] at hout
      refine hout.congr' (Eventually.of_forall fun ℓ => ?_)
      have hρ0 : 0 < δ * Real.exp (θ * Real.log ℓ) := mul_pos hδ (Real.exp_pos _)
      unfold halfIntegrand
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hρ0 _),
        Real.mul_rpow (Real.rpow_nonneg hρ0.le _) (abs_nonneg _), ← Real.rpow_mul hρ0.le,
        show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have hsum := hfirst.add hsecond
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with ℓ hℓ
  have hL : Real.log ℓ < 0 := Real.log_neg hℓ.1 (by linarith [hℓ.2])
  rw [abs_of_neg hL, ← intervalIntegral.integral_add_adjacent_intervals
    ((hcont ℓ).intervalIntegrable 0 (δ * ℓ)) ((hcont ℓ).intervalIntegrable (δ * ℓ) δ),
    integral_halfIntegrand_eq hu.continuous (x i) ς δ hℓ.1, add_div,
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr hL.ne)]

/-- `|δ_ℓ u|^p` split over a period (the case `Ψ = |·|^p` of `integral_comp_increment_eq`). -/
theorem integral_abs_increment_rpow_eq (hu : CubeRootProfile u x a) {δ C : ℝ}
    (hb : CubeRootBounds u x δ C) {p : ℝ} (hp0 : 0 ≤ p) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ δ / 2) :
    ∫ y in (0 : ℝ)..1, |u (y + ℓ) - u y| ^ p =
      (∑ i, ∫ y in (x i - δ)..(x i + δ), |u (y + ℓ) - u y| ^ p) +
        ∫ y in (0 : ℝ)..1, (farSet x δ).indicator (fun y => |u (y + ℓ) - u y| ^ p) y :=
  hu.integral_comp_increment_eq hb hp0 (Ψ := fun t => |t| ^ p)
    ((Real.continuous_rpow_const hp0).comp continuous_abs)
    (fun t => by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]) hℓ0 hℓ

/-- **Theorem 7.2(ii).**  `S_{3/2}(ℓ) / (ℓ^(3/2) |log ℓ|) → 2 ∑ᵢ (aᵢ/3)^(3/2)` as `ℓ → 0⁺`. -/
theorem tendsto_structureFunction_three_halves (hu : CubeRootProfile u x a) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment u) (3 / 2) ℓ /
        (ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ|)) (𝓝[>] 0)
      (𝓝 (2 * ∑ i, (a i / 3) ^ (3 / 2 : ℝ))) := by
  obtain ⟨δ, C, hb⟩ := hu.exists_bounds
  have hδ := hb.pos
  have hC := hb.nonneg
  have hnear : ∀ i, Tendsto (fun ℓ =>
      (∫ y in (x i - δ)..(x i + δ), |u (y + ℓ) - u y| ^ (3 / 2 : ℝ)) /
        (ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ|)) (𝓝[>] 0) (𝓝 (2 * (a i / 3) ^ (3 / 2 : ℝ))) :=
    fun i => by
      have h := (hu.tendsto_integral_halfIntegrand hb i (ς := 1) (by simp)).add
        (hu.tendsto_integral_halfIntegrand hb i (ς := -1) (by simp))
      rw [← two_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
      have hℓ' : (0 : ℝ) < ℓ := hℓ
      rw [integral_near_three_halves hu.continuous (x i) δ hℓ',
        mul_div_mul_left _ _ (Real.rpow_pos_of_pos hℓ' _).ne', add_div, add_comm]
  have hfar : Tendsto (fun ℓ => (∫ y in (0 : ℝ)..1,
      (farSet x δ).indicator (fun y => |u (y + ℓ) - u y| ^ (3 / 2 : ℝ)) y) /
        (ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ|)) (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun ℓ => |Real.log ℓ|) (𝓝[>] 0) atTop :=
      tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hup : Tendsto (fun ℓ => C ^ (3 / 2 : ℝ) / |Real.log ℓ|) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    refine squeeze_zero_norm' ?_ hup
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ℓ hℓ hℓ1
    have hL : Real.log ℓ < 0 := Real.log_neg hℓ.1 hℓ1.2
    have hLne : |Real.log ℓ| ≠ 0 := (abs_pos.mpr hL.ne).ne'
    have hpos : 0 < ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ| :=
      mul_pos (Real.rpow_pos_of_pos hℓ.1 _) (abs_pos.mpr hL.ne)
    have h1 := hu.abs_integral_far_le hb (p := 3 / 2) (by norm_num)
      (Ψ := fun t => |t| ^ (3 / 2 : ℝ))
      (fun t => by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]) hℓ.1.le hℓ.2.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    refine h1.trans (le_of_eq ?_)
    calc (C * ℓ) ^ (3 / 2 : ℝ) =
          C ^ (3 / 2 : ℝ) * ℓ ^ (3 / 2 : ℝ) * (|Real.log ℓ| / |Real.log ℓ|) := by
          rw [div_self hLne, mul_one, Real.mul_rpow hC hℓ.1.le]
      _ = C ^ (3 / 2 : ℝ) / |Real.log ℓ| * (ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ|) := by ring
  have hsum := (tendsto_finsetSum Finset.univ fun i _ => hnear i).add hfar
  rw [add_zero, ← Finset.mul_sum] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 2 by linarith)] with ℓ hℓ
  rw [structureFunction_unit, hu.integral_abs_increment_rpow_eq hb (by norm_num) hℓ.1.le hℓ.2.le,
    add_div, Finset.sum_div]

end CubeRootProfile

/-! ### The exponents and their consequences -/

/-- A limit `f ℓ / ℓ^e → L > 0` gives the scaling exponent `e`. -/
theorem hasScalingExponent_of_tendsto_div_rpow {f : ℝ → ℝ} {e L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun ℓ => f ℓ / ℓ ^ e) (𝓝[>] 0) (𝓝 L)) : HasScalingExponent f e := by
  have hpos : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, ℓ ^ e ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    have hℓ' : (0 : ℝ) < ℓ := hℓ
    exact (Real.rpow_pos_of_pos hℓ' e).ne'
  have h1 := (hasScalingExponent_zero_of_tendsto hL h).mul (hasScalingExponent_rpow e)
    (h.eventually_ne hL.ne') hpos
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hpos] with ℓ hℓ
  exact div_mul_cancel₀ _ hℓ

/-- A limit `f ℓ / (ℓ^e |log ℓ|) → L > 0` gives the scaling exponent `e`. -/
theorem hasScalingExponent_of_tendsto_div_rpow_mul_log {f : ℝ → ℝ} {e L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun ℓ => f ℓ / (ℓ ^ e * |Real.log ℓ|)) (𝓝[>] 0) (𝓝 L)) :
    HasScalingExponent f e := by
  refine hasScalingExponent_of_bounds_log (c := L / 2) (C := 2 * L) (half_pos hL) ?_
  filter_upwards [h.eventually (Ioo_mem_nhds (half_lt_self hL) (by linarith : L < 2 * L)),
    Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ℓ hq hℓ
  have hℓ0 : 0 < ℓ := hℓ.1
  have hlog : Real.log ℓ < -1 := by
    have h' := Real.log_lt_log hℓ0 hℓ.2
    rwa [Real.log_exp] at h'
  have habs : |Real.log ℓ| = -Real.log ℓ := abs_of_neg (by linarith)
  have hE : 0 < ℓ ^ e := Real.rpow_pos_of_pos hℓ0 e
  have hD : 0 < ℓ ^ e * |Real.log ℓ| := mul_pos hE (by rw [habs]; linarith)
  obtain ⟨h1, h2⟩ := hq
  rw [lt_div_iff₀ hD] at h1
  rw [div_lt_iff₀ hD] at h2
  constructor
  · have h3 : L / 2 * ℓ ^ e ≤ L / 2 * (ℓ ^ e * |Real.log ℓ|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [habs]
      nlinarith
    linarith
  · have h3 : 2 * L * (ℓ ^ e * |Real.log ℓ|) ≤ 2 * L * (1 + |Real.log ℓ|) * ℓ ^ e := by
      rw [habs]
      nlinarith [mul_pos hL hE]
    linarith

/-- An algebraic identity behind the flatness: `(S₄ / A) / (S₂ / B)² = ℓ S₄ / S₂²` when
`B² = ℓ A` and `A ≠ 0`. -/
theorem div_div_div_sq_eq {S₄ S₂ A B ℓ : ℝ} (hA : A ≠ 0) (hB : B ^ 2 = ℓ * A) :
    S₄ / A / (S₂ / B) ^ 2 = ℓ * S₄ / S₂ ^ 2 := by
  rw [div_pow, hB, div_div_eq_mul_div]
  congr 1
  calc S₄ / A * (ℓ * A) = ℓ * S₄ * (A / A) := by ring
    _ = ℓ * S₄ := by rw [div_self hA, mul_one]

/-- The exponents `min(p, 1 + p/3)` lie between the exponents `min(p, 1)` and `p`. -/
theorem min_one_le_min_one_add_div_three {p : ℝ} (hp : 0 ≤ p) :
    min p 1 ≤ min p (1 + p / 3) ∧ min p (1 + p / 3) ≤ p :=
  ⟨min_le_min le_rfl (by linarith), min_le_left _ _⟩

/-- The exponents `min(p, 1 + p/3)` are concave on `[0, ∞)`. -/
theorem concaveOn_min_one_add_div_three :
    ConcaveOn ℝ (Ici 0) (fun p : ℝ => min p (1 + p / 3)) := by
  refine ⟨convex_Ici 0, fun x _ y _ c d hc hd hcd => ?_⟩
  simp only [smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (min_le_left x (1 + x / 3)) hc
  have h2 := mul_le_mul_of_nonneg_left (min_le_left y (1 + y / 3)) hd
  have h3 := mul_le_mul_of_nonneg_left (min_le_right x (1 + x / 3)) hc
  have h4 := mul_le_mul_of_nonneg_left (min_le_right y (1 + y / 3)) hd
  have e : c * (1 + x / 3) + d * (1 + y / 3) = 1 + (c * x + d * y) / 3 := by
    linear_combination hcd
  exact le_min (by linarith) (by linarith)

/-- The exponents `min(p, 1 + p/3)` are nondecreasing. -/
theorem monotone_min_one_add_div_three : Monotone fun p : ℝ => min p (1 + p / 3) :=
  fun _ _ h => min_le_min h (by linarith)

/-- The exponent of order three is `ζ₃ = 2`. -/
theorem min_one_add_div_three_three : min (3 : ℝ) (1 + 3 / 3) = 2 := by
  rw [min_eq_right (by norm_num)]
  norm_num

namespace CubeRootProfile

variable {N : ℕ} {u : ℝ → ℝ} {x a : Fin N → ℝ}

theorem sum_rpow_pos (hu : CubeRootProfile u x a) (hN : 0 < N) (p : ℝ) :
    0 < ∑ i, a i ^ p :=
  Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hu.a_pos i) p) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

theorem sum_pow_pos (hu : CubeRootProfile u x a) (hN : 0 < N) (n : ℕ) :
    0 < ∑ i, a i ^ n :=
  Finset.sum_pos (fun i _ => pow_pos (hu.a_pos i) n) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- The limit in Theorem 7.2(ii) is positive. -/
theorem two_mul_sum_pos (hu : CubeRootProfile u x a) (hN : 0 < N) :
    0 < 2 * ∑ i, (a i / 3) ^ (3 / 2 : ℝ) :=
  mul_pos two_pos (Finset.sum_pos
    (fun i _ => Real.rpow_pos_of_pos (div_pos (hu.a_pos i) three_pos) _)
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩)

/-- **Theorem 7.2, the exponents.**  The increments of a periodic profile with cube-root
singularities have the exponents `ζ_p = min(p, 1 + p/3)` for all `p ≥ 0`. -/
theorem hasExponents (hu : CubeRootProfile u x a) (hN : 0 < N) :
    HasExponents unitMeasure (increment u) (fun p => min p (1 + p / 3)) where
  measurable := Eventually.of_forall fun ℓ =>
    (measurable_increment hu.measurable ℓ).aestronglyMeasurable
  integrable p hp := Eventually.of_forall fun ℓ => by
    have hc : Continuous fun ω => |increment u ℓ ω| ^ p :=
      hu.continuous_comp_increment ((Real.continuous_rpow_const hp).comp continuous_abs) ℓ
    have h : IntegrableOn (fun ω => |increment u ℓ ω| ^ p) (Ioc 0 1) volume :=
      hc.integrableOn_Ioc
    exact h
  exponent p hp := by
    show HasScalingExponent (structureFunction unitMeasure (increment u) p) (min p (1 + p / 3))
    rcases hp.eq_or_lt with rfl | hp0
    · rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 + 0 / 3)]
      exact structureFunction_zero_hasScalingExponent _
    rcases lt_trichotomy p (3 / 2) with hp1 | rfl | hp1
    · rw [min_eq_left (by linarith : p ≤ 1 + p / 3)]
      exact hasScalingExponent_of_tendsto_div_rpow (hu.integral_abs_deriv_rpow_pos hN hp0.le hp1)
        (hu.tendsto_structureFunction_div_rpow hp0.le hp1)
    · rw [min_eq_left (by norm_num : (3 / 2 : ℝ) ≤ 1 + 3 / 2 / 3)]
      exact hasScalingExponent_of_tendsto_div_rpow_mul_log (hu.two_mul_sum_pos hN)
        hu.tendsto_structureFunction_three_halves
    · rw [min_eq_right (by linarith : 1 + p / 3 ≤ p)]
      exact hasScalingExponent_of_tendsto_div_rpow
        (mul_pos (cubeRootIntegral_pos hp1) (hu.sum_rpow_pos hN p))
        (hu.tendsto_structureFunction_div_rpow_of_lt hp1)

/-- **Theorem 7.2, the flatness.**  `ℓ S₄(ℓ) / S₂(ℓ)² → I₄ ∑ᵢ aᵢ⁴ / (I₂ ∑ᵢ aᵢ²)²`. -/
theorem tendsto_mul_flatness (hu : CubeRootProfile u x a) (hN : 0 < N) :
    Tendsto (fun ℓ => ℓ * structureFunction unitMeasure (increment u) 4 ℓ /
        structureFunction unitMeasure (increment u) 2 ℓ ^ 2) (𝓝[>] 0)
      (𝓝 (cubeRootIntegral 4 * (∑ i, a i ^ 4) / (cubeRootIntegral 2 * ∑ i, a i ^ 2) ^ 2)) := by
  have h4 := hu.tendsto_structureFunction_div_rpow_of_lt (p := 4) (by norm_num)
  have h2 := hu.tendsto_structureFunction_div_rpow_of_lt (p := 2) (by norm_num)
  have hne : (cubeRootIntegral 2 * ∑ i, a i ^ (2 : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_pos (cubeRootIntegral_pos (by norm_num)) (hu.sum_rpow_pos hN 2)).ne'
  have h := h4.div (h2.pow 2) hne
  have hlim : cubeRootIntegral 4 * (∑ i, a i ^ (4 : ℝ)) /
      (cubeRootIntegral 2 * ∑ i, a i ^ (2 : ℝ)) ^ 2 =
      cubeRootIntegral 4 * (∑ i, a i ^ 4) / (cubeRootIntegral 2 * ∑ i, a i ^ 2) ^ 2 := by
    have e4 : ∀ i, a i ^ (4 : ℝ) = a i ^ 4 := fun i => by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e2 : ∀ i, a i ^ (2 : ℝ) = a i ^ 2 := fun i => by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [e4, e2]
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have hℓ' : (0 : ℝ) < ℓ := hℓ
  have hpow : (ℓ ^ (1 + 2 / 3 : ℝ)) ^ 2 = ℓ * ℓ ^ (1 + 4 / 3 : ℝ) := by
    have e1 : (ℓ ^ (1 + 2 / 3 : ℝ)) ^ 2 = ℓ ^ ((1 + 2 / 3 : ℝ) + (1 + 2 / 3)) := by
      rw [sq, ← Real.rpow_add hℓ']
    have e2 : ℓ * ℓ ^ (1 + 4 / 3 : ℝ) = ℓ ^ ((1 : ℝ) + (1 + 4 / 3)) := by
      rw [Real.rpow_add hℓ' 1 (1 + 4 / 3), Real.rpow_one]
    rw [e1, e2]
    norm_num
  exact div_div_div_sq_eq (Real.rpow_pos_of_pos hℓ' _).ne' hpow

/-- The limit of `ℓ S₄ / S₂²` is positive: the flatness grows like `ℓ⁻¹`. -/
theorem flatness_limit_pos (hu : CubeRootProfile u x a) (hN : 0 < N) :
    0 < cubeRootIntegral 4 * (∑ i, a i ^ 4) / (cubeRootIntegral 2 * ∑ i, a i ^ 2) ^ 2 :=
  div_pos (mul_pos (cubeRootIntegral_pos (by norm_num)) (hu.sum_pow_pos hN 4))
    (pow_pos (mul_pos (cubeRootIntegral_pos (by norm_num)) (hu.sum_pow_pos hN 2)) 2)

/-- The flatness `S₄ / S₂²` tends to infinity at the breaking time. -/
theorem tendsto_flatness_atTop (hu : CubeRootProfile u x a) (hN : 0 < N) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment u) 4 ℓ /
      structureFunction unitMeasure (increment u) 2 ℓ ^ 2) (𝓝[>] 0) atTop :=
  (hu.hasExponents hN).flatness_tendsto_atTop (by
    show min (4 : ℝ) (1 + 4 / 3) < 2 * min (2 : ℝ) (1 + 2 / 3)
    rw [min_eq_right (by norm_num), min_eq_right (by norm_num)]
    norm_num)

/-- **The signed third moment is negative** at all small scales. -/
theorem eventually_integral_increment_cube_neg (hu : CubeRootProfile u x a) (hN : 0 < N) :
    ∀ᶠ ℓ in 𝓝[>] 0, ∫ y in (0 : ℝ)..1, (u (y + ℓ) - u y) ^ 3 < 0 := by
  have hK : 0 < cubeRootIntegral 3 * ∑ i, a i ^ 3 :=
    mul_pos (cubeRootIntegral_pos (by norm_num)) (hu.sum_pow_pos hN 3)
  filter_upwards [hu.tendsto_integral_increment_cube.eventually_lt_const (neg_neg_of_pos hK),
    self_mem_nhdsWithin] with ℓ h hℓ
  have hℓ' : (0 : ℝ) < ℓ := hℓ
  have h' := mul_neg_of_neg_of_pos h (pow_pos hℓ' 2)
  rwa [div_mul_cancel₀ _ (pow_pos hℓ' 2).ne'] at h'

/-- **The flux bound fails at the breaking time**: there is no `c > 0` with
`c ℓ ≤ |∫₀¹ (δ_ℓ u)³|` at all small scales. -/
theorem not_exists_flux_bound (hu : CubeRootProfile u x a) (hN : 0 < N) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ |∫ y in (0 : ℝ)..1, (u (y + ℓ) - u y) ^ 3| := by
  rintro ⟨c, hc, hflux⟩
  have h := (hu.hasExponents hN).three_le_one_of_flux hc (hflux.mono fun ℓ hℓ => by
    rw [integral_unitMeasure]
    exact hℓ)
  have h3 : min (3 : ℝ) (1 + 3 / 3) ≤ 1 := h
  rw [min_one_add_div_three_three] at h3
  norm_num at h3

/-- At the order `3/2` the structure function is not `O(ℓ^(3/2))`:
`S_{3/2}(ℓ) / ℓ^(3/2) → ∞`. -/
theorem tendsto_structureFunction_three_halves_div_rpow_atTop (hu : CubeRootProfile u x a)
    (hN : 0 < N) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment u) (3 / 2) ℓ / ℓ ^ (3 / 2 : ℝ))
      (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun ℓ => |Real.log ℓ|) (𝓝[>] 0) atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine (hu.tendsto_structureFunction_three_halves.pos_mul_atTop (hu.two_mul_sum_pos hN)
    hlog).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ℓ hℓ
  have hL0 : |Real.log ℓ| ≠ 0 := (abs_pos.mpr (Real.log_neg hℓ.1 hℓ.2).ne).ne'
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hL0]

/-- There is no bound `S_{3/2}(ℓ) ≤ C ℓ^(3/2)` at small scales. -/
theorem not_exists_structureFunction_three_halves_le (hu : CubeRootProfile u x a)
    (hN : 0 < N) :
    ¬ ∃ C : ℝ, ∀ᶠ ℓ in 𝓝[>] 0,
      structureFunction unitMeasure (increment u) (3 / 2) ℓ ≤ C * ℓ ^ (3 / 2 : ℝ) := by
  rintro ⟨C, hC⟩
  obtain ⟨ℓ, h1, h2, h3⟩ := (hC.and
    (((hu.tendsto_structureFunction_three_halves_div_rpow_atTop hN).eventually_gt_atTop C).and
      self_mem_nhdsWithin)).exists
  have hℓ : (0 : ℝ) < ℓ := h3
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos hℓ _)] at h2
  linarith

end CubeRootProfile

end Intermittency
