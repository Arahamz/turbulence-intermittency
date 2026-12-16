/-
Intermittency/Models.lean

The log-normal, beta-model and log-Poisson (She--Leveque) multiplier laws and their exponents,
the incompatibility of non-Kolmogorov log-normal exponents with bounded moments, and two
bounded realisations with the same signed third moment and different exponents.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Cascade
public import Intermittency.Realization

/-!
# The classical models of intermittency

This file treats the three classical phenomenological exponent functions as mathematical objects:

* the **She–Leveque** exponent function `ζ_p = p/9 + 2 (1 - (2/3)^(p/3))`:
  it is concave, third-order normalised and nondecreasing (`sheLeveque_admissible`,
  `sheLeveque_monotone`) and strictly anomalous at every order `p ≠ 0, 3` (`sheLeveque_lt_k41`,
  `k41_lt_sheLeveque`).  The She–Leveque recurrence, with the normalisations `τ(0) = τ(1) = 0`,
  determines the dissipation exponents `τ(n)` at nonnegative integer orders
  (`sheLevequeTau_unique`); independently, the displayed formula gives *exactly* the exponents of
  the log-Poisson cascade at every real order `p ≥ 0` (`sheLevequeCascade_hasExponents`);
* the **Kolmogorov–Obukhov (K62) log-normal** exponent function `ζ_p = p/3 - μ p (p - 3)/18`:
  it is exactly the exponent function of the cascade with log-normal multipliers
  (`logNormalCascade_hasScalingExponent`).  For `μ > 0` it is concave and third-order normalised,
  but it eventually decreases and is negative for `p > 3 + 6/μ`, so it cannot give the exponents,
  at all orders, of a family whose structure functions stay bounded as `ℓ → 0⁺`
  (`k62_not_exponents_of_moments_bounded`).  This does not preclude the use of the K62 formula
  over a finite range of orders;
* the **β-model** exponent function `ζ_p = p/3 + (3 - D)(1 - p/3)`, `p > 0`: it is exactly the
  exponent function of the cascade whose multipliers vanish with probability `1 - β`, `0 < β ≤ 1`
  (`betaCascade_hasScalingExponent`), with `D = 3 + log_λ β`.

Finally `exists_k41_and_sheLeveque` records that Kolmogorov's exponents and the She–Leveque
exponents are both realised by bounded centred families satisfying the same exact signed
third-moment law.

These are theorems about models.  None of them asserts that solutions of the Navier–Stokes
equations have any of these exponents.
-/

@[expose] public section

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Intermittency

/-! ### The She–Leveque exponents -/

/-- The She–Leveque exponents `ζ_p = p/9 + 2 (1 - (2/3)^(p/3))`. -/
noncomputable def sheLeveque (p : ℝ) : ℝ := p / 9 + 2 * (1 - (2 / 3 : ℝ) ^ (p / 3))

theorem sheLeveque_zero : sheLeveque 0 = 0 := by simp [sheLeveque]

theorem sheLeveque_three : sheLeveque 3 = 1 := by
  rw [sheLeveque, show (3 : ℝ) / 3 = 1 by norm_num, Real.rpow_one]
  norm_num

theorem sheLeveque_concaveOn : ConcaveOn ℝ (Ici 0) sheLeveque := by
  have hconv := convexOn_rpow_left (b := (2 / 3 : ℝ)) (by norm_num)
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hconv.2 (mem_univ (x / 3)) (mem_univ (y / 3)) ha hb hab
  simp only [smul_eq_mul, sheLeveque] at h ⊢
  rw [show (a * x + b * y) / 3 = a * (x / 3) + b * (y / 3) by ring]
  nlinarith [h, hab]

theorem sheLeveque_monotone : Monotone sheLeveque := fun x y hxy => by
  have h : (2 / 3 : ℝ) ^ (y / 3) ≤ (2 / 3 : ℝ) ^ (x / 3) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  simp only [sheLeveque]
  linarith

/-- The She–Leveque exponent function is concave, vanishes at `0` and satisfies `ζ_3 = 1`. -/
theorem sheLeveque_admissible : Admissible sheLeveque :=
  ⟨sheLeveque_concaveOn, sheLeveque_zero, sheLeveque_three⟩

/-- Above order three the She–Leveque exponents are strictly below Kolmogorov's. -/
theorem sheLeveque_lt_k41 {p : ℝ} (hp : 3 < p) : sheLeveque p < p / 3 := by
  have h := one_add_mul_self_lt_rpow_one_add (s := -1 / 3) (by norm_num) (by norm_num)
    (show 1 < p / 3 by linarith)
  rw [show (1 : ℝ) + -1 / 3 = 2 / 3 by norm_num] at h
  simp only [sheLeveque]
  linarith

/-- For `0 < p < 3` the She–Leveque exponent is strictly above Kolmogorov's; in particular
`ζ_2 > 2/3`. -/
theorem k41_lt_sheLeveque {p : ℝ} (hp0 : 0 < p) (hp3 : p < 3) : p / 3 < sheLeveque p := by
  have h := rpow_one_add_lt_one_add_mul_self (s := -1 / 3) (by norm_num) (by norm_num)
    (show 0 < p / 3 by positivity) (show p / 3 < 1 by linarith)
  rw [show (1 : ℝ) + -1 / 3 = 2 / 3 by norm_num] at h
  simp only [sheLeveque]
  linarith

/-- The She–Leveque exponents are intermittent: `ζ_4 < 2 ζ_2`. -/
theorem sheLeveque_four_lt : sheLeveque 4 < 2 * sheLeveque 2 := by
  have h1 := sheLeveque_lt_k41 (p := 4) (by norm_num)
  have h2 := k41_lt_sheLeveque (p := 2) (by norm_num) (by norm_num)
  linarith

/-- The dissipation exponents of She and Leveque, `τ(q) = -(2/3) q + 2 (1 - (2/3)^q)`. -/
noncomputable def sheLevequeTau (q : ℝ) : ℝ := -(2 / 3) * q + 2 * (1 - (2 / 3 : ℝ) ^ q)

/-- Refined similarity: `ζ_p = p/3 + τ(p/3)`. -/
theorem sheLeveque_eq (p : ℝ) : sheLeveque p = p / 3 + sheLevequeTau (p / 3) := by
  simp only [sheLeveque, sheLevequeTau]
  ring

/-- **The She–Leveque hierarchy.**  The exponents `τ(q)` satisfy the recursion
`τ(q+2) - (1 + β) τ(q+1) + β τ(q) + (2/3)(1 - β) = 0` with `β = 2/3`. -/
theorem sheLevequeTau_recursion (q : ℝ) :
    sheLevequeTau (q + 2) - (1 + 2 / 3) * sheLevequeTau (q + 1) + 2 / 3 * sheLevequeTau q +
      2 / 3 * (1 - 2 / 3) = 0 := by
  have h1 : (2 / 3 : ℝ) ^ (q + 1) = (2 / 3 : ℝ) ^ q * (2 / 3) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have h2 : (2 / 3 : ℝ) ^ (q + 2) = (2 / 3 : ℝ) ^ q * (4 / 9) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_two]
    norm_num
  simp only [sheLevequeTau, h1, h2]
  ring

/-- **The recurrence determines the dissipation exponents at integer orders.**  A sequence
satisfying the She–Leveque recurrence with `t 0 = 0` (normalisation) and `t 1 = 0` (conservation
of the mean dissipation) is the She–Leveque sequence `τ(n)`.  Through `sheLeveque_eq` this fixes
the velocity exponents at the orders `p = 3 n`.  The recurrence alone does not determine a
real-order interpolation (adding `sin (2 π q)` to `τ q` preserves it); the real-order formula is
obtained independently from the log-Poisson cascade. -/
theorem sheLevequeTau_unique {t : ℕ → ℝ} (h0 : t 0 = 0) (h1 : t 1 = 0)
    (hrec : ∀ n, t (n + 2) - (1 + 2 / 3) * t (n + 1) + 2 / 3 * t n + 2 / 3 * (1 - 2 / 3) = 0)
    (n : ℕ) : t n = sheLevequeTau n := by
  have key : ∀ n : ℕ, t n = sheLevequeTau n ∧ t (n + 1) = sheLevequeTau ((n + 1 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · norm_num [h0, sheLevequeTau]
      · norm_num [h1, sheLevequeTau]
    | succ n ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨ih1, ?_⟩
      have hr : t (n + 1 + 1) - (1 + 2 / 3) * t (n + 1) + 2 / 3 * t n + 2 / 3 * (1 - 2 / 3) = 0 :=
        hrec n
      have hs := sheLevequeTau_recursion (n : ℝ)
      have e1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
      have e2 : ((n + 1 + 1 : ℕ) : ℝ) = (n : ℝ) + 2 := by
        rw [Nat.cast_succ, Nat.cast_succ]
        ring
      rw [e1] at ih1
      rw [e2]
      linarith
  exact (key n).1

/-! ### The Kolmogorov–Obukhov log-normal exponents -/

/-- The K62 exponents with intermittency parameter `μ`: `ζ_p = p/3 - μ p (p - 3)/18`. -/
noncomputable def k62 (μ p : ℝ) : ℝ := p / 3 - μ / 18 * p * (p - 3)

theorem k62_zero (μ : ℝ) : k62 μ 0 = 0 := by simp [k62]

theorem k62_three (μ : ℝ) : k62 μ 3 = 1 := by norm_num [k62]

theorem k62_concaveOn {μ : ℝ} (hμ : 0 ≤ μ) : ConcaveOn ℝ (Ici 0) (k62 μ) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simp only [smul_eq_mul, k62]
  nlinarith [mul_nonneg (mul_nonneg hμ (mul_nonneg ha hb)) (sq_nonneg (x - y))]

theorem k62_admissible {μ : ℝ} (hμ : 0 ≤ μ) : Admissible (k62 μ) :=
  ⟨k62_concaveOn hμ, k62_zero μ, k62_three μ⟩

/-- The K62 exponents are negative at large orders. -/
theorem k62_neg {μ p : ℝ} (hμ : 0 < μ) (hp : 3 + 6 / μ < p) : k62 μ p < 0 := by
  have h6 : 0 < 6 / μ := by positivity
  have hp0 : 0 < p := by linarith
  have h1 : 6 < (p - 3) * μ := (div_lt_iff₀ hμ).mp (by linarith)
  simp only [k62]
  nlinarith [mul_pos hp0 (sub_pos.mpr h1)]

/-- The K62 exponent function is not monotone. -/
theorem k62_not_monotoneOn {μ : ℝ} (hμ : 0 < μ) : ¬ MonotoneOn (k62 μ) (Ici 0) := by
  intro h
  have h6 : 0 < 6 / μ := by positivity
  have h1 := h (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3))
    (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ 4 + 6 / μ)) (by linarith : (3 : ℝ) ≤ 4 + 6 / μ)
  rw [k62_three] at h1
  have h2 := k62_neg hμ (show 3 + 6 / μ < 4 + 6 / μ by linarith)
  linarith

/-- **The log-normal exponents are incompatible with bounded moments.**  For `μ > 0`, no family of
random variables whose structure functions of every order stay bounded at small scales can have
the K62 exponents at every order.  (This is Frisch's objection; it is an objection to the
unrestricted extrapolation of the formula to all orders.) -/
theorem k62_not_exponents_of_moments_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hX : HasExponents P X (k62 μ)) :
    ¬ ∀ p : ℝ, 0 ≤ p → ∃ C, ∀ᶠ ℓ in 𝓝[>] 0, structureFunction P X p ℓ ≤ C :=
  fun hbdd => k62_not_monotoneOn hμ (hX.monotoneOn_of_moments_bounded hbdd)

/-- In particular, for `μ > 0` the K62 formula is not the exponent function of any uniformly
bounded family. -/
theorem k62_not_exponents_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {μ M : ℝ} (hμ : 0 < μ)
    (hX : HasExponents P X (k62 μ)) : ¬ ∀ᶠ ℓ in 𝓝[>] 0, ∀ᵐ ω ∂P, |X ℓ ω| ≤ M :=
  fun hbdd => k62_not_monotoneOn hμ (hX.monotoneOn_of_bounded hbdd)

/-- The law of the log-normal multiplier `W = exp (g - v/2)` with `g` Gaussian of variance `v`
(so that `E W = 1`). -/
noncomputable def logNormalLaw (v : ℝ≥0) : Measure ℝ :=
  (gaussianReal 0 v).map (fun g => Real.exp (g - v / 2))

instance (v : ℝ≥0) : IsProbabilityMeasure (logNormalLaw v) := by
  unfold logNormalLaw
  infer_instance

/-- Moments of the log-normal multiplier: `E W^q = exp (v q (q - 1) / 2)`. -/
theorem integral_logNormalLaw (v : ℝ≥0) (q : ℝ) :
    ∫ w, |w| ^ q ∂logNormalLaw v = Real.exp (v * q * (q - 1) / 2) := by
  rw [logNormalLaw, integral_map (by fun_prop) (measurable_abs_rpow q).aestronglyMeasurable]
  have h : ∀ g : ℝ, |Real.exp (g - v / 2)| ^ q = Real.exp (-(v * q / 2)) * Real.exp (q * g) := by
    intro g
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  simp only [h]
  rw [integral_const_mul]
  have hm := mgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 v)) q
  simp only [mgf, id_eq] at hm
  rw [hm, ← Real.exp_add]
  congr 1
  ring

/-- **The K62 formula gives the exponents of the log-normal cascade**, with intermittency parameter
`μ = v / log lam`. -/
theorem logNormalCascade_hasScalingExponent (v : ℝ≥0) {lam : ℝ} (hlam : 1 < lam) (p : ℝ) :
    HasScalingExponent
      (structureFunction (iidMeasure (logNormalLaw v)) (cascadeIncrement lam coordinate) p)
      (k62 (v / Real.log lam) p) := by
  have hm := integral_logNormalLaw v (p / 3)
  have h := canonicalCascade_hasScalingExponent (logNormalLaw v) hlam (p := p)
    (by rw [hm]; exact Real.exp_pos _)
  rw [hm, Real.log_exp] at h
  convert h using 1
  have hL : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  simp only [k62]
  field_simp
  ring

/-! ### The β-model -/

/-- The β-model exponents with parameter `D`: `ζ_p = p/3 + (3 - D)(1 - p/3)` for `p ≠ 0`, and
`ζ_0 = 0`.  The value at `p = 0` is forced by `S_0 = 1`; for `D < 3` the exponent function is
discontinuous there, `ζ_p → 3 - D` as `p ↓ 0`.  The formula is used for `p > 0`. -/
noncomputable def betaModel (D p : ℝ) : ℝ := if p = 0 then 0 else p / 3 + (3 - D) * (1 - p / 3)

theorem betaModel_zero (D : ℝ) : betaModel D 0 = 0 := by simp [betaModel]

theorem betaModel_three (D : ℝ) : betaModel D 3 = 1 := by norm_num [betaModel]

/-- The multiplier law of the β-model: `W = 1/β` with probability `β` and `W = 0` otherwise. -/
noncomputable def betaLaw (β : ℝ) : Measure ℝ :=
  ENNReal.ofReal β • Measure.dirac β⁻¹ + ENNReal.ofReal (1 - β) • Measure.dirac 0

theorem isProbabilityMeasure_betaLaw {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    IsProbabilityMeasure (betaLaw β) := by
  refine ⟨?_⟩
  simp only [betaLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
  simp

/-- Moments of the β-model multiplier: `E W^q = β^(1 - q)` for `q > 0`.  (For `q < 0` the
conventional moment is infinite when `β < 1`, because of the atom at zero.) -/
theorem integral_betaLaw {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) {q : ℝ} (hq : 0 < q) :
    ∫ w, |w| ^ q ∂betaLaw β = β ^ (1 - q) := by
  have hint : ∀ a : ℝ, Integrable (fun w : ℝ => |w| ^ q) (Measure.dirac a) := fun a =>
    integrable_dirac (by simp)
  rw [betaLaw, integral_add_measure ((hint _).smul_measure ENNReal.ofReal_ne_top)
      ((hint _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_ofReal hβ0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hβ1),
    smul_eq_mul, abs_zero, Real.zero_rpow hq.ne', mul_zero, add_zero]
  rw [abs_of_pos (inv_pos.mpr hβ0), Real.inv_rpow hβ0.le, Real.rpow_sub hβ0, Real.rpow_one,
    div_eq_mul_inv]

/-- **The β-model formula gives the exponents of the cascade with "on–off" multipliers**, for
`0 < β ≤ 1`, `lam > 1` and `p > 0`, with `D = 3 + log β / log lam`, i.e. `β = lam^(D - 3)`.
(Reading `D` as a dimension in three-dimensional space additionally requires `β ≥ lam^(-3)`.) -/
theorem betaCascade_hasScalingExponent {β lam : ℝ} [IsProbabilityMeasure (betaLaw β)]
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hlam : 1 < lam) {p : ℝ} (hp : 0 < p) :
    HasScalingExponent
      (structureFunction (iidMeasure (betaLaw β)) (cascadeIncrement lam coordinate) p)
      (betaModel (3 + Real.log β / Real.log lam) p) := by
  have hq : 0 < p / 3 := by positivity
  have hm := integral_betaLaw hβ0 hβ1 hq
  have h := canonicalCascade_hasScalingExponent (betaLaw β) hlam (p := p)
    (by rw [hm]; exact Real.rpow_pos_of_pos hβ0 _)
  rw [hm, Real.log_rpow hβ0] at h
  convert h using 1
  simp only [betaModel, hp.ne', ↓reduceIte]
  ring

/-! ### The log-Poisson cascade and the She–Leveque exponents -/

/-- The law of the log-Poisson multiplier `W = c β^N` with `N` Poisson of parameter `r`. -/
noncomputable def logPoissonLaw (c β : ℝ) (r : ℝ≥0) : Measure ℝ :=
  (poissonMeasure r).map (fun n : ℕ => c * β ^ n)

instance (c β : ℝ) (r : ℝ≥0) : IsProbabilityMeasure (logPoissonLaw c β r) := by
  unfold logPoissonLaw
  infer_instance

/-- Moments of the log-Poisson multiplier: `E W^q = c^q exp (r (β^q - 1))`. -/
theorem integral_logPoissonLaw {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (r : ℝ≥0) (q : ℝ) :
    ∫ w, |w| ^ q ∂logPoissonLaw c β r = c ^ q * Real.exp (r * (β ^ q - 1)) := by
  have hexp : ∀ x : ℝ, ∑' n : ℕ, x ^ n / (n.factorial : ℝ) = Real.exp x := fun x => by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hterm : ∀ n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
      |c * β ^ n| ^ q = c ^ q * Real.exp (-(r : ℝ)) *
        (((r : ℝ) * β ^ q) ^ n / (n.factorial : ℝ)) := by
    intro n
    have hβn : (β ^ n) ^ q = (β ^ q) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le, mul_comm, Real.rpow_mul hβ.le,
        Real.rpow_natCast]
    rw [abs_of_pos (by positivity), Real.mul_rpow hc.le (by positivity), hβn, mul_pow]
    ring
  rw [logPoissonLaw, integral_map Measurable.of_discrete.aemeasurable
    (measurable_abs_rpow q).aestronglyMeasurable, integral_poissonMeasure]
  simp only [smul_eq_mul, hterm]
  rw [tsum_mul_left, hexp, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The multiplier law of the She–Leveque (log-Poisson) cascade with scale ratio `lam > 1`:
`W = lam^(2/3) (2/3)^N` with `N` Poisson of parameter `2 log lam`.  (For `0 < lam ≤ 1` the
Poisson parameter is truncated to `0`; the moment and exponent theorems assume `1 < lam`.) -/
noncomputable def sheLevequeLaw (lam : ℝ) : Measure ℝ :=
  logPoissonLaw (lam ^ (2 / 3 : ℝ)) (2 / 3) (2 * Real.log lam).toNNReal

instance (lam : ℝ) : IsProbabilityMeasure (sheLevequeLaw lam) := by
  unfold sheLevequeLaw
  infer_instance

/-- Moments of the She–Leveque multiplier: `E W^q = lam^((2/3) q + 2 ((2/3)^q - 1))`. -/
theorem integral_sheLevequeLaw {lam : ℝ} (hlam : 1 < lam) (q : ℝ) :
    ∫ w, |w| ^ q ∂sheLevequeLaw lam = lam ^ (2 / 3 * q + 2 * ((2 / 3 : ℝ) ^ q - 1)) := by
  have hlam0 : 0 < lam := by linarith
  have hL : 0 ≤ 2 * Real.log lam := by
    have := Real.log_pos hlam
    linarith
  rw [sheLevequeLaw, integral_logPoissonLaw (Real.rpow_pos_of_pos hlam0 _) (by norm_num),
    Real.coe_toNNReal _ hL, ← Real.rpow_mul hlam0.le, Real.rpow_add hlam0,
    Real.rpow_def_of_pos hlam0 (2 * ((2 / 3 : ℝ) ^ q - 1))]
  congr 2
  ring

/-- The She–Leveque multiplier conserves the mean dissipation: `E W = 1`. -/
theorem integral_sheLevequeLaw_one {lam : ℝ} (hlam : 1 < lam) :
    ∫ w, |w| ∂sheLevequeLaw lam = 1 := by
  have h := integral_sheLevequeLaw hlam 1
  simp only [Real.rpow_one] at h
  rw [h, show (2 / 3 * 1 + 2 * (2 / 3 - 1) : ℝ) = 0 by norm_num, Real.rpow_zero]

/-- **The She–Leveque formula gives the exponents of the log-Poisson cascade.** -/
theorem sheLevequeCascade_hasScalingExponent {lam : ℝ} (hlam : 1 < lam) (p : ℝ) :
    HasScalingExponent
      (structureFunction (iidMeasure (sheLevequeLaw lam)) (cascadeIncrement lam coordinate) p)
      (sheLeveque p) := by
  have hlam0 : 0 < lam := by linarith
  have hm := integral_sheLevequeLaw hlam (p / 3)
  have h := canonicalCascade_hasScalingExponent (sheLevequeLaw lam) hlam (p := p)
    (by rw [hm]; exact Real.rpow_pos_of_pos hlam0 _)
  rw [hm, Real.log_rpow hlam0] at h
  convert h using 1
  have hL : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  simp only [sheLeveque]
  field_simp
  ring

/-- The log-Poisson cascade is a family with exponents, and its exponent function is exactly the
She–Leveque formula, at every real order `p ≥ 0`. -/
theorem sheLevequeCascade_hasExponents {lam : ℝ} (hlam : 1 < lam) :
    HasExponents (iidMeasure (sheLevequeLaw lam)) (cascadeIncrement lam coordinate)
      sheLeveque := by
  have hlam0 : 0 < lam := by linarith
  have h := canonicalCascade_hasExponents (sheLevequeLaw lam) hlam (fun q _ => by
    rw [integral_sheLevequeLaw hlam]
    exact Real.rpow_pos_of_pos hlam0 _)
  convert h using 1
  funext p
  have hL : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
  rw [integral_sheLevequeLaw hlam, Real.log_rpow hlam0]
  simp only [sheLeveque]
  field_simp
  ring

/-! ### The flux law does not select the exponents -/

/-- **Kolmogorov's exponents and the She–Leveque exponents are both compatible with the same
prescribed signed third moment.**  For every `ε > 0` there are two uniformly bounded, centred
families of random variables on the same probability space, both satisfying
`E (X_ℓ)³ = -(4/5) ε ℓ` exactly for every
`0 < ℓ < 1`, one with the exponents `p / 3` and the other with the She–Leveque exponents.  (The
families are indexed by the scale; no representation as increments of a velocity field is
asserted.)  The two exponent functions differ: `ζ_2` is `2/3` for the first and strictly larger
for the second. -/
theorem exists_k41_and_sheLeveque {ε : ℝ} (hε : 0 < ε) :
    ∃ (X Y : ℝ → ℝ × ℝ → ℝ) (M : ℝ),
      HasExponents squareMeasure X k41 ∧ HasExponents squareMeasure Y sheLeveque ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∀ ω, |X ℓ ω| ≤ M ∧ |Y ℓ ω| ≤ M) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ∂squareMeasure = 0 ∧
        ∫ ω, Y ℓ ω ∂squareMeasure = 0) ∧
      (∀ ℓ, 0 < ℓ → ℓ < 1 → ∫ ω, X ℓ ω ^ 3 ∂squareMeasure = -(4 / 5) * ε * ℓ ∧
        ∫ ω, Y ℓ ω ^ 3 ∂squareMeasure = -(4 / 5) * ε * ℓ) ∧
      k41 2 < sheLeveque 2 := by
  obtain ⟨X, M₁, hX, hXb, hXm, hXf⟩ := exists_realization_fourFifths k41_admissible.concave
    (k41_monotone.monotoneOn _) k41_admissible.zero k41_admissible.three.le hε
  obtain ⟨Y, M₂, hY, hYb, hYm, hYf⟩ := exists_realization_fourFifths sheLeveque_admissible.concave
    (sheLeveque_monotone.monotoneOn _) sheLeveque_admissible.zero sheLeveque_admissible.three.le hε
  refine ⟨X, Y, max M₁ M₂, hX, hY, fun ℓ h1 h2 ω => ⟨(hXb ℓ h1 h2 ω).trans (le_max_left _ _),
    (hYb ℓ h1 h2 ω).trans (le_max_right _ _)⟩, fun ℓ h1 h2 => ⟨hXm ℓ h1 h2, hYm ℓ h1 h2⟩,
    fun ℓ h1 h2 => ⟨hXf ℓ h1 h2, hYf ℓ h1 h2⟩, ?_⟩
  have := k41_lt_sheLeveque (p := 2) (by norm_num) (by norm_num)
  simpa [k41] using this

end Intermittency
