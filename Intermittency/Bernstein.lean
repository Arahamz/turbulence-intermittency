/-
Intermittency/Bernstein.lean

Exact power laws with unit prefactors: their exponent functions are exactly the Bernstein
functions; a bounded centred family with a prescribed signed third moment; examples.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Realization
public import Intermittency.Models
public import Intermittency.Hausdorff

/-!
# Exact power laws with unit prefactors and Bernstein functions

This file formalises Proposition 3.9 of the manuscript (unit prefactors) and the remarks that
follow its proof.

A function `ζ` is a *Bernstein function* on `(0, ∞)` (`IsBernstein`) if it is infinitely
differentiable there, nonnegative, and `(-1)^(n-1) ζ^(n) ≥ 0` for every `n ≥ 1`.  A function `g` is
*completely monotone* (`IsCompletelyMonotone`) if `(-1)^n g^(n) ≥ 0` on `(0, ∞)` for every `n ≥ 0`.
A probability measure `ν` is a *unit power law* for `ζ` at the separation `ℓ` (`IsUnitPowerLaw`)
if it is carried by `[0, 1]` and `∫ y^p dν = ℓ^(ζ p)` for every `p > 0`: it is the law of a
variable `Y_ℓ` with values in `[0, 1]` and `E Y_ℓ^p = ℓ^(ζ p)`.

## Main results

* `exists_unitPowerLaw_iff` (Proposition 3.9(a)): unit power laws exist at every separation
  `0 < ℓ < 1` if and only if `ζ` is a Bernstein function.  `exists_variable_unitPowerLaw_iff`
  states the same for random variables on a probability space.
* `isBernstein_iff_forall_isCompletelyMonotone_exp`: for `ζ ≥ 0` on `(0, ∞)`, `exp (c ζ)` is
  completely monotone for every `c < 0` if and only if `ζ` is a Bernstein function.  The two
  directions are `IsBernstein.isCompletelyMonotone_exp` and
  `isBernstein_of_forall_isCompletelyMonotone_exp`.
* `IsBernstein.measureReal_Ioi`: a Bernstein function has a limit `ζ(0+) = a ≥ 0` at `0⁺`, and
  `P(Y_ℓ > 0) = ℓ^a` for every unit power law.
* `exists_unitPowerLaw_family` (Proposition 3.9(b)): if `ζ` is a Bernstein function with
  `ζ 3 ≤ 1` and `c > 0`, one probability space carries a family `X_ℓ`, `0 < ℓ < 1`, with
  `|X_ℓ| ≤ 2 (c/2)^(1/3)`, `E X_ℓ = 0`, `E X_ℓ³ = -c ℓ` and
  `E |X_ℓ|^p = (c/2)^(p/3) ((2^p + 2)/3) ℓ^(ζ p)` for all `p > 0`.
  `exists_unitPowerLaw_family_hasExponents` records that this family has the exponents `ζ`.
* Examples: the exponents of Kolmogorov, of the β-model with `2 ≤ D ≤ 3` and of She and Leveque
  are Bernstein functions with `ζ 3 = 1` (`isBernstein_models`).  The log-normal exponents with
  `μ > 0` and every exponent function that is not differentiable at a positive order, such as
  `min p 1`, are not.  For She and Leveque the amplitude `ℓ^(1/9) (2/3)^(N/3)`, with `N` Poisson
  of mean `2 |log ℓ|`, is a unit power law (`isUnitPowerLaw_sheLeveque`).  Unit power laws are
  multiplicative in the separation (`IsUnitPowerLaw.eq_map_mul`); this is the convolution property
  of the manuscript in multiplicative form.

## Proof

*Only if.*  For a law `ν` on `[0, 1]`, the function `p ↦ ∫ y^p dν` is, on `p > 0`, the
moment-generating function of `log y` under `ν` restricted to `(0, 1]`.  It is therefore smooth,
its `n`-th derivative is `∫ (log y)^n y^p dν`, and it is completely monotone.  Hence `exp (c ζ)` is
completely monotone for every `c < 0`, and `ζ ≥ 0` because `∫ y^p dν ≤ 1`.  The rest of the
argument uses only these two facts (`isBernstein_of_forall_isCompletelyMonotone_exp`).  First,
`ζ = -log (exp (-ζ))` is smooth.  The derivatives expand as
`(d/dp)^n exp (c ζ) = exp (c ζ) ∑_k c^k a_{n,k}`, with coefficients `a_{n,k}` that do not depend
on `c`, `a_{n,0} = 0` and `a_{n,1} = ζ^(n)` for `n ≥ 1`.  Dividing by `c` and letting `c → 0⁻`
gives `(-1)^(n-1) ζ^(n) ≥ 0`.

*If.*  By the Leibniz rule, `g = exp (c ζ)` is completely monotone for `c ≤ 0`, so its iterated
differences are nonnegative.  For each `N` the Hausdorff moment theorem gives a law on `[0, 1]`
with the moments `1, g(2^(-N)), g(2 · 2^(-N)), …`.  By uniqueness, the image of the `N`-th law
under `x ↦ x^(2^N)` is the law obtained for `N = 0`, which therefore has the moments `g(q)` at
every dyadic `q > 0`.  Dominated convergence extends this to every `p > 0`.

The Hausdorff moment theorem on `[0, 1]` is imported: the iterated differences `negDiff`,
uniqueness `measure_eq_of_integral_pow_eq` and existence
`exists_probabilityMeasure_integral_pow_eq`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory ProbabilityTheory

namespace Intermittency

section Smooth

open scoped ContDiff

/-! ### Definitions -/

/-- A Bernstein function on `(0, ∞)`: smooth, nonnegative, with `(-1)^(n-1) ζ^(n) ≥ 0` for
`n ≥ 1`. -/
def IsBernstein (ζ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ ζ (Ioi 0) ∧ (∀ p, 0 < p → 0 ≤ ζ p) ∧
    ∀ n : ℕ, ∀ p, 0 < p → 0 ≤ (-1) ^ n * iteratedDeriv (n + 1) ζ p

/-- A completely monotone function on `(0, ∞)`. -/
def IsCompletelyMonotone (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g (Ioi 0) ∧ ∀ n : ℕ, ∀ p, 0 < p → 0 ≤ (-1) ^ n * iteratedDeriv n g p

/-- `ν` is the law of a `[0,1]`-valued variable `Y` with `E Y^p = ℓ^(ζ p)` for all `p > 0`. -/
def IsUnitPowerLaw (ζ : ℝ → ℝ) (ℓ : ℝ) (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν (Icc 0 1)ᶜ = 0 ∧ ∀ p, 0 < p → ∫ y, y ^ p ∂ν = ℓ ^ ζ p

/-! ### Smoothness on the open half-line -/

/-- The derivative of a function that is smooth on `(0, ∞)` is smooth there. -/
theorem contDiffOn_deriv_Ioi {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (deriv f) (Ioi 0) :=
  ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hf).2

/-- The iterated derivatives of a function that is smooth on `(0, ∞)` are smooth there. -/
theorem contDiffOn_iteratedDeriv_Ioi {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) (Ioi 0) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact contDiffOn_deriv_Ioi ih

/-- A function that is smooth on `(0, ∞)` is differentiable at every `p > 0`. -/
theorem differentiableAt_of_contDiffOn_Ioi {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {p : ℝ}
    (hp : 0 < p) : DifferentiableAt ℝ f p :=
  (hf.contDiffAt (isOpen_Ioi.mem_nhds hp)).differentiableAt (by simp)

/-- A function that is smooth on `(0, ∞)` is `C^n` at every `p > 0`. -/
theorem contDiffAt_of_contDiffOn_Ioi {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {p : ℝ}
    (hp : 0 < p) (n : ℕ) : ContDiffAt ℝ n f p :=
  (hf.contDiffAt (isOpen_Ioi.mem_nhds hp)).of_le (by exact_mod_cast le_top)

/-- A function that is smooth on `(0, ∞)` is continuous at every `p > 0`. -/
theorem continuousAt_of_contDiffOn_Ioi {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {p : ℝ}
    (hp : 0 < p) : ContinuousAt f p :=
  (differentiableAt_of_contDiffOn_Ioi hf hp).continuousAt

/-! ### Elementary properties -/

/-- Complete monotonicity only depends on the values on `(0, ∞)`. -/
theorem IsCompletelyMonotone.congr {f g : ℝ → ℝ} (hf : IsCompletelyMonotone f)
    (hfg : EqOn f g (Ioi 0)) : IsCompletelyMonotone g := by
  refine ⟨hf.1.congr fun x hx => (hfg hx).symm, fun n p hp => ?_⟩
  rw [← hfg.iteratedDeriv_of_isOpen isOpen_Ioi n hp]
  exact hf.2 n p hp

/-- Being a Bernstein function only depends on the values on `(0, ∞)`. -/
theorem IsBernstein.congr {f g : ℝ → ℝ} (hf : IsBernstein f) (hfg : EqOn f g (Ioi 0)) :
    IsBernstein g := by
  refine ⟨hf.1.congr fun x hx => (hfg hx).symm, fun p hp => ?_, fun n p hp => ?_⟩
  · rw [← hfg hp]
    exact hf.2.1 p hp
  · rw [← hfg.iteratedDeriv_of_isOpen isOpen_Ioi (n + 1) hp]
    exact hf.2.2 n p hp

/-- A completely monotone function is nonnegative on `(0, ∞)`. -/
theorem IsCompletelyMonotone.nonneg {g : ℝ → ℝ} (hg : IsCompletelyMonotone g) {x : ℝ}
    (hx : 0 < x) : 0 ≤ g x := by
  simpa using hg.2 0 x hx

/-- Each function `(-1)^n g^(n)` of a completely monotone `g` is nonincreasing on `(0, ∞)`. -/
theorem IsCompletelyMonotone.antitoneOn {g : ℝ → ℝ} (hg : IsCompletelyMonotone g) (n : ℕ) :
    AntitoneOn (fun x => (-1) ^ n * iteratedDeriv n g x) (Ioi 0) := by
  have hd := contDiffOn_iteratedDeriv_Ioi hg.1 n
  have hdiff : DifferentiableOn ℝ (iteratedDeriv n g) (Ioi 0) := hd.differentiableOn (by simp)
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (hdiff.const_mul _).continuousOn ?_ ?_
  · rw [interior_Ioi]
    exact hdiff.const_mul _
  · intro x hx
    rw [interior_Ioi] at hx
    rw [deriv_const_mul_field, ← iteratedDeriv_succ]
    have h := hg.2 (n + 1) x hx
    rw [pow_succ] at h
    linarith

/-- If `g` is completely monotone and `h ≥ 0`, so is `x ↦ g x - g (x + h)`. -/
theorem IsCompletelyMonotone.sub_shift {g : ℝ → ℝ} (hg : IsCompletelyMonotone g) {h : ℝ}
    (hh : 0 ≤ h) : IsCompletelyMonotone (fun x => g x - g (x + h)) := by
  have hshift : ContDiffOn ℝ ∞ (fun x => g (x + h)) (Ioi 0) :=
    hg.1.comp (contDiffOn_id.add contDiffOn_const) fun x hx => by
      simp only [mem_Ioi] at hx ⊢
      linarith
  refine ⟨hg.1.sub hshift, fun n x hx => ?_⟩
  have hxh : 0 < x + h := by linarith
  rw [iteratedDeriv_fun_sub (contDiffAt_of_contDiffOn_Ioi hg.1 hx n)
    (contDiffAt_of_contDiffOn_Ioi hshift hx n), iteratedDeriv_comp_add_const]
  have h1 := hg.antitoneOn n (mem_Ioi.mpr hx) (mem_Ioi.mpr hxh) (by linarith)
  simp only at h1
  linarith

/-! ### Iterated differences -/

/-- The iterated difference of order `0` is the sequence itself. -/
theorem negDiff_zero (m : ℕ → ℝ) (k : ℕ) : negDiff m 0 k = m k := by
  simp [negDiff]

/-- The recursion `∇^(j+1) m (k) = ∇^j m (k) - ∇^j m (k + 1)` for the iterated differences. -/
theorem negDiff_succ (m : ℕ → ℝ) (j k : ℕ) :
    negDiff m (j + 1) k = negDiff m j k - negDiff m j (k + 1) := by
  unfold negDiff
  have h1 : ∑ i ∈ Finset.range (j + 1 + 1), (-1 : ℝ) ^ i * ((j + 1).choose i : ℝ) * m (k + i) =
      ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * m (k + (i + 1)) + m k := by
    rw [Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * ((j + 1).choose i : ℝ) * m (k + i))]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
  have h2 : ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * m (k + i) =
      ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ (i + 1) * (j.choose (i + 1) : ℝ) * m (k + (i + 1)) + m k := by
    rw [Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * (j.choose i : ℝ) * m (k + i)),
      Finset.sum_range_succ (fun i => (-1 : ℝ) ^ (i + 1) * (j.choose (i + 1) : ℝ) *
        m (k + (i + 1)))]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero,
      Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul]
  have h3 : ∀ i ∈ Finset.range (j + 1),
      (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * m (k + (i + 1)) =
        (-1 : ℝ) ^ (i + 1) * (j.choose (i + 1) : ℝ) * m (k + (i + 1)) -
          (-1 : ℝ) ^ i * (j.choose i : ℝ) * m (k + 1 + i) := by
    intro i _
    rw [Nat.choose_succ_succ', Nat.cast_add, show k + 1 + i = k + (i + 1) by ring, pow_succ]
    ring
  rw [h1, h2, Finset.sum_congr rfl h3, Finset.sum_sub_distrib]
  ring

/-- The iterated differences are additive in the sequence. -/
theorem negDiff_sub (m m' : ℕ → ℝ) (j k : ℕ) :
    negDiff (fun i => m i - m' i) j k = negDiff m j k - negDiff m' j k := by
  simp only [negDiff, mul_sub, Finset.sum_sub_distrib]

/-- Shifting the base point of an iterated difference shifts the sequence. -/
theorem negDiff_shift (m : ℕ → ℝ) (j k : ℕ) :
    negDiff m j (k + 1) = negDiff (fun i => m (i + 1)) j k := by
  simp only [negDiff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show k + 1 + i = k + i + 1 by ring]

/-- Iterated differences only depend on the terms that they involve. -/
theorem negDiff_congr {m m' : ℕ → ℝ} {j k k' : ℕ} (h : ∀ i ≤ j, m (k + i) = m' (k' + i)) :
    negDiff m j k = negDiff m' j k' := by
  simp only [negDiff]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- The iterated differences `∑_{i ≤ j} (-1)^i C(j, i) g (x + i h)` of a completely monotone
function are nonnegative for `x > 0` and `h ≥ 0`. -/
theorem IsCompletelyMonotone.negDiff_nonneg {g : ℝ → ℝ} (hg : IsCompletelyMonotone g) {h : ℝ}
    (hh : 0 ≤ h) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ negDiff (fun i => g (x + i * h)) j 0 := by
  induction j generalizing g with
  | zero => simpa [negDiff_zero] using hg.nonneg hx
  | succ j ih =>
    have key : negDiff (fun i => g (x + i * h)) (j + 1) 0 =
        negDiff (fun i => g (x + i * h) - g (x + i * h + h)) j 0 := by
      rw [negDiff_succ, negDiff_shift, ← negDiff_sub]
      refine negDiff_congr fun i _ => ?_
      push_cast
      ring_nf
    rw [key]
    exact ih (hg.sub_shift hh)

/-! ### Bernstein functions give completely monotone exponentials -/

/-- **Step 1 of the "if" direction.**  If `ζ` is a Bernstein function and `c ≤ 0`, then
`p ↦ exp (c ζ p)` is completely monotone: by the Leibniz rule,
`(-1)^(n+1) g^(n+1) = (-c) ∑_i C(n, i) [(-1)^i ζ^(i+1)] [(-1)^(n-i) g^(n-i)]`. -/
theorem IsBernstein.isCompletelyMonotone_exp {ζ : ℝ → ℝ} (hζ : IsBernstein ζ) {c : ℝ}
    (hc : c ≤ 0) : IsCompletelyMonotone (fun p => Real.exp (c * ζ p)) := by
  set G : ℝ → ℝ := fun p => Real.exp (c * ζ p) with hG
  have hGs : ContDiffOn ℝ ∞ G (Ioi 0) := (contDiffOn_const.mul hζ.1).exp
  have hζ's : ContDiffOn ℝ ∞ (deriv ζ) (Ioi 0) := contDiffOn_deriv_Ioi hζ.1
  have hderiv : EqOn (deriv G) (fun q => c * (deriv ζ q * G q)) (Ioi 0) := by
    intro q hq
    have h1 : HasDerivAt ζ (deriv ζ q) q :=
      (differentiableAt_of_contDiffOn_Ioi hζ.1 hq).hasDerivAt
    rw [((h1.const_mul c).exp).deriv]
    simp only [hG]
    ring
  refine ⟨hGs, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    rcases n with _ | n
    · simpa [hG] using (Real.exp_pos _).le
    · rw [iteratedDeriv_succ', hderiv.iteratedDeriv_of_isOpen isOpen_Ioi n hp,
        iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_mul (contDiffAt_of_contDiffOn_Ioi hζ's hp n)
          (contDiffAt_of_contDiffOn_Ioi hGs hp n), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_nonneg fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : 0 ≤ (-1) ^ i * iteratedDeriv i (deriv ζ) p := by
        rw [← iteratedDeriv_succ']
        exact hζ.2.2 i p hp
      have h2 : 0 ≤ (-1) ^ (n - i) * iteratedDeriv (n - i) G p := ih (n - i) (by omega) p hp
      have h3 : (-1 : ℝ) ^ (n + 1) = -((-1) ^ i * (-1) ^ (n - i)) := by
        rw [← pow_add, Nat.add_sub_cancel' hi', pow_succ]
        ring
      have h4 : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
      have h5 : 0 ≤ -c := by linarith
      have h6 := mul_nonneg (mul_nonneg (mul_nonneg h5 h4) h1) h2
      rw [h3]
      calc (0 : ℝ) ≤ -c * (n.choose i : ℝ) * ((-1) ^ i * iteratedDeriv i (deriv ζ) p) *
            ((-1) ^ (n - i) * iteratedDeriv (n - i) G p) := h6
        _ = _ := by ring

/-! ### The expansion of the derivatives of `exp (c ζ)` in powers of `c` -/

/-- The coefficients in `(d/dp)^n exp (c ζ p) = exp (c ζ p) ∑_k c^k a_{n,k}(p)`:
`a_{0,0} = 1`, `a_{0,k+1} = 0`, `a_{n+1,0} = a_{n,0}'` and
`a_{n+1,k+1} = a_{n,k+1}' + ζ' a_{n,k}`. -/
noncomputable def expCoeff (ζ : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, 0 => fun _ => 1
  | 0, _ + 1 => fun _ => 0
  | n + 1, 0 => deriv (expCoeff ζ n 0)
  | n + 1, k + 1 => fun p => deriv (expCoeff ζ n (k + 1)) p + deriv ζ p * expCoeff ζ n k p

/-- The coefficient `a_{n,k}` vanishes for `k > n`. -/
theorem expCoeff_eq_zero_of_lt (ζ : ℝ → ℝ) : ∀ n k : ℕ, n < k → expCoeff ζ n k = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 := expCoeff_eq_zero_of_lt ζ n (k + 1) (by omega)
    have h2 := expCoeff_eq_zero_of_lt ζ n k (by omega)
    funext p
    simp only [expCoeff, h1, h2, Pi.zero_apply, mul_zero, add_zero]
    simp

/-- The coefficient `a_{n,0}` vanishes for `n ≥ 1`. -/
theorem expCoeff_succ_zero (ζ : ℝ → ℝ) (n : ℕ) : expCoeff ζ (n + 1) 0 = 0 := by
  induction n with
  | zero =>
    funext p
    simp [expCoeff]
  | succ n ih =>
    funext p
    simp only [expCoeff] at ih ⊢
    rw [ih]
    simp

/-- The coefficient `a_{n,1}` is the `n`-th derivative of `ζ` for `n ≥ 1`. -/
theorem expCoeff_succ_one (ζ : ℝ → ℝ) (n : ℕ) :
    expCoeff ζ (n + 1) 1 = iteratedDeriv (n + 1) ζ := by
  induction n with
  | zero =>
    funext p
    simp [expCoeff]
  | succ n ih =>
    funext p
    have e : expCoeff ζ (n + 1 + 1) 1 =
        fun p => deriv (expCoeff ζ (n + 1) 1) p + deriv ζ p * expCoeff ζ (n + 1) 0 p := rfl
    rw [e, ih, expCoeff_succ_zero, iteratedDeriv_succ (n := n + 1)]
    simp

/-- The coefficients `a_{n,k}` are smooth on `(0, ∞)` when `ζ` is. -/
theorem contDiffOn_expCoeff {ζ : ℝ → ℝ} (hζ : ContDiffOn ℝ ∞ ζ (Ioi 0)) :
    ∀ n k : ℕ, ContDiffOn ℝ ∞ (expCoeff ζ n k) (Ioi 0)
  | 0, 0 => contDiffOn_const
  | 0, _ + 1 => contDiffOn_const
  | n + 1, 0 => contDiffOn_deriv_Ioi (contDiffOn_expCoeff hζ n 0)
  | n + 1, k + 1 =>
    (contDiffOn_deriv_Ioi (contDiffOn_expCoeff hζ n (k + 1))).add
      ((contDiffOn_deriv_Ioi hζ).mul (contDiffOn_expCoeff hζ n k))

/-- **The expansion.**  For `p > 0`,
`(d/dp)^n exp (c ζ p) = exp (c ζ p) ∑_{k ≤ n} c^k a_{n,k}(p)`. -/
theorem iteratedDeriv_exp_mul_eq {ζ : ℝ → ℝ} (hζ : ContDiffOn ℝ ∞ ζ (Ioi 0)) (c : ℝ) (n : ℕ)
    {p : ℝ} (hp : 0 < p) :
    iteratedDeriv n (fun q => Real.exp (c * ζ q)) p =
      Real.exp (c * ζ p) * ∑ k ∈ Finset.range (n + 1), c ^ k * expCoeff ζ n k p := by
  induction n generalizing p with
  | zero => simp [expCoeff]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun q => Real.exp (c * ζ q)) =ᶠ[𝓝 p]
        fun q => Real.exp (c * ζ q) * ∑ k ∈ Finset.range (n + 1), c ^ k * expCoeff ζ n k q := by
      filter_upwards [isOpen_Ioi.mem_nhds hp] with q hq using ih hq
    rw [heq.deriv_eq]
    have hζd : HasDerivAt ζ (deriv ζ p) p := (differentiableAt_of_contDiffOn_Ioi hζ hp).hasDerivAt
    have hE : HasDerivAt (fun q => Real.exp (c * ζ q)) (Real.exp (c * ζ p) * (c * deriv ζ p)) p :=
      (hζd.const_mul c).exp
    have hS : HasDerivAt (fun q => ∑ k ∈ Finset.range (n + 1), c ^ k * expCoeff ζ n k q)
        (∑ k ∈ Finset.range (n + 1), c ^ k * deriv (expCoeff ζ n k) p) p := by
      apply HasDerivAt.fun_sum
      intro k _
      exact ((differentiableAt_of_contDiffOn_Ioi (contDiffOn_expCoeff hζ n k)
        hp).hasDerivAt).const_mul _
    rw [(hE.fun_mul hS).deriv]
    have hzero : deriv (expCoeff ζ n (n + 1)) p = 0 := by
      rw [expCoeff_eq_zero_of_lt ζ n (n + 1) (Nat.lt_succ_self n)]
      simp
    have hT : ∑ k ∈ Finset.range (n + 1 + 1), c ^ k * expCoeff ζ (n + 1) k p =
        c * deriv ζ p * (∑ k ∈ Finset.range (n + 1), c ^ k * expCoeff ζ n k p) +
          ∑ k ∈ Finset.range (n + 1), c ^ k * deriv (expCoeff ζ n k) p := by
      have e0 : expCoeff ζ (n + 1) 0 p = deriv (expCoeff ζ n 0) p := rfl
      have e1 : ∀ k, expCoeff ζ (n + 1) (k + 1) p =
          deriv (expCoeff ζ n (k + 1)) p + deriv ζ p * expCoeff ζ n k p := fun k => rfl
      rw [Finset.sum_range_succ' (fun k => c ^ k * expCoeff ζ (n + 1) k p), e0]
      simp only [e1, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (fun k => c ^ (k + 1) * deriv (expCoeff ζ n (k + 1)) p), hzero,
        Finset.sum_range_succ' (fun k => c ^ k * deriv (expCoeff ζ n k) p), Finset.mul_sum]
      have e2 : ∀ k ∈ Finset.range (n + 1), c ^ (k + 1) * (deriv ζ p * expCoeff ζ n k p) =
          c * deriv ζ p * (c ^ k * expCoeff ζ n k p) := fun k _ => by ring
      rw [Finset.sum_congr rfl e2]
      ring
    rw [hT]
    ring

/-! ### Moment functions of measures on `[0, 1]` are completely monotone -/

/-- A measure that does not charge the complement of `[0, 1]` is carried by `[0, 1]`. -/
theorem ae_mem_Icc_of_compl {ν : Measure ℝ} (hν : ν (Icc 0 1)ᶜ = 0) :
    ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1 :=
  ae_iff.2 hν

/-- On a finite measure carried by `[0, 1]`, `y ↦ y^p` is integrable for `p ≥ 0`. -/
theorem integrable_rpow_of_compl {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν (Icc 0 1)ᶜ = 0)
    {p : ℝ} (hp : 0 ≤ p) : Integrable (fun y : ℝ => y ^ p) ν := by
  refine Integrable.of_bound (measurable_id.pow_const p).aestronglyMeasurable 1 ?_
  filter_upwards [ae_mem_Icc_of_compl hν] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.1 _)]
  exact Real.rpow_le_one hy.1 hy.2 hp

/-- **Step A of the "only if" direction.**  For a finite measure `ν` on `[0, 1]` the moment
function `p ↦ ∫ y^p dν` is completely monotone on `(0, ∞)`: it is the moment-generating function
of `log y` under `ν` restricted to `(0, 1]`, whose `n`-th derivative is `∫ (log y)^n y^p`. -/
theorem isCompletelyMonotone_moment {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc 0 1)ᶜ = 0) : IsCompletelyMonotone (fun p => ∫ y, y ^ p ∂ν) := by
  set μ := ν.restrict (Ioi 0) with hμ
  have hae := ae_mem_Icc_of_compl hν
  have haeμ : ∀ᵐ y ∂μ, y ∈ Ioc (0 : ℝ) 1 := by
    rw [hμ, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hae] with y hy hy0 using ⟨hy0, hy.2⟩
  have hsub : Ioi (0 : ℝ) ⊆ interior (integrableExpSet Real.log μ) := by
    refine isOpen_Ioi.subset_interior_iff.mpr fun t ht => ?_
    refine Integrable.of_bound
      (Real.measurable_exp.comp (measurable_const.mul Real.measurable_log)).aestronglyMeasurable
      1 ?_
    filter_upwards [haeμ] with y hy
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (Real.log_nonpos hy.1.le hy.2)
  have heq : EqOn (mgf Real.log μ) (fun p => ∫ y, y ^ p ∂ν) (Ioi 0) := by
    intro t ht
    have h1 : ∫ y in Ioi 0, y ^ t ∂ν = ∫ y, y ^ t ∂ν := by
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      filter_upwards [hae] with y hy hy0
      have : y = 0 := le_antisymm (not_lt.mp hy0) hy.1
      rw [this, Real.zero_rpow (ne_of_gt ht)]
    simp only [mgf]
    rw [← h1, hμ]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [Real.rpow_def_of_pos hy, mul_comm]
  have hcm : IsCompletelyMonotone (mgf Real.log μ) := by
    refine ⟨(analyticOnNhd_mgf.mono hsub).contDiffOn isOpen_Ioi.uniqueDiffOn, fun n t ht => ?_⟩
    rw [iteratedDeriv_mgf (hsub ht) n, ← integral_const_mul]
    refine integral_nonneg_of_ae ?_
    filter_upwards [haeμ] with y hy
    have hlog : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2)
    have e : (-1 : ℝ) ^ n * (Real.log y ^ n * Real.exp (t * Real.log y)) =
        (-Real.log y) ^ n * Real.exp (t * Real.log y) := by
      rw [neg_pow (Real.log y) n, mul_assoc]
    simp only [Pi.zero_apply]
    rw [e]
    exact mul_nonneg (pow_nonneg hlog n) (Real.exp_pos _).le
  exact hcm.congr heq

/-- A unit power law makes `p ↦ ℓ^(ζ p)` completely monotone. -/
theorem IsUnitPowerLaw.isCompletelyMonotone {ζ : ℝ → ℝ} {ℓ : ℝ} {ν : Measure ℝ}
    (h : IsUnitPowerLaw ζ ℓ ν) : IsCompletelyMonotone (fun p => ℓ ^ ζ p) := by
  have := h.1
  exact (isCompletelyMonotone_moment h.2.1).congr fun p hp => h.2.2 p hp

/-- On a probability measure carried by `[0, 1]`, `∫ y^p dν ≤ 1` for `p ≥ 0`. -/
theorem integral_rpow_le_one {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν (Icc 0 1)ᶜ = 0)
    {p : ℝ} (hp : 0 ≤ p) : ∫ y, y ^ p ∂ν ≤ 1 := by
  calc ∫ y, y ^ p ∂ν ≤ ∫ _y, (1 : ℝ) ∂ν := by
        refine integral_mono_ae (integrable_rpow_of_compl hν hp) (integrable_const 1) ?_
        filter_upwards [ae_mem_Icc_of_compl hν] with y hy
        exact Real.rpow_le_one hy.1 hy.2 hp
    _ = 1 := by simp

/-! ### The "only if" direction -/

/-- **Completely monotone exponentials give a Bernstein function.**  Let `ζ ≥ 0` on `(0, ∞)`.
If `p ↦ exp (c ζ p)` is completely monotone for every `c < 0`, then `ζ` is a Bernstein function.
Indeed `ζ = -log (exp (-ζ))` is smooth, and the derivatives expand as
`(d/dp)^n exp (c ζ) = exp (c ζ) ∑_k c^k a_{n,k}` with `a_{n,0} = 0` and `a_{n,1} = ζ^(n)` for
`n ≥ 1`; dividing by `c` and letting `c → 0⁻` gives `(-1)^(n-1) ζ^(n) ≥ 0`. -/
theorem isBernstein_of_forall_isCompletelyMonotone_exp {ζ : ℝ → ℝ} (h0 : ∀ p, 0 < p → 0 ≤ ζ p)
    (hCM : ∀ c : ℝ, c < 0 → IsCompletelyMonotone (fun p => Real.exp (c * ζ p))) :
    IsBernstein ζ := by
  have hsmooth : ContDiffOn ℝ ∞ ζ (Ioi 0) := by
    have h1 := (hCM (-1) (by norm_num)).1
    have h2 : ContDiffOn ℝ ∞ (fun p => -Real.log (Real.exp (-1 * ζ p))) (Ioi 0) :=
      (h1.log fun x _ => (Real.exp_pos _).ne').neg
    refine h2.congr fun p _ => ?_
    simp only [Real.log_exp]
    ring
  refine ⟨hsmooth, h0, fun n p hp => ?_⟩
  set T : ℝ → ℝ := fun c =>
    (-1) ^ n * ∑ k ∈ Finset.range (n + 1), c ^ k * expCoeff ζ (n + 1) (k + 1) p with hT
  have key : ∀ c : ℝ, c < 0 → 0 ≤ T c := by
    intro c hc
    have h1 := (hCM c hc).2 (n + 1) p hp
    rw [iteratedDeriv_exp_mul_eq hsmooth c (n + 1) hp, Finset.sum_range_succ',
      expCoeff_succ_zero] at h1
    have hE := Real.exp_pos (c * ζ p)
    have hsum : ∑ k ∈ Finset.range (n + 1), c ^ (k + 1) * expCoeff ζ (n + 1) (k + 1) p =
        c * ∑ k ∈ Finset.range (n + 1), c ^ k * expCoeff ζ (n + 1) (k + 1) p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [Pi.zero_apply, mul_zero, add_zero] at h1
    rw [hsum] at h1
    have h2 : 0 ≤ Real.exp (c * ζ p) * (-c) * T c := by
      have e : (-1 : ℝ) ^ (n + 1) * (Real.exp (c * ζ p) *
          (c * ∑ k ∈ Finset.range (n + 1), c ^ k * expCoeff ζ (n + 1) (k + 1) p)) =
          Real.exp (c * ζ p) * (-c) * T c := by
        simp only [hT]
        ring
      linarith
    exact (mul_nonneg_iff_of_pos_left (mul_pos hE (neg_pos.mpr hc))).mp h2
  have hcont : Continuous T := by
    simp only [hT]
    fun_prop
  have hT0 : T 0 = (-1) ^ n * iteratedDeriv (n + 1) ζ p := by
    simp only [hT]
    rw [Finset.sum_range_succ']
    simp [expCoeff_succ_one]
  rw [← hT0]
  exact ge_of_tendsto (x := 𝓝[<] (0 : ℝ)) ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun c hc => key c hc)

/-- **Bernstein functions and completely monotone exponentials.**  For a function `ζ` that is
nonnegative on `(0, ∞)`, `p ↦ exp (c ζ p)` is completely monotone for every `c < 0` exactly when
`ζ` is a Bernstein function.  With `c = -λ`: `e^(-λ ζ)` is completely monotone for every `λ > 0`
if and only if `ζ` is a Bernstein function. -/
theorem isBernstein_iff_forall_isCompletelyMonotone_exp {ζ : ℝ → ℝ}
    (h0 : ∀ p, 0 < p → 0 ≤ ζ p) :
    IsBernstein ζ ↔ ∀ c : ℝ, c < 0 → IsCompletelyMonotone (fun p => Real.exp (c * ζ p)) :=
  ⟨fun hζ _ hc => hζ.isCompletelyMonotone_exp hc.le,
    isBernstein_of_forall_isCompletelyMonotone_exp h0⟩

/-- **The "only if" direction of Proposition 3.9(a).**  If for every `0 < ℓ < 1` some law on
`[0, 1]` has the moments `ℓ^(ζ p)` for all `p > 0`, then `ζ` is a Bernstein function.  The law
at `ℓ = 1/2` gives `ζ ≥ 0`, the laws at `ℓ = e^c` make `exp (c ζ)` completely monotone for every
`c < 0`, and `isBernstein_of_forall_isCompletelyMonotone_exp` applies. -/
theorem isBernstein_of_forall_exists_unitPowerLaw {ζ : ℝ → ℝ}
    (h : ∀ ℓ, 0 < ℓ → ℓ < 1 → ∃ ν, IsUnitPowerLaw ζ ℓ ν) : IsBernstein ζ := by
  refine isBernstein_of_forall_isCompletelyMonotone_exp (fun p hp => ?_) fun c hc => ?_
  · obtain ⟨ν, hν⟩ := h (1 / 2) (by norm_num) (by norm_num)
    have := hν.1
    have hle := integral_rpow_le_one hν.2.1 hp.le
    rw [hν.2.2 p hp] at hle
    by_contra hneg
    have := Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) (not_le.mp hneg)
    linarith
  · obtain ⟨ν, hν⟩ := h (Real.exp c) (Real.exp_pos c) (Real.exp_lt_one_iff.mpr hc)
    refine hν.isCompletelyMonotone.congr fun p _ => ?_
    simp only
    rw [← Real.exp_mul]

/-! ### The "if" direction -/

/-- The iterated differences of the sequence `1, g(h), g(2h), …` are nonnegative when `g` is
completely monotone and `g ≤ 1` on `(0, ∞)`. -/
theorem IsCompletelyMonotone.negDiff_moment_nonneg {g : ℝ → ℝ} (hg : IsCompletelyMonotone g)
    (hg1 : ∀ x, 0 < x → g x ≤ 1) {h : ℝ} (hh : 0 < h) (j k : ℕ) :
    0 ≤ negDiff (fun i => if i = 0 then 1 else g (i * h)) j k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [negDiff_zero]
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      set B : ℝ → ℝ := fun ε => ∑ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ (i + 1) * ((j + 1).choose (i + 1) : ℝ) * g (ε + ((i + 1 : ℕ) : ℝ) * h)
        with hB
      have hm : negDiff (fun i => if i = 0 then 1 else g (i * h)) (j + 1) 0 = 1 + B 0 := by
        simp only [negDiff, hB]
        rw [Finset.sum_range_succ']
        simp only [zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.cast_add, Nat.cast_one, pow_zero, Nat.choose_zero_right, mul_one, add_zero]
        ring
      have hε : ∀ ε, 0 < ε → 0 ≤ 1 + B ε := by
        intro ε hε
        have h1 := hg.negDiff_nonneg hh.le (j + 1) hε
        have h2 : negDiff (fun i => g (ε + i * h)) (j + 1) 0 = g ε + B ε := by
          simp only [negDiff, hB]
          rw [Finset.sum_range_succ']
          simp only [zero_add, Nat.cast_add, Nat.cast_one, pow_zero, Nat.choose_zero_right,
            mul_one, add_zero, CharP.cast_eq_zero, zero_mul, one_mul]
          ring
        have h3 := hg1 ε hε
        linarith
      have hBt : Tendsto B (𝓝 0) (𝓝 (B 0)) := by
        simp only [hB]
        refine tendsto_finsetSum _ fun i _ => ?_
        refine Tendsto.const_mul _ ?_
        have ha : 0 < (0 : ℝ) + ((i + 1 : ℕ) : ℝ) * h := by positivity
        exact (continuousAt_of_contDiffOn_Ioi hg.1 ha).tendsto.comp
          ((continuous_id.add continuous_const).tendsto 0)
      rw [hm]
      exact ge_of_tendsto (x := 𝓝[>] (0 : ℝ))
        ((hBt.mono_left nhdsWithin_le_nhds).const_add 1)
        (eventually_nhdsWithin_of_forall fun ε hε' => hε ε hε')
  · have h1 := hg.negDiff_nonneg hh.le j (x := k * h) (by positivity)
    convert h1 using 1
    apply negDiff_congr
    intro i _
    have hki : k + i ≠ 0 := by omega
    simp only [hki, ↓reduceIte]
    push_cast
    ring_nf

/-- **The "if" direction of Proposition 3.9(a).**  If `ζ` is a Bernstein function, then for every
`0 < ℓ < 1` there is a law on `[0, 1]` with the moments `ℓ^(ζ p)` for all `p > 0`.  The law is
obtained from the Hausdorff moment theorem applied on the dyadic grids `k 2^(-N)`. -/
theorem exists_unitPowerLaw_of_isBernstein {ζ : ℝ → ℝ} (hζ : IsBernstein ζ) {ℓ : ℝ}
    (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) : ∃ ν, IsUnitPowerLaw ζ ℓ ν := by
  set c := Real.log ℓ with hc_def
  have hc : c < 0 := Real.log_neg hℓ0 hℓ1
  set g : ℝ → ℝ := fun p => Real.exp (c * ζ p) with hg_def
  have hg : IsCompletelyMonotone g := hζ.isCompletelyMonotone_exp hc.le
  have hg1 : ∀ x, 0 < x → g x ≤ 1 := fun x hx => by
    simp only [hg_def, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hc.le (hζ.2.1 x hx)
  have hmom : ∀ N : ℕ, ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 1)ᶜ = 0 ∧
      ∀ k : ℕ, ∫ x, x ^ k ∂μ = if k = 0 then 1 else g (k * (1 / 2 ^ N)) := by
    intro N
    exact exists_probabilityMeasure_integral_pow_eq _ (by simp)
      (hg.negDiff_moment_nonneg hg1 (by positivity))
  choose μ hμP hμS hμM using hmom
  have hpow : ∀ N : ℕ, Measurable (fun x : ℝ => x ^ (2 ^ N)) := fun N =>
    measurable_id.pow_const _
  have hρ : ∀ N : ℕ, (μ N).map (fun x : ℝ => x ^ (2 ^ N)) = μ 0 := by
    intro N
    have := hμP N
    have := hμP 0
    refine measure_eq_of_integral_pow_eq ?_ (hμS 0) fun k => ?_
    · rw [Measure.map_apply (hpow N) measurableSet_Icc.compl]
      refine measure_mono_null (fun x hx => ?_) (hμS N)
      simp only [mem_preimage, mem_compl_iff, mem_Icc] at hx ⊢
      intro hx01
      exact hx ⟨pow_nonneg hx01.1 _, pow_le_one₀ hx01.1 hx01.2⟩
    · rw [integral_map (hpow N).aemeasurable (continuous_pow k).aestronglyMeasurable, hμM 0 k]
      simp_rw [← pow_mul]
      rw [hμM N (2 ^ N * k)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have h1 : 2 ^ N * k ≠ 0 := by positivity
        simp only [h1, hk.ne', ↓reduceIte]
        congr 1
        push_cast
        field_simp
  have hdy : ∀ N k : ℕ, 0 < k → ∫ y, y ^ ((k : ℝ) / 2 ^ N) ∂(μ 0) = g (k / 2 ^ N) := by
    intro N k hk
    rw [← hρ N, integral_map (f := fun y : ℝ => y ^ ((k : ℝ) / 2 ^ N)) (hpow N).aemeasurable
      (measurable_id.pow_const _).aestronglyMeasurable]
    have h1 : ∀ᵐ x ∂(μ N), (x ^ (2 ^ N)) ^ ((k : ℝ) / 2 ^ N) = x ^ k := by
      filter_upwards [ae_mem_Icc_of_compl (hμS N)] with x hx
      rw [← Real.rpow_natCast x (2 ^ N), ← Real.rpow_mul hx.1, ← Real.rpow_natCast x k]
      congr 1
      push_cast
      field_simp
    rw [integral_congr_ae h1, hμM N k]
    simp only [hk.ne', ↓reduceIte]
    congr 1
    field_simp
  have hfinal : ∀ p, 0 < p → ∫ y, y ^ p ∂(μ 0) = g p := by
    intro p hp
    have := hμP 0
    set q : ℕ → ℝ := fun N => (⌈p * 2 ^ N⌉₊ : ℝ) / 2 ^ N with hq_def
    have hk : ∀ N : ℕ, 0 < ⌈p * 2 ^ N⌉₊ := fun N => Nat.ceil_pos.mpr (by positivity)
    have hq_ge : ∀ N, p ≤ q N := fun N => by
      simp only [hq_def]
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hq_le : ∀ N, q N ≤ p + 1 / 2 ^ N := fun N => by
      simp only [hq_def]
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ p * 2 ^ N)
      rw [div_le_iff₀ (by positivity)]
      have h2 : (p + 1 / 2 ^ N) * 2 ^ N = p * 2 ^ N + 1 := by field_simp
      rw [h2]
      exact h1.le
    have hq : Tendsto q atTop (𝓝 p) := by
      have h1 : Tendsto (fun N : ℕ => p + 1 / (2 : ℝ) ^ N) atTop (𝓝 p) := by
        have h0 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 := h0.const_add p
        simpa [one_div, inv_pow] using h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 hq_ge hq_le
    have hint : ∀ N, ∫ y, y ^ q N ∂(μ 0) = g (q N) := fun N => hdy N ⌈p * 2 ^ N⌉₊ (hk N)
    have h1 : Tendsto (fun N => ∫ y, y ^ q N ∂(μ 0)) atTop (𝓝 (∫ y, y ^ p ∂(μ 0))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun N => (measurable_id.pow_const _).aestronglyMeasurable) (integrable_const 1)
        (fun N => ?_) ?_
      · filter_upwards [ae_mem_Icc_of_compl (hμS 0)] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.1 _)]
        exact Real.rpow_le_one hy.1 hy.2 (hp.le.trans (hq_ge N))
      · exact Eventually.of_forall fun y =>
          (Real.continuousAt_const_rpow' hp.ne').tendsto.comp hq
    have h2 : Tendsto (fun N => g (q N)) atTop (𝓝 (g p)) :=
      (continuousAt_of_contDiffOn_Ioi hg.1 hp).tendsto.comp hq
    simp only [hint] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨μ 0, hμP 0, hμS 0, fun p hp => ?_⟩
  rw [hfinal p hp, Real.rpow_def_of_pos hℓ0]

/-! ### Proposition 3.9(a) -/

/-- **Proposition 3.9(a): exact power laws with unit prefactors.**  For `ζ : ℝ → ℝ`, the
following are equivalent:
* for every `0 < ℓ < 1` there is a random variable `Y_ℓ` with values in `[0, 1]` (here: its law
  `ν`) with `E Y_ℓ^p = ℓ^(ζ p)` for all `p > 0`;
* `ζ` is a Bernstein function on `(0, ∞)`. -/
theorem exists_unitPowerLaw_iff (ζ : ℝ → ℝ) :
    (∀ ℓ, 0 < ℓ → ℓ < 1 → ∃ ν, IsUnitPowerLaw ζ ℓ ν) ↔ IsBernstein ζ :=
  ⟨isBernstein_of_forall_exists_unitPowerLaw, fun hζ _ hℓ0 hℓ1 =>
    exists_unitPowerLaw_of_isBernstein hζ hℓ0 hℓ1⟩

/-- A Bernstein function is nondecreasing on `(0, ∞)`. -/
theorem IsBernstein.monotoneOn {ζ : ℝ → ℝ} (hζ : IsBernstein ζ) : MonotoneOn ζ (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hζ.1.continuousOn ?_ ?_
  · rw [interior_Ioi]
    exact hζ.1.differentiableOn (by simp)
  · intro x hx
    rw [interior_Ioi] at hx
    simpa using hζ.2.2 0 x hx

/-- A Bernstein function has a limit `ζ(0+) ≥ 0` at `0⁺`. -/
theorem IsBernstein.exists_tendsto_zero {ζ : ℝ → ℝ} (hζ : IsBernstein ζ) :
    ∃ a, 0 ≤ a ∧ Tendsto ζ (𝓝[>] 0) (𝓝 a) := by
  have hmono := hζ.monotoneOn
  have hbdd : BddBelow (ζ '' Ioi 0) := ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact hζ.2.1 p hp⟩
  have hne : (ζ '' Ioi 0).Nonempty := ⟨ζ 1, 1, by norm_num, rfl⟩
  refine ⟨sInf (ζ '' Ioi 0), le_csInf hne (by rintro _ ⟨p, hp, rfl⟩; exact hζ.2.1 p hp), ?_⟩
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact lt_of_lt_of_le hb (csInf_le hbdd ⟨p, hp, rfl⟩)
  · intro b hb
    obtain ⟨_, ⟨p₀, hp₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
    filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.mp hp₀)] with p hp
    exact lt_of_le_of_lt (hmono hp.1 hp₀ hp.2.le) hlt

/-- **The probability of a nonzero amplitude.**  If `ζ p → a` as `p → 0⁺`, `ℓ > 0` and `ν` is a
unit power law for `ζ` at `ℓ`, then `ν (0, ∞) = ℓ^a`. -/
theorem IsUnitPowerLaw.measureReal_Ioi {ζ : ℝ → ℝ} {ℓ : ℝ} {ν : Measure ℝ}
    (hν : IsUnitPowerLaw ζ ℓ ν) (hℓ : 0 < ℓ) {a : ℝ} (ha : Tendsto ζ (𝓝[>] 0) (𝓝 a)) :
    ν.real (Ioi 0) = ℓ ^ a := by
  have := hν.1
  have h1 : Tendsto (fun p : ℝ => ∫ y, y ^ p ∂ν) (𝓝[>] 0)
      (𝓝 (∫ y, (Ioi (0 : ℝ)).indicator 1 y ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun (p : ℝ) (y : ℝ) => y ^ p) (fun _ => (1 : ℝ))
      (Eventually.of_forall fun p => (measurable_id.pow_const p).aestronglyMeasurable) ?_
      (integrable_const 1) ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      filter_upwards [ae_mem_Icc_of_compl hν.2.1] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.1 _)]
      exact Real.rpow_le_one hy.1 hy.2 (le_of_lt hp)
    · filter_upwards [ae_mem_Icc_of_compl hν.2.1] with y hy
      rcases hy.1.eq_or_lt with hy0 | hy0
      · rw [← hy0, indicator_of_notMem (lt_irrefl 0)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact (Real.zero_rpow (ne_of_gt hp)).symm
      · rw [indicator_of_mem hy0, Pi.one_apply]
        have h2 := ((Real.continuousAt_const_rpow (b := 0) hy0.ne').tendsto).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h2
  rw [integral_indicator_one measurableSet_Ioi] at h1
  have h2 : Tendsto (fun p : ℝ => ∫ y, y ^ p ∂ν) (𝓝[>] 0) (𝓝 (ℓ ^ a)) := by
    refine ((Real.continuousAt_const_rpow hℓ.ne').tendsto.comp ha).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hν.2.2 p hp).symm
  exact tendsto_nhds_unique h1 h2

/-- **Proposition 3.9(a), second part.**  If `ζ` is a Bernstein function, then `ζ` has a limit
`ζ(0+) = a ≥ 0` at `0⁺`, and every unit power law `ν` for `ζ` at `0 < ℓ < 1` gives the event
`Y_ℓ > 0` the probability `ℓ^a`. -/
theorem IsBernstein.measureReal_Ioi {ζ : ℝ → ℝ} (hζ : IsBernstein ζ) :
    ∃ a, 0 ≤ a ∧ Tendsto ζ (𝓝[>] 0) (𝓝 a) ∧
      ∀ ℓ, 0 < ℓ → ℓ < 1 → ∀ ν, IsUnitPowerLaw ζ ℓ ν → ν.real (Ioi 0) = ℓ ^ a := by
  obtain ⟨a, ha0, ha⟩ := hζ.exists_tendsto_zero
  exact ⟨a, ha0, ha, fun ℓ hℓ0 _ ν hν => hν.measureReal_Ioi hℓ0 ha⟩

end Smooth

/-- The random-variable form: a measurable `Y` with values in `[0, 1]` on a probability space,
with `E Y^p = ℓ^(ζ p)` for all `p > 0`, has a law that is a unit power law. -/
theorem isUnitPowerLaw_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (h01 : ∀ᵐ ω ∂P, Y ω ∈ Icc 0 1)
    {ζ : ℝ → ℝ} {ℓ : ℝ} (hmom : ∀ p, 0 < p → ∫ ω, Y ω ^ p ∂P = ℓ ^ ζ p) :
    IsUnitPowerLaw ζ ℓ (P.map Y) := by
  refine ⟨inferInstance, ?_, fun p hp => ?_⟩
  · rw [Measure.map_apply hY measurableSet_Icc.compl]
    exact ae_iff.1 h01
  · rw [integral_map (f := fun y : ℝ => y ^ p) hY.aemeasurable
      (measurable_id.pow_const p).aestronglyMeasurable]
    exact hmom p hp

/-! ### Proposition 3.9(b): a bounded centred family with the prescribed third moment -/

/-- Clamping to `[0, 1]`. -/
noncomputable def clampUnit (y : ℝ) : ℝ := max 0 (min 1 y)

/-- The clamped value is nonnegative. -/
theorem clampUnit_nonneg (y : ℝ) : 0 ≤ clampUnit y := le_max_left _ _

/-- The clamped value is at most one. -/
theorem clampUnit_le_one (y : ℝ) : clampUnit y ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- Clamping does not change values in `[0, 1]`. -/
theorem clampUnit_of_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : clampUnit y = y := by
  rw [clampUnit, min_eq_right hy.2, max_eq_right hy.1]

/-- Clamping is continuous. -/
theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

/-- **Proposition 3.9(a) for random variables.**  For `ζ : ℝ → ℝ`, the following are equivalent:
* for every `0 < ℓ < 1` there is a measurable random variable `Y_ℓ` with values in `[0, 1]` on a
  probability space with `E Y_ℓ^p = ℓ^(ζ p)` for all `p > 0`;
* `ζ` is a Bernstein function on `(0, ∞)`. -/
theorem exists_variable_unitPowerLaw_iff (ζ : ℝ → ℝ) :
    (∀ ℓ, 0 < ℓ → ℓ < 1 → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Y : Ω → ℝ),
      IsProbabilityMeasure P ∧ Measurable Y ∧ (∀ ω, Y ω ∈ Icc 0 1) ∧
        ∀ p, 0 < p → ∫ ω, Y ω ^ p ∂P = ℓ ^ ζ p) ↔ IsBernstein ζ := by
  rw [← exists_unitPowerLaw_iff]
  constructor
  · intro h ℓ hℓ0 hℓ1
    obtain ⟨Ω, _, P, Y, hP, hY, h01, hmom⟩ := h ℓ hℓ0 hℓ1
    exact ⟨P.map Y, isUnitPowerLaw_map hY (ae_of_all _ h01) hmom⟩
  · intro h ℓ hℓ0 hℓ1
    obtain ⟨ν, hν⟩ := h ℓ hℓ0 hℓ1
    refine ⟨ℝ, inferInstance, ν, clampUnit, hν.1, continuous_clampUnit.measurable,
      fun y => ⟨clampUnit_nonneg y, clampUnit_le_one y⟩, fun p hp => ?_⟩
    rw [← hν.2.2 p hp]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_of_compl hν.2.1] with y hy
    rw [clampUnit_of_mem hy]

/-- **Proposition 3.9(b).**  Let `ζ` be a Bernstein function with `ζ 3 ≤ 1` and let `c > 0`.  On
a single probability space there is a family `(X_ℓ)_{0<ℓ<1}` with `|X_ℓ| ≤ 2 (c/2)^(1/3)`,
`E X_ℓ = 0`, `E X_ℓ³ = -c ℓ` and `E |X_ℓ|^p = (c/2)^(p/3) ((2^p + 2)/3) ℓ^(ζ p)` for all `p > 0`.
The construction is `X_ℓ = (c/2)^(1/3) Y_ℓ Z_ℓ`, with `Y_ℓ` from part (a) (one coordinate of an
infinite product space per scale) and an independent sign variable `Z_ℓ` with bias
`s = ℓ^(1 - ζ 3) ∈ (0, 1]`. -/
theorem exists_unitPowerLaw_family {ζ : ℝ → ℝ} (hζ : IsBernstein ζ) (h3 : ζ 3 ≤ 1) {c : ℝ}
    (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ), IsProbabilityMeasure P ∧
      ∀ ℓ, 0 < ℓ → ℓ < 1 → Measurable (X ℓ) ∧ (∀ ω, |X ℓ ω| ≤ 2 * (c / 2) ^ (1 / 3 : ℝ)) ∧
        ∫ ω, X ℓ ω ∂P = 0 ∧ ∫ ω, X ℓ ω ^ 3 ∂P = -(c * ℓ) ∧
        ∀ p, 0 < p → ∫ ω, |X ℓ ω| ^ p ∂P = (c / 2) ^ (p / 3) * ((2 ^ p + 2) / 3) * ℓ ^ ζ p := by
  have hex : ∀ i : Ioo (0 : ℝ) 1, ∃ ν, IsUnitPowerLaw ζ i ν := fun i =>
    exists_unitPowerLaw_of_isBernstein hζ i.2.1 i.2.2
  choose ν hν using hex
  have hνP : ∀ i, IsProbabilityMeasure (ν i) := fun i => (hν i).1
  have hc2 : 0 < c / 2 := by positivity
  set A : ℝ := (c / 2) ^ (1 / 3 : ℝ) with hA_def
  have hA : 0 < A := Real.rpow_pos_of_pos hc2 _
  let X : ℝ → (Ioo (0 : ℝ) 1 → ℝ) × ℝ → ℝ := fun ℓ ω =>
    if h : 0 < ℓ ∧ ℓ < 1 then
      A * clampUnit (ω.1 ⟨ℓ, h.1, h.2⟩) * signVariable (ℓ ^ (1 - ζ 3)) ω.2
    else 0
  refine ⟨(Ioo (0 : ℝ) 1 → ℝ) × ℝ, inferInstance, (Measure.infinitePi ν).prod unitMeasure, X,
    inferInstance, ?_⟩
  intro ℓ hℓ0 hℓ1
  set i : Ioo (0 : ℝ) 1 := ⟨ℓ, hℓ0, hℓ1⟩ with hi_def
  set s : ℝ := ℓ ^ (1 - ζ 3) with hs_def
  have hs0 : 0 ≤ s := Real.rpow_nonneg hℓ0.le _
  have hs1 : s ≤ 1 := Real.rpow_le_one hℓ0.le hℓ1.le (by linarith)
  have hX : X ℓ = fun ω => A * clampUnit (ω.1 i) * signVariable s ω.2 := by
    funext ω
    simp only [X, hℓ0, hℓ1, and_self, ↓reduceDIte]
    rfl
  -- the marginal law of the coordinate `i`
  have hmarg : ∀ f : ℝ → ℝ, Measurable f →
      ∫ x, f (x i) ∂(Measure.infinitePi ν) = ∫ y, f y ∂(ν i) := by
    intro f hf
    have h1 := integral_map (μ := Measure.infinitePi ν) (φ := fun x => x i)
      (measurable_pi_apply i).aemeasurable (f := f) hf.aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at h1
    exact h1.symm
  -- moments of the clamped coordinate
  have hclamp : ∀ p : ℝ, 0 < p →
      ∫ x, clampUnit (x i) ^ p ∂(Measure.infinitePi ν) = ℓ ^ ζ p := by
    intro p hp
    rw [hmarg (fun y => clampUnit y ^ p) (continuous_clampUnit.measurable.pow_const p)]
    rw [← (hν i).2.2 p hp]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_of_compl (hν i).2.1] with y hy
    rw [clampUnit_of_mem hy]
  have hmeas : Measurable (X ℓ) := by
    rw [hX]
    exact (measurable_const.mul (continuous_clampUnit.measurable.comp
      ((measurable_pi_apply i).comp measurable_fst))).mul
      ((measurable_signVariable s).comp measurable_snd)
  refine ⟨hmeas, fun ω => ?_, ?_, ?_, fun p hp => ?_⟩
  · -- the bound
    rw [hX]
    simp only
    rw [abs_mul, abs_of_nonneg (mul_nonneg hA.le (clampUnit_nonneg _))]
    have h1 : A * clampUnit (ω.1 i) ≤ A :=
      mul_le_of_le_one_right hA.le (clampUnit_le_one _)
    have h2 := abs_signVariable_le s ω.2
    have h3 : 0 ≤ A * clampUnit (ω.1 i) := mul_nonneg hA.le (clampUnit_nonneg _)
    nlinarith [abs_nonneg (signVariable s ω.2)]
  · -- centred
    rw [hX]
    simp only
    rw [integral_prod_mul (fun x : Ioo (0 : ℝ) 1 → ℝ => A * clampUnit (x i))
        (fun v => signVariable s v),
      integral_unitMeasure, integral_signVariable hs0 hs1, mul_zero]
  · -- the third moment
    rw [hX]
    have hfun : ∀ ω : (Ioo (0 : ℝ) 1 → ℝ) × ℝ, (A * clampUnit (ω.1 i) * signVariable s ω.2) ^ 3 =
        A ^ 3 * clampUnit (ω.1 i) ^ (3 : ℝ) * signVariable s ω.2 ^ 3 := by
      intro ω
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, mul_pow]
    simp only [hfun]
    rw [integral_prod_mul (fun x : Ioo (0 : ℝ) 1 → ℝ => A ^ 3 * clampUnit (x i) ^ (3 : ℝ))
        (fun v => signVariable s v ^ 3), integral_unitMeasure, integral_const_mul,
      hclamp 3 (by norm_num), integral_signVariable_cube hs0 hs1]
    have hA3 : A ^ 3 = c / 2 := by
      rw [hA_def, ← Real.rpow_natCast, ← Real.rpow_mul hc2.le]
      norm_num
    have hℓs : ℓ ^ ζ 3 * s = ℓ := by
      rw [hs_def, ← Real.rpow_add hℓ0]
      simp
    rw [hA3]
    linear_combination (-c) * hℓs
  · -- the absolute moments
    rw [hX]
    have hfun : ∀ ω : (Ioo (0 : ℝ) 1 → ℝ) × ℝ, |A * clampUnit (ω.1 i) * signVariable s ω.2| ^ p =
        A ^ p * clampUnit (ω.1 i) ^ p * |signVariable s ω.2| ^ p := by
      intro ω
      rw [abs_mul, abs_of_nonneg (mul_nonneg hA.le (clampUnit_nonneg _)),
        Real.mul_rpow (mul_nonneg hA.le (clampUnit_nonneg _)) (abs_nonneg _),
        Real.mul_rpow hA.le (clampUnit_nonneg _)]
    simp only [hfun]
    rw [integral_prod_mul (fun x : Ioo (0 : ℝ) 1 → ℝ => A ^ p * clampUnit (x i) ^ p)
        (fun v => |signVariable s v| ^ p), integral_unitMeasure, integral_const_mul,
      hclamp p hp, integral_abs_signVariable_rpow]
    have hAp : A ^ p = (c / 2) ^ (p / 3) := by
      rw [hA_def, ← Real.rpow_mul hc2.le]
      congr 1
      ring
    rw [hAp]
    ring

/-- The family of Proposition 3.9(b) has the exponent function `ζ` (with the value `0` at the
order `0`) in the sense of `HasExponents`, is uniformly bounded and centred, and satisfies the
exact signed third-moment law `E X_ℓ³ = -c ℓ` for `0 < ℓ < 1`. -/
theorem exists_unitPowerLaw_family_hasExponents {ζ : ℝ → ℝ} (hζ : IsBernstein ζ)
    (h3 : ζ 3 ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ), IsProbabilityMeasure P ∧
      HasExponents P X (fun p => if p = 0 then 0 else ζ p) ∧
      ∀ ℓ, 0 < ℓ → ℓ < 1 → (∀ ω, |X ℓ ω| ≤ 2 * (c / 2) ^ (1 / 3 : ℝ)) ∧
        ∫ ω, X ℓ ω ∂P = 0 ∧ ∫ ω, X ℓ ω ^ 3 ∂P = -(c * ℓ) := by
  obtain ⟨Ω, _, P, X, hP, hX⟩ := exists_unitPowerLaw_family hζ h3 hc
  refine ⟨Ω, inferInstance, P, X, hP, ⟨?_, fun p hp => ?_, fun p hp => ?_⟩,
    fun ℓ h1 h2 => ⟨(hX ℓ h1 h2).2.1, (hX ℓ h1 h2).2.2.1, (hX ℓ h1 h2).2.2.2.1⟩⟩
  · filter_upwards [eventually_small] with ℓ hs
    exact (hX ℓ hs.1 hs.2).1.aestronglyMeasurable
  · filter_upwards [eventually_small] with ℓ hs
    exact integrable_abs_rpow_of_bounded (hX ℓ hs.1 hs.2).1.aestronglyMeasurable hp
      (ae_of_all _ ((hX ℓ hs.1 hs.2).2.1))
  · rcases hp.eq_or_lt with rfl | hp
    · simp only [↓reduceIte]
      exact structureFunction_zero_hasScalingExponent _
    · simp only [hp.ne', ↓reduceIte]
      have hA : 0 < (c / 2) ^ (p / 3) * ((2 ^ p + 2) / 3) := by positivity
      refine hasScalingExponent_of_bounds (C := (c / 2) ^ (p / 3) * ((2 ^ p + 2) / 3)) hA ?_
      filter_upwards [eventually_small] with ℓ hs
      have h := (hX ℓ hs.1 hs.2).2.2.2.2 p hp
      simp only [structureFunction, absMoment, h]
      exact ⟨le_rfl, le_rfl⟩

/-! ### Examples -/

section Examples

open scoped ContDiff

/-- The functions `a + b p + d (1 - e^(-s p))` with `a, b, d, s ≥ 0` are Bernstein functions:
a killing term `a`, a drift `b` and a Lévy measure with a single atom of mass `d` at `s`. -/
theorem isBernstein_affine_add_exp {a b d s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hs : 0 ≤ s) : IsBernstein (fun p => a + b * p + d * (1 - Real.exp (-s * p))) := by
  have hderiv : deriv (fun p => a + b * p + d * (1 - Real.exp (-s * p))) =
      fun p => b + d * s * Real.exp (-s * p) := by
    funext p
    have h2 : HasDerivAt (fun p => Real.exp (-s * p)) (Real.exp (-s * p) * (-s * 1)) p :=
      ((hasDerivAt_id p).const_mul (-s)).exp
    have h3 : HasDerivAt (fun p => a + b * p + d * (1 - Real.exp (-s * p)))
        (0 + b * 1 + d * (0 - Real.exp (-s * p) * (-s * 1))) p :=
      ((hasDerivAt_const p a).fun_add ((hasDerivAt_id' p).const_mul b)).fun_add
        (((hasDerivAt_const p (1 : ℝ)).fun_sub h2).const_mul d)
    rw [h3.deriv]
    ring
  have hsmooth : ContDiff ℝ ∞ (fun p => a + b * p + d * (1 - Real.exp (-s * p))) := by
    fun_prop
  refine ⟨hsmooth.contDiffOn, fun p hp => ?_, fun n p hp => ?_⟩
  · have h1 : Real.exp (-s * p) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 := mul_nonneg hb hp.le
    have h3 := mul_nonneg hd (sub_nonneg.mpr h1)
    linarith
  · rw [iteratedDeriv_succ', hderiv]
    rcases n with _ | n
    · simp only [pow_zero, iteratedDeriv_zero, one_mul]
      have := Real.exp_pos (-s * p)
      positivity
    · rw [iteratedDeriv_const_add (Nat.succ_pos n), iteratedDeriv_const_mul_field,
        iteratedDeriv_exp_const_mul]
      have e : (-1 : ℝ) ^ (n + 1) * (d * s * ((-s) ^ (n + 1) * Real.exp (-s * p))) =
          d * s * s ^ (n + 1) * Real.exp (-s * p) := by
        rw [show (-s) ^ (n + 1) = (-1) ^ (n + 1) * s ^ (n + 1) by rw [← mul_pow]; ring]
        have : ((-1 : ℝ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by
          rw [← mul_pow]
          norm_num
        linear_combination (d * s * s ^ (n + 1) * Real.exp (-s * p)) * this
      rw [e]
      have := Real.exp_pos (-s * p)
      positivity

/-- Kolmogorov's exponent function takes the value `1` at `p = 3`. -/
theorem k41_three : k41 3 = 1 := by norm_num [k41]

/-- Kolmogorov's exponents `p / 3` form a Bernstein function. -/
theorem isBernstein_k41 : IsBernstein k41 :=
  (isBernstein_affine_add_exp (a := 0) (b := 1 / 3) (d := 0) (s := 0) le_rfl (by norm_num)
    le_rfl le_rfl).congr fun p _ => by simp only [k41]; ring

/-- The β-model exponents with `2 ≤ D ≤ 3` form a Bernstein function (on `p > 0`, where they equal
`(3 - D) + (D - 2) p / 3`). -/
theorem isBernstein_betaModel {D : ℝ} (hD2 : 2 ≤ D) (hD3 : D ≤ 3) : IsBernstein (betaModel D) :=
  (isBernstein_affine_add_exp (a := 3 - D) (b := (D - 2) / 3) (d := 0) (s := 0)
    (by linarith) (by linarith) le_rfl le_rfl).congr fun p hp => by
    simp only [betaModel, (ne_of_gt (mem_Ioi.mp hp)), ↓reduceIte]
    ring

/-- The She–Leveque exponents form a Bernstein function: `ζ_p = p/9 + 2 (1 - e^(-s p))` with
`s = (1/3) log (3/2)`. -/
theorem isBernstein_sheLeveque : IsBernstein sheLeveque := by
  have hs : 0 ≤ Real.log (3 / 2) / 3 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)
    positivity
  refine (isBernstein_affine_add_exp (a := 0) (b := 1 / 9) (d := 2) le_rfl (by norm_num)
    (by norm_num) hs).congr fun p _ => ?_
  have hlog : Real.log (2 / 3) = -Real.log (3 / 2) := by
    rw [← Real.log_inv]
    norm_num
  simp only [sheLeveque]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3), hlog,
    show -Real.log (3 / 2) * (p / 3) = -(Real.log (3 / 2) / 3) * p by ring]
  ring

/-- **The three classical models.**  Kolmogorov's exponents, the β-model exponents with
`2 ≤ D ≤ 3` and the She–Leveque exponents are Bernstein functions with `ζ 3 = 1`. -/
theorem isBernstein_models {D : ℝ} (hD2 : 2 ≤ D) (hD3 : D ≤ 3) :
    (IsBernstein k41 ∧ k41 3 = 1) ∧ (IsBernstein (betaModel D) ∧ betaModel D 3 = 1) ∧
      (IsBernstein sheLeveque ∧ sheLeveque 3 = 1) :=
  ⟨⟨isBernstein_k41, k41_three⟩, ⟨isBernstein_betaModel hD2 hD3, betaModel_three D⟩,
    ⟨isBernstein_sheLeveque, sheLeveque_three⟩⟩

/-- For `μ > 0` the log-normal (K62) exponents are not a Bernstein function: they are negative
at large orders. -/
theorem not_isBernstein_k62 {μ : ℝ} (hμ : 0 < μ) : ¬ IsBernstein (k62 μ) := by
  intro h
  have h6 : 0 < 6 / μ := by positivity
  have h1 := h.2.1 (4 + 6 / μ) (by positivity)
  have h2 := k62_neg hμ (show 3 + 6 / μ < 4 + 6 / μ by linarith)
  linarith

/-- An exponent function that is not differentiable at some positive order is not a Bernstein
function. -/
theorem not_isBernstein_of_not_differentiableAt {ζ : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (h : ¬ DifferentiableAt ℝ ζ p) : ¬ IsBernstein ζ :=
  fun hζ => h (differentiableAt_of_contDiffOn_Ioi hζ.1 hp)

/-- The function `min p 1` has a corner at `p = 1`. -/
theorem not_differentiableAt_min_one : ¬ DifferentiableAt ℝ (fun p : ℝ => min p 1) 1 := by
  intro h
  have h' : DifferentiableAt ℝ (fun p : ℝ => min p 1) ((fun x : ℝ => x + 1) 0) := by
    simpa using h
  have h2 : DifferentiableAt ℝ (fun x : ℝ => min (x + 1) 1) 0 :=
    h'.comp (0 : ℝ) (differentiableAt_fun_id.add_const 1)
  have h1 : DifferentiableAt ℝ (fun x : ℝ => x + 2 - 2 * min (x + 1) 1) 0 :=
    (differentiableAt_fun_id.add_const 2).sub (h2.const_mul 2)
  have h3 : (fun x : ℝ => x + 2 - 2 * min (x + 1) 1) = abs := by
    funext x
    rcases le_total x 0 with hx | hx
    · rw [min_eq_left (by linarith), abs_of_nonpos hx]
      ring
    · rw [min_eq_right (by linarith), abs_of_nonneg hx]
      ring
  rw [h3] at h1
  exact not_differentiableAt_abs_zero h1

/-- The exponent function `min p 1`, with its corner at `p = 1`, is not a Bernstein function. -/
theorem not_isBernstein_min_one : ¬ IsBernstein (fun p : ℝ => min p 1) :=
  not_isBernstein_of_not_differentiableAt one_pos not_differentiableAt_min_one

end Examples

/-- **The She–Leveque amplitude.**  For `0 < ℓ < 1`, the law of `ℓ^(1/9) ((2/3)^(1/3))^N`, with `N`
Poisson of mean `2 |log ℓ|`, is a unit power law for the She–Leveque exponents. -/
theorem isUnitPowerLaw_sheLeveque {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    IsUnitPowerLaw sheLeveque ℓ
      (logPoissonLaw (ℓ ^ (1 / 9 : ℝ)) ((2 / 3 : ℝ) ^ (1 / 3 : ℝ))
        (2 * |Real.log ℓ|).toNNReal) := by
  set c : ℝ := ℓ ^ (1 / 9 : ℝ) with hc_def
  set β : ℝ := (2 / 3 : ℝ) ^ (1 / 3 : ℝ) with hβ_def
  have hc0 : 0 < c := Real.rpow_pos_of_pos hℓ0 _
  have hc1 : c ≤ 1 := Real.rpow_le_one hℓ0.le hℓ1.le (by norm_num)
  have hβ0 : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have hβ1 : β ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hmem : ∀ n : ℕ, c * β ^ n ∈ Icc (0 : ℝ) 1 := fun n =>
    ⟨by positivity, by
      have h1 : β ^ n ≤ 1 := pow_le_one₀ hβ0.le hβ1
      have h2 : 0 ≤ β ^ n := by positivity
      nlinarith⟩
  refine ⟨inferInstance, ?_, fun p hp => ?_⟩
  · rw [logPoissonLaw, Measure.map_apply Measurable.of_discrete measurableSet_Icc.compl]
    have : (fun n : ℕ => c * β ^ n) ⁻¹' (Icc 0 1)ᶜ = ∅ := by
      ext n
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact hmem n
    rw [this, measure_empty]
  · have h1 : ∫ y, y ^ p ∂(logPoissonLaw c β (2 * |Real.log ℓ|).toNNReal) =
        ∫ y, |y| ^ p ∂(logPoissonLaw c β (2 * |Real.log ℓ|).toNNReal) := by
      rw [logPoissonLaw, integral_map (f := fun y : ℝ => y ^ p)
          Measurable.of_discrete.aemeasurable (measurable_id.pow_const p).aestronglyMeasurable,
        integral_map (f := fun y : ℝ => |y| ^ p) Measurable.of_discrete.aemeasurable
          (measurable_abs_rpow p).aestronglyMeasurable]
      congr 1
      funext n
      rw [abs_of_nonneg (hmem n).1]
    have hlog : |Real.log ℓ| = -Real.log ℓ := abs_of_neg (Real.log_neg hℓ0 hℓ1)
    rw [h1, integral_logPoissonLaw hc0 hβ0, Real.coe_toNNReal _ (by positivity), hc_def, hβ_def,
      ← Real.rpow_mul hℓ0.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3), hlog,
      sheLeveque, Real.rpow_add hℓ0, Real.rpow_def_of_pos hℓ0 (2 * (1 - (2 / 3 : ℝ) ^ (p / 3))),
      show (1 / 9 : ℝ) * p = p / 9 by ring, show (1 / 3 : ℝ) * p = p / 3 by ring]
    congr 2
    ring

/-- **Bounded families with the She–Leveque exponents.**  For `c > 0`, one probability space
carries a family `X_ℓ`, `0 < ℓ < 1`, with `|X_ℓ| ≤ 2 (c/2)^(1/3)`, zero mean, the signed third
moment `-c ℓ` and structure functions that follow exact power laws with the She–Leveque exponents
at every order `p > 0` and every `0 < ℓ < 1`. -/
theorem exists_sheLeveque_family {c : ℝ} (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ), IsProbabilityMeasure P ∧
      ∀ ℓ, 0 < ℓ → ℓ < 1 → Measurable (X ℓ) ∧ (∀ ω, |X ℓ ω| ≤ 2 * (c / 2) ^ (1 / 3 : ℝ)) ∧
        ∫ ω, X ℓ ω ∂P = 0 ∧ ∫ ω, X ℓ ω ^ 3 ∂P = -(c * ℓ) ∧
        ∀ p, 0 < p →
          ∫ ω, |X ℓ ω| ^ p ∂P = (c / 2) ^ (p / 3) * ((2 ^ p + 2) / 3) * ℓ ^ sheLeveque p :=
  exists_unitPowerLaw_family isBernstein_sheLeveque sheLeveque_three.le hc

/-- **Multiplicativity of unit power laws.**  If `ν`, `ν'` and `ν''` are unit power laws for `ζ`
at `ℓ`, `ℓ'` and `ℓ ℓ'` (with `ℓ, ℓ' ≥ 0`), then `ν''` is the law of the product of independent
variables with laws `ν` and `ν'`.  In logarithmic variables this gives the convolution identity
`μ_{λ+λ'} = μ_λ ∗ μ_{λ'}` of the paper (`IsUnitPowerLaw.logLaw_mul` in `Intermittency.Remarks`). -/
theorem IsUnitPowerLaw.eq_map_mul {ζ : ℝ → ℝ} {ℓ ℓ' : ℝ} {ν ν' ν'' : Measure ℝ} (hℓ : 0 ≤ ℓ)
    (hℓ' : 0 ≤ ℓ') (h : IsUnitPowerLaw ζ ℓ ν) (h' : IsUnitPowerLaw ζ ℓ' ν')
    (h'' : IsUnitPowerLaw ζ (ℓ * ℓ') ν'') :
    ν'' = (ν.prod ν').map (fun z => z.1 * z.2) := by
  have := h.1
  have := h'.1
  have := h''.1
  have hmul : Measurable (fun z : ℝ × ℝ => z.1 * z.2) := measurable_fst.mul measurable_snd
  refine measure_eq_of_integral_pow_eq h''.2.1 ?_ fun k => ?_
  · rw [Measure.map_apply hmul measurableSet_Icc.compl]
    refine measure_mono_null (t := ((Icc 0 1)ᶜ ×ˢ univ) ∪ (univ ×ˢ (Icc 0 1)ᶜ)) ?_ ?_
    · intro z hz
      by_cases h1 : z.1 ∈ Icc (0 : ℝ) 1
      · by_cases h2 : z.2 ∈ Icc (0 : ℝ) 1
        · have h3 : z.1 * z.2 ≤ 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
          exact absurd ⟨mul_nonneg h1.1 h2.1, h3⟩ hz
        · exact Or.inr ⟨mem_univ _, h2⟩
      · exact Or.inl ⟨h1, mem_univ _⟩
    · refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, h.2.1, zero_mul]
      · rw [Measure.prod_prod, h'.2.1, mul_zero]
  · rw [integral_map hmul.aemeasurable (continuous_pow k).aestronglyMeasurable]
    simp_rw [mul_pow]
    rw [integral_prod_mul (fun x : ℝ => x ^ k) (fun y : ℝ => y ^ k)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have e : ∀ μ : Measure ℝ, ∫ x, x ^ k ∂μ = ∫ x, x ^ (k : ℝ) ∂μ := fun μ => by
        simp_rw [Real.rpow_natCast]
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [e, e, e, h''.2.2 _ hk', h.2.2 _ hk', h'.2.2 _ hk', Real.mul_rpow hℓ hℓ']

end Intermittency
