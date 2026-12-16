/-
Intermittency/Hausdorff.lean

The Hausdorff moment problem on [0, 1]: a finite measure on [0, 1] is determined by its moments,
and the moment sequences of probability measures on [0, 1] are exactly the completely monotone
sequences that start at one.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib

/-!
# The Hausdorff moment problem on `[0, 1]`

For a real sequence `m`, `negDiff m j k = ∑_{i ≤ j} (-1)^i C(j, i) m (k + i)` is the iterated
difference `(-Δ)^j m k`.  The sequence is completely monotone when all of these numbers are
nonnegative.  This file proves the three parts of Hausdorff's theorem for measures on `ℝ` that
vanish outside `[0, 1]`.

* `measure_eq_of_integral_pow_eq` (uniqueness): two finite measures that vanish outside `[0, 1]`
  and have the same moments of every integer order are equal.  By the Weierstrass theorem the
  polynomials are uniformly dense in the continuous functions on `[0, 1]`, so the two measures
  give the same integral to every bounded continuous function.
* `negDiff_integral_pow_nonneg` (necessity): the moment sequence of a finite measure on `[0, 1]`
  is completely monotone, because its iterated differences are the integrals of
  `x ^ k (1 - x) ^ j`.
* `exists_probabilityMeasure_integral_pow_eq` (existence): a completely monotone sequence with
  `m 0 = 1` is the moment sequence of a probability measure on `[0, 1]`.  The `n`-th
  approximation puts the nonnegative weight `C(n, k) (-Δ)^(n-k) m k` at the point `k / n`.
  These weights reproduce the factorial moments exactly, `∑_k w_{n,k} C(k, j) = C(n, j) m j`,
  so the `j`-th moment of the approximation differs from `m j` by at most
  `(1 + |m j|) j² / n`.  The space of probability measures on `[0, 1]` is compact, and every
  cluster point of the approximations has the moments `m`.

`negDiff` and the three theorems above form the interface of this file.  The auxiliary
definitions and lemmas live in the namespace `Intermittency.HausdorffMoment`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-- The iterated differences `(-Δ)^j m k = ∑_{i=0}^{j} (-1)^i C(j,i) m (k+i)` of a sequence. -/
def negDiff (m : ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * m (k + i)

namespace HausdorffMoment

/-! ### Measures on `ℝ` that vanish outside `[0, 1]` -/

/-- For a measure that vanishes outside `[0, 1]`, almost every point lies in `[0, 1]`. -/
lemma ae_mem_Icc_of_measure_compl_eq_zero {μ : Measure ℝ} (hμ : μ (Icc 0 1)ᶜ = 0) :
    ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
  mem_ae_iff.mpr hμ

/-- A continuous function is integrable for a finite measure that vanishes outside `[0, 1]`. -/
lemma integrable_of_measure_compl_Icc_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc 0 1)ᶜ = 0) {g : ℝ → ℝ} (hg : Continuous g) : Integrable g μ := by
  have h : μ.restrict (Icc 0 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_of_measure_compl_eq_zero hμ)
  rw [← h]
  exact hg.integrableOn_Icc

/-- A function bounded by `ε` on `[0, 1]` has integral at most `ε` times the total mass, for a
finite measure that vanishes outside `[0, 1]`. -/
lemma abs_integral_le_of_abs_le_on_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Icc 0 1)ᶜ = 0) {g : ℝ → ℝ} {ε : ℝ} (hg : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ ε) :
    |∫ x, g x ∂μ| ≤ ε * μ.real univ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := ε)
    (by
      filter_upwards [ae_mem_Icc_of_measure_compl_eq_zero hμ] with x hx
      rw [Real.norm_eq_abs]
      exact hg x hx)
  rwa [Real.norm_eq_abs] at h

/-! ### Necessity: moment sequences are completely monotone -/

/-- The binomial expansion `x^k (1 - x)^j = ∑_{i ≤ j} (-1)^i C(j, i) x^(k+i)`. -/
lemma pow_mul_one_sub_pow_eq_sum (j k : ℕ) (x : ℝ) :
    x ^ k * (1 - x) ^ j =
      ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * x ^ (k + i) := by
  rw [show (1 - x) = -x + 1 by ring, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [one_pow, neg_pow, pow_add]
  ring

/-- The iterated differences of the moment sequence of a finite measure on `[0, 1]` are the
integrals of `x^k (1 - x)^j`. -/
lemma negDiff_integral_pow_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0)
    (j k : ℕ) :
    negDiff (fun k => ∫ x, x ^ k ∂μ) j k = ∫ x, x ^ k * (1 - x) ^ j ∂μ := by
  simp_rw [pow_mul_one_sub_pow_eq_sum j k]
  rw [integral_finsetSum _ (fun i _ => integrable_of_measure_compl_Icc_eq_zero hμ (by fun_prop))]
  unfold negDiff
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_const_mul]

end HausdorffMoment

open HausdorffMoment

/-- The moment sequence of a finite measure on `[0,1]` is completely monotone. -/
theorem negDiff_integral_pow_nonneg {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ (Icc 0 1)ᶜ = 0)
    (j k : ℕ) : 0 ≤ negDiff (fun k => ∫ x, x ^ k ∂μ) j k := by
  rw [negDiff_integral_pow_eq hμ]
  apply integral_nonneg_of_ae
  filter_upwards [ae_mem_Icc_of_measure_compl_eq_zero hμ] with x hx
  exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)

/-! ### Uniqueness -/

namespace HausdorffMoment

/-- Two finite measures that vanish outside `[0, 1]` and have the same moments give the same
integral to every polynomial. -/
lemma integral_eval_eq_of_integral_pow_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Icc 0 1)ᶜ = 0) (hν : ν (Icc 0 1)ᶜ = 0)
    (h : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) (p : Polynomial ℝ) :
    ∫ x, p.eval x ∂μ = ∫ x, p.eval x ∂ν := by
  simp only [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (fun i _ => integrable_of_measure_compl_Icc_eq_zero hμ (by fun_prop)),
    integral_finsetSum _ (fun i _ => integrable_of_measure_compl_Icc_eq_zero hν (by fun_prop))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_const_mul, integral_const_mul, h i]

end HausdorffMoment

/-- Uniqueness: two finite measures on `ℝ` that vanish outside `[0,1]` and have the same moments
of every integer order are equal. -/
theorem measure_eq_of_integral_pow_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Icc 0 1)ᶜ = 0) (hν : ν (Icc 0 1)ᶜ = 0)
    (h : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  set C : ℝ := μ.real univ + ν.real univ with hC
  have hC0 : 0 ≤ C := add_nonneg measureReal_nonneg measureReal_nonneg
  apply eq_of_forall_dist_le
  intro ε hε
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
    (ε / (C + 1)) hδ
  have hfp : ∀ x ∈ Icc (0 : ℝ) 1, |f x - p.eval x| ≤ ε / (C + 1) := fun x hx => by
    rw [abs_sub_comm]
    exact (hp x hx).le
  have h1 := abs_integral_le_of_abs_le_on_Icc hμ hfp
  have h2 := abs_integral_le_of_abs_le_on_Icc hν hfp
  rw [integral_sub (f.integrable μ)
    (integrable_of_measure_compl_Icc_eq_zero hμ (Polynomial.continuous p))] at h1
  rw [integral_sub (f.integrable ν)
    (integrable_of_measure_compl_Icc_eq_zero hν (Polynomial.continuous p))] at h2
  have hpe := integral_eval_eq_of_integral_pow_eq hμ hν h p
  rw [Real.dist_eq]
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
      = |(∫ x, f x ∂μ - ∫ x, p.eval x ∂μ) - (∫ x, f x ∂ν - ∫ x, p.eval x ∂ν)| := by
        rw [hpe]
        congr 1
        ring
    _ ≤ |∫ x, f x ∂μ - ∫ x, p.eval x ∂μ| + |∫ x, f x ∂ν - ∫ x, p.eval x ∂ν| := abs_sub _ _
    _ ≤ ε / (C + 1) * μ.real univ + ε / (C + 1) * ν.real univ := add_le_add h1 h2
    _ = ε * (C / (C + 1)) := by
        rw [hC]
        ring
    _ ≤ ε * 1 := by
        gcongr
        rw [div_le_one (by linarith)]
        linarith
    _ = ε := mul_one ε

namespace HausdorffMoment

/-! ### Combinatorial identities for the iterated differences -/

/-- The zeroth iterated difference is the sequence itself. -/
lemma negDiff_zero (m : ℕ → ℝ) (k : ℕ) : negDiff m 0 k = m k := by
  simp only [negDiff, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self,
    Nat.cast_one, mul_one, add_zero, one_mul]

/-- Pascal's rule for the iterated differences:
`(-Δ)^(r+1) m k = (-Δ)^r m k - (-Δ)^r m (k+1)`. -/
lemma negDiff_succ (m : ℕ → ℝ) (r k : ℕ) :
    negDiff m (r + 1) k = negDiff m r k - negDiff m r (k + 1) := by
  have h1 : negDiff m r k = ∑ i ∈ Finset.range (r + 1),
      (-1 : ℝ) ^ (i + 1) * (r.choose (i + 1) : ℝ) * m (k + (i + 1)) + m k := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : r < r + 1), Nat.cast_zero,
      mul_zero, zero_mul, add_zero, negDiff,
      Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * (r.choose i : ℝ) * m (k + i)) r]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, one_mul]
  have h2 : negDiff m (r + 1) k = ∑ i ∈ Finset.range (r + 1),
      ((-1 : ℝ) ^ (i + 1) * (r.choose (i + 1) : ℝ) * m (k + (i + 1)) -
        (-1 : ℝ) ^ i * (r.choose i : ℝ) * m (k + 1 + i)) + m k := by
    rw [negDiff,
      Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * ((r + 1).choose i : ℝ) * m (k + i)) (r + 1)]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Nat.choose_succ_succ', Nat.cast_add, show k + 1 + i = k + (i + 1) by ring, pow_succ]
      ring
    · simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, one_mul]
  rw [h2, h1, Finset.sum_sub_distrib, negDiff]
  ring

/-- Binomial inversion: `∑_{l ≤ N} C(N, l) (-Δ)^(N-l) m (j+l) = m j`. -/
lemma sum_choose_mul_negDiff (m : ℕ → ℝ) (N : ℕ) : ∀ j : ℕ,
    ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * negDiff m (N - l) (j + l) = m j := by
  induction N with
  | zero =>
    intro j
    simp only [zero_add, Finset.range_one, zero_tsub, negDiff_zero, Finset.sum_singleton,
      Nat.choose_self, Nat.cast_one, add_zero, one_mul]
  | succ N ih =>
    intro j
    rw [← ih j]
    have hB : ∑ l ∈ Finset.range (N + 1),
          (N.choose (l + 1) : ℝ) * negDiff m (N - l) (j + (l + 1)) =
        ∑ l ∈ Finset.range N, (N.choose (l + 1) : ℝ) * negDiff m (N - l) (j + (l + 1)) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : N < N + 1), Nat.cast_zero,
        zero_mul, add_zero]
    have hC : ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * negDiff m (N - l + 1) (j + l) =
        ∑ l ∈ Finset.range N, (N.choose (l + 1) : ℝ) * negDiff m (N - l) (j + (l + 1)) +
          negDiff m (N + 1) j := by
      rw [Finset.sum_range_succ'
        (fun l => (N.choose l : ℝ) * negDiff m (N - l + 1) (j + l)) N]
      congr 1
      · refine Finset.sum_congr rfl (fun l hl => ?_)
        rw [Finset.mem_range] at hl
        rw [show N - (l + 1) + 1 = N - l by omega]
      · simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, add_zero, one_mul]
    have hD : ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * negDiff m (N - l) (j + l) =
        ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * negDiff m (N - l + 1) (j + l) +
          ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * negDiff m (N - l) (j + (l + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [negDiff_succ, show j + (l + 1) = j + l + 1 by ring]
      ring
    have hE : ∑ l ∈ Finset.range (N + 1 + 1),
          ((N + 1).choose l : ℝ) * negDiff m (N + 1 - l) (j + l) =
        ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * negDiff m (N - l) (j + (l + 1)) +
          ∑ l ∈ Finset.range (N + 1), (N.choose (l + 1) : ℝ) * negDiff m (N - l) (j + (l + 1)) +
          negDiff m (N + 1) j := by
      rw [Finset.sum_range_succ'
        (fun l => ((N + 1).choose l : ℝ) * negDiff m (N + 1 - l) (j + l)) (N + 1),
        ← Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Nat.choose_succ_succ', Nat.cast_add, show N + 1 - (l + 1) = N - l by omega]
        ring
      · simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, add_zero, one_mul]
    rw [hE, hD, hC, hB]
    ring

/-- The weight of the point `k / n` in the `n`-th discrete approximation of a moment
sequence `m`: `C(n, k) (-Δ)^(n-k) m k`. -/
def hausdorffWeight (m : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * negDiff m (n - k) k

/-- The weights reproduce the factorial moments exactly: `∑_k w_{n,k} C(k, j) = C(n, j) m j`
for `j ≤ n`. -/
lemma sum_hausdorffWeight_mul_choose (m : ℕ → ℝ) {n j : ℕ} (hjn : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k * (k.choose j : ℝ) =
      (n.choose j : ℝ) * m j := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hjn
  have hzero : ∑ k ∈ Finset.range j, hausdorffWeight m (j + N) k * (k.choose j : ℝ) = 0 :=
    Finset.sum_eq_zero (fun k hk => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero])
  rw [show j + N + 1 = j + (N + 1) by ring, Finset.sum_range_add, hzero, zero_add,
    ← sum_choose_mul_negDiff m N j, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have hl' : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hc : ((j + N).choose (j + l) : ℝ) * ((j + l).choose j : ℝ) =
      ((j + N).choose j : ℝ) * (N.choose l : ℝ) := by
    have h := Nat.choose_mul (n := j + N) (k := j + l) (s := j) (by omega)
    rw [show j + N - j = N by omega, show j + l - j = l by omega] at h
    exact_mod_cast h
  unfold hausdorffWeight
  rw [show j + N - (j + l) = N - l by omega]
  linear_combination negDiff m (N - l) (j + l) * hc

/-- The total weight of the `n`-th approximation is `m 0`. -/
lemma sum_hausdorffWeight (m : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k = m 0 := by
  simpa only [Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul] using
    sum_hausdorffWeight_mul_choose m (Nat.zero_le n)

/-! ### Falling products -/

/-- `∏_{i<j} (k - i) = j! C(k, j)` for natural numbers `k` and `j`. -/
lemma prod_range_natCast_sub (k j : ℕ) :
    ∏ i ∈ Finset.range j, ((k : ℝ) - i) = (j.factorial : ℝ) * (k.choose j : ℝ) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one,
      Nat.choose_zero_right, mul_one]
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]
    rcases le_or_gt j k with h | h
    · have h' := Nat.choose_succ_right_eq k j
      have h'' : (k.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (k.choose j : ℝ) * ((k : ℝ) - j) := by
        rw [← Nat.cast_sub h]
        exact_mod_cast h'
      push_cast
      linear_combination (-(j.factorial : ℝ)) * h''
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : k < j + 1)]
      simp only [Nat.cast_zero, mul_zero, zero_mul]

/-- The falling product `∏_{i<j} (x - i/n)`.  At `x = k / n` it equals `j! C(k, j) / n^j`. -/
noncomputable def fallingProd (n j : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.range j, (x - (i : ℝ) / n)

/-- At the grid point `k / n` the falling product equals `j! C(k, j) / n^j`. -/
lemma fallingProd_natCast_div (n j k : ℕ) :
    fallingProd n j ((k : ℝ) / n) = (j.factorial : ℝ) * (k.choose j : ℝ) / (n : ℝ) ^ j := by
  unfold fallingProd
  rw [Finset.prod_congr rfl (fun (i : ℕ) _ => (sub_div (k : ℝ) (i : ℝ) n).symm),
    Finset.prod_div_distrib,
    prod_range_natCast_sub, Finset.prod_const, Finset.card_range]

/-- The weights integrate the falling product exactly: for `j ≤ n`,
`∑_k w_{n,k} P(k/n) = P(n/n) m j` with `P = fallingProd n j`. -/
lemma sum_hausdorffWeight_mul_fallingProd (m : ℕ → ℝ) {n j : ℕ} (hjn : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k * fallingProd n j ((k : ℝ) / n) =
      fallingProd n j ((n : ℝ) / n) * m j := by
  simp only [fallingProd_natCast_div]
  calc ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k *
        ((j.factorial : ℝ) * (k.choose j : ℝ) / (n : ℝ) ^ j)
      = (j.factorial : ℝ) / (n : ℝ) ^ j *
          ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k * (k.choose j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
    _ = (j.factorial : ℝ) * (n.choose j : ℝ) / (n : ℝ) ^ j * m j := by
        rw [sum_hausdorffWeight_mul_choose m hjn]
        ring

/-- If all factors lie in `[-1, 1]`, two finite products differ by at most the sum of the
differences of their factors. -/
lemma abs_prod_sub_prod_le (a b : ℕ → ℝ) (j : ℕ) (ha : ∀ i < j, |a i| ≤ 1)
    (hb : ∀ i < j, |b i| ≤ 1) :
    |∏ i ∈ Finset.range j, a i - ∏ i ∈ Finset.range j, b i| ≤
      ∑ i ∈ Finset.range j, |a i - b i| := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, sub_self, abs_zero, Finset.sum_empty,
      le_refl]
  | succ j ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have h1 := ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))
    have hpb : |∏ i ∈ Finset.range j, b i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _)
        (fun i hi => hb i (by rw [Finset.mem_range] at hi; omega))
    have haj : |a j| ≤ 1 := ha j (by omega)
    calc |(∏ i ∈ Finset.range j, a i) * a j - (∏ i ∈ Finset.range j, b i) * b j|
        = |(∏ i ∈ Finset.range j, a i - ∏ i ∈ Finset.range j, b i) * a j +
            (∏ i ∈ Finset.range j, b i) * (a j - b j)| := by
          congr 1
          ring
      _ ≤ |(∏ i ∈ Finset.range j, a i - ∏ i ∈ Finset.range j, b i) * a j| +
            |(∏ i ∈ Finset.range j, b i) * (a j - b j)| := abs_add_le _ _
      _ = |∏ i ∈ Finset.range j, a i - ∏ i ∈ Finset.range j, b i| * |a j| +
            |∏ i ∈ Finset.range j, b i| * |a j - b j| := by
          rw [abs_mul, abs_mul]
      _ ≤ (∑ i ∈ Finset.range j, |a i - b i|) * 1 + 1 * |a j - b j| :=
          add_le_add
            (mul_le_mul h1 haj (abs_nonneg _) (Finset.sum_nonneg (fun i _ => abs_nonneg _)))
            (mul_le_mul_of_nonneg_right hpb (abs_nonneg _))
      _ = ∑ i ∈ Finset.range j, |a i - b i| + |a j - b j| := by ring

/-- On `[0, 1]`, `x ^ j` and the falling product `fallingProd n j x` differ by at most
`j² / n` when `j ≤ n`. -/
lemma abs_pow_sub_fallingProd_le {n j : ℕ} (hjn : j ≤ n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x ^ j - fallingProd n j x| ≤ (j : ℝ) ^ 2 / n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hi : ∀ i < j, (0 : ℝ) ≤ (i : ℝ) / n ∧ (i : ℝ) / n ≤ 1 := fun i hi =>
    ⟨div_nonneg (Nat.cast_nonneg i) hn,
      div_le_one_of_le₀ (by exact_mod_cast (show i ≤ n by omega)) hn⟩
  have hx' : |x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  unfold fallingProd
  rw [show x ^ j = ∏ _i ∈ Finset.range j, x by rw [Finset.prod_const, Finset.card_range]]
  calc |∏ _i ∈ Finset.range j, x - ∏ i ∈ Finset.range j, (x - (i : ℝ) / n)|
      ≤ ∑ i ∈ Finset.range j, |x - (x - (i : ℝ) / n)| :=
        abs_prod_sub_prod_le (fun _ => x) (fun i => x - (i : ℝ) / n) j (fun _ _ => hx')
          (fun i hi' => by
            obtain ⟨h1, h2⟩ := hi i hi'
            rw [abs_le]
            constructor <;> linarith [hx.1, hx.2])
    _ = ∑ i ∈ Finset.range j, (i : ℝ) / n := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [sub_sub_cancel, abs_of_nonneg (div_nonneg (Nat.cast_nonneg i) hn)]
    _ ≤ ∑ _i ∈ Finset.range j, (j : ℝ) / n := by
        refine Finset.sum_le_sum (fun i hi' => ?_)
        gcongr
        exact_mod_cast (Finset.mem_range.mp hi').le
    _ = (j : ℝ) ^ 2 / n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ### The discrete approximations -/

/-- For `k ≤ n` the grid point `k / n` lies in `[0, 1]`. -/
lemma natCast_div_mem_Icc {n k : ℕ} (hk : k ≤ n) : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n),
    div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg n)⟩

/-- The grid point `k / n` as a point of the unit interval (clamped to `[0, 1]`). -/
noncomputable def gridPt (n k : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)

/-- For `k ≤ n` no clamping occurs: the grid point is `k / n`. -/
lemma coe_gridPt {n k : ℕ} (hk : k ≤ n) : (gridPt n k : ℝ) = (k : ℝ) / n := by
  rw [gridPt, Set.projIcc_of_mem zero_le_one (natCast_div_mem_Icc hk)]

/-- The `n`-th discrete approximation: the weight `hausdorffWeight m n k` at the point `k / n`,
for `k = 0, …, n`. -/
noncomputable def hausdorffApprox (m : ℕ → ℝ) (n : ℕ) : Measure unitInterval :=
  ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (hausdorffWeight m n k) • Measure.dirac (gridPt n k)

/-- Integrals against the `n`-th approximation are weighted sums over the grid points. -/
lemma integral_hausdorffApprox (m : ℕ → ℝ) {n : ℕ} (hw : ∀ k, 0 ≤ hausdorffWeight m n k)
    (f : unitInterval → ℝ) :
    ∫ x, f x ∂(hausdorffApprox m n) =
      ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k * f (gridPt n k) := by
  unfold hausdorffApprox
  rw [integral_finsetSum_measure
    (fun k _ => (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k), smul_eq_mul]

/-- With nonnegative weights and `m 0 = 1`, the `n`-th approximation is a probability
measure. -/
lemma hausdorffApprox_univ (m : ℕ → ℝ) (h0 : m 0 = 1) {n : ℕ}
    (hw : ∀ k, 0 ≤ hausdorffWeight m n k) : hausdorffApprox m n univ = 1 := by
  rw [hausdorffApprox, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hw k), sum_hausdorffWeight, h0,
    ENNReal.ofReal_one]

/-- The `j`-th moment of the `n`-th approximation is `∑_k w_{n,k} (k / n)^j`. -/
lemma integral_pow_hausdorffApprox (m : ℕ → ℝ) {n : ℕ} (hw : ∀ k, 0 ≤ hausdorffWeight m n k)
    (j : ℕ) :
    ∫ x, (x : ℝ) ^ j ∂(hausdorffApprox m n) =
      ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k * ((k : ℝ) / n) ^ j := by
  rw [integral_hausdorffApprox m hw]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [coe_gridPt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- The `j`-th moment of the `n`-th approximation differs from `m j` by at most
`(1 + |m j|) j² / n`. -/
lemma abs_integral_pow_hausdorffApprox_sub_le (m : ℕ → ℝ) (h0 : m 0 = 1) {n j : ℕ}
    (hw : ∀ k, 0 ≤ hausdorffWeight m n k) (hjn : j ≤ n) (hn : 1 ≤ n) :
    |∫ x, (x : ℝ) ^ j ∂(hausdorffApprox m n) - m j| ≤ (1 + |m j|) * ((j : ℝ) ^ 2 / n) := by
  rw [integral_pow_hausdorffApprox m hw j]
  have hn' : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsum : ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k = 1 := by
    rw [sum_hausdorffWeight, h0]
  have hid := sum_hausdorffWeight_mul_fallingProd m hjn
  rw [div_self hn'] at hid
  have hb1 : |1 - fallingProd n j 1| ≤ (j : ℝ) ^ 2 / n := by
    have h := abs_pow_sub_fallingProd_le hjn (x := 1) ⟨zero_le_one, le_rfl⟩
    rwa [one_pow] at h
  have e : ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k * ((k : ℝ) / n) ^ j - m j =
      ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k *
          (((k : ℝ) / n) ^ j - fallingProd n j ((k : ℝ) / n)) +
        (fallingProd n j 1 - 1) * m j := by
    simp only [mul_sub, Finset.sum_sub_distrib, hid]
    ring
  rw [e]
  have h1 : |∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k *
      (((k : ℝ) / n) ^ j - fallingProd n j ((k : ℝ) / n))| ≤ (j : ℝ) ^ 2 / n := by
    calc _ ≤ ∑ k ∈ Finset.range (n + 1), |hausdorffWeight m n k *
          (((k : ℝ) / n) ^ j - fallingProd n j ((k : ℝ) / n))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k *
          |((k : ℝ) / n) ^ j - fallingProd n j ((k : ℝ) / n)| := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (hw k)]
      _ ≤ ∑ k ∈ Finset.range (n + 1), hausdorffWeight m n k * ((j : ℝ) ^ 2 / n) := by
          refine Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left ?_ (hw k))
          exact abs_pow_sub_fallingProd_le hjn
            (natCast_div_mem_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      _ = (j : ℝ) ^ 2 / n := by
          rw [← Finset.sum_mul, hsum, one_mul]
  have h2 : |(fallingProd n j 1 - 1) * m j| ≤ (j : ℝ) ^ 2 / n * |m j| := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (j : ℝ) ^ 2 / n + (j : ℝ) ^ 2 / n * |m j| := add_le_add h1 h2
    _ = (1 + |m j|) * ((j : ℝ) ^ 2 / n) := by ring

/-- The moments of the discrete approximations converge to the prescribed moments. -/
lemma tendsto_integral_pow_hausdorffApprox (m : ℕ → ℝ) (h0 : m 0 = 1)
    (hw : ∀ n k, 0 ≤ hausdorffWeight m n k) (j : ℕ) :
    Tendsto (fun n => ∫ x, (x : ℝ) ^ j ∂(hausdorffApprox m n)) atTop (𝓝 (m j)) := by
  have hlim : Tendsto (fun n : ℕ => (1 + |m j|) * ((j : ℝ) ^ 2 / n)) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat ((j : ℝ) ^ 2)).const_mul (1 + |m j|)
    rwa [mul_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (max j 1)] with n hn
  rw [Real.norm_eq_abs]
  exact abs_integral_pow_hausdorffApprox_sub_le m h0 (hw n) (le_of_max_le_left hn)
    (le_of_max_le_right hn)

end HausdorffMoment

/-! ### Existence -/

/-- Hausdorff's moment theorem: a completely monotone sequence with `m 0 = 1` is the moment
sequence of a probability measure on `[0,1]`. -/
theorem exists_probabilityMeasure_integral_pow_eq (m : ℕ → ℝ) (h0 : m 0 = 1)
    (hm : ∀ j k, 0 ≤ negDiff m j k) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Icc 0 1)ᶜ = 0 ∧ ∀ k : ℕ, ∫ x, x ^ k ∂μ = m k := by
  have hw : ∀ n k, 0 ≤ hausdorffWeight m n k := fun n k =>
    mul_nonneg (Nat.cast_nonneg _) (hm _ _)
  let P : ℕ → ProbabilityMeasure unitInterval := fun n =>
    ⟨hausdorffApprox m n, ⟨hausdorffApprox_univ m h0 (hw n)⟩⟩
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (map P atTop)
  have hmom : ∀ j : ℕ, ∫ x, (x : ℝ) ^ j ∂(ν : Measure unitInterval) = m j := by
    intro j
    let g : C(unitInterval, ℝ) := ⟨fun x => (x : ℝ) ^ j, by fun_prop⟩
    have hcont := ProbabilityMeasure.continuous_integral_continuousMap g
    have hcl := (show MapClusterPt ν atTop P from hν).continuousAt_comp hcont.continuousAt
    have hlim : Tendsto ((fun μ : ProbabilityMeasure unitInterval =>
        ∫ x, g x ∂(μ : Measure unitInterval)) ∘ P) atTop (𝓝 (m j)) :=
      tendsto_integral_pow_hausdorffApprox m h0 hw j
    exact eq_of_nhds_neBot (hcl.clusterPt.mono hlim)
  refine ⟨(ν : Measure unitInterval).map Subtype.val, inferInstance, ?_, fun k => ?_⟩
  · have hempty : (Subtype.val : unitInterval → ℝ) ⁻¹' (Icc 0 1)ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem (fun x hx => hx x.2)
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl, hempty, measure_empty]
  · rw [integral_map measurable_subtype_coe.aemeasurable
      (continuous_pow k).aestronglyMeasurable]
    exact hmom k

end Intermittency
