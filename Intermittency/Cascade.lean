/-
Intermittency/Cascade.lean

Random multiplicative cascades along one branch: exact structure functions, their
exponents, and the anomaly forced by multipliers of mean one.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Universal

/-!
# Random multiplicative cascades

The exponents of the classical phenomenological models of intermittency (Kolmogorov–Obukhov
1962; the β-model of Frisch, Sulem and Nelkin; She–Leveque, in the log-Poisson form due to
Dubrulle and to She and Waymire) can be represented by random multiplicative cascades: the
coarse-grained dissipation at scale `ℓ_n = λ^(-n)` is a product `|W_0| |W_1| ⋯ |W_(n-1)|` of
independent identically distributed multipliers.

We study the one-branch version of such a model and adopt the simplified magnitude prescription
`|δu_n| = (ε_n ℓ_n)^(1/3)`, which corresponds to setting the dimensionless random factor in
Kolmogorov's refined similarity hypothesis equal to one.  The scale is interpolated piecewise
constantly: the depth at scale `0 < ℓ ≤ 1` is `n(ℓ) = ⌊log (1/ℓ) / log λ⌋` (a natural-number
floor, equal to `0` when the quotient is negative).

This file computes the structure functions of this model exactly:

* `cascade_structureFunction`: `S_p(ℓ) = (λ^(-p/3) E|W|^(p/3)) ^ n(ℓ)`;
* `cascade_hasScalingExponent`: `ζ_p = p/3 - log_λ E|W|^(p/3)`;
* `cascade_hasExponents`: the cascade is a family with exponents in the sense of
  `Intermittency.Universal`, so all the constraints proved there apply to it;
* `canonicalCascade_three`: for `λ > 1`, mean conservation `E|W| = 1` implies `ζ_3 = 1`;
* `canonicalCascade_anomalous`: if in addition `|W|` is not almost surely constant, then
  `ζ_p < p/3` at every order `p > 3` for which the multiplier moment `E|W|^(p/3)` is finite
  (strict Jensen).

**Scope and conventions.**  The increments of this model are nonnegative: it is a model of the
*magnitude* of velocity increments along one branch of a cascade, with no spatial cascade tree
and no signed flux.  It is a model, not a consequence of the Navier–Stokes equations.  The
moment identities are stated with Lean's conventions: a non-integrable multiplier power has
integral `0`, and for orders `p < 0` one has `0 ^ (p/3) = 0`, so negative-order statements agree
with the usual ones only when the multipliers are almost surely nonzero.  The exponent theorems
assume `0 < E|W|^(p/3)`, which excludes the non-integrable case.
-/

@[expose] public section

open Filter Topology Set MeasureTheory ProbabilityTheory

namespace Intermittency

/-! ### The depth of the cascade at scale `ℓ` -/

/-- The number of cascade steps needed to reach the scale `ℓ` with scale ratio `lam`:
`n(ℓ) = ⌊log(1/ℓ) / log lam⌋` for `0 < ℓ ≤ 1` and `lam > 1`.  (The floor is the natural-number
floor, which is `0` when the quotient is negative.) -/
noncomputable def cascadeDepth (lam ℓ : ℝ) : ℕ := ⌊-Real.log ℓ / Real.log lam⌋₊

theorem tendsto_cascadeDepth_div_log {lam : ℝ} (hlam : 1 < lam) :
    Tendsto (fun ℓ => (cascadeDepth lam ℓ : ℝ) / Real.log ℓ) (𝓝[>] 0)
      (𝓝 (-(1 / Real.log lam))) := by
  have hL : 0 < Real.log lam := Real.log_pos hlam
  have hx : Tendsto (fun ℓ : ℝ => -Real.log ℓ / Real.log lam) (𝓝[>] 0) atTop :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hL
  have h1 : Tendsto (fun ℓ : ℝ => (⌊-Real.log ℓ / Real.log lam⌋₊ : ℝ) /
      (-Real.log ℓ / Real.log lam)) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp hx
  have h2 := h1.mul_const (-(1 / Real.log lam))
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_log_neg] with ℓ hlog
  have h3 : Real.log ℓ ≠ 0 := hlog.ne
  have h4 : Real.log lam ≠ 0 := hL.ne'
  simp only [cascadeDepth]
  field_simp

/-- A geometric sequence indexed by the cascade depth is a power law:
`a ^ n(ℓ)` has scaling exponent `-log a / log lam`.  (Intended for `a > 0`; for `a ≤ 0` the
statement holds with Lean's conventions for `Real.log`.) -/
theorem hasScalingExponent_pow_cascadeDepth {lam : ℝ} (hlam : 1 < lam) (a : ℝ) :
    HasScalingExponent (fun ℓ => a ^ cascadeDepth lam ℓ) (-Real.log a / Real.log lam) := by
  have h := (tendsto_cascadeDepth_div_log hlam).mul_const (Real.log a)
  rw [show -(1 / Real.log lam) * Real.log a = -Real.log a / Real.log lam by ring] at h
  refine h.congr fun ℓ => ?_
  beta_reduce
  rw [Real.log_pow]
  ring

/-! ### Moments of products of independent multipliers -/

theorem prod_range_rpow (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (r : ℝ) (n : ℕ) :
    (∏ i ∈ Finset.range n, f i) ^ r = ∏ i ∈ Finset.range n, f i ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      Real.mul_rpow (Finset.prod_nonneg fun i _ => hf i) (hf n), ih]

theorem inv_pow_rpow {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (q : ℝ) :
    (lam⁻¹ ^ n) ^ q = (lam ^ (-q)) ^ n := by
  have h0 : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam.le
  calc (lam⁻¹ ^ n) ^ q = (lam⁻¹ ^ (n : ℝ)) ^ q := by rw [Real.rpow_natCast]
    _ = lam⁻¹ ^ ((n : ℝ) * q) := (Real.rpow_mul h0 _ _).symm
    _ = lam⁻¹ ^ (q * (n : ℝ)) := by rw [mul_comm]
    _ = (lam⁻¹ ^ q) ^ (n : ℝ) := Real.rpow_mul h0 _ _
    _ = (lam⁻¹ ^ q) ^ n := Real.rpow_natCast _ _
    _ = (lam ^ (-q)) ^ n := by rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]

theorem measurable_abs_rpow (q : ℝ) : Measurable fun w : ℝ => |w| ^ q :=
  measurable_id.abs.pow_const q

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Moments of a product of independent multipliers**: if the `W i` are independent and
`E|W i|^q = m` for all `i`, then `E ∏_{i<n} |W i|^q = m^n`.  (Integrals are Bochner integrals:
if `|W i|^q` is not integrable then `m = 0` by convention.) -/
theorem integral_prod_abs_rpow {W : ℕ → Ω → ℝ} (hind : iIndepFun W μ)
    (hmeas : ∀ i, AEMeasurable (W i) μ) {q m : ℝ} (hm : ∀ i, ∫ ω, |W i ω| ^ q ∂μ = m) (n : ℕ) :
    ∫ ω, ∏ i ∈ Finset.range n, |W i ω| ^ q ∂μ = m ^ n := by
  have hind' : iIndepFun (fun i : Fin n => W i) μ := hind.precomp Fin.val_injective
  have h := hind'.integral_fun_prod_comp (f := fun _ w => |w| ^ q) (fun i => hmeas i.val)
    (fun _ => (measurable_abs_rpow q).aestronglyMeasurable)
  have e : ∀ ω, ∏ i ∈ Finset.range n, |W i ω| ^ q = ∏ i : Fin n, |W i ω| ^ q := fun ω =>
    (Fin.prod_univ_eq_prod_range (fun i => |W i ω| ^ q) n).symm
  simp only [e]
  rw [h]
  simp [hm]

/-! ### The cascade -/

/-- The magnitude of the velocity increment of the one-branch multiplicative cascade at scale
`ℓ`: `(ε_n ℓ_n)^(1/3)` with `ℓ_n = lam^(-n)`, `ε_n = ∏_{i<n} |W i|` and `n = cascadeDepth lam ℓ`
(refined similarity with the dimensionless random factor set to one; the multipliers enter
through their absolute values, and the scale is interpolated piecewise constantly). -/
noncomputable def cascadeIncrement (lam : ℝ) (W : ℕ → Ω → ℝ) (ℓ : ℝ) (ω : Ω) : ℝ :=
  (lam⁻¹ ^ cascadeDepth lam ℓ * ∏ i ∈ Finset.range (cascadeDepth lam ℓ), |W i ω|) ^ (1 / 3 : ℝ)

theorem cascadeIncrement_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (W : ℕ → Ω → ℝ) (ℓ : ℝ) (ω : Ω) :
    0 ≤ cascadeIncrement lam W ℓ ω :=
  Real.rpow_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam) _)
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)) _

theorem measurable_cascadeIncrement (lam : ℝ) {W : ℕ → Ω → ℝ} (hmeas : ∀ i, Measurable (W i))
    (ℓ : ℝ) : Measurable (cascadeIncrement lam W ℓ) :=
  (measurable_const.mul (Finset.measurable_fun_prod _ fun i _ => (hmeas i).abs)).pow_const _

/-- **Exact structure functions of a multiplicative cascade**:
`S_p(ℓ) = (lam^(-p/3) E|W|^(p/3)) ^ n(ℓ)`.  (If `|W|^(p/3)` is not integrable, then `m = 0` by
convention and both sides are totalised; the exponent theorems below assume `0 < m`.) -/
theorem cascade_structureFunction {lam : ℝ} (hlam : 0 < lam) {W : ℕ → Ω → ℝ}
    (hind : iIndepFun W μ) (hmeas : ∀ i, AEMeasurable (W i) μ) {p m : ℝ}
    (hm : ∀ i, ∫ ω, |W i ω| ^ (p / 3) ∂μ = m) (ℓ : ℝ) :
    structureFunction μ (cascadeIncrement lam W) p ℓ =
      (lam ^ (-(p / 3)) * m) ^ cascadeDepth lam ℓ := by
  have hpt : ∀ ω, |cascadeIncrement lam W ℓ ω| ^ p = (lam ^ (-(p / 3))) ^ cascadeDepth lam ℓ *
      ∏ i ∈ Finset.range (cascadeDepth lam ℓ), |W i ω| ^ (p / 3) := by
    intro ω
    have hprod : 0 ≤ ∏ i ∈ Finset.range (cascadeDepth lam ℓ), |W i ω| :=
      Finset.prod_nonneg fun i _ => abs_nonneg _
    have hpow : 0 ≤ lam⁻¹ ^ cascadeDepth lam ℓ := pow_nonneg (inv_nonneg.mpr hlam.le) _
    rw [abs_of_nonneg (cascadeIncrement_nonneg hlam.le W ℓ ω), cascadeIncrement,
      ← Real.rpow_mul (mul_nonneg hpow hprod), Real.mul_rpow hpow hprod,
      show (1 / 3 : ℝ) * p = p / 3 by ring, prod_range_rpow _ (fun i => abs_nonneg _),
      inv_pow_rpow hlam]
  simp only [structureFunction, absMoment, hpt]
  rw [integral_const_mul, integral_prod_abs_rpow hind hmeas hm, mul_pow]

/-- **The exponents of a multiplicative cascade**: `ζ_p = p/3 - log_lam E|W|^(p/3)`, whenever
the multiplier moment `m = E|W|^(p/3)` is positive (in particular finite). -/
theorem cascade_hasScalingExponent {lam : ℝ} (hlam : 1 < lam) {W : ℕ → Ω → ℝ}
    (hind : iIndepFun W μ) (hmeas : ∀ i, AEMeasurable (W i) μ) {p m : ℝ} (hmpos : 0 < m)
    (hm : ∀ i, ∫ ω, |W i ω| ^ (p / 3) ∂μ = m) :
    HasScalingExponent (structureFunction μ (cascadeIncrement lam W) p)
      (p / 3 - Real.log m / Real.log lam) := by
  have hlam0 : 0 < lam := by linarith
  have hpos : 0 < lam ^ (-(p / 3)) := Real.rpow_pos_of_pos hlam0 _
  have h := hasScalingExponent_pow_cascadeDepth hlam (lam ^ (-(p / 3)) * m)
  have e : -Real.log (lam ^ (-(p / 3)) * m) / Real.log lam =
      p / 3 - Real.log m / Real.log lam := by
    have hL : Real.log lam ≠ 0 := (Real.log_pos hlam).ne'
    rw [Real.log_mul hpos.ne' hmpos.ne', Real.log_rpow hlam0]
    field_simp
    ring
  rw [e] at h
  exact h.congr' (Eventually.of_forall fun ℓ =>
    (cascade_structureFunction hlam0 hind hmeas hm ℓ).symm)

/-- A multiplicative cascade whose multipliers have finite positive moments of all orders is a
family with exponents `ζ_p = p/3 - log_lam m(p/3)`, where `m(q) = E|W|^q`.  In particular the
exponent function is concave (`HasExponents.concaveOn`). -/
theorem cascade_hasExponents {lam : ℝ} (hlam : 1 < lam) {W : ℕ → Ω → ℝ} (hind : iIndepFun W μ)
    (hmeas : ∀ i, Measurable (W i)) {m : ℝ → ℝ} (hmpos : ∀ q, 0 ≤ q → 0 < m q)
    (hm : ∀ q, 0 ≤ q → ∀ i, ∫ ω, |W i ω| ^ q ∂μ = m q) :
    HasExponents μ (cascadeIncrement lam W)
      (fun p => p / 3 - Real.log (m (p / 3)) / Real.log lam) where
  measurable := Eventually.of_forall fun ℓ =>
    (measurable_cascadeIncrement lam hmeas ℓ).aestronglyMeasurable
  integrable := fun p hp => Eventually.of_forall fun ℓ => by
    refine Integrable.of_integral_ne_zero ?_
    have h : ∫ ω, |cascadeIncrement lam W ℓ ω| ^ p ∂μ =
        (lam ^ (-(p / 3)) * m (p / 3)) ^ cascadeDepth lam ℓ :=
      cascade_structureFunction (by linarith) hind (fun i => (hmeas i).aemeasurable)
        (hm (p / 3) (by positivity)) ℓ
    rw [h]
    have h1 : 0 < lam ^ (-(p / 3)) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 < m (p / 3) := hmpos _ (by positivity)
    positivity
  exponent := fun p hp => cascade_hasScalingExponent hlam hind
    (fun i => (hmeas i).aemeasurable) (hmpos _ (by positivity)) (hm _ (by positivity))

/-! ### The canonical cascade with a given multiplier law -/

/-- The canonical probability space of an i.i.d. sequence with law `ν`: the infinite product
measure on `ℕ → ℝ`. -/
noncomputable def iidMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ => ν

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (iidMeasure ν) := by
  unfold iidMeasure
  infer_instance

/-- The coordinate process on `ℕ → ℝ`. -/
def coordinate (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i

theorem measurable_coordinate (i : ℕ) : Measurable (coordinate i) := measurable_pi_apply i

/-- The coordinates are independent under the product measure. -/
theorem iIndepFun_coordinate (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun coordinate (iidMeasure ν) :=
  iIndepFun_infinitePi (P := fun _ => ν) (X := fun _ => id) (fun _ => measurable_id)

/-- Each coordinate has law `ν`. -/
theorem integral_coordinate (ν : Measure ℝ) [IsProbabilityMeasure ν] (i : ℕ) {g : ℝ → ℝ}
    (hg : Measurable g) : ∫ ω, g (coordinate i ω) ∂iidMeasure ν = ∫ w, g w ∂ν := by
  have h : (iidMeasure ν).map (coordinate i) = ν := Measure.infinitePi_map_eval (fun _ => ν) i
  calc ∫ ω, g (coordinate i ω) ∂iidMeasure ν
      = ∫ w, g w ∂(iidMeasure ν).map (coordinate i) :=
        (integral_map (measurable_coordinate i).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ w, g w ∂ν := by rw [h]

/-- **Exponents of the canonical cascade with multiplier law `ν`**:
`ζ_p = p/3 - log_lam ∫ |w|^(p/3) dν`. -/
theorem canonicalCascade_hasScalingExponent (ν : Measure ℝ) [IsProbabilityMeasure ν] {lam : ℝ}
    (hlam : 1 < lam) {p : ℝ} (hm : 0 < ∫ w, |w| ^ (p / 3) ∂ν) :
    HasScalingExponent (structureFunction (iidMeasure ν) (cascadeIncrement lam coordinate) p)
      (p / 3 - Real.log (∫ w, |w| ^ (p / 3) ∂ν) / Real.log lam) :=
  cascade_hasScalingExponent hlam (iIndepFun_coordinate ν)
    (fun i => (measurable_coordinate i).aemeasurable) hm
    (fun i => integral_coordinate ν i (measurable_abs_rpow _))

/-- The canonical cascade is a family with exponents as soon as all moments of the multiplier
are finite and positive. -/
theorem canonicalCascade_hasExponents (ν : Measure ℝ) [IsProbabilityMeasure ν] {lam : ℝ}
    (hlam : 1 < lam) (hm : ∀ q : ℝ, 0 ≤ q → 0 < ∫ w, |w| ^ q ∂ν) :
    HasExponents (iidMeasure ν) (cascadeIncrement lam coordinate)
      (fun p => p / 3 - Real.log (∫ w, |w| ^ (p / 3) ∂ν) / Real.log lam) :=
  cascade_hasExponents hlam (iIndepFun_coordinate ν) measurable_coordinate
    (m := fun q => ∫ w, |w| ^ q ∂ν) hm
    (fun _ _ i => integral_coordinate ν i (measurable_abs_rpow _))

/-- **Mean conservation gives the third-order normalisation**: if `E|W| = 1`, then `ζ_3 = 1`. -/
theorem canonicalCascade_three (ν : Measure ℝ) [IsProbabilityMeasure ν] {lam : ℝ}
    (hlam : 1 < lam) (hmean : ∫ w, |w| ∂ν = 1) :
    HasScalingExponent (structureFunction (iidMeasure ν) (cascadeIncrement lam coordinate) 3)
      1 := by
  have e3 : (3 : ℝ) / 3 = 1 := by norm_num
  have e : ∫ w, |w| ^ ((3 : ℝ) / 3) ∂ν = 1 := by
    simp only [e3, Real.rpow_one]
    exact hmean
  have h := canonicalCascade_hasScalingExponent ν hlam (p := 3) (by rw [e]; exact one_pos)
  rwa [e, Real.log_one, zero_div, sub_zero, e3] at h

/-- **Strict Jensen for the multiplier**: if `E|W| = 1` and `|W|` is not almost surely `1`, then
`E|W|^q > 1` for every `q > 1` for which `|W|^q` is integrable. -/
theorem one_lt_integral_abs_rpow {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ w, |w| ∂ν = 1) (hne : ¬ (fun w : ℝ => |w|) =ᵐ[ν] fun _ => 1) {q : ℝ} (hq : 1 < q)
    (hqi : Integrable (fun w : ℝ => |w| ^ q) ν) : 1 < ∫ w, |w| ^ q ∂ν := by
  have hi : Integrable (fun w : ℝ => |w|) ν :=
    Integrable.of_integral_ne_zero (by rw [hmean]; exact one_ne_zero)
  have h := (strictConvexOn_rpow hq).ae_eq_const_or_map_average_lt
    (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (ae_of_all ν fun w => (abs_nonneg w : |w| ∈ Ici (0 : ℝ))) hi hqi
  simp only [average_eq_integral, hmean, Real.one_rpow] at h
  rcases h with h | h
  · exact absurd h hne
  · exact h

/-- **A cascade is intermittent as soon as its multipliers fluctuate.**  If the mean dissipation
is conserved, `E|W| = 1`, and `|W|` is not almost surely equal to `1`, then for every `p > 3` for
which `E|W|^(p/3)` is finite the exponent of the cascade is strictly below the Kolmogorov value:
`ζ_p < p/3`. -/
theorem canonicalCascade_anomalous (ν : Measure ℝ) [IsProbabilityMeasure ν] {lam : ℝ}
    (hlam : 1 < lam) (hmean : ∫ w, |w| ∂ν = 1) (hne : ¬ (fun w : ℝ => |w|) =ᵐ[ν] fun _ => 1)
    {p : ℝ} (hp : 3 < p) (hint : Integrable (fun w : ℝ => |w| ^ (p / 3)) ν) :
    ∃ ζp, HasScalingExponent
      (structureFunction (iidMeasure ν) (cascadeIncrement lam coordinate) p) ζp ∧ ζp < p / 3 := by
  have h1 := one_lt_integral_abs_rpow hmean hne (by linarith : 1 < p / 3) hint
  refine ⟨_, canonicalCascade_hasScalingExponent ν hlam (by linarith), ?_⟩
  have := div_pos (Real.log_pos h1) (Real.log_pos hlam)
  linarith

end Intermittency
