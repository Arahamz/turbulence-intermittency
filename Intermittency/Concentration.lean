/-
Intermittency/Concentration.lean

Events carrying the large increments: exceedance probabilities, concentration of the third
moment on rare events, quiet complements and finitely many classes of singularities.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Moments

/-!
# Concentration: from the measure of the active set to anomalous exponents

Intermittency is the statement that the activity of a turbulent flow concentrates on a small
part of space.  This file turns that sentence into inequalities between the *measures of
scale-dependent sets* and the scaling exponents.  All statements are consequences of Hölder's and
Markov's inequalities; none of them uses the equations of motion.

* `absMoment_ge_of_concentration`, `scalingExponent_le_of_flux_concentration`: if sets of measure
  `≤ C ℓ^κ` carry an absolute third moment `∫_A |X_ℓ|³ ≥ c ℓ`, then
  `ζ_p ≤ p/3 + κ (1 - p/3)` for `p ≥ 3`.  Writing `κ = 3 - D` this is the β-model expression.
  (The hypothesis concerns the *absolute* third moment on the set.)
* `absMoment_le_of_active_set`, `scalingExponent_ge_of_active_set`: if the structure function of
  order `p ∈ [0, 3]` is eventually positive and has an exponent, `S_3 ≤ C₃ ℓ`, and outside
  measurable sets of measure `≤ C ℓ^κ` the increments are at most `ℓ^(1/3 + a)`, then
  `ζ_p ≥ p/3 + min (p a) (κ (1 - p/3))`: quiescence forces a low-order anomaly.
* `measureReal_ge_le_of_hasScalingExponent`: the Chebyshev bound on exceedance probabilities,
  `μ {|X_ℓ| ≥ ℓ^h} ≤ ℓ^(ζ_p - p h - η)` for every `p > 0`.
* `scalingExponent_le_of_measure_ge`: conversely, `μ {|X_ℓ| ≥ ℓ^h} ≥ c ℓ^F` implies
  `ζ_p ≤ p h + F` for every `p ≥ 0` (one inequality of the Frisch–Parisi formula).
* `hasScalingExponent_of_finite_multifractal`: for finitely many singularity strengths with
  two-sided bounds on amplitudes and probabilities, `ζ_p = min_i (κ_i + p h_i)` for `p > 0`.

**Scope.**  The exponents `κ`, `F` are exponents of the *probabilities of scale-dependent
events*.  No Hausdorff or box dimension of a fixed spatial set is defined or computed, and the
multifractal formalism (the identification of `F` with a codimension and the Legendre duality
with a singularity spectrum) is not proved: that requires additional spatial hypotheses.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The absolute moment of order zero of a restricted measure is the measure of the set (as a
real number: `μ.real A`, which is `0` if `μ A = ∞`). -/
theorem absMoment_restrict_zero (X : Ω → ℝ) (A : Set Ω) :
    absMoment (μ.restrict A) X 0 = μ.real A := by
  simp [absMoment]

/-- **Hölder's inequality on a set, between the orders `3` and `p ≥ 3`**:
`(∫_A |X|³)^(p/3) ≤ μ(A)^(p/3 - 1) ∫_A |X|^p`. -/
theorem setIntegral_cube_rpow_le [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (A : Set Ω) {p : ℝ} (hp : 3 ≤ p)
    (hint : Integrable (fun ω => |X ω| ^ p) μ) :
    (∫ ω in A, |X ω| ^ (3 : ℝ) ∂μ) ^ (p / 3) ≤
      μ.real A ^ (p / 3 - 1) * ∫ ω in A, |X ω| ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hθ0 : 0 ≤ 1 - 3 / p := by
    rw [sub_nonneg, div_le_one hp0]
    exact hp
  have hθ1 : 1 - 3 / p ≤ 1 := by
    have : 0 ≤ 3 / p := by positivity
    linarith
  have hL := absMoment_interp_le (μ := μ.restrict A) hX.restrict le_rfl hp0.le hθ0 hθ1
    (by simp) hint.restrict
  have hr : (1 - 3 / p) * 0 + (1 - (1 - 3 / p)) * p = 3 := by
    field_simp
    ring
  rw [hr, absMoment_restrict_zero, sub_sub_cancel] at hL
  have h5 := Real.rpow_le_rpow (absMoment_nonneg X 3) hL (by positivity : (0 : ℝ) ≤ p / 3)
  rw [Real.mul_rpow (Real.rpow_nonneg measureReal_nonneg _)
      (Real.rpow_nonneg (absMoment_nonneg X p) _),
    ← Real.rpow_mul measureReal_nonneg, ← Real.rpow_mul (absMoment_nonneg X p),
    show 3 / p * (p / 3) = 1 by field_simp, Real.rpow_one,
    show (1 - 3 / p) * (p / 3) = p / 3 - 1 by field_simp] at h5
  exact h5

/-- **Concentration of the third moment bounds the high moments from below.**  If a set `A` of
measure at most `m` carries the absolute third moment `∫_A |X|³ ≥ c`, then
`E|X|^p ≥ c^(p/3) m^(1 - p/3)` for `p ≥ 3`: the smaller the active set, the larger the
high-order moments.  (Restriction to a non-measurable `A` follows Mathlib's conventions.) -/
theorem absMoment_ge_of_concentration [IsFiniteMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (A : Set Ω) {p c m : ℝ} (hp : 3 ≤ p) (hc : 0 ≤ c)
    (hm : 0 < m) (hint : Integrable (fun ω => |X ω| ^ p) μ) (hmeas : μ.real A ≤ m)
    (hflux : c ≤ ∫ ω in A, |X ω| ^ (3 : ℝ) ∂μ) :
    c ^ (p / 3) * m ^ (1 - p / 3) ≤ absMoment μ X p := by
  have hH := setIntegral_cube_rpow_le hX A hp hint
  have hIp : ∫ ω in A, |X ω| ^ p ∂μ ≤ absMoment μ X p :=
    setIntegral_le_integral hint (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
  have hIp0 : 0 ≤ ∫ ω in A, |X ω| ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have he : 0 ≤ p / 3 - 1 := by linarith
  have h1 : c ^ (p / 3) ≤ (∫ ω in A, |X ω| ^ (3 : ℝ) ∂μ) ^ (p / 3) :=
    Real.rpow_le_rpow hc hflux (by linarith)
  have h2 : μ.real A ^ (p / 3 - 1) ≤ m ^ (p / 3 - 1) :=
    Real.rpow_le_rpow measureReal_nonneg hmeas he
  have h3 : c ^ (p / 3) ≤ m ^ (p / 3 - 1) * absMoment μ X p :=
    h1.trans (hH.trans (mul_le_mul h2 hIp hIp0 (Real.rpow_nonneg hm.le _)))
  have h4 : m ^ (1 - p / 3) * m ^ (p / 3 - 1) = 1 := by
    rw [← Real.rpow_add hm, show 1 - p / 3 + (p / 3 - 1) = (0 : ℝ) by ring, Real.rpow_zero]
  calc c ^ (p / 3) * m ^ (1 - p / 3)
      ≤ (m ^ (p / 3 - 1) * absMoment μ X p) * m ^ (1 - p / 3) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hm.le _)
    _ = absMoment μ X p := by
        rw [mul_comm, ← mul_assoc, h4, one_mul]

/-- **The β-model expression is an upper bound under concentration of the third moment.**  Let
`X_ℓ` be almost everywhere strongly measurable with `|X_ℓ|^p` integrable at small scales.  If
sets `A ℓ` of measure at most `C ℓ^κ` carry an absolute third moment `∫_{A ℓ} |X_ℓ|³ ≥ c ℓ`,
then for every `p ≥ 3`, any exponent of order `p` satisfies `ζ_p ≤ p/3 - κ (p - 3)/3`.  With
`κ = 3 - D` the right-hand side is the β-model expression `p/3 + (3 - D)(1 - p/3)`.  The bound
is attained by an event of probability `ℓ^κ` on which `|X_ℓ| = ℓ^((1 - κ)/3)`.  A geometric
interpretation of `D` as a dimension requires additional spatial assumptions, which are not made
here. -/
theorem scalingExponent_le_of_flux_concentration [IsFiniteMeasure μ] {X : ℝ → Ω → ℝ}
    {A : ℝ → Set Ω} {p ζp κ c C : ℝ} (hp : 3 ≤ p) (hc : 0 < c) (hC : 0 < C)
    (hX : ∀ᶠ ℓ in 𝓝[>] 0, AEStronglyMeasurable (X ℓ) μ)
    (hint : ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ p) μ)
    (hvol : ∀ᶠ ℓ in 𝓝[>] 0, μ.real (A ℓ) ≤ C * ℓ ^ κ)
    (hflux : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ≤ ∫ ω in A ℓ, |X ℓ ω| ^ (3 : ℝ) ∂μ)
    (hζ : HasScalingExponent (structureFunction μ X p) ζp) :
    ζp ≤ p / 3 - κ * (p - 3) / 3 := by
  have hK : 0 < c ^ (p / 3) * C ^ (1 - p / 3) := by positivity
  refine (hasScalingExponent_rpow (p / 3 - κ * (p - 3) / 3)).le_of_le hζ (inv_pos.mpr hK) ?_
  filter_upwards [hX, hint, hvol, hflux, eventually_small] with ℓ h1 h2 h3 h4 hs
  have hℓκ : 0 < ℓ ^ κ := Real.rpow_pos_of_pos hs.1 κ
  have hge : (c * ℓ) ^ (p / 3) * (C * ℓ ^ κ) ^ (1 - p / 3) ≤ structureFunction μ X p ℓ :=
    absMoment_ge_of_concentration h1 (A ℓ) hp (mul_pos hc hs.1).le (mul_pos hC hℓκ) h2 h3 h4
  refine ⟨Real.rpow_pos_of_pos hs.1 _, ?_⟩
  have hid : (c * ℓ) ^ (p / 3) * (C * ℓ ^ κ) ^ (1 - p / 3) =
      c ^ (p / 3) * C ^ (1 - p / 3) * ℓ ^ (p / 3 - κ * (p - 3) / 3) := by
    rw [Real.mul_rpow hc.le hs.1.le, Real.mul_rpow hC.le hℓκ.le, ← Real.rpow_mul hs.1.le,
      show p / 3 - κ * (p - 3) / 3 = p / 3 + κ * (1 - p / 3) by ring, Real.rpow_add hs.1]
    ring
  rw [hid] at hge
  rw [inv_mul_eq_div, le_div_iff₀ hK]
  linarith

/-- **Quiescence bounds the low moments from above.**  If outside a measurable set `B` of
measure at most `m` the variable is at most `t`, then for `0 ≤ p ≤ 3`
`E|X|^p ≤ t^p + (E|X|³)^(p/3) m^(1 - p/3)`. -/
theorem absMoment_le_of_active_set [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {B : Set Ω} (hB : MeasurableSet B) {p t m : ℝ}
    (hp0 : 0 ≤ p) (hp3 : p ≤ 3) (ht : 0 ≤ t)
    (hint3 : Integrable (fun ω => |X ω| ^ (3 : ℝ)) μ) (hquiet : ∀ ω, ω ∉ B → |X ω| ≤ t)
    (hmeas : μ.real B ≤ m) :
    absMoment μ X p ≤ t ^ p + absMoment μ X 3 ^ (p / 3) * m ^ (1 - p / 3) := by
  have hintp : Integrable (fun ω => |X ω| ^ p) μ := integrable_abs_rpow_of_le hX hp0 hp3 hint3
  have hsplit : absMoment μ X p = ∫ ω in B, |X ω| ^ p ∂μ + ∫ ω in Bᶜ, |X ω| ^ p ∂μ :=
    (integral_add_compl hB hintp).symm
  have hq : ∫ ω in Bᶜ, |X ω| ^ p ∂μ ≤ t ^ p := by
    have h1 : ∫ ω in Bᶜ, |X ω| ^ p ∂μ ≤ ∫ _ω in Bᶜ, t ^ p ∂μ :=
      setIntegral_mono_on hintp.integrableOn (integrable_const _).integrableOn hB.compl
        fun ω hω => Real.rpow_le_rpow (abs_nonneg _) (hquiet ω hω) hp0
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : μ.real Bᶜ ≤ 1 := measureReal_le_one
    nlinarith [Real.rpow_nonneg ht p, measureReal_nonneg (μ := μ) (s := Bᶜ)]
  have ha : ∫ ω in B, |X ω| ^ p ∂μ ≤ absMoment μ X 3 ^ (p / 3) * m ^ (1 - p / 3) := by
    have hθ0 : 0 ≤ 1 - p / 3 := by linarith
    have hθ1 : 1 - p / 3 ≤ 1 := by linarith
    have hL := absMoment_interp_le (μ := μ.restrict B) hX.restrict le_rfl
      (by norm_num : (0 : ℝ) ≤ 3) hθ0 hθ1 (by simp) hint3.restrict
    rw [show (1 - p / 3) * 0 + (1 - (1 - p / 3)) * 3 = p by ring, absMoment_restrict_zero,
      sub_sub_cancel] at hL
    have h3 : absMoment (μ.restrict B) X 3 ≤ absMoment μ X 3 :=
      setIntegral_le_integral hint3 (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    calc ∫ ω in B, |X ω| ^ p ∂μ
        ≤ μ.real B ^ (1 - p / 3) * absMoment (μ.restrict B) X 3 ^ (p / 3) := hL
      _ ≤ m ^ (1 - p / 3) * absMoment μ X 3 ^ (p / 3) :=
          mul_le_mul (Real.rpow_le_rpow measureReal_nonneg hmeas hθ0)
            (Real.rpow_le_rpow (absMoment_nonneg X 3) h3 (by positivity))
            (Real.rpow_nonneg (absMoment_nonneg X 3) _)
            (Real.rpow_nonneg (measureReal_nonneg.trans hmeas) _)
      _ = absMoment μ X 3 ^ (p / 3) * m ^ (1 - p / 3) := mul_comm _ _
  linarith

/-- **Quiescence forces a low-order anomaly.**  Assume that the structure function of order
`p ∈ [0, 3]` is eventually positive and has a logarithmic exponent `ζ_p`, that the third
absolute moment is integrable with `S_3(ℓ) ≤ C₃ ℓ`, and that outside measurable sets `B ℓ` of
measure at most `C ℓ^κ` the increments are at most `ℓ^(1/3 + a)`.  Then
`ζ_p ≥ p/3 + min (p a) (κ (1 - p/3))`.  In particular, for `a, κ > 0` the second-order exponent
exceeds its Kolmogorov value: `ζ_2 ≥ 2/3 + min (2a) (κ/3)`.  (The positivity hypothesis is
needed: for `X = 0`, Lean's conventions give the exponent `0`.) -/
theorem scalingExponent_ge_of_active_set [IsProbabilityMeasure μ] {X : ℝ → Ω → ℝ}
    {B : ℝ → Set Ω} {p ζp a κ C₃ C : ℝ} (hp0 : 0 ≤ p) (hp3 : p ≤ 3) (hC₃ : 0 < C₃) (hC : 0 < C)
    (hX : ∀ᶠ ℓ in 𝓝[>] 0, AEStronglyMeasurable (X ℓ) μ)
    (hB : ∀ᶠ ℓ in 𝓝[>] 0, MeasurableSet (B ℓ))
    (hint3 : ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ (3 : ℝ)) μ)
    (h3 : ∀ᶠ ℓ in 𝓝[>] 0, structureFunction μ X 3 ℓ ≤ C₃ * ℓ)
    (hquiet : ∀ᶠ ℓ in 𝓝[>] 0, ∀ ω, ω ∉ B ℓ → |X ℓ ω| ≤ ℓ ^ (1 / 3 + a))
    (hvol : ∀ᶠ ℓ in 𝓝[>] 0, μ.real (B ℓ) ≤ C * ℓ ^ κ)
    (hpos : ∀ᶠ ℓ in 𝓝[>] 0, 0 < structureFunction μ X p ℓ)
    (hζ : HasScalingExponent (structureFunction μ X p) ζp) :
    p / 3 + min (p * a) (κ * (1 - p / 3)) ≤ ζp := by
  have hK : 0 < C₃ ^ (p / 3) * C ^ (1 - p / 3) := by positivity
  have hg := hasScalingExponent_add_rpow one_pos hK (p / 3 + p * a) (p / 3 + κ * (1 - p / 3))
  rw [min_add_add_left] at hg
  refine hζ.le_of_le hg one_pos ?_
  filter_upwards [hX, hB, hint3, h3, hquiet, hvol, hpos, eventually_small]
    with ℓ h1 h2 h4 h5 h6 h7 h8 hs
  refine ⟨h8, ?_⟩
  have hℓκ : 0 < ℓ ^ κ := Real.rpow_pos_of_pos hs.1 κ
  have hle : structureFunction μ X p ℓ ≤ (ℓ ^ (1 / 3 + a)) ^ p +
      absMoment μ (X ℓ) 3 ^ (p / 3) * (C * ℓ ^ κ) ^ (1 - p / 3) :=
    absMoment_le_of_active_set h1 h2 hp0 hp3 (Real.rpow_nonneg hs.1.le _) h4 h6 h7
  have e1 : (ℓ ^ (1 / 3 + a)) ^ p = ℓ ^ (p / 3 + p * a) := by
    rw [← Real.rpow_mul hs.1.le]
    congr 1
    ring
  have e2 : absMoment μ (X ℓ) 3 ^ (p / 3) ≤ (C₃ * ℓ) ^ (p / 3) :=
    Real.rpow_le_rpow (absMoment_nonneg _ 3) h5 (by positivity)
  have e3 : (C₃ * ℓ) ^ (p / 3) * (C * ℓ ^ κ) ^ (1 - p / 3) =
      C₃ ^ (p / 3) * C ^ (1 - p / 3) * ℓ ^ (p / 3 + κ * (1 - p / 3)) := by
    rw [Real.mul_rpow hC₃.le hs.1.le, Real.mul_rpow hC.le hℓκ.le, ← Real.rpow_mul hs.1.le,
      Real.rpow_add hs.1]
    ring
  have e4 := mul_le_mul_of_nonneg_right e2 (Real.rpow_nonneg (mul_pos hC hℓκ).le (1 - p / 3))
  rw [e3] at e4
  rw [e1] at hle
  show structureFunction μ X p ℓ ≤ 1 * (1 * ℓ ^ (p / 3 + p * a) +
    C₃ ^ (p / 3) * C ^ (1 - p / 3) * ℓ ^ (p / 3 + κ * (1 - p / 3)))
  linarith

/-- **Chebyshev bound on exceedance probabilities.**  If `S_p` has exponent `ζ_p` for some
`p > 0`, then for every `h` and every `η > 0`, at small scales
`μ {|X_ℓ| ≥ ℓ^h} ≤ ℓ^(ζ_p - p h - η)`: the probability that the increment exceeds `ℓ^h` decays
at least like the power `ζ_p - p h` of the scale. -/
theorem measureReal_ge_le_of_hasScalingExponent [IsFiniteMeasure μ] {X : ℝ → Ω → ℝ} {p ζp : ℝ}
    (hp : 0 < p) (hint : ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ p) μ)
    (hζ : HasScalingExponent (structureFunction μ X p) ζp) (h : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ℓ in 𝓝[>] 0, μ.real {ω | ℓ ^ h ≤ |X ℓ ω|} ≤ ℓ ^ (ζp - p * h - η) := by
  filter_upwards [hint, hζ.eventually_le_rpow (sub_lt_self ζp hη), eventually_small]
    with ℓ h1 h2 hs
  have hpos : 0 < (ℓ ^ h) ^ p := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hs.1 h) p
  have hM : (ℓ ^ h) ^ p * μ.real {ω | (ℓ ^ h) ^ p ≤ |X ℓ ω| ^ p} ≤ structureFunction μ X p ℓ :=
    mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg (X ℓ ω)) p) h1 ((ℓ ^ h) ^ p)
  have hsub : {ω | ℓ ^ h ≤ |X ℓ ω|} ⊆ {ω | (ℓ ^ h) ^ p ≤ |X ℓ ω| ^ p} := fun ω hω =>
    Real.rpow_le_rpow (Real.rpow_nonneg hs.1.le h) hω hp.le
  have hmono : μ.real {ω | ℓ ^ h ≤ |X ℓ ω|} ≤ μ.real {ω | (ℓ ^ h) ^ p ≤ |X ℓ ω| ^ p} :=
    measureReal_mono hsub
  have h3 : (ℓ ^ h) ^ p * μ.real {ω | ℓ ^ h ≤ |X ℓ ω|} ≤ ℓ ^ (ζp - η) :=
    (mul_le_mul_of_nonneg_left hmono hpos.le).trans (hM.trans h2)
  have e : ℓ ^ (ζp - p * h - η) = ℓ ^ (ζp - η) / (ℓ ^ h) ^ p := by
    rw [← Real.rpow_mul hs.1.le, ← Real.rpow_sub hs.1]
    congr 1
    ring
  rw [e, le_div_iff₀ hpos]
  linarith

/-- **One inequality of the Frisch–Parisi formula.**  If increments of size at least `ℓ^h` occur
with probability at least `c ℓ^F`, then `ζ_p ≤ p h + F` for every `p ≥ 0`. -/
theorem scalingExponent_le_of_measure_ge [IsFiniteMeasure μ] {X : ℝ → Ω → ℝ} {p ζp h F c : ℝ}
    (hp : 0 ≤ p) (hc : 0 < c) (hint : ∀ᶠ ℓ in 𝓝[>] 0, Integrable (fun ω => |X ℓ ω| ^ p) μ)
    (hmeas : ∀ᶠ ℓ in 𝓝[>] 0, c * ℓ ^ F ≤ μ.real {ω | ℓ ^ h ≤ |X ℓ ω|})
    (hζ : HasScalingExponent (structureFunction μ X p) ζp) : ζp ≤ p * h + F := by
  refine (hasScalingExponent_rpow (p * h + F)).le_of_le hζ (inv_pos.mpr hc) ?_
  filter_upwards [hint, hmeas, eventually_small] with ℓ h1 h2 hs
  refine ⟨Real.rpow_pos_of_pos hs.1 _, ?_⟩
  have hpos : 0 < (ℓ ^ h) ^ p := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hs.1 h) p
  have hM : (ℓ ^ h) ^ p * μ.real {ω | (ℓ ^ h) ^ p ≤ |X ℓ ω| ^ p} ≤ structureFunction μ X p ℓ :=
    mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun ω => Real.rpow_nonneg (abs_nonneg (X ℓ ω)) p) h1 ((ℓ ^ h) ^ p)
  have hsub : {ω | ℓ ^ h ≤ |X ℓ ω|} ⊆ {ω | (ℓ ^ h) ^ p ≤ |X ℓ ω| ^ p} := fun ω hω =>
    Real.rpow_le_rpow (Real.rpow_nonneg hs.1.le h) hω hp
  have hmono : μ.real {ω | ℓ ^ h ≤ |X ℓ ω|} ≤ μ.real {ω | (ℓ ^ h) ^ p ≤ |X ℓ ω| ^ p} :=
    measureReal_mono hsub
  have hS : (ℓ ^ h) ^ p * (c * ℓ ^ F) ≤ structureFunction μ X p ℓ :=
    (mul_le_mul_of_nonneg_left (h2.trans hmono) hpos.le).trans hM
  have e : ℓ ^ (p * h + F) = (ℓ ^ h) ^ p * ℓ ^ F := by
    rw [← Real.rpow_mul hs.1.le, ← Real.rpow_add hs.1]
    congr 1
    ring
  rw [inv_mul_eq_div, le_div_iff₀ hc, e]
  linarith

/-- **A finite multifractal spectrum.**  Suppose that, at all sufficiently small scales, the
increment is almost everywhere strongly measurable and the sample space is covered (up to a set
where the increment vanishes) by a nonempty finite collection of measurable events `A i ℓ`,
`i ∈ s`, such that at every point of `A i ℓ` the increment has size `ℓ ^ h i` (between
`a i * ℓ ^ h i` and `b i * ℓ ^ h i`, with `a i > 0`) and `A i ℓ` has probability of order
`ℓ ^ κ i` (between `c i * ℓ ^ κ i` and `C i * ℓ ^ κ i`, with `c i > 0`); the constants do not
depend on the scale.  Then for every `p > 0` the structure function of order `p` has the
exponent

`ζ_p = min_i (κ i + p * h i)`.

This is the Frisch–Parisi formula for finitely many singularity strengths `h i` with
"codimensions" `κ i`, under explicit two-sided hypotheses.  The events need not be disjoint.
The β-model (`h = (1 - κ) / 3` on the active event, zero elsewhere) and the bifractal Burgers
spectrum (`(h, κ) = (1, 0)` and `(0, 1)`) are instances. -/
theorem hasScalingExponent_of_finite_multifractal [IsFiniteMeasure μ] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {X : ℝ → Ω → ℝ} {A : ι → ℝ → Set Ω} {κ h c C a b : ι → ℝ} {p : ℝ}
    (hp : 0 < p) (hc : ∀ i ∈ s, 0 < c i) (ha : ∀ i ∈ s, 0 < a i)
    (hX : ∀ᶠ ℓ in 𝓝[>] 0, AEStronglyMeasurable (X ℓ) μ)
    (hA : ∀ᶠ ℓ in 𝓝[>] 0, ∀ i ∈ s, MeasurableSet (A i ℓ))
    (hmeas : ∀ᶠ ℓ in 𝓝[>] 0, ∀ i ∈ s,
      c i * ℓ ^ κ i ≤ μ.real (A i ℓ) ∧ μ.real (A i ℓ) ≤ C i * ℓ ^ κ i)
    (hamp : ∀ᶠ ℓ in 𝓝[>] 0, ∀ i ∈ s, ∀ ω ∈ A i ℓ,
      a i * ℓ ^ h i ≤ |X ℓ ω| ∧ |X ℓ ω| ≤ b i * ℓ ^ h i)
    (hzero : ∀ᶠ ℓ in 𝓝[>] 0, ∀ ω, (∀ i ∈ s, ω ∉ A i ℓ) → X ℓ ω = 0) :
    HasScalingExponent (structureFunction μ X p) (s.inf' hs fun i => κ i + p * h i) := by
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_mem_eq_inf' hs fun i => κ i + p * h i
  rw [hmin]
  have hle : ∀ i ∈ s, κ i₀ + p * h i₀ ≤ κ i + p * h i := fun i hi => by
    rw [← hmin]
    exact Finset.inf'_le (fun i => κ i + p * h i) hi
  refine hasScalingExponent_of_bounds (c := a i₀ ^ p * c i₀) (C := ∑ i ∈ s, |b i| ^ p * |C i|)
    (mul_pos (Real.rpow_pos_of_pos (ha i₀ hi₀) p) (hc i₀ hi₀)) ?_
  filter_upwards [hX, hA, hmeas, hamp, hzero, eventually_small] with ℓ hXℓ hAℓ hmℓ haℓ hzℓ hℓ
  have hrp : ∀ e : ℝ, 0 ≤ ℓ ^ e := fun e => Real.rpow_nonneg hℓ.1.le e
  have hgi : Integrable
      (fun ω => ∑ i ∈ s, (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω) μ :=
    integrable_finsetSum _ fun i hi => (integrable_const _).indicator (hAℓ i hi)
  have hterm : ∀ i ω, 0 ≤ (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω := fun i ω =>
    Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (hrp _)) _) ω
  have hpt : ∀ ω, |X ℓ ω| ^ p ≤
      ∑ i ∈ s, (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω := by
    intro ω
    by_cases hω : ∃ i ∈ s, ω ∈ A i ℓ
    · obtain ⟨i, hi, hωi⟩ := hω
      have h1 : |X ℓ ω| ^ p ≤ (|b i| * ℓ ^ h i) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) ((haℓ i hi ω hωi).2.trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (hrp _))) hp.le
      have h2 : (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω = (|b i| * ℓ ^ h i) ^ p :=
        Set.indicator_of_mem hωi _
      calc |X ℓ ω| ^ p ≤ (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω := by
            rw [h2]
            exact h1
        _ ≤ ∑ i ∈ s, (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω :=
            Finset.single_le_sum
              (f := fun i => (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω)
              (fun j _ => hterm j ω) hi
    · have hω' : ∀ i ∈ s, ω ∉ A i ℓ := fun i hi hωi => hω ⟨i, hi, hωi⟩
      rw [hzℓ ω hω', abs_zero, Real.zero_rpow hp.ne']
      exact Finset.sum_nonneg fun j _ => hterm j ω
  have hint : Integrable (fun ω => |X ℓ ω| ^ p) μ :=
    hgi.mono' (aestronglyMeasurable_abs_rpow hXℓ p) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hpt ω)
  constructor
  · have ha0 : 0 ≤ a i₀ * ℓ ^ h i₀ := mul_nonneg (ha i₀ hi₀).le (hrp _)
    have h1 : ∫ ω in A i₀ ℓ, |X ℓ ω| ^ p ∂μ ≤ ∫ ω, |X ℓ ω| ^ p ∂μ :=
      setIntegral_le_integral hint (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
    have h2 : ∫ _ω in A i₀ ℓ, (a i₀ * ℓ ^ h i₀) ^ p ∂μ ≤ ∫ ω in A i₀ ℓ, |X ℓ ω| ^ p ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn (hAℓ i₀ hi₀)
        fun ω hω => Real.rpow_le_rpow ha0 (haℓ i₀ hi₀ ω hω).1 hp.le
    rw [setIntegral_const, smul_eq_mul] at h2
    have h3 : a i₀ ^ p * c i₀ * ℓ ^ (κ i₀ + p * h i₀) =
        c i₀ * ℓ ^ κ i₀ * (a i₀ * ℓ ^ h i₀) ^ p := by
      rw [Real.mul_rpow (ha i₀ hi₀).le (hrp _), ← Real.rpow_mul hℓ.1.le, Real.rpow_add hℓ.1,
        mul_comm (h i₀) p]
      ring
    rw [h3]
    calc c i₀ * ℓ ^ κ i₀ * (a i₀ * ℓ ^ h i₀) ^ p
        ≤ μ.real (A i₀ ℓ) * (a i₀ * ℓ ^ h i₀) ^ p :=
          mul_le_mul_of_nonneg_right (hmℓ i₀ hi₀).1 (Real.rpow_nonneg ha0 _)
      _ ≤ ∫ ω in A i₀ ℓ, |X ℓ ω| ^ p ∂μ := h2
      _ ≤ structureFunction μ X p ℓ := h1
  · have h1 : structureFunction μ X p ℓ ≤
        ∫ ω, ∑ i ∈ s, (A i ℓ).indicator (fun _ => (|b i| * ℓ ^ h i) ^ p) ω ∂μ :=
      integral_mono hint hgi hpt
    rw [integral_finsetSum _ fun i hi => (integrable_const _).indicator (hAℓ i hi)] at h1
    refine h1.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [integral_indicator_const _ (hAℓ i hi), smul_eq_mul]
    have h3 : (|b i| * ℓ ^ h i) ^ p = |b i| ^ p * ℓ ^ (p * h i) := by
      rw [Real.mul_rpow (abs_nonneg _) (hrp _), ← Real.rpow_mul hℓ.1.le, mul_comm (h i) p]
    have h4 : μ.real (A i ℓ) ≤ |C i| * ℓ ^ κ i :=
      (hmℓ i hi).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hrp _))
    have h5 : ℓ ^ κ i * ℓ ^ (p * h i) ≤ ℓ ^ (κ i₀ + p * h i₀) := by
      rw [← Real.rpow_add hℓ.1]
      exact Real.rpow_le_rpow_of_exponent_ge hℓ.1 hℓ.2.le (hle i hi)
    have hbp : 0 ≤ |b i| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    calc μ.real (A i ℓ) * (|b i| * ℓ ^ h i) ^ p
        ≤ |C i| * ℓ ^ κ i * (|b i| ^ p * ℓ ^ (p * h i)) := by
          rw [h3]
          exact mul_le_mul_of_nonneg_right h4 (mul_nonneg hbp (hrp _))
      _ = |b i| ^ p * |C i| * (ℓ ^ κ i * ℓ ^ (p * h i)) := by ring
      _ ≤ |b i| ^ p * |C i| * ℓ ^ (κ i₀ + p * h i₀) :=
          mul_le_mul_of_nonneg_left h5 (mul_nonneg hbp (abs_nonneg _))

end Intermittency
