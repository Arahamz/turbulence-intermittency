/-
Intermittency/Remarks.lean

Statements of the running text of the paper that accompany the numbered results: the share of a
moment carried by large values, the logarithmic laws of amplitudes with unit power laws, the
high-order moments of the samples that carry the third moment, characteristics, and the mean of
the initial velocity of a periodic potential.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Bernstein
public import Intermittency.Concentration

/-!
# Remarks of the running text

* **Large values and high orders.**  For `a > 0` and `0 ≤ p ≤ q`, the share of the moment
  `E|X|^p` that the values `|X| ≥ a` carry is at most their share of `E|X|^q`
  (`setIntegral_share_le`).  The share is therefore nondecreasing in the order.
* **Logarithmic amplitude laws.**  If `ν`, `ν'` and `ν''` are unit power laws with the same
  exponent function at the separations `ℓ`, `ℓ'` and `ℓ ℓ'`, the laws of `-log Y` on the event
  `{Y > 0}` satisfy `μ'' = μ ∗ μ'` (`IsUnitPowerLaw.logLaw_mul`).  With `λ = |log ℓ|` these are
  the measures `μ_λ` of the paper, which thus form a convolution semigroup.
* **Samples that carry the third moment.**  A set of measure at most `m` that carries `c` of the
  absolute third moment carries at least `c^(p/3) m^(1 - p/3)` of the absolute moment of order
  `p ≥ 3` (`setIntegral_rpow_ge_of_concentration`).  For `m = K ℓ^κ` with `0 < ℓ ≤ 1` this lower
  bound increases with `κ` (`concentration_bound_mono`).
* **Characteristics.**  If `u(x, t)` is differentiable at a point of a curve with `x' = u` and
  satisfies `∂ₜu + u ∂ₓu = 0` there, then `u` has derivative zero along the curve
  (`hasDerivAt_comp_characteristic`), so it is constant along a characteristic on which it is
  differentiable (`eq_of_characteristic_curve`).  Characteristics from `y₁ < y₂` with
  `u₀(y₁) > u₀(y₂)` meet at the positive time `(y₂ - y₁) / (u₀(y₁) - u₀(y₂))`
  (`characteristics_meet`).
* **Periodic potentials.**  If a potential of period `1` is the integral of the velocity `u₀`,
  then `u₀` has zero mean over a period (`integral_eq_zero_of_periodic_potential`).
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### Large values and high orders -/

/-- **Large values carry a larger share of the higher moments.**  For `a > 0` and `0 ≤ p ≤ q`,
`E[|X|^p; |X| ≥ a] · E|X|^q ≤ E[|X|^q; |X| ≥ a] · E|X|^p`: the share of the moment of order `p`
that the values `|X| ≥ a` carry is at most their share of the moment of order `q`. -/
theorem setIntegral_share_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) {a p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hip : Integrable (fun ω => |X ω| ^ p) μ) (hiq : Integrable (fun ω => |X ω| ^ q) μ) :
    (∫ ω in {ω | a ≤ |X ω|}, |X ω| ^ p ∂μ) * ∫ ω, |X ω| ^ q ∂μ ≤
      (∫ ω in {ω | a ≤ |X ω|}, |X ω| ^ q ∂μ) * ∫ ω, |X ω| ^ p ∂μ := by
  have hA : MeasurableSet {ω | a ≤ |X ω|} := measurableSet_le measurable_const hX.abs
  have hd : 0 ≤ q - p := sub_nonneg.mpr hpq
  have hsplit : ∀ ω, |X ω| ^ q = |X ω| ^ p * |X ω| ^ (q - p) := by
    intro ω
    rw [← Real.rpow_add_of_nonneg (abs_nonneg _) hp hd]
    congr 1
    ring
  have hin : ∀ ω ∈ {ω | a ≤ |X ω|}, a ^ (q - p) * |X ω| ^ p ≤ |X ω| ^ q := by
    intro ω hω
    have h1 : a ^ (q - p) ≤ |X ω| ^ (q - p) := Real.rpow_le_rpow ha.le hω hd
    have h2 : 0 ≤ |X ω| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    rw [hsplit ω]
    calc a ^ (q - p) * |X ω| ^ p ≤ |X ω| ^ (q - p) * |X ω| ^ p :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = |X ω| ^ p * |X ω| ^ (q - p) := mul_comm _ _
  have hout : ∀ ω ∈ {ω | a ≤ |X ω|}ᶜ, |X ω| ^ q ≤ a ^ (q - p) * |X ω| ^ p := by
    intro ω hω
    have hlt : |X ω| < a := not_le.mp hω
    have h1 : |X ω| ^ (q - p) ≤ a ^ (q - p) := Real.rpow_le_rpow (abs_nonneg _) hlt.le hd
    have h2 : 0 ≤ |X ω| ^ p := Real.rpow_nonneg (abs_nonneg _) _
    rw [hsplit ω]
    calc |X ω| ^ p * |X ω| ^ (q - p) = |X ω| ^ (q - p) * |X ω| ^ p := mul_comm _ _
      _ ≤ a ^ (q - p) * |X ω| ^ p := mul_le_mul_of_nonneg_right h1 h2
  have I1 : a ^ (q - p) * ∫ ω in {ω | a ≤ |X ω|}, |X ω| ^ p ∂μ ≤
      ∫ ω in {ω | a ≤ |X ω|}, |X ω| ^ q ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hip.restrict (s := {ω | a ≤ |X ω|})).const_mul _)
      hiq.integrableOn hA hin
  have I2 : ∫ ω in {ω | a ≤ |X ω|}ᶜ, |X ω| ^ q ∂μ ≤
      a ^ (q - p) * ∫ ω in {ω | a ≤ |X ω|}ᶜ, |X ω| ^ p ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hiq.integrableOn
      ((hip.restrict (s := {ω | a ≤ |X ω|}ᶜ)).const_mul _) hA.compl hout
  have n1 : 0 ≤ ∫ ω in {ω | a ≤ |X ω|}, |X ω| ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have n2 : 0 ≤ ∫ ω in {ω | a ≤ |X ω|}ᶜ, |X ω| ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have k1 := mul_le_mul_of_nonneg_left I2 n1
  have k2 := mul_le_mul_of_nonneg_right I1 n2
  rw [← integral_add_compl hA hip, ← integral_add_compl hA hiq]
  nlinarith [k1, k2]

/-! ### Logarithmic amplitude laws -/

/-- **The logarithmic amplitude laws form a convolution semigroup.**  Let `ν`, `ν'` and `ν''` be
unit power laws with the same exponent function at the separations `ℓ`, `ℓ'` and `ℓ ℓ'`.  The laws
of `-log Y` on the event `{Y > 0}`, that is, the images of `ν` restricted to `(0, ∞)` under
`y ↦ -log y`, satisfy `μ'' = μ ∗ μ'`, where `∗` is the convolution of measures. -/
theorem IsUnitPowerLaw.logLaw_mul {ζ : ℝ → ℝ} {ℓ ℓ' : ℝ} {ν ν' ν'' : Measure ℝ} (hℓ : 0 ≤ ℓ)
    (hℓ' : 0 ≤ ℓ') (h : IsUnitPowerLaw ζ ℓ ν) (h' : IsUnitPowerLaw ζ ℓ' ν')
    (h'' : IsUnitPowerLaw ζ (ℓ * ℓ') ν'') :
    (ν''.restrict (Ioi 0)).map (fun y => -Real.log y) =
      Measure.conv ((ν.restrict (Ioi 0)).map (fun y => -Real.log y))
        ((ν'.restrict (Ioi 0)).map (fun y => -Real.log y)) := by
  have := h.1
  have := h'.1
  have hf : Measurable (fun z : ℝ × ℝ => z.1 * z.2) := by fun_prop
  have hg : Measurable (fun y : ℝ => -Real.log y) := by fun_prop
  have hadd : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := by fun_prop
  have hgg : Measurable (Prod.map (fun y : ℝ => -Real.log y) (fun y : ℝ => -Real.log y)) := by
    fun_prop
  -- both amplitudes lie in `[0, 1]` almost surely
  have e1 : ∀ᵐ z ∂(ν.prod ν'), z.1 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (mem_ae_iff.mpr h.2.1)
  have e2 : ∀ᵐ z ∂(ν.prod ν'), z.2 ∈ Icc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (mem_ae_iff.mpr h'.2.1)
  -- on `[0, 1]²` a positive product means two positive factors
  have hset : ((fun z : ℝ × ℝ => z.1 * z.2) ⁻¹' Ioi 0 : Set (ℝ × ℝ)) =ᵐ[ν.prod ν']
      (Ioi 0 ×ˢ Ioi 0 : Set (ℝ × ℝ)) := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [e1, e2] with z hz1 hz2
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_prod]
    constructor
    · intro hpos
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with hh | hh
      · exact hh
      · exact absurd hz1.1 (not_le.mpr hh.1)
    · rintro ⟨h1, h2⟩
      exact mul_pos h1 h2
  -- the restricted product law
  have hres : ((ν.prod ν').map (fun z : ℝ × ℝ => z.1 * z.2)).restrict (Ioi 0) =
      ((ν.restrict (Ioi 0)).prod (ν'.restrict (Ioi 0))).map (fun z : ℝ × ℝ => z.1 * z.2) := by
    rw [Measure.restrict_map hf measurableSet_Ioi, Measure.restrict_congr_set hset,
      Measure.prod_restrict]
  -- on the product of the restricted laws, `-log (y y') = -log y - log y'`
  have hpos : (fun y : ℝ => -Real.log y) ∘ (fun z : ℝ × ℝ => z.1 * z.2)
      =ᵐ[(ν.restrict (Ioi 0)).prod (ν'.restrict (Ioi 0))]
        (fun z : ℝ × ℝ => z.1 + z.2) ∘
          Prod.map (fun y : ℝ => -Real.log y) (fun y : ℝ => -Real.log y) := by
    have p1 : ∀ᵐ z ∂((ν.restrict (Ioi 0)).prod (ν'.restrict (Ioi 0))), z.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have p2 : ∀ᵐ z ∂((ν.restrict (Ioi 0)).prod (ν'.restrict (Ioi 0))), z.2 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [p1, p2] with z hz1 hz2
    simp only [Function.comp, Prod.map]
    rw [Real.log_mul (ne_of_gt hz1) (ne_of_gt hz2)]
    ring
  rw [h.eq_map_mul hℓ hℓ' h' h'', hres, Measure.map_map hg hf, Measure.map_congr hpos,
    ← Measure.map_map hadd hgg, ← Measure.map_prod_map _ _ hg hg]
  rfl

/-! ### Samples that carry the third moment -/

/-- **High-order moments of the samples that carry the third moment.**  If a set `A` of measure
at most `m` carries `∫_A |X|³ ≥ c`, then `∫_A |X|^p ≥ c^(p/3) m^(1 - p/3)` for every `p ≥ 3`. -/
theorem setIntegral_rpow_ge_of_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (A : Set Ω)
    {p c m : ℝ} (hp : 3 ≤ p) (hc : 0 ≤ c) (hm : 0 < m)
    (hint : Integrable (fun ω => |X ω| ^ p) μ) (hmeas : μ.real A ≤ m)
    (hflux : c ≤ ∫ ω in A, |X ω| ^ (3 : ℝ) ∂μ) :
    c ^ (p / 3) * m ^ (1 - p / 3) ≤ ∫ ω in A, |X ω| ^ p ∂μ := by
  have hH := setIntegral_cube_rpow_le hX A hp hint
  have hIp0 : 0 ≤ ∫ ω in A, |X ω| ^ p ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have he : 0 ≤ p / 3 - 1 := by linarith
  have h1 : c ^ (p / 3) ≤ (∫ ω in A, |X ω| ^ (3 : ℝ) ∂μ) ^ (p / 3) :=
    Real.rpow_le_rpow hc hflux (by linarith)
  have h2 : μ.real A ^ (p / 3 - 1) ≤ m ^ (p / 3 - 1) :=
    Real.rpow_le_rpow measureReal_nonneg hmeas he
  have h3 : c ^ (p / 3) ≤ m ^ (p / 3 - 1) * ∫ ω in A, |X ω| ^ p ∂μ :=
    h1.trans (hH.trans (mul_le_mul_of_nonneg_right h2 hIp0))
  have h4 : m ^ (1 - p / 3) * m ^ (p / 3 - 1) = 1 := by
    rw [← Real.rpow_add hm, show 1 - p / 3 + (p / 3 - 1) = (0 : ℝ) by ring, Real.rpow_zero]
  calc c ^ (p / 3) * m ^ (1 - p / 3)
      ≤ (m ^ (p / 3 - 1) * ∫ ω in A, |X ω| ^ p ∂μ) * m ^ (1 - p / 3) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hm.le _)
    _ = ∫ ω in A, |X ω| ^ p ∂μ := by
        rw [mul_comm, ← mul_assoc, h4, one_mul]

/-- **The lower bound increases with the concentration exponent.**  For `c ≥ 0`, `K > 0`,
`0 < ℓ ≤ 1`, `p ≥ 3` and `κ ≤ κ'`,
`(c ℓ)^(p/3) (K ℓ^κ)^(1 - p/3) ≤ (c ℓ)^(p/3) (K ℓ^κ')^(1 - p/3)`. -/
theorem concentration_bound_mono {c K ℓ p κ κ' : ℝ} (hc : 0 ≤ c) (hK : 0 < K) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hp : 3 ≤ p) (hκ : κ ≤ κ') :
    (c * ℓ) ^ (p / 3) * (K * ℓ ^ κ) ^ (1 - p / 3) ≤
      (c * ℓ) ^ (p / 3) * (K * ℓ ^ κ') ^ (1 - p / 3) := by
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (mul_nonneg hc hℓ.le) _)
  have hle : K * ℓ ^ κ' ≤ K * ℓ ^ κ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hℓ hℓ1 hκ) hK.le
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hK (Real.rpow_pos_of_pos hℓ _)) hle (by linarith)

/-! ### Characteristics -/

/-- **The velocity does not change along a characteristic.**  Let `u : ℝ × ℝ → ℝ`, written
`u (x, t)`, have the derivative `L` at the point `(x(t), t)` of a curve with
`x'(t) = u(x(t), t)`, and let Burgers' equation `∂ₜu + u ∂ₓu = 0` hold there, with
`∂ₜu = L (0, 1)` and `∂ₓu = L (1, 0)`.  Then `s ↦ u(x(s), s)` has derivative zero at `t`. -/
theorem hasDerivAt_comp_characteristic {u : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ → ℝ}
    {t : ℝ} (hu : HasFDerivAt u L (x t, t)) (hx : HasDerivAt x (u (x t, t)) t)
    (hB : L (0, 1) + u (x t, t) * L (1, 0) = 0) :
    HasDerivAt (fun s => u (x s, s)) 0 t := by
  have hc : HasDerivAt (fun s => (x s, s)) (u (x t, t), (1 : ℝ)) t :=
    hx.prodMk (hasDerivAt_id t)
  have hcomp := HasFDerivAt.comp_hasDerivAt (l := u) (f := fun s => (x s, s)) t hu hc
  have e : ((u (x t, t), (1 : ℝ)) : ℝ × ℝ) =
      u (x t, t) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hL : L (u (x t, t), (1 : ℝ)) = 0 := by
    rw [e, map_add, map_smul, smul_eq_mul]
    linarith
  rw [hL] at hcomp
  exact hcomp

/-- **A smooth solution is constant along each characteristic.**  If the hypotheses of
`hasDerivAt_comp_characteristic` hold at every time of `[a, b]`, then
`u(x(b), b) = u(x(a), a)`. -/
theorem eq_of_characteristic_curve {u : ℝ × ℝ → ℝ} {x : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt u L (x t, t) ∧
      HasDerivAt x (u (x t, t)) t ∧ L (0, 1) + u (x t, t) * L (1, 0) = 0) :
    u (x b, b) = u (x a, a) := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun s => u (x s, s)) 0 t := fun t ht => by
    obtain ⟨L, hu, hx, hB⟩ := h t ht
    exact hasDerivAt_comp_characteristic hu hx hB
  exact constant_of_has_deriv_right_zero (f := fun s => u (x s, s))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩

/-- **Faster characteristics overtake slower ones.**  If `y₁ < y₂` and `u₀(y₂) < u₀(y₁)`, the
characteristics `x = y + t u₀(y)` from `y₁` and `y₂` meet at the positive time
`(y₂ - y₁) / (u₀(y₁) - u₀(y₂))`. -/
theorem characteristics_meet {u₀ : ℝ → ℝ} {y₁ y₂ : ℝ} (h12 : y₁ < y₂) (hu : u₀ y₂ < u₀ y₁) :
    0 < (y₂ - y₁) / (u₀ y₁ - u₀ y₂) ∧
      y₁ + (y₂ - y₁) / (u₀ y₁ - u₀ y₂) * u₀ y₁ = y₂ + (y₂ - y₁) / (u₀ y₁ - u₀ y₂) * u₀ y₂ := by
  have hd : 0 < u₀ y₁ - u₀ y₂ := sub_pos.mpr hu
  refine ⟨div_pos (sub_pos.mpr h12) hd, ?_⟩
  field_simp
  ring

/-! ### Periodic potentials -/

/-- **A periodic potential gives an initial velocity of zero mean.**  If the potential is the
integral of the initial velocity, `ψ x = ψ 0 + ∫₀ˣ u₀`, and `ψ` has period `1`, then
`∫₀¹ u₀ = 0`. -/
theorem integral_eq_zero_of_periodic_potential {ψ u₀ : ℝ → ℝ}
    (hψ : ∀ x, ψ x = ψ 0 + ∫ y in (0 : ℝ)..x, u₀ y) (hper : Function.Periodic ψ 1) :
    ∫ y in (0 : ℝ)..1, u₀ y = 0 := by
  have h1 := hψ 1
  have h2 : ψ (0 + 1) = ψ 0 := hper 0
  rw [zero_add] at h2
  linarith

end Intermittency
