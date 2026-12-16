/-
Intermittency/Burgers/Jumps.lean

Small-separation limits of the structure functions of periodic functions of bounded variation,
their application to Hopf--Lax velocities, and the energy loss of a shock.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.HopfLax
public import Intermittency.Moments

/-!
# Structure functions of functions of bounded variation

Let `g, h : ℝ → ℝ` be nondecreasing with the same increment `c` over a period,
`g (x + 1) = g x + c` and `h (x + 1) = h x + c`, and let `u = g - h`.  Then `u` is `1`-periodic
and of bounded variation on a period.  Conversely, every `1`-periodic function with finite
variation over a period has this form (`exists_monotone_sub_of_periodic`, a periodic Jordan
decomposition).  The jump of `u` at `x` is `jump u x = u (x⁺) - u (x⁻)`, and
`jump_eq_of_monotone` expresses it through the one-sided limits of `g` and `h`.  There are
countably many jump points in a period.

* `tendsto_integral_abs_increment_rpow_div`: for every `p > 1`, the `p`-th powers of the jumps
  at the jump points in `[0, 1)` are summable, and
  `ℓ⁻¹ ∫₀¹ |u (x + ℓ) - u x| ^ p dx → ∑ |J| ^ p` as `ℓ → 0⁺`
  (`tendsto_structureFunction_div` states this for `S_p (ℓ) / ℓ`);
* `tendsto_integral_increment_cube_div`: `ℓ⁻¹ ∫₀¹ (u (x + ℓ) - u x) ^ 3 dx → ∑ J ^ 3`;
* `tendsto_integral_abs_increment_rpow_div_of_boundedVariationOn`,
  `tendsto_structureFunction_div_of_boundedVariationOn` and
  `tendsto_integral_increment_cube_div_of_boundedVariationOn`: the same limits for every
  `1`-periodic function with finite variation over a period;
* `hopfLaxVelocity_monotone_sub`, `jump_hopfLaxVelocity_nonpos`,
  `hopfLax_tendsto_integral_increment_cube_div`,
  `hopfLax_tendsto_integral_increment_cube_div_eq`: a Hopf–Lax velocity `(x - y x) / t` at a
  positive time, whose Lagrangian map `y` is nondecreasing and commutes with the unit
  translation, has this form and only downward jumps.  Its signed third moment therefore
  satisfies `ℓ⁻¹ ∫₀¹ (u (x + ℓ) - u x) ^ 3 dx → -∑ |J| ^ 3 = -12 ε` with
  `ε = ∑ |J| ^ 3 / 12`, and `hopfLax_tendsto_structureFunction_div` gives
  `S_p (ℓ) / ℓ → ∑ |J| ^ p` for `p > 1`;
* `shock_energy_loss_rate`: the identity `s [u² / 2] - [u³ / 3] = (u₋ - u₊) ^ 3 / 12` for the
  Rankine–Hugoniot speed `s = (u₋ + u₊) / 2` of a shock, where `[f] = f (u₊) - f (u₋)`.

**The proof.**  The right-continuous representative of `u` is
`v = rightLim g - rightLim h`.  It agrees with `u` outside a countable set
(`ae_increment_eq_rightLim`), and its increments are `μ_g ((x, x + ℓ]) - μ_h ((x, x + ℓ])` for the
Stieltjes measures `μ_g`, `μ_h` of `g` and `h`.  Write `f (s) = G (s) s` with `G` continuous and
`G 0 = 0` (`G (s) = |s| ^ p / s` or `G (s) = s ^ 2`).  By Fubini's theorem,
`ℓ⁻¹ ∫₀¹ G (δ_ℓ v (x)) μ_g ((x, x + ℓ]) dx` is the integral against `μ_g` of the window averages
`ℓ⁻¹ ∫_{[y - ℓ, y)} G (δ_ℓ v)` (`integral_mul_stieltjes_increment_eq`).  The window averages
converge to `G (J y)` at every point (`tendsto_window_average`), and dominated convergence
(`tendsto_integral_mul_stieltjes_increment`) gives the limit
`∫_{(0, 1]} G (J) dμ_g = ∑ G (J y) μ_g {y}` (`setIntegral_Ioc_eq_tsum_jump`).  The same holds for
`μ_h`, and `μ_g {y} - μ_h {y} = J y`.  Periodicity moves the jump points from `(0, 1]` to
`[0, 1)`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory Function

namespace Intermittency

/-! ### Jumps and one-sided limits -/

/-- The jump `u (x⁺) - u (x⁻)` of a function `u : ℝ → ℝ` at `x`: the difference of its right and
left limits there (`Function.rightLim` and `Function.leftLim`). -/
noncomputable def jump (u : ℝ → ℝ) (x : ℝ) : ℝ := rightLim u x - leftLim u x

/-- The jump of a difference `u = g - h` of nondecreasing functions is the difference of the
jumps of `g` and `h`. -/
theorem jump_eq_of_monotone {u g h : ℝ → ℝ} (hg : Monotone g) (hh : Monotone h)
    (hu : ∀ x, u x = g x - h x) (x : ℝ) :
    jump u x = (rightLim g x - leftLim g x) - (rightLim h x - leftLim h x) := by
  have hR : rightLim u x = rightLim g x - rightLim h x :=
    rightLim_eq_of_tendsto (((hg.tendsto_rightLim x).sub (hh.tendsto_rightLim x)).congr
      fun z => (hu z).symm)
  have hL : leftLim u x = leftLim g x - leftLim h x :=
    leftLim_eq_of_tendsto (((hg.tendsto_leftLim x).sub (hh.tendsto_leftLim x)).congr
      fun z => (hu z).symm)
  rw [jump, hR, hL]
  ring

/-- Translation by `-1` maps right neighbourhoods of `x + 1` to right neighbourhoods of `x`. -/
theorem tendsto_sub_one_nhdsGT (x : ℝ) :
    Tendsto (fun z : ℝ => z - 1) (𝓝[>] (x + 1)) (𝓝[>] x) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_sub_right (1 : ℝ)).tendsto' (x + 1) x (by ring)).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : x + 1 < z)
  show x < z - 1
  linarith

/-- Translation by `-1` maps left neighbourhoods of `x + 1` to left neighbourhoods of `x`. -/
theorem tendsto_sub_one_nhdsLT (x : ℝ) :
    Tendsto (fun z : ℝ => z - 1) (𝓝[<] (x + 1)) (𝓝[<] x) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_sub_right (1 : ℝ)).tendsto' (x + 1) x (by ring)).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z < x + 1)
  show z - 1 < x
  linarith

/-- The right limit of a nondecreasing function with `g (x + 1) = g x + c` has the same
property. -/
theorem rightLim_add_one {g : ℝ → ℝ} (hg : Monotone g) {c : ℝ}
    (hgc : ∀ x, g (x + 1) = g x + c) (x : ℝ) : rightLim g (x + 1) = rightLim g x + c := by
  refine rightLim_eq_of_tendsto ?_
  refine (((hg.tendsto_rightLim x).comp (tendsto_sub_one_nhdsGT x)).add_const c).congr
    fun z => ?_
  simp only [comp_apply]
  rw [← hgc, sub_add_cancel]

/-- The left limit of a nondecreasing function with `g (x + 1) = g x + c` has the same
property. -/
theorem leftLim_add_one {g : ℝ → ℝ} (hg : Monotone g) {c : ℝ}
    (hgc : ∀ x, g (x + 1) = g x + c) (x : ℝ) : leftLim g (x + 1) = leftLim g x + c := by
  refine leftLim_eq_of_tendsto ?_
  refine (((hg.tendsto_leftLim x).comp (tendsto_sub_one_nhdsLT x)).add_const c).congr
    fun z => ?_
  simp only [comp_apply]
  rw [← hgc, sub_add_cancel]

/-- The jumps of a difference of nondecreasing functions with the same increment over a period
are `1`-periodic. -/
theorem jump_add_one {u g h : ℝ → ℝ} (hg : Monotone g) (hh : Monotone h) {c : ℝ}
    (hgc : ∀ x, g (x + 1) = g x + c) (hhc : ∀ x, h (x + 1) = h x + c)
    (hu : ∀ x, u x = g x - h x) (x : ℝ) : jump u (x + 1) = jump u x := by
  rw [jump_eq_of_monotone hg hh hu, jump_eq_of_monotone hg hh hu, rightLim_add_one hg hgc,
    leftLim_add_one hg hgc, rightLim_add_one hh hhc, leftLim_add_one hh hhc]
  ring

/-- A difference of nondecreasing functions with the same increment over a period is bounded,
and so is its right-continuous representative. -/
theorem exists_bound_of_monotone_periodic {g h : ℝ → ℝ} (hg : Monotone g) (hh : Monotone h)
    {c : ℝ} (hgc : ∀ x, g (x + 1) = g x + c) (hhc : ∀ x, h (x + 1) = h x + c) :
    ∃ B, (∀ x, |g x - h x| ≤ B) ∧ ∀ x, |rightLim g x - rightLim h x| ≤ B := by
  have k1 := neg_abs_le (g 0)
  have k2 := le_abs_self (g 2)
  have k3 := neg_abs_le (h 0)
  have k4 := le_abs_self (h 2)
  have k5 := abs_nonneg (g 0)
  have k6 := abs_nonneg (g 2)
  have k7 := abs_nonneg (h 0)
  have k8 := abs_nonneg (h 2)
  refine ⟨|g 0| + |g 2| + (|h 0| + |h 2|), fun x => ?_, fun x => ?_⟩
  · have hper : Periodic (fun z => g z - h z) 1 := fun z => by
      simp only [hgc, hhc]
      ring
    obtain ⟨z, hz, hzx⟩ := hper.exists_mem_Ico₀ one_pos x
    have e : g x - h x = g z - h z := hzx
    have h1 : g 0 ≤ g z := hg hz.1
    have h2 : g z ≤ g 2 := hg (by linarith [hz.2])
    have h3 : h 0 ≤ h z := hh hz.1
    have h4 : h z ≤ h 2 := hh (by linarith [hz.2])
    rw [e, abs_le]
    constructor <;> linarith
  · have hper : Periodic (fun z => rightLim g z - rightLim h z) 1 := fun z => by
      simp only [rightLim_add_one hg hgc, rightLim_add_one hh hhc]
      ring
    obtain ⟨z, hz, hzx⟩ := hper.exists_mem_Ico₀ one_pos x
    have e : rightLim g x - rightLim h x = rightLim g z - rightLim h z := hzx
    have h1 : g 0 ≤ rightLim g z := (hg hz.1).trans (hg.le_rightLim le_rfl)
    have h2 : rightLim g z ≤ g 2 := hg.rightLim_le (by linarith [hz.2])
    have h3 : h 0 ≤ rightLim h z := (hh hz.1).trans (hh.le_rightLim le_rfl)
    have h4 : rightLim h z ≤ h 2 := hh.rightLim_le (by linarith [hz.2])
    rw [e, abs_le]
    constructor <;> linarith

/-- A difference of nondecreasing functions agrees with its right-continuous representative
outside a countable set, so the increments of the two agree almost everywhere. -/
theorem ae_increment_eq_rightLim {u g h : ℝ → ℝ} (hg : Monotone g) (hh : Monotone h)
    (hu : ∀ x, u x = g x - h x) (ℓ : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), u (x + ℓ) - u x =
      (rightLim g (x + ℓ) - rightLim h (x + ℓ)) - (rightLim g x - rightLim h x) := by
  set D : Set ℝ := {x | ¬ContinuousAt g x} ∪ {x | ¬ContinuousAt h x} with hD
  have hDc : D.Countable := hg.countable_not_continuousAt.union hh.countable_not_continuousAt
  have hD' : ((fun x => x + ℓ) ⁻¹' D).Countable := hDc.preimage (add_left_injective ℓ)
  have key : ∀ z, z ∉ D → u z = rightLim g z - rightLim h z := by
    intro z hz
    simp only [hD, mem_union, mem_ofPred_eq, not_or, not_not] at hz
    rw [hu, hg.continuousWithinAt_Ioi_iff_rightLim_eq.mp hz.1.continuousWithinAt,
      hh.continuousWithinAt_Ioi_iff_rightLim_eq.mp hz.2.continuousWithinAt]
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) ((hDc.union hD').measure_zero volume)
  rw [mem_ofPred_eq] at hx
  by_contra hxD
  simp only [mem_union, mem_preimage, not_or] at hxD
  exact hx (by rw [key x hxD.1, key (x + ℓ) hxD.2])

/-! ### Window averages of the increments -/

/-- **Window averages near a point.**  Let `v = rightLim g - rightLim h` be the right-continuous
representative of a difference of nondecreasing functions, and let `G` be continuous.  As
`ℓ → 0⁺`, the average of `G (v (x + ℓ) - v x)` over the window `y - ℓ ≤ x < y` tends to
`G (J y)`, where `J y = v (y⁺) - v (y⁻)` is the jump at `y`. -/
theorem tendsto_window_average {g h : ℝ → ℝ} (hg : Monotone g) (hh : Monotone h) {G : ℝ → ℝ}
    (hG : Continuous G) {Φ : ℝ → ℝ → ℝ}
    (hΦ : ∀ ℓ x, Φ ℓ x =
      G ((rightLim g (x + ℓ) - rightLim h (x + ℓ)) - (rightLim g x - rightLim h x)))
    (hΦm : ∀ ℓ, Measurable (Φ ℓ)) {M : ℝ} (hΦb : ∀ ℓ x, |Φ ℓ x| ≤ M) (y : ℝ) :
    Tendsto (fun ℓ => ℓ⁻¹ * ∫ x in Ico (y - ℓ) y, Φ ℓ x) (𝓝[>] 0)
      (𝓝 (G ((rightLim g y - leftLim g y) - (rightLim h y - leftLim h y)))) := by
  have hR : ∀ {f : ℝ → ℝ}, Monotone f →
      Tendsto (fun ℓ => rightLim f (y + ℓ)) (𝓝[>] 0) (𝓝 (rightLim f y)) := by
    intro f hf
    have h1 : Tendsto (fun ℓ : ℝ => y + ℓ) (𝓝[>] 0) (𝓝[≥] y) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.add continuous_id).tendsto' (0 : ℝ) y (by simp)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
      show y ≤ y + ℓ
      linarith
    exact (hf.stieltjesFunction.right_continuous y).tendsto.comp h1
  have hL : ∀ {f : ℝ → ℝ}, Monotone f →
      Tendsto (fun ℓ => rightLim f (y - ℓ)) (𝓝[>] 0) (𝓝 (leftLim f y)) := by
    intro f hf
    have h1 : Tendsto (fun ℓ : ℝ => y - ℓ) (𝓝[>] 0) (𝓝[<] y) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.sub continuous_id).tendsto' (0 : ℝ) y (by simp)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
      show y - ℓ < y
      linarith
    have h2 := (hf.rightLim.tendsto_leftLim y).comp h1
    rwa [leftLim_rightLim (hf.tendsto_leftLim y)] at h2
  -- the size of the oscillation of the increments over the window
  have he : Tendsto (fun ℓ => (rightLim g (y + ℓ) - rightLim g (y - ℓ) -
      (rightLim g y - leftLim g y)) + (rightLim h (y + ℓ) - rightLim h (y - ℓ) -
      (rightLim h y - leftLim h y))) (𝓝[>] 0) (𝓝 0) := by
    have hsum := (((hR hg).sub (hL hg)).sub_const (rightLim g y - leftLim g y)).add
      (((hR hh).sub (hL hh)).sub_const (rightLim h y - leftLim h y))
    have h0 : rightLim g y - leftLim g y - (rightLim g y - leftLim g y) +
        (rightLim h y - leftLim h y - (rightLim h y - leftLim h y)) = 0 := by ring
    rwa [h0] at hsum
  have hwin : ∀ ℓ, 0 < ℓ → ∀ x ∈ Ico (y - ℓ) y,
      |(rightLim g (x + ℓ) - rightLim h (x + ℓ)) - (rightLim g x - rightLim h x) -
        ((rightLim g y - leftLim g y) - (rightLim h y - leftLim h y))| ≤
      (rightLim g (y + ℓ) - rightLim g (y - ℓ) - (rightLim g y - leftLim g y)) +
        (rightLim h (y + ℓ) - rightLim h (y - ℓ) - (rightLim h y - leftLim h y)) := by
    intro ℓ hℓ x hx
    have a1 : rightLim g y ≤ rightLim g (x + ℓ) := hg.rightLim (by linarith [hx.1])
    have a2 : rightLim g (x + ℓ) ≤ rightLim g (y + ℓ) := hg.rightLim (by linarith [hx.2])
    have a3 : rightLim g (y - ℓ) ≤ rightLim g x := hg.rightLim hx.1
    have a4 : rightLim g x ≤ leftLim g y := hg.rightLim_le_leftLim hx.2
    have b1 : rightLim h y ≤ rightLim h (x + ℓ) := hh.rightLim (by linarith [hx.1])
    have b2 : rightLim h (x + ℓ) ≤ rightLim h (y + ℓ) := hh.rightLim (by linarith [hx.2])
    have b3 : rightLim h (y - ℓ) ≤ rightLim h x := hh.rightLim hx.1
    have b4 : rightLim h x ≤ leftLim h y := hh.rightLim_le_leftLim hx.2
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  set J := (rightLim g y - leftLim g y) - (rightLim h y - leftLim h y) with hJ
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuous_iff.mp hG J (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, he.eventually (gt_mem_nhds hδ)] with ℓ (hℓ : 0 < ℓ) heℓ
  have hvol : volume.real (Ico (y - ℓ) y) = ℓ := by
    rw [Real.volume_real_Ico_of_le (by linarith)]
    ring
  have hfin : volume (Ico (y - ℓ) y) < ⊤ := measure_Ico_lt_top
  have hint : IntegrableOn (Φ ℓ) (Ico (y - ℓ) y) :=
    Measure.integrableOn_of_bounded hfin.ne (hΦm ℓ).aestronglyMeasurable (M := M)
      (ae_of_all _ fun x => (Real.norm_eq_abs (Φ ℓ x)).le.trans (hΦb ℓ x))
  have hbound : ∀ x ∈ Ico (y - ℓ) y, ‖Φ ℓ x - G J‖ ≤ ε / 2 := by
    intro x hx
    have h1 := hGδ _ (by rw [Real.dist_eq]; exact (hwin ℓ hℓ x hx).trans_lt heℓ)
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs, hΦ]
    exact h1.le
  have hnorm := norm_setIntegral_le_of_norm_le_const hfin hbound
  rw [hvol] at hnorm
  have hsplit : ∫ x in Ico (y - ℓ) y, Φ ℓ x =
      (∫ x in Ico (y - ℓ) y, (Φ ℓ x - G J)) + ℓ * G J := by
    rw [integral_sub hint (integrableOn_const hfin.ne), setIntegral_const, hvol, smul_eq_mul]
    ring
  rw [Real.dist_eq, hsplit, mul_add, inv_mul_cancel_left₀ hℓ.ne', add_sub_cancel_right,
    abs_mul, abs_of_pos (inv_pos.mpr hℓ)]
  calc ℓ⁻¹ * |∫ x in Ico (y - ℓ) y, (Φ ℓ x - G J)| ≤ ℓ⁻¹ * (ε / 2 * ℓ) :=
        mul_le_mul_of_nonneg_left (by rwa [← Real.norm_eq_abs]) (inv_nonneg.mpr hℓ.le)
    _ = ε / 2 := by rw [mul_comm (ε / 2) ℓ, inv_mul_cancel_left₀ hℓ.ne']
    _ < ε := half_lt_self hε

/-! ### Integrals against Stieltjes measures -/

/-- Joint measurability of the window indicator `(x, y) ↦ 1_{y - ℓ ≤ x < y} φ x`. -/
theorem measurable_window {φ : ℝ → ℝ} (hφ : Measurable φ) (ℓ : ℝ) :
    Measurable (uncurry fun x y : ℝ => (Ico (y - ℓ) y).indicator φ x) := by
  have hS : MeasurableSet ({p : ℝ × ℝ | p.2 - ℓ ≤ p.1} ∩ {p : ℝ × ℝ | p.1 < p.2}) :=
    (measurableSet_le (measurable_snd.sub_const ℓ) measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have heq : (uncurry fun x y : ℝ => (Ico (y - ℓ) y).indicator φ x) =
      ({p : ℝ × ℝ | p.2 - ℓ ≤ p.1} ∩ {p : ℝ × ℝ | p.1 < p.2}).indicator fun p => φ p.1 := by
    funext ⟨a, b⟩
    simp only [uncurry_apply_pair, indicator, mem_Ico, mem_inter_iff, mem_ofPred_eq]
  rw [heq]
  exact (hφ.comp measurable_fst).indicator hS

/-- A bounded measurable function times the increment of a Stieltjes function is integrable on
the unit cell. -/
theorem integrableOn_mul_stieltjes_increment (F : StieltjesFunction ℝ) {φ : ℝ → ℝ}
    (hφm : Measurable φ) {M : ℝ} (hφb : ∀ x, |φ x| ≤ M) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    IntegrableOn (fun x => φ x * (F (x + ℓ) - F x)) (Ioc 0 1) := by
  refine Measure.integrableOn_of_bounded (M := M * (F 2 - F 0))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (hφm.mul ((F.mono.measurable.comp (measurable_id.add_const ℓ)).sub
      F.mono.measurable)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine ae_of_all _ fun x hx => ?_
  have h1 : 0 ≤ F (x + ℓ) - F x := sub_nonneg.mpr (F.mono (by linarith))
  have h2 : F (x + ℓ) - F x ≤ F 2 - F 0 :=
    sub_le_sub (F.mono (by linarith [hx.2])) (F.mono hx.1.le)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
  exact mul_le_mul (hφb x) h2 h1 ((abs_nonneg _).trans (hφb x))

/-- **Fubini over one period.**  For a Stieltjes function `F`, a bounded measurable `φ` and
`0 < ℓ ≤ 1`, the integral `∫_{(0, 1]} φ x (F (x + ℓ) - F x) dx` equals the integral, against the
Stieltjes measure of `F`, of the window integrals `∫_{(0, 1] ∩ [y - ℓ, y)} φ`. -/
theorem integral_mul_stieltjes_increment_eq (F : StieltjesFunction ℝ) {φ : ℝ → ℝ} {M ℓ : ℝ}
    (hφm : Measurable φ) (hφb : ∀ x, |φ x| ≤ M) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ∫ x in Ioc (0 : ℝ) 1, φ x * (F (x + ℓ) - F x) =
      ∫ y in Ioc (0 : ℝ) 2, (∫ x in Ioc (0 : ℝ) 1, (Ico (y - ℓ) y).indicator φ x) ∂F.measure := by
  have hfin : F.measure (Ioc (0 : ℝ) 2) ≠ ⊤ := by
    rw [F.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (F.measure.restrict (Ioc (0 : ℝ) 2)) :=
    isFiniteMeasure_restrict.mpr hfin
  have hint : Integrable (uncurry fun x y : ℝ => (Ico (y - ℓ) y).indicator φ x)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (F.measure.restrict (Ioc (0 : ℝ) 2))) :=
    Integrable.of_bound (measurable_window hφm ℓ).aestronglyMeasurable M
      (ae_of_all _ fun p => (norm_indicator_le_norm_self _ _).trans
        ((Real.norm_eq_abs _).le.trans (hφb _)))
  have hinner : ∀ x ∈ Ioc (0 : ℝ) 1,
      ∫ y in Ioc (0 : ℝ) 2, (Ico (y - ℓ) y).indicator φ x ∂F.measure =
        φ x * (F (x + ℓ) - F x) := by
    intro x hx
    have hfun : (fun y => (Ico (y - ℓ) y).indicator φ x) =
        (Ioc x (x + ℓ)).indicator fun _ => φ x := by
      funext y
      by_cases hy : y ∈ Ioc x (x + ℓ)
      · rw [indicator_of_mem hy,
          indicator_of_mem (show x ∈ Ico (y - ℓ) y from ⟨by linarith [hy.2], hy.1⟩)]
      · rw [indicator_of_notMem hy,
          indicator_of_notMem (show x ∉ Ico (y - ℓ) y from
            fun h => hy ⟨h.2, by linarith [h.1]⟩)]
    rw [hfun, integral_indicator_const _ measurableSet_Ioc, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc hx.1.le (by linarith [hx.2])), F.measure_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono (by linarith))), smul_eq_mul, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioc fun x hx => (hinner x hx).symm]
  exact integral_integral_swap hint

/-- **Dominated convergence against a Stieltjes measure.**  Let `F` be a Stieltjes function and
let `Φ ℓ` be measurable functions bounded by `M`.  If the window averages
`ℓ⁻¹ ∫_{[y - ℓ, y)} Φ ℓ` tend to `L y` for every `y ∈ (0, 1]`, then
`ℓ⁻¹ ∫_{(0, 1]} Φ ℓ x (F (x + ℓ) - F x) dx → ∫_{(0, 1]} L dμ_F` as `ℓ → 0⁺`. -/
theorem tendsto_integral_mul_stieltjes_increment (F : StieltjesFunction ℝ) {Φ : ℝ → ℝ → ℝ}
    {L : ℝ → ℝ} {M : ℝ} (hΦm : ∀ ℓ, Measurable (Φ ℓ)) (hΦb : ∀ ℓ x, |Φ ℓ x| ≤ M)
    (hlim : ∀ y ∈ Ioc (0 : ℝ) 1,
      Tendsto (fun ℓ => ℓ⁻¹ * ∫ x in Ico (y - ℓ) y, Φ ℓ x) (𝓝[>] 0) (𝓝 (L y))) :
    Tendsto (fun ℓ => ℓ⁻¹ * ∫ x in Ioc (0 : ℝ) 1, Φ ℓ x * (F (x + ℓ) - F x)) (𝓝[>] 0)
      (𝓝 (∫ y in Ioc (0 : ℝ) 1, L y ∂F.measure)) := by
  have hfin : F.measure (Ioc (0 : ℝ) 2) ≠ ⊤ := by
    rw [F.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (F.measure.restrict (Ioc (0 : ℝ) 2)) :=
    isFiniteMeasure_restrict.mpr hfin
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦb 0 0)
  have hAm : ∀ ℓ, StronglyMeasurable fun y =>
      ∫ x in Ioc (0 : ℝ) 1, (Ico (y - ℓ) y).indicator (Φ ℓ) x := fun ℓ =>
    StronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (measurable_window (hΦm ℓ) ℓ).stronglyMeasurable
  have hAb : ∀ ℓ, 0 < ℓ → ∀ y,
      ‖ℓ⁻¹ * ∫ x in Ioc (0 : ℝ) 1, (Ico (y - ℓ) y).indicator (Φ ℓ) x‖ ≤ M := by
    intro ℓ hℓ y
    rw [setIntegral_indicator measurableSet_Ico]
    have hvol : volume (Ioc (0 : ℝ) 1 ∩ Ico (y - ℓ) y) ≤ ENNReal.ofReal ℓ :=
      (measure_mono inter_subset_right).trans
        (le_of_eq (by rw [Real.volume_Ico, sub_sub_cancel]))
    have h1 := norm_setIntegral_le_of_norm_le_const (hvol.trans_lt ENNReal.ofReal_lt_top)
      fun x _ => (Real.norm_eq_abs (Φ ℓ x)).le.trans (hΦb ℓ x)
    have h2 : volume.real (Ioc (0 : ℝ) 1 ∩ Ico (y - ℓ) y) ≤ ℓ :=
      ENNReal.toReal_le_of_le_ofReal hℓ.le hvol
    rw [norm_mul, Real.norm_eq_abs ℓ⁻¹, abs_of_pos (inv_pos.mpr hℓ)]
    calc ℓ⁻¹ * ‖∫ x in Ioc (0 : ℝ) 1 ∩ Ico (y - ℓ) y, Φ ℓ x‖ ≤ ℓ⁻¹ * (M * ℓ) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hM))
            (inv_nonneg.mpr hℓ.le)
      _ = M := by rw [mul_comm M ℓ, inv_mul_cancel_left₀ hℓ.ne']
  have hpt : ∀ᵐ y ∂(F.measure.restrict (Ioc (0 : ℝ) 2)),
      Tendsto (fun ℓ => ℓ⁻¹ * ∫ x in Ioc (0 : ℝ) 1, (Ico (y - ℓ) y).indicator (Φ ℓ) x)
        (𝓝[>] 0) (𝓝 ((Ioc (0 : ℝ) 1).indicator L y)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun y hy => ?_
    by_cases hy1 : y ≤ 1
    · have hyI : y ∈ Ioc (0 : ℝ) 1 := ⟨hy.1, hy1⟩
      rw [indicator_of_mem hyI]
      refine (hlim y hyI).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hy.1] with ℓ hℓ
      have hsub : Ico (y - ℓ) y ⊆ Ioc 0 1 := fun x hx =>
        ⟨by linarith [hx.1, hℓ.2], by linarith [hx.2]⟩
      rw [setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub]
    · have hy1' : 1 < y := not_le.mp hy1
      have hyI : y ∉ Ioc (0 : ℝ) 1 := fun hmem => hy1 hmem.2
      rw [indicator_of_notMem hyI]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hy1')] with ℓ hℓ
      have hempty : Ioc (0 : ℝ) 1 ∩ Ico (y - ℓ) y = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx => by linarith [hx.1.2, hx.2.1, hℓ.2]
      rw [setIntegral_indicator measurableSet_Ico, hempty, setIntegral_empty, mul_zero]
  have hDCT := tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun ℓ => ((hAm ℓ).const_mul ℓ⁻¹).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with ℓ (hℓ : 0 < ℓ)
      exact ae_of_all _ (hAb ℓ hℓ))
    (integrable_const M) hpt
  have hlimit : ∫ y in Ioc (0 : ℝ) 2, (Ioc (0 : ℝ) 1).indicator L y ∂F.measure =
      ∫ y in Ioc (0 : ℝ) 1, L y ∂F.measure := by
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right one_le_two)]
  rw [← hlimit]
  refine hDCT.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ℓ hℓ
  rw [integral_const_mul, integral_mul_stieltjes_increment_eq F (hΦm ℓ) (hΦb ℓ) hℓ.1 hℓ.2]

/-- The masses of a Stieltjes measure at countably many points of `(0, 1]` are summable. -/
theorem summable_stieltjes_jump (F : StieltjesFunction ℝ) {S : Set ℝ} (hS : S.Countable)
    (hSsub : S ⊆ Ioc 0 1) : Summable fun y : S => F y - leftLim F y := by
  have h1 : ∀ y : S, (F.measure {(y : ℝ)}).toReal = F y - leftLim F y := fun y => by
    rw [F.measure_singleton, ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono.leftLim_le le_rfl))]
  have h2 : ∑' y : S, F.measure {(y : ℝ)} ≠ ⊤ := by
    rw [← measure_biUnion (f := fun b => ({b} : Set ℝ)) hS
      (fun a _ b _ hab => disjoint_singleton.mpr hab) fun _ _ => measurableSet_singleton _,
      biUnion_of_singleton]
    refine ne_top_of_le_ne_top ?_ (measure_mono hSsub)
    rw [F.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.summable_toReal h2).congr h1

/-- **Integral of a function supported on countably many points.**  If a bounded measurable
function vanishes on `(0, 1]` outside a countable set `S`, its integral over `(0, 1]` against a
Stieltjes measure is the sum over `S` of its values weighted by the masses of the atoms. -/
theorem setIntegral_Ioc_eq_tsum_jump (F : StieltjesFunction ℝ) {φ : ℝ → ℝ} (hφm : Measurable φ)
    {M : ℝ} (hφb : ∀ y, |φ y| ≤ M) {S : Set ℝ} (hS : S.Countable) (hSsub : S ⊆ Ioc 0 1)
    (hφ0 : ∀ y ∈ Ioc (0 : ℝ) 1, y ∉ S → φ y = 0) :
    ∫ y in Ioc (0 : ℝ) 1, φ y ∂F.measure = ∑' y : S, (F y - leftLim F y) * φ y := by
  have hfin : F.measure (Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [F.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn φ (Ioc 0 1) F.measure :=
    Measure.integrableOn_of_bounded hfin hφm.aestronglyMeasurable (M := M)
      (ae_of_all _ fun y => (Real.norm_eq_abs (φ y)).le.trans (hφb y))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hSsub
      fun y hy => hφ0 y hy.1 hy.2,
    setIntegral_countable φ hS (hint.mono_set hSsub)]
  refine tsum_congr fun y => ?_
  rw [measureReal_def, F.measure_singleton,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono.leftLim_le le_rfl)), smul_eq_mul]

/-! ### The limits over the jump points in `(0, 1]` -/

/-- **The common limit.**  Let `u = g - h` with `g`, `h` nondecreasing with the same increment
over a period, let `J y = u (y⁺) - u (y⁻)`, and let `G` be continuous with `G 0 = 0`.  Then the
family `G (J y) J y` over the jump points `y ∈ (0, 1]` is summable and
`ℓ⁻¹ ∫_{(0, 1]} G (δ_ℓ u) δ_ℓ u → ∑ G (J y) J y` as `ℓ → 0⁺`. -/
theorem tendsto_integral_mul_increment_Ioc {u g h J : ℝ → ℝ} (hg : Monotone g)
    (hh : Monotone h) {c : ℝ} (hgc : ∀ x, g (x + 1) = g x + c)
    (hhc : ∀ x, h (x + 1) = h x + c) (hu : ∀ x, u x = g x - h x)
    (hJ : ∀ y, J y = (rightLim g y - leftLim g y) - (rightLim h y - leftLim h y))
    {G : ℝ → ℝ} (hG : Continuous G) (hG0 : G 0 = 0) :
    Summable (fun y : {y : ℝ // y ∈ Ioc 0 1 ∧ J y ≠ 0} => G (J y) * J y) ∧
    Tendsto (fun ℓ => ℓ⁻¹ * ∫ x in Ioc (0 : ℝ) 1, G (u (x + ℓ) - u x) * (u (x + ℓ) - u x))
      (𝓝[>] 0) (𝓝 (∑' y : {y : ℝ // y ∈ Ioc 0 1 ∧ J y ≠ 0}, G (J y) * J y)) := by
  -- the Stieltjes functions of `g` and `h`
  obtain ⟨G₁, hG₁⟩ : ∃ F : StieltjesFunction ℝ, ⇑F = rightLim g :=
    ⟨hg.stieltjesFunction, rfl⟩
  obtain ⟨H₁, hH₁⟩ : ∃ F : StieltjesFunction ℝ, ⇑F = rightLim h :=
    ⟨hh.stieltjesFunction, rfl⟩
  have eGl : ∀ x, leftLim G₁ x = leftLim g x := fun x => by
    rw [hG₁]
    exact leftLim_rightLim (hg.tendsto_leftLim x)
  have eHl : ∀ x, leftLim H₁ x = leftLim h x := fun x => by
    rw [hH₁]
    exact leftLim_rightLim (hh.tendsto_leftLim x)
  -- bounds
  obtain ⟨B, hBu, hBv⟩ := exists_bound_of_monotone_periodic hg hh hgc hhc
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(2 * B)) (b := 2 * B)).exists_bound_of_continuousOn
    hG.continuousOn
  have hGM : ∀ s, |s| ≤ 2 * B → |G s| ≤ M := fun s hs => by
    have := hM s (mem_Icc.mpr (abs_le.mp hs))
    rwa [Real.norm_eq_abs] at this
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ → ℝ, ∀ ℓ x, Φ ℓ x =
      G ((rightLim g (x + ℓ) - rightLim h (x + ℓ)) - (rightLim g x - rightLim h x)) :=
    ⟨_, fun _ _ => rfl⟩
  have hvm : Measurable fun x => rightLim g x - rightLim h x :=
    hg.rightLim.measurable.sub hh.rightLim.measurable
  have hΦm : ∀ ℓ, Measurable (Φ ℓ) := fun ℓ => by
    rw [show Φ ℓ = fun x => G ((rightLim g (x + ℓ) - rightLim h (x + ℓ)) -
      (rightLim g x - rightLim h x)) from funext (hΦ ℓ)]
    exact hG.measurable.comp ((hvm.comp (measurable_id.add_const ℓ)).sub hvm)
  have hΦb : ∀ ℓ x, |Φ ℓ x| ≤ M := fun ℓ x => by
    rw [hΦ]
    refine hGM _ ?_
    have h1 := abs_le.mp (hBv (x + ℓ))
    have h2 := abs_le.mp (hBv x)
    rw [abs_le]
    constructor <;> linarith
  -- the jumps
  have hJb : ∀ y, |J y| ≤ 2 * B := fun y => by
    have hl : |leftLim g y - leftLim h y| ≤ B :=
      le_of_tendsto' ((hg.tendsto_leftLim y).sub (hh.tendsto_leftLim y)).abs hBu
    have h1 := abs_le.mp hl
    have h2 := abs_le.mp (hBv y)
    rw [hJ, abs_le]
    constructor <;> linarith
  have hGJ : ∀ y, |G (J y)| ≤ M := fun y => hGM _ (hJb y)
  have hJm : Measurable J := by
    rw [show J = fun y => (rightLim g y - leftLim g y) - (rightLim h y - leftLim h y) from
      funext hJ]
    exact (hg.rightLim.measurable.sub hg.leftLim.measurable).sub
      (hh.rightLim.measurable.sub hh.leftLim.measurable)
  have hGJm : Measurable fun y => G (J y) := hG.measurable.comp hJm
  set S : Set ℝ := {y | y ∈ Ioc 0 1 ∧ J y ≠ 0} with hS
  have hSc : S.Countable := by
    refine (hg.countable_not_continuousAt.union hh.countable_not_continuousAt).mono
      fun y hy => ?_
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hcon
    apply hy.2
    rw [hJ, hg.continuousAt_iff_leftLim_eq_rightLim.mp hcon.1,
      hh.continuousAt_iff_leftLim_eq_rightLim.mp hcon.2]
    ring
  have hSsub : S ⊆ Ioc 0 1 := fun y hy => hy.1
  have hGJ0 : ∀ y ∈ Ioc (0 : ℝ) 1, y ∉ S → G (J y) = 0 := fun y hy hyS => by
    have hJy : J y = 0 := by
      by_contra hne
      exact hyS ⟨hy, hne⟩
    rw [hJy, hG0]
  -- the limits against the two Stieltjes measures
  have hwin : ∀ y ∈ Ioc (0 : ℝ) 1, Tendsto (fun ℓ => ℓ⁻¹ * ∫ x in Ico (y - ℓ) y, Φ ℓ x)
      (𝓝[>] 0) (𝓝 (G (J y))) := fun y _ => by
    rw [hJ]
    exact tendsto_window_average hg hh hG hΦ hΦm hΦb y
  have hlimG := tendsto_integral_mul_stieltjes_increment G₁ hΦm hΦb hwin
  have hlimH := tendsto_integral_mul_stieltjes_increment H₁ hΦm hΦb hwin
  rw [setIntegral_Ioc_eq_tsum_jump G₁ hGJm hGJ hSc hSsub hGJ0] at hlimG
  rw [setIntegral_Ioc_eq_tsum_jump H₁ hGJm hGJ hSc hSsub hGJ0] at hlimH
  -- summability
  have hsum : ∀ F : StieltjesFunction ℝ,
      Summable fun y : S => (F y - leftLim F y) * G (J y) := fun F =>
    Summable.of_norm_bounded ((summable_stieltjes_jump F hSc hSsub).mul_right M) fun y => by
      have h0 : 0 ≤ F y - leftLim F y := sub_nonneg.mpr (F.mono.leftLim_le le_rfl)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (hGJ y) h0
  have hpt : ∀ y : S, (G₁ y - leftLim G₁ y) * G (J y) - (H₁ y - leftLim H₁ y) * G (J y) =
      G (J y) * J y := fun y => by
    rw [eGl, eHl, hG₁, hH₁, hJ]
    ring
  have htsum : ∑' y : S, (G₁ y - leftLim G₁ y) * G (J y) -
      ∑' y : S, (H₁ y - leftLim H₁ y) * G (J y) = ∑' y : S, G (J y) * J y := by
    rw [← (hsum G₁).tsum_sub (hsum H₁)]
    exact tsum_congr hpt
  refine ⟨((hsum G₁).sub (hsum H₁)).congr hpt, ?_⟩
  have hfinal := hlimG.sub hlimH
  rw [htsum] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ℓ hℓ
  rw [← mul_sub, ← integral_sub
    (integrableOn_mul_stieltjes_increment G₁ (hΦm ℓ) (hΦb ℓ) hℓ.1.le hℓ.2)
    (integrableOn_mul_stieltjes_increment H₁ (hΦm ℓ) (hΦb ℓ) hℓ.1.le hℓ.2)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_increment_eq_rightLim hg hh hu ℓ)] with x hx
  rw [hx, hΦ, hG₁, hH₁]
  ring

/-! ### From `(0, 1]` to `[0, 1)` -/

/-- The jump points in `(0, 1]` and in `[0, 1)` of a function `J` with `J 1 = J 0` correspond
under `1 ↦ 0`. -/
noncomputable def jumpPointsEquiv {J : ℝ → ℝ} (hJ : J 1 = J 0) :
    {y : ℝ // y ∈ Ioc 0 1 ∧ J y ≠ 0} ≃ {y : ℝ // y ∈ Ico 0 1 ∧ J y ≠ 0} where
  toFun y := ⟨if (y : ℝ) = 1 then 0 else y, by
    split_ifs with h
    · have h' := y.2.2
      rw [h] at h'
      exact ⟨⟨le_rfl, one_pos⟩, by rwa [← hJ]⟩
    · exact ⟨⟨y.2.1.1.le, lt_of_le_of_ne y.2.1.2 h⟩, y.2.2⟩⟩
  invFun y := ⟨if (y : ℝ) = 0 then 1 else y, by
    split_ifs with h
    · have h' := y.2.2
      rw [h] at h'
      exact ⟨⟨one_pos, le_rfl⟩, by rwa [hJ]⟩
    · exact ⟨⟨lt_of_le_of_ne y.2.1.1 (Ne.symm h), y.2.1.2.le⟩, y.2.2⟩⟩
  left_inv y := by
    apply Subtype.ext
    by_cases h : (y : ℝ) = 1
    · simp [h]
    · simp [h, y.2.1.1.ne']
  right_inv y := by
    apply Subtype.ext
    by_cases h : (y : ℝ) = 0
    · simp [h]
    · simp [h, y.2.1.2.ne]

/-- The correspondence `jumpPointsEquiv` preserves the value of `J`. -/
theorem jump_jumpPointsEquiv {J : ℝ → ℝ} (hJ : J 1 = J 0)
    (y : {y : ℝ // y ∈ Ioc 0 1 ∧ J y ≠ 0}) : J (jumpPointsEquiv hJ y) = J y := by
  show J (if (y : ℝ) = 1 then 0 else y) = J y
  split_ifs with h
  · rw [h, hJ]
  · rfl

/-- A sum over the jump points in `(0, 1]` equals the same sum over the jump points in
`[0, 1)` when `J 1 = J 0`. -/
theorem tsum_jumpPoints_Ioc_eq_Ico {J : ℝ → ℝ} (hJ : J 1 = J 0) (f : ℝ → ℝ) :
    ∑' y : {y : ℝ // y ∈ Ioc 0 1 ∧ J y ≠ 0}, f (J y) =
      ∑' y : {y : ℝ // y ∈ Ico 0 1 ∧ J y ≠ 0}, f (J y) := by
  rw [← (jumpPointsEquiv hJ).tsum_eq fun y : {y : ℝ // y ∈ Ico 0 1 ∧ J y ≠ 0} => f (J y)]
  exact tsum_congr fun y => by rw [jump_jumpPointsEquiv hJ y]

/-- Summability over the jump points in `(0, 1]` and over those in `[0, 1)` are equivalent when
`J 1 = J 0`. -/
theorem summable_jumpPoints_Ioc_iff_Ico {J : ℝ → ℝ} (hJ : J 1 = J 0) (f : ℝ → ℝ) :
    Summable (fun y : {y : ℝ // y ∈ Ioc 0 1 ∧ J y ≠ 0} => f (J y)) ↔
      Summable (fun y : {y : ℝ // y ∈ Ico 0 1 ∧ J y ≠ 0} => f (J y)) := by
  have e : (fun y : {y : ℝ // y ∈ Ico 0 1 ∧ J y ≠ 0} => f (J y)) ∘ jumpPointsEquiv hJ =
      fun y : {y : ℝ // y ∈ Ioc 0 1 ∧ J y ≠ 0} => f (J y) := funext fun y => by
    rw [comp_apply, jump_jumpPointsEquiv hJ y]
  rw [← (jumpPointsEquiv hJ).summable_iff, e]

/-! ### Structure functions of functions of bounded variation -/

/-- For `p > 1` the function `s ↦ |s| ^ p / s` (with value `0` at `0`) is continuous. -/
theorem continuous_abs_rpow_div_self {p : ℝ} (hp : 1 < p) :
    Continuous fun s : ℝ => |s| ^ p / s := by
  have hp1 : (0 : ℝ) ≤ p - 1 := by linarith
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · have hlim : Tendsto (fun s : ℝ => |s| ^ (p - 1)) (𝓝 0) (𝓝 0) :=
      (continuous_abs.rpow_const fun _ => Or.inr hp1).tendsto' 0 0
        (by simp [Real.zero_rpow (show p - 1 ≠ 0 by linarith)])
    have hbound : ∀ s : ℝ, ‖|s| ^ p / s‖ ≤ |s| ^ (p - 1) := by
      intro s
      rcases eq_or_ne s 0 with rfl | hs
      · rw [div_zero, norm_zero]
        exact Real.rpow_nonneg (abs_nonneg _) _
      · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) p),
          Real.rpow_sub_one (abs_ne_zero.mpr hs)]
    show Tendsto (fun s : ℝ => |s| ^ p / s) (𝓝 0) (𝓝 (|(0 : ℝ)| ^ p / 0))
    rw [div_zero]
    exact squeeze_zero_norm hbound hlim
  · exact ((continuous_abs.rpow_const fun _ => Or.inr (by linarith)).continuousAt).div
      continuousAt_id hs

/-- `|s| ^ p = (|s| ^ p / s) s` for `p ≠ 0`, including at `s = 0`. -/
theorem abs_rpow_div_self_mul_self {p : ℝ} (hp : p ≠ 0) (s : ℝ) : |s| ^ p / s * s = |s| ^ p := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [abs_zero, Real.zero_rpow hp, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ hs

/-- **Structure functions of a function of bounded variation.**  Let `u = g - h`, where `g` and
`h` are nondecreasing with the same increment over a period, so that `u` is `1`-periodic and of
bounded variation on a period.  For every `p > 1` the `p`-th powers of the jumps
`J = u (x⁺) - u (x⁻)` at the jump points `x ∈ [0, 1)` are summable, and
`S_p (ℓ) / ℓ → ∑ |J| ^ p` as `ℓ → 0⁺`, where `S_p (ℓ) = ∫₀¹ |u (x + ℓ) - u x| ^ p dx`. -/
theorem tendsto_integral_abs_increment_rpow_div {u g h : ℝ → ℝ} (hg : Monotone g)
    (hh : Monotone h) {c : ℝ} (hgc : ∀ x, g (x + 1) = g x + c)
    (hhc : ∀ x, h (x + 1) = h x + c) (hu : ∀ x, u x = g x - h x) {p : ℝ} (hp : 1 < p) :
    Summable (fun x : {x : ℝ // x ∈ Ico 0 1 ∧ jump u x ≠ 0} => |jump u x| ^ p) ∧
    Tendsto (fun ℓ => (∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| ^ p) / ℓ) (𝓝[>] 0)
      (𝓝 (∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump u x ≠ 0}, |jump u x| ^ p)) := by
  have hp0 : p ≠ 0 := by linarith
  obtain ⟨hs, hl⟩ := tendsto_integral_mul_increment_Ioc hg hh hgc hhc hu
    (jump_eq_of_monotone hg hh hu) (continuous_abs_rpow_div_self hp) (div_zero _)
  simp only [abs_rpow_div_self_mul_self hp0] at hs hl
  have hJ1 : jump u 1 = jump u 0 := by
    have h1 := jump_add_one hg hh hgc hhc hu 0
    rwa [zero_add] at h1
  refine ⟨(summable_jumpPoints_Ioc_iff_Ico hJ1 fun s => |s| ^ p).mp hs, ?_⟩
  rw [← tsum_jumpPoints_Ioc_eq_Ico hJ1 fun s => |s| ^ p]
  refine hl.congr fun ℓ => ?_
  rw [intervalIntegral.integral_of_le zero_le_one, div_eq_inv_mul]

/-- **Structure functions of a function of bounded variation**, in terms of the structure
functions `S_p (ℓ) = structureFunction unitMeasure (increment u) p ℓ` of the space average: for
`u = g - h` as in `tendsto_integral_abs_increment_rpow_div` and `p > 1`,
`S_p (ℓ) / ℓ → ∑ |J| ^ p` as `ℓ → 0⁺`, the sum running over the jump points in `[0, 1)`. -/
theorem tendsto_structureFunction_div {u g h : ℝ → ℝ} (hg : Monotone g) (hh : Monotone h)
    {c : ℝ} (hgc : ∀ x, g (x + 1) = g x + c) (hhc : ∀ x, h (x + 1) = h x + c)
    (hu : ∀ x, u x = g x - h x) {p : ℝ} (hp : 1 < p) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment u) p ℓ / ℓ) (𝓝[>] 0)
      (𝓝 (∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump u x ≠ 0}, |jump u x| ^ p)) := by
  simp only [structureFunction_unit]
  exact (tendsto_integral_abs_increment_rpow_div hg hh hgc hhc hu hp).2

/-- **Signed third moment of a function of bounded variation.**  For `u = g - h` as in
`tendsto_integral_abs_increment_rpow_div`, the cubes of the jumps at the jump points in `[0, 1)`
are summable, and `ℓ⁻¹ ∫₀¹ (u (x + ℓ) - u x) ^ 3 dx → ∑ J ^ 3` as `ℓ → 0⁺`. -/
theorem tendsto_integral_increment_cube_div {u g h : ℝ → ℝ} (hg : Monotone g)
    (hh : Monotone h) {c : ℝ} (hgc : ∀ x, g (x + 1) = g x + c)
    (hhc : ∀ x, h (x + 1) = h x + c) (hu : ∀ x, u x = g x - h x) :
    Summable (fun x : {x : ℝ // x ∈ Ico 0 1 ∧ jump u x ≠ 0} => jump u x ^ 3) ∧
    Tendsto (fun ℓ => (∫ x in (0 : ℝ)..1, (u (x + ℓ) - u x) ^ 3) / ℓ) (𝓝[>] 0)
      (𝓝 (∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump u x ≠ 0}, jump u x ^ 3)) := by
  obtain ⟨hs, hl⟩ := tendsto_integral_mul_increment_Ioc hg hh hgc hhc hu
    (jump_eq_of_monotone hg hh hu) (continuous_pow 2) (zero_pow two_ne_zero)
  have hcube : ∀ s : ℝ, s ^ 2 * s = s ^ 3 := fun s => by ring
  simp only [hcube] at hs hl
  have hJ1 : jump u 1 = jump u 0 := by
    have h1 := jump_add_one hg hh hgc hhc hu 0
    rwa [zero_add] at h1
  refine ⟨(summable_jumpPoints_Ioc_iff_Ico hJ1 fun s => s ^ 3).mp hs, ?_⟩
  rw [← tsum_jumpPoints_Ioc_eq_Ico hJ1 fun s => s ^ 3]
  refine hl.congr fun ℓ => ?_
  rw [intervalIntegral.integral_of_le zero_le_one, div_eq_inv_mul]

/-! ### Periodic functions of bounded variation -/

/-- The variation of a function over a translated set equals its variation over the set when the
function is invariant under the translation. -/
theorem eVariationOn_image_add_eq {u : ℝ → ℝ} {a : ℝ} (ha : ∀ x, u (x + a) = u x)
    (s : Set ℝ) : eVariationOn u ((fun x => x + a) '' s) = eVariationOn u s := by
  rw [← eVariationOn.comp_eq_of_monotoneOn u (fun x => x + a)
    (fun x _ y _ hxy => by show x + a ≤ y + a; linarith)]
  congr 1
  funext x
  exact ha x

/-- A `1`-periodic function with finite variation over `[0, 1]` has finite variation over every
compact interval. -/
theorem locallyBoundedVariationOn_of_periodic {u : ℝ → ℝ} (hper : Periodic u 1)
    (hbv : BoundedVariationOn u (Icc 0 1)) : LocallyBoundedVariationOn u univ := by
  have hV : ∀ n : ℕ, eVariationOn u (Icc 0 (n : ℝ)) ≠ ⊤ := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, Icc_self, eVariationOn.subsingleton u subsingleton_singleton]
      exact ENNReal.zero_ne_top
    | succ n ih =>
      have hsplit := eVariationOn.Icc_add_Icc u (s := univ) (Nat.cast_nonneg n)
        (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) (mem_univ _)
      rw [univ_inter, univ_inter, univ_inter] at hsplit
      rw [← hsplit]
      refine ENNReal.add_ne_top.mpr ⟨ih, ?_⟩
      have himg : Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) = (fun x => x + (n : ℝ)) '' Icc 0 1 := by
        rw [image_add_const_Icc, zero_add, Nat.cast_succ, add_comm]
      have hn : ∀ x, u (x + (n : ℝ)) = u x := fun x => by
        have h1 := (hper.nat_mul n) x
        rwa [mul_one] at h1
      rw [himg, eVariationOn_image_add_eq hn]
      exact hbv
  intro a b _ _
  rw [univ_inter]
  obtain ⟨N, hN⟩ := exists_nat_ge (max |a| |b|)
  have hNa : |a| ≤ N := (le_max_left _ _).trans hN
  have hNb : |b| ≤ N := (le_max_right _ _).trans hN
  have hsub : Icc a b ⊆ (fun x => x + (-(N : ℝ))) '' Icc 0 ((2 * N : ℕ) : ℝ) := by
    rw [image_add_const_Icc]
    intro x hx
    have h1 := neg_abs_le a
    have h2 := le_abs_self b
    constructor
    · linarith [hx.1]
    · push_cast
      linarith [hx.2]
  have hN' : ∀ x, u (x + -(N : ℝ)) = u x := fun x => by
    have h1 := hper.sub_nat_mul_eq N (x := x)
    rwa [mul_one, sub_eq_add_neg] at h1
  have h2N := hV (2 * N)
  rw [← eVariationOn_image_add_eq hN'] at h2N
  exact ne_top_of_le_ne_top h2N (eVariationOn.mono u hsub)

/-- **Jordan decomposition of a periodic function of bounded variation.**  A `1`-periodic
function with finite variation over `[0, 1]` is the difference `g - h` of two nondecreasing
functions which increase by the same amount `c` over a period.  One may take for `g` the signed
variation from `0`; then `c` is the variation over a period and `h = g - u`. -/
theorem exists_monotone_sub_of_periodic {u : ℝ → ℝ} (hper : Periodic u 1)
    (hbv : BoundedVariationOn u (Icc 0 1)) :
    ∃ g h : ℝ → ℝ, ∃ c : ℝ, Monotone g ∧ Monotone h ∧ (∀ x, g (x + 1) = g x + c) ∧
      (∀ x, h (x + 1) = h x + c) ∧ ∀ x, u x = g x - h x := by
  have hloc := locallyBoundedVariationOn_of_periodic hper hbv
  have htr : ∀ a b,
      variationOnFromTo u univ (a + 1) (b + 1) = variationOnFromTo u univ a b := by
    intro a b
    have himg : ∀ a b : ℝ,
        univ ∩ Icc (a + 1) (b + 1) = (fun x => x + 1) '' (univ ∩ Icc a b) := by
      intro a b
      rw [univ_inter, univ_inter, image_add_const_Icc]
    rcases le_total a b with hab | hab
    · rw [variationOnFromTo.eq_of_le u univ (by linarith : a + 1 ≤ b + 1),
        variationOnFromTo.eq_of_le u univ hab, himg, eVariationOn_image_add_eq hper]
    · rw [variationOnFromTo.eq_of_ge u univ (by linarith : b + 1 ≤ a + 1),
        variationOnFromTo.eq_of_ge u univ hab, himg, eVariationOn_image_add_eq hper]
  have hinc : ∀ x, variationOnFromTo u univ 0 (x + 1) =
      variationOnFromTo u univ 0 x + variationOnFromTo u univ 0 1 := by
    intro x
    have h1 := variationOnFromTo.add hloc (mem_univ 0) (mem_univ 1) (mem_univ (x + 1))
    have h2 := htr 0 x
    rw [zero_add] at h2
    linarith
  refine ⟨variationOnFromTo u univ 0, variationOnFromTo u univ 0 - u,
    variationOnFromTo u univ 0 1,
    monotoneOn_univ.mp (variationOnFromTo.monotoneOn hloc (mem_univ 0)),
    monotoneOn_univ.mp (variationOnFromTo.sub_self_monotoneOn hloc (mem_univ 0)),
    hinc, fun x => ?_, fun x => ?_⟩
  · rw [Pi.sub_apply, Pi.sub_apply, hinc, hper x]
    ring
  · rw [Pi.sub_apply]
    ring

/-- **Structure functions of a periodic function of bounded variation.**  Let `u` be
`1`-periodic with finite total variation over a period.  For every `p > 1` the `p`-th powers of
the jumps `J = u (x⁺) - u (x⁻)` at the jump points `x ∈ [0, 1)` are summable, and
`ℓ⁻¹ ∫₀¹ |u (x + ℓ) - u x| ^ p dx → ∑ |J| ^ p` as `ℓ → 0⁺`. -/
theorem tendsto_integral_abs_increment_rpow_div_of_boundedVariationOn {u : ℝ → ℝ}
    (hper : Periodic u 1) (hbv : BoundedVariationOn u (Icc 0 1)) {p : ℝ} (hp : 1 < p) :
    Summable (fun x : {x : ℝ // x ∈ Ico 0 1 ∧ jump u x ≠ 0} => |jump u x| ^ p) ∧
    Tendsto (fun ℓ => (∫ x in (0 : ℝ)..1, |u (x + ℓ) - u x| ^ p) / ℓ) (𝓝[>] 0)
      (𝓝 (∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump u x ≠ 0}, |jump u x| ^ p)) := by
  obtain ⟨g, h, c, hg, hh, hgc, hhc, hu⟩ := exists_monotone_sub_of_periodic hper hbv
  exact tendsto_integral_abs_increment_rpow_div hg hh hgc hhc hu hp

/-- **Structure functions of a periodic function of bounded variation**, in terms of
`structureFunction`: for `u` `1`-periodic with finite total variation over a period and `p > 1`,
`S_p (ℓ) / ℓ → ∑ |J| ^ p` as `ℓ → 0⁺`, the sum running over the jump points in `[0, 1)`. -/
theorem tendsto_structureFunction_div_of_boundedVariationOn {u : ℝ → ℝ}
    (hper : Periodic u 1) (hbv : BoundedVariationOn u (Icc 0 1)) {p : ℝ} (hp : 1 < p) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment u) p ℓ / ℓ) (𝓝[>] 0)
      (𝓝 (∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump u x ≠ 0}, |jump u x| ^ p)) := by
  obtain ⟨g, h, c, hg, hh, hgc, hhc, hu⟩ := exists_monotone_sub_of_periodic hper hbv
  exact tendsto_structureFunction_div hg hh hgc hhc hu hp

/-- **Signed third moment of a periodic function of bounded variation.**  Let `u` be
`1`-periodic with finite total variation over a period.  The cubes of the jumps at the jump
points in `[0, 1)` are summable, and `ℓ⁻¹ ∫₀¹ (u (x + ℓ) - u x) ^ 3 dx → ∑ J ^ 3` as
`ℓ → 0⁺`. -/
theorem tendsto_integral_increment_cube_div_of_boundedVariationOn {u : ℝ → ℝ}
    (hper : Periodic u 1) (hbv : BoundedVariationOn u (Icc 0 1)) :
    Summable (fun x : {x : ℝ // x ∈ Ico 0 1 ∧ jump u x ≠ 0} => jump u x ^ 3) ∧
    Tendsto (fun ℓ => (∫ x in (0 : ℝ)..1, (u (x + ℓ) - u x) ^ 3) / ℓ) (𝓝[>] 0)
      (𝓝 (∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump u x ≠ 0}, jump u x ^ 3)) := by
  obtain ⟨g, h, c, hg, hh, hgc, hhc, hu⟩ := exists_monotone_sub_of_periodic hper hbv
  exact tendsto_integral_increment_cube_div hg hh hgc hhc hu

/-! ### Hopf–Lax velocities -/

/-- A Hopf–Lax velocity is the difference of `x / t` and `y x / t`. -/
theorem hopfLaxVelocity_eq_sub (t : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    hopfLaxVelocity t y x = x / t - y x / t :=
  sub_div x (y x) t

/-- **Hopf–Lax velocities are of bounded variation.**  Let `t > 0` and let the Lagrangian map `y`
be nondecreasing with `y (x + 1) = y x + 1`.  Then the velocity `(x - y x) / t` is the difference
of `x / t` and `y x / t`, which are nondecreasing and both increase by `1 / t` over a period. -/
theorem hopfLaxVelocity_monotone_sub {t : ℝ} (ht : 0 < t) {y : ℝ → ℝ} (hmono : Monotone y)
    (hy : ∀ x, y (x + 1) = y x + 1) :
    Monotone (fun x : ℝ => x / t) ∧ Monotone (fun x => y x / t) ∧
      (∀ x : ℝ, (x + 1) / t = x / t + 1 / t) ∧ (∀ x, y (x + 1) / t = y x / t + 1 / t) ∧
      ∀ x, hopfLaxVelocity t y x = x / t - y x / t :=
  ⟨fun _ _ hab => div_le_div_of_nonneg_right hab ht.le,
    fun _ _ hab => div_le_div_of_nonneg_right (hmono hab) ht.le,
    fun x => add_div x 1 t, fun x => by rw [hy, add_div], hopfLaxVelocity_eq_sub t y⟩

/-- The jump of a Hopf–Lax velocity is the jump of the Lagrangian map, with the opposite sign,
divided by `t`. -/
theorem jump_hopfLaxVelocity {t : ℝ} {y : ℝ → ℝ} (hy : Monotone y) (x : ℝ) :
    jump (hopfLaxVelocity t y) x = -(rightLim y x - leftLim y x) / t := by
  have hR : rightLim (hopfLaxVelocity t y) x = (x - rightLim y x) / t :=
    rightLim_eq_of_tendsto (((tendsto_id.mono_left nhdsWithin_le_nhds).sub
      (hy.tendsto_rightLim x)).div_const t)
  have hL : leftLim (hopfLaxVelocity t y) x = (x - leftLim y x) / t :=
    leftLim_eq_of_tendsto (((tendsto_id.mono_left nhdsWithin_le_nhds).sub
      (hy.tendsto_leftLim x)).div_const t)
  rw [jump, hR, hL]
  ring

/-- **The jumps of a Hopf–Lax velocity are downward**: at a positive time, with a nondecreasing
Lagrangian map, `u (x⁺) - u (x⁻) ≤ 0` at every point. -/
theorem jump_hopfLaxVelocity_nonpos {t : ℝ} (ht : 0 < t) {y : ℝ → ℝ} (hy : Monotone y)
    (x : ℝ) : jump (hopfLaxVelocity t y) x ≤ 0 := by
  rw [jump_hopfLaxVelocity hy]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr (hy.leftLim_le_rightLim le_rfl))) ht.le

/-- **Structure functions of a Hopf–Lax velocity.**  Let `t > 0` and let `y` be nondecreasing with
`y (x + 1) = y x + 1`.  For every `p > 1` the `p`-th powers of the jumps of the velocity
`(x - y x) / t` at the jump points in `[0, 1)` are summable, and `S_p (ℓ) / ℓ → ∑ |J| ^ p` as
`ℓ → 0⁺`. -/
theorem hopfLax_tendsto_structureFunction_div {t : ℝ} (ht : 0 < t) {y : ℝ → ℝ}
    (hmono : Monotone y) (hy : ∀ x, y (x + 1) = y x + 1) {p : ℝ} (hp : 1 < p) :
    Summable (fun x : {x : ℝ // x ∈ Ico 0 1 ∧ jump (hopfLaxVelocity t y) x ≠ 0} =>
      |jump (hopfLaxVelocity t y) x| ^ p) ∧
    Tendsto (fun ℓ => structureFunction unitMeasure (increment (hopfLaxVelocity t y)) p ℓ / ℓ)
      (𝓝[>] 0) (𝓝 (∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump (hopfLaxVelocity t y) x ≠ 0},
        |jump (hopfLaxVelocity t y) x| ^ p)) := by
  obtain ⟨hg, hh, hgc, hhc, hu⟩ := hopfLaxVelocity_monotone_sub ht hmono hy
  exact ⟨(tendsto_integral_abs_increment_rpow_div hg hh hgc hhc hu hp).1,
    tendsto_structureFunction_div hg hh hgc hhc hu hp⟩

/-- **Signed third moment of a Hopf–Lax velocity.**  Let `t > 0` and let `y` be nondecreasing with
`y (x + 1) = y x + 1`, for instance a periodic Hopf–Lax selection.  The cubes of the jumps of the
velocity `u = (x - y x) / t` at the jump points in `[0, 1)` are summable.  Since the jumps are
downward, `ℓ⁻¹ ∫₀¹ (u (x + ℓ) - u x) ^ 3 dx → -∑ |J| ^ 3` as `ℓ → 0⁺`. -/
theorem hopfLax_tendsto_integral_increment_cube_div {t : ℝ} (ht : 0 < t) {y : ℝ → ℝ}
    (hmono : Monotone y) (hy : ∀ x, y (x + 1) = y x + 1) :
    Summable (fun x : {x : ℝ // x ∈ Ico 0 1 ∧ jump (hopfLaxVelocity t y) x ≠ 0} =>
      |jump (hopfLaxVelocity t y) x| ^ 3) ∧
    Tendsto (fun ℓ => (∫ x in (0 : ℝ)..1,
        (hopfLaxVelocity t y (x + ℓ) - hopfLaxVelocity t y x) ^ 3) / ℓ) (𝓝[>] 0)
      (𝓝 (-∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump (hopfLaxVelocity t y) x ≠ 0},
        |jump (hopfLaxVelocity t y) x| ^ 3)) := by
  obtain ⟨hg, hh, hgc, hhc, hu⟩ := hopfLaxVelocity_monotone_sub ht hmono hy
  obtain ⟨hs, hl⟩ := tendsto_integral_increment_cube_div hg hh hgc hhc hu
  have hcube : ∀ x, jump (hopfLaxVelocity t y) x ^ 3 = -|jump (hopfLaxVelocity t y) x| ^ 3 :=
    fun x => by
      rw [abs_of_nonpos (jump_hopfLaxVelocity_nonpos ht hmono x)]
      ring
  simp only [hcube, tsum_neg, summable_neg_iff] at hs hl
  exact ⟨hs, hl⟩

/-- **The signed third moment of a Hopf–Lax velocity and the energy loss.**  Under the hypotheses
of `hopfLax_tendsto_integral_increment_cube_div`, let `ε = ∑ |J| ^ 3 / 12`, the sum running over
the jumps at the jump points in `[0, 1)`.  Then `ℓ⁻¹ ∫₀¹ (u (x + ℓ) - u x) ^ 3 dx → -12 ε` as
`ℓ → 0⁺`. -/
theorem hopfLax_tendsto_integral_increment_cube_div_eq {t ε : ℝ} (ht : 0 < t) {y : ℝ → ℝ}
    (hmono : Monotone y) (hy : ∀ x, y (x + 1) = y x + 1)
    (hε : ε = (∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump (hopfLaxVelocity t y) x ≠ 0},
      |jump (hopfLaxVelocity t y) x| ^ 3) / 12) :
    Tendsto (fun ℓ => (∫ x in (0 : ℝ)..1,
        (hopfLaxVelocity t y (x + ℓ) - hopfLaxVelocity t y x) ^ 3) / ℓ) (𝓝[>] 0)
      (𝓝 (-12 * ε)) := by
  have h := (hopfLax_tendsto_integral_increment_cube_div ht hmono hy).2
  rwa [show -12 * ε = -∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump (hopfLaxVelocity t y) x ≠ 0},
      |jump (hopfLaxVelocity t y) x| ^ 3 by rw [hε]; ring]

/-- **Periodic Hopf–Lax selections.**  For a Hopf–Lax selection `y` at a time `t > 0` which
commutes with the unit translation, the jumps of the velocity `u` are downward, their cubes are
summable over the jump points in `[0, 1)`, and `ℓ⁻¹ ∫₀¹ (u (x + ℓ) - u x) ^ 3 dx → -∑ |J| ^ 3`
as `ℓ → 0⁺`. -/
theorem IsHopfLaxSelection.tendsto_integral_increment_cube_div {ψ : ℝ → ℝ} {t : ℝ}
    {y : ℝ → ℝ} (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) (hy : ∀ x, y (x + 1) = y x + 1) :
    (∀ x, jump (hopfLaxVelocity t y) x ≤ 0) ∧
    Summable (fun x : {x : ℝ // x ∈ Ico 0 1 ∧ jump (hopfLaxVelocity t y) x ≠ 0} =>
      |jump (hopfLaxVelocity t y) x| ^ 3) ∧
    Tendsto (fun ℓ => (∫ x in (0 : ℝ)..1,
        (hopfLaxVelocity t y (x + ℓ) - hopfLaxVelocity t y x) ^ 3) / ℓ) (𝓝[>] 0)
      (𝓝 (-∑' x : {x : ℝ // x ∈ Ico 0 1 ∧ jump (hopfLaxVelocity t y) x ≠ 0},
        |jump (hopfLaxVelocity t y) x| ^ 3)) :=
  ⟨jump_hopfLaxVelocity_nonpos ht (h.monotone ht),
    hopfLax_tendsto_integral_increment_cube_div ht (h.monotone ht) hy⟩

/-! ### The energy loss of a shock -/

/-- **Energy loss at a shock.**  Let `uₗ` and `uᵣ` be the velocities on the left and on the right
of a shock (`u₋` and `u₊`), and let `s = (uₗ + uᵣ) / 2` be its Rankine–Hugoniot speed.  The rate
`s [u² / 2] - [u³ / 3]` at which the shock removes the energy `∫ u² / 2`, where
`[f] = f (uᵣ) - f (uₗ)`, equals `(uₗ - uᵣ) ^ 3 / 12`. -/
theorem shock_energy_loss_rate {uₗ uᵣ s : ℝ} (hs : s = (uₗ + uᵣ) / 2) :
    s * (uᵣ ^ 2 / 2 - uₗ ^ 2 / 2) - (uᵣ ^ 3 / 3 - uₗ ^ 3 / 3) = (uₗ - uᵣ) ^ 3 / 12 := by
  subst hs
  ring

/-- **Energy loss at a shock in terms of its jump.**  For a downward jump `J = uᵣ - uₗ ≤ 0` the
rate of energy loss of the shock is `|J| ^ 3 / 12`. -/
theorem shock_energy_loss_rate_eq_abs {uₗ uᵣ s : ℝ} (hs : s = (uₗ + uᵣ) / 2) (h : uᵣ ≤ uₗ) :
    s * (uᵣ ^ 2 / 2 - uₗ ^ 2 / 2) - (uᵣ ^ 3 / 3 - uₗ ^ 3 / 3) = |uᵣ - uₗ| ^ 3 / 12 := by
  rw [shock_energy_loss_rate hs, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]

end Intermittency
