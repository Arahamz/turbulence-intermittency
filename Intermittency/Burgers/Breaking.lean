/-
Intermittency/Burgers/Breaking.lean

Further results at the breaking time: a shock under degenerate compression, continuity in time of
the structure functions, the exact Hölder exponent 1/3 and the measure of steep negative gradients.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.ShockFormation
public import Intermittency.Burgers.CubeRoot
public import Intermittency.Moments

/-!
# Burgers turbulence: further results at the breaking time

Let `m > 0` be the maximum compression of the initial velocity `u₀ = ψ'`, so that `1 / m` is the
classical breaking time.  This file collects four results about the velocity at (and near) that
time.

**Degenerate compression.**

* `burgers_shock_of_degenerate_compression`: if `u₀ s' - u₀ s ≥ -m (s' - s)` for `s ≤ s'` and
  `u₀` has the slope `-m` on a whole interval `[a, b]`, `a < b`, then the characteristic map
  `s ↦ s + u₀ s / m` is constant on `[a, b]`: all characteristics from the interval meet at the
  point `x₀ = a + u₀ a / m` at time `1 / m`.  Every Hopf–Lax velocity at that time has a shock at
  `x₀` whose drop is at least `m (b - a)`.

**Continuity in time where the minimiser is unique.**

* `tendsto_hopfLaxSelection_time_of_unique`, `tendsto_hopfLaxVelocity_time_of_unique`,
  `tendsto_structureFunction_time_of_unique`, and their conjunction
  `burgers_continuous_in_time_of_unique`: let `ψ` be bounded and continuous and suppose that at
  the time `t₀ > 0` the Hopf–Lax minimiser is unique for every `x`.  Then for any choice of
  Hopf–Lax selections `Y t` at the times `t > 0`, the minimisers `Y t x`, the velocities and the
  structure functions `S_p(ℓ, t)` (`p ≥ 0`, any `ℓ`) converge to their values at `t₀` as
  `t → t₀`;
* `tendsto_log_structureFunction_div_log_time`: hence the local slope `log S_p(ℓ, t) / log ℓ`
  is continuous at `t₀` whenever `S_p(ℓ, t₀) > 0`.

**The velocity at the breaking time** (for a `CubeRootProfile` with at least one singular point).

* `CubeRootProfile.exists_holder_one_third`: the profile is Hölder continuous with exponent
  `1/3` on the whole line;
* `CubeRootProfile.not_holder_of_one_third_lt`: it is not Hölder continuous with any exponent
  `α > 1/3`, so the exponent `1/3` is exact (`CubeRootProfile.holder_exponent_one_third`);
  `CubeRootProfile.not_eventually_holder_at_singular` gives the same conclusion at each singular
  point separately;
* `CubeRootProfile.tendsto_volume_steep_gradient`: the set of the unit cell on which the
  gradient is below `-g` has a length asymptotic to `2 ∑ᵢ (aᵢ / (3 g))^(3/2)` as `g → ∞`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### A shock at the breaking time under degenerate compression -/

/-- At the breaking time `1 / m`, the characteristic map `s ↦ s + u₀ s / m` is nondecreasing when
`u₀ s' - u₀ s ≥ -m (s' - s)` for `s ≤ s'`. -/
theorem monotone_characteristic_of_compression {u₀ : ℝ → ℝ} {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ s s', s ≤ s' → -(m * (s' - s)) ≤ u₀ s' - u₀ s) :
    Monotone fun s => s + u₀ s / m := by
  intro s s' hss
  have h1 := hm s s' hss
  have h2 : -(s' - s) ≤ (u₀ s' - u₀ s) / m := by
    rw [le_div_iff₀ hm0]
    linarith
  show s + u₀ s / m ≤ s' + u₀ s' / m
  rw [sub_div] at h2
  linarith

/-- For a differentiable potential with derivative `u₀`, a Hopf–Lax minimiser at the time `1 / m`
lies on the characteristic through `x`: `y x + u₀ (y x) / m = x`. -/
theorem IsHopfLaxSelection.characteristic_eq_at_breaking {ψ u₀ : ℝ → ℝ} {m : ℝ} {y : ℝ → ℝ}
    (hsel : IsHopfLaxSelection ψ (1 / m) y) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z) (hm0 : 0 < m)
    (x : ℝ) : y x + u₀ (y x) / m = x := by
  have h := hsel.velocity_eq_initial hψ x
  rw [hopfLaxVelocity] at h
  rw [← h, div_div, one_div_mul_cancel hm0.ne', div_one]
  ring

/-- **A shock at the breaking time under degenerate compression.**  Let the initial potential `ψ`
be differentiable with derivative `u₀`, let `m > 0` with `u₀ s' - u₀ s ≥ -m (s' - s)` for
`s ≤ s'`, and suppose that the maximum compression is attained on a whole interval:
`u₀ s = u₀ a - m (s - a)` for `s ∈ [a, b]`, where `a < b`.  Then at the breaking time `1 / m`:

* the characteristic map `s ↦ s + u₀ s / m` is constant on `[a, b]`, so all characteristics from
  the interval meet at the point `x₀ = a + u₀ a / m`;
* for every Hopf–Lax selection `y` at time `1 / m`, the velocity drops by at least `m (b - a)`
  across `x₀`: for every `J < m (b - a)` there is `r > 0` with
  `HasShock (hopfLaxVelocity (1 / m) y) x₀ J r`. -/
theorem burgers_shock_of_degenerate_compression {ψ u₀ : ℝ → ℝ} {m a b : ℝ} {y : ℝ → ℝ}
    (hψ : ∀ z, HasDerivAt ψ (u₀ z) z) (hm0 : 0 < m)
    (hm : ∀ s s', s ≤ s' → -(m * (s' - s)) ≤ u₀ s' - u₀ s) (hab : a < b)
    (hlin : ∀ s ∈ Icc a b, u₀ s = u₀ a - m * (s - a))
    (hsel : IsHopfLaxSelection ψ (1 / m) y) :
    (∀ s ∈ Icc a b, s + u₀ s / m = a + u₀ a / m) ∧
      ∀ J, J < m * (b - a) →
        ∃ r, 0 < r ∧ HasShock (hopfLaxVelocity (1 / m) y) (a + u₀ a / m) J r := by
  have hconst : ∀ s ∈ Icc a b, s + u₀ s / m = a + u₀ a / m := by
    intro s hs
    rw [hlin s hs, sub_div, mul_div_cancel_left₀ _ hm0.ne']
    ring
  refine ⟨hconst, fun J hJ => ?_⟩
  have hmono := monotone_characteristic_of_compression hm0 hm
  have hchar := hsel.characteristic_eq_at_breaking hψ hm0
  -- points to the left of `x₀` come from the left of `a`, points to the right from the right of `b`
  have hleft : ∀ x, x < a + u₀ a / m → y x < a := by
    intro x hx
    by_contra hcon
    have h1 : a + u₀ a / m ≤ y x + u₀ (y x) / m := hmono (not_lt.mp hcon)
    linarith [hchar x]
  have hright : ∀ x, a + u₀ a / m < x → b < y x := by
    intro x hx
    by_contra hcon
    have h1 : y x + u₀ (y x) / m ≤ b + u₀ b / m := hmono (not_lt.mp hcon)
    have h2 := hconst b ⟨hab.le, le_rfl⟩
    linarith [hchar x]
  have hvel : ∀ z, hopfLaxVelocity (1 / m) y z = (z - y z) * m := fun z => by
    rw [hopfLaxVelocity, div_div_eq_mul_div, div_one]
  refine ⟨(m * (b - a) - J) / (2 * m), div_pos (by linarith) (by positivity), ?_⟩
  intro a' b' ha1 ha2 hb1 hb2
  have h1 := hleft a' ha2
  have h2 := hright b' hb1
  have h3 : 2 * m * ((m * (b - a) - J) / (2 * m)) = m * (b - a) - J := by
    field_simp
  have h4 : (b' - a' - (y b' - y a')) * m < (2 * ((m * (b - a) - J) / (2 * m)) - (b - a)) * m :=
    mul_lt_mul_of_pos_right (by linarith) hm0
  rw [hvel, hvel]
  nlinarith

/-! ### Continuity in time where the minimiser is unique -/

/-- **Convergence of the minimisers.**  Let `ψ` be bounded and continuous, let `t₀ > 0`, and
suppose that for every `x` the Hopf–Lax functional `w ↦ ψ w + (x - w)² / (2 t₀)` has the unique
minimiser `y₀ x`.  If `Y t` is a Hopf–Lax selection at every time `t > 0`, then `Y t x → y₀ x` as
`t → t₀`, for every `x`. -/
theorem tendsto_hopfLaxSelection_time_of_unique {ψ : ℝ → ℝ} (hψc : Continuous ψ) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) {t₀ : ℝ} (ht₀ : 0 < t₀) {y₀ : ℝ → ℝ}
    (huniq : ∀ x z, (∀ w, ψ z + (x - z) ^ 2 / (2 * t₀) ≤ ψ w + (x - w) ^ 2 / (2 * t₀)) →
      z = y₀ x)
    {Y : ℝ → ℝ → ℝ} (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) (x : ℝ) :
    Tendsto (fun t => Y t x) (𝓝 t₀) (𝓝 (y₀ x)) := by
  have hB : 0 ≤ B := (abs_nonneg (ψ x)).trans (hψ x)
  have hpos : ∀ᶠ t in 𝓝 t₀, 0 < t := lt_mem_nhds ht₀
  have hlt : ∀ᶠ t in 𝓝 t₀, t < 2 * t₀ := gt_mem_nhds (by linarith)
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (s := Icc (x - Real.sqrt (8 * B * t₀)) (x + Real.sqrt (8 * B * t₀))) ?_ ?_
  · -- the energy estimate confines the minimisers to a compact interval
    filter_upwards [hpos, hlt] with t ht1 ht2
    have h1 := (hY t ht1).sq_le ht1 hψ x
    have h2 : (x - Y t x) ^ 2 ≤ 8 * B * t₀ := by nlinarith
    have h3 := abs_le.mp (Real.abs_le_sqrt h2)
    exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
  · -- every cluster point minimises the functional at `t₀`
    intro z _ hz
    refine huniq x z fun w => ?_
    by_contra hcon
    push Not at hcon
    set d := ψ z + (x - z) ^ 2 / (2 * t₀) - (ψ w + (x - w) ^ 2 / (2 * t₀)) with hd
    have hd0 : 0 < d := by rw [hd]; linarith
    have hGc : ContinuousAt (fun q : ℝ × ℝ => ψ q.2 + (x - q.2) ^ 2 / (2 * q.1)) (t₀, z) := by
      refine (hψc.continuousAt.comp continuousAt_snd).add ?_
      refine ((continuousAt_const.sub continuousAt_snd).pow 2).div
        (continuousAt_const.mul continuousAt_fst) ?_
      exact mul_ne_zero two_ne_zero ht₀.ne'
    have hGw : ContinuousAt (fun t : ℝ => ψ w + (x - w) ^ 2 / (2 * t)) t₀ :=
      continuousAt_const.add (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero two_ne_zero ht₀.ne'))
    have e1 : ∀ᶠ q in 𝓝 (t₀, z),
        ψ z + (x - z) ^ 2 / (2 * t₀) - d / 2 < ψ q.2 + (x - q.2) ^ 2 / (2 * q.1) :=
      hGc.eventually (lt_mem_nhds (by linarith))
    have e2 : ∀ᶠ t in 𝓝 t₀, ψ w + (x - w) ^ 2 / (2 * t) < ψ w + (x - w) ^ 2 / (2 * t₀) + d / 2 :=
      hGw.eventually (gt_mem_nhds (by linarith))
    rw [nhds_prod_eq] at e1
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp e1
    have hfreq : ∃ᶠ t in 𝓝 t₀, Q (Y t x) := hz.frequently hQ
    obtain ⟨t, htQ, htP, ht0, htw⟩ := (hfreq.and_eventually (hP.and (hpos.and e2))).exists
    have h1 := hPQ htP htQ
    have h2 := hY t ht0 x w
    simp only at h1
    linarith

/-- **Convergence of the velocities** under the hypotheses of
`tendsto_hopfLaxSelection_time_of_unique`: `u (x, t) → u (x, t₀)` as `t → t₀`, for every `x`. -/
theorem tendsto_hopfLaxVelocity_time_of_unique {ψ : ℝ → ℝ} (hψc : Continuous ψ) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) {t₀ : ℝ} (ht₀ : 0 < t₀) {y₀ : ℝ → ℝ}
    (huniq : ∀ x z, (∀ w, ψ z + (x - z) ^ 2 / (2 * t₀) ≤ ψ w + (x - w) ^ 2 / (2 * t₀)) →
      z = y₀ x)
    {Y : ℝ → ℝ → ℝ} (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) (x : ℝ) :
    Tendsto (fun t => hopfLaxVelocity t (Y t) x) (𝓝 t₀) (𝓝 (hopfLaxVelocity t₀ y₀ x)) := by
  have h := tendsto_hopfLaxSelection_time_of_unique hψc hψ ht₀ huniq hY x
  simp only [hopfLaxVelocity]
  exact (tendsto_const_nhds.sub h).div tendsto_id ht₀.ne'

/-- **Convergence of the structure functions** under the hypotheses of
`tendsto_hopfLaxSelection_time_of_unique`: for every order `p ≥ 0` and every separation `ℓ`,
`S_p(ℓ, t) → S_p(ℓ, t₀)` as `t → t₀` (dominated convergence with the bound `|u| ≤ √(4 B / t)`). -/
theorem tendsto_structureFunction_time_of_unique {ψ : ℝ → ℝ} (hψc : Continuous ψ) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) {t₀ : ℝ} (ht₀ : 0 < t₀) {y₀ : ℝ → ℝ}
    (huniq : ∀ x z, (∀ w, ψ z + (x - z) ^ 2 / (2 * t₀) ≤ ψ w + (x - w) ^ 2 / (2 * t₀)) →
      z = y₀ x)
    {Y : ℝ → ℝ → ℝ} (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) {p : ℝ} (hp : 0 ≤ p)
    (ℓ : ℝ) :
    Tendsto (fun t => structureFunction unitMeasure (increment (hopfLaxVelocity t (Y t))) p ℓ)
      (𝓝 t₀) (𝓝 (structureFunction unitMeasure (increment (hopfLaxVelocity t₀ y₀)) p ℓ)) := by
  have hB : 0 ≤ B := (abs_nonneg (ψ 0)).trans (hψ 0)
  simp only [structureFunction, absMoment, increment]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => (2 * Real.sqrt (4 * B / (t₀ / 2))) ^ p) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [lt_mem_nhds ht₀] with t ht
    have hmeas := (hY t ht).measurable ht
    exact (((hmeas.comp (measurable_add_const ℓ)).sub hmeas).abs.pow_const p).aestronglyMeasurable
  · filter_upwards [lt_mem_nhds (half_lt_self ht₀)] with t ht
    have ht' : 0 < t := lt_trans (half_pos ht₀) ht
    refine ae_of_all _ fun z => ?_
    have h1 := (hY t ht').abs_le ht' hψ (z + ℓ)
    have h2 := (hY t ht').abs_le ht' hψ z
    have h3 : Real.sqrt (4 * B / t) ≤ Real.sqrt (4 * B / (t₀ / 2)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (half_pos ht₀) ht.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp
    calc |hopfLaxVelocity t (Y t) (z + ℓ) - hopfLaxVelocity t (Y t) z|
        ≤ |hopfLaxVelocity t (Y t) (z + ℓ)| + |hopfLaxVelocity t (Y t) z| := abs_sub _ _
      _ ≤ 2 * Real.sqrt (4 * B / (t₀ / 2)) := by linarith
  · refine ae_of_all _ fun z => ?_
    have h1 := tendsto_hopfLaxVelocity_time_of_unique hψc hψ ht₀ huniq hY (z + ℓ)
    have h2 := tendsto_hopfLaxVelocity_time_of_unique hψc hψ ht₀ huniq hY z
    exact ((h1.sub h2).abs).rpow_const (Or.inr hp)

/-- **Continuity in time where the minimiser is unique.**  Let `ψ` be bounded and continuous, let
`t₀ > 0`, and suppose that for every `x` the Hopf–Lax functional at time `t₀` has the unique
minimiser `y₀ x`.  Let `Y t` be a Hopf–Lax selection at every time `t > 0`.  Then, as `t → t₀`:

* the minimisers converge, `Y t x → y₀ x`, for every `x`;
* the velocities converge, `u (x, t) → u (x, t₀)`, for every `x`;
* the structure functions converge, `S_p(ℓ, t) → S_p(ℓ, t₀)`, for every order `p ≥ 0` and every
  separation `ℓ`.

The uniqueness of the minimiser is a hypothesis here.  It holds at the breaking time of a smooth
potential whose points of maximum compression are nondegenerate; there the structure functions are
therefore continuous in time at each fixed separation, although their scaling exponents are not. -/
theorem burgers_continuous_in_time_of_unique {ψ : ℝ → ℝ} (hψc : Continuous ψ) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) {t₀ : ℝ} (ht₀ : 0 < t₀) {y₀ : ℝ → ℝ}
    (huniq : ∀ x z, (∀ w, ψ z + (x - z) ^ 2 / (2 * t₀) ≤ ψ w + (x - w) ^ 2 / (2 * t₀)) →
      z = y₀ x)
    {Y : ℝ → ℝ → ℝ} (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) :
    (∀ x, Tendsto (fun t => Y t x) (𝓝 t₀) (𝓝 (y₀ x))) ∧
      (∀ x, Tendsto (fun t => hopfLaxVelocity t (Y t) x) (𝓝 t₀)
        (𝓝 (hopfLaxVelocity t₀ y₀ x))) ∧
      ∀ p ℓ : ℝ, 0 ≤ p →
        Tendsto (fun t => structureFunction unitMeasure (increment (hopfLaxVelocity t (Y t))) p ℓ)
          (𝓝 t₀) (𝓝 (structureFunction unitMeasure (increment (hopfLaxVelocity t₀ y₀)) p ℓ)) :=
  ⟨tendsto_hopfLaxSelection_time_of_unique hψc hψ ht₀ huniq hY,
    tendsto_hopfLaxVelocity_time_of_unique hψc hψ ht₀ huniq hY,
    fun _ ℓ hp => tendsto_structureFunction_time_of_unique hψc hψ ht₀ huniq hY hp ℓ⟩

/-- **The local slope is continuous in time.**  Under the hypotheses of
`burgers_continuous_in_time_of_unique`, if `S_p(ℓ, t₀) > 0` for a given order `p ≥ 0` and
separation `ℓ`, then `log S_p(ℓ, t) / log ℓ → log S_p(ℓ, t₀) / log ℓ` as `t → t₀`. -/
theorem tendsto_log_structureFunction_div_log_time {ψ : ℝ → ℝ} (hψc : Continuous ψ) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) {t₀ : ℝ} (ht₀ : 0 < t₀) {y₀ : ℝ → ℝ}
    (huniq : ∀ x z, (∀ w, ψ z + (x - z) ^ 2 / (2 * t₀) ≤ ψ w + (x - w) ^ 2 / (2 * t₀)) →
      z = y₀ x)
    {Y : ℝ → ℝ → ℝ} (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) {p : ℝ} (hp : 0 ≤ p)
    {ℓ : ℝ} (hpos : 0 < structureFunction unitMeasure (increment (hopfLaxVelocity t₀ y₀)) p ℓ) :
    Tendsto (fun t => Real.log
        (structureFunction unitMeasure (increment (hopfLaxVelocity t (Y t))) p ℓ) / Real.log ℓ)
      (𝓝 t₀) (𝓝 (Real.log
        (structureFunction unitMeasure (increment (hopfLaxVelocity t₀ y₀)) p ℓ) / Real.log ℓ)) :=
  ((tendsto_structureFunction_time_of_unique hψc hψ ht₀ huniq hY hp ℓ).log hpos.ne').div_const _

/-! ### Hölder regularity at the breaking time -/

namespace CubeRootProfile

variable {N : ℕ} {u : ℝ → ℝ} {x a : Fin N → ℝ}

/-- **Hölder continuity with exponent `1/3`.**  A cube-root profile is Hölder continuous with
exponent `1/3` on the whole line. -/
theorem exists_holder_one_third (hu : CubeRootProfile u x a) :
    ∃ K, ∀ y y', |u y - u y'| ≤ K * |y - y'| ^ (1 / 3 : ℝ) := by
  obtain ⟨δ, C, hδ, hC, -, -, hhol, hfar⟩ := hu.bounds
  have hsub : ∀ (y : ℝ) (k : ℤ), u (y - k) = u y := fun y k => by
    have h := hu.periodic.sub_int_mul_eq (x := y) k
    rwa [mul_one] at h
  obtain ⟨M, hM⟩ := exists_abs_le_of_periodic hu.continuous hu.periodic
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hδ13 : 0 < δ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hδ23 : 0 ≤ δ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hδ.le _
  have hK1 : 0 ≤ C * δ ^ (2 / 3 : ℝ) := mul_nonneg hC hδ23
  have hK2 : 0 ≤ 2 * M / δ ^ (1 / 3 : ℝ) := by positivity
  refine ⟨6 * C + C * δ ^ (2 / 3 : ℝ) + 2 * M / δ ^ (1 / 3 : ℝ), fun y y' => ?_⟩
  have hd0 : 0 ≤ |y - y'| ^ (1 / 3 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  rcases le_or_gt |y - y'| δ with hyy | hyy
  · by_cases hnear : ∃ z ∈ uIcc y y', ∃ i, ∃ k : ℤ, |z - (x i + k)| < δ / 2
    · -- near a singular point: the local Hölder bound, moved by an integer translation
      obtain ⟨z, hz, i, k, hzk⟩ := hnear
      have h1 : |z - y| ≤ |y' - y| := abs_sub_left_of_mem_uIcc hz
      have h2 : |y' - z| ≤ |y' - y| := abs_sub_right_of_mem_uIcc hz
      have hyy' : |y' - y| = |y - y'| := abs_sub_comm _ _
      have hy1 : |(y - k) - x i| ≤ 2 * δ := by
        have e : (y - k) - x i = -(z - y) + (z - (x i + k)) := by ring
        rw [e]
        calc |-(z - y) + (z - (x i + k))| ≤ |-(z - y)| + |z - (x i + k)| := abs_add_le _ _
          _ ≤ 2 * δ := by rw [abs_neg]; linarith
      have hy2 : |(y' - k) - x i| ≤ 2 * δ := by
        have e : (y' - k) - x i = (y' - z) + (z - (x i + k)) := by ring
        rw [e]
        calc |(y' - z) + (z - (x i + k))| ≤ |y' - z| + |z - (x i + k)| := abs_add_le _ _
          _ ≤ 2 * δ := by linarith
      have h3 := hhol i (y - k) (y' - k) hy1 hy2
      rw [hsub, hsub, show y - k - (y' - k) = y - y' by ring] at h3
      calc |u y - u y'| ≤ 6 * C * |y - y'| ^ (1 / 3 : ℝ) := h3
        _ ≤ (6 * C + C * δ ^ (2 / 3 : ℝ) + 2 * M / δ ^ (1 / 3 : ℝ)) * |y - y'| ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hd0
    · -- away from the singular points: the bound on the derivative
      push Not at hnear
      have hbd : ∀ z ∈ uIoc y' y, ‖deriv u z‖ ≤ C := by
        intro z hz
        rw [Real.norm_eq_abs]
        refine hfar z fun i k => hnear z ?_ i k
        rw [uIcc_comm]
        exact uIoc_subset_uIcc hz
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [hu.integral_deriv, Real.norm_eq_abs] at h1
      have h2 : |y - y'| = |y - y'| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add' (abs_nonneg _) (by norm_num)]
        norm_num
      have h3 : |y - y'| ^ (2 / 3 : ℝ) ≤ δ ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) hyy (by norm_num)
      calc |u y - u y'| ≤ C * |y - y'| := h1
        _ = C * |y - y'| ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ) := by rw [mul_assoc, ← h2]
        _ ≤ C * δ ^ (2 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC) hd0
        _ ≤ (6 * C + C * δ ^ (2 / 3 : ℝ) + 2 * M / δ ^ (1 / 3 : ℝ)) * |y - y'| ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hd0
  · -- distant points: the bound on the profile
    have h1 : |u y - u y'| ≤ 2 * M := by
      have := abs_sub (u y) (u y')
      linarith [hM y, hM y']
    have h2 : δ ^ (1 / 3 : ℝ) ≤ |y - y'| ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hδ.le hyy.le (by norm_num)
    have h3 : 2 * M = 2 * M / δ ^ (1 / 3 : ℝ) * δ ^ (1 / 3 : ℝ) := by
      field_simp
    calc |u y - u y'| ≤ 2 * M := h1
      _ = 2 * M / δ ^ (1 / 3 : ℝ) * δ ^ (1 / 3 : ℝ) := h3
      _ ≤ 2 * M / δ ^ (1 / 3 : ℝ) * |y - y'| ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left h2 hK2
      _ ≤ (6 * C + C * δ ^ (2 / 3 : ℝ) + 2 * M / δ ^ (1 / 3 : ℝ)) * |y - y'| ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hd0

/-- **No Hölder bound with exponent `α > 1/3` at a singular point.**  For every singular point
`x i` and every `α > 1/3`, there is no constant `K` with `|u (x i + r) - u (x i)| ≤ K r^α` for all
small `r > 0`. -/
theorem not_eventually_holder_at_singular (hu : CubeRootProfile u x a) (i : Fin N) {α : ℝ}
    (hα : 1 / 3 < α) :
    ¬ ∃ K, ∀ᶠ r in 𝓝[>] (0 : ℝ), |u (x i + r) - u (x i)| ≤ K * r ^ α := by
  rintro ⟨K, hK⟩
  have hai := hu.a_pos i
  have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun r hr => mem_compl_singleton_iff.mpr (mem_Ioi.mp hr).ne'
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 / 2 < (u (x i + r) - u (x i)) / (-a i * cbrt r) :=
    ((hu.tendsto_increment i).mono_left (nhdsWithin_mono _ hsub)).eventually
      (lt_mem_nhds (by norm_num))
  have h3 : Tendsto (fun r : ℝ => K * r ^ (α - 1 / 3)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (α - 1 / 3)
      (Or.inr (by linarith))).tendsto).const_mul K
    rw [Real.zero_rpow (by linarith), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), K * r ^ (α - 1 / 3) < a i / 2 :=
    h3.eventually (gt_mem_nhds (by linarith))
  have h5 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := (h2.and (h4.and (h5.and hK))).exists
  have hc : cbrt r = r ^ (1 / 3 : ℝ) := by rw [cbrt, ite_eq_left hr3.le]
  rw [hc] at hr1
  have hr13 : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr3 _
  have hden : -a i * r ^ (1 / 3 : ℝ) < 0 := by
    have := mul_pos hai hr13
    linarith [neg_mul (a i) (r ^ (1 / 3 : ℝ))]
  rw [lt_div_iff_of_neg hden] at hr1
  have h6 : a i / 2 * r ^ (1 / 3 : ℝ) ≤ K * r ^ α := by
    have := neg_abs_le (u (x i + r) - u (x i))
    nlinarith
  have h7 : r ^ α = r ^ (α - 1 / 3) * r ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hr3]
    ring_nf
  rw [h7] at h6
  nlinarith

/-- **The Hölder exponent `1/3` cannot be improved.**  If the profile has at least one singular
point, it is not Hölder continuous with any exponent `α > 1/3`. -/
theorem not_holder_of_one_third_lt (hu : CubeRootProfile u x a) (hN : 0 < N) {α : ℝ}
    (hα : 1 / 3 < α) :
    ¬ ∃ K, ∀ y y', |u y - u y'| ≤ K * |y - y'| ^ α := by
  rintro ⟨K, hK⟩
  refine hu.not_eventually_holder_at_singular ⟨0, hN⟩ hα ⟨K, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have h := hK (x ⟨0, hN⟩ + r) (x ⟨0, hN⟩)
  rwa [show x ⟨0, hN⟩ + r - x ⟨0, hN⟩ = r by ring, abs_of_pos hr] at h

/-- **The Hölder exponent at the breaking time is exactly `1/3`.**  A cube-root profile with at
least one singular point is Hölder continuous with exponent `1/3`, and with no exponent
`α > 1/3`. -/
theorem holder_exponent_one_third (hu : CubeRootProfile u x a) (hN : 0 < N) :
    (∃ K, ∀ y y', |u y - u y'| ≤ K * |y - y'| ^ (1 / 3 : ℝ)) ∧
      ∀ α : ℝ, 1 / 3 < α → ¬ ∃ K, ∀ y y', |u y - u y'| ≤ K * |y - y'| ^ α :=
  ⟨hu.exists_holder_one_third, fun _ hα => hu.not_holder_of_one_third_lt hN hα⟩

end CubeRootProfile

/-! ### The length of the set of steep negative gradients -/

/-- For a `1`-periodic measurable set `A`, the length of `A` in a window of length one does not
depend on the position of the window. -/
theorem volume_inter_Ico_eq_of_periodic_set {A : Set ℝ} (hA : MeasurableSet A)
    (hper : ∀ y, y + 1 ∈ A ↔ y ∈ A) (c : ℝ) :
    volume (A ∩ Ico 0 1) = volume (A ∩ Ico c (c + 1)) := by
  have hP : Function.Periodic (fun y => y ∈ A) 1 := fun y => propext (hper y)
  have hinv : ∀ g : AddSubgroup.zmultiples (1 : ℝ), (fun y => g +ᵥ y) ⁻¹' A = A := by
    rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hg
    ext y
    have h := hP.int_mul n y
    simp only [mul_one] at h
    show n • (1 : ℝ) + y ∈ A ↔ y ∈ A
    rw [zsmul_one, add_comm]
    exact Iff.of_eq h
  have h1 := (isAddFundamentalDomain_Ioc (one_pos : (0 : ℝ) < 1) 0).measure_set_eq
    (isAddFundamentalDomain_Ioc (one_pos : (0 : ℝ) < 1) c) hA hinv
  rw [zero_add] at h1
  rw [measure_congr (ae_eq_set_inter .rfl Ico_ae_eq_Ioc), h1,
    measure_congr (ae_eq_set_inter .rfl Ico_ae_eq_Ioc)]

namespace CubeRootProfile

variable {N : ℕ} {u : ℝ → ℝ} {x a : Fin N → ℝ}

/-- **Moving the window.**  For `g > C` (the bound on `|u'|` away from the singular points), the
length of `{y ∈ [0, 1) | u' y < -g}` is the sum over the singular points `x i` of the lengths of
`{r ∈ (-δ/2, δ/2) | u' (x i + r) < -g}`. -/
theorem volume_steep_eq_sum (hu : CubeRootProfile u x a) (hN : 0 < N) {δ C : ℝ}
    (hδ : 0 < δ) (hsep : ∀ i j (k : ℤ), (i ≠ j ∨ k ≠ 0) → 4 * δ < |x i + k - x j|)
    (hfar : ∀ y, (∀ i (k : ℤ), δ / 2 ≤ |y - (x i + k)|) → |deriv u y| ≤ C) {g : ℝ}
    (hg : C < g) :
    volume {y ∈ Ico (0 : ℝ) 1 | deriv u y < -g} =
      ∑ i, volume {r | r ∈ Ioo (-(δ / 2)) (δ / 2) ∧ deriv u (x i + r) < -g} := by
  have hper : Function.Periodic (deriv u) 1 := fun y => by
    have h : (fun z => u (z + 1)) = u := funext hu.periodic
    have h2 := deriv_comp_add_const u 1 y
    rw [h] at h2
    exact h2.symm
  -- a window `[c, c + 1)` whose ends are far from every singular point
  set c := x ⟨0, hN⟩ + 2 * δ with hc
  have hfarc : ∀ j (k : ℤ), 2 * δ ≤ |x j + k - c| := by
    intro j k
    by_cases hjk : j = ⟨0, hN⟩ ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hjk
      rw [hc, Int.cast_zero, add_zero, show x ⟨0, hN⟩ - (x ⟨0, hN⟩ + 2 * δ) = -(2 * δ) by ring,
        abs_neg, abs_of_pos (by linarith)]
    · have h1 : (⟨0, hN⟩ : Fin N) ≠ j ∨ (-k : ℤ) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hjk ⟨hcon.1.symm, by omega⟩
      have h2 := hsep ⟨0, hN⟩ j (-k) h1
      push_cast at h2
      have h3 : x j + k - c = -(x ⟨0, hN⟩ + -(k : ℝ) - x j) - 2 * δ := by rw [hc]; ring
      have h4 := abs_sub_abs_le_abs_sub (-(x ⟨0, hN⟩ + -(k : ℝ) - x j)) (2 * δ)
      rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 2 * δ)] at h4
      rw [h3]
      linarith
  -- the representative of each singular point in the window
  obtain ⟨k, hk⟩ : ∃ k : Fin N → ℤ, ∀ j, c + 2 * δ ≤ x j + k j ∧ x j + k j ≤ c + 1 - 2 * δ := by
    refine ⟨fun j => ⌈c - x j⌉, fun j => ?_⟩
    have h1 : c - x j ≤ (⌈c - x j⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌈c - x j⌉ : ℝ) < c - x j + 1 := Int.ceil_lt_add_one _
    have h3 := hfarc j ⌈c - x j⌉
    have h4 := hfarc j (⌈c - x j⌉ - 1)
    push_cast at h4
    rw [abs_of_nonneg (by linarith)] at h3
    rw [abs_of_neg (by linarith)] at h4
    constructor <;> linarith
  -- the steep set in the window is the disjoint union of its parts near the representatives
  have hset : {y ∈ Ico c (c + 1) | deriv u y < -g} =
      ⋃ j ∈ (Finset.univ : Finset (Fin N)),
        {y | y ∈ Ioo (x j + k j - δ / 2) (x j + k j + δ / 2) ∧ deriv u y < -g} := by
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left]
    constructor
    · rintro ⟨hyc, hyg⟩
      have hex : ∃ j, ∃ k' : ℤ, |y - (x j + k')| < δ / 2 := by
        by_contra hcon
        push Not at hcon
        have h1 := hfar y hcon
        have h2 := neg_abs_le (deriv u y)
        linarith
      obtain ⟨j, k', hjk⟩ := hex
      refine ⟨j, ?_, hyg⟩
      rw [abs_lt] at hjk
      have hlo : c + 2 * δ ≤ x j + k' := by
        rcases le_abs'.mp (hfarc j k') with h | h
        · linarith [hyc.1]
        · linarith
      have hhi : x j + k' ≤ c + 1 - 2 * δ := by
        have h4 := hfarc j (k' - 1)
        push_cast at h4
        rcases le_abs'.mp h4 with h | h
        · linarith
        · linarith [hyc.2]
      have hkj := hk j
      have hkk : k' = k j := by
        have e1 : (k' : ℝ) < k j + 1 := by linarith
        have e2 : (k j : ℝ) < k' + 1 := by linarith
        have e1' : k' < k j + 1 := by exact_mod_cast e1
        have e2' : k j < k' + 1 := by exact_mod_cast e2
        omega
      rw [hkk] at hjk
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨j, hyj, hyg⟩
      have hkj := hk j
      exact ⟨⟨by linarith [hyj.1], by linarith [hyj.2]⟩, hyg⟩
  have hA : MeasurableSet {y | deriv u y < -g} :=
    measurableSet_lt (measurable_deriv u) measurable_const
  have hwin := volume_inter_Ico_eq_of_periodic_set hA
    (fun y => by simp only [mem_ofPred_eq, hper y]) c
  have e0 : {y ∈ Ico (0 : ℝ) 1 | deriv u y < -g} = {y | deriv u y < -g} ∩ Ico 0 1 := by
    ext y
    exact and_comm
  have e1 : {y ∈ Ico c (c + 1) | deriv u y < -g} = {y | deriv u y < -g} ∩ Ico c (c + 1) := by
    ext y
    exact and_comm
  rw [e0, hwin, ← e1, hset, measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have e2 : {r | r ∈ Ioo (-(δ / 2)) (δ / 2) ∧ deriv u (x j + r) < -g} =
        (fun r => r + (x j + k j)) ⁻¹'
          {y | y ∈ Ioo (x j + k j - δ / 2) (x j + k j + δ / 2) ∧ deriv u y < -g} := by
      ext r
      simp only [mem_preimage, mem_ofPred_eq, mem_Ioo]
      have hd : deriv u (r + (x j + k j)) = deriv u (x j + r) := by
        have h := (hper.int_mul (k j)) (x j + r)
        rw [mul_one] at h
        rw [← h]
        congr 1
        ring
      rw [hd]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨by linarith, by linarith⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [e2, measure_preimage_add_right]
  · intro j _ j' _ hjj'
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨⟨hy1, hy2⟩, -⟩ ⟨⟨hy3, hy4⟩, -⟩
    have h1 := hsep j j' (k j - k j') (Or.inl hjj')
    push_cast at h1
    have h2 : |x j + ((k j : ℝ) - k j') - x j'| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  · intro j _
    exact measurableSet_Ioo.inter (measurableSet_lt (measurable_deriv u) measurable_const)

/-- **Local bounds for the steep set near one singular point.**  For every `η ∈ (0, 1)` and all
large `g`, the length of `{r ∈ (-δ/2, δ/2) | u' (x i + r) < -g}` lies between
`(1 - η)^(3/2) · 2 (aᵢ / (3 g))^(3/2)` and `(1 + η)^(3/2) · 2 (aᵢ / (3 g))^(3/2)`. -/
theorem eventually_volume_steep_bounds (hu : CubeRootProfile u x a) {δ C : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C)
    (hderiv : ∀ i r, 0 < |r| → |r| ≤ 2 * δ → |deriv u (x i + r)| ≤ C * |r| ^ (-(2 / 3) : ℝ))
    (i : Fin N) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∀ᶠ g in atTop,
      (1 - η) ^ (3 / 2 : ℝ) * (2 * (a i / (3 * g)) ^ (3 / 2 : ℝ)) ≤
          (volume {r | r ∈ Ioo (-(δ / 2)) (δ / 2) ∧ deriv u (x i + r) < -g}).toReal ∧
        (volume {r | r ∈ Ioo (-(δ / 2)) (δ / 2) ∧ deriv u (x i + r) < -g}).toReal ≤
          (1 + η) ^ (3 / 2 : ℝ) * (2 * (a i / (3 * g)) ^ (3 / 2 : ℝ)) := by
  have hai := hu.a_pos i
  -- comparison of `s ^ (-2/3)` with `Q⁻¹` according to the position of `s` relative to `Q^(3/2)`
  have hinv_lt : ∀ Q s : ℝ, 0 < Q → 0 < s → s < Q ^ (3 / 2 : ℝ) → Q⁻¹ < s ^ (-(2 / 3) : ℝ) := by
    intro Q s hQ hs hsQ
    have h1 := Real.rpow_lt_rpow_of_neg hs hsQ (by norm_num : (-(2 / 3) : ℝ) < 0)
    rwa [← Real.rpow_mul hQ.le, show (3 / 2 : ℝ) * (-(2 / 3)) = -1 by norm_num,
      Real.rpow_neg_one] at h1
  have hle_inv : ∀ Q s : ℝ, 0 < Q → Q ^ (3 / 2 : ℝ) ≤ s → s ^ (-(2 / 3) : ℝ) ≤ Q⁻¹ := by
    intro Q s hQ hsQ
    have hpos : 0 < Q ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hQ _
    have h1 := Real.rpow_le_rpow_of_nonpos hpos hsQ (by norm_num : (-(2 / 3) : ℝ) ≤ 0)
    rwa [← Real.rpow_mul hQ.le, show (3 / 2 : ℝ) * (-(2 / 3)) = -1 by norm_num,
      Real.rpow_neg_one] at h1
  -- a radius `ρ` below which the derivative follows the law `-(a i / 3) |r|^(-2/3)` up to `η`
  have hev : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      deriv u (x i + r) / (-(a i / 3) * |r| ^ (-(2 / 3) : ℝ)) ∈ Ioo (1 - η) (1 + η) :=
    (hu.tendsto_deriv i).eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ρ, hρ, hρP⟩ : ∃ ρ > 0, ∀ r : ℝ, 0 < |r| → |r| < ρ →
      deriv u (x i + r) / (-(a i / 3) * |r| ^ (-(2 / 3) : ℝ)) ∈ Ioo (1 - η) (1 + η) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ρ, hρ, h⟩ := hev
    refine ⟨ρ, hρ, fun r hr0 hrρ => h ?_ ?_⟩
    · rwa [Real.dist_eq, sub_zero]
    · exact abs_pos.mp hr0
  set ρ' := min ρ (δ / 2) with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ (by linarith)
  have hQ : Tendsto (fun g : ℝ => ((1 - η) * (a i / (3 * g))) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun g : ℝ => (1 - η) * (a i / (3 * g))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun g : ℝ => a i / (3 * g)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
      simpa using h2.const_mul (1 - η)
    have h3 := ((Real.continuousAt_rpow_const 0 (3 / 2) (Or.inr (by norm_num))).tendsto).comp h1
    rwa [Real.zero_rpow (by norm_num)] at h3
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (C * ρ' ^ (-(2 / 3) : ℝ)),
    hQ.eventually (gt_mem_nhds hρ')] with g hg0 hgC hgQ
  have hQm : 0 < (1 - η) * (a i / (3 * g)) := by
    have : 0 < a i / (3 * g) := by positivity
    nlinarith
  have hQp : 0 < (1 + η) * (a i / (3 * g)) := by positivity
  have hag : 0 < a i / (3 * g) := by positivity
  set T := {r | r ∈ Ioo (-(δ / 2)) (δ / 2) ∧ deriv u (x i + r) < -g} with hT
  have hTfin : volume T ≠ ⊤ :=
    ((measure_mono (fun r (hr : r ∈ T) => hr.1)).trans_lt measure_Ioo_lt_top).ne
  -- the law of the derivative at small `|r|`, written without division
  have hlaw : ∀ r : ℝ, 0 < |r| → |r| < ρ →
      -((1 + η) * (a i / 3) * |r| ^ (-(2 / 3) : ℝ)) < deriv u (x i + r) ∧
        deriv u (x i + r) < -((1 - η) * (a i / 3) * |r| ^ (-(2 / 3) : ℝ)) := by
    intro r hr0 hrρ
    have hP := hρP r hr0 hrρ
    have hD : -(a i / 3) * |r| ^ (-(2 / 3) : ℝ) < 0 := by
      have h1 := Real.rpow_pos_of_pos hr0 (-(2 / 3))
      have h2 : 0 < a i / 3 * |r| ^ (-(2 / 3) : ℝ) := by positivity
      linarith [neg_mul (a i / 3) (|r| ^ (-(2 / 3) : ℝ))]
    have h1 := (lt_div_iff_of_neg hD).mp hP.1
    have h2 := (div_lt_iff_of_neg hD).mp hP.2
    constructor <;> nlinarith
  constructor
  · -- lower bound: a punctured interval of radius `((1 - η) aᵢ / (3 g))^(3/2)` is steep
    set R := ((1 - η) * (a i / (3 * g))) ^ (3 / 2 : ℝ) with hR
    have hR0 : 0 < R := Real.rpow_pos_of_pos hQm _
    have hsub : Ioo (-R) R ⊆ T ∪ {0} := by
      intro r hr
      by_cases hr0 : r = 0
      · exact Or.inr hr0
      left
      have habs : |r| < R := abs_lt.mpr hr
      have hpos : 0 < |r| := abs_pos.mpr hr0
      have hrρ' : |r| < ρ' := habs.trans hgQ
      have hrρ : |r| < ρ := lt_of_lt_of_le hrρ' (min_le_left _ _)
      have hrδ : |r| < δ / 2 := lt_of_lt_of_le hrρ' (min_le_right _ _)
      refine ⟨abs_lt.mp hrδ, ?_⟩
      have h1 := (hlaw r hpos hrρ).2
      have hinv := hinv_lt _ _ hQm hpos habs
      have hkey : (1 - η) * (a i / 3) * ((1 - η) * (a i / (3 * g)))⁻¹ = g := by
        field_simp
      have h2 : g < (1 - η) * (a i / 3) * |r| ^ (-(2 / 3) : ℝ) := by
        rw [← hkey]
        exact mul_lt_mul_of_pos_left hinv (by nlinarith)
      linarith
    have h1 : volume (Ioo (-R) R) ≤ volume T :=
      calc volume (Ioo (-R) R) ≤ volume (T ∪ {0}) := measure_mono hsub
        _ ≤ volume T + volume ({0} : Set ℝ) := measure_union_le _ _
        _ = volume T := by rw [Real.volume_singleton, add_zero]
    rw [Real.volume_Ioo] at h1
    have h2 := ENNReal.toReal_mono hTfin h1
    rw [ENNReal.toReal_ofReal (by linarith)] at h2
    have h3 : R = (1 - η) ^ (3 / 2 : ℝ) * (a i / (3 * g)) ^ (3 / 2 : ℝ) :=
      Real.mul_rpow (by linarith) hag.le
    linarith
  · -- upper bound: the steep set lies in the interval of radius `((1 + η) aᵢ / (3 g))^(3/2)`
    set R := ((1 + η) * (a i / (3 * g))) ^ (3 / 2 : ℝ) with hR
    have hR0 : 0 < R := Real.rpow_pos_of_pos hQp _
    have hsub : T ⊆ Ioo (-R) R := by
      rintro r ⟨hrI, hrg⟩
      rw [mem_Ioo, ← abs_lt]
      by_cases hr0 : r = 0
      · rw [hr0, abs_zero]
        exact hR0
      have hpos : 0 < |r| := abs_pos.mpr hr0
      have hrδ : |r| < δ / 2 := abs_lt.mpr hrI
      have hrρ' : |r| < ρ' := by
        by_contra hcon
        push Not at hcon
        have h1 := hderiv i r hpos (by linarith)
        have h2 : |r| ^ (-(2 / 3) : ℝ) ≤ ρ' ^ (-(2 / 3) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hρ' hcon (by norm_num)
        have h3 : |deriv u (x i + r)| ≤ C * ρ' ^ (-(2 / 3) : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hC)
        have h4 := neg_abs_le (deriv u (x i + r))
        linarith
      have hrρ : |r| < ρ := lt_of_lt_of_le hrρ' (min_le_left _ _)
      have h1 := (hlaw r hpos hrρ).1
      by_contra hcon
      push Not at hcon
      have hle := hle_inv _ _ hQp hcon
      have hkey : (1 + η) * (a i / 3) * ((1 + η) * (a i / (3 * g)))⁻¹ = g := by
        field_simp
      have h2 : (1 + η) * (a i / 3) * |r| ^ (-(2 / 3) : ℝ) ≤ g := by
        rw [← hkey]
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      linarith
    have h1 : volume T ≤ volume (Ioo (-R) R) := measure_mono hsub
    rw [Real.volume_Ioo] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by linarith)] at h2
    have h3 : R = (1 + η) ^ (3 / 2 : ℝ) * (a i / (3 * g)) ^ (3 / 2 : ℝ) :=
      Real.mul_rpow (by linarith) hag.le
    linarith

/-- **The length of the set of steep negative gradients at the breaking time.**  For a cube-root
profile with at least one singular point, the length of the part of the unit cell on which the
gradient is below `-g` is asymptotic to `2 ∑ᵢ (aᵢ / (3 g))^(3/2)` as `g → ∞`. -/
theorem tendsto_volume_steep_gradient (hu : CubeRootProfile u x a) (hN : 0 < N) :
    Tendsto (fun g => (volume {y ∈ Ico (0 : ℝ) 1 | deriv u y < -g}).toReal /
      (2 * ∑ i, (a i / (3 * g)) ^ (3 / 2 : ℝ))) atTop (𝓝 1) := by
  obtain ⟨δ, C, hδ, hC, hsep, hderiv, -, hfar⟩ := hu.bounds
  have hdec : ∀ g, C < g → (volume {y ∈ Ico (0 : ℝ) 1 | deriv u y < -g}).toReal =
      ∑ i, (volume {r | r ∈ Ioo (-(δ / 2)) (δ / 2) ∧ deriv u (x i + r) < -g}).toReal := by
    intro g hg
    rw [hu.volume_steep_eq_sum hN hδ hsep hfar hg, ENNReal.toReal_sum]
    intro i _
    exact ((measure_mono (fun r (hr : r ∈ {r | r ∈ Ioo (-(δ / 2)) (δ / 2) ∧
      deriv u (x i + r) < -g}) => hr.1)).trans_lt measure_Ioo_lt_top).ne
  have hD : ∀ g : ℝ, 0 < g → 0 < 2 * ∑ i, (a i / (3 * g)) ^ (3 / 2 : ℝ) := by
    intro g hg
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have h := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos
      (div_pos (hu.a_pos i) (by positivity : (0 : ℝ) < 3 * g)) (3 / 2 : ℝ)) Finset.univ_nonempty
    linarith
  have hbounds : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ g in atTop,
      (1 - η) ^ (3 / 2 : ℝ) ≤ (volume {y ∈ Ico (0 : ℝ) 1 | deriv u y < -g}).toReal /
          (2 * ∑ i, (a i / (3 * g)) ^ (3 / 2 : ℝ)) ∧
        (volume {y ∈ Ico (0 : ℝ) 1 | deriv u y < -g}).toReal /
          (2 * ∑ i, (a i / (3 * g)) ^ (3 / 2 : ℝ)) ≤ (1 + η) ^ (3 / 2 : ℝ) := by
    intro η hη0 hη1
    have hall := eventually_all.mpr
      (fun i => hu.eventually_volume_steep_bounds hδ hC hderiv i hη0 hη1)
    filter_upwards [hall, eventually_gt_atTop (max C 0)] with g hg hgC
    have hg0 : 0 < g := lt_of_le_of_lt (le_max_right _ _) hgC
    have hgC' : C < g := lt_of_le_of_lt (le_max_left _ _) hgC
    have hDg := hD g hg0
    rw [hdec g hgC']
    constructor
    · rw [le_div_iff₀ hDg]
      calc (1 - η) ^ (3 / 2 : ℝ) * (2 * ∑ i, (a i / (3 * g)) ^ (3 / 2 : ℝ))
          = ∑ i, (1 - η) ^ (3 / 2 : ℝ) * (2 * (a i / (3 * g)) ^ (3 / 2 : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ i, (volume {r | r ∈ Ioo (-(δ / 2)) (δ / 2) ∧ deriv u (x i + r) < -g}).toReal :=
            Finset.sum_le_sum fun i _ => (hg i).1
    · rw [div_le_iff₀ hDg]
      calc ∑ i, (volume {r | r ∈ Ioo (-(δ / 2)) (δ / 2) ∧ deriv u (x i + r) < -g}).toReal
          ≤ ∑ i, (1 + η) ^ (3 / 2 : ℝ) * (2 * (a i / (3 * g)) ^ (3 / 2 : ℝ)) :=
            Finset.sum_le_sum fun i _ => (hg i).2
        _ = (1 + η) ^ (3 / 2 : ℝ) * (2 * ∑ i, (a i / (3 * g)) ^ (3 / 2 : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · set η := min (1 / 2 : ℝ) ((1 - b) / 4) with hη
    have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
    have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη2 : η ≤ (1 - b) / 4 := min_le_right _ _
    have hlow : b < (1 - η) ^ (3 / 2 : ℝ) := by
      have h1 : (1 - η) ^ (2 : ℝ) ≤ (1 - η) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by norm_num)
      rw [Real.rpow_two] at h1
      nlinarith
    filter_upwards [hbounds η hη0 hη1] with g hg
    linarith [hg.1]
  · set η := min (1 / 2 : ℝ) ((b - 1) / 4) with hη
    have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
    have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hη2 : η ≤ (b - 1) / 4 := min_le_right _ _
    have hη3 : η ≤ 1 / 2 := min_le_left _ _
    have hup : (1 + η) ^ (3 / 2 : ℝ) < b := by
      have h1 : (1 + η) ^ (3 / 2 : ℝ) ≤ (1 + η) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_two] at h1
      nlinarith
    filter_upwards [hbounds η hη0 hη1] with g hg
    linarith [hg.2]

end CubeRootProfile

end Intermittency
