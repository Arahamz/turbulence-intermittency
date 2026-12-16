/-
Intermittency/Burgers/HopfLax.lean

Hopf--Lax selections for the Burgers equation: monotonicity, the one-sided bound, bounds
on the velocity, existence and periodicity.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.Oleinik

/-!
# Burgers turbulence II: the Hopf–Lax formula

For the Burgers equation `u_t + u u_x = 0` with initial potential `ψ` (so that `u₀ = ψ'` when `ψ`
is differentiable), the Hopf–Lax (Lax–Oleinik) variational formula defines, at each fixed time
`t > 0`, the velocity

`u (x, t) = (x - y (x, t)) / t`, where `y (x, t)` minimises `z ↦ ψ z + (x - z)² / (2 t)`.

For initial potentials that are primitives of bounded initial data this is the classical
representation of the entropy solution, up to the choice of a representative at the points where
the minimiser is not unique.  In this library the formula is the *definition* of the solution at
time `t`: no weak or entropy formulation of the equation is formalised.  The link with the
equation that is proved is the Hamilton–Jacobi equation for the value function, in
`Intermittency.Burgers.ShockFormation`.

From the variational formula we derive, at a positive time `t`, the estimates used in
`Intermittency.Burgers.Oleinik`:

* `IsHopfLaxSelection.monotone`: the Lagrangian map `x ↦ y x` is nondecreasing;
* `IsHopfLaxSelection.oleinik`: Oleinik's one-sided inequality `u (x + ℓ) - u x ≤ ℓ / t` for
  `ℓ ≥ 0`;
* `IsHopfLaxSelection.abs_le`: the velocity bound `|u| ≤ √(4 B / t)` in terms of the initial
  potential, `|ψ| ≤ B`;
* `exists_isHopfLaxSelection`, `exists_isHopfLaxSelection_periodic`: minimisers exist for every
  bounded continuous potential, and can be chosen to commute with the unit translation when the
  potential is `1`-periodic;
* `hasShock_of_jump`: a jump of the Lagrangian map is a shock of the velocity;
* `hopfLax_hasScalingExponent_one`, `hopfLax_hasScalingExponent_min`: for a bounded potential, a
  Hopf–Lax velocity with a shock in the cell `(0, 1]` has `ζ_p = 1` for all `p ≥ 1`, and
  `ζ_p = min p 1` for all `p ≥ 0` when the selection commutes with the unit translation;
* `hopfLax_flatness_tendsto_atTop`: for a bounded potential, the flatness of a Hopf–Lax velocity
  with a shock in the cell blows up at small scales.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-- `y` selects, for every `x`, a minimiser of the Hopf–Lax functional
`z ↦ ψ z + (x - z)² / (2 t)`.  (The definition is meaningful for `t > 0`, which is assumed in the
estimates and existence results below; at `t = 0` the functional degenerates to the potential
alone.) -/
def IsHopfLaxSelection (ψ : ℝ → ℝ) (t : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ x z, ψ (y x) + (x - y x) ^ 2 / (2 * t) ≤ ψ z + (x - z) ^ 2 / (2 * t)

/-- The Hopf–Lax velocity field `u (x) = (x - y x) / t`. -/
noncomputable def hopfLaxVelocity (t : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ := (x - y x) / t

namespace IsHopfLaxSelection

variable {ψ : ℝ → ℝ} {t : ℝ} {y : ℝ → ℝ}

/-- The Lagrangian map of a Hopf–Lax solution is nondecreasing (characteristics do not cross). -/
theorem monotone (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) : Monotone y := by
  intro x₁ x₂ hx
  have h1 := h x₁ (y x₂)
  have h2 := h x₂ (y x₁)
  have h2t : 0 < 2 * t := by positivity
  have h3 : (x₁ - y x₁) ^ 2 / (2 * t) + (x₂ - y x₂) ^ 2 / (2 * t) ≤
      (x₁ - y x₂) ^ 2 / (2 * t) + (x₂ - y x₁) ^ 2 / (2 * t) := by linarith
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right h2t] at h3
  rcases hx.eq_or_lt with rfl | hlt
  · exact le_rfl
  · by_contra hcon
    nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (not_le.mp hcon))]

/-- **Oleinik's entropy inequality** for Hopf–Lax solutions: `u (x + ℓ) - u x ≤ ℓ / t`. -/
theorem oleinik (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) (x ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    hopfLaxVelocity t y (x + ℓ) - hopfLaxVelocity t y x ≤ 1 / t * ℓ := by
  have hm := h.monotone ht (le_add_of_nonneg_right hℓ : x ≤ x + ℓ)
  have e : hopfLaxVelocity t y (x + ℓ) - hopfLaxVelocity t y x = (ℓ - (y (x + ℓ) - y x)) / t := by
    simp only [hopfLaxVelocity]
    ring
  rw [e, one_div, inv_mul_eq_div]
  exact (div_le_div_iff_of_pos_right ht).mpr (by linarith)

/-- Energy estimate: the displacement `x - y x` is controlled by the oscillation of the
potential. -/
theorem sq_le (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) {B : ℝ} (hψ : ∀ x, |ψ x| ≤ B)
    (x : ℝ) : (x - y x) ^ 2 ≤ 4 * B * t := by
  have h1 := h x x
  have h2 := abs_le.mp (hψ x)
  have h3 := abs_le.mp (hψ (y x))
  have h4 : (x - y x) ^ 2 / (2 * t) ≤ 2 * B := by
    have h5 : (x - x) ^ 2 / (2 * t) = 0 := by simp
    rw [h5] at h1
    linarith
  rw [div_le_iff₀ (by positivity)] at h4
  linarith

/-- **Velocity bound from the initial potential**: `|u| ≤ √(4 B / t)` when `|ψ| ≤ B`.  (This is a
displacement bound in terms of the size of the potential; it is not the maximum principle
`‖u(t)‖_∞ ≤ ‖u₀‖_∞`.) -/
theorem abs_le (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) {B : ℝ} (hψ : ∀ x, |ψ x| ≤ B)
    (x : ℝ) : |hopfLaxVelocity t y x| ≤ Real.sqrt (4 * B / t) := by
  refine Real.abs_le_sqrt ?_
  rw [hopfLaxVelocity, div_pow, div_le_div_iff₀ (by positivity) ht]
  nlinarith [mul_le_mul_of_nonneg_right (h.sq_le ht hψ x) ht.le]

/-- Hopf–Lax velocity fields are measurable. -/
theorem measurable (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) :
    Measurable (hopfLaxVelocity t y) :=
  (measurable_id.sub (h.monotone ht).measurable).div_const t

end IsHopfLaxSelection

/-- **Existence of Hopf–Lax minimisers** for every bounded continuous initial potential. -/
theorem exists_isHopfLaxSelection {ψ : ℝ → ℝ} (hψc : Continuous ψ) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) {t : ℝ} (ht : 0 < t) : ∃ y, IsHopfLaxSelection ψ t y := by
  have key : ∀ x : ℝ, ∃ z₀ : ℝ,
      ∀ z, ψ z₀ + (x - z₀) ^ 2 / (2 * t) ≤ ψ z + (x - z) ^ 2 / (2 * t) := by
    intro x
    have hcont : Continuous fun z => ψ z + (x - z) ^ 2 / (2 * t) := by fun_prop
    have h1 : Tendsto (fun z : ℝ => ‖z - x‖) (cocompact ℝ) atTop := by
      refine tendsto_atTop_mono (fun z => norm_sub_norm_le z x) ?_
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right (cocompact ℝ) (-‖x‖) tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun z : ℝ => (x - z) ^ 2 / (2 * t)) (cocompact ℝ) atTop := by
      have h3 := ((tendsto_pow_atTop two_ne_zero).comp h1).atTop_div_const
        (show (0 : ℝ) < 2 * t by positivity)
      refine h3.congr fun z => ?_
      simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs]
      ring
    have hlim : Tendsto (fun z => ψ z + (x - z) ^ 2 / (2 * t)) (cocompact ℝ) atTop := by
      refine tendsto_atTop_mono (fun z => ?_)
        (tendsto_atTop_add_const_left (cocompact ℝ) (-B) h2)
      have := (abs_le.mp (hψ z)).1
      linarith
    exact hcont.exists_forall_le hlim
  choose y hy using key
  exact ⟨y, hy⟩

/-- **A jump of the Lagrangian map is a shock.**  If the Lagrangian map `y` jumps by at least
`Δ` across `x₀` (a whole interval of fluid particles has been absorbed at `x₀`), then the
velocity drops by at least `Δ / (2 t)` across `x₀`, in the sense of `HasShock`.  (The statement
has content for `Δ > 0`.) -/
theorem hasShock_of_jump {t : ℝ} {y : ℝ → ℝ} (ht : 0 < t) {x₀ Δ : ℝ}
    (hjump : ∀ a b, a < x₀ → x₀ < b → Δ ≤ y b - y a) :
    HasShock (hopfLaxVelocity t y) x₀ (Δ / (2 * t)) (Δ / 4) := by
  intro a b ha1 ha2 hb1 hb2
  have hj := hjump a b ha2 hb1
  have e : hopfLaxVelocity t y b - hopfLaxVelocity t y a = ((b - a) - (y b - y a)) / t := by
    simp only [hopfLaxVelocity]
    ring
  rw [e, show -(Δ / (2 * t)) = (-(Δ / 2)) / t by field_simp]
  exact (div_le_div_iff_of_pos_right ht).mpr (by linarith)

/-- **Hopf–Lax velocities with a shock have `ζ_p = 1` for `p ≥ 1`.**  Let `u` be a Hopf–Lax
velocity at time `t > 0` for a bounded initial potential.  If `u` has a shock in the unit cell,
then for every `p ≥ 1` the structure function of order `p` has scaling exponent exactly `1`.  In
particular `ζ_p ≠ (p / 3) ζ_3` for `p ≥ 1`, `p ≠ 3`: the scaling is anomalous. -/
theorem hopfLax_hasScalingExponent_one {ψ : ℝ → ℝ} {B t : ℝ} {y : ℝ → ℝ} (ht : 0 < t)
    (hψ : ∀ x, |ψ x| ≤ B) (h : IsHopfLaxSelection ψ t y) {x₀ J r : ℝ} (hJ : 0 < J) (hr : 0 < r)
    (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 1) (hshock : HasShock (hopfLaxVelocity t y) x₀ J r) {p : ℝ}
    (hp : 1 ≤ p) :
    HasScalingExponent (structureFunction unitMeasure (increment (hopfLaxVelocity t y)) p) 1 :=
  hasScalingExponent_one_of_oleinik_shock (h.measurable ht) (h.abs_le ht hψ) (by positivity)
    (h.oleinik ht) hJ hr hx₀ hx₀' hshock hp

/-- A Hopf–Lax selection commuting with the unit translation gives a `1`-periodic velocity. -/
theorem hopfLaxVelocity_periodic {t : ℝ} {y : ℝ → ℝ} (hy : ∀ x, y (x + 1) = y x + 1) :
    Function.Periodic (hopfLaxVelocity t y) 1 := fun x => by
  simp only [hopfLaxVelocity, hy]
  congr 1
  ring

/-- **Existence of a periodic Hopf–Lax selection.**  For a continuous bounded `1`-periodic
potential there is a Hopf–Lax selection `y` with `y (x + 1) = y x + 1`. -/
theorem exists_isHopfLaxSelection_periodic {ψ : ℝ → ℝ} (hψc : Continuous ψ) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) (hper : Function.Periodic ψ 1) {t : ℝ} (ht : 0 < t) :
    ∃ y : ℝ → ℝ, IsHopfLaxSelection ψ t y ∧ ∀ x, y (x + 1) = y x + 1 := by
  obtain ⟨y₀, hy₀⟩ := exists_isHopfLaxSelection hψc hψ ht
  refine ⟨fun x => y₀ (Int.fract x) + ⌊x⌋, fun x z => ?_, fun x => ?_⟩
  · have h := hy₀ (Int.fract x) (z - ⌊x⌋)
    have e1 : ψ (y₀ (Int.fract x) + ⌊x⌋) = ψ (y₀ (Int.fract x)) := by
      have := hper.int_mul ⌊x⌋ (y₀ (Int.fract x))
      simpa using this
    have e2 : ψ (z - ⌊x⌋) = ψ z := by
      have := (hper.int_mul ⌊x⌋).sub_eq z
      simpa using this
    have e3 : x - (y₀ (Int.fract x) + ⌊x⌋) = Int.fract x - y₀ (Int.fract x) := by
      have := Int.self_sub_floor x
      linarith
    have e4 : x - z = Int.fract x - (z - ⌊x⌋) := by
      have := Int.self_sub_floor x
      linarith
    show ψ (y₀ (Int.fract x) + ⌊x⌋) + (x - (y₀ (Int.fract x) + ⌊x⌋)) ^ 2 / (2 * t) ≤
      ψ z + (x - z) ^ 2 / (2 * t)
    rw [e1, e3, e4, ← e2]
    exact h
  · show y₀ (Int.fract (x + 1)) + (⌊x + 1⌋ : ℝ) = y₀ (Int.fract x) + (⌊x⌋ : ℝ) + 1
    rw [Int.fract_add_one, Int.floor_add_one]
    push_cast
    ring

/-- **Bifractality for periodic Hopf–Lax velocities.**  Let the potential be bounded and let
`t > 0`.  If a Hopf–Lax velocity whose selection commutes with the unit translation has a shock
in the cell `(0, 1]` (for instance because its Lagrangian map jumps, see `hasShock_of_jump`),
then its structure functions have the exponents `ζ_p = min p 1` for every `p ≥ 0`.  That a shock is
present at large times, for every bounded non-constant `1`-periodic potential and every
selection of minimisers commuting with the unit translation, is proved in
`Intermittency.Burgers.ShockFormation`. -/
theorem hopfLax_hasScalingExponent_min {ψ : ℝ → ℝ} {B t : ℝ} {y : ℝ → ℝ} (ht : 0 < t)
    (hψ : ∀ x, |ψ x| ≤ B) (h : IsHopfLaxSelection ψ t y) (hy : ∀ x, y (x + 1) = y x + 1)
    {x₀ J r : ℝ} (hJ : 0 < J) (hr : 0 < r) (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 1)
    (hshock : HasShock (hopfLaxVelocity t y) x₀ J r) {p : ℝ} (hp : 0 ≤ p) :
    HasScalingExponent (structureFunction unitMeasure (increment (hopfLaxVelocity t y)) p)
      (min p 1) :=
  hasScalingExponent_min_of_oleinik_shock_periodic (h.measurable ht) (h.abs_le ht hψ)
    (by positivity) (h.oleinik ht) (hopfLaxVelocity_periodic hy) hJ hr hx₀ hx₀' hshock hp

/-- **Hopf–Lax solutions with a shock are intermittent**: for a bounded potential and `t > 0`,
if the velocity has a shock in the cell `(0, 1]`, the flatness of its increments tends to `+∞`
as `ℓ → 0⁺`. -/
theorem hopfLax_flatness_tendsto_atTop {ψ : ℝ → ℝ} {B t : ℝ} {y : ℝ → ℝ} (ht : 0 < t)
    (hψ : ∀ x, |ψ x| ≤ B) (h : IsHopfLaxSelection ψ t y) {x₀ J r : ℝ} (hJ : 0 < J) (hr : 0 < r)
    (hx₀ : 0 < x₀) (hx₀' : x₀ ≤ 1) (hshock : HasShock (hopfLaxVelocity t y) x₀ J r) :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 4 ℓ /
      structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 2 ℓ ^ 2) (𝓝[>] 0) atTop :=
  flatness_tendsto_atTop_of_oleinik_shock (h.measurable ht) (h.abs_le ht hψ) (by positivity)
    (h.oleinik ht) hJ hr hx₀ hx₀' hshock

end Intermittency
