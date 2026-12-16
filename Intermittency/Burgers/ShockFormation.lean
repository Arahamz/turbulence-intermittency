/-
Intermittency/Burgers/ShockFormation.lean

The Hopf--Lax value function and the Hamilton--Jacobi equation, omitted feet and the
shocks they produce, and the exponents before and after the breaking time.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.HopfLax
public import Intermittency.Regularity

/-!
# Burgers turbulence III: the Hamilton–Jacobi equation and shock formation

This file closes the argument for the Burgers equation in its Hopf–Lax form.  Throughout, a
*periodic Hopf–Lax velocity* at time `t` is the velocity `(x - y x) / t` of a Hopf–Lax selection
`y` which commutes with the unit translation, `y (x + 1) = y x + 1`.  For a continuous
`1`-periodic potential such selections exist (`exists_isHopfLaxSelection_periodic`).  All times
are positive, `t > 0`, and structure functions are space averages over the unit cell `(0, 1]`.

**The Hopf–Lax formula and the equation.**  Let `ψ` be bounded and continuous, let `t > 0`, and
let `v (x, t) = inf_z (ψ z + (x - z)² / (2 t))` be the Hopf–Lax value function (`hopfLaxValue`).

* `tendsto_hopfLaxValue_zero`: `v (x, t) → ψ x` as `t → 0⁺`, for each `x` (initial condition);
* `IsHopfLaxSelection.hasDerivAt_value_space`: for a bounded potential and a Hopf–Lax selection
  at a positive time, wherever `v` is differentiable in `x`, its derivative is the Hopf–Lax
  velocity `u = (x - y) / t`;
* `IsHopfLaxSelection.hasDerivAt_value_time`: under the same hypotheses, wherever `v` is
  differentiable in `t`, its derivative is `- u² / 2`;
* `hopfLaxValue_hamiltonJacobi`: hence `v_t + (v_x)² / 2 = 0` at every point where both partial
  derivatives exist.  This is the potential form of the Burgers equation `u_t + u u_x = 0`,
  `u = v_x`.

No weak or entropy formulation of the Burgers equation is formalised; in particular the
uniqueness theory that singles out the Hopf–Lax solution is not part of this library.

**Shock formation.**

* `IsHopfLaxSelection.ne_of_gap`: for a `1`-periodic potential, a point `b` with
  `ψ b > ψ a + 1 / (8 t)` is not a Hopf–Lax minimiser for any `x` at time `t` (no minimising
  characteristic starts there);
* `IsHopfLaxSelection.ne_of_second_difference_lt`: neither is a point at which the potential
  violates `1/t`-semiconvexity (the local criterion; see
  `exists_second_difference_lt_of_hasDerivAt` for a sufficient condition on `u₀ = ψ'`);
* `exists_jump_of_forall_ne`: a nondecreasing map which commutes with the unit translation and
  misses a value has a jump.

**Before the first shock.**

* `IsHopfLaxSelection.velocity_eq_initial`: for a differentiable potential with derivative `u₀`,
  the velocity is transported along characteristics, `u (x, t) = u₀ (y x)`;
* `IsHopfLaxSelection.lipschitz_velocity`: if moreover `u₀` is Lipschitz with constant `L` and
  `u₀ b - u₀ a ≥ -m (b - a)` for `a ≤ b`, then for `t m < 1` the Hopf–Lax velocity at time `t`
  is Lipschitz with constant `L / (1 - t m)`;
* `burgers_before_breaking`: if in addition `u₀` is not constant, every periodic Hopf–Lax
  velocity at such a time has the exponents `ζ_p = p` for all `p ≥ 0` and bounded flatness.

**The theorem.**

* `burgers_bifractal`: let `ψ` be a bounded `1`-periodic potential with `ψ a < ψ b`.  For every
  time `t > 1 / (8 (ψ b - ψ a))` and every selection of Hopf–Lax minimisers which commutes with
  the unit translation, the velocity at time `t` has the exponents `ζ_p = min p 1` at every
  order `p ≥ 0`, its flatness blows up at small scales, and its signed third moment is at most
  `-c ℓ` at small scales, for some `c > 0` (the bound `≥ -C ℓ` in the other direction is
  `abs_integral_increment_cube_le_of_oleinik`).  Neither a shock nor a regularity estimate is
  assumed: the shock is produced by the minimisation;
* `exists_burgers_bifractal`: for a continuous `1`-periodic potential such selections exist;
* `burgers_bifractal_of_second_difference`: the same conclusions at any time at which the
  potential violates `1/t`-semiconvexity somewhere.

**The change of exponents at the first shock time.**

* `exists_second_difference_lt_of_hasDerivAt`: if `u₀ = ψ'` has derivative `-k` at a point `y₀`
  and `k t > 1`, there is a step `s` with a strict centred second-difference violation of
  `1/t`-semiconvexity at `y₀`;
* `burgers_exponent_transition`: let `ψ` be bounded and differentiable with derivative `u₀`,
  where `u₀` is Lipschitz, `u₀ b - u₀ a ≥ -m (b - a)` for `a ≤ b`, and `u₀' (y₀) = -m` at some
  point `y₀`, with `m > 0`.  Then the exponents of every periodic Hopf–Lax velocity are
  `ζ_p = p` for `0 < t < 1 / m` and `ζ_p = min p 1` for `t > 1 / m`, for all `p ≥ 0` (so only
  the orders `p > 1` change).  Here `1 / m` is the classical breaking time, the threshold for
  shock formation.  Nothing is asserted at `t = 1 / m`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### The value function and the Hamilton–Jacobi equation -/

/-- The Hopf–Lax value function `v (x, t) = inf_z (ψ z + (x - z)² / (2 t))`. -/
noncomputable def hopfLaxValue (ψ : ℝ → ℝ) (t x : ℝ) : ℝ := ⨅ z, (ψ z + (x - z) ^ 2 / (2 * t))

theorem bddBelow_hopfLax {ψ : ℝ → ℝ} {B : ℝ} (hψ : ∀ x, |ψ x| ≤ B) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    BddBelow (range fun z => ψ z + (x - z) ^ 2 / (2 * t)) := by
  refine ⟨-B, ?_⟩
  rintro _ ⟨z, rfl⟩
  have h1 := (abs_le.mp (hψ z)).1
  have h2 : 0 ≤ (x - z) ^ 2 / (2 * t) := by positivity
  linarith

theorem hopfLaxValue_le {ψ : ℝ → ℝ} {B : ℝ} (hψ : ∀ x, |ψ x| ≤ B) {t : ℝ} (ht : 0 < t)
    (x z : ℝ) : hopfLaxValue ψ t x ≤ ψ z + (x - z) ^ 2 / (2 * t) :=
  ciInf_le (bddBelow_hopfLax hψ ht x) z

namespace IsHopfLaxSelection

variable {ψ : ℝ → ℝ} {t : ℝ} {y : ℝ → ℝ}

/-- The infimum in the Hopf–Lax formula is attained at the selected point. -/
theorem value_eq (h : IsHopfLaxSelection ψ t y) (x : ℝ) :
    hopfLaxValue ψ t x = ψ (y x) + (x - y x) ^ 2 / (2 * t) := by
  have hb : BddBelow (range fun z => ψ z + (x - z) ^ 2 / (2 * t)) :=
    ⟨ψ (y x) + (x - y x) ^ 2 / (2 * t), by
      rintro _ ⟨z, rfl⟩
      exact h x z⟩
  exact le_antisymm (ciInf_le hb (y x)) (le_ciInf fun z => h x z)

/-- **The velocity is the space derivative of the value function.**  For a bounded potential and
a Hopf–Lax selection at a positive time, at every point where `x ↦ v (x, t)` is differentiable
its derivative is the Hopf–Lax velocity `(x - y x) / t`. -/
theorem hasDerivAt_value_space (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) {x d : ℝ} (hd : HasDerivAt (fun x' => hopfLaxValue ψ t x') d x) :
    d = hopfLaxVelocity t y x := by
  have h1 : HasDerivAt (fun x' : ℝ => ψ (y x) + (x' - y x) ^ 2 / (2 * t)) ((x - y x) / t) x := by
    have h2 : HasDerivAt (fun x' : ℝ => (x' - y x) ^ 2) (2 * (x - y x)) x := by
      have := ((hasDerivAt_id x).sub_const (y x)).fun_pow 2
      simpa using this
    have h3 := (h2.div_const (2 * t)).const_add (ψ (y x))
    convert h3 using 1
    field_simp
  have hmin : IsLocalMin
      (fun x' : ℝ => ψ (y x) + (x' - y x) ^ 2 / (2 * t) - hopfLaxValue ψ t x') x := by
    refine Eventually.of_forall fun x' => ?_
    have h4 := hopfLaxValue_le hψ ht x' (y x)
    have h5 := h.value_eq x
    show ψ (y x) + (x - y x) ^ 2 / (2 * t) - hopfLaxValue ψ t x ≤
      ψ (y x) + (x' - y x) ^ 2 / (2 * t) - hopfLaxValue ψ t x'
    linarith
  have h6 := hmin.hasDerivAt_eq_zero (h1.sub hd)
  rw [hopfLaxVelocity]
  linarith

/-- **Time derivative of the value function.**  For a bounded potential and a Hopf–Lax selection
at a positive time, at every point where `t ↦ v (x, t)` is differentiable its derivative is
`- u² / 2`, with `u` the Hopf–Lax velocity. -/
theorem hasDerivAt_value_time (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) {x e : ℝ} (he : HasDerivAt (fun t' => hopfLaxValue ψ t' x) e t) :
    e = -(hopfLaxVelocity t y x) ^ 2 / 2 := by
  have h1 : HasDerivAt (fun t' : ℝ => ψ (y x) + (x - y x) ^ 2 / (2 * t'))
      (-(x - y x) ^ 2 / (2 * t ^ 2)) t := by
    have h3 := ((hasDerivAt_inv ht.ne').const_mul ((x - y x) ^ 2 / 2)).const_add (ψ (y x))
    convert h3 using 1
    · funext t'
      ring
    · field_simp
  have hmin : IsLocalMin
      (fun t' : ℝ => ψ (y x) + (x - y x) ^ 2 / (2 * t') - hopfLaxValue ψ t' x) t := by
    filter_upwards [lt_mem_nhds ht] with t' ht'
    have h4 := hopfLaxValue_le hψ ht' x (y x)
    have h5 := h.value_eq x
    show ψ (y x) + (x - y x) ^ 2 / (2 * t) - hopfLaxValue ψ t x ≤
      ψ (y x) + (x - y x) ^ 2 / (2 * t') - hopfLaxValue ψ t' x
    linarith
  have h6 := hmin.hasDerivAt_eq_zero (h1.sub he)
  have h7 : e = -(x - y x) ^ 2 / (2 * t ^ 2) := by linarith
  rw [h7, hopfLaxVelocity]
  field_simp

/-- The Hamilton–Jacobi equation for a Hopf–Lax selection. -/
theorem hamiltonJacobi (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) {x d e : ℝ} (hd : HasDerivAt (fun x' => hopfLaxValue ψ t x') d x)
    (he : HasDerivAt (fun t' => hopfLaxValue ψ t' x) e t) : e + d ^ 2 / 2 = 0 := by
  rw [h.hasDerivAt_value_space ht hψ hd, h.hasDerivAt_value_time ht hψ he]
  ring

end IsHopfLaxSelection

/-- **The Hopf–Lax value function solves the Hamilton–Jacobi equation** `v_t + (v_x)² / 2 = 0`
(the potential form of the Burgers equation): for a bounded continuous potential, at every point
`(x, t)`, `t > 0`, at which both partial derivatives exist. -/
theorem hopfLaxValue_hamiltonJacobi {ψ : ℝ → ℝ} (hψc : Continuous ψ) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) {t : ℝ} (ht : 0 < t) {x d e : ℝ}
    (hd : HasDerivAt (fun x' => hopfLaxValue ψ t x') d x)
    (he : HasDerivAt (fun t' => hopfLaxValue ψ t' x) e t) : e + d ^ 2 / 2 = 0 := by
  obtain ⟨y, hy⟩ := exists_isHopfLaxSelection hψc hψ ht
  exact hy.hamiltonJacobi ht hψ hd he

/-- **Initial condition.**  For a bounded continuous potential, the Hopf–Lax value function
converges to the initial potential as `t → 0⁺`, at every point `x`. -/
theorem tendsto_hopfLaxValue_zero {ψ : ℝ → ℝ} (hψc : Continuous ψ) {B : ℝ}
    (hψ : ∀ x, |ψ x| ≤ B) (x : ℝ) :
    Tendsto (fun t => hopfLaxValue ψ t x) (𝓝[>] 0) (𝓝 (ψ x)) := by
  have hB : 0 ≤ B := (abs_nonneg (ψ x)).trans (hψ x)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.mp hψc.continuousAt (ψ x - a) (sub_pos.mpr ha)
    have hη : 0 < δ ^ 2 / (4 * B + 1) := by positivity
    filter_upwards [eventually_lt_of_pos hη] with t ht
    obtain ⟨y, hy⟩ := exists_isHopfLaxSelection hψc hψ ht.1
    have h1 : (x - y x) ^ 2 < δ ^ 2 := by
      have h2 := hy.sq_le ht.1 hψ x
      have h3 : (4 * B + 1) * t < δ ^ 2 := by
        have := ht.2
        rwa [lt_div_iff₀ (by positivity), mul_comm] at this
      nlinarith [ht.1]
    have h4 : dist (y x) x < δ := by
      rw [Real.dist_eq, abs_sub_comm]
      exact abs_lt_of_sq_lt_sq h1 hδ.le
    have h5 := hδψ h4
    rw [Real.dist_eq] at h5
    have h6 := (abs_lt.mp h5).1
    have h7 : 0 ≤ (x - y x) ^ 2 / (2 * t) := by
      have := ht.1
      positivity
    rw [hy.value_eq x]
    linarith
  · filter_upwards [eventually_small] with t ht
    have h1 := hopfLaxValue_le hψ ht.1 x x
    have h2 : (x - x) ^ 2 / (2 * t) = 0 := by simp
    rw [h2, add_zero] at h1
    exact lt_of_le_of_lt h1 ha

/-! ### Shock formation -/

/-- **Minimising characteristics cannot start where the potential is too high.**  For a `1`-periodic
potential, if `ψ a + 1 / (8 t) < ψ b`, then `b` is not a Hopf–Lax minimiser for any `x` at time
`t`: some translate of `a` lies within distance `1/2` of `x` and is a better competitor. -/
theorem IsHopfLaxSelection.ne_of_gap {ψ : ℝ → ℝ} {t : ℝ} {y : ℝ → ℝ}
    (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) (hper : Function.Periodic ψ 1) {a b : ℝ}
    (hgap : ψ a + 1 / (8 * t) < ψ b) (x : ℝ) : y x ≠ b := by
  intro hx
  have h1 := h x (a + round (x - a))
  have h2 : ψ (a + round (x - a)) = ψ a := by
    have := hper.int_mul (round (x - a)) a
    simpa using this
  have h3 : |x - (a + round (x - a))| ≤ 1 / 2 := by
    have := abs_sub_round (x - a)
    rwa [show x - (a + (round (x - a) : ℝ)) = x - a - round (x - a) by ring]
  have h4 : (x - (a + round (x - a))) ^ 2 ≤ 1 / 4 := by
    have := _root_.abs_le.mp h3
    nlinarith
  have h5 : (x - (a + round (x - a))) ^ 2 / (2 * t) ≤ 1 / (8 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h6 : 0 ≤ (x - b) ^ 2 / (2 * t) := by positivity
  rw [hx, h2] at h1
  linarith

/-- **Minimising characteristics cannot start where the potential is too concave.**  If the second
difference of the potential at `y₀` is below `- s² / t`, then `y₀` is not a Hopf–Lax minimiser
for any `x` at time `t`. -/
theorem IsHopfLaxSelection.ne_of_second_difference_lt {ψ : ℝ → ℝ} {t : ℝ} {y : ℝ → ℝ}
    (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) {y₀ s : ℝ}
    (hs : ψ (y₀ + s) + ψ (y₀ - s) - 2 * ψ y₀ < -(s ^ 2 / t)) (x : ℝ) : y x ≠ y₀ := by
  intro hx
  have h1 := h x (y₀ + s)
  have h2 := h x (y₀ - s)
  rw [hx] at h1 h2
  have e : (x - (y₀ + s)) ^ 2 / (2 * t) + (x - (y₀ - s)) ^ 2 / (2 * t) =
      2 * ((x - y₀) ^ 2 / (2 * t)) + s ^ 2 / t := by
    field_simp
    ring
  linarith

theorem selection_add_nat {y : ℝ → ℝ} (hy : ∀ x, y (x + 1) = y x + 1) (n : ℕ) (x : ℝ) :
    y (x + n) = y x + n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, hy, ih]
    ring

theorem selection_add_int {y : ℝ → ℝ} (hy : ∀ x, y (x + 1) = y x + 1) (n : ℤ) (x : ℝ) :
    y (x + n) = y x + n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using selection_add_nat hy m x
  · have h := selection_add_nat hy m (x + -(m : ℝ))
    rw [neg_add_cancel_right] at h
    simp only [Int.cast_neg, Int.cast_natCast]
    linarith

/-- **A Lagrangian map which misses a value has a jump.**  If `y` is nondecreasing, commutes with
the unit translation and never takes the value `y₀`, then it jumps by a definite amount across
some point of the unit cell `(0, 1]`. -/
theorem exists_jump_of_forall_ne {y : ℝ → ℝ} (hmono : Monotone y)
    (hy : ∀ x, y (x + 1) = y x + 1) {y₀ : ℝ} (hne : ∀ x, y x ≠ y₀) :
    ∃ x₀ Δ : ℝ, 0 < x₀ ∧ x₀ ≤ 1 ∧ 0 < Δ ∧ ∀ a b, a < x₀ → x₀ < b → Δ ≤ y b - y a := by
  have hSne : {x | y x ≤ y₀}.Nonempty := by
    obtain ⟨n, hn⟩ := exists_nat_ge (y 0 - y₀)
    refine ⟨0 + ((-(n : ℤ) : ℤ) : ℝ), ?_⟩
    show y (0 + ((-(n : ℤ) : ℤ) : ℝ)) ≤ y₀
    rw [selection_add_int hy]
    push_cast
    linarith
  have hSbdd : BddAbove {x | y x ≤ y₀} := by
    obtain ⟨n, hn⟩ := exists_nat_gt (y₀ - y 0)
    refine ⟨n, fun x hx => ?_⟩
    by_contra hcon
    have h1 : y (n : ℝ) ≤ y x := hmono (not_le.mp hcon).le
    have h2 : y (n : ℝ) = y 0 + n := by
      have := selection_add_nat hy n 0
      simpa using this
    have h3 : y x ≤ y₀ := hx
    linarith
  have hleft : ∀ a, a < sSup {x | y x ≤ y₀} → y a ≤ y₀ := fun a ha => by
    obtain ⟨x', hx', hax'⟩ := exists_lt_of_lt_csSup hSne ha
    exact (hmono hax'.le).trans hx'
  have hright : ∀ b, sSup {x | y x ≤ y₀} < b → y₀ ≤ y b := fun b hb => by
    by_contra hcon
    have hbS : b ∈ {x | y x ≤ y₀} := (not_le.mp hcon).le
    exact absurd (le_csSup hSbdd hbS) (not_le.mpr hb)
  generalize sSup {x | y x ≤ y₀} = x₁ at hleft hright
  have hjump : ∀ a b, a < x₁ → x₁ < b → |y x₁ - y₀| ≤ y b - y a := fun a b ha hb => by
    have h1 := hleft a ha
    have h2 := hright b hb
    have h3 := hmono ha.le
    have h4 := hmono hb.le
    rw [abs_le]
    constructor <;> linarith
  refine ⟨x₁ - ⌈x₁⌉ + 1, |y x₁ - y₀|, ?_, ?_, abs_pos.mpr (sub_ne_zero.mpr (hne x₁)),
    fun a b ha hb => ?_⟩
  · linarith [Int.ceil_lt_add_one x₁]
  · linarith [Int.le_ceil x₁]
  · have h := hjump (a + ((⌈x₁⌉ - 1 : ℤ) : ℝ)) (b + ((⌈x₁⌉ - 1 : ℤ) : ℝ))
      (by push_cast; linarith) (by push_cast; linarith)
    rw [selection_add_int hy, selection_add_int hy] at h
    linarith

/-- A periodic Hopf–Lax velocity whose Lagrangian map misses a value has a shock in the unit
cell. -/
theorem IsHopfLaxSelection.exists_hasShock_of_forall_ne {ψ : ℝ → ℝ} {t : ℝ} {y : ℝ → ℝ}
    (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) (hy : ∀ x, y (x + 1) = y x + 1) {y₀ : ℝ}
    (hne : ∀ x, y x ≠ y₀) :
    ∃ x₀ J r : ℝ, 0 < x₀ ∧ x₀ ≤ 1 ∧ 0 < J ∧ 0 < r ∧ HasShock (hopfLaxVelocity t y) x₀ J r := by
  obtain ⟨x₀, Δ, h0, h1, hΔ, hjump⟩ := exists_jump_of_forall_ne (h.monotone ht) hy hne
  exact ⟨x₀, Δ / (2 * t), Δ / 4, h0, h1, by positivity, by positivity, hasShock_of_jump ht hjump⟩

/-- **Shock formation: the explicit criterion.**  For a `1`-periodic potential, if
`ψ a + 1 / (8 t) < ψ b` for some points `a`, `b`, then every periodic Hopf–Lax velocity has a
shock in the unit cell at time `t`. -/
theorem IsHopfLaxSelection.exists_hasShock_of_gap {ψ : ℝ → ℝ} {t : ℝ} {y : ℝ → ℝ}
    (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) (hper : Function.Periodic ψ 1)
    (hy : ∀ x, y (x + 1) = y x + 1) {a b : ℝ} (hgap : ψ a + 1 / (8 * t) < ψ b) :
    ∃ x₀ J r : ℝ, 0 < x₀ ∧ x₀ ≤ 1 ∧ 0 < J ∧ 0 < r ∧ HasShock (hopfLaxVelocity t y) x₀ J r :=
  h.exists_hasShock_of_forall_ne ht hy (h.ne_of_gap ht hper hgap)

/-- **Shock formation: the local criterion.**  If the potential violates `1/t`-semiconvexity
somewhere, every periodic Hopf–Lax velocity has a shock in the unit cell at time `t`. -/
theorem IsHopfLaxSelection.exists_hasShock_of_second_difference_lt {ψ : ℝ → ℝ} {t : ℝ}
    {y : ℝ → ℝ} (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) (hy : ∀ x, y (x + 1) = y x + 1)
    {y₀ s : ℝ} (hs : ψ (y₀ + s) + ψ (y₀ - s) - 2 * ψ y₀ < -(s ^ 2 / t)) :
    ∃ x₀ J r : ℝ, 0 < x₀ ∧ x₀ ≤ 1 ∧ 0 < J ∧ 0 < r ∧ HasShock (hopfLaxVelocity t y) x₀ J r :=
  h.exists_hasShock_of_forall_ne ht hy (h.ne_of_second_difference_lt ht hs)

/-- A continuous periodic function is bounded. -/
theorem exists_abs_le_of_periodic {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hper : Function.Periodic ψ 1) : ∃ B, ∀ x, |ψ x| ≤ B := by
  obtain ⟨B, hB⟩ := (hper.isBounded_of_continuous one_ne_zero hψc).exists_norm_le
  refine ⟨B, fun x => ?_⟩
  have := hB _ (mem_range_self x)
  rwa [Real.norm_eq_abs] at this

/-- The conclusions of `burgers_bifractal`, for a periodic Hopf–Lax velocity at a time `t > 0`
with a shock in the unit cell and a bounded initial potential: exponents `min p 1` for all
`p ≥ 0`, unbounded flatness, and a signed third moment which is at most `-c ℓ` at all
sufficiently small positive scales, for some `c > 0`. -/
theorem burgers_bifractal_of_shock {ψ : ℝ → ℝ} {B : ℝ} (hψ : ∀ x, |ψ x| ≤ B) {t : ℝ}
    (ht : 0 < t) {y : ℝ → ℝ} (hsel : IsHopfLaxSelection ψ t y) (hy : ∀ x, y (x + 1) = y x + 1)
    {x₀ J r : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ ≤ 1) (hJ : 0 < J) (hr : 0 < r)
    (hshock : HasShock (hopfLaxVelocity t y) x₀ J r) :
    HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => min p 1) ∧
      Tendsto (fun ℓ => structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 4 ℓ /
        structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 2 ℓ ^ 2)
        (𝓝[>] 0) atTop ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ ℓ in 𝓝[>] 0,
        ∫ x, increment (hopfLaxVelocity t y) ℓ x ^ 3 ∂unitMeasure ≤ -(c * ℓ) := by
  have hK : (0 : ℝ) ≤ 1 / t := by positivity
  exact ⟨hasExponents_of_oleinik_shock_periodic (hsel.measurable ht) (hsel.abs_le ht hψ)
      (by positivity) (hsel.oleinik ht) (hopfLaxVelocity_periodic hy) hJ hr hx0 hx1 hshock,
    hopfLax_flatness_tendsto_atTop ht hψ hsel hJ hr hx0 hx1 hshock, J ^ 3 / 2, by positivity,
    flux_of_oleinik_shock (hsel.measurable ht) (hsel.abs_le ht hψ) hK (hsel.oleinik ht)
      hJ hr hx0 hx1 hshock⟩

/-- **Bifractality from the local criterion.**  Let `t > 0`.  If the bounded potential violates
`1/t`-semiconvexity at some point, `ψ (y₀ + s) + ψ (y₀ - s) - 2 ψ y₀ < -(s² / t)`, then every
periodic Hopf–Lax velocity at time `t` has the exponents `min p 1` for all `p ≥ 0`, unbounded
flatness, and a signed third moment which is at most `-c ℓ` at all sufficiently small positive
scales, for some `c > 0`. -/
theorem burgers_bifractal_of_second_difference {ψ : ℝ → ℝ} {B : ℝ} (hψ : ∀ x, |ψ x| ≤ B)
    {t : ℝ} (ht : 0 < t) {y₀ s : ℝ} (hs : ψ (y₀ + s) + ψ (y₀ - s) - 2 * ψ y₀ < -(s ^ 2 / t))
    {y : ℝ → ℝ} (hsel : IsHopfLaxSelection ψ t y) (hy : ∀ x, y (x + 1) = y x + 1) :
    HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => min p 1) ∧
      Tendsto (fun ℓ => structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 4 ℓ /
        structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 2 ℓ ^ 2)
        (𝓝[>] 0) atTop ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ ℓ in 𝓝[>] 0,
        ∫ x, increment (hopfLaxVelocity t y) ℓ x ^ 3 ∂unitMeasure ≤ -(c * ℓ) := by
  obtain ⟨x₀, J, r, hx0, hx1, hJ, hr, hshock⟩ :=
    hsel.exists_hasShock_of_second_difference_lt ht hy hs
  exact burgers_bifractal_of_shock hψ ht hsel hy hx0 hx1 hJ hr hshock

/-- **The scaling exponents of decaying Burgers turbulence (Hopf–Lax form).**  Let `ψ` be a
bounded `1`-periodic initial potential which is not constant: `ψ a < ψ b`.  For every time
`t > 1 / (8 (ψ b - ψ a))` and every Hopf–Lax velocity `u = (x - y) / t` at time `t` whose
selection of minimisers commutes with the unit translation, `y (x + 1) = y x + 1`:

* the structure functions `S_p(ℓ) = ∫₀¹ |u (x + ℓ) - u x|^p dx` have the scaling exponents
  `ζ_p = min p 1` at **every** order `p ≥ 0`;
* the flatness `S₄ / S₂²` tends to `+∞` as `ℓ → 0⁺`;
* the signed third moment is negative and at least linear in the scale:
  `∫₀¹ (δ_ℓ u)³ dx ≤ -c ℓ` at small scales, for some `c > 0`.

The exponents are not linear in `p`: the scaling is anomalous.  Neither a shock nor a regularity
estimate is assumed; the shock is produced by the minimisation. -/
theorem burgers_bifractal {ψ : ℝ → ℝ} {B : ℝ} (hψ : ∀ x, |ψ x| ≤ B)
    (hper : Function.Periodic ψ 1) {a b t : ℝ} (hab : ψ a < ψ b)
    (ht : 1 / (8 * (ψ b - ψ a)) < t) {y : ℝ → ℝ} (hsel : IsHopfLaxSelection ψ t y)
    (hy : ∀ x, y (x + 1) = y x + 1) :
    HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => min p 1) ∧
      Tendsto (fun ℓ => structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 4 ℓ /
        structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 2 ℓ ^ 2)
        (𝓝[>] 0) atTop ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ ℓ in 𝓝[>] 0,
        ∫ x, increment (hopfLaxVelocity t y) ℓ x ^ 3 ∂unitMeasure ≤ -(c * ℓ) := by
  have hd : 0 < ψ b - ψ a := sub_pos.mpr hab
  have htpos : 0 < t := lt_trans (by positivity) ht
  have hgap : ψ a + 1 / (8 * t) < ψ b := by
    have h1 : 1 < t * (8 * (ψ b - ψ a)) := (div_lt_iff₀ (by positivity)).mp ht
    have h2 : 1 / (8 * t) < ψ b - ψ a := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨x₀, J, r, hx0, hx1, hJ, hr, hshock⟩ := hsel.exists_hasShock_of_gap htpos hper hy hgap
  exact burgers_bifractal_of_shock hψ htpos hsel hy hx0 hx1 hJ hr hshock

/-- Existence form of `burgers_bifractal`: for every continuous `1`-periodic potential with
`ψ a < ψ b` and every time `t > 1 / (8 (ψ b - ψ a))` there is a periodic Hopf–Lax velocity, and
it has `ζ_p = min p 1` at every order `p ≥ 0`. -/
theorem exists_burgers_bifractal {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hper : Function.Periodic ψ 1) {a b t : ℝ} (hab : ψ a < ψ b)
    (ht : 1 / (8 * (ψ b - ψ a)) < t) :
    ∃ y : ℝ → ℝ, IsHopfLaxSelection ψ t y ∧ (∀ x, y (x + 1) = y x + 1) ∧ ∀ p : ℝ, 0 ≤ p →
      HasScalingExponent (structureFunction unitMeasure (increment (hopfLaxVelocity t y)) p)
        (min p 1) := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_periodic hψc hper
  have htpos : 0 < t := lt_trans (by have := sub_pos.mpr hab; positivity) ht
  obtain ⟨y, hsel, hy⟩ := exists_isHopfLaxSelection_periodic hψc hB hper htpos
  exact ⟨y, hsel, hy, fun p hp => (burgers_bifractal hB hper hab ht hsel hy).1.exponent p hp⟩

/-! ### Before the first shock -/

/-- **Characteristics.**  If the initial potential is differentiable with derivative `u₀`, then
at a Hopf–Lax minimiser `y x` the velocity is the initial velocity, `u (x, t) = u₀ (y x)`.  For
`t ≠ 0` this is equivalent to `x = y x + t u₀ (y x)`. -/
theorem IsHopfLaxSelection.velocity_eq_initial {ψ u₀ : ℝ → ℝ} {t : ℝ} {y : ℝ → ℝ}
    (h : IsHopfLaxSelection ψ t y) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z) (x : ℝ) :
    hopfLaxVelocity t y x = u₀ (y x) := by
  have h2 : HasDerivAt (fun z : ℝ => (x - z) ^ 2) (-(2 * (x - y x))) (y x) := by
    have := ((hasDerivAt_id (y x)).const_sub x).fun_pow 2
    convert this using 1 <;> simp
  have h3 := (hψ (y x)).fun_add (h2.div_const (2 * t))
  have h1 : HasDerivAt (fun z : ℝ => ψ z + (x - z) ^ 2 / (2 * t))
      (u₀ (y x) - (x - y x) / t) (y x) := by
    convert h3 using 1
    rw [neg_div, ← sub_eq_add_neg, mul_div_mul_left _ _ two_ne_zero]
  have hmin : IsLocalMin (fun z : ℝ => ψ z + (x - z) ^ 2 / (2 * t)) (y x) :=
    Eventually.of_forall fun z => h x z
  have h4 := hmin.hasDerivAt_eq_zero h1
  rw [hopfLaxVelocity]
  linarith

/-- **Before the breaking time the velocity is Lipschitz.**  Let the initial velocity `u₀ = ψ'`
be Lipschitz with constant `L` and satisfy the one-sided bound `u₀ b - u₀ a ≥ -m (b - a)` for
`a ≤ b`.  If `t > 0` and `t m < 1`, the Hopf–Lax velocity at time `t` is Lipschitz with constant
`L / (1 - t m)`. -/
theorem IsHopfLaxSelection.lipschitz_velocity {ψ u₀ : ℝ → ℝ} {t L m : ℝ} {y : ℝ → ℝ}
    (h : IsHopfLaxSelection ψ t y) (ht : 0 < t) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z)
    (hL : ∀ a b, |u₀ a - u₀ b| ≤ L * |a - b|)
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (htm : t * m < 1) (x x' : ℝ) :
    |hopfLaxVelocity t y x - hopfLaxVelocity t y x'| ≤ L / (1 - t * m) * |x - x'| := by
  have hL0 : 0 ≤ L := by
    have h1 := hL 1 0
    rw [sub_zero, abs_one, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have hpos : 0 < 1 - t * m := by linarith
  have key : ∀ x' x : ℝ, x' ≤ x →
      |hopfLaxVelocity t y x - hopfLaxVelocity t y x'| ≤ L / (1 - t * m) * (x - x') := by
    intro x' x hx
    have hy : y x' ≤ y x := h.monotone ht hx
    have e1 := h.velocity_eq_initial hψ x
    have e2 := h.velocity_eq_initial hψ x'
    have e1' : (x - y x) / t = u₀ (y x) := e1
    have e2' : (x' - y x') / t = u₀ (y x') := e2
    have f1 := (div_eq_iff ht.ne').mp e1'
    have f2 := (div_eq_iff ht.ne').mp e2'
    have h3 := hm (y x') (y x) hy
    have h4 : (1 - t * m) * (y x - y x') ≤ x - x' := by
      nlinarith [mul_le_mul_of_nonneg_left h3 ht.le]
    have h5 : y x - y x' ≤ (x - x') / (1 - t * m) := by
      rw [le_div_iff₀ hpos]
      linarith
    have h6 := hL (y x) (y x')
    rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h6
    rw [e1, e2]
    calc |u₀ (y x) - u₀ (y x')| ≤ L * (y x - y x') := h6
      _ ≤ L * ((x - x') / (1 - t * m)) := mul_le_mul_of_nonneg_left h5 hL0
      _ = L / (1 - t * m) * (x - x') := by ring
  rcases le_total x' x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    exact key x' x hx
  · rw [abs_sub_comm, abs_sub_comm x x', abs_of_nonneg (sub_nonneg.mpr hx)]
    exact key x x' hx

/-- **Before the breaking time a Burgers velocity has the exponents `ζ_p = p`.**  Let the
initial potential `ψ` be differentiable with derivative `u₀` (the initial velocity), where `u₀`
is Lipschitz, not constant, and satisfies `u₀ b - u₀ a ≥ -m (b - a)` for `a ≤ b`.  For every
time `t > 0` with `t m < 1`, every periodic Hopf–Lax velocity at time `t` has the exponents
`ζ_p = p` for all `p ≥ 0`, and its flatness stays bounded as `ℓ → 0⁺`.  (When
`m = max (-u₀') > 0`, `1 / m` is the classical breaking time, the threshold for shock
formation.)  Compare `burgers_bifractal`: at large times the exponents are `min p 1` and the
flatness is unbounded. -/
theorem burgers_before_breaking {ψ u₀ : ℝ → ℝ} {t L m : ℝ} {y : ℝ → ℝ}
    (hψ : ∀ z, HasDerivAt ψ (u₀ z) z) (hL : ∀ a b, |u₀ a - u₀ b| ≤ L * |a - b|)
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) {a b : ℝ} (hne : u₀ a ≠ u₀ b)
    (ht : 0 < t) (htm : t * m < 1) (hsel : IsHopfLaxSelection ψ t y)
    (hy : ∀ x, y (x + 1) = y x + 1) :
    HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => p) ∧
      ∃ F : ℝ, ∀ᶠ ℓ in 𝓝[>] 0,
        structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 4 ℓ /
          structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 2 ℓ ^ 2 ≤ F := by
  have hlip := fun x x' => hsel.lipschitz_velocity ht hψ hL hm htm x x'
  obtain ⟨x₁, hx0, hx1, hx⟩ : ∃ x₁ : ℝ, 0 ≤ x₁ ∧ x₁ ≤ 1 ∧
      hopfLaxVelocity t y 0 ≠ hopfLaxVelocity t y x₁ := by
    by_contra hcon
    have hconst : ∀ x₁ : ℝ, 0 ≤ x₁ → x₁ ≤ 1 →
        hopfLaxVelocity t y x₁ = hopfLaxVelocity t y 0 := by
      intro x₁ h0 h1
      by_contra hx
      exact hcon ⟨x₁, h0, h1, fun h => hx h.symm⟩
    have hper := hopfLaxVelocity_periodic (t := t) hy
    obtain ⟨c, hc⟩ : ∃ c, ∀ x : ℝ, hopfLaxVelocity t y x = c := by
      refine ⟨hopfLaxVelocity t y 0, fun x => ?_⟩
      have h2 := hper.int_mul ⌊x⌋ (Int.fract x)
      rw [mul_one, Int.fract_add_floor] at h2
      rw [h2]
      exact hconst _ (Int.fract_nonneg x) (Int.fract_lt_one x).le
    have hyx : ∀ x : ℝ, y x = x - c * t := fun x => by
      have h1 : (x - y x) / t = c := hc x
      have h2 := (div_eq_iff ht.ne').mp h1
      linarith
    have hu : ∀ z : ℝ, u₀ z = c := fun z => by
      have h1 := hsel.velocity_eq_initial hψ (z + c * t)
      rw [hyx (z + c * t), add_sub_cancel_right, hc] at h1
      exact h1.symm
    exact hne ((hu a).trans (hu b).symm)
  exact ⟨hasExponents_of_lipschitz hlip le_rfl hx0 hx1 hx, _,
    flatness_le_of_lipschitz hlip le_rfl hx0 hx1 hx⟩

/-! ### The change of exponents at the first shock time -/

/-- **Loss of semiconvexity at a point of strong compression.**  Let `t > 0`.  If `ψ' = u₀` and
`u₀` has the derivative `-k` at `y₀` with `k t > 1`, then the potential violates
`1/t`-semiconvexity at `y₀`: there is a step `s` with
`ψ (y₀ + s) + ψ (y₀ - s) - 2 ψ y₀ < -(s² / t)`. -/
theorem exists_second_difference_lt_of_hasDerivAt {ψ u₀ : ℝ → ℝ} {t k y₀ : ℝ}
    (hψ : ∀ z, HasDerivAt ψ (u₀ z) z) (hu : HasDerivAt u₀ (-k) y₀) (ht : 0 < t)
    (hkt : 1 < k * t) :
    ∃ s : ℝ, ψ (y₀ + s) + ψ (y₀ - s) - 2 * ψ y₀ < -(s ^ 2 / t) := by
  have hk : 1 / t < k := (div_lt_iff₀ ht).mpr hkt
  have hε : 0 < (k - 1 / t) / 2 := by linarith
  have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hu).def hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp ho
  have hH : ∀ s : ℝ, HasDerivAt (fun s => ψ (y₀ + s) + ψ (y₀ - s) - 2 * ψ y₀ + s ^ 2 / t)
      (u₀ (y₀ + s) - u₀ (y₀ - s) + 2 * s / t) s := fun s => by
    have h1 := (hψ (y₀ + s)).comp_const_add y₀ s
    have h2 := (hψ (y₀ - s)).comp_const_sub y₀ s
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / t) (2 * s / t) s := by
      have := ((hasDerivAt_id s).fun_pow 2).div_const t
      convert this using 1 <;> simp
    have h4 := ((h1.fun_add h2).sub_const (2 * ψ y₀)).fun_add h3
    exact h4
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope
    (fun s => ψ (y₀ + s) + ψ (y₀ - s) - 2 * ψ y₀ + s ^ 2 / t)
    (fun s => u₀ (y₀ + s) - u₀ (y₀ - s) + 2 * s / t) (half_pos hδ)
    (continuous_iff_continuousAt.mpr fun s => (hH s).continuousAt).continuousOn
    fun s _ => hH s
  have hξδ : ξ < δ := by linarith [hξ.2]
  have b1 := @hδb ξ (by rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; exact hξδ)
  have b2 := @hδb (-ξ) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hξ.1]; exact hξδ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_pos hξ.1] at b1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos hξ.1] at b2
  have c1 := (abs_le.mp b1).2
  have c2 := (abs_le.mp b2).1
  rw [show y₀ + -ξ = y₀ - ξ by ring] at c2
  have hneg : u₀ (y₀ + ξ) - u₀ (y₀ - ξ) + 2 * ξ / t < 0 := by
    have h5 : 2 * ξ / t = 2 * (ξ * (1 / t)) := by ring
    have h6 : 0 < ξ * (k - 1 / t) := mul_pos hξ.1 (sub_pos.mpr hk)
    rw [h5]
    nlinarith
  have hslope : u₀ (y₀ + ξ) - u₀ (y₀ - ξ) + 2 * ξ / t =
      ((ψ (y₀ + δ / 2) + ψ (y₀ - δ / 2) - 2 * ψ y₀ + (δ / 2) ^ 2 / t) -
        (ψ (y₀ + 0) + ψ (y₀ - 0) - 2 * ψ y₀ + (0 : ℝ) ^ 2 / t)) / (δ / 2 - 0) := hξe
  have h0 : ψ (y₀ + 0) + ψ (y₀ - 0) - 2 * ψ y₀ + (0 : ℝ) ^ 2 / t = 0 := by
    rw [add_zero, sub_zero]
    ring
  rw [h0, sub_zero, sub_zero] at hslope
  rw [hslope, div_lt_iff₀ (half_pos hδ), zero_mul] at hneg
  exact ⟨δ / 2, by linarith⟩

/-- **The exponents change at the breaking time.**  Let the initial potential `ψ` be bounded
and differentiable with derivative `u₀`, where `u₀` is Lipschitz, satisfies the one-sided bound
`u₀ b - u₀ a ≥ -m (b - a)` for `a ≤ b`, and attains the compression rate `m > 0` at some point,
`u₀' (y₀) = -m`.  Then, for every periodic Hopf–Lax velocity at a time `t > 0`:

* if `t < 1 / m`, the exponents are `ζ_p = p` for all `p ≥ 0`;
* if `t > 1 / m`, the exponents are `ζ_p = min p 1` for all `p ≥ 0`.

Here `1 / m` is the classical breaking time, the threshold for shock formation; only the orders
`p > 1` change.  `Intermittency.Burgers.BreakingTime` treats the time `t = 1 / m` itself, and
`burgers_before_breaking` and `burgers_bifractal_of_second_difference` give the flatness and the
flux. -/
theorem burgers_exponent_transition {ψ u₀ : ℝ → ℝ} {B L m y₀ t : ℝ} {y : ℝ → ℝ}
    (hψb : ∀ x, |ψ x| ≤ B) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z)
    (hL : ∀ a b, |u₀ a - u₀ b| ≤ L * |a - b|)
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (hm0 : 0 < m)
    (hy₀ : HasDerivAt u₀ (-m) y₀) (ht : 0 < t) (hsel : IsHopfLaxSelection ψ t y)
    (hy : ∀ x, y (x + 1) = y x + 1) :
    (t < 1 / m → HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => p)) ∧
      (1 / m < t →
        HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => min p 1)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b, hne⟩ : ∃ a b : ℝ, u₀ a ≠ u₀ b := by
      by_contra hcon
      have hconst : ∀ z, u₀ z = u₀ y₀ := fun z => by
        by_contra hz
        exact hcon ⟨z, y₀, hz⟩
      have hd : HasDerivAt u₀ 0 y₀ := by
        have hfun : u₀ = fun _ => u₀ y₀ := funext hconst
        rw [hfun]
        exact hasDerivAt_const y₀ (u₀ y₀)
      have := hy₀.unique hd
      linarith
    have htm : t * m < 1 := (lt_div_iff₀ hm0).mp h
    exact (burgers_before_breaking hψ hL hm hne ht htm hsel hy).1
  · have hkt : 1 < m * t := by
      have := (div_lt_iff₀ hm0).mp h
      linarith
    obtain ⟨s, hs⟩ := exists_second_difference_lt_of_hasDerivAt hψ hy₀ ht hkt
    exact (burgers_bifractal_of_second_difference hψb ht hs hsel hy).1

end Intermittency
