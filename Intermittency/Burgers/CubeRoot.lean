/-
Intermittency/Burgers/CubeRoot.lean

Periodic velocity profiles with finitely many cube-root singularities in a period: the real cube
root and the hypotheses shared by the analysis of the velocity at the breaking time.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib

/-!
# Cube-root singularities

At the breaking time of a smooth periodic Burgers velocity with nondegenerate points of maximum
compression, the velocity is continuous and has a cube-root singularity at each preshock.  This
file fixes the real cube root `cbrt` and the structure `CubeRootProfile`, which collects the
properties of such a velocity that the scaling analysis uses:

* `u` is continuous and `1`-periodic, and continuously differentiable away from the points
  `x i + k` (`k ∈ ℤ`);
* `u` is the integral of its derivative on every bounded interval;
* near each `x i`, `u (x i + r) - u (x i) ∼ -a i · cbrt r` and
  `u' (x i + r) ∼ -(a i / 3) |r|^(-2/3)`;
* uniform bounds: `|u'(x i + r)| ≤ C |r|^(-2/3)` and a Hölder bound of exponent `1/3` near each
  singular point, and `|u'| ≤ C` away from them.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-- The real cube root, odd and increasing: `cbrt r = r ^ (1/3)` for `r ≥ 0` and
`cbrt r = -((-r) ^ (1/3))` for `r < 0`. -/
noncomputable def cbrt (r : ℝ) : ℝ :=
  if 0 ≤ r then r ^ (1 / 3 : ℝ) else -((-r) ^ (1 / 3 : ℝ))

/-- A continuous `1`-periodic velocity profile `u` with `N` cube-root singularities in a period,
at the points `x i` (distinct modulo `1`), with coefficients `a i > 0`. -/
structure CubeRootProfile {N : ℕ} (u : ℝ → ℝ) (x a : Fin N → ℝ) : Prop where
  /-- The profile is `1`-periodic. -/
  periodic : Function.Periodic u 1
  /-- The profile is continuous. -/
  continuous : Continuous u
  /-- The coefficients of the singularities are positive. -/
  a_pos : ∀ i, 0 < a i
  /-- Away from the points `x i + k` the profile is differentiable. -/
  differentiableAt : ∀ y, (∀ i (k : ℤ), y ≠ x i + k) → DifferentiableAt ℝ u y
  /-- Away from the points `x i + k` the derivative is continuous. -/
  continuousAt_deriv : ∀ y, (∀ i (k : ℤ), y ≠ x i + k) → ContinuousAt (deriv u) y
  /-- The derivative is integrable on every bounded interval. -/
  intervalIntegrable_deriv : ∀ s t, IntervalIntegrable (deriv u) volume s t
  /-- The profile is the integral of its derivative. -/
  integral_deriv : ∀ s t, ∫ y in s..t, deriv u y = u t - u s
  /-- The cube-root law of the profile at each singular point. -/
  tendsto_increment : ∀ i,
    Tendsto (fun r => (u (x i + r) - u (x i)) / (-a i * cbrt r)) (𝓝[≠] 0) (𝓝 1)
  /-- The law `u' ∼ -(a / 3) |r|^(-2/3)` of the derivative at each singular point. -/
  tendsto_deriv : ∀ i,
    Tendsto (fun r => deriv u (x i + r) / (-(a i / 3) * |r| ^ (-(2 / 3) : ℝ))) (𝓝[≠] 0) (𝓝 1)
  /-- Uniform bounds near and away from the singular points. -/
  bounds : ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    (∀ i j (k : ℤ), (i ≠ j ∨ k ≠ 0) → 4 * δ < |x i + k - x j|) ∧
    (∀ i r, 0 < |r| → |r| ≤ 2 * δ → |deriv u (x i + r)| ≤ C * |r| ^ (-(2 / 3) : ℝ)) ∧
    (∀ i y y', |y - x i| ≤ 2 * δ → |y' - x i| ≤ 2 * δ →
      |u y - u y'| ≤ 6 * C * |y - y'| ^ (1 / 3 : ℝ)) ∧
    (∀ y, (∀ i (k : ℤ), δ / 2 ≤ |y - (x i + k)|) → |deriv u y| ≤ C)

end Intermittency
