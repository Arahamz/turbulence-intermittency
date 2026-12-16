/-
Intermittency/Burgers/BreakingTime.lean

Statistics of the periodic Hopf–Lax velocity on the two sides of the breaking time and at the
breaking time itself: flatness and signed third moment through the transition, and the shock that
degenerate compression produces at the breaking time.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.Breaking
public import Intermittency.Burgers.Preshock
public import Intermittency.Burgers.PreshockScaling

/-!
# The breaking time

* `burgers_transition_flatness`: the exponent transition of `burgers_exponent_transition`
  together with the flatness and the signed third moment.  Before the breaking time `1 / m` the
  flatness `S₄ / S₂²` stays bounded; after it the flatness tends to infinity and the signed third
  moment is at most `-c ℓ` at small separations.
* `burgers_breaking_of_degenerate_compression`: if the maximum compression `-m` of the initial
  velocity is attained on a whole interval, then every periodic Hopf–Lax velocity already has a
  shock at the breaking time, and hence the exponents `min p 1`, unbounded flatness and a signed
  third moment at most `-c ℓ`.
* `PreshockData.holder_exponent_one_third`: under nondegenerate compression the velocity at the
  breaking time is Hölder continuous with exponent `1/3` and with no larger exponent.
* `PreshockData.tendsto_volume_steep_gradient`: the length of the set in a period where the
  velocity gradient at the breaking time lies below `-g` is asymptotic to
  `2 ∑ᵢ (aᵢ / (3 g))^(3/2)` as `g → ∞`.
* `PreshockData.continuous_in_time`: the selected initial positions, the velocities and the
  structure functions at every fixed separation converge as the time tends to the breaking time.
* `PreshockData.structureFunctions_at_breaking`: the limits of the compensated structure
  functions, the signed third moment, the energy, the exponents `min p (1 + p / 3)` and the
  flatness of the velocity at the breaking time.
* `PreshockData.iterated_limits`: the two orders of the limits `ℓ → 0⁺` and `t → 1 / m` of
  `log S_p(ℓ, t) / log ℓ`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-- **Flatness and third moment through the breaking time.**  Under the hypotheses of
`burgers_exponent_transition`, every periodic Hopf–Lax velocity at a time `t < 1 / m` has the
exponents `p` and a flatness `S₄ / S₂²` that is bounded at small separations.  At a time
`t > 1 / m` it has the exponents `min p 1`, its flatness tends to infinity as `ℓ → 0⁺`, and its
signed third moment is at most `-c ℓ` at small separations, for some `c > 0`. -/
theorem burgers_transition_flatness {ψ u₀ : ℝ → ℝ} {B L m y₀ t : ℝ} {y : ℝ → ℝ}
    (hψb : ∀ x, |ψ x| ≤ B) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z)
    (hL : ∀ a b, |u₀ a - u₀ b| ≤ L * |a - b|)
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (hm0 : 0 < m)
    (hy₀ : HasDerivAt u₀ (-m) y₀) (ht : 0 < t) (hsel : IsHopfLaxSelection ψ t y)
    (hy : ∀ x, y (x + 1) = y x + 1) :
    (t < 1 / m →
      HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => p) ∧
        ∃ F : ℝ, ∀ᶠ ℓ in 𝓝[>] 0,
          structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 4 ℓ /
            structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 2 ℓ ^ 2 ≤ F) ∧
      (1 / m < t →
        HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => min p 1) ∧
          Tendsto (fun ℓ => structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 4 ℓ /
            structureFunction unitMeasure (increment (hopfLaxVelocity t y)) 2 ℓ ^ 2)
            (𝓝[>] 0) atTop ∧
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ ℓ in 𝓝[>] 0,
            ∫ x, increment (hopfLaxVelocity t y) ℓ x ^ 3 ∂unitMeasure ≤ -(c * ℓ)) := by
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
    exact burgers_before_breaking hψ hL hm hne ht htm hsel hy
  · have hkt : 1 < m * t := by
      have := (div_lt_iff₀ hm0).mp h
      linarith
    obtain ⟨s, hs⟩ := exists_second_difference_lt_of_hasDerivAt hψ hy₀ ht hkt
    exact burgers_bifractal_of_second_difference hψb ht hs hsel hy

/-- **Degenerate compression: a shock at the breaking time.**  Let the bounded initial potential
`ψ` have the derivative `u₀`, let `m > 0` bound the compression,
`u₀ s' - u₀ s ≥ -m (s' - s)` for `s ≤ s'`, and suppose that the maximum compression is attained
on an interval: `u₀ s = u₀ a - m (s - a)` for `s ∈ [a, b]` with `a < b`.  Then every periodic
Hopf–Lax velocity at the breaking time `1 / m` has the exponents `min p 1` for all `p ≥ 0`, its
flatness tends to infinity, and its signed third moment is at most `-c ℓ` at small separations,
for some `c > 0`. -/
theorem burgers_breaking_of_degenerate_compression {ψ u₀ : ℝ → ℝ} {B m a b : ℝ} {y : ℝ → ℝ}
    (hψb : ∀ x, |ψ x| ≤ B) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z) (hm0 : 0 < m)
    (hm : ∀ s s', s ≤ s' → -(m * (s' - s)) ≤ u₀ s' - u₀ s) (hab : a < b)
    (hlin : ∀ s ∈ Icc a b, u₀ s = u₀ a - m * (s - a))
    (hsel : IsHopfLaxSelection ψ (1 / m) y) (hy : ∀ x, y (x + 1) = y x + 1) :
    HasExponents unitMeasure (increment (hopfLaxVelocity (1 / m) y)) (fun p => min p 1) ∧
      Tendsto (fun ℓ => structureFunction unitMeasure (increment (hopfLaxVelocity (1 / m) y)) 4 ℓ /
        structureFunction unitMeasure (increment (hopfLaxVelocity (1 / m) y)) 2 ℓ ^ 2)
        (𝓝[>] 0) atTop ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ ℓ in 𝓝[>] 0,
        ∫ x, increment (hopfLaxVelocity (1 / m) y) ℓ x ^ 3 ∂unitMeasure ≤ -(c * ℓ) := by
  have ht : 0 < 1 / m := by positivity
  have hchar := hsel.characteristic_eq_at_breaking hψ hm0
  have hconst := (burgers_shock_of_degenerate_compression hψ hm0 hm hab hlin hsel).1
  -- a selected initial position strictly inside `(a, b)` can only come from the point `x₀`
  have hmiss : ∀ x, a < y x → y x < b → x = a + u₀ a / m := fun x h1 h2 =>
    (hchar x).symm.trans (hconst (y x) ⟨h1.le, h2.le⟩)
  obtain ⟨z, hza, hzb, hzne⟩ : ∃ z, a < z ∧ z < b ∧ z ≠ y (a + u₀ a / m) := by
    by_cases h : y (a + u₀ a / m) = (a + b) / 2
    · refine ⟨(3 * a + b) / 4, by linarith, by linarith, ?_⟩
      rw [h]
      intro h'
      linarith
    · exact ⟨(a + b) / 2, by linarith, by linarith, fun h' => h h'.symm⟩
  have hne : ∀ x, y x ≠ z := by
    intro x hx
    have hxx : x = a + u₀ a / m := hmiss x (by rw [hx]; exact hza) (by rw [hx]; exact hzb)
    apply hzne
    rw [← hx, hxx]
  obtain ⟨x₁, J, r, h0, h1, hJ, hr, hshock⟩ := hsel.exists_hasShock_of_forall_ne ht hy hne
  exact burgers_bifractal_of_shock hψb ht hsel hy h0 h1 hJ hr hshock

/-- **The Hölder exponent at the breaking time is exactly `1/3`.**  Under nondegenerate
compression the velocity at the breaking time is Hölder continuous with exponent `1/3` on the
whole line, and it is Hölder continuous with no exponent `α > 1/3`. -/
theorem PreshockData.holder_exponent_one_third {ψ : ℝ → ℝ} {m : ℝ} (h : PreshockData ψ m) :
    (∃ K, ∀ y y', |breakingVelocity ψ m y - breakingVelocity ψ m y'| ≤
        K * |y - y'| ^ (1 / 3 : ℝ)) ∧
      ∀ α : ℝ, 1 / 3 < α → ¬ ∃ K, ∀ y y',
        |breakingVelocity ψ m y - breakingVelocity ψ m y'| ≤ K * |y - y'| ^ α := by
  obtain ⟨N, y, hN, -, -, -, hcr⟩ := breakingVelocity_cubeRootProfile h
  exact hcr.holder_exponent_one_third hN

/-- **Steep gradients at the breaking time.**  Under nondegenerate compression, let `p` enumerate
the points of maximum compression in `[0, 1)`.  As `g → ∞`, the length of the set of `x ∈ [0, 1)`
at which the velocity gradient at the breaking time is below `-g` is asymptotic to
`2 ∑ᵢ (aᵢ / (3 g))^(3/2)`, with `aᵢ = (m⁴ / bᵢ)^(1/3)` and `bᵢ = ψ⁗(pᵢ) / 6`. -/
theorem PreshockData.tendsto_volume_steep_gradient {ψ : ℝ → ℝ} {m : ℝ} (h : PreshockData ψ m)
    {N : ℕ} {p : Fin N → ℝ} (hp : Function.Injective p)
    (hmem : ∀ i, p i ∈ Ico 0 1 ∧ iteratedDeriv 2 ψ (p i) = -m)
    (hall : ∀ z ∈ Ico (0 : ℝ) 1, iteratedDeriv 2 ψ z = -m → ∃ i, p i = z) :
    Tendsto (fun g => (volume {x ∈ Ico (0 : ℝ) 1 | deriv (breakingVelocity ψ m) x < -g}).toReal /
      (2 * ∑ i, ((m ^ 4 / (iteratedDeriv 4 ψ (p i) / 6)) ^ (1 / 3 : ℝ) / (3 * g)) ^ (3 / 2 : ℝ)))
      atTop (𝓝 1) := by
  obtain ⟨z, hz⟩ := h.nonempty_minPoints
  obtain ⟨i, -⟩ := hall z hz.1 hz.2
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  exact (h.cubeRootProfile hp hmem hall).tendsto_volume_steep_gradient hN

/-- **Continuity in time at the breaking time.**  Under nondegenerate compression, let `Y t` be
a Hopf–Lax selection at every time `t > 0`.  As `t` tends to the breaking time `1 / m`, the
selected initial positions converge to `F⁻¹ x`, the velocities converge to the velocity at the
breaking time, and for every order `p ≥ 0` and separation `ℓ` the structure function `S_p(ℓ, t)`
converges to the structure function of the velocity at the breaking time. -/
theorem PreshockData.continuous_in_time {ψ : ℝ → ℝ} {m : ℝ} (h : PreshockData ψ m)
    {Y : ℝ → ℝ → ℝ} (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t)) :
    (∀ x, Tendsto (fun t => Y t x) (𝓝 (1 / m)) (𝓝 (breakingInv ψ m x))) ∧
      (∀ x, Tendsto (fun t => hopfLaxVelocity t (Y t) x) (𝓝 (1 / m))
        (𝓝 (breakingVelocity ψ m x))) ∧
      ∀ p ℓ : ℝ, 0 ≤ p →
        Tendsto (fun t => structureFunction unitMeasure (increment (hopfLaxVelocity t (Y t))) p ℓ)
          (𝓝 (1 / m))
          (𝓝 (structureFunction unitMeasure (increment (breakingVelocity ψ m)) p ℓ)) := by
  have hψc : Continuous ψ := h.contDiff.continuous
  obtain ⟨B, hB⟩ := exists_abs_le_of_periodic hψc h.periodic
  have ht : 0 < 1 / m := by
    have := h.pos
    positivity
  have huniq : ∀ x z, (∀ w, ψ z + (x - z) ^ 2 / (2 * (1 / m)) ≤ ψ w + (x - w) ^ 2 / (2 * (1 / m))) →
      z = breakingInv ψ m x := fun _ _ hz => h.eq_breakingInv_of_isMin hz
  have hc := burgers_continuous_in_time_of_unique hψc hB ht huniq hY
  rw [h.hopfLaxVelocity_breakingInv] at hc
  exact hc

/-- The hypotheses of `burgers_exponent_transition` hold for smooth periodic data: the potential
is bounded, its derivative is Lipschitz, the compression is at most `m`, and the maximum
compression `-m` is attained. -/
theorem PreshockData.transition_hypotheses {ψ : ℝ → ℝ} {m : ℝ} (h : PreshockData ψ m) :
    (∃ B, ∀ x, |ψ x| ≤ B) ∧ (∃ L, ∀ a b, |deriv ψ a - deriv ψ b| ≤ L * |a - b|) ∧
      (∀ a b, a ≤ b → -(m * (b - a)) ≤ deriv ψ b - deriv ψ a) ∧
      ∃ y₀, HasDerivAt (deriv ψ) (-m) y₀ := by
  refine ⟨exists_abs_le_of_periodic h.contDiff.continuous h.periodic, ?_, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := exists_abs_le_of_periodic h.continuous_iteratedDeriv_two
      (Preshock.periodic_iteratedDeriv h.periodic 2)
    refine ⟨L, fun a b => ?_⟩
    have hb := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv ψ) (C := L)
      (fun x _ => (h.hasDerivAt_deriv x).differentiableAt)
      (fun x _ => by rw [(h.hasDerivAt_deriv x).deriv, Real.norm_eq_abs]; exact hL x)
      (mem_univ b) (mem_univ a)
    simpa only [Real.norm_eq_abs] using hb
  · have hmono : Monotone (fun y => deriv ψ y + m * y) := by
      refine monotone_of_hasDerivAt_nonneg (f' := fun y => iteratedDeriv 2 ψ y + m)
        (fun y => ?_) (fun y => ?_)
      · convert (h.hasDerivAt_deriv y).add ((hasDerivAt_id' y).const_mul m) using 1
        ring
      · simp only [Pi.zero_apply]
        linarith [h.le y]
    intro a b hab
    have h1 := hmono hab
    simp only at h1
    nlinarith
  · obtain ⟨z, hz⟩ := h.nonempty_minPoints
    refine ⟨z, ?_⟩
    rw [← hz.2]
    exact h.hasDerivAt_deriv z

/-- **The velocity at the breaking time has the exponents `min p (1 + p / 3)`.** -/
theorem PreshockData.hasExponents {ψ : ℝ → ℝ} {m : ℝ} (h : PreshockData ψ m) :
    HasExponents unitMeasure (increment (breakingVelocity ψ m)) (fun p => min p (1 + p / 3)) := by
  obtain ⟨N, y, hN, -, -, -, hcr⟩ := breakingVelocity_cubeRootProfile h
  exact hcr.hasExponents hN

/-- **Structure functions at the breaking time.**  Under nondegenerate compression, let `p`
enumerate the points of maximum compression in `[0, 1)` and let `aᵢ = (m⁴ / bᵢ)^(1/3)` with
`bᵢ = ψ⁗(pᵢ) / 6`.  The velocity `u` at the breaking time satisfies, as `ℓ → 0⁺`:
`S_q(ℓ) / ℓ^q → ∫₀¹ |u_x|^q > 0` for `0 ≤ q < 3/2`;
`S_{3/2}(ℓ) / (ℓ^{3/2} |log ℓ|) → 2 ∑ᵢ (aᵢ / 3)^{3/2}`;
`S_q(ℓ) / ℓ^{1 + q/3} → I_q ∑ᵢ aᵢ^q` for `q > 3/2`;
`ℓ⁻² ∫₀¹ (δ_ℓ u)³ → -I₃ ∑ᵢ aᵢ³`.  The energy equals its initial value, the increments have the
exponents `min q (1 + q / 3)`, and `ℓ S₄ / S₂²` tends to `I₄ ∑ᵢ aᵢ⁴ / (I₂ ∑ᵢ aᵢ²)²`. -/
theorem PreshockData.structureFunctions_at_breaking {ψ : ℝ → ℝ} {m : ℝ} (h : PreshockData ψ m)
    {N : ℕ} {p : Fin N → ℝ} (hp : Function.Injective p)
    (hmem : ∀ i, p i ∈ Ico 0 1 ∧ iteratedDeriv 2 ψ (p i) = -m)
    (hall : ∀ z ∈ Ico (0 : ℝ) 1, iteratedDeriv 2 ψ z = -m → ∃ i, p i = z)
    {a : Fin N → ℝ} (ha : ∀ i, a i = (m ^ 4 / (iteratedDeriv 4 ψ (p i) / 6)) ^ (1 / 3 : ℝ)) :
    (∀ q, 0 ≤ q → q < 3 / 2 →
      Tendsto (fun ℓ => structureFunction unitMeasure (increment (breakingVelocity ψ m)) q ℓ /
        ℓ ^ q) (𝓝[>] 0) (𝓝 (∫ y in (0 : ℝ)..1, |deriv (breakingVelocity ψ m) y| ^ q)) ∧
      0 < ∫ y in (0 : ℝ)..1, |deriv (breakingVelocity ψ m) y| ^ q) ∧
    Tendsto (fun ℓ => structureFunction unitMeasure (increment (breakingVelocity ψ m)) (3 / 2) ℓ /
        (ℓ ^ (3 / 2 : ℝ) * |Real.log ℓ|)) (𝓝[>] 0) (𝓝 (2 * ∑ i, (a i / 3) ^ (3 / 2 : ℝ))) ∧
    (∀ q, 3 / 2 < q →
      Tendsto (fun ℓ => structureFunction unitMeasure (increment (breakingVelocity ψ m)) q ℓ /
        ℓ ^ (1 + q / 3)) (𝓝[>] 0) (𝓝 (cubeRootIntegral q * ∑ i, a i ^ q))) ∧
    Tendsto (fun ℓ => (∫ y in (0 : ℝ)..1,
        (breakingVelocity ψ m (y + ℓ) - breakingVelocity ψ m y) ^ 3) / ℓ ^ 2) (𝓝[>] 0)
      (𝓝 (-(cubeRootIntegral 3 * ∑ i, a i ^ 3))) ∧
    (∫ x in (0 : ℝ)..1, breakingVelocity ψ m x ^ 2) = ∫ y in (0 : ℝ)..1, deriv ψ y ^ 2 ∧
    HasExponents unitMeasure (increment (breakingVelocity ψ m)) (fun q => min q (1 + q / 3)) ∧
    Tendsto (fun ℓ => ℓ * structureFunction unitMeasure (increment (breakingVelocity ψ m)) 4 ℓ /
        structureFunction unitMeasure (increment (breakingVelocity ψ m)) 2 ℓ ^ 2) (𝓝[>] 0)
      (𝓝 (cubeRootIntegral 4 * (∑ i, a i ^ 4) / (cubeRootIntegral 2 * ∑ i, a i ^ 2) ^ 2)) := by
  have hae : a = fun i => (m ^ 4 / (iteratedDeriv 4 ψ (p i) / 6)) ^ (1 / 3 : ℝ) := funext ha
  subst hae
  have hcr := h.cubeRootProfile hp hmem hall
  obtain ⟨z, hz⟩ := h.nonempty_minPoints
  obtain ⟨i, -⟩ := hall z hz.1 hz.2
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  exact ⟨fun q hq0 hq => ⟨hcr.tendsto_structureFunction_div_rpow hq0 hq,
      hcr.integral_abs_deriv_rpow_pos hN hq0 hq⟩,
    hcr.tendsto_structureFunction_three_halves,
    fun q hq => hcr.tendsto_structureFunction_div_rpow_of_lt hq,
    hcr.tendsto_integral_increment_cube, h.integral_breakingVelocity_sq,
    hcr.hasExponents hN, hcr.tendsto_mul_flatness hN⟩

/-- **Iterated limits at the breaking time.**  Under nondegenerate compression, let `Y t` be a
periodic Hopf–Lax selection at every time `t > 0`, let `p > 0`, and write
`Q(ℓ, t) = log S_p(ℓ, t) / log ℓ`.  For every time `t` before the breaking time `1 / m`,
`Q(ℓ, t) → p` as `ℓ → 0⁺`; for every later time, `Q(ℓ, t) → min p 1`.  In the other order, for
every small separation `ℓ` the quotient `Q(ℓ, t)` tends to its value `Q(ℓ, 1 / m)` at the breaking
time as `t → 1 / m`, and these values tend to `min p (1 + p / 3)` as `ℓ → 0⁺`. -/
theorem PreshockData.iterated_limits {ψ : ℝ → ℝ} {m : ℝ} (h : PreshockData ψ m)
    {Y : ℝ → ℝ → ℝ} (hY : ∀ t, 0 < t → IsHopfLaxSelection ψ t (Y t))
    (hYp : ∀ t x, Y t (x + 1) = Y t x + 1) {p : ℝ} (hp : 0 < p) :
    (∀ t, 0 < t → t < 1 / m →
      Tendsto (fun ℓ => Real.log (structureFunction unitMeasure
        (increment (hopfLaxVelocity t (Y t))) p ℓ) / Real.log ℓ) (𝓝[>] 0) (𝓝 p)) ∧
    (∀ t, 1 / m < t →
      Tendsto (fun ℓ => Real.log (structureFunction unitMeasure
        (increment (hopfLaxVelocity t (Y t))) p ℓ) / Real.log ℓ) (𝓝[>] 0) (𝓝 (min p 1))) ∧
    (∀ᶠ ℓ in 𝓝[>] 0,
      Tendsto (fun t => Real.log (structureFunction unitMeasure
        (increment (hopfLaxVelocity t (Y t))) p ℓ) / Real.log ℓ) (𝓝 (1 / m))
        (𝓝 (Real.log (structureFunction unitMeasure (increment (breakingVelocity ψ m)) p ℓ) /
          Real.log ℓ))) ∧
    Tendsto (fun ℓ => Real.log (structureFunction unitMeasure
        (increment (breakingVelocity ψ m)) p ℓ) / Real.log ℓ) (𝓝[>] 0)
      (𝓝 (min p (1 + p / 3))) := by
  obtain ⟨⟨B, hB⟩, ⟨L, hL⟩, hm, ⟨y₀, hy₀⟩⟩ := h.transition_hypotheses
  have hm0 := h.pos
  have hlim := h.hasExponents.exponent p hp.le
  refine ⟨fun t ht htm => ?_, fun t htm => ?_, ?_, hlim⟩
  · exact ((burgers_transition_flatness hB (h.hasDerivAt) hL hm hm0 hy₀ ht (hY t ht)
      (hYp t)).1 htm).1.exponent p hp.le
  · have ht : 0 < t := lt_trans (by positivity) htm
    exact ((burgers_transition_flatness hB (h.hasDerivAt) hL hm hm0 hy₀ ht (hY t ht)
      (hYp t)).2 htm).1.exponent p hp.le
  · have hpos : (0 : ℝ) < min p (1 + p / 3) := lt_min hp (by positivity)
    filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with ℓ hℓ
    have hS : 0 < structureFunction unitMeasure (increment (breakingVelocity ψ m)) p ℓ := by
      rcases (structureFunction_nonneg (μ := unitMeasure) (increment (breakingVelocity ψ m)) p
        ℓ).lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, Real.log_zero, zero_div] at hℓ
        exact absurd hℓ (lt_irrefl 0)
    exact (((h.continuous_in_time hY).2.2 p ℓ hp.le).log hS.ne').div_const _

end Intermittency
