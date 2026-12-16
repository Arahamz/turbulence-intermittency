/-
Intermittency/Burgers/Sawtooth.lean

The sawtooth solution of the Burgers equation: the equation between the shocks, the shock
conditions, exact structure functions, energy decay and the exact third-order law.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.Oleinik

/-!
# Burgers turbulence IV: the sawtooth solution, computed exactly

The sawtooth `u (x, t) = (fract x - 1/2) / t`, `t > 0`, is the classical explicit example of a
Burgers flow with shocks.  This file verifies separately that it satisfies the equation
`u_t + u u_x = 0` in the classical sense between the shocks located at the integers
(`burgersSawtooth_pde`), and that the one-sided traces at the shocks satisfy the Rankine–Hugoniot
and Lax conditions (`burgersSawtooth_shock`).  No weak or entropy formulation is formalised, and
no initial-value statement is made (the formula is singular at `t = 0`).

Everything about its small-scale statistics can be computed in closed form:

* `sawtooth_structureFunction`: `S_p(ℓ) = (1 - ℓ) ℓ^p + ℓ (1 - ℓ)^p` for `0 < ℓ < 1`, for the
  profile `fract x - 1/2` (at time `t` the structure function is multiplied by `t^(-p)`);
* `sawtooth_hasScalingExponent`: `ζ_p = min p 1` (bifractal anomalous scaling);
* `burgersSawtooth_energy`, `burgersSawtooth_energy_decay`: the kinetic energy is
  `1 / (24 t²)` and, for `t > 0`, decays at the positive rate `ε(t) = 1 / (12 t³)` although the
  equation has no viscosity (classically the loss is attributed to the shocks; no local energy
  balance and no vanishing-viscosity limit is formalised here);
* `burgersSawtooth_third_moment`, `burgersSawtooth_flux_law`: for `t ≠ 0` and `0 < ℓ < 1`, the
  exact third-order law `∫ (δ_ℓ u)³ = -12 ε(t) ℓ (1 - ℓ)(1 - 2ℓ)`, the Burgers analogue of
  Kolmogorov's 4/5 law, and its small-scale limit;
* `sawtooth_flatness_tendsto_atTop`: the flatness of the increments blows up as `ℓ → 0`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-- The sawtooth profile `x ↦ fract x - 1/2`. -/
noncomputable def sawtooth (x : ℝ) : ℝ := Int.fract x - 1 / 2

theorem measurable_sawtooth : Measurable sawtooth := measurable_fract.sub_const _

theorem abs_sawtooth_le (x : ℝ) : |sawtooth x| ≤ 1 / 2 := by
  have h1 := Int.fract_nonneg x
  have h2 := Int.fract_lt_one x
  rw [sawtooth, abs_le]
  constructor <;> linarith

/-- The sawtooth is `1`-periodic. -/
theorem sawtooth_periodic : Function.Periodic sawtooth 1 := fun x => by
  simp [sawtooth, Int.fract_add_one]

/-- Oleinik's inequality for the sawtooth (with constant `1`). -/
theorem sawtooth_oleinik (x ℓ : ℝ) (hℓ : 0 ≤ ℓ) : sawtooth (x + ℓ) - sawtooth x ≤ 1 * ℓ := by
  have h : (⌊x⌋ : ℝ) ≤ ⌊x + ℓ⌋ := by
    exact_mod_cast Int.floor_le_floor (le_add_of_nonneg_right hℓ)
  have e1 := Int.self_sub_floor (x + ℓ)
  have e2 := Int.self_sub_floor x
  simp only [sawtooth]
  linarith

/-- The sawtooth has a quantitative downward jump at `x₀ = 1`: a uniform local drop of at least
`1/2` within distance `1/4` (the actual trace jump is `1`). -/
theorem sawtooth_hasShock : HasShock sawtooth 1 (1 / 2) (1 / 4) := by
  intro a b ha1 ha2 hb1 hb2
  have hfa : Int.fract a = a := Int.fract_eq_self.mpr ⟨by linarith, ha2⟩
  have hfb : Int.fract b = b - 1 := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, 1, by simp⟩
  simp only [sawtooth, hfa, hfb]
  linarith

theorem sawtooth_increment_left {ℓ x : ℝ} (hℓ0 : 0 ≤ ℓ) (hx0 : 0 ≤ x) (hx : x + ℓ < 1) :
    increment sawtooth ℓ x = ℓ := by
  have h1 : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, by linarith⟩
  have h2 : Int.fract (x + ℓ) = x + ℓ := Int.fract_eq_self.mpr ⟨by linarith, hx⟩
  simp only [increment, sawtooth, h1, h2]
  ring

theorem sawtooth_increment_right {ℓ x : ℝ} (hℓ1 : ℓ < 1) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hx : 1 ≤ x + ℓ) : increment sawtooth ℓ x = ℓ - 1 := by
  have h1 : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, hx1⟩
  have h2 : Int.fract (x + ℓ) = x + ℓ - 1 := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, 1, by simp⟩
  simp only [increment, sawtooth, h1, h2]
  ring

/-- **Exact statistics of the sawtooth increments.**  For every function `F` and `0 < ℓ < 1`,
`∫₀¹ F (δ_ℓ u) = (1 - ℓ) F(ℓ) + ℓ F(ℓ - 1)`: the increment equals `ℓ` with probability `1 - ℓ`
(no shock in between) and `ℓ - 1` with probability `ℓ` (a shock in between). -/
theorem integral_comp_increment_sawtooth (F : ℝ → ℝ) {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ∫ x in (0 : ℝ)..1, F (increment sawtooth ℓ x) = (1 - ℓ) * F ℓ + ℓ * F (ℓ - 1) := by
  have hA : EqOn (fun _ : ℝ => F ℓ) (fun x => F (increment sawtooth ℓ x)) (uIoo 0 (1 - ℓ)) := by
    intro x hx
    rw [uIoo_of_le (by linarith)] at hx
    simp only
    rw [sawtooth_increment_left hℓ0.le hx.1.le (by linarith [hx.2])]
  have hB : EqOn (fun _ : ℝ => F (ℓ - 1)) (fun x => F (increment sawtooth ℓ x))
      (uIoo (1 - ℓ) 1) := by
    intro x hx
    rw [uIoo_of_le (by linarith)] at hx
    simp only
    rw [sawtooth_increment_right hℓ1 (by linarith [hx.1]) hx.2 (by linarith [hx.1])]
  have hIA : IntervalIntegrable (fun x => F (increment sawtooth ℓ x)) volume 0 (1 - ℓ) :=
    intervalIntegrable_const.congr_uIoo hA
  have hIB : IntervalIntegrable (fun x => F (increment sawtooth ℓ x)) volume (1 - ℓ) 1 :=
    intervalIntegrable_const.congr_uIoo hB
  rw [← intervalIntegral.integral_add_adjacent_intervals hIA hIB,
    ← intervalIntegral.integral_congr_uIoo hA, ← intervalIntegral.integral_congr_uIoo hB]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Exact structure functions of the Burgers sawtooth**:
`S_p(ℓ) = (1 - ℓ) ℓ^p + ℓ (1 - ℓ)^p` for `0 < ℓ < 1` and every real order `p`. -/
theorem sawtooth_structureFunction {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) (p : ℝ) :
    structureFunction unitMeasure (increment sawtooth) p ℓ =
      (1 - ℓ) * ℓ ^ p + ℓ * (1 - ℓ) ^ p := by
  have h := integral_comp_increment_sawtooth (fun d => |d| ^ p) hℓ0 hℓ1
  rw [structureFunction_unit]
  simp only [increment] at h
  rw [h, abs_of_pos hℓ0, abs_of_neg (by linarith), neg_sub]

/-- **Bifractal scaling of the Burgers sawtooth**: `ζ_p = min p 1` for every `p ≥ 0`.
In particular `ζ_p = p` for `p ≤ 1` (the smooth ramps) and `ζ_p = 1` for `p ≥ 1` (the shocks). -/
theorem sawtooth_hasScalingExponent {p : ℝ} (hp : 0 ≤ p) :
    HasScalingExponent (structureFunction unitMeasure (increment sawtooth) p) (min p 1) := by
  rcases le_total p 1 with hp1 | hp1
  · rw [min_eq_left hp1]
    refine hasScalingExponent_of_bounds (c := 1 / 2) (C := 2) (by norm_num) ?_
    filter_upwards [eventually_lt_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] with ℓ hℓ
    rw [sawtooth_structureFunction hℓ.1 (by linarith [hℓ.2])]
    have hpos : 0 < ℓ ^ p := Real.rpow_pos_of_pos hℓ.1 p
    have h1 : (1 - ℓ) ^ p ≤ 1 := Real.rpow_le_one (by linarith [hℓ.2]) (by linarith [hℓ.1]) hp
    have h2 : 0 ≤ (1 - ℓ) ^ p := Real.rpow_nonneg (by linarith [hℓ.2]) p
    have h3 : ℓ ≤ ℓ ^ p := by
      have := Real.rpow_le_rpow_of_exponent_ge hℓ.1 (by linarith [hℓ.2]) hp1
      rwa [Real.rpow_one] at this
    constructor
    · nlinarith [mul_nonneg hℓ.1.le h2, hℓ.2]
    · nlinarith [mul_le_mul_of_nonneg_left h1 hℓ.1.le, hℓ.1]
  · rw [min_eq_right hp1]
    refine hasScalingExponent_of_bounds (c := (1 / 2 : ℝ) ^ p) (C := 2) (by positivity) ?_
    filter_upwards [eventually_lt_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] with ℓ hℓ
    rw [sawtooth_structureFunction hℓ.1 (by linarith [hℓ.2]), Real.rpow_one]
    have hpos : 0 < ℓ ^ p := Real.rpow_pos_of_pos hℓ.1 p
    have h1 : (1 - ℓ) ^ p ≤ 1 := Real.rpow_le_one (by linarith [hℓ.2]) (by linarith [hℓ.1]) hp
    have h2 : (1 / 2 : ℝ) ^ p ≤ (1 - ℓ) ^ p :=
      Real.rpow_le_rpow (by norm_num) (by linarith [hℓ.2]) hp
    have h3 : ℓ ^ p ≤ ℓ := by
      have := Real.rpow_le_rpow_of_exponent_ge hℓ.1 (by linarith [hℓ.2]) hp1
      rwa [Real.rpow_one] at this
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h2 hℓ.1.le, mul_nonneg (by linarith [hℓ.2] :
        (0 : ℝ) ≤ 1 - ℓ) hpos.le]
    · nlinarith [mul_le_mul_of_nonneg_left h1 hℓ.1.le, hℓ.1]

/-- The general theorem of `Intermittency.Burgers.Oleinik` applies to the sawtooth and recovers
`ζ_p = 1` for `p ≥ 1` from the entropy inequality and the shock alone. -/
theorem sawtooth_hasScalingExponent_one_of_oleinik {p : ℝ} (hp : 1 ≤ p) :
    HasScalingExponent (structureFunction unitMeasure (increment sawtooth) p) 1 :=
  hasScalingExponent_one_of_oleinik_shock measurable_sawtooth abs_sawtooth_le zero_le_one
    sawtooth_oleinik (by norm_num) (by norm_num) one_pos le_rfl sawtooth_hasShock hp

/-! ### The time-dependent solution, its energy and the exact flux law -/

/-- The sawtooth solution of the Burgers equation: `u (x, t) = (fract x - 1/2) / t`. -/
noncomputable def burgersSawtooth (t x : ℝ) : ℝ := sawtooth x / t

/-- The dissipation rate of the sawtooth solution, `ε(t) = 1 / (12 t³)`. -/
noncomputable def burgersDissipation (t : ℝ) : ℝ := 1 / (12 * t ^ 3)

/-- Between the shocks the sawtooth has slope `1`. -/
theorem hasDerivAt_sawtooth {x : ℝ} (hx : x ≠ ⌊x⌋) : HasDerivAt sawtooth 1 x := by
  have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm hx)
  have h2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hev : (fun y : ℝ => y - ⌊x⌋ - 1 / 2) =ᶠ[𝓝 x] sawtooth := by
    filter_upwards [Ioo_mem_nhds h1 h2] with y hy
    have hfl : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
    simp only [sawtooth]
    rw [← Int.self_sub_floor, hfl]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
  simpa using ((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ)).sub_const (1 / 2)

/-- **The sawtooth solves the Burgers equation classically between the shocks**:
`∂_t u + u ∂_x u = 0` at every non-integer `x` and every `t ≠ 0`. -/
theorem burgersSawtooth_pde {t x : ℝ} (ht : t ≠ 0) (hx : x ≠ ⌊x⌋) :
    ∃ ut ux : ℝ, HasDerivAt (fun s => burgersSawtooth s x) ut t ∧
      HasDerivAt (fun y => burgersSawtooth t y) ux x ∧ ut + burgersSawtooth t x * ux = 0 := by
  refine ⟨-(sawtooth x) / t ^ 2, 1 / t, ?_, ?_, ?_⟩
  · have h := (hasDerivAt_id t).inv ht
    have h' := h.const_mul (sawtooth x)
    simp only [id] at h'
    refine (h'.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Eventually.of_forall fun s => by simp [burgersSawtooth, div_eq_mul_inv]
    · ring
  · exact (hasDerivAt_sawtooth hx).div_const t
  · simp only [burgersSawtooth]
    field_simp
    ring

/-- **Rankine–Hugoniot and Lax conditions at the shocks.**  At every integer `n` the solution has
one-sided limits `u₋ = 1/(2t)` and `u₊ = -1/(2t)`; the shock is stationary, in agreement with the
Rankine–Hugoniot speed `(u₋ + u₊)/2 = 0`, and it is compressive, `u₊ < u₋`, for `t > 0`. -/
theorem burgersSawtooth_shock {t : ℝ} (ht : 0 < t) (n : ℤ) :
    Tendsto (burgersSawtooth t) (𝓝[<] (n : ℝ)) (𝓝 (1 / (2 * t))) ∧
      Tendsto (burgersSawtooth t) (𝓝[>] (n : ℝ)) (𝓝 (-(1 / (2 * t)))) ∧
      (1 / (2 * t) + -(1 / (2 * t))) / 2 = 0 ∧ -(1 / (2 * t)) < 1 / (2 * t) := by
  refine ⟨?_, ?_, by ring, ?_⟩
  · have h := ((tendsto_fract_left' (α := ℝ) n).sub_const (1 / 2)).div_const t
    refine h.congr' ?_ |>.trans (by rw [show (1 - 1 / 2 : ℝ) / t = 1 / (2 * t) by field_simp; ring])
    exact Eventually.of_forall fun x => rfl
  · have h := (((tendsto_fract_right' (α := ℝ) n).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)).sub_const (1 / 2)).div_const t
    refine h.congr' ?_ |>.trans
      (by rw [show (0 - 1 / 2 : ℝ) / t = -(1 / (2 * t)) by field_simp; ring])
    exact Eventually.of_forall fun x => rfl
  · have : 0 < 1 / (2 * t) := by positivity
    linarith

/-- The mean square of the sawtooth profile is `1/12`. -/
theorem integral_sawtooth_sq : ∫ x in (0 : ℝ)..1, sawtooth x ^ 2 = 1 / 12 := by
  have h : EqOn (fun x : ℝ => (x - 1 / 2) ^ 2) (fun x => sawtooth x ^ 2) (uIoo 0 1) := by
    intro x hx
    rw [uIoo_of_le zero_le_one] at hx
    have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩
    simp only [sawtooth, hf]
  rw [← intervalIntegral.integral_congr_uIoo h,
    intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) (1 / 2), integral_pow]
  norm_num

/-- **Energy of the sawtooth solution**: `E(t) = ½ ∫₀¹ u² dx = 1 / (24 t²)`. -/
theorem burgersSawtooth_energy (t : ℝ) :
    (1 / 2) * ∫ x in (0 : ℝ)..1, burgersSawtooth t x ^ 2 = 1 / (24 * t ^ 2) := by
  have h : ∀ x, burgersSawtooth t x ^ 2 = (1 / t ^ 2) * sawtooth x ^ 2 := fun x => by
    simp only [burgersSawtooth]
    ring
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_sawtooth_sq]
  ring

/-- The derivative of the closed-form energy: `d/dt [1 / (24 t²)] = -ε(t)` with
`ε(t) = 1 / (12 t³)`.  (See `burgersSawtooth_energy_decay` for the statement about the energy
integral at positive times.) -/
theorem burgersSawtooth_energy_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 / (24 * s ^ 2)) (-burgersDissipation t) t := by
  have h1 : HasDerivAt (fun s : ℝ => 24 * s ^ 2) (24 * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (24 : ℝ))
  have h2 := h1.inv (by positivity : (24 * t ^ 2 : ℝ) ≠ 0)
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall fun s => by simp [one_div]
  · simp only [burgersDissipation]
    field_simp
    ring

/-- **Inviscid energy decay of the sawtooth.**  For `t > 0` the rate `ε(t) = 1 / (12 t³)` is
positive, and the kinetic energy `½ ∫₀¹ u² dx` decreases at exactly this rate, although the
equation has no viscosity.  (Classically the loss is attributed to the shocks; no local energy
balance is formalised here.) -/
theorem burgersSawtooth_energy_decay {t : ℝ} (ht : 0 < t) :
    0 < burgersDissipation t ∧
      HasDerivAt (fun s => (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, burgersSawtooth s x ^ 2)
        (-burgersDissipation t) t := by
  refine ⟨by unfold burgersDissipation; positivity, ?_⟩
  refine (burgersSawtooth_energy_hasDerivAt ht.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  exact burgersSawtooth_energy s

/-- **The exact third-order law for the Burgers sawtooth**:
`∫₀¹ (δ_ℓ u)³ dx = -12 ε(t) ℓ (1 - ℓ)(1 - 2ℓ)`.  This is the Burgers analogue of Kolmogorov's
4/5 law, with the constant `12` in place of `4/5`. -/
theorem burgersSawtooth_third_moment {t ℓ : ℝ} (ht : t ≠ 0) (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    ∫ x in (0 : ℝ)..1, increment (burgersSawtooth t) ℓ x ^ 3 =
      -12 * burgersDissipation t * (ℓ * (1 - ℓ) * (1 - 2 * ℓ)) := by
  have h : ∀ x, increment (burgersSawtooth t) ℓ x ^ 3 =
      (1 / t ^ 3) * increment sawtooth ℓ x ^ 3 := fun x => by
    simp only [increment, burgersSawtooth]
    field_simp
  simp only [h]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_increment_sawtooth (fun d => d ^ 3) hℓ0 hℓ1]
  simp only [burgersDissipation]
  field_simp
  ring

/-- **The flux law in the limit of small scales**: `(1/ℓ) ∫₀¹ (δ_ℓ u)³ dx → -12 ε(t)`. -/
theorem burgersSawtooth_flux_law {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun ℓ => (∫ x in (0 : ℝ)..1, increment (burgersSawtooth t) ℓ x ^ 3) / ℓ) (𝓝[>] 0)
      (𝓝 (-12 * burgersDissipation t)) := by
  have hc : Tendsto (fun ℓ : ℝ => -12 * burgersDissipation t * ((1 - ℓ) * (1 - 2 * ℓ)))
      (𝓝[>] 0) (𝓝 (-12 * burgersDissipation t * ((1 - 0) * (1 - 2 * 0)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact (Continuous.tendsto (by fun_prop) 0)
  have hc' : Tendsto (fun ℓ : ℝ => -12 * burgersDissipation t * ((1 - ℓ) * (1 - 2 * ℓ)))
      (𝓝[>] 0) (𝓝 (-12 * burgersDissipation t)) := by
    simpa using hc
  refine hc'.congr' ?_
  filter_upwards [eventually_small] with ℓ hℓ
  rw [burgersSawtooth_third_moment ht hℓ.1 hℓ.2]
  have hne : ℓ ≠ 0 := hℓ.1.ne'
  field_simp

/-- **Intermittency of Burgers turbulence**: the flatness `S₄ / S₂²` of the sawtooth increments
tends to `+∞` as `ℓ → 0⁺`. -/
theorem sawtooth_flatness_tendsto_atTop :
    Tendsto (fun ℓ => structureFunction unitMeasure (increment sawtooth) 4 ℓ /
      structureFunction unitMeasure (increment sawtooth) 2 ℓ ^ 2) (𝓝[>] 0) atTop := by
  have h2 := sawtooth_hasScalingExponent (p := 2) (by norm_num)
  have h4 := sawtooth_hasScalingExponent (p := 4) (by norm_num)
  rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 2)] at h2
  rw [min_eq_right (by norm_num : (1 : ℝ) ≤ 4)] at h4
  have hpos : ∀ p : ℝ, ∀ᶠ ℓ in 𝓝[>] 0,
      0 < structureFunction unitMeasure (increment sawtooth) p ℓ := fun p => by
    filter_upwards [eventually_small] with ℓ hℓ
    rw [sawtooth_structureFunction hℓ.1 hℓ.2]
    have h1 : 0 < ℓ ^ p := Real.rpow_pos_of_pos hℓ.1 p
    have h2 : 0 < (1 - ℓ) ^ p := Real.rpow_pos_of_pos (by linarith [hℓ.2]) p
    have h3 : 0 < 1 - ℓ := by linarith [hℓ.2]
    exact add_pos (mul_pos h3 h1) (mul_pos hℓ.1 h2)
  exact flatness_tendsto_atTop h2 h4 (hpos 2) (hpos 4) (by norm_num)

end Intermittency
