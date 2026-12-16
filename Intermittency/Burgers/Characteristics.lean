/-
Intermittency/Burgers/Characteristics.lean

The Burgers solution before the breaking time: the characteristic map is strictly increasing,
every point has a single Hopf--Lax foot, the velocity gradient along a characteristic is
`u₀' / (1 + t u₀')`, and for smooth periodic data the exponents change at `1 / max (-u₀')`.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.ShockFormation

/-!
# Burgers characteristics before the breaking time

Let the initial potential `ψ` be differentiable with derivative `u₀` (the initial velocity), and
let `u₀` satisfy the one-sided bound `u₀ b - u₀ a ≥ -m (b - a)` for `a ≤ b`.  Along the
characteristic from `y` the fluid particle is at `y + t u₀ y` at time `t`.  Before the breaking
time, `t m < 1`, the characteristics do not cross, and the Hopf–Lax solution is the classical
solution obtained by following them.

* `characteristic_sub_ge`, `strictMono_characteristic`: for `t ≥ 0` the characteristic map
  `X y = y + t u₀ y` satisfies `X b - X a ≥ (1 - t m) (b - a)` for `a ≤ b`; for `t m < 1` it is
  strictly increasing.
* `eq_characteristic_of_isMinimiser`: a global minimiser `z` of the Hopf–Lax functional at `x`
  lies on a characteristic through `x`, `x = z + t u₀ z`.
* `eq_of_isMinimiser`, `IsHopfLaxSelection.eq_of_lt_breaking`: for `0 < t` and `t m < 1` the
  minimiser is unique, and so is the Hopf–Lax selection.
* `IsHopfLaxSelection.characteristic_eq`, `IsHopfLaxSelection.eq_of_characteristic`,
  `IsHopfLaxSelection.continuous_of_lt_breaking`: the selection is the inverse of the
  characteristic map, and it is continuous.
* `IsHopfLaxSelection.hasDerivAt_velocity`: if `u₀` has the derivative `d` at `y₀`, the velocity
  at time `t` has the derivative `d / (1 + t d)` at the point `y₀ + t u₀ y₀` of the
  characteristic from `y₀` (`1 + t d ≥ 1 - t m > 0`).
* `IsHopfLaxSelection.hasDerivAt_velocity_of_max_compression`,
  `tendsto_max_compression_gradient`: at a point of maximum compression, `d = -m`, the gradient
  `-m / (1 - t m)` tends to `-∞` as `t` increases to the breaking time `1 / m`.
* `exists_max_compression`, `smooth_exponent_transition`: for a `C²` non-trivial `1`-periodic
  potential the maximum compression `m = -min u₀'` is positive and attained, the hypotheses of
  `burgers_exponent_transition` hold, and the exponents of every periodic Hopf–Lax velocity are
  `ζ_p = p` before `1 / m` and `ζ_p = min p 1` after it.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### The characteristic map -/

/-- **Characteristics separate before the breaking time.**  If `u₀ b - u₀ a ≥ -m (b - a)` for
`a ≤ b` and `t ≥ 0`, the characteristic map `X y = y + t u₀ y` satisfies
`X b - X a ≥ (1 - t m) (b - a)` for `a ≤ b`. -/
theorem characteristic_sub_ge {u₀ : ℝ → ℝ} {m t : ℝ}
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (ht : 0 ≤ t) {a b : ℝ} (hab : a ≤ b) :
    (1 - t * m) * (b - a) ≤ (b + t * u₀ b) - (a + t * u₀ a) := by
  have h := mul_le_mul_of_nonneg_left (hm a b hab) ht
  linarith

/-- **The characteristic map is strictly increasing before the breaking time**, `t m < 1`. -/
theorem strictMono_characteristic {u₀ : ℝ → ℝ} {m t : ℝ}
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (ht : 0 ≤ t) (htm : t * m < 1) :
    StrictMono fun y => y + t * u₀ y := by
  intro a b hab
  have h := characteristic_sub_ge hm ht hab.le
  have hpos : 0 < (1 - t * m) * (b - a) := mul_pos (by linarith) (by linarith)
  show a + t * u₀ a < b + t * u₀ b
  linarith

/-! ### A single foot -/

/-- **A minimiser lies on a characteristic.**  If `ψ' = u₀` and `z` is a global minimiser of the
Hopf–Lax functional `w ↦ ψ w + (x - w)² / (2 t)`, `t ≠ 0`, then `x = z + t u₀ z`. -/
theorem eq_characteristic_of_isMinimiser {ψ u₀ : ℝ → ℝ} {t x z : ℝ}
    (hψ : ∀ z, HasDerivAt ψ (u₀ z) z) (ht : t ≠ 0)
    (hz : ∀ w, ψ z + (x - z) ^ 2 / (2 * t) ≤ ψ w + (x - w) ^ 2 / (2 * t)) :
    x = z + t * u₀ z := by
  have h2 : HasDerivAt (fun w : ℝ => (x - w) ^ 2) (-(2 * (x - z))) z := by
    have := ((hasDerivAt_id z).const_sub x).fun_pow 2
    convert this using 1 <;> simp
  have h3 := (hψ z).fun_add (h2.div_const (2 * t))
  have h1 : HasDerivAt (fun w : ℝ => ψ w + (x - w) ^ 2 / (2 * t)) (u₀ z - (x - z) / t) z := by
    convert h3 using 1
    rw [neg_div, ← sub_eq_add_neg, mul_div_mul_left _ _ two_ne_zero]
  have hmin : IsLocalMin (fun w : ℝ => ψ w + (x - w) ^ 2 / (2 * t)) z :=
    Eventually.of_forall fun w => hz w
  have h4 := hmin.hasDerivAt_eq_zero h1
  have h5 : (x - z) / t = u₀ z := by linarith
  rw [div_eq_iff ht] at h5
  linarith

/-- **A single foot before the breaking time.**  Let `ψ' = u₀` with `u₀ b - u₀ a ≥ -m (b - a)`
for `a ≤ b`, and let `0 < t` with `t m < 1`.  Then any two global minimisers of the Hopf–Lax
functional `w ↦ ψ w + (x - w)² / (2 t)` are equal. -/
theorem eq_of_isMinimiser {ψ u₀ : ℝ → ℝ} {m t x z₁ z₂ : ℝ} (hψ : ∀ z, HasDerivAt ψ (u₀ z) z)
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (ht : 0 < t) (htm : t * m < 1)
    (h₁ : ∀ w, ψ z₁ + (x - z₁) ^ 2 / (2 * t) ≤ ψ w + (x - w) ^ 2 / (2 * t))
    (h₂ : ∀ w, ψ z₂ + (x - z₂) ^ 2 / (2 * t) ≤ ψ w + (x - w) ^ 2 / (2 * t)) : z₁ = z₂ :=
  (strictMono_characteristic hm ht.le htm).injective
    ((eq_characteristic_of_isMinimiser hψ ht.ne' h₁).symm.trans
      (eq_characteristic_of_isMinimiser hψ ht.ne' h₂))

/-- **The Hopf–Lax selection is unique before the breaking time**: under the hypotheses of
`eq_of_isMinimiser`, two Hopf–Lax selections at the same time `t` are equal. -/
theorem IsHopfLaxSelection.eq_of_lt_breaking {ψ u₀ : ℝ → ℝ} {m t : ℝ} {y₁ y₂ : ℝ → ℝ}
    (h₁ : IsHopfLaxSelection ψ t y₁) (h₂ : IsHopfLaxSelection ψ t y₂)
    (hψ : ∀ z, HasDerivAt ψ (u₀ z) z) (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a)
    (ht : 0 < t) (htm : t * m < 1) : y₁ = y₂ :=
  funext fun x => eq_of_isMinimiser hψ hm ht htm (h₁ x) (h₂ x)

/-! ### The selection inverts the characteristic map -/

/-- The characteristic from the selected foot `y x` reaches `x` at time `t ≠ 0`. -/
theorem IsHopfLaxSelection.characteristic_eq {ψ u₀ : ℝ → ℝ} {t : ℝ} {y : ℝ → ℝ}
    (h : IsHopfLaxSelection ψ t y) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z) (ht : t ≠ 0) (x : ℝ) :
    y x + t * u₀ (y x) = x :=
  (eq_characteristic_of_isMinimiser hψ ht (h x)).symm

/-- Before the breaking time, the selected foot of the point `z + t u₀ z` is `z`. -/
theorem IsHopfLaxSelection.eq_of_characteristic {ψ u₀ : ℝ → ℝ} {m t : ℝ} {y : ℝ → ℝ}
    (h : IsHopfLaxSelection ψ t y) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z)
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (ht : 0 < t) (htm : t * m < 1)
    (z : ℝ) : y (z + t * u₀ z) = z :=
  (strictMono_characteristic hm ht.le htm).injective (h.characteristic_eq hψ ht.ne' _)

/-- Before the breaking time the Hopf–Lax selection is continuous: it is nondecreasing and onto. -/
theorem IsHopfLaxSelection.continuous_of_lt_breaking {ψ u₀ : ℝ → ℝ} {m t : ℝ} {y : ℝ → ℝ}
    (h : IsHopfLaxSelection ψ t y) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z)
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (ht : 0 < t) (htm : t * m < 1) :
    Continuous y :=
  Monotone.continuous_of_surjective (h.monotone ht)
    fun z => ⟨z + t * u₀ z, h.eq_of_characteristic hψ hm ht htm z⟩

/-! ### The velocity gradient -/

/-- The one-sided bound `u₀ b - u₀ a ≥ -m (b - a)` bounds every derivative of `u₀` below by
`-m`. -/
theorem neg_le_of_hasDerivAt {u₀ : ℝ → ℝ} {m d y₀ : ℝ}
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (hd : HasDerivAt u₀ d y₀) : -m ≤ d := by
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : (0 : ℝ) < h := hh
  have h1 := hm y₀ (y₀ + h) (by linarith)
  rw [smul_eq_mul, le_inv_mul_iff₀ hh']
  rw [add_sub_cancel_left] at h1
  linarith

/-- **The velocity gradient along a characteristic.**  Let `ψ' = u₀` with
`u₀ b - u₀ a ≥ -m (b - a)` for `a ≤ b`, let `0 < t` with `t m < 1`, and let `y` be a Hopf–Lax
selection at time `t`.  If `u₀` has the derivative `d` at `y₀`, then the velocity
`u = (x - y x) / t` has the derivative `d / (1 + t d)` at the point `y₀ + t u₀ y₀` reached at
time `t` by the characteristic from `y₀`.  Here `1 + t d ≥ 1 - t m > 0`. -/
theorem IsHopfLaxSelection.hasDerivAt_velocity {ψ u₀ : ℝ → ℝ} {m t d y₀ : ℝ} {y : ℝ → ℝ}
    (h : IsHopfLaxSelection ψ t y) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z)
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (ht : 0 < t) (htm : t * m < 1)
    (hd : HasDerivAt u₀ d y₀) :
    HasDerivAt (hopfLaxVelocity t y) (d / (1 + t * d)) (y₀ + t * u₀ y₀) := by
  have hdm := neg_le_of_hasDerivAt hm hd
  have hpos : 0 < 1 + t * d := by nlinarith
  have hyx₀ : y (y₀ + t * u₀ y₀) = y₀ := h.eq_of_characteristic hψ hm ht htm y₀
  have hX : HasDerivAt (fun z => z + t * u₀ z) (1 + t * d) (y (y₀ + t * u₀ y₀)) := by
    rw [hyx₀]
    exact (hasDerivAt_id' y₀).add (hd.const_mul t)
  have hy : HasDerivAt y (1 + t * d)⁻¹ (y₀ + t * u₀ y₀) :=
    HasDerivAt.of_local_left_inverse (h.continuous_of_lt_breaking hψ hm ht htm).continuousAt hX
      hpos.ne' (Eventually.of_forall fun x => h.characteristic_eq hψ ht.ne' x)
  have hv : HasDerivAt (hopfLaxVelocity t y) ((1 - (1 + t * d)⁻¹) / t) (y₀ + t * u₀ y₀) :=
    ((hasDerivAt_id' _).sub hy).div_const t
  convert hv using 1
  have h1 : 1 + t * d ≠ 0 := hpos.ne'
  have e : 1 - (1 + t * d)⁻¹ = t * d / (1 + t * d) := by
    rw [eq_div_iff h1, sub_mul, inv_mul_cancel₀ h1]
    ring
  rw [e, div_right_comm, mul_div_cancel_left₀ d ht.ne']

/-- **The gradient at a point of maximum compression.**  If moreover `u₀` has the derivative
`-m` at `y₀`, the velocity gradient at `y₀ + t u₀ y₀` is `-m / (1 - t m)`. -/
theorem IsHopfLaxSelection.hasDerivAt_velocity_of_max_compression {ψ u₀ : ℝ → ℝ} {m t y₀ : ℝ}
    {y : ℝ → ℝ} (h : IsHopfLaxSelection ψ t y) (hψ : ∀ z, HasDerivAt ψ (u₀ z) z)
    (hm : ∀ a b, a ≤ b → -(m * (b - a)) ≤ u₀ b - u₀ a) (ht : 0 < t) (htm : t * m < 1)
    (hd : HasDerivAt u₀ (-m) y₀) :
    HasDerivAt (hopfLaxVelocity t y) (-m / (1 - t * m)) (y₀ + t * u₀ y₀) := by
  have h1 := h.hasDerivAt_velocity hψ hm ht htm hd
  rwa [show 1 + t * -m = 1 - t * m by ring] at h1

/-- **The gradient blows up at the breaking time**: for `m > 0`, `-m / (1 - t m) → -∞` as `t`
increases to `1 / m`. -/
theorem tendsto_max_compression_gradient {m : ℝ} (hm : 0 < m) :
    Tendsto (fun t => -m / (1 - t * m)) (𝓝[<] (1 / m)) atBot := by
  have h1 : Tendsto (fun t => 1 - t * m) (𝓝[<] (1 / m)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h2 : Tendsto (fun t => 1 - t * m) (𝓝 (1 / m)) (𝓝 (1 - 1 / m * m)) :=
        ((continuous_const.sub (continuous_id.mul continuous_const)).tendsto _)
      rw [one_div_mul_cancel hm.ne', sub_self] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < 1 / m := ht
      have h3 : t * m < 1 := (lt_div_iff₀ hm).mp ht'
      show 0 < 1 - t * m
      linarith
  have h4 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop_of_neg (neg_lt_zero.mpr hm)
  refine h4.congr fun t => ?_
  simp only [Function.comp, div_eq_mul_inv]

/-! ### Smooth periodic data -/

/-- **The maximum compression of smooth periodic data.**  Let `ψ` be `C²` and `1`-periodic, with a
non-constant derivative `u₀ = ψ'`.  Then `m = -min u₀'` is positive and attained at some `y₀`,
and the hypotheses of `burgers_exponent_transition` hold: `ψ` is bounded, `ψ' = u₀`, `u₀` is
Lipschitz, `u₀ b - u₀ a ≥ -m (b - a)` for `a ≤ b`, and `u₀' (y₀) = -m`.  (A nondecreasing
periodic function is constant, so `u₀'` takes negative values.) -/
theorem exists_max_compression {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hper : Function.Periodic ψ 1)
    (hne : ∃ a b, deriv ψ a ≠ deriv ψ b) :
    ∃ m y₀ : ℝ, 0 < m ∧ (∀ z, -m ≤ deriv (deriv ψ) z) ∧ deriv (deriv ψ) y₀ = -m ∧
      (∃ B, ∀ x, |ψ x| ≤ B) ∧ (∀ z, HasDerivAt ψ (deriv ψ z) z) ∧
      (∃ L, ∀ a b, |deriv ψ a - deriv ψ b| ≤ L * |a - b|) ∧
      (∀ a b, a ≤ b → -(m * (b - a)) ≤ deriv ψ b - deriv ψ a) ∧
      HasDerivAt (deriv ψ) (-m) y₀ := by
  have hψ1 : ContDiff ℝ 1 (deriv ψ) := by
    have h2 : ContDiff ℝ (1 + 1) ψ := by rwa [one_add_one_eq_two]
    exact h2.deriv'
  have hdiff : Differentiable ℝ (deriv ψ) := hψ1.differentiable one_ne_zero
  have hcont : Continuous (deriv (deriv ψ)) := hψ1.continuous_deriv le_rfl
  -- periodicity of the derivatives
  have hper_deriv : ∀ {f : ℝ → ℝ}, Function.Periodic f 1 → Function.Periodic (deriv f) 1 := by
    intro f hf x
    rw [← deriv_comp_add_const, show (fun x => f (x + 1)) = f from funext hf]
  have hper1 : Function.Periodic (deriv ψ) 1 := hper_deriv hper
  have hper2 : Function.Periodic (deriv (deriv ψ)) 1 := hper_deriv hper1
  -- the minimum of `u₀'`
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  have hmin : ∀ z, deriv (deriv ψ) y₀ ≤ deriv (deriv ψ) z := by
    intro z
    obtain ⟨w, hw, hzw⟩ := hper2.exists_mem_Ico₀ one_pos z
    rw [hzw]
    exact hy₀ (Ico_subset_Icc_self hw)
  -- the one-sided bound
  have hmono : ∀ c : ℝ, (∀ z, -c ≤ deriv (deriv ψ) z) →
      ∀ a b, a ≤ b → -(c * (b - a)) ≤ deriv ψ b - deriv ψ a := by
    intro c hc a b hab
    have hd : ∀ x, HasDerivAt (fun z => deriv ψ z + c * z) (deriv (deriv ψ) x + c) x :=
      fun x => by simpa using (hdiff x).hasDerivAt.fun_add ((hasDerivAt_id' x).const_mul c)
    have hg : Monotone fun z => deriv ψ z + c * z :=
      monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
        fun x => by rw [(hd x).deriv]; linarith [hc x]
    have := hg hab
    simp only at this
    linarith
  have hm0 : 0 < -deriv (deriv ψ) y₀ := by
    by_contra hcon
    have hnn : ∀ z, -0 ≤ deriv (deriv ψ) z := fun z => by linarith [hmin z]
    have hmon := hmono 0 hnn
    obtain ⟨a, b, hab⟩ := hne
    have hle : ∀ a b, deriv ψ a ≤ deriv ψ b := by
      intro a b
      obtain ⟨n, hn⟩ := exists_nat_ge (a - b)
      have h1 := hmon a (b + n) (by linarith)
      have h2 : deriv ψ (b + n) = deriv ψ b := by
        have := (hper1.nat_mul n) b
        rwa [mul_one] at this
      linarith
    exact hab (le_antisymm (hle a b) (hle b a))
  -- the Lipschitz constant and the bound on the potential
  obtain ⟨L, hL⟩ := exists_abs_le_of_periodic hcont hper2
  obtain ⟨B, hB⟩ := exists_abs_le_of_periodic hψ.continuous hper
  refine ⟨-deriv (deriv ψ) y₀, y₀, hm0, fun z => by rw [neg_neg]; exact hmin z, by rw [neg_neg],
    ⟨B, hB⟩, fun z => ((hψ.differentiable two_ne_zero) z).hasDerivAt, ⟨L, fun a b => ?_⟩,
    hmono _ fun z => by rw [neg_neg]; exact hmin z, by rw [neg_neg]; exact (hdiff y₀).hasDerivAt⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff x)
    (fun x _ => (Real.norm_eq_abs _).trans_le (hL x)) convex_univ (mem_univ b) (mem_univ a)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h

/-- **The exponents of smooth periodic data change at the breaking time.**  Let `ψ` be `C²` and
`1`-periodic, with a non-constant derivative `u₀ = ψ'`.  Let `m = -min u₀' > 0` be the maximum
compression, attained at some point.  Then for every time `t > 0` and every Hopf–Lax selection
`y` at time `t` with `y (x + 1) = y x + 1`, the velocity has the exponents `ζ_p = p` for all
`p ≥ 0` if `t < 1 / m`, and `ζ_p = min p 1` for all `p ≥ 0` if `t > 1 / m`. -/
theorem smooth_exponent_transition {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hper : Function.Periodic ψ 1) (hne : ∃ a b, deriv ψ a ≠ deriv ψ b) :
    ∃ m : ℝ, 0 < m ∧ (∀ z, -m ≤ deriv (deriv ψ) z) ∧ (∃ y₀, deriv (deriv ψ) y₀ = -m) ∧
      ∀ t : ℝ, 0 < t → ∀ y : ℝ → ℝ, IsHopfLaxSelection ψ t y → (∀ x, y (x + 1) = y x + 1) →
        (t < 1 / m → HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => p)) ∧
        (1 / m < t →
          HasExponents unitMeasure (increment (hopfLaxVelocity t y)) (fun p => min p 1)) := by
  obtain ⟨m, y₀, hm0, hmin, hy₀, ⟨B, hB⟩, hψd, ⟨L, hL⟩, hm, hd⟩ :=
    exists_max_compression hψ hper hne
  exact ⟨m, hm0, hmin, ⟨y₀, hy₀⟩, fun t ht y hsel hy =>
    burgers_exponent_transition hB hψd hL hm hm0 hd ht hsel hy⟩

end Intermittency
