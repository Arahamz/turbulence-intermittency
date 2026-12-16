/-
Intermittency/Burgers/Preshock.lean

The Burgers velocity at the breaking time: the characteristic map, uniqueness of the Hopf--Lax
minimiser, the cube-root singularities at the preshocks, and conservation of energy.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.ShockFormation
public import Intermittency.Burgers.CubeRoot

/-!
# The Burgers velocity at the breaking time

Let `ψ` be a `1`-periodic initial potential of class `C⁴` and let `u₀ = ψ'` be the initial
velocity.  Suppose that the slope `u₀'` has the minimum `-m < 0` and that every point where it is
attained is nondegenerate, `u₀''' > 0` there (`PreshockData ψ m`).  The breaking time is
`t* = 1 / m`, and the characteristic map at that time is `F y = y + u₀ y / m` (`breakingMap`).

* Lemma 7.1(a): `F` is a strictly increasing bijection of `ℝ` with `F (y + 1) = F y + 1`
  (`PreshockData.strictMono_breakingMap`, `breakingMap_add_one`,
  `PreshockData.surjective_breakingMap`).  Its inverse `breakingInv ψ m` is the unique Hopf–Lax
  selection at time `1 / m` (`PreshockData.isHopfLaxSelection`,
  `PreshockData.eq_breakingInv_of_isMin`, `PreshockData.eq_breakingInv`), and the Hopf–Lax
  velocity is `u = u₀ ∘ F⁻¹` (`PreshockData.hopfLaxVelocity_breakingInv`).  The points of
  maximum compression in a period are finitely many (`PreshockData.finite_minPoints`).
* Lemma 7.1(b, c): with `y₁, …, y_N` the points of maximum compression in `[0, 1)`,
  `x_i = F y_i`, `b_i = u₀'''(y_i) / 6` and `a_i = (m⁴ / b_i)^(1/3)`, the velocity satisfies the
  interface `CubeRootProfile u x a`: it is continuous and periodic, continuously differentiable
  away from the points `x_i + k`, the integral of its derivative, and near each `x_i`
  `u (x_i + r) - u (x_i) ∼ -a_i r^(1/3)` and `u_x (x_i + r) ∼ -(a_i / 3) |r|^(-2/3)`, with the
  uniform bounds of Lemma 7.1(c) (`breakingVelocity_cubeRootProfile`).
* Theorem 7.2(iv), second part: the energy at the breaking time equals the initial energy,
  `∫₀¹ u² = ∫₀¹ u₀²` (`PreshockData.integral_breakingVelocity_sq`).
* The cosine potential `ψ y = cos (2 π y) / (4 π²)` of the manuscript satisfies
  `PreshockData ψ 1` (`preshockData_cos`), its only point of maximum compression in `[0, 1)` is
  `0` (`minPoints_cos`), and the velocity at the breaking time has one preshock per period, at
  `x = 0`, with coefficient `a = (3 / (2 π²))^(1/3)` (`coeff_cos`, `cubeRootProfile_cos`).

The proofs follow the manuscript.  The cube-root law comes from three applications of
l'Hôpital's rule at a point of maximum compression, which give `F (y_i + s) - x_i ∼ (b_i/m) s³`
and `F' (y_i + s) ∼ (3 b_i / m) s²`; the local inverse is then controlled through the cube root.
Integrability of the derivative and the fundamental theorem of calculus across the singular
points follow from the change of variables `x = F y`, under which `|F'| · (u_x ∘ F) = u₀'`
outside the countable set of points of maximum compression.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-- Smooth `1`-periodic initial potential whose initial velocity `u₀ = ψ'` has minimum slope
`-m < 0`, attained only at nondegenerate points (`u₀''' > 0` there). -/
structure PreshockData (ψ : ℝ → ℝ) (m : ℝ) : Prop where
  /-- The potential is four times continuously differentiable. -/
  contDiff : ContDiff ℝ 4 ψ
  /-- The potential is `1`-periodic. -/
  periodic : Function.Periodic ψ 1
  /-- The maximum compression rate is positive. -/
  pos : 0 < m
  /-- The slope of the initial velocity is at least `-m`. -/
  le : ∀ y, -m ≤ iteratedDeriv 2 ψ y
  /-- The slope `-m` is attained. -/
  exists_eq : ∃ y, iteratedDeriv 2 ψ y = -m
  /-- Every point of maximum compression is nondegenerate. -/
  nondeg : ∀ y, iteratedDeriv 2 ψ y = -m → 0 < iteratedDeriv 4 ψ y

/-- The characteristic map at the breaking time `t* = 1/m`: `F y = y + u₀ y / m`. -/
noncomputable def breakingMap (ψ : ℝ → ℝ) (m y : ℝ) : ℝ := y + deriv ψ y / m

/-- The inverse of the characteristic map at the breaking time (a two-sided inverse under
`PreshockData ψ m`). -/
noncomputable def breakingInv (ψ : ℝ → ℝ) (m : ℝ) : ℝ → ℝ := Function.invFun (breakingMap ψ m)

/-- The velocity at the breaking time, `u = u₀ ∘ F⁻¹`. -/
noncomputable def breakingVelocity (ψ : ℝ → ℝ) (m x : ℝ) : ℝ := deriv ψ (breakingInv ψ m x)

namespace Preshock

/-! ### Auxiliary facts on the real cube root -/

/-- The real cube root of a nonnegative number. -/
theorem cbrt_of_nonneg {r : ℝ} (hr : 0 ≤ r) : cbrt r = r ^ (1 / 3 : ℝ) := ite_eq_left hr

/-- The real cube root of a negative number. -/
theorem cbrt_of_neg {r : ℝ} (hr : r < 0) : cbrt r = -((-r) ^ (1 / 3 : ℝ)) :=
  ite_eq_right (not_le.mpr hr)

/-- `cbrt 0 = 0`. -/
theorem cbrt_zero : cbrt 0 = 0 := by
  rw [cbrt_of_nonneg le_rfl, Real.zero_rpow (by norm_num)]

/-- The real cube root is continuous. -/
theorem continuous_cbrt : Continuous cbrt := by
  have h1 : Continuous fun r : ℝ => r ^ (1 / 3 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have h2 : Continuous fun r : ℝ => -((-r) ^ (1 / 3 : ℝ)) := (h1.comp continuous_neg).neg
  show Continuous fun r : ℝ => if 0 ≤ r then r ^ (1 / 3 : ℝ) else -((-r) ^ (1 / 3 : ℝ))
  refine Continuous.if_le h1 h2 continuous_const continuous_id fun r hr => ?_
  subst hr
  rw [neg_zero, Real.zero_rpow (by norm_num), neg_zero]

/-- `1/3` written as the inverse of the natural number `3`, for the lemmas on `n`-th roots. -/
theorem third_eq : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num

/-- `(cbrt r)³ = r`. -/
theorem cbrt_pow_three (r : ℝ) : cbrt r ^ 3 = r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [cbrt_of_nonneg hr, third_eq, Real.rpow_inv_natCast_pow hr (by norm_num)]
  · rw [cbrt_of_neg hr, third_eq, neg_pow, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]
    ring

/-- `cbrt (x³) = x`. -/
theorem cbrt_pow_three' (x : ℝ) : cbrt (x ^ 3) = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [cbrt_of_nonneg (by positivity), third_eq, Real.pow_rpow_inv_natCast hx (by norm_num)]
  · have hx3 : x ^ 3 < 0 := Odd.pow_neg (by decide) hx
    rw [cbrt_of_neg hx3, show -x ^ 3 = (-x) ^ 3 by ring, third_eq,
      Real.pow_rpow_inv_natCast (by linarith) (by norm_num), neg_neg]

/-- `|cbrt r| = |r|^(1/3)`. -/
theorem abs_cbrt (r : ℝ) : |cbrt r| = |r| ^ (1 / 3 : ℝ) := by
  rcases le_or_gt 0 r with hr | hr
  · rw [cbrt_of_nonneg hr, abs_of_nonneg hr, abs_of_nonneg (Real.rpow_nonneg hr _)]
  · rw [cbrt_of_neg hr, abs_neg, abs_of_neg hr, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]

/-- The cube root vanishes only at `0`. -/
theorem cbrt_ne_zero {r : ℝ} (hr : r ≠ 0) : cbrt r ≠ 0 := by
  intro h0
  apply hr
  rw [← cbrt_pow_three r, h0]
  norm_num

/-- `|r|^(-2/3) = (cbrt r)⁻²`. -/
theorem abs_rpow_neg_two_thirds (r : ℝ) : |r| ^ (-(2 / 3) : ℝ) = (cbrt r ^ 2)⁻¹ := by
  rw [Real.rpow_neg (abs_nonneg r), ← sq_abs (cbrt r), abs_cbrt, ← Real.rpow_two,
    ← Real.rpow_mul (abs_nonneg r)]
  norm_num

/-- `cbrt r → 0` as `r → 0`. -/
theorem tendsto_cbrt_zero : Tendsto cbrt (𝓝 0) (𝓝 0) := by
  have := continuous_cbrt.tendsto 0
  rwa [cbrt_zero] at this

/-! ### Auxiliary facts on periodic functions and derivatives -/

/-- The derivative of a periodic function is periodic, with the same period. -/
theorem periodic_deriv {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) :
    Function.Periodic (deriv f) c := fun x => by
  rw [← deriv_comp_add_const]
  congr 1
  funext z
  exact hf z

/-- The iterated derivatives of a periodic function are periodic. -/
theorem periodic_iteratedDeriv {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) c := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact periodic_deriv ih

/-- `iteratedDeriv 2 ψ = (ψ')'`. -/
theorem iteratedDeriv_two_eq (ψ : ℝ → ℝ) : iteratedDeriv 2 ψ = deriv (deriv ψ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- `y - y₀ → 0` in the punctured neighbourhoods as `y → y₀`. -/
theorem tendsto_sub_nhdsNE (y₀ : ℝ) : Tendsto (fun y => y - y₀) (𝓝[≠] y₀) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Tendsto (fun y : ℝ => y - y₀) (𝓝 y₀) (𝓝 (y₀ - y₀)) :=
      (continuous_id.sub continuous_const).tendsto y₀
    rw [sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact sub_ne_zero.2 hy

/-! ### Auxiliary estimates for the bounds of Lemma 7.1(c) -/

/-- If `0 < d / (-(A/3) P) < 2` with `A, P > 0`, then `|d| ≤ C P` for every `C ≥ 2 A / 3`. -/
theorem abs_le_of_ratio {d A P C : ℝ} (hA : 0 < A) (hP : 0 < P) (hC : 2 * (A / 3) ≤ C)
    (h0 : 0 < d / (-(A / 3) * P)) (h2 : d / (-(A / 3) * P) < 2) : |d| ≤ C * P := by
  have hden : -(A / 3) * P < 0 := by
    have : 0 < A / 3 * P := by positivity
    linarith
  have hd : d = d / (-(A / 3) * P) * (-(A / 3) * P) := (div_mul_cancel₀ d hden.ne).symm
  rw [hd, abs_mul, abs_of_pos h0, abs_of_neg hden]
  have h5 := mul_le_mul_of_nonneg_right h2.le (neg_nonneg.2 hden.le)
  have h6 := mul_le_mul_of_nonneg_right hC hP.le
  linarith

/-- A function whose derivative on `(0, ρ)` is bounded by `C r^(-2/3)` is Hölder continuous of
exponent `1/3` on `[0, ρ]`, with constant `3 C`. -/
theorem abs_sub_le_of_deriv_le {v : ℝ → ℝ} {ρ C : ℝ} (hC : 0 ≤ C)
    (hv : ContinuousOn v (Icc 0 ρ))
    (hd : ∀ r ∈ Ioo 0 ρ, DifferentiableAt ℝ v r ∧ |deriv v r| ≤ C * r ^ (-(2 / 3) : ℝ))
    {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ ρ) :
    |v r₂ - v r₁| ≤ 3 * C * (r₂ - r₁) ^ (1 / 3 : ℝ) := by
  have hφ : ∀ r ∈ Ioo 0 ρ, HasDerivAt (fun r => 3 * C * r ^ (1 / 3 : ℝ))
      (C * r ^ (-(2 / 3) : ℝ)) r := by
    intro r hr
    have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hr.1.ne')).const_mul
      (3 * C)
    convert h1 using 1
    rw [show (1 / 3 : ℝ) - 1 = -(2 / 3) by norm_num]
    ring
  have hφc : ContinuousOn (fun r => 3 * C * r ^ (1 / 3 : ℝ)) (Icc 0 ρ) :=
    (continuous_const.mul (Real.continuous_rpow_const (by norm_num))).continuousOn
  have hmono : ∀ σ : ℝ, |σ| ≤ 1 →
      MonotoneOn (fun r => 3 * C * r ^ (1 / 3 : ℝ) - σ * v r) (Icc 0 ρ) := by
    intro σ hσ
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ρ)
      (hφc.sub (continuousOn_const.mul hv))
      (f' := fun r => C * r ^ (-(2 / 3) : ℝ) - σ * deriv v r) ?_ ?_
    · rw [interior_Icc]
      intro r hr
      exact ((hφ r hr).sub ((hd r hr).1.hasDerivAt.const_mul σ)).hasDerivWithinAt
    · rw [interior_Icc]
      intro r hr
      have h1 := (hd r hr).2
      have h2 : σ * deriv v r ≤ |σ * deriv v r| := le_abs_self _
      have h3 : |σ * deriv v r| ≤ |deriv v r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hσ
      show 0 ≤ C * r ^ (-(2 / 3) : ℝ) - σ * deriv v r
      linarith
  have hm1 : 3 * C * r₁ ^ (1 / 3 : ℝ) - 1 * v r₁ ≤ 3 * C * r₂ ^ (1 / 3 : ℝ) - 1 * v r₂ :=
    hmono 1 (by norm_num) ⟨h0, h12.trans h2⟩ ⟨h0.trans h12, h2⟩ h12
  have hm2 : 3 * C * r₁ ^ (1 / 3 : ℝ) - (-1) * v r₁ ≤
      3 * C * r₂ ^ (1 / 3 : ℝ) - (-1) * v r₂ :=
    hmono (-1) (by norm_num) ⟨h0, h12.trans h2⟩ ⟨h0.trans h12, h2⟩ h12
  have hsub : r₂ ^ (1 / 3 : ℝ) ≤ r₁ ^ (1 / 3 : ℝ) + (r₂ - r₁) ^ (1 / 3 : ℝ) := by
    have h1 := Real.rpow_add_le_add_rpow h0 (sub_nonneg.2 h12) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num)
    rwa [add_sub_cancel] at h1
  have h3 := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 3 * C)
  rw [abs_le]
  constructor <;> linarith

/-- Hölder bounds on both sides of a point `X` give a Hölder bound across `X`. -/
theorem holder_of_halves {w : ℝ → ℝ} {X ρ K : ℝ} (hK : 0 ≤ K)
    (hR : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ ρ →
      |w (X + r₂) - w (X + r₁)| ≤ K * (r₂ - r₁) ^ (1 / 3 : ℝ))
    (hL : ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ ρ →
      |w (X - r₂) - w (X - r₁)| ≤ K * (r₂ - r₁) ^ (1 / 3 : ℝ))
    {z z' : ℝ} (hz : |z - X| ≤ ρ) (hz' : |z' - X| ≤ ρ) :
    |w z - w z'| ≤ 2 * K * |z - z'| ^ (1 / 3 : ℝ) := by
  wlog hzz : z' ≤ z generalizing z z'
  · rw [abs_sub_comm (w z), abs_sub_comm z]
    exact this hz' hz (not_le.mp hzz).le
  rw [abs_of_nonneg (sub_nonneg.2 hzz)]
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  obtain ⟨hz1', hz2'⟩ := abs_le.mp hz'
  have hpos : 0 ≤ K * (z - z') ^ (1 / 3 : ℝ) :=
    mul_nonneg hK (Real.rpow_nonneg (sub_nonneg.2 hzz) _)
  rcases le_total X z' with h1 | h1
  · have h2 := hR (z' - X) (z - X) (by linarith) (by linarith) (by linarith)
    simp only [add_sub_cancel, sub_sub_sub_cancel_right] at h2
    linarith
  · rcases le_total z X with h2 | h2
    · have h3 := hL (X - z) (X - z') (by linarith) (by linarith) (by linarith)
      simp only [sub_sub_cancel, sub_sub_sub_cancel_left] at h3
      rw [abs_sub_comm] at h3
      linarith
    · have h3 := hR 0 (z - X) le_rfl (by linarith) (by linarith)
      have h4 := hL 0 (X - z') le_rfl (by linarith) (by linarith)
      simp only [add_zero, add_sub_cancel, sub_zero] at h3
      simp only [sub_zero, sub_sub_cancel] at h4
      have h5 : (z - X) ^ (1 / 3 : ℝ) ≤ (z - z') ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h6 : (X - z') ^ (1 / 3 : ℝ) ≤ (z - z') ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have h7 := abs_sub_le (w z) (w X) (w z')
      have h8 : |w X - w z'| = |w z' - w X| := abs_sub_comm _ _
      have h9 := mul_le_mul_of_nonneg_left h5 hK
      have h10 := mul_le_mul_of_nonneg_left h6 hK
      linarith

end Preshock

open Preshock

/-- The characteristic map commutes with integer translations when the potential is
`1`-periodic. -/
theorem breakingMap_add_int {ψ : ℝ → ℝ} {m : ℝ} (hper : Function.Periodic ψ 1) (y : ℝ) (k : ℤ) :
    breakingMap ψ m (y + k) = breakingMap ψ m y + k := by
  have h1 := (periodic_deriv hper).int_mul k y
  rw [mul_one] at h1
  simp only [breakingMap, h1]
  ring

/-- **Lemma 7.1(a), periodicity of the characteristic map**: `F (y + 1) = F y + 1`. -/
theorem breakingMap_add_one {ψ : ℝ → ℝ} {m : ℝ} (hper : Function.Periodic ψ 1) (y : ℝ) :
    breakingMap ψ m (y + 1) = breakingMap ψ m y + 1 := by
  simpa using breakingMap_add_int (m := m) hper y 1

namespace PreshockData

variable {ψ : ℝ → ℝ} {m : ℝ}

/-! ### Derivatives of the potential -/

/-- The potential is differentiable. -/
theorem differentiable (h : PreshockData ψ m) : Differentiable ℝ ψ :=
  h.contDiff.differentiable (by norm_num)

/-- The derivative of the potential is the initial velocity `u₀ = ψ'`. -/
theorem hasDerivAt (h : PreshockData ψ m) (y : ℝ) : HasDerivAt ψ (deriv ψ y) y :=
  (h.differentiable y).hasDerivAt

/-- The derivative of `u₀ = ψ'` is `iteratedDeriv 2 ψ`. -/
theorem hasDerivAt_deriv (h : PreshockData ψ m) (y : ℝ) :
    HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ y) y := by
  have hd : Differentiable ℝ (iteratedDeriv 1 ψ) :=
    h.contDiff.differentiable_iteratedDeriv 1 (by norm_num)
  rw [iteratedDeriv_one] at hd
  rw [iteratedDeriv_two_eq]
  exact (hd y).hasDerivAt

/-- The derivative of `u₀' = ψ''` is `iteratedDeriv 3 ψ`. -/
theorem hasDerivAt_iteratedDeriv_two (h : PreshockData ψ m) (y : ℝ) :
    HasDerivAt (iteratedDeriv 2 ψ) (iteratedDeriv 3 ψ y) y := by
  have hd : Differentiable ℝ (iteratedDeriv 2 ψ) :=
    h.contDiff.differentiable_iteratedDeriv 2 (by norm_num)
  rw [show iteratedDeriv 3 ψ = deriv (iteratedDeriv 2 ψ) from iteratedDeriv_succ]
  exact (hd y).hasDerivAt

/-- The derivative of `u₀'' = ψ'''` is `iteratedDeriv 4 ψ`. -/
theorem hasDerivAt_iteratedDeriv_three (h : PreshockData ψ m) (y : ℝ) :
    HasDerivAt (iteratedDeriv 3 ψ) (iteratedDeriv 4 ψ y) y := by
  have hd : Differentiable ℝ (iteratedDeriv 3 ψ) :=
    h.contDiff.differentiable_iteratedDeriv 3 (by norm_num)
  rw [show iteratedDeriv 4 ψ = deriv (iteratedDeriv 3 ψ) from iteratedDeriv_succ]
  exact (hd y).hasDerivAt

/-- The initial velocity is continuous. -/
theorem continuous_deriv (h : PreshockData ψ m) : Continuous (deriv ψ) :=
  continuous_iff_continuousAt.2 fun y => (h.hasDerivAt_deriv y).continuousAt

/-- The slope of the initial velocity is continuous. -/
theorem continuous_iteratedDeriv_two (h : PreshockData ψ m) : Continuous (iteratedDeriv 2 ψ) :=
  continuous_iff_continuousAt.2 fun y => (h.hasDerivAt_iteratedDeriv_two y).continuousAt

/-- The derivative of the characteristic map is `F' y = 1 + u₀'(y) / m`. -/
theorem hasDerivAt_breakingMap (h : PreshockData ψ m) (y : ℝ) :
    HasDerivAt (breakingMap ψ m) (1 + iteratedDeriv 2 ψ y / m) y :=
  (hasDerivAt_id' y).add ((h.hasDerivAt_deriv y).div_const m)

/-- The characteristic map is continuous. -/
theorem continuous_breakingMap (h : PreshockData ψ m) : Continuous (breakingMap ψ m) :=
  continuous_iff_continuousAt.2 fun y => (h.hasDerivAt_breakingMap y).continuousAt

/-- `F' ≥ 0`, because `u₀' ≥ -m`. -/
theorem deriv_breakingMap_nonneg (h : PreshockData ψ m) (y : ℝ) :
    0 ≤ 1 + iteratedDeriv 2 ψ y / m := by
  have h1 : -1 ≤ iteratedDeriv 2 ψ y / m := by
    rw [le_div_iff₀ h.pos]
    linarith [h.le y]
  linarith

/-- `F' y ≠ 0` away from the points of maximum compression. -/
theorem deriv_breakingMap_ne_zero (h : PreshockData ψ m) {y : ℝ}
    (hy : iteratedDeriv 2 ψ y ≠ -m) : 1 + iteratedDeriv 2 ψ y / m ≠ 0 := by
  intro h0
  apply hy
  have h1 : iteratedDeriv 2 ψ y / m = -1 := by linarith
  rw [div_eq_iff h.pos.ne'] at h1
  linarith

/-- The characteristic map is monotone. -/
theorem monotone_breakingMap (h : PreshockData ψ m) : Monotone (breakingMap ψ m) :=
  monotone_of_deriv_nonneg (fun y => (h.hasDerivAt_breakingMap y).differentiableAt)
    fun y => by
      rw [(h.hasDerivAt_breakingMap y).deriv]
      exact h.deriv_breakingMap_nonneg y

/-! ### Local analysis at a point of maximum compression -/

/-- At a point of maximum compression `u₀'' = 0`, because `u₀'` has a minimum there. -/
theorem iteratedDeriv_three_eq_zero (h : PreshockData ψ m) {y₀ : ℝ}
    (hy₀ : iteratedDeriv 2 ψ y₀ = -m) : iteratedDeriv 3 ψ y₀ = 0 := by
  have hmin : IsLocalMin (iteratedDeriv 2 ψ) y₀ :=
    Eventually.of_forall fun y => by
      rw [hy₀]
      exact h.le y
  exact hmin.hasDerivAt_eq_zero (h.hasDerivAt_iteratedDeriv_two y₀)

/-- `u₀''(y₀ + s) / s → u₀'''(y₀)`. -/
theorem tendsto_slope_three (h : PreshockData ψ m) {y₀ : ℝ} (hy₀ : iteratedDeriv 2 ψ y₀ = -m) :
    Tendsto (fun s => iteratedDeriv 3 ψ (y₀ + s) / s) (𝓝[≠] 0) (𝓝 (iteratedDeriv 4 ψ y₀)) := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.mp (h.hasDerivAt_iteratedDeriv_three y₀)
  refine h1.congr fun s => ?_
  rw [h.iteratedDeriv_three_eq_zero hy₀, sub_zero, smul_eq_mul, div_eq_inv_mul]

/-- `(u₀'(y₀ + s) + m) / s² → u₀'''(y₀) / 2`. -/
theorem tendsto_quadratic (h : PreshockData ψ m) {y₀ : ℝ} (hy₀ : iteratedDeriv 2 ψ y₀ = -m) :
    Tendsto (fun s => (iteratedDeriv 2 ψ (y₀ + s) + m) / s ^ 2) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 4 ψ y₀ / 2)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun s => iteratedDeriv 3 ψ (y₀ + s))
    (g' := fun s => 2 * s) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun s =>
      ((h.hasDerivAt_iteratedDeriv_two (y₀ + s)).comp_const_add y₀ s).add_const m
  · exact Eventually.of_forall fun s => by simpa using hasDerivAt_pow 2 s
  · exact eventually_mem_nhdsWithin.mono fun s hs => mul_ne_zero two_ne_zero hs
  · have hc : Continuous fun s => iteratedDeriv 2 ψ (y₀ + s) + m :=
      (h.continuous_iteratedDeriv_two.comp (continuous_const_add y₀)).add continuous_const
    have h1 := hc.tendsto 0
    simp only [add_zero, hy₀, neg_add_cancel] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · have h1 : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    exact h1.mono_left nhdsWithin_le_nhds
  · refine ((h.tendsto_slope_three hy₀).div_const 2).congr fun s => ?_
    ring

/-- `(u₀(y₀ + s) - u₀(y₀) + m s) / s³ → u₀'''(y₀) / 6`. -/
theorem tendsto_cubic (h : PreshockData ψ m) {y₀ : ℝ} (hy₀ : iteratedDeriv 2 ψ y₀ = -m) :
    Tendsto (fun s => (deriv ψ (y₀ + s) - deriv ψ y₀ + m * s) / s ^ 3) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 4 ψ y₀ / 6)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun s => iteratedDeriv 2 ψ (y₀ + s) + m)
    (g' := fun s => 3 * s ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun s => ?_
    have h1 := ((h.hasDerivAt_deriv (y₀ + s)).comp_const_add y₀ s).sub_const (deriv ψ y₀)
    have h2 := (hasDerivAt_id' s).const_mul m
    convert h1.add h2 using 1
    ring
  · exact Eventually.of_forall fun s => by simpa using hasDerivAt_pow 3 s
  · exact eventually_mem_nhdsWithin.mono fun s hs => mul_ne_zero three_ne_zero (pow_ne_zero 2 hs)
  · have hc : Continuous fun s => deriv ψ (y₀ + s) - deriv ψ y₀ + m * s :=
      ((h.continuous_deriv.comp (continuous_const_add y₀)).sub continuous_const).add
        (continuous_const.mul continuous_id)
    have h1 := hc.tendsto 0
    simp only [add_zero, sub_self, mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · have h1 : Tendsto (fun s : ℝ => s ^ 3) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 3).tendsto (0 : ℝ)
    exact h1.mono_left nhdsWithin_le_nhds
  · have e : iteratedDeriv 4 ψ y₀ / 6 = iteratedDeriv 4 ψ y₀ / 2 / 3 := by ring
    rw [e]
    refine ((h.tendsto_quadratic hy₀).div_const 3).congr fun s => ?_
    ring

/-- Points of maximum compression are isolated: near `y₀`, `u₀' > -m` except at `y₀`. -/
theorem eventually_lt_iteratedDeriv_two (h : PreshockData ψ m) {y₀ : ℝ}
    (hy₀ : iteratedDeriv 2 ψ y₀ = -m) :
    ∀ᶠ s in 𝓝[≠] (0 : ℝ), -m < iteratedDeriv 2 ψ (y₀ + s) := by
  have hpos : 0 < iteratedDeriv 4 ψ y₀ / 2 := by
    have := h.nondeg y₀ hy₀
    positivity
  filter_upwards [(h.tendsto_quadratic hy₀).eventually (lt_mem_nhds hpos), self_mem_nhdsWithin]
    with s hs hs0
  have hs0' : s ≠ 0 := hs0
  have hs2 : 0 < s ^ 2 := by positivity
  have h1 := (div_pos_iff_of_pos_right hs2).mp hs
  linarith

/-! ### Lemma 7.1(a): the characteristic map and its inverse -/

/-- **Lemma 7.1(a)**: the characteristic map at the breaking time is strictly increasing. -/
theorem strictMono_breakingMap (h : PreshockData ψ m) : StrictMono (breakingMap ψ m) := by
  refine h.monotone_breakingMap.strictMono_of_injective ?_
  have key : ∀ a b, a < b → breakingMap ψ m a ≠ breakingMap ψ m b := by
    intro a b hab heq
    have hconst : ∀ c ∈ Ioo a b, iteratedDeriv 2 ψ c = -m := by
      intro c hc
      have hev : breakingMap ψ m =ᶠ[𝓝 c] fun _ => breakingMap ψ m a := by
        filter_upwards [Ioo_mem_nhds hc.1 hc.2] with z hz
        refine le_antisymm ?_ (h.monotone_breakingMap hz.1.le)
        rw [heq]
        exact h.monotone_breakingMap hz.2.le
      have hd := hev.deriv_eq
      rw [(h.hasDerivAt_breakingMap c).deriv, deriv_const] at hd
      by_contra hne
      exact h.deriv_breakingMap_ne_zero hne hd
    have hc : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hev1 := h.eventually_lt_iteratedDeriv_two (hconst _ hc)
    have hev2 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), iteratedDeriv 2 ψ ((a + b) / 2 + s) = -m := by
      have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), (a + b) / 2 + s ∈ Ioo a b := by
        have ht : Tendsto (fun s : ℝ => (a + b) / 2 + s) (𝓝 0) (𝓝 ((a + b) / 2)) := by
          simpa using (continuous_const_add ((a + b) / 2)).tendsto (0 : ℝ)
        exact ht.eventually (Ioo_mem_nhds hc.1 hc.2)
      exact (hmem.filter_mono nhdsWithin_le_nhds).mono fun s hs => hconst _ hs
    obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
    rw [hs2] at hs1
    exact lt_irrefl _ hs1
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key a b hlt hab
  · exact key b a hlt hab.symm

/-- **Lemma 7.1(a)**: the characteristic map at the breaking time is onto. -/
theorem surjective_breakingMap (h : PreshockData ψ m) :
    Function.Surjective (breakingMap ψ m) := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_periodic h.continuous_deriv (periodic_deriv h.periodic)
  have hm := h.pos
  have hlow : ∀ y, y + -(B / m) ≤ breakingMap ψ m y := fun y => by
    have h1 : -B / m ≤ deriv ψ y / m :=
      div_le_div_of_nonneg_right (abs_le.mp (hB y)).1 hm.le
    rw [neg_div] at h1
    simp only [breakingMap]
    linarith
  have hup : ∀ y, breakingMap ψ m y ≤ y + B / m := fun y => by
    have h1 : deriv ψ y / m ≤ B / m :=
      div_le_div_of_nonneg_right (abs_le.mp (hB y)).2 hm.le
    simp only [breakingMap]
    linarith
  exact h.continuous_breakingMap.surjective
    (tendsto_atTop_mono hlow (tendsto_atTop_add_const_right _ _ tendsto_id))
    (tendsto_atBot_mono hup (tendsto_atBot_add_const_right _ _ tendsto_id))

/-- **Lemma 7.1(a)**: `breakingInv` is a right inverse of the characteristic map. -/
theorem breakingMap_breakingInv (h : PreshockData ψ m) (x : ℝ) :
    breakingMap ψ m (breakingInv ψ m x) = x :=
  Function.rightInverse_invFun h.surjective_breakingMap x

/-- **Lemma 7.1(a)**: `breakingInv` is a left inverse of the characteristic map. -/
theorem breakingInv_breakingMap (h : PreshockData ψ m) (y : ℝ) :
    breakingInv ψ m (breakingMap ψ m y) = y :=
  Function.leftInverse_invFun h.strictMono_breakingMap.injective y

/-- The inverse of the characteristic map is strictly increasing. -/
theorem strictMono_breakingInv (h : PreshockData ψ m) : StrictMono (breakingInv ψ m) := by
  intro x x' hxx'
  by_contra hle
  have h1 := h.monotone_breakingMap (not_lt.mp hle)
  rw [h.breakingMap_breakingInv, h.breakingMap_breakingInv] at h1
  linarith

/-- The inverse of the characteristic map is continuous. -/
theorem continuous_breakingInv (h : PreshockData ψ m) : Continuous (breakingInv ψ m) :=
  h.strictMono_breakingInv.monotone.continuous_of_surjective fun y =>
    ⟨breakingMap ψ m y, h.breakingInv_breakingMap y⟩

/-- The inverse of the characteristic map commutes with integer translations. -/
theorem breakingInv_add_int (h : PreshockData ψ m) (x : ℝ) (k : ℤ) :
    breakingInv ψ m (x + k) = breakingInv ψ m x + k := by
  have h1 := h.breakingInv_breakingMap (breakingInv ψ m x + k)
  rwa [breakingMap_add_int h.periodic, h.breakingMap_breakingInv] at h1

/-- The velocity at the breaking time is continuous. -/
theorem continuous_breakingVelocity (h : PreshockData ψ m) :
    Continuous (breakingVelocity ψ m) :=
  h.continuous_deriv.comp h.continuous_breakingInv

/-- The velocity at the breaking time is `1`-periodic. -/
theorem periodic_breakingVelocity (h : PreshockData ψ m) :
    Function.Periodic (breakingVelocity ψ m) 1 := fun x => by
  have h1 := h.breakingInv_add_int x 1
  rw [Int.cast_one] at h1
  simp only [breakingVelocity, h1]
  exact periodic_deriv h.periodic _

/-- At time `1/m` the Hopf–Lax functional `w ↦ ψ w + (x - w)² / (2 (1/m))` is strictly larger at
every point than at `breakingInv ψ m x`. -/
theorem lt_hopfLax_functional (h : PreshockData ψ m) (x : ℝ) {w : ℝ}
    (hw : w ≠ breakingInv ψ m x) :
    ψ (breakingInv ψ m x) + (x - breakingInv ψ m x) ^ 2 / (2 * (1 / m)) <
      ψ w + (x - w) ^ 2 / (2 * (1 / m)) := by
  have hm := h.pos
  have hg : ∀ z, HasDerivAt (fun z => ψ z + (x - z) ^ 2 / (2 * (1 / m)))
      (m * (breakingMap ψ m z - x)) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => (x - z) ^ 2) (-(2 * (x - z))) z := by
      have := ((hasDerivAt_id z).const_sub x).fun_pow 2
      convert this using 1 <;> simp
    have h2 := (h.hasDerivAt z).add (h1.div_const (2 * (1 / m)))
    convert h2 using 1
    simp only [breakingMap]
    field_simp
    ring
  have hcont : Continuous fun z => ψ z + (x - z) ^ 2 / (2 * (1 / m)) :=
    continuous_iff_continuousAt.2 fun z => (hg z).continuousAt
  have hx : breakingMap ψ m (breakingInv ψ m x) = x := h.breakingMap_breakingInv x
  rcases lt_or_gt_of_ne hw with hlt | hlt
  · have hanti : StrictAntiOn (fun z => ψ z + (x - z) ^ 2 / (2 * (1 / m)))
        (Iic (breakingInv ψ m x)) := by
      refine strictAntiOn_of_deriv_neg (convex_Iic _) hcont.continuousOn fun z hz => ?_
      rw [interior_Iic] at hz
      rw [(hg z).deriv]
      have h1 : breakingMap ψ m z < x := hx ▸ h.strictMono_breakingMap hz
      have h2 : breakingMap ψ m z - x < 0 := by linarith
      exact mul_neg_of_pos_of_neg hm h2
    exact hanti (mem_Iic.2 hlt.le) (mem_Iic.2 le_rfl) hlt
  · have hmono : StrictMonoOn (fun z => ψ z + (x - z) ^ 2 / (2 * (1 / m)))
        (Ici (breakingInv ψ m x)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun z hz => ?_
      rw [interior_Ici] at hz
      rw [(hg z).deriv]
      have h1 : x < breakingMap ψ m z := hx ▸ h.strictMono_breakingMap hz
      have h2 : 0 < breakingMap ψ m z - x := by linarith
      exact mul_pos hm h2
    exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hlt.le) hlt

/-- **Lemma 7.1(a)**: `breakingInv ψ m` is a Hopf–Lax selection at the breaking time `1/m`. -/
theorem isHopfLaxSelection (h : PreshockData ψ m) :
    IsHopfLaxSelection ψ (1 / m) (breakingInv ψ m) := fun x z => by
  rcases eq_or_ne z (breakingInv ψ m x) with rfl | hz
  · exact le_rfl
  · exact (h.lt_hopfLax_functional x hz).le

/-- **Lemma 7.1(a), uniqueness of the minimiser**: at the breaking time `1/m`, every minimiser of
the Hopf–Lax functional `w ↦ ψ w + (x - w)² / (2 (1/m))` is `breakingInv ψ m x`. -/
theorem eq_breakingInv_of_isMin (h : PreshockData ψ m) {x z : ℝ}
    (hz : ∀ w, ψ z + (x - z) ^ 2 / (2 * (1 / m)) ≤ ψ w + (x - w) ^ 2 / (2 * (1 / m))) :
    z = breakingInv ψ m x := by
  by_contra hne
  exact absurd (hz (breakingInv ψ m x)) (not_le.2 (h.lt_hopfLax_functional x hne))

/-- **Lemma 7.1(a), uniqueness of the Hopf–Lax selection**: at the breaking time `1/m` there is
exactly one Hopf–Lax selection, `breakingInv ψ m`. -/
theorem eq_breakingInv (h : PreshockData ψ m) {y : ℝ → ℝ}
    (hy : IsHopfLaxSelection ψ (1 / m) y) : y = breakingInv ψ m :=
  funext fun x => h.eq_breakingInv_of_isMin (hy x)

/-- **Lemma 7.1(a)**: the Hopf–Lax velocity at the breaking time is `u₀ ∘ F⁻¹`. -/
theorem hopfLaxVelocity_breakingInv (h : PreshockData ψ m) :
    hopfLaxVelocity (1 / m) (breakingInv ψ m) = breakingVelocity ψ m := by
  funext x
  have hx := h.breakingMap_breakingInv x
  simp only [breakingMap] at hx
  simp only [hopfLaxVelocity, breakingVelocity]
  have hm := h.pos.ne'
  have h1 : x - breakingInv ψ m x = deriv ψ (breakingInv ψ m x) / m := by linarith
  rw [h1]
  field_simp

/-- **Lemma 7.1(a)**: the points of maximum compression in a period are finitely many. -/
theorem finite_minPoints (h : PreshockData ψ m) :
    {y ∈ Ico (0 : ℝ) 1 | iteratedDeriv 2 ψ y = -m}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    (fun y hy => Ico_subset_Icc_self hy.1)
  rw [accPt_iff_frequently] at hacc
  have hZ : IsClosed {y : ℝ | iteratedDeriv 2 ψ y = -m} :=
    isClosed_eq h.continuous_iteratedDeriv_two continuous_const
  have hxZ : iteratedDeriv 2 ψ x = -m := by
    have h1 : x ∈ closure {y : ℝ | iteratedDeriv 2 ψ y = -m} :=
      (hacc.mono fun y hy => hy.2.2).mem_closure
    rw [hZ.closure_eq] at h1
    exact h1
  have hiso : ∀ᶠ y in 𝓝[≠] x, -m < iteratedDeriv 2 ψ y := by
    have h1 := (tendsto_sub_nhdsNE x).eventually (h.eventually_lt_iteratedDeriv_two hxZ)
    exact h1.mono fun y hy => by rwa [add_sub_cancel] at hy
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨y, hy1, hy2⟩ := (hacc.and_eventually hiso).exists
  have h1 := hy2 hy1.1
  rw [hy1.2.2] at h1
  exact lt_irrefl _ h1

/-- **Lemma 7.1(a)**: there is at least one point of maximum compression in a period. -/
theorem nonempty_minPoints (h : PreshockData ψ m) :
    {y ∈ Ico (0 : ℝ) 1 | iteratedDeriv 2 ψ y = -m}.Nonempty := by
  obtain ⟨y, hy⟩ := h.exists_eq
  refine ⟨Int.fract y, ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩, ?_⟩
  have h1 := (periodic_iteratedDeriv h.periodic 2).sub_int_mul_eq (x := y) ⌊y⌋
  rw [mul_one, Int.self_sub_floor] at h1
  show iteratedDeriv 2 ψ (Int.fract y) = -m
  rw [h1, hy]

/-! ### The derivative of the velocity -/

/-- Away from the preshocks the inverse of the characteristic map is differentiable, with
derivative `1 / F' (F⁻¹ x)`. -/
theorem hasDerivAt_breakingInv (h : PreshockData ψ m) {x : ℝ}
    (hx : iteratedDeriv 2 ψ (breakingInv ψ m x) ≠ -m) :
    HasDerivAt (breakingInv ψ m) (1 + iteratedDeriv 2 ψ (breakingInv ψ m x) / m)⁻¹ x :=
  HasDerivAt.of_local_left_inverse h.continuous_breakingInv.continuousAt
    (h.hasDerivAt_breakingMap _) (h.deriv_breakingMap_ne_zero hx)
    (Eventually.of_forall h.breakingMap_breakingInv)

/-- Away from the preshocks the velocity at the breaking time is differentiable, with
`u_x = u₀' (F⁻¹ x) / F' (F⁻¹ x)`. -/
theorem hasDerivAt_breakingVelocity (h : PreshockData ψ m) {x : ℝ}
    (hx : iteratedDeriv 2 ψ (breakingInv ψ m x) ≠ -m) :
    HasDerivAt (breakingVelocity ψ m)
      (iteratedDeriv 2 ψ (breakingInv ψ m x) *
        (1 + iteratedDeriv 2 ψ (breakingInv ψ m x) / m)⁻¹) x :=
  (h.hasDerivAt_deriv _).comp x (h.hasDerivAt_breakingInv hx)

/-- Away from the preshocks the derivative of the velocity is continuous. -/
theorem continuousAt_deriv_breakingVelocity (h : PreshockData ψ m) {x : ℝ}
    (hx : iteratedDeriv 2 ψ (breakingInv ψ m x) ≠ -m) :
    ContinuousAt (deriv (breakingVelocity ψ m)) x := by
  have hc : Continuous fun x' => iteratedDeriv 2 ψ (breakingInv ψ m x') :=
    h.continuous_iteratedDeriv_two.comp h.continuous_breakingInv
  have hopen : IsOpen {x' | iteratedDeriv 2 ψ (breakingInv ψ m x') ≠ -m} :=
    isOpen_ne_fun hc continuous_const
  have heq : deriv (breakingVelocity ψ m) =ᶠ[𝓝 x] fun x' =>
      iteratedDeriv 2 ψ (breakingInv ψ m x') *
        (1 + iteratedDeriv 2 ψ (breakingInv ψ m x') / m)⁻¹ := by
    filter_upwards [hopen.mem_nhds hx] with x' hx'
    exact (h.hasDerivAt_breakingVelocity hx').deriv
  refine ContinuousAt.congr_of_eventuallyEq ?_ heq
  exact hc.continuousAt.mul ((continuousAt_const.add (hc.continuousAt.div_const m)).inv₀
    (h.deriv_breakingMap_ne_zero hx))

/-- Every point `x` with `u₀' (F⁻¹ x) = -m` is one of the points `F (p i) + k`, when `p`
enumerates the points of maximum compression in `[0, 1)`. -/
theorem exists_eq_add_int_of_eq (h : PreshockData ψ m) {N : ℕ} {p : Fin N → ℝ}
    (hall : ∀ z ∈ Ico (0 : ℝ) 1, iteratedDeriv 2 ψ z = -m → ∃ i, p i = z) {x : ℝ}
    (hx : iteratedDeriv 2 ψ (breakingInv ψ m x) = -m) :
    ∃ i, ∃ k : ℤ, x = breakingMap ψ m (p i) + k := by
  have hfr : iteratedDeriv 2 ψ (Int.fract (breakingInv ψ m x)) = -m := by
    have h1 := (periodic_iteratedDeriv h.periodic 2).sub_int_mul_eq (x := breakingInv ψ m x)
      ⌊breakingInv ψ m x⌋
    rw [mul_one, Int.self_sub_floor] at h1
    rw [h1, hx]
  obtain ⟨i, hi⟩ := hall _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hfr
  refine ⟨i, ⌊breakingInv ψ m x⌋, ?_⟩
  rw [hi, ← breakingMap_add_int h.periodic, Int.fract_add_floor, h.breakingMap_breakingInv]

/-- A point other than the preshocks `F (p i) + k` is not the image of a point of maximum
compression. -/
theorem ne_of_forall_ne (h : PreshockData ψ m) {N : ℕ} {p : Fin N → ℝ}
    (hall : ∀ z ∈ Ico (0 : ℝ) 1, iteratedDeriv 2 ψ z = -m → ∃ i, p i = z) {x : ℝ}
    (hx : ∀ i (k : ℤ), x ≠ breakingMap ψ m (p i) + k) :
    iteratedDeriv 2 ψ (breakingInv ψ m x) ≠ -m := fun heq => by
  obtain ⟨i, k, hik⟩ := h.exists_eq_add_int_of_eq hall heq
  exact hx i k hik

/-! ### Integrability of the derivative and the fundamental theorem of calculus -/

/-- The points of maximum compression form a countable set. -/
theorem countable_maxCompression (h : PreshockData ψ m) :
    {y : ℝ | iteratedDeriv 2 ψ y = -m}.Countable := by
  refine (Set.countable_iUnion fun k : ℤ =>
    (h.finite_minPoints.countable.image (· + (k : ℝ)))).mono ?_
  intro y hy
  simp only [Set.mem_iUnion, Set.mem_image]
  refine ⟨⌊y⌋, Int.fract y, ⟨⟨Int.fract_nonneg y, Int.fract_lt_one y⟩, ?_⟩,
    Int.fract_add_floor y⟩
  have h1 := (periodic_iteratedDeriv h.periodic 2).sub_int_mul_eq (x := y) ⌊y⌋
  rw [mul_one, Int.self_sub_floor] at h1
  rw [h1]
  exact hy

/-- Almost every `y` is not a point of maximum compression. -/
theorem ae_ne (h : PreshockData ψ m) :
    ∀ᵐ y ∂(volume : Measure ℝ), iteratedDeriv 2 ψ y ≠ -m := by
  have h1 := h.countable_maxCompression.measure_zero volume
  rw [measure_eq_zero_iff_ae_notMem] at h1
  exact h1.mono fun y hy => hy

/-- The characteristic map sends `[a, b]` onto `[F a, F b]`. -/
theorem image_Icc (h : PreshockData ψ m) (a b : ℝ) :
    breakingMap ψ m '' Icc a b = Icc (breakingMap ψ m a) (breakingMap ψ m b) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
    exact ⟨h.monotone_breakingMap hay, h.monotone_breakingMap hyb⟩
  · rintro ⟨hax, hxb⟩
    refine ⟨breakingInv ψ m x, ⟨?_, ?_⟩, h.breakingMap_breakingInv x⟩
    · have h1 := h.strictMono_breakingInv.monotone hax
      rwa [h.breakingInv_breakingMap] at h1
    · have h1 := h.strictMono_breakingInv.monotone hxb
      rwa [h.breakingInv_breakingMap] at h1

/-- The change of variables `x = F y`: on `[F a, F b]` the derivative of the velocity is
integrable and its integral is `u₀ b - u₀ a`. -/
theorem integrableOn_deriv_and_integral (h : PreshockData ψ m) {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (deriv (breakingVelocity ψ m)) (Icc (breakingMap ψ m a) (breakingMap ψ m b)) ∧
      ∫ x in Icc (breakingMap ψ m a) (breakingMap ψ m b), deriv (breakingVelocity ψ m) x =
        deriv ψ b - deriv ψ a := by
  have hderiv : ∀ y ∈ Icc a b, HasDerivWithinAt (breakingMap ψ m) (1 + iteratedDeriv 2 ψ y / m)
      (Icc a b) y := fun y _ => (h.hasDerivAt_breakingMap y).hasDerivWithinAt
  have hinj : InjOn (breakingMap ψ m) (Icc a b) := h.strictMono_breakingMap.injective.injOn
  have hae : (fun y => |1 + iteratedDeriv 2 ψ y / m| •
      deriv (breakingVelocity ψ m) (breakingMap ψ m y))
      =ᵐ[volume.restrict (Icc a b)] iteratedDeriv 2 ψ := by
    refine ae_restrict_of_ae (h.ae_ne.mono fun y hy => ?_)
    have hy' : iteratedDeriv 2 ψ (breakingInv ψ m (breakingMap ψ m y)) ≠ -m := by
      rwa [h.breakingInv_breakingMap]
    have hne := h.deriv_breakingMap_ne_zero hy
    dsimp only
    rw [(h.hasDerivAt_breakingVelocity hy').deriv, h.breakingInv_breakingMap, smul_eq_mul,
      abs_of_nonneg (h.deriv_breakingMap_nonneg y)]
    field_simp
  have hint : IntegrableOn (iteratedDeriv 2 ψ) (Icc a b) :=
    h.continuous_iteratedDeriv_two.integrableOn_Icc
  rw [← h.image_Icc]
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hderiv hinj _).2
    (hint.congr_fun_ae hae.symm), ?_⟩
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderiv hinj,
    integral_congr_ae hae, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h.hasDerivAt_deriv y)
      (h.continuous_iteratedDeriv_two.intervalIntegrable a b)]

/-- The derivative of the velocity is integrable on every bounded interval, across the
preshocks. -/
theorem intervalIntegrable_deriv_breakingVelocity (h : PreshockData ψ m) (s t : ℝ) :
    IntervalIntegrable (deriv (breakingVelocity ψ m)) volume s t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this t s (not_le.mp hst).le).symm
  have hab : breakingInv ψ m s ≤ breakingInv ψ m t := h.strictMono_breakingInv.monotone hst
  have h1 := (h.integrableOn_deriv_and_integral hab).1
  rw [h.breakingMap_breakingInv, h.breakingMap_breakingInv] at h1
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 h1

/-- The fundamental theorem of calculus for the velocity, across the preshocks. -/
theorem integral_deriv_breakingVelocity (h : PreshockData ψ m) (s t : ℝ) :
    ∫ x in s..t, deriv (breakingVelocity ψ m) x =
      breakingVelocity ψ m t - breakingVelocity ψ m s := by
  wlog hst : s ≤ t generalizing s t
  · rw [intervalIntegral.integral_symm, this t s (not_le.mp hst).le]
    ring
  have hab : breakingInv ψ m s ≤ breakingInv ψ m t := h.strictMono_breakingInv.monotone hst
  have h1 := (h.integrableOn_deriv_and_integral hab).2
  rw [h.breakingMap_breakingInv, h.breakingMap_breakingInv] at h1
  rw [intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc, h1]
  rfl

/-! ### Lemma 7.1(b): the cube-root law at a preshock -/

/-- The displacement `s (r) = F⁻¹ (F y₀ + r) - y₀` tends to `0` and vanishes only at `r = 0`. -/
theorem tendsto_disp (h : PreshockData ψ m) (y₀ : ℝ) :
    Tendsto (fun r => breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun r => breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀ :=
      (h.continuous_breakingInv.comp (continuous_const_add _)).sub continuous_const
    have h1 := hc.tendsto 0
    simp only [add_zero, h.breakingInv_breakingMap, sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Set.mem_compl_singleton_iff]
    intro h0
    apply hr
    have h1 : breakingInv ψ m (breakingMap ψ m y₀ + r) = y₀ := by linarith
    have h2 := h.breakingMap_breakingInv (breakingMap ψ m y₀ + r)
    rw [h1] at h2
    show r = 0
    linarith

/-- `u₀ (y₀ + s) - u₀ y₀ = m r - m s` for the displacement `s = F⁻¹ (F y₀ + r) - y₀`. -/
theorem disp_identity (h : PreshockData ψ m) (y₀ r : ℝ) :
    deriv ψ (breakingInv ψ m (breakingMap ψ m y₀ + r)) - deriv ψ y₀ =
      m * r - m * (breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀) := by
  have h1 := h.breakingMap_breakingInv (breakingMap ψ m y₀ + r)
  generalize breakingInv ψ m (breakingMap ψ m y₀ + r) = w at h1 ⊢
  simp only [breakingMap] at h1
  have hm := h.pos.ne'
  have h2 : deriv ψ w / m - deriv ψ y₀ / m = r - (w - y₀) := by linarith
  have h3 : deriv ψ w - deriv ψ y₀ = m * (r - (w - y₀)) := by
    rw [← h2]
    field_simp
  rw [h3]
  ring

/-- `s³ / r → m / b` for the displacement `s`, with `b = u₀'''(y₀) / 6`. -/
theorem tendsto_disp_cube_div (h : PreshockData ψ m) {y₀ : ℝ}
    (hy₀ : iteratedDeriv 2 ψ y₀ = -m) :
    Tendsto (fun r => (breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀) ^ 3 / r) (𝓝[≠] 0)
      (𝓝 (m / (iteratedDeriv 4 ψ y₀ / 6))) := by
  have hb : 0 < iteratedDeriv 4 ψ y₀ / 6 := by
    have := h.nondeg y₀ hy₀
    positivity
  have hm0 : m ≠ 0 := h.pos.ne'
  have h1 := (h.tendsto_cubic hy₀).comp (h.tendsto_disp y₀)
  have h2 : Tendsto (fun r => m * r / (breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀) ^ 3)
      (𝓝[≠] 0) (𝓝 (iteratedDeriv 4 ψ y₀ / 6)) := by
    refine h1.congr fun r => ?_
    simp only [Function.comp_apply, add_sub_cancel]
    rw [h.disp_identity y₀ r]
    ring
  have h3 := (h2.inv₀ hb.ne').const_mul m
  rw [← div_eq_mul_inv] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (h.tendsto_disp y₀) self_mem_nhdsWithin] with r hr hs
  have hr' : r ≠ 0 := hr
  have hs' : breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀ ≠ 0 := hs
  field_simp

/-- `s / cbrt r → (m / b)^(1/3)` for the displacement `s`, with `b = u₀'''(y₀) / 6`. -/
theorem tendsto_disp_div_cbrt (h : PreshockData ψ m) {y₀ : ℝ}
    (hy₀ : iteratedDeriv 2 ψ y₀ = -m) :
    Tendsto (fun r => (breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀) / cbrt r) (𝓝[≠] 0)
      (𝓝 ((m / (iteratedDeriv 4 ψ y₀ / 6)) ^ (1 / 3 : ℝ))) := by
  have hb : 0 < iteratedDeriv 4 ψ y₀ / 6 := by
    have := h.nondeg y₀ hy₀
    positivity
  have h1 := (continuous_cbrt.tendsto _).comp (h.tendsto_disp_cube_div hy₀)
  rw [cbrt_of_nonneg (div_pos h.pos hb).le] at h1
  refine h1.congr fun r => ?_
  simp only [Function.comp_apply]
  rw [← cbrt_pow_three' ((breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀) / cbrt r), div_pow,
    cbrt_pow_three]

/-- `(m⁴ / b)^(1/3) = m (m / b)^(1/3)`. -/
theorem coeff_eq (hm : 0 < m) {b : ℝ} (hb : 0 < b) :
    (m ^ 4 / b) ^ (1 / 3 : ℝ) = m * (m / b) ^ (1 / 3 : ℝ) := by
  rw [show m ^ 4 / b = m ^ 3 * (m / b) by ring, Real.mul_rpow (by positivity) (by positivity),
    third_eq, Real.pow_rpow_inv_natCast hm.le (by norm_num)]

/-- `((m / b)^(1/3))³ = m / b`. -/
theorem cube_coeff (hm : 0 < m) {b : ℝ} (hb : 0 < b) : ((m / b) ^ (1 / 3 : ℝ)) ^ 3 = m / b := by
  rw [third_eq, Real.rpow_inv_natCast_pow (div_pos hm hb).le (by norm_num)]

/-- **Lemma 7.1(b), increments**: `u (x₀ + r) - u (x₀) ∼ -a r^(1/3)` at a preshock
`x₀ = F y₀`, with `a = (m⁴ / b)^(1/3)` and `b = u₀'''(y₀) / 6`. -/
theorem tendsto_increment_ratio (h : PreshockData ψ m) {y₀ : ℝ}
    (hy₀ : iteratedDeriv 2 ψ y₀ = -m) :
    Tendsto (fun r => (breakingVelocity ψ m (breakingMap ψ m y₀ + r) -
        breakingVelocity ψ m (breakingMap ψ m y₀)) /
        (-(m ^ 4 / (iteratedDeriv 4 ψ y₀ / 6)) ^ (1 / 3 : ℝ) * cbrt r)) (𝓝[≠] 0) (𝓝 1) := by
  have hm := h.pos
  have hb4 : 0 < iteratedDeriv 4 ψ y₀ := h.nondeg y₀ hy₀
  have hq0 := h.tendsto_disp_div_cbrt hy₀
  generalize iteratedDeriv 4 ψ y₀ = b4 at hb4 hq0 ⊢
  have hb : 0 < b4 / 6 := by positivity
  rw [coeff_eq hm hb]
  have hc : 0 < (m / (b4 / 6)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (div_pos hm hb) _
  generalize (m / (b4 / 6)) ^ (1 / 3 : ℝ) = c at hc hq0 ⊢
  have hlim : Tendsto (fun r => (breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀) / cbrt r / c -
      cbrt r ^ 2 / c) (𝓝[≠] 0) (𝓝 (c / c - 0 ^ 2 / c)) :=
    (hq0.div_const c).sub (((tendsto_cbrt_zero.mono_left nhdsWithin_le_nhds).pow 2).div_const c)
  rw [div_self hc.ne', zero_pow two_ne_zero, zero_div, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ 0 := hr
  simp only [breakingVelocity, h.breakingInv_breakingMap]
  rw [h.disp_identity y₀ r]
  generalize breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀ = s
  have hq : cbrt r ≠ 0 := cbrt_ne_zero hr'
  have hr3 : r = cbrt r ^ 3 := (cbrt_pow_three r).symm
  generalize cbrt r = q at hq hr3 ⊢
  subst hr3
  field_simp
  ring

/-- **Lemma 7.1(b), derivative**: `u_x (x₀ + r) ∼ -(a / 3) |r|^(-2/3)` at a preshock
`x₀ = F y₀`, with `a = (m⁴ / b)^(1/3)` and `b = u₀'''(y₀) / 6`. -/
theorem tendsto_deriv_ratio (h : PreshockData ψ m) {y₀ : ℝ} (hy₀ : iteratedDeriv 2 ψ y₀ = -m) :
    Tendsto (fun r => deriv (breakingVelocity ψ m) (breakingMap ψ m y₀ + r) /
        (-((m ^ 4 / (iteratedDeriv 4 ψ y₀ / 6)) ^ (1 / 3 : ℝ) / 3) * |r| ^ (-(2 / 3) : ℝ)))
      (𝓝[≠] 0) (𝓝 1) := by
  have hm := h.pos
  have hb4 : 0 < iteratedDeriv 4 ψ y₀ := h.nondeg y₀ hy₀
  have hP := (h.tendsto_quadratic hy₀).comp (h.tendsto_disp y₀)
  have hq0 := h.tendsto_disp_div_cbrt hy₀
  generalize iteratedDeriv 4 ψ y₀ = b4 at hb4 hP hq0 ⊢
  have hb : 0 < b4 / 6 := by positivity
  rw [coeff_eq hm hb]
  have hc : 0 < (m / (b4 / 6)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (div_pos hm hb) _
  have hc3 := cube_coeff hm hb
  generalize (m / (b4 / 6)) ^ (1 / 3 : ℝ) = c at hc hc3 hq0 ⊢
  have hD : Tendsto (fun r => iteratedDeriv 2 ψ (breakingInv ψ m (breakingMap ψ m y₀ + r)))
      (𝓝[≠] 0) (𝓝 (-m)) := by
    have hcont : Continuous fun r =>
        iteratedDeriv 2 ψ (breakingInv ψ m (breakingMap ψ m y₀ + r)) :=
      h.continuous_iteratedDeriv_two.comp (h.continuous_breakingInv.comp (continuous_const_add _))
    have h1 := hcont.tendsto 0
    simp only [add_zero, h.breakingInv_breakingMap, hy₀] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hq := hq0.inv₀ hc.ne'
  have hlim := ((hD.const_mul (-3 * m)).div (hP.const_mul (m * c)) (by positivity)).mul
    (hq.pow 2)
  have hval : -3 * m * -m / (m * c * (b4 / 2)) * c⁻¹ ^ 2 = 1 := by
    have e1 : -3 * m * -m / (m * c * (b4 / 2)) * c⁻¹ ^ 2 = 6 * m / (b4 * c ^ 3) := by
      field_simp
      ring
    rw [e1, hc3]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (h.tendsto_disp y₀) self_mem_nhdsWithin,
    (h.tendsto_disp y₀).eventually (h.eventually_lt_iteratedDeriv_two hy₀)] with r hr hs hD'
  have hr' : r ≠ 0 := hr
  have hs' : breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀ ≠ 0 := hs
  simp only [Pi.div_apply, Function.comp_apply, add_sub_cancel] at hD' ⊢
  rw [(h.hasDerivAt_breakingVelocity hD'.ne').deriv, abs_rpow_neg_two_thirds]
  generalize iteratedDeriv 2 ψ (breakingInv ψ m (breakingMap ψ m y₀ + r)) = D at hD' ⊢
  generalize breakingInv ψ m (breakingMap ψ m y₀ + r) - y₀ = s at hs' ⊢
  have hq' : cbrt r ≠ 0 := cbrt_ne_zero hr'
  generalize cbrt r = q at hq' ⊢
  have hDm : D + m ≠ 0 := by linarith
  have hDm' : m + D ≠ 0 := by linarith
  have hD1 : 1 + D / m ≠ 0 := by
    rw [show 1 + D / m = (D + m) / m by field_simp; ring]
    exact div_ne_zero hDm hm.ne'
  field_simp
  ring

/-! ### Lemma 7.1(c): uniform bounds -/

/-- Away from the preshocks the derivative of the velocity is bounded. -/
theorem exists_bound_far (h : PreshockData ψ m) {N : ℕ} {p : Fin N → ℝ}
    (hall : ∀ z ∈ Ico (0 : ℝ) 1, iteratedDeriv 2 ψ z = -m → ∃ i, p i = z) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C₂, ∀ z, (∀ i (k : ℤ), δ / 2 ≤ |z - (breakingMap ψ m (p i) + k)|) →
      |deriv (breakingVelocity ψ m) z| ≤ C₂ := by
  let K : Set ℝ := ⋂ i, ⋂ k : ℤ, {z | δ / 2 ≤ |z - (breakingMap ψ m (p i) + k)|}
  have hmemK : ∀ z, z ∈ K ↔ ∀ i (k : ℤ), δ / 2 ≤ |z - (breakingMap ψ m (p i) + k)| := by
    intro z
    simp only [K, Set.mem_iInter, Set.mem_ofPred_eq]
  have hKc : IsClosed K := isClosed_iInter fun i => isClosed_iInter fun k =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hreg : ∀ z ∈ K, iteratedDeriv 2 ψ (breakingInv ψ m z) ≠ -m := fun z hz =>
    h.ne_of_forall_ne hall fun i k heq => by
      have h1 := (hmemK z).1 hz i k
      rw [heq, sub_self, abs_zero] at h1
      linarith
  obtain ⟨B, hB⟩ := (isCompact_Icc.inter_left hKc :
    IsCompact (K ∩ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (f := deriv (breakingVelocity ψ m))
    (fun z hz => (h.continuousAt_deriv_breakingVelocity (hreg z hz.1)).continuousWithinAt)
  refine ⟨B, fun z hz => ?_⟩
  have hper := periodic_deriv h.periodic_breakingVelocity
  have h1 : deriv (breakingVelocity ψ m) (Int.fract z) = deriv (breakingVelocity ψ m) z := by
    have h2 := hper.sub_int_mul_eq (x := z) ⌊z⌋
    rwa [mul_one, Int.self_sub_floor] at h2
  have hfz : Int.fract z ∈ K ∩ Icc 0 1 := by
    refine ⟨(hmemK _).2 fun i k => ?_, Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
    have h2 := hz i (k + ⌊z⌋)
    rw [← Int.self_sub_floor]
    push_cast at h2
    convert h2 using 2
    ring
  have h3 := hB _ hfz
  rwa [h1, Real.norm_eq_abs] at h3

/-- **Lemma 7.1(c)**: the separation of the preshocks, the bound `|u_x (x_i + r)| ≤ C |r|^(-2/3)`,
the Hölder bound of exponent `1/3` near each preshock, and the bound `|u_x| ≤ C` away from the
preshocks. -/
theorem bounds (h : PreshockData ψ m) {N : ℕ} {p : Fin N → ℝ} (hp : Function.Injective p)
    (hmem : ∀ i, p i ∈ Ico 0 1 ∧ iteratedDeriv 2 ψ (p i) = -m)
    (hall : ∀ z ∈ Ico (0 : ℝ) 1, iteratedDeriv 2 ψ z = -m → ∃ i, p i = z) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      (∀ i j (k : ℤ), (i ≠ j ∨ k ≠ 0) →
        4 * δ < |breakingMap ψ m (p i) + k - breakingMap ψ m (p j)|) ∧
      (∀ i r, 0 < |r| → |r| ≤ 2 * δ →
        |deriv (breakingVelocity ψ m) (breakingMap ψ m (p i) + r)| ≤
          C * |r| ^ (-(2 / 3) : ℝ)) ∧
      (∀ i z z', |z - breakingMap ψ m (p i)| ≤ 2 * δ → |z' - breakingMap ψ m (p i)| ≤ 2 * δ →
        |breakingVelocity ψ m z - breakingVelocity ψ m z'| ≤ 6 * C * |z - z'| ^ (1 / 3 : ℝ)) ∧
      (∀ z, (∀ i (k : ℤ), δ / 2 ≤ |z - (breakingMap ψ m (p i) + k)|) →
        |deriv (breakingVelocity ψ m) z| ≤ C) := by
  have hm := h.pos
  have hA : ∀ i, 0 < (m ^ 4 / (iteratedDeriv 4 ψ (p i) / 6)) ^ (1 / 3 : ℝ) := fun i =>
    Real.rpow_pos_of_pos
      (div_pos (pow_pos hm 4) (div_pos (h.nondeg _ (hmem i).2) (by norm_num))) _
  -- the constant of the bound near the preshocks
  obtain ⟨C₁, hC₁0, hC₁⟩ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ i, 2 * ((m ^ 4 / (iteratedDeriv 4 ψ (p i) / 6)) ^ (1 / 3 : ℝ) / 3) ≤ C₁ :=
    ⟨∑ i, 2 * ((m ^ 4 / (iteratedDeriv 4 ψ (p i) / 6)) ^ (1 / 3 : ℝ) / 3),
      Finset.sum_nonneg fun i _ => by have := hA i; positivity,
      fun i => Finset.single_le_sum
        (f := fun i => 2 * ((m ^ 4 / (iteratedDeriv 4 ψ (p i) / 6)) ^ (1 / 3 : ℝ) / 3))
        (fun j _ => by have := hA j; positivity) (Finset.mem_univ i)⟩
  have hnear : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ i,
      |deriv (breakingVelocity ψ m) (breakingMap ψ m (p i) + r)| ≤
        C₁ * |r| ^ (-(2 / 3) : ℝ) := by
    refine eventually_all.2 fun i => ?_
    have ht := h.tendsto_deriv_ratio (hmem i).2
    filter_upwards [ht.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      ht.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin]
      with r h2 h0 hr
    exact abs_le_of_ratio (hA i) (Real.rpow_pos_of_pos (abs_pos.2 hr) _) (hC₁ i) h0 h2
  obtain ⟨ρ, hρ, hρb⟩ : ∃ ρ > 0, ∀ r : ℝ, 0 < |r| → |r| < ρ → ∀ i,
      |deriv (breakingVelocity ψ m) (breakingMap ψ m (p i) + r)| ≤
        C₁ * |r| ^ (-(2 / 3) : ℝ) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
    obtain ⟨ρ, hρ, hρb⟩ := hnear
    exact ⟨ρ, hρ, fun r hr0 hrρ => hρb (by rwa [Real.dist_eq, sub_zero]) (abs_pos.mp hr0)⟩
  -- separation of the preshocks
  have hXne : ∀ i j (k : ℤ), (i ≠ j ∨ k ≠ 0) →
      breakingMap ψ m (p i) + k - breakingMap ψ m (p j) ≠ 0 := by
    intro i j k hijk heq
    have h1 : breakingMap ψ m (p i + k) = breakingMap ψ m (p j) := by
      rw [breakingMap_add_int h.periodic]
      linarith
    have h2 := h.strictMono_breakingMap.injective h1
    have hi := (hmem i).1
    have hj := (hmem j).1
    have hk1 : (k : ℝ) < 1 := by linarith [hi.1, hj.2]
    have hk2 : (-1 : ℝ) < k := by linarith [hi.2, hj.1]
    have hk : k = 0 := by
      have h3 : k < 1 := by exact_mod_cast hk1
      have h4 : -1 < k := by exact_mod_cast hk2
      omega
    subst hk
    rw [Int.cast_zero, add_zero] at h2
    rcases hijk with hij | hk0
    · exact hij (hp h2)
    · exact hk0 rfl
  have hF1 : breakingMap ψ m 1 = breakingMap ψ m 0 + 1 := by
    simpa using breakingMap_add_one (m := m) h.periodic 0
  have hXrange : ∀ i, breakingMap ψ m 0 ≤ breakingMap ψ m (p i) ∧
      breakingMap ψ m (p i) < breakingMap ψ m 0 + 1 := fun i =>
    ⟨h.monotone_breakingMap (hmem i).1.1, hF1 ▸ h.strictMono_breakingMap (hmem i).1.2⟩
  have hfar : ∀ i j (k : ℤ), 2 ≤ |k| →
      1 < |breakingMap ψ m (p i) + k - breakingMap ψ m (p j)| := by
    intro i j k hk
    have hk' : (2 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hk
    obtain ⟨hi1, hi2⟩ := hXrange i
    obtain ⟨hj1, hj2⟩ := hXrange j
    have hij : |breakingMap ψ m (p j) - breakingMap ψ m (p i)| < 1 := by
      rw [abs_sub_lt_iff]
      constructor <;> linarith
    have h1 := abs_sub_abs_le_abs_sub (k : ℝ) (breakingMap ψ m (p j) - breakingMap ψ m (p i))
    rw [show (k : ℝ) - (breakingMap ψ m (p j) - breakingMap ψ m (p i)) =
      breakingMap ψ m (p i) + k - breakingMap ψ m (p j) by ring] at h1
    linarith
  -- the choice of `δ`
  have hev4 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i j, ∀ k ∈ Icc (-1 : ℤ) 1, (i ≠ j ∨ k ≠ 0) →
      d < |breakingMap ψ m (p i) + k - breakingMap ψ m (p j)| := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      (eventually_all_finite (Set.finite_Icc (-1 : ℤ) 1)).2 fun k _ => ?_
    by_cases hijk : i ≠ j ∨ k ≠ 0
    · exact ((eventually_lt_nhds (abs_pos.2 (hXne i j k hijk))).filter_mono
        nhdsWithin_le_nhds).mono fun d hd _ => hd
    · exact Eventually.of_forall fun d h' => absurd h' hijk
  have hev1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨d, hd0, hd1, hdρ, hdsep⟩ := (hev1.and
    (((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
      (((eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds).and hev4))).exists
  have hd0' : 0 < d := hd0
  have hδ : 0 < d / 4 := by positivity
  have hsep : ∀ i j (k : ℤ), (i ≠ j ∨ k ≠ 0) →
      4 * (d / 4) < |breakingMap ψ m (p i) + k - breakingMap ψ m (p j)| := by
    intro i j k hijk
    rw [show 4 * (d / 4) = d by ring]
    by_cases hk : k ∈ Icc (-1 : ℤ) 1
    · exact hdsep i j k hk hijk
    · have hk2 : 2 ≤ |k| := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hk
        rcases hk with hk | hk
        · rw [abs_of_neg (by omega)]
          omega
        · rw [abs_of_pos (by omega)]
          omega
      linarith [hfar i j k hk2]
  have hreg_near : ∀ i r, 0 < |r| → |r| ≤ 2 * (d / 4) →
      iteratedDeriv 2 ψ (breakingInv ψ m (breakingMap ψ m (p i) + r)) ≠ -m := by
    intro i r hr0 hr
    refine h.ne_of_forall_ne hall fun j k heq => ?_
    by_cases hijk : i ≠ j ∨ -k ≠ 0
    · have h1 := hsep i j (-k) hijk
      rw [show breakingMap ψ m (p i) + ((-k : ℤ) : ℝ) - breakingMap ψ m (p j) = -r by
        push_cast
        linarith, abs_neg] at h1
      linarith
    · obtain ⟨hij, hk⟩ := not_or.mp hijk
      have hij' : i = j := not_not.mp hij
      have hk0 : k = 0 := by
        have := not_not.mp hk
        omega
      subst hij' hk0
      have hr00 : r = 0 := by
        rw [Int.cast_zero, add_zero] at heq
        linarith
      rw [hr00, abs_zero] at hr0
      exact lt_irrefl _ hr0
  -- the constant away from the preshocks
  obtain ⟨C₂, hC₂⟩ := h.exists_bound_far hall hδ
  have hC : 0 ≤ max C₁ C₂ := le_max_of_le_left hC₁0
  refine ⟨d / 4, max C₁ C₂, hδ, hC, hsep, ?_, ?_, ?_⟩
  · intro i r hr0 hr
    have h1 := hρb r hr0 (by linarith) i
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (abs_nonneg r) _))
  · intro i z z' hz hz'
    have hhalf : ∀ σ : ℝ, |σ| = 1 → ∀ r₁ r₂, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 2 * (d / 4) →
        |breakingVelocity ψ m (breakingMap ψ m (p i) + σ * r₂) -
          breakingVelocity ψ m (breakingMap ψ m (p i) + σ * r₁)| ≤
          3 * max C₁ C₂ * (r₂ - r₁) ^ (1 / 3 : ℝ) := by
      intro σ hσ r₁ r₂ h0 h12 h2
      refine abs_sub_le_of_deriv_le
        (v := fun r => breakingVelocity ψ m (breakingMap ψ m (p i) + σ * r)) hC
        (h.continuous_breakingVelocity.comp
          (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
        (fun r hr => ?_) h0 h12 h2
      have hσr : |σ * r| = r := by rw [abs_mul, hσ, one_mul, abs_of_pos hr.1]
      have hreg := hreg_near i (σ * r) (by rw [hσr]; exact hr.1) (by rw [hσr]; exact hr.2.le)
      have hu : HasDerivAt (breakingVelocity ψ m)
          (deriv (breakingVelocity ψ m) (breakingMap ψ m (p i) + σ * r))
          (breakingMap ψ m (p i) + σ * r) :=
        (h.hasDerivAt_breakingVelocity hreg).differentiableAt.hasDerivAt
      have hl : HasDerivAt (fun r => breakingMap ψ m (p i) + σ * r) (σ * 1) r :=
        ((hasDerivAt_id' r).const_mul σ).const_add (breakingMap ψ m (p i))
      have hd0 := hu.comp r hl
      have hd : HasDerivAt (fun r => breakingVelocity ψ m (breakingMap ψ m (p i) + σ * r))
          (deriv (breakingVelocity ψ m) (breakingMap ψ m (p i) + σ * r) * (σ * 1)) r := hd0
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv, mul_one, abs_mul, hσ, mul_one]
      have h1 := hρb (σ * r) (by rw [hσr]; exact hr.1) (by rw [hσr]; linarith [hr.2]) i
      rw [hσr] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hr.1.le _))
    rw [show 6 * max C₁ C₂ = 2 * (3 * max C₁ C₂) by ring]
    refine holder_of_halves (by positivity) (fun r₁ r₂ h0 h12 h2 => ?_)
      (fun r₁ r₂ h0 h12 h2 => ?_) hz hz'
    · simpa only [one_mul] using hhalf 1 (by norm_num) r₁ r₂ h0 h12 h2
    · simpa only [neg_one_mul, ← sub_eq_add_neg] using hhalf (-1) (by norm_num) r₁ r₂ h0 h12 h2
  · intro z hz
    exact (hC₂ z hz).trans (le_max_right _ _)

/-- **Lemma 7.1(b, c)** for a given enumeration `p` of the points of maximum compression in
`[0, 1)`: the velocity at the breaking time satisfies `CubeRootProfile`, with the preshocks
`x_i = F (p i)` and the coefficients `a_i = (m⁴ / b_i)^(1/3)`, `b_i = u₀'''(p i) / 6`. -/
theorem cubeRootProfile (h : PreshockData ψ m) {N : ℕ} {p : Fin N → ℝ}
    (hp : Function.Injective p) (hmem : ∀ i, p i ∈ Ico 0 1 ∧ iteratedDeriv 2 ψ (p i) = -m)
    (hall : ∀ z ∈ Ico (0 : ℝ) 1, iteratedDeriv 2 ψ z = -m → ∃ i, p i = z) :
    CubeRootProfile (breakingVelocity ψ m) (fun i => breakingMap ψ m (p i))
      (fun i => (m ^ 4 / (iteratedDeriv 4 ψ (p i) / 6)) ^ (1 / 3 : ℝ)) where
  periodic := h.periodic_breakingVelocity
  continuous := h.continuous_breakingVelocity
  a_pos i := Real.rpow_pos_of_pos
    (div_pos (pow_pos h.pos 4) (div_pos (h.nondeg _ (hmem i).2) (by norm_num))) _
  differentiableAt z hz :=
    (h.hasDerivAt_breakingVelocity (h.ne_of_forall_ne hall hz)).differentiableAt
  continuousAt_deriv z hz := h.continuousAt_deriv_breakingVelocity (h.ne_of_forall_ne hall hz)
  intervalIntegrable_deriv := h.intervalIntegrable_deriv_breakingVelocity
  integral_deriv := h.integral_deriv_breakingVelocity
  tendsto_increment i := h.tendsto_increment_ratio (hmem i).2
  tendsto_deriv i := h.tendsto_deriv_ratio (hmem i).2
  bounds := h.bounds hp hmem hall

/-! ### Theorem 7.2(iv): the energy at the breaking time -/

/-- **Theorem 7.2(iv), energy at the breaking time**: under `PreshockData ψ m`, the energy of the
velocity at the breaking time equals the initial energy, `∫₀¹ u(x, t*)² dx = ∫₀¹ u₀(y)² dy`. -/
theorem integral_breakingVelocity_sq (h : PreshockData ψ m) :
    ∫ x in (0 : ℝ)..1, breakingVelocity ψ m x ^ 2 = ∫ y in (0 : ℝ)..1, deriv ψ y ^ 2 := by
  have hper : Function.Periodic (fun x => breakingVelocity ψ m x ^ 2) 1 := fun x => by
    simp only [h.periodic_breakingVelocity x]
  have hF1 : breakingMap ψ m 1 = breakingMap ψ m 0 + 1 := by
    simpa using breakingMap_add_one (m := m) h.periodic 0
  have h1 : ∫ x in (0 : ℝ)..1, breakingVelocity ψ m x ^ 2 =
      ∫ x in breakingMap ψ m 0..breakingMap ψ m 1, breakingVelocity ψ m x ^ 2 := by
    have h2 := hper.intervalIntegral_add_eq 0 (breakingMap ψ m 0)
    rw [zero_add] at h2
    rw [h2, hF1]
  have h2 : ∫ x in breakingMap ψ m 0..breakingMap ψ m 1, breakingVelocity ψ m x ^ 2 =
      ∫ y in (0 : ℝ)..1, ((fun x => breakingVelocity ψ m x ^ 2) ∘ breakingMap ψ m) y *
        (1 + iteratedDeriv 2 ψ y / m) :=
    (intervalIntegral.integral_comp_mul_deriv (fun y _ => h.hasDerivAt_breakingMap y)
      ((continuous_const.add (h.continuous_iteratedDeriv_two.div_const m)).continuousOn)
      (h.continuous_breakingVelocity.pow 2)).symm
  have h3 : ∀ y, ((fun x => breakingVelocity ψ m x ^ 2) ∘ breakingMap ψ m) y *
      (1 + iteratedDeriv 2 ψ y / m) =
      deriv ψ y ^ 2 + deriv ψ y ^ 2 * iteratedDeriv 2 ψ y / m := by
    intro y
    simp only [Function.comp_apply, breakingVelocity, h.breakingInv_breakingMap]
    ring
  have h4 : ∫ y in (0 : ℝ)..1, deriv ψ y ^ 2 * iteratedDeriv 2 ψ y = 0 := by
    have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => deriv ψ y ^ 3 / 3)
        (deriv ψ y ^ 2 * iteratedDeriv 2 ψ y) y := by
      intro y _
      have h5 := ((h.hasDerivAt_deriv y).fun_pow 3).div_const 3
      convert h5 using 1
      push_cast
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((h.continuous_deriv.pow 2).mul h.continuous_iteratedDeriv_two).intervalIntegrable 0 1)]
    have h6 : deriv ψ 1 = deriv ψ 0 := by simpa using periodic_deriv h.periodic 0
    rw [h6, sub_self]
  have hi1 : IntervalIntegrable (fun y => deriv ψ y ^ 2) volume 0 1 :=
    (h.continuous_deriv.pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun y => deriv ψ y ^ 2 * iteratedDeriv 2 ψ y / m) volume 0 1 :=
    (((h.continuous_deriv.pow 2).mul h.continuous_iteratedDeriv_two).div_const m).intervalIntegrable
      0 1
  rw [h1, h2]
  simp_rw [h3]
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div, h4, zero_div, add_zero]

end PreshockData

/-- **Lemma 7.1(b, c): the velocity at the breaking time has cube-root singularities.**  Let `ψ`
be a `1`-periodic `C⁴` potential whose initial velocity `u₀ = ψ'` has minimum slope `-m < 0`,
attained only at nondegenerate points (`PreshockData ψ m`).  Then the points of maximum
compression in `[0, 1)` are finitely many and at least one, `y₀, …, y_{N-1}`, and the velocity
`u = u₀ ∘ F⁻¹` at the breaking time `1/m` satisfies `CubeRootProfile` with the preshocks
`x_i = F (y_i)` and the coefficients `a_i = (m⁴ / b_i)^(1/3)`, `b_i = u₀'''(y_i) / 6`: it is
continuous and `1`-periodic, continuously differentiable away from the points `x_i + k`, the
integral of its derivative on every bounded interval, `u (x_i + r) - u (x_i) ∼ -a_i r^(1/3)` and
`u_x (x_i + r) ∼ -(a_i / 3) |r|^(-2/3)` as `r → 0`, and it obeys the uniform bounds of
Lemma 7.1(c). -/
theorem breakingVelocity_cubeRootProfile {ψ : ℝ → ℝ} {m : ℝ} (h : PreshockData ψ m) :
    ∃ (N : ℕ) (y : Fin N → ℝ), 0 < N ∧ Function.Injective y ∧
      (∀ i, y i ∈ Ico 0 1 ∧ iteratedDeriv 2 ψ (y i) = -m) ∧
      (∀ z ∈ Ico (0 : ℝ) 1, iteratedDeriv 2 ψ z = -m → ∃ i, y i = z) ∧
      CubeRootProfile (breakingVelocity ψ m) (fun i => breakingMap ψ m (y i))
        (fun i => (m ^ 4 / (iteratedDeriv 4 ψ (y i) / 6)) ^ (1 / 3 : ℝ)) := by
  have hfin := h.finite_minPoints
  let e := hfin.toFinset.equivFin
  have hinj : Function.Injective fun i => (e.symm i : ℝ) := fun i j hij =>
    e.symm.injective (Subtype.ext hij)
  have hmem : ∀ i, (e.symm i : ℝ) ∈ Ico 0 1 ∧ iteratedDeriv 2 ψ (e.symm i) = -m := fun i =>
    hfin.mem_toFinset.1 (e.symm i).2
  have hall : ∀ z ∈ Ico (0 : ℝ) 1, iteratedDeriv 2 ψ z = -m → ∃ i, (e.symm i : ℝ) = z :=
    fun z hz hz' => ⟨e ⟨z, hfin.mem_toFinset.2 ⟨hz, hz'⟩⟩, by simp⟩
  exact ⟨hfin.toFinset.card, fun i => (e.symm i : ℝ),
    Finset.card_pos.2 (hfin.toFinset_nonempty.2 h.nonempty_minPoints), hinj, hmem, hall,
    h.cubeRootProfile hinj hmem hall⟩

/-! ### The cosine example -/

section CosineExample

open Real

namespace Preshock

/-- The derivative of the cosine potential is the initial velocity `-sin (2 π y) / (2 π)`. -/
theorem hasDerivAt_cosPotential (y : ℝ) :
    HasDerivAt (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) (-Real.sin (2 * π * y) / (2 * π))
      y := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  convert ((hasDerivAt_id' y).const_mul (2 * π)).cos.div_const (4 * π ^ 2) using 1
  field_simp
  ring

/-- The initial velocity of the cosine example, `u₀ y = -sin (2 π y) / (2 π)`. -/
theorem deriv_cosPotential :
    deriv (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) =
      fun y => -Real.sin (2 * π * y) / (2 * π) :=
  funext fun y => (hasDerivAt_cosPotential y).deriv

/-- The slope of the initial velocity in the cosine example, `u₀' y = -cos (2 π y)`. -/
theorem iteratedDeriv_two_cosPotential :
    iteratedDeriv 2 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) =
      fun y => -Real.cos (2 * π * y) := by
  rw [iteratedDeriv_two_eq, deriv_cosPotential]
  funext y
  apply HasDerivAt.deriv
  have hπ : π ≠ 0 := Real.pi_ne_zero
  convert (((hasDerivAt_id' y).const_mul (2 * π)).sin.neg).div_const (2 * π) using 1
  field_simp

/-- `u₀'' y = 2 π sin (2 π y)` in the cosine example. -/
theorem iteratedDeriv_three_cosPotential :
    iteratedDeriv 3 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) =
      fun y => 2 * π * Real.sin (2 * π * y) := by
  rw [show iteratedDeriv 3 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) =
      deriv (iteratedDeriv 2 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2))) from
      iteratedDeriv_succ, iteratedDeriv_two_cosPotential]
  funext y
  apply HasDerivAt.deriv
  convert ((hasDerivAt_id' y).const_mul (2 * π)).cos.neg using 1
  ring

/-- `u₀''' y = 4 π² cos (2 π y)` in the cosine example. -/
theorem iteratedDeriv_four_cosPotential :
    iteratedDeriv 4 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) =
      fun y => 4 * π ^ 2 * Real.cos (2 * π * y) := by
  rw [show iteratedDeriv 4 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) =
      deriv (iteratedDeriv 3 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2))) from
      iteratedDeriv_succ, iteratedDeriv_three_cosPotential]
  funext y
  apply HasDerivAt.deriv
  convert ((hasDerivAt_id' y).const_mul (2 * π)).sin.const_mul (2 * π) using 1
  ring

end Preshock

/-- **The cosine example of the manuscript.**  The potential `ψ y = cos (2 π y) / (4 π²)`, with
initial velocity `u₀ y = -sin (2 π y) / (2 π)` and slope `u₀' y = -cos (2 π y)`, satisfies
`PreshockData ψ 1`; the breaking time is `t* = 1`. -/
theorem preshockData_cos : PreshockData (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) 1 where
  contDiff := by fun_prop
  periodic y := by
    simp only
    rw [show 2 * π * (y + 1) = 2 * π * y + 2 * π by ring, Real.cos_add_two_pi]
  pos := one_pos
  le y := by
    rw [congrFun Preshock.iteratedDeriv_two_cosPotential y]
    exact neg_le_neg (Real.cos_le_one _)
  exists_eq := ⟨0, by rw [congrFun Preshock.iteratedDeriv_two_cosPotential 0]; simp⟩
  nondeg y hy := by
    have h2 : -Real.cos (2 * π * y) = -1 := by
      rw [← hy, congrFun Preshock.iteratedDeriv_two_cosPotential y]
    have hc : Real.cos (2 * π * y) = 1 := by linarith
    have h4 : iteratedDeriv 4 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) y =
        4 * π ^ 2 * Real.cos (2 * π * y) :=
      congrFun Preshock.iteratedDeriv_four_cosPotential y
    rw [h4, hc]
    positivity

/-- In the cosine example the only point of maximum compression in `[0, 1)` is `0`. -/
theorem minPoints_cos :
    {y ∈ Ico (0 : ℝ) 1 | iteratedDeriv 2 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) y = -1} =
      {0} := by
  have h2 : ∀ y, iteratedDeriv 2 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) y =
      -Real.cos (2 * π * y) := fun y => congrFun Preshock.iteratedDeriv_two_cosPotential y
  ext y
  simp only [Set.mem_sep_iff, Set.mem_singleton_iff, h2]
  constructor
  · rintro ⟨hy, hc⟩
    have hc' : Real.cos (2 * π * y) = 1 := by linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc'
    have hny : (n : ℝ) = y :=
      mul_right_cancel₀ (by positivity : 2 * π ≠ 0) (hn.trans (mul_comm _ _))
    have h0 : (0 : ℝ) ≤ n := by rw [hny]; exact hy.1
    have h1 : (n : ℝ) < 1 := by rw [hny]; exact hy.2
    have h0' : (0 : ℤ) ≤ n := by exact_mod_cast h0
    have h1' : n < 1 := by exact_mod_cast h1
    have hn0 : n = 0 := by omega
    rw [← hny, hn0, Int.cast_zero]
  · rintro rfl
    refine ⟨⟨le_rfl, one_pos⟩, ?_⟩
    simp

/-- In the cosine example the coefficient of the cube-root law at the preshock is
`a = (m⁴ / b)^(1/3) = (3 / (2 π²))^(1/3)`, with `m = 1` and `b = u₀'''(0) / 6 = 2 π² / 3`. -/
theorem coeff_cos :
    ((1 : ℝ) ^ 4 / (iteratedDeriv 4 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) 0 / 6)) ^
      (1 / 3 : ℝ) = (3 / (2 * π ^ 2)) ^ (1 / 3 : ℝ) := by
  have h4 : iteratedDeriv 4 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) 0 = 4 * π ^ 2 := by
    rw [congrFun Preshock.iteratedDeriv_four_cosPotential 0]
    simp
  rw [h4]
  congr 1
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **The cosine example: one preshock per period.**  For `ψ y = cos (2 π y) / (4 π²)` the
velocity at the breaking time `t* = 1` satisfies `CubeRootProfile` with the single preshock
`x = 0` in each period and the coefficient `a = (3 / (2 π²))^(1/3)`; in particular
`u r - u 0 ∼ -(3 / (2 π²))^(1/3) r^(1/3)` as `r → 0`. -/
theorem cubeRootProfile_cos :
    CubeRootProfile (breakingVelocity (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) 1)
      (fun _ : Fin 1 => 0) (fun _ => (3 / (2 * π ^ 2)) ^ (1 / 3 : ℝ)) := by
  have h2 : ∀ y, iteratedDeriv 2 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) y =
      -Real.cos (2 * π * y) := fun y => congrFun Preshock.iteratedDeriv_two_cosPotential y
  have hmem : ∀ _ : Fin 1, (0 : ℝ) ∈ Ico 0 1 ∧
      iteratedDeriv 2 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) 0 = -1 :=
    fun _ => ⟨⟨le_rfl, one_pos⟩, by rw [h2]; simp⟩
  have hall : ∀ z ∈ Ico (0 : ℝ) 1,
      iteratedDeriv 2 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) z = -1 →
        ∃ _ : Fin 1, (0 : ℝ) = z := by
    intro z hz hz'
    have hmemz := Set.mem_sep (p := fun y =>
      iteratedDeriv 2 (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) y = -1) hz hz'
    rw [minPoints_cos] at hmemz
    exact ⟨0, (Set.mem_singleton_iff.1 hmemz).symm⟩
  have hP := preshockData_cos.cubeRootProfile (p := fun _ : Fin 1 => (0 : ℝ))
    (fun i j _ => Subsingleton.elim i j) hmem hall
  have hF : breakingMap (fun y => Real.cos (2 * π * y) / (4 * π ^ 2)) 1 0 = 0 := by
    rw [breakingMap, Preshock.deriv_cosPotential]
    simp
  convert hP using 1
  · funext i
    exact hF.symm
  · funext i
    exact coeff_cos.symm

end CosineExample

end Intermittency
