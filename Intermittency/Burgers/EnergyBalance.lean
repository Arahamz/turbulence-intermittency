/-
Intermittency/Burgers/EnergyBalance.lean

The energy balance of a piecewise smooth solution of the Burgers equation: the local flux identity
where the solution is smooth, the Leibniz rule for integrals with moving limits, and the loss of
energy at the shocks at the rate `|J|³ / 12` for each shock of jump `J`.

Author: Arash Hamzehloo, ETH Zurich, 2026
-/
module

public import Mathlib
public import Intermittency.Burgers.Jumps

/-!
# Energy balance of a piecewise smooth Burgers solution

Where a solution of `u_t + u u_x = 0` is smooth, multiplication by `u` gives the local energy
balance `∂_t (u² / 2) + ∂_x (u³ / 3) = 0`.  Energy can therefore be lost only at the shocks.  This
file proves that, for a piecewise smooth solution whose shocks satisfy the Rankine–Hugoniot
condition, each shock removes energy at the rate `|J|³ / 12`, where `J` is its jump, so that the
energy per period decreases at the rate `ε = Σ_j |J_j|³ / 12` between shock interactions.

**Setting.**  In one period the profile at time `t` consists of `N` smooth pieces.  The piece `k`
lives between the shocks `s k t` and `s (k + 1) t`, and there it is given by a `C¹` function
`v k x t` of the two variables (a smooth extension of the piece to the plane; the values outside
the piece play no role).  The shocks repeat with period `1`: `s N t = s 0 t + 1`.  The states on
the two sides of the shock `j` are `shockRight v s t j = v j (s j t) t` (the piece to its right)
and `shockLeft N v s t j = v (j - 1) (s j t) t` (the piece to its left; for `j = 0` this is the
last piece `N - 1` at the translate `s N t` of the shock).  No weak or entropy formulation of the
equation is used: the equation is assumed pointwise on the closed pieces, and the shock speeds
are assumed to satisfy the Rankine–Hugoniot condition.

* `energy_flux_identity`: where `v_t + v v_x = 0` holds at a point, the energy density `v² / 2`
  and the flux `v³ / 3` satisfy `∂_t (v² / 2) + ∂_x (v³ / 3) = 0` there.
* `hasDerivAt_intervalIntegral_param`, `hasDerivAt_intervalIntegral_moving`: the derivative of
  `t ↦ ∫ x in a t..b t, f x t` for a `C¹` function `f`, with fixed and with moving limits (the
  Leibniz rule).
* `hasDerivAt_energy_piece`: the energy of one smooth piece changes only through its end
  points: `d/dt ∫_{a}^{b} v² / 2 = (v_b² / 2) b' - (v_a² / 2) a' - (v_b³ / 3 - v_a³ / 3)`.
* `hasDerivAt_energy_pieces`: the sum over the pieces of one period has the derivative
  `-Σ_j (u₋ j - u₊ j)³ / 12`, where `u₋ j` and `u₊ j` are the left and right states at the
  shock `j` (`shock_energy_loss_rate` at each shock).
* `hasDerivAt_energy_piecewise`: the same for the energy `∫₀¹ u² / 2` of a `1`-periodic velocity
  field which coincides near `t₀` with the pieces between the shocks.
* `tendsto_shockRight`, `tendsto_shockLeft`: if the pieces have positive length at `t₀`, the
  states `u₊ j` and `u₋ j` are the right and left limits of the profile at the shock `j`, so
  that `J j = u₊ j - u₋ j` is the jump of the profile there.
* `hasDerivAt_energy_piecewise_of_lax`: for compressive shocks, `u₊ j ≤ u₋ j` (Lax), the energy
  decreases at the rate `ε = Σ_j |J_j|³ / 12`.
-/

@[expose] public section

open Filter Topology Set MeasureTheory

namespace Intermittency

/-! ### The local energy flux -/

/-- **The local energy balance.**  If the partial derivatives of `v` at `(x, t)` are `a` (in time)
and `b` (in space) and `a + v b = 0` (the Burgers equation at this point), then the energy density
`v² / 2` has time derivative `v a`, the energy flux `v³ / 3` has space derivative `v² b`, and the
two add up to zero: `∂_t (v² / 2) + ∂_x (v³ / 3) = 0`. -/
theorem energy_flux_identity {v : ℝ → ℝ → ℝ} {x t a b : ℝ}
    (ha : HasDerivAt (fun t' => v x t') a t) (hb : HasDerivAt (fun x' => v x' t) b x)
    (hab : a + v x t * b = 0) :
    HasDerivAt (fun t' => v x t' ^ 2 / 2) (v x t * a) t ∧
      HasDerivAt (fun x' => v x' t ^ 3 / 3) (v x t ^ 2 * b) x ∧
      v x t * a + v x t ^ 2 * b = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · convert (ha.fun_pow 2).div_const 2 using 1
    norm_num
    ring
  · convert (hb.fun_pow 3).div_const 3 using 1
    norm_num
    ring
  · linear_combination v x t * hab

/-! ### Differentiation of integrals with moving limits -/

/-- The partial derivative in the second variable of a `C¹` function of two variables. -/
theorem hasDerivAt_snd_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)) (x t : ℝ) :
    HasDerivAt (fun t' => f x t') (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, t) (0, 1)) t := by
  have h1 := ((hf.differentiable one_ne_zero) (x, t)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => ((x, s) : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact h1.comp_hasDerivAt t h2

/-- The partial derivative in the first variable of a `C¹` function of two variables. -/
theorem hasDerivAt_fst_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)) (x t : ℝ) :
    HasDerivAt (fun x' => f x' t) (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, t) (1, 0)) x := by
  have h1 := ((hf.differentiable one_ne_zero) (x, t)).hasFDerivAt
  have h2 : HasDerivAt (fun y : ℝ => ((y, t) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact h1.comp_hasDerivAt x h2

/-- A `C¹` function of two variables is continuous in the first variable. -/
theorem continuous_fst_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)) (t : ℝ) : Continuous fun x => f x t :=
  hf.continuous.comp (continuous_id.prodMk continuous_const)

/-- The time derivative of a `C¹` function of two variables is continuous in space. -/
theorem continuous_deriv_snd_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)) (t : ℝ) :
    Continuous fun x => deriv (fun t' => f x t') t := by
  have e : (fun x => deriv (fun t' => f x t') t) =
      fun x => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, t) (0, 1) :=
    funext fun x => (hasDerivAt_snd_of_contDiff hf x t).deriv
  rw [e]
  exact ((hf.continuous_fderiv one_ne_zero).comp
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const

/-- The space derivative of a `C¹` function of two variables is continuous in space. -/
theorem continuous_deriv_fst_of_contDiff {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)) (t : ℝ) :
    Continuous fun x => deriv (fun x' => f x' t) x := by
  have e : (fun x => deriv (fun x' => f x' t) x) =
      fun x => fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, t) (1, 0) :=
    funext fun x => (hasDerivAt_fst_of_contDiff hf x t).deriv
  rw [e]
  exact ((hf.continuous_fderiv one_ne_zero).comp
    (continuous_id.prodMk continuous_const)).clm_apply continuous_const

/-- **Differentiation under the integral sign.**  For a `C¹` function `f` of two variables and
fixed limits, `d/dt ∫ x in a..b, f x t = ∫ x in a..b, ∂_t f x t`. -/
theorem hasDerivAt_intervalIntegral_param {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)) (a b t₀ : ℝ) :
    HasDerivAt (fun t => ∫ x in a..b, f x t) (∫ x in a..b, deriv (fun t => f x t) t₀) t₀ := by
  set F : ℝ × ℝ → ℝ := fun p => f p.1 p.2
  have hc : Continuous fun p : ℝ × ℝ => fderiv ℝ F p (0, 1) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_closedBall t₀ 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) (F := fun t x => f x t) (F' := fun t x => fderiv ℝ F (x, t) (0, 1))
    (x₀ := t₀) (bound := fun _ => C) (Metric.ball_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t => (continuous_fst_of_contDiff hf t).aestronglyMeasurable)
    ((continuous_fst_of_contDiff hf t₀).intervalIntegrable a b)
    ((hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun x hx t ht =>
      hC (x, t) (Set.mk_mem_prod (uIoc_subset_uIcc hx) (Metric.ball_subset_closedBall ht)))
    intervalIntegrable_const
    (Eventually.of_forall fun x _ t _ => hasDerivAt_snd_of_contDiff hf x t)
  have e : (fun x => deriv (fun t => f x t) t₀) = fun x => fderiv ℝ F (x, t₀) (0, 1) :=
    funext fun x => (hasDerivAt_snd_of_contDiff hf x t₀).deriv
  rw [e]
  exact key.2

/-- **The Leibniz rule with moving limits.**  For a `C¹` function `f` of two variables and limits
`a`, `b` differentiable at `t₀`,
`d/dt ∫ x in a t..b t, f x t = f (b t₀) t₀ b' - f (a t₀) t₀ a' + ∫ x in a t₀..b t₀, ∂_t f x t₀`
at `t = t₀`. -/
theorem hasDerivAt_intervalIntegral_moving {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)) {a b : ℝ → ℝ} {a' b' t₀ : ℝ}
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀) :
    HasDerivAt (fun t => ∫ x in a t..b t, f x t)
      (f (b t₀) t₀ * b' - f (a t₀) t₀ * a' + ∫ x in a t₀..b t₀, deriv (fun t => f x t) t₀)
      t₀ := by
  -- the primitive `Φ (u, t) = ∫ x in 0..u, f x t` is `C¹` in both variables
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × ℝ → ℝ, Φ = fun p => ∫ x in (0 : ℝ)..p.1, f x p.2 := ⟨_, rfl⟩
  have hΦ : ContDiff ℝ 1 Φ := by
    have e : Φ = fun p => p.1 * ∫ y in (0 : ℝ)..1, f (p.1 * y) p.2 := by
      rw [hΦdef]
      funext p
      have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
        (f := fun z => f z p.2) p.1
      simp only [mul_zero, mul_one] at h
      exact h.symm
    rw [e]
    have h1 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ => f (q.1.1 * q.2) q.1.2) :=
      hf.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd)
    exact contDiff_fst.mul h1.parametric_intervalIntegral
  have hΦd : ∀ p, HasFDerivAt Φ (fderiv ℝ Φ p) p := fun p =>
    ((hΦ.differentiable one_ne_zero) p).hasFDerivAt
  -- its partial derivatives
  have hΦ1 : ∀ u t, fderiv ℝ Φ (u, t) (1, 0) = f u t := by
    intro u t
    have h1 : HasDerivAt (fun v => Φ (v, t)) (fderiv ℝ Φ (u, t) (1, 0)) u :=
      (hΦd (u, t)).comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))
    have h2 : HasDerivAt (fun v => Φ (v, t)) (f u t) u := by
      rw [hΦdef]
      exact ((continuous_fst_of_contDiff hf t).integral_hasStrictDerivAt 0 u).hasDerivAt
    exact h1.unique h2
  have hΦ2 : ∀ u t, fderiv ℝ Φ (u, t) (0, 1) =
      ∫ x in (0 : ℝ)..u, deriv (fun t' => f x t') t := by
    intro u t
    have h1 : HasDerivAt (fun s => Φ (u, s)) (fderiv ℝ Φ (u, t) (0, 1)) t :=
      (hΦd (u, t)).comp_hasDerivAt t ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
    have h2 : HasDerivAt (fun s => Φ (u, s))
        (∫ x in (0 : ℝ)..u, deriv (fun t' => f x t') t) t := by
      rw [hΦdef]
      exact hasDerivAt_intervalIntegral_param hf 0 u t
    exact h1.unique h2
  -- the chain rule along `t ↦ (c t, t)`
  have hchain : ∀ {c : ℝ → ℝ} {c' : ℝ}, HasDerivAt c c' t₀ →
      HasDerivAt (fun t => Φ (c t, t))
        (f (c t₀) t₀ * c' + ∫ x in (0 : ℝ)..c t₀, deriv (fun t => f x t) t₀) t₀ := by
    intro c c' hc
    have h1 : HasDerivAt (fun t => Φ (c t, t)) (fderiv ℝ Φ (c t₀, t₀) (c', 1)) t₀ :=
      (hΦd (c t₀, t₀)).comp_hasDerivAt (f := fun t => (c t, t)) t₀
        (hc.prodMk (hasDerivAt_id' t₀))
    have e : ((c', 1) : ℝ × ℝ) = c' • ((1, 0) : ℝ × ℝ) + ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [e, map_add, map_smul, hΦ1, hΦ2, smul_eq_mul] at h1
    convert h1 using 1
    ring
  have hsplit : (fun t => ∫ x in a t..b t, f x t) = fun t => Φ (b t, t) - Φ (a t, t) := by
    funext t
    rw [hΦdef]
    exact (intervalIntegral.integral_interval_sub_left
      ((continuous_fst_of_contDiff hf t).intervalIntegrable _ _)
      ((continuous_fst_of_contDiff hf t).intervalIntegrable _ _)).symm
  rw [hsplit]
  convert (hchain hb).sub (hchain ha) using 1
  have hcd := continuous_deriv_snd_of_contDiff hf t₀
  rw [← intervalIntegral.integral_interval_sub_left (hcd.intervalIntegrable 0 (b t₀))
    (hcd.intervalIntegrable 0 (a t₀))]
  ring

/-! ### The energy of one smooth piece -/

/-- **The energy of a smooth piece changes only through its end points.**  Let `v` be `C¹` in
both variables and solve `v_t + v v_x = 0` at time `t₀` on the closed piece between `a t₀` and
`b t₀`, whose end points move with the velocities `a'` and `b'`.  Then
`d/dt ∫ x in a t..b t, v² / 2 = (v_b² / 2) b' - (v_a² / 2) a' - (v_b³ / 3 - v_a³ / 3)` at `t₀`,
where `v_a`, `v_b` are the values of `v` at the end points: the energy changes by the transport
of energy through the moving end points and by the energy flux `v³ / 3` across them. -/
theorem hasDerivAt_energy_piece {v : ℝ → ℝ → ℝ}
    (hv : ContDiff ℝ 1 (fun p : ℝ × ℝ => v p.1 p.2)) {a b : ℝ → ℝ} {a' b' t₀ : ℝ}
    (ha : HasDerivAt a a' t₀) (hb : HasDerivAt b b' t₀)
    (hpde : ∀ x ∈ uIcc (a t₀) (b t₀),
      deriv (fun t => v x t) t₀ + v x t₀ * deriv (fun x' => v x' t₀) x = 0) :
    HasDerivAt (fun t => ∫ x in a t..b t, v x t ^ 2 / 2)
      (v (b t₀) t₀ ^ 2 / 2 * b' - v (a t₀) t₀ ^ 2 / 2 * a' -
        (v (b t₀) t₀ ^ 3 / 3 - v (a t₀) t₀ ^ 3 / 3)) t₀ := by
  have hf : ContDiff ℝ 1 (fun p : ℝ × ℝ => v p.1 p.2 ^ 2 / 2) := (hv.pow 2).div_const 2
  have h := hasDerivAt_intervalIntegral_moving (f := fun x t => v x t ^ 2 / 2) hf ha hb
  have hdx : ∀ x, HasDerivAt (fun x' => v x' t₀) (deriv (fun x' => v x' t₀) x) x := fun x =>
    (hasDerivAt_fst_of_contDiff hv x t₀).differentiableAt.hasDerivAt
  have hdt : ∀ x, HasDerivAt (fun t => v x t) (deriv (fun t => v x t) t₀) t₀ := fun x =>
    (hasDerivAt_snd_of_contDiff hv x t₀).differentiableAt.hasDerivAt
  have hint : ∫ x in a t₀..b t₀, deriv (fun t => v x t ^ 2 / 2) t₀ =
      -(v (b t₀) t₀ ^ 3 / 3 - v (a t₀) t₀ ^ 3 / 3) := by
    have hEq : EqOn (fun x => deriv (fun t => v x t ^ 2 / 2) t₀)
        (fun x => -(v x t₀ ^ 2 * deriv (fun x' => v x' t₀) x)) (uIcc (a t₀) (b t₀)) := by
      intro x hx
      have hflux := energy_flux_identity (hdt x) (hdx x) (hpde x hx)
      show deriv (fun t => v x t ^ 2 / 2) t₀ = -(v x t₀ ^ 2 * deriv (fun x' => v x' t₀) x)
      rw [hflux.1.deriv]
      linear_combination hflux.2.2
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x' => v x' t₀ ^ 3 / 3)
      (fun x hx => ?_) ?_
    · exact (energy_flux_identity (hdt x) (hdx x) (hpde x hx)).2.1
    · exact (((continuous_fst_of_contDiff hv t₀).pow 2).mul
        (continuous_deriv_fst_of_contDiff hv t₀)).intervalIntegrable _ _
  rw [hint, ← sub_eq_add_neg] at h
  exact h

/-! ### The shocks of a piecewise smooth profile -/

/-- The state on the right of the shock `j` at time `t`: the value at `s j t` of the piece `j`,
which lies to the right of the shock. -/
def shockRight (v : ℕ → ℝ → ℝ → ℝ) (s : ℕ → ℝ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  v j (s j t) t

/-- The state on the left of the shock `j` at time `t`: the value at `s j t` of the piece `j - 1`,
which lies to the left of the shock.  For `j = 0` the piece on the left is the last piece `N - 1`
of the previous period, and the state is its value at `s N t`, the translate of `s 0 t` by one
period. -/
def shockLeft (N : ℕ) (v : ℕ → ℝ → ℝ → ℝ) (s : ℕ → ℝ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then v (N - 1) (s N t) t else v (j - 1) (s j t) t

/-- The left state at the shock `0` is the value of the last piece at `s N t`. -/
theorem shockLeft_zero {N : ℕ} {v : ℕ → ℝ → ℝ → ℝ} {s : ℕ → ℝ → ℝ} {t : ℝ} :
    shockLeft N v s t 0 = v (N - 1) (s N t) t := by
  simp [shockLeft]

/-- The left state at the shock `k + 1` is the value of the piece `k` at `s (k + 1) t`. -/
theorem shockLeft_succ {N : ℕ} {v : ℕ → ℝ → ℝ → ℝ} {s : ℕ → ℝ → ℝ} {t : ℝ} (k : ℕ) :
    shockLeft N v s t (k + 1) = v k (s (k + 1) t) t := by
  simp [shockLeft]

/-- **The energy balance of the pieces of one period.**  Let the profile in one period consist
of `N` pieces, the piece `k` given by a `C¹` function `v k` between the shocks `s k t` and
`s (k + 1) t`, with `s N t = s 0 t + 1`.  Suppose that at time `t₀` the shocks move with the
velocities `σ j`, that each piece solves `v_t + v v_x = 0` on its closed interval, and that each
shock satisfies the Rankine–Hugoniot condition `σ j = (u₋ j + u₊ j) / 2`, where `u₋ j` and `u₊ j`
are the states on the left and on the right of the shock.  Then the total energy of the pieces,
`Σ_k ∫_{s k t}^{s (k + 1) t} v k² / 2`, has the derivative `-Σ_j (u₋ j - u₊ j)³ / 12` at `t₀`:
energy changes only at the shocks, each at the rate of `shock_energy_loss_rate`. -/
theorem hasDerivAt_energy_pieces {N : ℕ} {s : ℕ → ℝ → ℝ} {v : ℕ → ℝ → ℝ → ℝ} {σ : ℕ → ℝ}
    {t₀ : ℝ} (hperiod : ∀ t, s N t = s 0 t + 1)
    (hv : ∀ k < N, ContDiff ℝ 1 (fun p : ℝ × ℝ => v k p.1 p.2))
    (hs : ∀ j ≤ N, HasDerivAt (s j) (σ j) t₀)
    (hpde : ∀ k < N, ∀ x ∈ uIcc (s k t₀) (s (k + 1) t₀),
      deriv (fun t => v k x t) t₀ + v k x t₀ * deriv (fun x' => v k x' t₀) x = 0)
    (hRH : ∀ j < N, σ j = (shockLeft N v s t₀ j + shockRight v s t₀ j) / 2) :
    HasDerivAt (fun t => ∑ k ∈ Finset.range N, ∫ x in s k t..s (k + 1) t, v k x t ^ 2 / 2)
      (-∑ j ∈ Finset.range N, (shockLeft N v s t₀ j - shockRight v s t₀ j) ^ 3 / 12) t₀ := by
  have hpiece : ∀ k ∈ Finset.range N,
      HasDerivAt (fun t => ∫ x in s k t..s (k + 1) t, v k x t ^ 2 / 2)
        ((v k (s (k + 1) t₀) t₀ ^ 2 / 2 * σ (k + 1) - v k (s (k + 1) t₀) t₀ ^ 3 / 3) -
          (shockRight v s t₀ k ^ 2 / 2 * σ k - shockRight v s t₀ k ^ 3 / 3)) t₀ := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := hasDerivAt_energy_piece (hv k hk) (hs k hk.le) (hs (k + 1) hk) (hpde k hk)
    convert h using 1
    simp only [shockRight]
    ring
  have hσN : σ N = σ 0 := by
    have h1 : HasDerivAt (s N) (σ 0) t₀ := by
      rw [show s N = fun t => s 0 t + 1 from funext hperiod]
      exact (hs 0 (Nat.zero_le N)).add_const 1
    exact (hs N le_rfl).unique h1
  have hshift : ∑ k ∈ Finset.range N,
      (v k (s (k + 1) t₀) t₀ ^ 2 / 2 * σ (k + 1) - v k (s (k + 1) t₀) t₀ ^ 3 / 3) =
      ∑ j ∈ Finset.range N,
        (shockLeft N v s t₀ j ^ 2 / 2 * σ j - shockLeft N v s t₀ j ^ 3 / 3) := by
    rcases N with _ | n
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ', shockLeft_zero, ← hσN,
        Nat.add_sub_cancel]
      simp only [shockLeft_succ]
  have htotal : ∑ k ∈ Finset.range N,
      ((v k (s (k + 1) t₀) t₀ ^ 2 / 2 * σ (k + 1) - v k (s (k + 1) t₀) t₀ ^ 3 / 3) -
        (shockRight v s t₀ k ^ 2 / 2 * σ k - shockRight v s t₀ k ^ 3 / 3)) =
      -∑ j ∈ Finset.range N, (shockLeft N v s t₀ j - shockRight v s t₀ j) ^ 3 / 12 := by
    rw [Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := shock_energy_loss_rate (hRH j (Finset.mem_range.mp hj))
    linear_combination -h
  have h := HasDerivAt.fun_sum hpiece
  rw [htotal] at h
  exact h

/-! ### The energy of the velocity field -/

/-- **Energy loss of a piecewise smooth periodic velocity field.**  Let `u x t` be `1`-periodic in
`x`, and suppose that for all times near `t₀` the shocks are ordered, `s k t ≤ s (k + 1) t`, and
`u` coincides with the piece `v k` strictly between `s k t` and `s (k + 1) t`.  Under the
hypotheses of `hasDerivAt_energy_pieces` at `t₀`, the energy per period `∫₀¹ u² / 2` has the
derivative `-Σ_j (u₋ j - u₊ j)³ / 12` at `t₀`. -/
theorem hasDerivAt_energy_piecewise {N : ℕ} {s : ℕ → ℝ → ℝ} {v : ℕ → ℝ → ℝ → ℝ} {σ : ℕ → ℝ}
    {u : ℝ → ℝ → ℝ} {t₀ : ℝ} (hu : ∀ t, Function.Periodic (fun x => u x t) 1)
    (hperiod : ∀ t, s N t = s 0 t + 1)
    (hv : ∀ k < N, ContDiff ℝ 1 (fun p : ℝ × ℝ => v k p.1 p.2))
    (hpieces : ∀ᶠ t in 𝓝 t₀, ∀ k < N,
      s k t ≤ s (k + 1) t ∧ ∀ x ∈ Ioo (s k t) (s (k + 1) t), u x t = v k x t)
    (hs : ∀ j ≤ N, HasDerivAt (s j) (σ j) t₀)
    (hpde : ∀ k < N, ∀ x ∈ uIcc (s k t₀) (s (k + 1) t₀),
      deriv (fun t => v k x t) t₀ + v k x t₀ * deriv (fun x' => v k x' t₀) x = 0)
    (hRH : ∀ j < N, σ j = (shockLeft N v s t₀ j + shockRight v s t₀ j) / 2) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..1, u x t ^ 2 / 2)
      (-∑ j ∈ Finset.range N, (shockLeft N v s t₀ j - shockRight v s t₀ j) ^ 3 / 12) t₀ := by
  refine (hasDerivAt_energy_pieces hperiod hv hs hpde hRH).congr_of_eventuallyEq ?_
  filter_upwards [hpieces] with t ht
  have hper2 : Function.Periodic (fun x => u x t ^ 2 / 2) 1 := fun x => by
    show u (x + 1) t ^ 2 / 2 = u x t ^ 2 / 2
    rw [show u (x + 1) t = u x t from hu t x]
  have hEq : ∀ k < N, EqOn (fun x => v k x t ^ 2 / 2) (fun x => u x t ^ 2 / 2)
      (uIoo (s k t) (s (k + 1) t)) := by
    intro k hk x hx
    rw [uIoo_of_le (ht k hk).1] at hx
    show v k x t ^ 2 / 2 = u x t ^ 2 / 2
    rw [(ht k hk).2 x hx]
  have e1 : ∫ x in (0 : ℝ)..1, u x t ^ 2 / 2 = ∫ x in s 0 t..s N t, u x t ^ 2 / 2 := by
    rw [hperiod t]
    have h := hper2.intervalIntegral_add_eq 0 (s 0 t)
    rw [zero_add] at h
    exact h
  rw [e1, ← intervalIntegral.sum_integral_adjacent_intervals fun k hk =>
    (((continuous_fst_of_contDiff (hv k hk) t).pow 2).div_const 2).intervalIntegrable _ _
      |>.congr_uIoo (hEq k hk)]
  refine Finset.sum_congr rfl fun k hk => ?_
  exact (intervalIntegral.integral_congr_uIoo (hEq k (Finset.mem_range.mp hk))).symm

/-- **The right state is the right limit of the profile.**  If the pieces have positive length at
time `t₀` and `u` coincides with the piece `v k` strictly between `s k t₀` and `s (k + 1) t₀`, then
`u (·, t₀)` tends to the right state `u₊ j` as `x` decreases to the shock `s j t₀`. -/
theorem tendsto_shockRight {N : ℕ} {s : ℕ → ℝ → ℝ} {v : ℕ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {t₀ : ℝ} (hv : ∀ k < N, ContDiff ℝ 1 (fun p : ℝ × ℝ => v k p.1 p.2))
    (hlt : ∀ k < N, s k t₀ < s (k + 1) t₀)
    (hpieces : ∀ k < N, ∀ x ∈ Ioo (s k t₀) (s (k + 1) t₀), u x t₀ = v k x t₀) {j : ℕ}
    (hj : j < N) :
    Tendsto (fun x => u x t₀) (𝓝[>] (s j t₀)) (𝓝 (shockRight v s t₀ j)) := by
  have hc : Tendsto (fun x => v j x t₀) (𝓝[>] (s j t₀)) (𝓝 (v j (s j t₀) t₀)) :=
    ((continuous_fst_of_contDiff (hv j hj) t₀).tendsto _).mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (hlt j hj)] with x hx
  exact (hpieces j hj x hx).symm

/-- **The left state is the left limit of the profile.**  Under the hypotheses of
`tendsto_shockRight`, and if `u (·, t₀)` is `1`-periodic and `s N t₀ = s 0 t₀ + 1`, then
`u (·, t₀)` tends to the left state `u₋ j` as `x` increases to the shock `s j t₀`.  For `j = 0`
the limit comes from the last piece of the previous period. -/
theorem tendsto_shockLeft {N : ℕ} {s : ℕ → ℝ → ℝ} {v : ℕ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {t₀ : ℝ} (hu : Function.Periodic (fun x => u x t₀) 1) (hperiod : s N t₀ = s 0 t₀ + 1)
    (hv : ∀ k < N, ContDiff ℝ 1 (fun p : ℝ × ℝ => v k p.1 p.2))
    (hlt : ∀ k < N, s k t₀ < s (k + 1) t₀)
    (hpieces : ∀ k < N, ∀ x ∈ Ioo (s k t₀) (s (k + 1) t₀), u x t₀ = v k x t₀) {j : ℕ}
    (hj : j < N) :
    Tendsto (fun x => u x t₀) (𝓝[<] (s j t₀)) (𝓝 (shockLeft N v s t₀ j)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have hN : N - 1 < N := Nat.sub_lt hj Nat.one_pos
    have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hj
    have hlt' : s (N - 1) t₀ < s N t₀ := by
      have h := hlt (N - 1) hN
      rwa [hN1] at h
    have hc : Tendsto (fun x => v (N - 1) (x + 1) t₀) (𝓝[<] (s 0 t₀))
        (𝓝 (v (N - 1) (s N t₀) t₀)) := by
      have h1 : Continuous fun x => v (N - 1) (x + 1) t₀ :=
        (continuous_fst_of_contDiff (hv (N - 1) hN) t₀).comp (continuous_id.add continuous_const)
      have h2 : Tendsto (fun x => v (N - 1) (x + 1) t₀) (𝓝[<] (s 0 t₀))
          (𝓝 (v (N - 1) (s 0 t₀ + 1) t₀)) :=
        (h1.tendsto (s 0 t₀)).mono_left nhdsWithin_le_nhds
      rwa [← hperiod] at h2
    rw [shockLeft_zero]
    refine hc.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show s (N - 1) t₀ - 1 < s 0 t₀ by linarith)] with x hx
    have hx1 : x + 1 ∈ Ioo (s (N - 1) t₀) (s (N - 1 + 1) t₀) := by
      rw [hN1, hperiod]
      constructor <;> linarith [hx.1, hx.2]
    rw [← hpieces (N - 1) hN (x + 1) hx1]
    exact hu x
  · have hj1 : j - 1 < N := by omega
    have hj2 : j - 1 + 1 = j := Nat.sub_add_cancel hj0
    have hlt' : s (j - 1) t₀ < s j t₀ := by
      have h := hlt (j - 1) hj1
      rwa [hj2] at h
    have hc : Tendsto (fun x => v (j - 1) x t₀) (𝓝[<] (s j t₀)) (𝓝 (v (j - 1) (s j t₀) t₀)) :=
      ((continuous_fst_of_contDiff (hv (j - 1) hj1) t₀).tendsto _).mono_left nhdsWithin_le_nhds
    have e : shockLeft N v s t₀ j = v (j - 1) (s j t₀) t₀ := by
      rw [← hj2, shockLeft_succ, hj2]
    rw [e]
    refine hc.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hlt'] with x hx
    have hx1 : x ∈ Ioo (s (j - 1) t₀) (s (j - 1 + 1) t₀) := by
      rw [hj2]
      exact hx
    exact (hpieces (j - 1) hj1 x hx1).symm

/-- **The energy decreases at the rate `ε = Σ_j |J_j|³ / 12`.**  Under the hypotheses of
`hasDerivAt_energy_piecewise`, if every shock is compressive, `u₊ j ≤ u₋ j` (the Lax condition),
then the energy per period `∫₀¹ u² / 2` has the derivative `-Σ_j |u₊ j - u₋ j|³ / 12` at `t₀`.
By `tendsto_shockRight` and `tendsto_shockLeft`, `J j = u₊ j - u₋ j` is the jump of the profile
at the shock `j` when the pieces have positive length. -/
theorem hasDerivAt_energy_piecewise_of_lax {N : ℕ} {s : ℕ → ℝ → ℝ} {v : ℕ → ℝ → ℝ → ℝ}
    {σ : ℕ → ℝ} {u : ℝ → ℝ → ℝ} {t₀ : ℝ} (hu : ∀ t, Function.Periodic (fun x => u x t) 1)
    (hperiod : ∀ t, s N t = s 0 t + 1)
    (hv : ∀ k < N, ContDiff ℝ 1 (fun p : ℝ × ℝ => v k p.1 p.2))
    (hpieces : ∀ᶠ t in 𝓝 t₀, ∀ k < N,
      s k t ≤ s (k + 1) t ∧ ∀ x ∈ Ioo (s k t) (s (k + 1) t), u x t = v k x t)
    (hs : ∀ j ≤ N, HasDerivAt (s j) (σ j) t₀)
    (hpde : ∀ k < N, ∀ x ∈ uIcc (s k t₀) (s (k + 1) t₀),
      deriv (fun t => v k x t) t₀ + v k x t₀ * deriv (fun x' => v k x' t₀) x = 0)
    (hRH : ∀ j < N, σ j = (shockLeft N v s t₀ j + shockRight v s t₀ j) / 2)
    (hlax : ∀ j < N, shockRight v s t₀ j ≤ shockLeft N v s t₀ j) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..1, u x t ^ 2 / 2)
      (-∑ j ∈ Finset.range N, |shockRight v s t₀ j - shockLeft N v s t₀ j| ^ 3 / 12) t₀ := by
  have e : ∑ j ∈ Finset.range N, |shockRight v s t₀ j - shockLeft N v s t₀ j| ^ 3 / 12 =
      ∑ j ∈ Finset.range N, (shockLeft N v s t₀ j - shockRight v s t₀ j) ^ 3 / 12 :=
    Finset.sum_congr rfl fun j hj => by
      rw [abs_of_nonpos (sub_nonpos.mpr (hlax j (Finset.mem_range.mp hj))), neg_sub]
  rw [e]
  exact hasDerivAt_energy_piecewise hu hperiod hv hpieces hs hpde hRH

end Intermittency
