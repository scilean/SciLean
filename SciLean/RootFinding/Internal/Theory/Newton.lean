/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Newton's method: the exact recurrence

`Roots.newtonStep` is the textbook Newton step on `ℝ`; `Theory.Roots.newtonStep_quadratic` is its
local quadratic convergence. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Roots

/-- The exact Newton step. -/
noncomputable def newtonStep (f : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / deriv f x

end SciLean.Roots

namespace SciLean.Theory.Roots

open SciLean.Roots

/-- The first-order Taylor polynomial of a differentiable `f` at `x`, evaluated at `z`, over the
interval between them: `f x + f' x * (z - x)`.
Proof: routine. -/
theorem taylorWithinEval_one_uIcc (f : ℝ → ℝ) (x z : ℝ) (hx : x ≠ z)
    (hd : DifferentiableAt ℝ f x) :
    taylorWithinEval f 1 (Set.uIcc x z) x z = f x + deriv f x * (z - x) := by
  have hu : UniqueDiffWithinAt ℝ (Set.uIcc x z) x :=
    uniqueDiffOn_uIcc hx x Set.left_mem_uIcc
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
    hd.derivWithin hu]
  simp [mul_comm]

/-- The Newton step is the Lagrange-remainder identity: for a `C²` function `f` with `f z = 0`
and `f' x ≠ 0`, `newtonStep f x - z = f''(ξ) * (z - x)² / (2 * f' x)` for some `ξ` strictly between
`x` and `z`.
Proof: routine (Taylor with Lagrange remainder of order one around `x`, evaluated at `z`). -/
theorem newtonStep_sub_eq (f : ℝ → ℝ) (z x : ℝ) (hf : ContDiff ℝ 2 f) (h0 : f z = 0)
    (hx : x ≠ z) (h1 : deriv f x ≠ 0) :
    ∃ ξ ∈ Set.uIoo x z,
      newtonStep f x - z = iteratedDeriv 2 f ξ * (z - x) ^ 2 / (2 * deriv f x) := by
  have hd : DifferentiableAt ℝ f x := (hf.differentiable (by norm_num)) x
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hx
    (hf.contDiffOn.mono (Set.subset_univ _))
  rw [taylorWithinEval_one_uIcc f x z hx hd, h0] at h
  refine ⟨ξ, hξ, ?_⟩
  unfold newtonStep
  norm_num [Nat.factorial] at h
  field_simp
  linarith

/-- Local quadratic convergence of the Newton step at a simple root of a `C²` function:
`|newtonStep f x - x*| ≤ C * |x - x*|²` near `x*`.
Proof: routine (Taylor with Lagrange remainder around x, evaluated at the root; `f'` stays away
from zero and `f''` is bounded near the root). -/
theorem newtonStep_quadratic (f : ℝ → ℝ) (z : ℝ) (hf : ContDiff ℝ 2 f) (h0 : f z = 0)
    (h1 : deriv f z ≠ 0) :
    ∃ δ > 0, ∃ C, ∀ x, |x - z| < δ → |newtonStep f x - z| ≤ C * |x - z| ^ 2 := by
  have hpos : 0 < |deriv f z| := abs_pos.mpr h1
  -- `f'` stays away from zero near `z`
  have hc1 : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  obtain ⟨δ₁, hδ₁, hd1⟩ := Metric.continuousAt_iff.mp hc1.continuousAt (|deriv f z| / 2)
    (by positivity)
  -- `f''` is bounded near `z`
  have hc2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  obtain ⟨M, hM⟩ := (isCompact_closedBall z 1).exists_bound_of_continuousOn hc2.continuousOn
  refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, M / |deriv f z|, fun x hx => ?_⟩
  rcases eq_or_ne x z with rfl | hxz
  · simp [newtonStep, h0]
  have hxδ₁ : |x - z| < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx1 : |x - z| < 1 := lt_of_lt_of_le hx (min_le_right _ _)
  have hfx : |deriv f z| / 2 < |deriv f x| := by
    have := hd1 (by simpa [Real.dist_eq] using hxδ₁)
    rw [Real.dist_eq] at this
    have h2 := abs_sub_abs_le_abs_sub (deriv f z) (deriv f x)
    rw [abs_sub_comm] at this
    linarith
  have hfx0 : deriv f x ≠ 0 := by
    intro h
    rw [h, abs_zero] at hfx
    linarith
  obtain ⟨ξ, hξ, e⟩ := newtonStep_sub_eq f z x hf h0 hxz hfx0
  have hξz : |ξ - z| ≤ 1 := by
    rcases lt_or_gt_of_ne hxz with h | h
    · rw [Set.uIoo_of_lt h] at hξ
      rw [abs_le]; constructor <;> linarith [abs_lt.mp hx1, hξ.1, hξ.2]
    · rw [Set.uIoo_of_gt h] at hξ
      rw [abs_le]; constructor <;> linarith [abs_lt.mp hx1, hξ.1, hξ.2]
  have hMξ : |iteratedDeriv 2 f ξ| ≤ M := by
    simpa using hM ξ (by simpa [Metric.mem_closedBall, Real.dist_eq] using hξz)
  rw [e, abs_div, abs_mul, abs_pow, abs_sub_comm z x, abs_mul, abs_two]
  have hsq : 0 ≤ |x - z| ^ 2 := by positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hMξ
  rw [div_le_iff₀ (by positivity)]
  calc |iteratedDeriv 2 f ξ| * |x - z| ^ 2 ≤ M * |x - z| ^ 2 := by gcongr
    _ = M / |deriv f z| * |x - z| ^ 2 * |deriv f z| := by field_simp
    _ ≤ M / |deriv f z| * |x - z| ^ 2 * (2 * |deriv f x|) := by
      gcongr
      linarith

open Matrix in
/-- The Newton step for a system `F x = 0` on `ι → ℝ`: `x - (DF x)⁻¹ F x`, with the matrix inverse
of the Jacobian `DF x` (junk if `DF x` is singular). -/
noncomputable def newtonSystemStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ι → ℝ) (DF : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  x - (DF x)⁻¹ *ᵥ F x

open Matrix in
/-- The Newton system step solves the linearization `DF x *ᵥ (y - x) = -F x`.

Proof: routine. -/
theorem mulVec_newtonSystemStep_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ι → ℝ) (DF : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (h : IsUnit (DF x)) :
    DF x *ᵥ (newtonSystemStep F DF x - x) = -F x := by
  have h' : IsUnit (DF x).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  simp only [newtonSystemStep, sub_sub_cancel_left, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ h', Matrix.one_mulVec]

open Matrix in
/-- `y` solves the linearization `DF x *ᵥ (y - x) = -F x` iff it is the Newton system step.

Proof: routine. -/
theorem eq_newtonSystemStep_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ι → ℝ) (DF : (ι → ℝ) → Matrix ι ι ℝ) (x y : ι → ℝ) (h : IsUnit (DF x)) :
    DF x *ᵥ (y - x) = -F x ↔ y = newtonSystemStep F DF x := by
  constructor
  · intro e
    have := mulVec_newtonSystemStep_sub F DF x h
    have h2 : DF x *ᵥ (y - x - (newtonSystemStep F DF x - x)) = 0 := by
      rw [Matrix.mulVec_sub, e, this, sub_self]
    have h' : IsUnit (DF x).det := (Matrix.isUnit_iff_isUnit_det _).mp h
    have h3 := congrArg (fun v => (DF x)⁻¹ *ᵥ v) h2
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h', Matrix.one_mulVec,
      Matrix.mulVec_zero] at h3
    have := sub_eq_zero.mp h3
    simpa using this
  · rintro rfl
    exact mulVec_newtonSystemStep_sub F DF x h

end SciLean.Theory.Roots
