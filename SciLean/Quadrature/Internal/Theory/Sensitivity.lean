/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Quadrature.Internal.Theory.Seminorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Sensitivity of the integral

A bound on `p (f - g)` on `[a, b]` bounds `p (∫ₐᵇ f - ∫ₐᵇ g)` by `(b - a)` times it, for a
continuous seminorm `p`. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLean.Theory.Quad

open MeasureTheory
open scoped Interval

/-- Sensitivity of the integral to the integrand, in a continuous seminorm `p`:
`p (∫ₐᵇ f - ∫ₐᵇ g) ≤ (b - a) ε` if `p (f x - g x) ≤ ε` on `[a, b]`.
Proof: routine (a functional `φ` with `φ v = p v` and `|φ w| ≤ p w`, `exists_dual_le_seminorm`,
reduces it to the scalar bound `intervalIntegral.norm_integral_le_of_norm_le_const`). -/
theorem seminorm_integral_sub_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : Seminorm ℝ E) (hp : Continuous p) (f g : ℝ → E) (a b : ℝ)
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (ε : ℝ) (hfg : ∀ x ∈ Set.Icc a b, p (f x - g x) ≤ ε) :
    p ((∫ x in a..b, f x) - ∫ x in a..b, g x) ≤ (b - a) * ε := by
  set v := (∫ x in a..b, f x) - ∫ x in a..b, g x with hv_def
  obtain ⟨φ, hφv, hφp⟩ := exists_dual_le_seminorm p hp v
  have hφ : φ v = ∫ x in a..b, φ (f x - g x) := by
    rw [hv_def, ← intervalIntegral.integral_sub hf hg,
      ← φ.intervalIntegral_comp_comm (hf.sub hg)]
  have hbound : ∀ x ∈ Ι a b, ‖φ (f x - g x)‖ ≤ ε := by
    intro x hx
    have hx' : x ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at hx
      exact Set.Ioc_subset_Icc_self hx
    rw [Real.norm_eq_abs]
    exact (hφp _).trans (hfg x hx')
  calc p v = φ v := hφv.symm
    _ ≤ ‖∫ x in a..b, φ (f x - g x)‖ := hφ ▸ (Real.le_norm_self _)
    _ ≤ ε * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = (b - a) * ε := by rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm]

end SciLean.Theory.Quad
