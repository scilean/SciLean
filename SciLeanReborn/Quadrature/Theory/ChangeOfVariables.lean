module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The change of variables behind improper integrals

`integrateOn f .univ` integrates `f` over `ℝ` through `x = t / (1 - t²)` on `(-1, 1)`;
`integral_univ_eq_transformed` says the substitution is exact. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Theory.Quad

/-- The change of variables behind `integrateOn f .univ` is exact: for integrable `f` the
transformed integral over `(-1, 1)` equals `∫ x, f x`.
Proof: planned (`x = t / (1 - t²)` is a smooth increasing bijection `(-1, 1) → ℝ` with derivative
`(1 + t²)/(1 - t²)²`; `intervalIntegral.integral_comp_mul_deriv` /
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`). -/
theorem integral_univ_eq_transformed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) (hf : MeasureTheory.Integrable f) :
    ∫ x, f x = ∫ t in (-1 : ℝ)..1, ((1 + t ^ 2) / (1 - t ^ 2) ^ 2) • f (t / (1 - t ^ 2)) := by
  sorry

end SciLeanReborn.Theory.Quad
