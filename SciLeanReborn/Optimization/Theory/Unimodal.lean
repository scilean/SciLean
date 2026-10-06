module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Strictly unimodal functions

The hypothesis of the scalar minimization theorems. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Optim

/-- Strict unimodality on `[a, b]` with minimizer `z`. -/
def StrictUnimodalOn (f : ℝ → ℝ) (a b z : ℝ) : Prop :=
  z ∈ Set.Icc a b ∧ StrictAntiOn f (Set.Icc a z) ∧ StrictMonoOn f (Set.Icc z b)

end SciLeanReborn.Optim
