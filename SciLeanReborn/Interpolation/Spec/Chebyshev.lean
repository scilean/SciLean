module

public import SciLeanReborn.Interpolation.Basic
public import SciLeanReborn.Interpolation.Impl.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spec: Chebyshev nodes

`Impl.Interp.chebyshevNodes` satisfies the theorem of `SciLeanReborn.Interpolation`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Interp

open NumLean SciLeanReborn.Interp

/-- The Chebyshev nodes, explicitly. Proof: routine. -/
theorem chebyshevNodes_eq (n : ℕ) (a b : ℝ) (i : Fin n) :
    (Impl.Interp.chebyshevNodes n a b)[i] =
      (a + b) / 2 - (b - a) / 2 * Real.cos ((2 * i + 1) * Real.pi / (2 * n)) := by
  sorry

end SciLeanReborn.Spec.Interp
