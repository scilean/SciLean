module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Newton's method: the exact recurrence

`Roots.newtonStep` is the textbook Newton step on `ℝ`; `Theory.Roots.newtonStep_quadratic` is its
local quadratic convergence. Mathlib only: no NumLean, no `Impl`.
-/

@[expose] public section

namespace SciLeanReborn.Roots

/-- The exact Newton step. -/
noncomputable def newtonStep (f : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / deriv f x

end SciLeanReborn.Roots

namespace SciLeanReborn.Theory.Roots

open SciLeanReborn.Roots

/-- Local quadratic convergence of the Newton step at a simple root of a `C²` function:
`|newtonStep f x - x*| ≤ C * |x - x*|²` near `x*`.
Proof: planned (Taylor with Lagrange remainder around x, evaluated at the root). -/
theorem newtonStep_quadratic (f : ℝ → ℝ) (z : ℝ) (hf : ContDiff ℝ 2 f) (h0 : f z = 0)
    (h1 : deriv f z ≠ 0) :
    ∃ δ > 0, ∃ C, ∀ x, |x - z| < δ → |newtonStep f x - z| ≤ C * |x - z| ^ 2 := by
  sorry

end SciLeanReborn.Theory.Roots
