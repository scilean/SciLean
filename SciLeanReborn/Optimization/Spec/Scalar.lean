module

public import SciLeanReborn.Optimization.Basic
public import SciLeanReborn.Optimization.Impl.Scalar
public import SciLeanReborn.Optimization.Theory.Golden
public import SciLeanReborn.Optimization.Theory.Unimodal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spec: scalar minimization

`Impl.Optim.goldenSection` and `Impl.Optim.minimize1D` satisfy the theorems of
`SciLeanReborn.Optimization`, at `ℝ`.
-/

@[expose] public section

namespace SciLeanReborn.Spec.Optim

open NumLean SciLeanReborn.Optim

/-- Golden-section search on a strictly unimodal function: the minimizer stays in the bracket, which
shrinks by `1/φ` per iteration, so the result is within `(b - a) / φ ^ iterations` of the
minimizer. Proof: planned (bracket invariant of the golden-section step). -/
theorem goldenSection_error_le (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ) :
    |(Impl.Optim.goldenSection f a b xtol rtol maxIter).x - z| ≤
      (b - a) / ((1 + Real.sqrt 5) / 2) ^
        (Impl.Optim.goldenSection f a b xtol rtol maxIter).iterations := by
  sorry

/-- A converged `minimize1D` on a strictly unimodal function is within the tolerance of
the minimizer. Proof: planned (Brent's method maintains a bracket containing the minimizer of a unimodal
function; the stopping test bounds its width). -/
theorem minimize1D_converged (f : ℝ → ℝ) (a b z : ℝ) (hab : a ≤ b)
    (hu : StrictUnimodalOn f a b z) (xtol rtol : ℝ) (maxIter : ℕ)
    (h : (Impl.Optim.minimize1D f a b xtol rtol maxIter).status = .converged) :
    |(Impl.Optim.minimize1D f a b xtol rtol maxIter).x - z| ≤
      xtol + rtol * |(Impl.Optim.minimize1D f a b xtol rtol maxIter).x| := by
  sorry

end SciLeanReborn.Spec.Optim
