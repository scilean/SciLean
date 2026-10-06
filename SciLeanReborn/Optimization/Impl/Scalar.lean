module

public import SciLeanReborn.Optimization.Basic

/-!
# One-dimensional minimization

Implementations of `minimize1D` and `goldenSection`; see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Optim

open NumLean SciLeanReborn.Optim

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- Minimize `f : R → R` on `[a, b]` by Brent's method. Implements `Optim.minimize1D`; its docstring is the contract. -/
def minimize1D (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8) (maxIter : ℕ := 500) :
    Result R R := by
  sorry

/-- Golden-section search on `[a, b]`. Implements `Optim.goldenSection`; its docstring is the contract. -/
def goldenSection (f : R → R) (a b : R) (xtol : R := 1e-8) (rtol : R := 1e-8)
    (maxIter : ℕ := 500) : Result R R := by
  sorry

end SciLeanReborn.Impl.Optim
