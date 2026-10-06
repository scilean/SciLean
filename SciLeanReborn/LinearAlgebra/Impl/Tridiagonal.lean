module

public import SciLeanReborn.Basic

/-!
# Tridiagonal solve

Design §5.1 and §8. Used by the spline moment systems of `Interp`. The right-hand side lives in
a value space `Y` because the spline carries the data's values. Failure is reported by `Option`.
A cyclic variant for periodic splines is left to Phase 3.

-- GAP(N9): NumLean has no factorization kernels, so this is a Lean loop over flat storage.
-/

@[expose] public section

namespace SciLeanReborn.Impl.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

namespace Tridiagonal

/-- Thomas algorithm for the tridiagonal system with sub-diagonal `lower`, diagonal `diag` and
super-diagonal `upper`; `lower[0]` and `upper[n-1]` are ignored. Returns `none` on a zero
pivot. -/
def solve {n : ℕ} {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY]
    [ValueSpace Y R] (lower diag upper : R^[n]) (b : Y^[n]) : Option (Y^[n]) := by
  sorry

end Tridiagonal

end SciLeanReborn.Impl.LinearAlgebra
