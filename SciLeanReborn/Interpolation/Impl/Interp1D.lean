module

public import SciLeanReborn.Interpolation.Basic
public import SciLeanReborn.LinearAlgebra.Impl.Tridiagonal

/-!
# One-dimensional interpolation

Implementations of `Interp.interp1D`, `Interp.Interp1D.uniform`, `.eval`, `.deriv` and `.integral`;
see their docstrings for the contract.
-/

@[expose] public section

namespace SciLeanReborn.Impl.Interp

open NumLean SciLeanReborn.Interp

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`ValueSpace`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [ValueSpace Y R]

/-- Interpolate the data `(xs[i], ys[i])` with `method`. Implements `Interp.interp1D`; its
docstring is the contract. -/
@[inline] def interp1D {n : ℕ} (method : Method Y) (xs : R^[n]) (ys : Y^[n]) :
    Interp1D R Y n :=
  { method, nodes := xs, values := ys }

namespace Interp1D

variable {n : ℕ}

/-- Data on a uniform grid. Implements `Interp.Interp1D.uniform`; its docstring is the
contract. -/
def uniform (method : Method Y) (lo hi : R) (ys : Y^[n]) : Interp1D R Y n := by
  sorry

/-- Evaluate the interpolant. Implements `Interp.Interp1D.eval`; its docstring is the
contract. -/
def eval (p : Interp1D R Y n) (x : R) : Y := by
  sorry

/-- Derivative of the interpolant. Implements `Interp.Interp1D.deriv`; its docstring is the
contract. -/
def deriv (p : Interp1D R Y n) (x : R) : Y := by
  sorry

/-- Exact integral of the interpolant. Implements `Interp.Interp1D.integral`; its docstring is
the contract. -/
def integral (p : Interp1D R Y n) (a b : R) : Y := by
  sorry

end Interp1D

end SciLeanReborn.Impl.Interp
