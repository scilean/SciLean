module

public import SciLeanReborn.Interpolation.Basic
public import SciLeanReborn.Interpolation.Impl.Piecewise
public import SciLeanReborn.LinearAlgebra.Impl.Tridiagonal

/-!
# One-dimensional interpolation

Implementations of `Interp.interp1D`, `Interp.Interp1D.uniform`, `.eval`, `.deriv` and `.integral`;
see their docstrings for the contract.

`eval`, `deriv` and `integral` dispatch on the method. For every method the cases `n ≤ 1` are the
same: `n = 0` gives `0`, `n = 1` the constant `y₀` (derivative `0`, integral `(b − a) • y₀`). For
`n ≥ 2`, `nearest` and `linear` are in `Impl/Piecewise.lean` (conventions there); `cubicSpline`
and `lagrange` are the skeletons `cubicSplineEval`, `lagrangeEval`, … below (kept as separate
definitions so that the lemmas about the other methods do not unfold a `sorry`).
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

/-- Cubic spline value on `n ≥ 2` nodes. Phase 0 skeleton. -/
def cubicSplineEval (bc : BoundaryCondition Y) (xs : R^[n]) (ys : Y^[n]) (x : R) : Y := by
  sorry

/-- Derivative of the cubic spline on `n ≥ 2` nodes. Phase 0 skeleton. -/
def cubicSplineDeriv (bc : BoundaryCondition Y) (xs : R^[n]) (ys : Y^[n]) (x : R) : Y := by
  sorry

/-- Exact integral of the cubic spline over `[a, b]` on `n ≥ 2` nodes. Phase 0 skeleton. -/
def cubicSplineIntegral (bc : BoundaryCondition Y) (xs : R^[n]) (ys : Y^[n]) (a b : R) : Y := by
  sorry

/-- Barycentric Lagrange value on `n ≥ 2` nodes. Phase 0 skeleton. -/
def lagrangeEval (xs : R^[n]) (ys : Y^[n]) (x : R) : Y := by
  sorry

/-- Derivative of the Lagrange polynomial on `n ≥ 2` nodes. Phase 0 skeleton. -/
def lagrangeDeriv (xs : R^[n]) (ys : Y^[n]) (x : R) : Y := by
  sorry

/-- Exact integral of the Lagrange polynomial over `[a, b]` on `n ≥ 2` nodes. Phase 0 skeleton. -/
def lagrangeIntegral (xs : R^[n]) (ys : Y^[n]) (a b : R) : Y := by
  sorry

/-- Data on a uniform grid: the nodes are `lo + i * (hi − lo) / (n − 1)`, and `lo` for `n = 1`.
Implements `Interp.Interp1D.uniform`; its docstring is the contract. -/
def uniform (method : Method Y) (lo hi : R) (ys : Y^[n]) : Interp1D R Y n :=
  letI : Inhabited R := ⟨0⟩
  { method, values := ys
    nodes := Tensor.ofFn fun i : Fin n =>
      if n ≤ 1 then lo else lo + (((i : ℕ) : R) * (hi - lo)) / ((n : R) - 1) }

/-- Evaluate the interpolant. Implements `Interp.Interp1D.eval`; its docstring is the
contract. -/
def eval (p : Interp1D R Y n) (x : R) : Y :=
  if n < 2 then firstValue p.values
  else match p.method with
    | .nearest => nearestEval p.nodes p.values x
    | .linear => linearEval p.nodes p.values x
    | .cubicSpline bc => cubicSplineEval bc p.nodes p.values x
    | .lagrange => lagrangeEval p.nodes p.values x

/-- Derivative of the interpolant. Implements `Interp.Interp1D.deriv`; its docstring is the
contract. -/
def deriv (p : Interp1D R Y n) (x : R) : Y :=
  if n < 2 then 0
  else match p.method with
    | .nearest => 0
    | .linear => linearDeriv p.nodes p.values x
    | .cubicSpline bc => cubicSplineDeriv bc p.nodes p.values x
    | .lagrange => lagrangeDeriv p.nodes p.values x

/-- Exact integral of the interpolant. Implements `Interp.Interp1D.integral`; its docstring is
the contract. -/
def integral (p : Interp1D R Y n) (a b : R) : Y :=
  if n < 2 then (b - a) • firstValue p.values
  else match p.method with
    | .nearest => nearestAnti p.nodes p.values b - nearestAnti p.nodes p.values a
    | .linear => linearAnti p.nodes p.values b - linearAnti p.nodes p.values a
    | .cubicSpline bc => cubicSplineIntegral bc p.nodes p.values a b
    | .lagrange => lagrangeIntegral p.nodes p.values a b

end Interp1D

end SciLeanReborn.Impl.Interp
