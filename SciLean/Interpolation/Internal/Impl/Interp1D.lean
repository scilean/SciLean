/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Types
public import SciLean.Interpolation.Internal.Impl.Barycentric
public import SciLean.Interpolation.Internal.Impl.Piecewise
public import SciLean.Interpolation.Internal.Impl.Spline
public import SciLean.LinearAlgebra.Internal.Impl.Tridiagonal

/-!
# One-dimensional interpolation

Implementations of `Interp.interp1D`, `Interp.Interp1D.uniform`, `.eval`, `.deriv` and `.integral`;
see their docstrings for the contract.

`eval`, `deriv` and `integral` dispatch on the method. For every method the cases `n ≤ 1` are the
same: `n = 0` gives `0`, `n = 1` the constant `y₀` (derivative `0`, integral `(b − a) • y₀`). For
`n ≥ 2`, `nearest` and `linear` are in `Impl/Piecewise.lean` (conventions there); `cubicSpline`
is in `Impl/Spline.lean` (moments by the tridiagonal systems); `lagrange` is in
`Impl/Barycentric.lean` (barycentric formula, weights recomputed at every call).
-/

@[expose] public section

namespace SciLean.Impl.Interp

open NumLean SciLean.Interp

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`AddGroupOps`, `SMul R`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y]

/-- Interpolate the data `(xs[i], ys[i])` with `method`. Implements `Interp.interp1D`; its
docstring is the contract. -/
@[inline] def interp1D {n : ℕ} (method : Method Y) (xs : R^[n]) (ys : Y^[n]) :
    Interp1D R Y n :=
  { method, nodes := xs, values := ys }

namespace Interp1D

variable {n : ℕ}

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

end SciLean.Impl.Interp
