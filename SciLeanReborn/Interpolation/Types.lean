module

public import SciLeanReborn.Basic

/-!
# Interpolation: methods and data

The boundary conditions, the methods and the data structures `Interp1D` and `Interp2D` shared by
`SciLeanReborn.Interpolation` and its `Impl` and `Spec`. This area has no `Config`, `Status` or
`Result`.
-/

@[expose] public section

namespace SciLeanReborn.Interp

open NumLean

/-- Boundary conditions for `cubicSpline`. -/
inductive BoundaryCondition (Y : Type) where
  /-- Third derivative continuous across the second and the second-to-last node (SciPy's
  default). -/
  | notAKnot
  /-- Zero second derivative at both ends. -/
  | natural
  /-- Prescribed first derivatives at both ends. -/
  | clamped (d0 dn : Y)
  /-- Periodic: matching first and second derivatives at the two ends (`y₀ = yₙ₋₁` expected). -/
  | periodic

/-- One-dimensional interpolation methods. -/
inductive Method (Y : Type) where
  /-- Value of the nearest node. -/
  | nearest
  /-- Piecewise linear. -/
  | linear
  /-- `C²` piecewise cubic. -/
  | cubicSpline (bc : BoundaryCondition Y := .notAKnot)
  /-- The polynomial of degree `< n` through all nodes (barycentric evaluation). -/
  | lagrange

/-- An interpolant: nodes `x₀ < x₁ < ⋯ < xₙ₋₁`, values, method. Build with `interp1D`,
`Interp1D.uniform` or directly. The nodes must be strictly increasing; nothing is checked. -/
structure Interp1D (R Y : Type) (n : ℕ) {Rs : ℕ → Type} [RealModelOps R Rs] {nY : ℕ}
    [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] where
  /-- Interpolation method. -/
  method : Method Y
  /-- Strictly increasing nodes. -/
  nodes : R^[n]
  /-- Values at the nodes. -/
  values : Y^[n]

/-- Tensor-product interpolant on the grid `xs × ys` with values `values[i, j]` at
`(xs[i], ys[j])`. The same method is used in both directions. -/
structure Interp2D (R Y : Type) (n m : ℕ) {Rs : ℕ → Type} [RealModelOps R Rs] {nY : ℕ}
    [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] where
  /-- Interpolation method, used in both directions. -/
  method : Method Y
  /-- Strictly increasing nodes in the first coordinate. -/
  xs : R^[n]
  /-- Strictly increasing nodes in the second coordinate. -/
  ys : R^[m]
  /-- Values on the grid. -/
  values : Y^[n, m]

end SciLeanReborn.Interp
