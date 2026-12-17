/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Interpolation.Internal.Impl.Search

/-!
# Piecewise linear and nearest interpolation

The kernels behind `Interp1D.eval`, `deriv` and `integral` for the methods `nearest` and `linear`,
on `n ≥ 2` nodes (the cases `n ≤ 1` are handled by the dispatch in `Impl/Interp1D.lean`).

Conventions. The piece of `x` is `[xᵢ, xᵢ₊₁]` with `i = findInterval xs x`: interior nodes belong
to the piece on their right, the last node to the last piece, and the first and last pieces are
extended outside the node span.

* `linear`: on the piece, `yᵢ + ((x − xᵢ)/(xᵢ₊₁ − xᵢ)) • (yᵢ₊₁ − yᵢ)`. The derivative is the piece
  slope (so right-sided at `x₀` and at interior nodes, left-sided at `xₙ₋₁`). The integral is
  `F b − F a`, where `F x = ∫_{x₀}^{x}` is the exact antiderivative of the extended piecewise
  linear function: the cumulated trapezoids of the pieces before the one of `x`, plus the partial
  piece.
* `nearest`: the value of the nearer node of the piece, the left one on a tie (that is
  `x ≤ (xᵢ + xᵢ₊₁)/2`, as SciPy's `interp1d(kind='nearest')`), so the end values outside the span.
  The derivative is `0`. The integral is exact for the step function with breaks at the midpoints
  `(xᵢ + xᵢ₊₁)/2`.
-/

@[expose] public section

namespace SciLean.Impl.Interp

open NumLean SciLean.Impl.LinearAlgebra

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

-- Value types are tensor-storable (`Y^[n]`) and linear (`AddGroupOps`, `SMul R`).
variable {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y]

variable {n : ℕ}

/-- The piece of `x`: the node indices `(i, i + 1)` of `findInterval xs x`; `none` unless `n ≥
2`. -/
def piece (xs : R^[n]) (x : R) : Option (Fin n × Fin n) :=
  let i := findInterval xs x
  if h : i + 1 < n then some (⟨i, by omega⟩, ⟨i + 1, h⟩) else none

/-- The first value `y₀`, or `0` if there are no nodes (the interpolant for `n ≤ 1`). -/
def firstValue (ys : Y^[n]) : Y :=
  if h : 0 < n then ys.get ⟨0, h⟩ else 0

/-- Piecewise linear interpolation, on `n ≥ 2` nodes. -/
def linearEval (xs : R^[n]) (ys : Y^[n]) (x : R) : Y :=
  match piece xs x with
  | none => firstValue ys
  | some (i, j) =>
    ys.get i + ((x - xs.get i) / (xs.get j - xs.get i)) • (ys.get j - ys.get i)

/-- The slope of the piece of `x`, on `n ≥ 2` nodes. -/
def linearDeriv (xs : R^[n]) (ys : Y^[n]) (x : R) : Y :=
  match piece xs x with
  | none => 0
  | some (i, j) => (1 / (xs.get j - xs.get i)) • (ys.get j - ys.get i)

/-- The trapezoids of the pieces `0, …, k - 1`: `∫_{x₀}^{x_k}` of the piecewise linear function. -/
def linearCumulative (xs : R^[n]) (ys : Y^[n]) (k : ℕ) : Y := Id.run do
  let mut acc : Y := 0
  for_all_fast hk : j in 0...k do
    if h : j + 1 < n then
      acc := acc + ((xs.get ⟨j + 1, h⟩ - xs.get ⟨j, by omega⟩) / 2) •
        (ys.get ⟨j, by omega⟩ + ys.get ⟨j + 1, h⟩)
  return acc

/-- The antiderivative `∫_{x₀}^{x}` of the extended piecewise linear function: the cumulated
trapezoids before the piece of `x`, plus the integral from the left node of the piece to `x`. -/
def linearAnti (xs : R^[n]) (ys : Y^[n]) (x : R) : Y :=
  match piece xs x with
  | none => 0
  | some (i, j) =>
    let s : R := x - xs.get i
    linearCumulative xs ys i.1 + s • ys.get i +
      (s ^ 2 / (2 * (xs.get j - xs.get i))) • (ys.get j - ys.get i)

/-- Nearest-neighbour interpolation, on `n ≥ 2` nodes: the left node of the piece up to its
midpoint (included), the right one after. -/
def nearestEval (xs : R^[n]) (ys : Y^[n]) (x : R) : Y :=
  match piece xs x with
  | none => firstValue ys
  | some (i, j) => if x ≤ (xs.get i + xs.get j) / 2 then ys.get i else ys.get j

/-- The antiderivative `∫_{x₀}^{x}` of the nearest-neighbour step function, on `n ≥ 2` nodes. Cell
`i` is `[c, d]` with `c` the previous midpoint (`x₀` for the first cell) and `d` the midpoint
`(xᵢ + xᵢ₊₁)/2` (unbounded for the last cell); it contributes `(min x d − c) • yᵢ` when `x`
reaches it (the first cell always, so `x < x₀` gives `(x − x₀) • y₀`). -/
def nearestAnti (xs : R^[n]) (ys : Y^[n]) (x : R) : Y := Id.run do
  let mut acc : Y := 0
  let mut c : R := if h : 0 < n then xs.get ⟨0, h⟩ else 0
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    let d : R := if h : i + 1 < n then (xs.get ⟨i, hi'⟩ + xs.get ⟨i + 1, h⟩) / 2 else x
    if i = 0 || decide (c < x) then
      acc := acc + (ROps.min x d - c) • ys.get ⟨i, hi'⟩
    c := d
  return acc

end SciLean.Impl.Interp
