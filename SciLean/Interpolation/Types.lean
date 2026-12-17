/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic

/-!
# Interpolation: methods and data

The interpolation methods (`Method`, `BoundaryCondition`) and the interpolants (`Interp1D`,
`Interp2D`). The functions that build and use them are in `SciLean.Interpolation.Basic`.
-/

@[expose] public section

namespace SciLean.Interp

open NumLean

/-- What `Method.cubicSpline` does at the two end nodes. The data leaves two conditions open, and
this fills them. `Y` is the type of the values. -/
inductive BoundaryCondition (Y : Type) where
  /-- The third derivative is continuous across the second and the second-to-last node, so the first
  two pieces are one cubic and so are the last two. The default, as in SciPy. Needs no extra data.
  With 2 nodes it gives the straight line, with 3 nodes the parabola. -/
  | notAKnot
  /-- The second derivative is zero at both ends. Needs no extra data, but the spline is less
  accurate near the ends unless the data really is straight there. With 2 nodes it gives the
  straight line. -/
  | natural
  /-- The first derivatives at both ends are prescribed. The most accurate choice when you know
  them.

  * `d0`: the derivative at the first node.
  * `dn`: the derivative at the last node. -/
  | clamped (d0 dn : Y)
  /-- The first and second derivatives match between the two ends, for data that repeats. Make the
  first and the last value equal yourself: this is not checked, and with different values the
  spline keeps both, with a jump if you repeat it. Evaluating outside the nodes does not wrap
  around; it continues the first or the last cubic piece, so reduce the point to one period first.
  With 2 nodes it gives the straight line. -/
  | periodic

/-- How to fill the gaps between the nodes, used by `SciLean.Interp.interp1D` and `Interp2D`. `Y` is
the type of the values. -/
inductive Method (Y : Type) where
  /-- The value of the nearest node, the left one on a tie, as SciPy's `interp1d(kind='nearest')`.
  Outside the nodes it gives the first or the last value. -/
  | nearest
  /-- A straight line between each two consecutive nodes. Outside the nodes it continues the first
  or the last line. -/
  | linear
  /-- A cubic on each piece, with continuous first and second derivatives. Outside the nodes it
  continues the first or the last cubic, which grows quickly, so stay near the nodes. Each call
  solves a tridiagonal system, `O(n)`.

  * `bc`: what happens at the ends. -/
  | cubicSpline (bc : BoundaryCondition Y := .notAKnot)
  /-- The polynomial of degree less than `n` through all nodes, evaluated by the barycentric
  formula. Each call recomputes the weights, `O(n²)`. Outside the nodes it is the same polynomial,
  which grows quickly.

  Use it with `SciLean.Interp.chebyshevNodes`. At evenly spaced nodes it can be badly wrong between
  the nodes: for $1/(1 + 25 x^2)$ on $[-1, 1]$ with 30 nodes the largest error is about 334, against
  0.005 at Chebyshev nodes.

  **The weights can leave the `Float` range.** The result away from the nodes is then usually `NaN`.
  At `n` Chebyshev nodes on an interval of length `L` this happens when $(L/4)^n$ is beyond
  about $10^{±308}$: for example `n = 150` with `L = 1000`, or `n = 600` with `L = 1`. With `L = 4`
  it happens anyway, by `n = 1300`, because the product can leave the range on the way. Evenly
  spaced nodes hit the same limit: `n = 200` with spacing 1.

  Just below these limits only some weights are lost, and nothing reports it: the result stays
  finite but is less accurate, or is `inf`. This is seen from `n = 128` with `L = 1000`, by
  `n = 1100` with `L = 4`, and from `n = 172` with spacing 1. -/
  | lagrange

/-- A one-dimensional interpolant on `n` nodes. It holds only the data, with nothing precomputed.
Build it with `SciLean.Interp.interp1D` or `SciLean.Interp.Interp1D.uniform`, and use it with
`SciLean.Interp.Interp1D.eval`, `SciLean.Interp.Interp1D.deriv` and
`SciLean.Interp.Interp1D.integral`.

The type parameters are `R`, the scalar type such as `Float`, and `Y`, the type of the values.

**The nodes must be strictly increasing, and nothing checks this.** With unsorted nodes the results
are silently wrong, and repeated nodes can give `NaN`. With no nodes the interpolant is `0`, and
with one node it is that node's value everywhere, whatever the method. -/
structure Interp1D (R Y : Type) (n : ℕ) {Rs : Type} [RealModelOps R Rs] {nY : ℕ}
    [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] where
  /-- How to fill the gaps between the nodes. -/
  method : Method Y
  /-- The nodes, strictly increasing. -/
  nodes : R^[n]
  /-- The value at each node: `values[i]` belongs to `nodes[i]`. -/
  values : Y^[n]

/-- An interpolant on the rectangular grid of `n` by `m` points `(xs[i], ys[j])`, for use with
`SciLean.Interp.Interp2D.eval`. Build it with a structure literal, as shown there. It holds only the
data, with nothing precomputed.

The type parameters are `R`, the scalar type such as `Float`, and `Y`, the type of the values.

**The nodes in both directions must be strictly increasing, and nothing checks this.** -/
structure Interp2D (R Y : Type) (n m : ℕ) {Rs : Type} [RealModelOps R Rs] {nY : ℕ}
    [HasDefaultFlatRepr Y Rs] [HasFlatRepr Y Rs nY] where
  /-- How to fill the gaps, the same in both directions. Be careful with
  `.cubicSpline (.clamped d0 dn)`: the same two slopes then apply to every column in the first
  direction and also to the second direction. -/
  method : Method Y
  /-- The nodes in the first coordinate, strictly increasing. -/
  xs : R^[n]
  /-- The nodes in the second coordinate, strictly increasing. -/
  ys : R^[m]
  /-- The values on the grid: `values[i, j]` belongs to the point `(xs[i], ys[j])`, so the first
  index goes with `xs`. -/
  values : Y^[n, m]

end SciLean.Interp
