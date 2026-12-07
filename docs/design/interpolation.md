# Interpolation: design

Builds a function through values at strictly increasing nodes, in one dimension and on rectangular 2D grids, and
evaluates, differentiates and integrates it. The area is `SciLean/Interpolation/`; the umbrella
`SciLean/Interpolation.lean` helps you choose a method, and the general design is in [overview.md](overview.md).

## What it offers

- `Interp.Interp1D R Y n` (`SciLean/Interpolation/Types.lean`): a method, the nodes `R^[n]` and the values `Y^[n]`.
  Built by `interp1D` or `Interp1D.uniform`, used by `Interp1D.eval`, `deriv`, `integral`
  (`SciLean/Interpolation/Basic.lean`).
- `Interp.Method`: `nearest`, `linear`, `cubicSpline bc` with `BoundaryCondition` `notAKnot` (default), `natural`,
  `clamped d0 dn`, `periodic`, and `lagrange` (barycentric).
- `chebyshevNodes n a b`: Chebyshev nodes of the first kind, for `lagrange`.
- `Interp.Interp2D R Y n m` and `Interp2D.eval`: tensor-product interpolation on a rectangular grid.
- Guarantees in `SciLean/Interpolation/Spec.lean`.

Not offered: scattered data, radial basis functions, B-splines of higher degree, grids in more than two dimensions,
complex values.

## Decisions

**One structure and one `Method` enum, not a type per interpolant.** All methods share `eval`, `deriv` and `integral`,
so a user switches method by changing one argument. Rejected: an `Interp1D` type class with one structure per
interpolant and a lawful class at `ℝ` (`deriv` is the derivative, `integral` the integral); the statements are instead
per method in `Spec.lean`.

**The interpolant stores the data only; every call does the work.** `eval` costs `O(log n)` for `nearest` and
`linear`, `O(n)` for `cubicSpline` (the moment system is solved on every call) and `O(n²)` for `lagrange` (the
barycentric weights are recomputed); `Interp2D.eval` visits all columns, `O(n m)` even for `linear`. This keeps the
structure plain data and every statement about `eval` a statement about one function of the data. The cost is stated in
the docstrings. The expected fix is a fit/eval split (an object holding moments or weights), an API change not yet made.

**Values are tensor-storable.** `Y` needs `HasDefaultFlatRepr Y` (the table is a packed `Y^[n]`) plus `AddGroupOps Y`
and `SMul R Y`. So `Float`, `Float^[J]`, nested tensors and products of them work (NumLean provides the flat
representation of a product), `Complex64^[I]` does not: pass complex data as real and imaginary parts. Rejected:
storing tables as `Array Y` for a general `Y`, which would admit any value type at the price of boxed storage.

**Nodes are not checked.** Strictly increasing nodes are a precondition stated in the docstrings and a `StrictMono`
hypothesis in every theorem; checking would cost `O(n)` per call or a validated wrapper type.

**Conventions fixed as the contract, SciPy-compatible where SciPy has one.**

- Interval search is a binary search (`Internal/Impl/Search.lean`) for every grid, also uniform ones.
- `nearest` takes the left node on a tie; outside the nodes it gives the end values.
- `linear`, `cubicSpline` and `lagrange` continue the end piece or the polynomial outside the nodes; there are no
  extrapolation modes.
- `deriv` is right-sided at interior nodes and left-sided at the last node; `nearest` has derivative `0`.
- `n = 0` gives `0`, `n = 1` the constant value (derivative `0`, integral `(b - a) y₀`).

**Cubic spline in moment form.** The moments solve a tridiagonal system by the Thomas algorithm, and the periodic case
a cyclic system by the bordered method (the solves behind `solveTridiagonal` and `solveCyclicTridiagonal`).
`notAKnot` is the default, as in SciPy, and reproduces cubics; it degenerates to the line for 2 nodes and the parabola
for 3. If a solve fails (not for strictly increasing nodes) the moments are zero, so the result is the piecewise linear
interpolant and `eval` stays total. The assembled systems are named definitions so that the Spec can name them.

**Lagrange by the second barycentric formula.** Weights are $1/∏_{j≠i}(x_i - x_j)$ without a common factor; at a node
the stored value is returned. `deriv` subtracts the nearest node's value inside the sum against cancellation.
`integral` applies a Gauss–Legendre rule with `(n + 1)/2` points (from `Quadrature/`), exact up to rounding. The weights
leave the `Float` range for large `n` or long intervals; the limits are measured and listed on `Method.lagrange`,
because nothing reports the overflow at run time.

**`Interp2D` is columns then rows**, with the same method in both directions (`Interp2D.eval_eq` is the definition).
A clamped spline therefore uses the same two slopes for every column and for the second direction; documented.

**Not built from the earlier plan.** Interval maps from a reference interval to physical coordinates (affine,
piecewise linear, half-line and whole-line transports), O(1) lookup on uniform grids by `floor`, and extrapolation modes
(`flat`, `linear`, `throw`).

## What is proved, what is tested

Proved at `R := ℝ` with values `ℝ^[J]` (`J := Unit` gives scalars); no `sorry` in the area, and the axioms of the
public theorems are pinned to the standard three in `SciLeanTests/Interpolation.lean`:

- `Interp1D.eval_node`: every method passes through the data.
- `Interp1D.eval_linear`, `Interp1D.eval_lagrange` (the barycentric formula equals Mathlib's `Lagrange.interpolate`,
  also outside the nodes), `chebyshevNodes_eq`, `Interp2D.eval_eq`.
- `Interp1D.cubicSpline_smooth`: `C²` on the span and one cubic per piece, for every boundary condition.
- Error bounds: `Interp1D.linear_error_le` ($h^2 M / 8$), `Interp1D.lagrange_chebyshev_error_le`
  ($(b - a)^n M / (2^{2n-1} n!)$ at Chebyshev nodes), `Interp1D.cubicSpline_clamped_error_le` ($5/384 · h^4 M$,
  Hall–Meyer; proved through the slope-error system and the cubic Hermite error of `ODE/Internal/Theory/Hermite.lean`).
  The clamped slopes are `derivWithin` on the span, because `f` is only `C⁴` on the closed span.

Not stated: that the boundary conditions hold (the Spec of the not-a-knot and periodic moments covers the interior
equations only), the correctness of `deriv` and `integral`, error bounds for the natural and not-a-knot splines.

Tested only: `Float` rounding and the `lagrange` overflow; `deriv` and `integral` against closed forms; observed
convergence rates on `sin`; Runge's function at Chebyshev and uniform nodes; values at nested tensors `(Float^[2,
3])^[7]` and products `Float^[3] × Float^[2]` against scalar tables (`SciLeanTests/ValuesGeneral.lean`); references from
SciPy `interp1d`, `CubicSpline`, `BarycentricInterpolator` and `RegularGridInterpolator` (the 2D spline is compared with
`CubicSpline` over columns then rows, since SciPy's cubic grid method is a different spline). Benchmarks
`interp.{linear,spline,lagrange,grid2d}`.

## Open

- The fit/eval split: an interpolant that stores moments or weights, `O(n + k log n)` for `k` spline evaluations.
- Complex values: `Complex64^[I]` has no flat storage over a real buffer (NumLean gap N22). The umbrella docstring
  of `SciLean/Interpolation.lean` still says that pairs do not work either; products of tensors do.
- Statements for `deriv`, `integral` and the boundary conditions; Consistency/Stability/Rounding statements in the
  layout piloted by Quadrature (rounding of the spline goes through the tridiagonal solve).
- `SciLean/Interpolation/Spec.lean` still opens the docstring of `cubicSpline_clamped_error_le` with "Not proved yet",
  which is no longer true.
- Higher-degree B-splines, grids in more dimensions (by recursion on product index types), O(1) lookup on uniform grids.
