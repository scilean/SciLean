/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.FiniteDifferences.Types
public import SciLean.FiniteDifferences.Stencils
public import SciLean.FiniteDifferences.Internal.Impl.Operators
public import SciLean.LinearAlgebra.Direct

/-!
# Finite differences: grid operators

Derivative operators on uniform grids, in three forms built from one stencil and one
`SciLean.FinDiff.Boundary`:

* As functions, for matrix-free solvers such as `SciLean.LinearAlgebra.cg`: `Stencil.applyAxis`
  along one axis of `R^[n, m]`, `laplacian1D`, `laplacian2D`.
* As band data, for `SciLean.LinearAlgebra.solveTridiagonal`: `Stencil.tridiagonal`.
* As a dense matrix, for small grids and tests: `Stencil.toMatrix`.

`poisson1D` solves the Dirichlet problem $-u'' = f$. To apply a stencil to `R^[n]`, use
`SciLean.FinDiff.Stencil.apply`.

```lean
-- -u'' = 1 with u = 0 at both ends of (0, 1), on 3 interior nodes.
let u := FinDiff.poisson1D 0.25 (⊞[1.0, 1, 1] : Float^[3])
-- u is some (0.09375, 0.125, 0.09375), the exact x (1 - x) / 2.
```

For what these functions guarantee, see `SciLean.FiniteDifferences.OperatorsSpec`.
-/

@[expose] public section

namespace SciLean.FinDiff

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

namespace Stencil

/-- Same as `applyAxis`, writing into the buffer `dst`. The old contents of `dst` are never read. -/
def applyAxisInPlace {k n m : ℕ} (s : Stencil R k) (axis : Fin 2) (bc : Boundary R) (h : R)
    (u : R^[n, m]) (dst : R^[n, m]) : R^[n, m] :=
  Impl.FinDiff.Stencil.applyAxisInPlace s axis bc h u dst

/-- Applies the stencil along one axis of `u : R^[n, m]`, treating each line along that axis as
`SciLean.FinDiff.Stencil.apply` does. The cost is `O(n m k)`, plus the boundary weights for
`oneSided`.

* `s`: the stencil.
* `axis`: `0` to differentiate along the first index, `1` along the second.
* `bc`: the boundary treatment at both ends of that axis.
* `h`: the spacing along that axis.
* `u`: the data.

```lean
let u : Float^[2, 3] := ⊞[[1.0, 2, 3], [4, 5, 6]]
let a := FinDiff.Stencil.central2.applyAxis 0 .oneSided 1 u
-- Every entry of a is 3, the step between the rows.
let b := FinDiff.Stencil.central2.applyAxis 1 .oneSided 1 u
-- Every entry of b is 1, the step along a row.
```
-/
def applyAxis {k n m : ℕ} (s : Stencil R k) (axis : Fin 2) (bc : Boundary R) (h : R)
    (u : R^[n, m]) : R^[n, m] :=
  s.applyAxisInPlace axis bc h u 0

/-- The operator `u ↦ apply s bc h u` as a dense `n × n` matrix, for small grids and tests. The cost
is `O(n² k)`.

* `s`, `bc`, `h`: as in `SciLean.FinDiff.Stencil.apply`.
* `n`: the size of the grid.

The operator is affine in general, so the matrix is only its linear part:
`apply s bc h u = toMatrix s bc h n *ᵥ u + apply s bc h 0`. Nonzero values in `dirichlet` or
`neumann` appear only in the second term, not in the matrix. That term is `0` for `periodic`,
`oneSided` and zero boundary values.

```lean
let A : Float^[3, 3] := FinDiff.Stencil.secondCentral2.toMatrix
  (.dirichlet 0 0) 1 3
-- A is ((-2, 1, 0), (1, -2, 1), (0, 1, -2)).
```
-/
def toMatrix {k : ℕ} (s : Stencil R k) (bc : Boundary R) (h : R) (n : ℕ) : R^[n, n] :=
  Impl.FinDiff.Stencil.toMatrix s bc h n

/-- The operator of a three-point stencil as band data `(lower, diag, upper)`, in the format of
`SciLean.LinearAlgebra.solveTridiagonal`, without forming the matrix. Row `i` has `lower[i]` at the
column `i - 1`, `diag[i]` at `i` and `upper[i]` at `i + 1`.

* `s`: the stencil. Its offsets must lie in `-1, 0, 1`; any others are silently dropped.
* `bc`, `h`: as in `SciLean.FinDiff.Stencil.apply`.
* `n`: the size of the grid.

With `periodic`, the format is that of `SciLean.LinearAlgebra.solveCyclicTridiagonal`: `lower[0]` is
at the column `n - 1` and `upper[n - 1]` at the column `0`. With other boundaries, these two are
`0`.

As with `toMatrix`, nonzero boundary values do not appear in the bands.

With `oneSided`, the bands are not the operator: the first and last rows may reach outside the band,
and those entries are silently dropped. For `SciLean.FinDiff.Stencil.secondCentral2`, row `0` is
`(2, -5, 4, -1)` and only
`(2, -5)` is kept.

```lean
let t : Float^[3] × Float^[3] × Float^[3] :=
  FinDiff.Stencil.secondCentral2.tridiagonal (.dirichlet 0 0) 1 3
-- lower is (0, 1, 1), diag is (-2, -2, -2), upper is (1, 1, 0).
```
-/
def tridiagonal (s : Stencil R 3) (bc : Boundary R) (h : R) (n : ℕ) :
    R^[n] × R^[n] × R^[n] :=
  Impl.FinDiff.Stencil.tridiagonal s bc h n

end Stencil

/-- Same as `laplacian1D`, writing into the buffer `dst`. The old contents of `dst` are never
read. -/
def laplacian1DInPlace {n : ℕ} (bc : Boundary R) (h : R) (u : R^[n]) (dst : R^[n]) : R^[n] :=
  Stencil.secondCentral2.applyInPlace bc h u dst

/-- Computes the second difference $(u_{i-1} - 2 u_i + u_{i+1}) / h^2$ of grid data, an
approximation of $u''$ with the stencil `SciLean.FinDiff.Stencil.secondCentral2`.

* `bc`: what to read beyond the ends of the grid; see `SciLean.FinDiff.Boundary`.
* `h`: the spacing.
* `u`: the data.

This is $+u''$. With `dirichlet` and $h > 0$ its matrix is negative definite, so for
`SciLean.LinearAlgebra.cg`, which needs a positive definite operator, pass its negation. The other
boundaries do not give a definite matrix.

```lean
let d := FinDiff.laplacian1D (.dirichlet 0 0) 1.0
  (⊞[1.0, 2, 1] : Float^[3])
-- d is (0, -2, 0).
```
-/
def laplacian1D {n : ℕ} (bc : Boundary R) (h : R) (u : R^[n]) : R^[n] :=
  laplacian1DInPlace bc h u 0

/-- Same as `laplacian2D`, writing into the buffer `dst`. The old contents of `dst` are never
read. -/
def laplacian2DInPlace {n m : ℕ} (bc : Boundary R) (hx hy : R) (u : R^[n, m])
    (dst : R^[n, m]) : R^[n, m] :=
  Impl.FinDiff.Stencil.applyAxisSumInPlace Stencil.secondCentral2 bc hx hy u dst

/-- Computes the five-point Laplacian of `u : R^[n, m]`: the sum of the second differences along the
two axes.

* `bc`: the boundary treatment on all four sides. `dirichlet left right` puts `left` before index
  `0` and `right` after the last index, on both axes.
* `hx`: the spacing along the first index.
* `hy`: the spacing along the second index.
* `u`: the data.

As with `laplacian1D`, this has the sign of $+Δu$.

```lean
let d := FinDiff.laplacian2D (.dirichlet 0 0) 1 1
  (⊞[[0.0, 0, 0], [0, 1, 0], [0, 0, 0]] : Float^[3, 3])
-- d is ((0, 1, 0), (1, -4, 1), (0, 1, 0)).
```
-/
def laplacian2D {n m : ℕ} (bc : Boundary R) (hx hy : R) (u : R^[n, m]) : R^[n, m] :=
  laplacian2DInPlace bc hx hy u 0

/-- Solves the Dirichlet problem $-u'' = f$ on a grid, by a tridiagonal solve at the cost `O(n)`.

* `h`: the spacing.
* `f`: the right-hand side at the `n` nodes.
* `left`, `right`: the values at the ghost nodes `-1` and `n`; default `0`. The grid holds only the
  interior nodes, so on $(0, 1)$ the spacing is `h = 1 / (n + 1)`.

Returns `some u` with `-laplacian1D (.dirichlet left right) h u = f`, or `none` when the solver
finds a tiny pivot. That cannot happen for $h ≠ 0$ at `ℝ`. At `Float` it happens when $h^2$ is `0`
or infinite: for `h = 0`, and for `h = 1e-200` or `1e200`.

```lean
let u := FinDiff.poisson1D 0.25 (⊞[1.0, 1, 1] : Float^[3])
-- u is some (0.09375, 0.125, 0.09375).
let v := FinDiff.poisson1D 0.25 (⊞[0.0, 0, 0] : Float^[3])
  (left := 1) (right := 2)
-- v is some (1.25, 1.5, 1.75), the straight line from 1 to 2.
```
-/
def poisson1D {n : ℕ} (h : R) (f : R^[n]) (left right : R := 0) : Option (R^[n]) :=
  let t := Stencil.tridiagonal Stencil.secondCentral2 (.dirichlet left right) h n
  LinearAlgebra.solveTridiagonal (-t.1) (-t.2.1) (-t.2.2)
    (f + laplacian1D (.dirichlet left right) h (0 : R^[n]))

end SciLean.FinDiff
