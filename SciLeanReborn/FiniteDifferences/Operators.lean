module

public import SciLeanReborn.Basic
public import SciLeanReborn.FiniteDifferences.Types
public import SciLeanReborn.FiniteDifferences.Stencils
public import SciLeanReborn.FiniteDifferences.Internal.Impl.Operators
public import SciLeanReborn.LinearAlgebra.Direct

/-!
# Finite differences: grid operators

Derivative operators on uniform grids, as functions (for `LinearAlgebra.cg`, `lanczos`), as
tridiagonal data (for `LinearAlgebra.solveTridiagonal`) and as dense matrices (small `n`, tests
and Theory). All three come from one stencil and one boundary treatment.

* `Stencil.applyAxis`, `Stencil.applyAxisInPlace`: a stencil along one axis of `R^[n, m]`.
* `laplacian1D`, `laplacian2D` (with the in-place variants): the second differences.
* `Stencil.toMatrix`, `Stencil.tridiagonal`: the operator as a matrix and as band data.
* `poisson1D`: the Dirichlet problem `-u'' = f`.

Every operator has the argument shape `(method) (bc) (h) (data)` of `Stencil.apply`, with the
implicit sizes first (see `Types.lean`).

`Stencil.apply` of the grid data is in `SciLeanReborn.FiniteDifferences.Stencils`. The
statements about these functions are in `SciLeanReborn.FiniteDifferences.OperatorsSpec`.
-/

@[expose] public section

namespace SciLeanReborn.FinDiff

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

namespace Stencil

/-- The stencil applied along the axis `axis` (`0`: the first index, `1`: the second) of the
grid data `u : R^[n, m]` with the boundary treatment `bc` on both ends of that axis, written
into `dst`; the other index is a parameter, so every line along the axis is `Stencil.apply`
with the same `h`. The spacing `h` is the one of that axis. -/
def applyAxisInPlace {k n m : ℕ} (s : Stencil R k) (axis : Fin 2) (bc : Boundary R) (h : R)
    (u : R^[n, m]) (dst : R^[n, m]) : R^[n, m] :=
  Impl.FinDiff.Stencil.applyAxisInPlace s axis bc h u dst

/-- The stencil applied along one axis of `u : R^[n, m]`, see `applyAxisInPlace` (the pure
variant, defined from it). -/
def applyAxis {k n m : ℕ} (s : Stencil R k) (axis : Fin 2) (bc : Boundary R) (h : R)
    (u : R^[n, m]) : R^[n, m] :=
  s.applyAxisInPlace axis bc h u 0

/-- The operator `u ↦ apply s bc h u` as a matrix, for the grid size `n`: the linear part of the
(affine) map, so that `apply s bc h u = toMatrix s bc h n *ᵥ u + apply s bc h 0`; the second
term is the contribution of the boundary values of `bc` and is `0` for `periodic`,
`oneSided` and the homogeneous `dirichlet 0 0`, `neumann 0 0`. Dense, `n²` entries: for small
`n`, tests and Theory. -/
def toMatrix {k : ℕ} (s : Stencil R k) (bc : Boundary R) (h : R) (n : ℕ) : R^[n, n] :=
  Impl.FinDiff.Stencil.toMatrix s bc h n

/-- The band data `(lower, diag, upper)` of the operator for a three-point stencil, in the
format of `LinearAlgebra.solveTridiagonal`: row `i` of the matrix `toMatrix s bc h n` has
`lower[i]` at the column `i - 1`, `diag[i]` at `i` and `upper[i]` at `i + 1`. For `periodic` the
wrap-around entries are included in the cyclic format of `LinearAlgebra.solveCyclicTridiagonal`
(`lower[0]` at the column `n - 1`, `upper[n - 1]` at the column `0`). The offsets of `s` must lie
in `{-1, 0, 1}`; for `oneSided` the entries of the shifted rows outside the band are dropped. -/
def tridiagonal (s : Stencil R 3) (bc : Boundary R) (h : R) (n : ℕ) :
    R^[n] × R^[n] × R^[n] :=
  Impl.FinDiff.Stencil.tridiagonal s bc h n

end Stencil

/-- The second difference `(u_{i-1} - 2 uᵢ + u_{i+1}) / h²` (`Stencil.secondCentral2`) of the
grid data `u : R^[n]`, written into `dst`. This is `u''`; the negative Laplacian is
`-laplacian1D`. -/
def laplacian1DInPlace {n : ℕ} (bc : Boundary R) (h : R) (u : R^[n]) (dst : R^[n]) : R^[n] :=
  Stencil.secondCentral2.applyInPlace bc h u dst

/-- The second difference of `u : R^[n]`, see `laplacian1DInPlace`. -/
def laplacian1D {n : ℕ} (bc : Boundary R) (h : R) (u : R^[n]) : R^[n] :=
  laplacian1DInPlace bc h u 0

/-- The five-point Laplacian of `u : R^[n, m]`, written into `dst`: the sum of the second
differences along the two axes, with the spacings `hx` (first index) and `hy` (second index) and
the boundary treatment `bc` on all four sides. -/
def laplacian2DInPlace {n m : ℕ} (bc : Boundary R) (hx hy : R) (u : R^[n, m])
    (dst : R^[n, m]) : R^[n, m] :=
  Impl.FinDiff.Stencil.applyAxisSumInPlace Stencil.secondCentral2 bc hx hy u dst

/-- The five-point Laplacian of `u : R^[n, m]`, see `laplacian2DInPlace`. -/
def laplacian2D {n m : ℕ} (bc : Boundary R) (hx hy : R) (u : R^[n, m]) : R^[n, m] :=
  laplacian2DInPlace bc hx hy u 0

/-- Solves the Dirichlet problem `-u'' = f` on the grid of spacing `h` with the values `left`
and `right` (default `0`) at the ghost nodes `-1` and `n`: the unknown `u : R^[n]` satisfies
`-laplacian1D (.dirichlet left right) h u = f`. The boundary is always Dirichlet (the other
treatments make the problem singular or are not Dirichlet data), so it is given by the two named
values instead of a `Boundary`; the arguments are the spacing and the right-hand side, as in
the other operators, `poisson1D h f (left := 1)`. The system is tridiagonal and weakly
diagonally dominant, solved by `LinearAlgebra.solveTridiagonal`; the result is `none` when that
reports a zero pivot, which does not happen for `h ≠ 0` at `ℝ` (the pivots are
`(i + 2) / ((i + 1) h²)`). -/
def poisson1D {n : ℕ} (h : R) (f : R^[n]) (left right : R := 0) : Option (R^[n]) :=
  let t := Stencil.tridiagonal Stencil.secondCentral2 (.dirichlet left right) h n
  LinearAlgebra.solveTridiagonal (-t.1) (-t.2.1) (-t.2.2)
    (f + laplacian1D (.dirichlet left right) h (0 : R^[n]))

end SciLeanReborn.FinDiff
