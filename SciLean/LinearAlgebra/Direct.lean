/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.LU
public import SciLean.LinearAlgebra.Internal.Impl.Cholesky
public import SciLean.LinearAlgebra.Internal.Impl.Tridiagonal

/-!
# Linear algebra: direct solvers

Solves square linear systems in a fixed number of steps.

| The matrix is | Use |
|---|---|
| General | `LU.factor`, then `LU.solve` |
| Symmetric positive definite | `Cholesky.factor`, then `Cholesky.solve` |
| Triangular | `solveUpperTriangular`, `solveLowerTriangular` |
| Tridiagonal | `solveTridiagonal` |
| Tridiagonal with periodic corners | `solveCyclicTridiagonal` |

`SciLean.LinearAlgebra.DirectSpec` states what they guarantee.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ## LU factorization -/

namespace LU

/-- Factors a square matrix as $P A = L U$ by Gaussian elimination with partial pivoting. Factor
once to solve several systems with the same matrix. Costs $O(n^3)$.

* `A`: the matrix. All its entries are read.

Returns a `SciLean.LinearAlgebra.LU`, or `none` when a pivot $p$ has $|p| ≤ ε ‖A‖$, where $ε$ is
machine precision and $‖A‖$ the largest absolute value of an entry. A `NaN` pivot also gives `none`.
At `ℝ`, where $ε = 0$, this means exactly that $A$ is singular.

At `Float` the test is only numerical, in both directions. An invertible but badly scaled matrix can
give `none`, such as the diagonal matrix with entries `1e-20` and `1`; rescale it first. A singular
matrix can pass the test because of rounding, and then gives a very large solution.

```lean
let A : Float^[2, 2] := ⊞[[2.0, 1.0], [1.0, 3.0]]
(LinearAlgebra.LU.factor A).map
  (fun f => LinearAlgebra.LU.solve f ⊞[3.0, 5.0])
-- some ⊞[0.8, 1.4]
```
-/
def factor (A : R^[I, I]) : Option (LU R I) :=
  Impl.LinearAlgebra.LU.factor A

/-- Solves $A x = b$, where `f` is the factorization of $A$ from `LU.factor`. Costs $O(n^2)$.

* `f`: the factorization.
* `b`: the right-hand side.

It cannot fail: a singular matrix was already reported by `LU.factor`. -/
def solve (f : LU R I) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.LU.solve f b

/-- The factor $L$ of `f` as a matrix: unit lower triangular, with `1` on the diagonal and `0`
above. -/
def lower (f : LU R I) : R^[I, I] :=
  Impl.LinearAlgebra.LU.lower f

/-- The factor $U$ of `f` as a matrix: upper triangular, with `0` below the diagonal. -/
def upper (f : LU R I) : R^[I, I] :=
  Impl.LinearAlgebra.LU.upper f

/-- The determinant of the matrix that `f` factors. Costs $O(n^2)$.

`LU.factor` gives `none` for a singular matrix, so handle that case yourself, where the determinant
is `0`. At `Float`, `none` can also mean an invertible but badly scaled matrix, whose determinant is
not `0`.

```lean
let A : Float^[2, 2] := ⊞[[2.0, 1.0], [1.0, 3.0]]
(LinearAlgebra.LU.factor A).map LinearAlgebra.LU.det
-- some 5.0
```
-/
def det (f : LU R I) : R :=
  Impl.LinearAlgebra.LU.det f

/-- The row permutation of `f` as a function: `rowPerm f i` is the row of the original matrix that
is now row `i`, so that `(P A) i j = A (rowPerm f i) j`. -/
def rowPerm (f : LU R I) : Fin nI → Fin nI := fun i => f.perm[(i : ℕ)]

end LU

/-! ## Triangular systems -/

/-- Solves $U x = b$ for an upper triangular $U$, by back substitution. Costs $O(n^2)$.

* `U`: the matrix. Only its upper triangle and diagonal are read, so the rest can hold anything.
* `b`: the right-hand side.

It does not check the diagonal: a zero there gives a division by zero, which at `Float` puts `inf`
or `NaN` in the result. -/
def solveUpperTriangular (U : R^[I, I]) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.LU.solveUpperTriangular U b

/-- Solves $L x = b$ for a lower triangular $L$, by forward substitution. Costs $O(n^2)$.

* `L`: the matrix. Only its lower triangle is read, so the rest can hold anything.
* `b`: the right-hand side.
* `unitDiagonal`: when `true`, the diagonal is not read and is taken to be `1`.

Unless `unitDiagonal` is `true`, a zero on the diagonal gives a division by zero, as in
`solveUpperTriangular`.

```lean
-- The entry 99 above the diagonal is ignored.
LinearAlgebra.solveLowerTriangular
  (⊞[[2.0, 99.0], [1.0, 4.0]] : Float^[2, 2]) ⊞[2.0, 9.0]
-- ⊞[1.0, 2.0]
```
-/
def solveLowerTriangular (L : R^[I, I]) (b : R^[I]) (unitDiagonal : Bool := false) : R^[I] :=
  Impl.LinearAlgebra.LU.solveLowerTriangular L b unitDiagonal

/-! ## Tridiagonal systems -/

/-- Solves a tridiagonal system with the Thomas algorithm. Costs $O(n)$.

* `lower`: the sub-diagonal. Entry `i` is in row `i`, and `lower[0]` is ignored if it is finite: at
  `Float`, a `NaN` or `inf` there makes the result `NaN`.
* `diag`: the diagonal.
* `upper`: the super-diagonal. Entry `i` is in row `i`, and `upper[n-1]` is ignored.
* `b`: the right-hand side. Its entries can be scalars or vectors `R^[J]`, for several right-hand
  sides at once.

Returns the solution, or `none` when a pivot of the elimination is zero, up to machine precision
times the size of its terms.

The algorithm does not pivot, so `none` does not mean that the matrix is singular: a zero in
`diag[0]` gives `none` even when the system has a solution. Strictly diagonally dominant systems
always succeed at `ℝ`, and at `Float` unless the margin of dominance is at the level of rounding.

```lean
LinearAlgebra.solveTridiagonal
  (⊞[0.0, 1.0, 1.0] : Float^[3]) ⊞[2.0, 2.0, 2.0] ⊞[1.0, 1.0, 0.0]
  (⊞[3.0, 4.0, 3.0] : Float^[3])
-- some ⊞[1.0, 1.0, 1.0]
```
-/
def solveTridiagonal {n : ℕ} {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs]
    [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y] (lower diag upper : R^[n]) (b : Y^[n]) :
    Option (Y^[n]) :=
  Impl.LinearAlgebra.Tridiagonal.solve lower diag upper b

/-- Solves a tridiagonal system with periodic corners, as for periodic splines. Costs $O(m)$.

* `lower`: entry `i` is in row `i`, column $(i - 1) \bmod m$.
* `diag`: the diagonal.
* `upper`: entry `i` is in row `i`, column $(i + 1) \bmod m$.
* `b`: the right-hand side. Its entries can be scalars or vectors `R^[J]`.

Entries that land on the same column add up: for `m = 2` the two couplings add, and for `m = 1` the
matrix is `diag[0] + lower[0] + upper[0]`.

Returns the solution, or `none` when a pivot is zero, up to machine precision times the size of its
terms. As with `solveTridiagonal`, `none` does not mean that the matrix is singular, because the
block of rows `1…m-1` is eliminated first, without pivoting. It always succeeds when $|lower_i| +
|upper_i| < |diag_i|$ in every row, at `Float` unless the margin is at the level of rounding.

```lean
LinearAlgebra.solveCyclicTridiagonal
  (⊞[1.0, 1.0, 1.0] : Float^[3]) ⊞[4.0, 4.0, 4.0] ⊞[1.0, 1.0, 1.0]
  (⊞[6.0, 6.0, 6.0] : Float^[3])
-- some ⊞[1.0, 1.0, 1.0]
```
-/
def solveCyclicTridiagonal {m : ℕ} {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs]
    [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y] (lower diag upper : R^[m]) (b : Y^[m]) :
    Option (Y^[m]) :=
  Impl.LinearAlgebra.Tridiagonal.solveCyclic lower diag upper b

/-! ## Cholesky factorization -/

namespace Cholesky

/-- Factors a symmetric positive definite matrix as $A = L L^T$. It needs about half the operations
of `SciLean.LinearAlgebra.LU.factor`, and also tells whether the matrix is positive definite. Costs
$O(n^3)$.

* `A`: the matrix. Only its lower triangle and diagonal are read. The entries above the diagonal are
  ignored, so a matrix that is not symmetric is treated as the symmetric matrix with that lower
  triangle, without any warning.

Returns a `SciLean.LinearAlgebra.Cholesky`, or `none` when a pivot $A_{ii} - ∑_j L_{ij}^2$ (with
$j < i$) is
at most $ε |A_{ii}|$, where $ε$ is machine precision. At `ℝ`, where $ε = 0$, this means exactly that
the matrix is not positive definite. At `Float` it is a numerical test, and a `NaN` among the entries
it reads also gives `none`.

```lean
let A : Float^[2, 2] := ⊞[[4.0, 2.0], [2.0, 3.0]]
(LinearAlgebra.Cholesky.factor A).map
  (fun c => LinearAlgebra.Cholesky.solve c ⊞[6.0, 5.0])
-- some ⊞[1.0, 1.0]
```
-/
def factor (A : R^[I, I]) : Option (Cholesky R I) :=
  Impl.LinearAlgebra.Cholesky.factor A

/-- Solves $A x = b$, where `c` is the factorization of $A$ from `Cholesky.factor`. Costs $O(n^2)$.

* `c`: the factorization.
* `b`: the right-hand side.

It cannot fail: a matrix that is not positive definite was already reported by `Cholesky.factor`. -/
def solve (c : Cholesky R I) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.Cholesky.solve c b

end Cholesky

end SciLean.LinearAlgebra
