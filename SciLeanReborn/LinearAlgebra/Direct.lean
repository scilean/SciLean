module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.LU
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Cholesky
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Tridiagonal

/-!
# Linear algebra: Direct

* `LU.factor`, `LU.solve`, `LU.lower`, `LU.upper`, `LU.det`: LU with partial pivoting.
* `solveUpperTriangular`, `solveLowerTriangular`: substitution.
* `solveTridiagonal`, `solveCyclicTridiagonal`: the Thomas algorithm and its cyclic variant, for values `Y` with `HasDefaultFlatRepr Y` (scalars, tensors, nested tensors).
* `Cholesky.factor`, `Cholesky.solve`: for symmetric positive definite matrices.

The statements about these functions are in `SciLeanReborn.LinearAlgebra.DirectSpec`; the bodies delegate to
`LinearAlgebra/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ## LU factorization -/

namespace LU

/-- LU factorization with partial pivoting, `P A = L U` (see `LU` for the packed storage). Reads
all of `A`. The result is `none` when a pivot is exactly zero, i.e. (at `ℝ`) exactly when `A` is
singular; at `Float`, only an exactly zero pivot gives `none`, so a nearly singular matrix is
factored with a large growth. -/
-- GAP(N18): the pivot test `pivot = 0` should be `|pivot| ≤ machinePrec · ‖A‖`.
def factor (A : R^[I, I]) : Option (LU R I) :=
  Impl.LinearAlgebra.LU.factor A

/-- Solves `A x = b` from the factorization `f` of `A`: forward substitution with `L` on the
permuted `b`, then back substitution with `U`. Total: singularity was already reported by
`factor`. -/
def solve (f : LU R I) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.LU.solve f b

/-- The unit lower triangular factor `L` of `f` as a matrix: `1` on the diagonal, the multipliers
of `f.lu` strictly below it and `0` above. -/
def lower (f : LU R I) : R^[I, I] :=
  Impl.LinearAlgebra.LU.lower f

/-- The upper triangular factor `U` of `f` as a matrix: the entries of `f.lu` on and above the
diagonal and `0` below. -/
def upper (f : LU R I) : R^[I, I] :=
  Impl.LinearAlgebra.LU.upper f

/-- The determinant of the factored matrix: the sign of the permutation `f.perm` times the
product of the diagonal of `U`. -/
def det (f : LU R I) : R :=
  Impl.LinearAlgebra.LU.det f

/-- The row map of `f`: `rowPerm f i = f.perm[i]` is the original row now at row `i`, so that
`(P A) i j = A (rowPerm f i) j`. -/
def rowPerm (f : LU R I) : Fin nI → Fin nI := fun i => f.perm[(i : ℕ)]

end LU

/-! ## Triangular systems -/

/-- Solves `U x = b` by back substitution for an upper triangular `U`. Reads only the upper
triangle of `U` (the diagonal included); a zero on the diagonal gives a division by zero (at
`Float`, `inf` or `nan`), so check the diagonal first. -/
def solveUpperTriangular (U : R^[I, I]) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.LU.solveUpperTriangular U b

/-- Solves `L x = b` by forward substitution for a lower triangular `L`. Reads only the lower
triangle of `L`; with `unitDiagonal`, the diagonal is not read and taken to be `1`. -/
def solveLowerTriangular (L : R^[I, I]) (b : R^[I]) (unitDiagonal : Bool := false) : R^[I] :=
  Impl.LinearAlgebra.LU.solveLowerTriangular L b unitDiagonal

/-! ## Tridiagonal systems -/

/-- Solves the tridiagonal system with sub-diagonal `lower`, diagonal `diag` and super-diagonal
`upper` by the Thomas algorithm (no pivoting); `lower[0]` and `upper[n-1]` are ignored. The
right-hand side `b` has values `Y` with `HasDefaultFlatRepr Y` (`R`, vectors `R^[J]` for the spline
moments, nested tensors). `none` when a pivot of the forward sweep is exactly zero; this does not happen for
strictly row diagonally dominant systems. -/
-- GAP(N18): the pivot test `βᵢ = 0` should be `|βᵢ| ≤ machinePrec · (|lᵢ| |c'ᵢ₋₁| + |dᵢ|)`.
def solveTridiagonal {n : ℕ} {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs]
    [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y] (lower diag upper : R^[n]) (b : Y^[n]) :
    Option (Y^[n]) :=
  Impl.LinearAlgebra.Tridiagonal.solve lower diag upper b

/-- Solves the cyclic tridiagonal system, where the matrix has `diag i` on the diagonal and
`lower i` and `upper i` added at the columns `(i - 1) mod m` and `(i + 1) mod m` (periodic
splines). `none` when a block solve or the bordering pivot has an exactly zero pivot; this does
not happen when `|lower i| + |upper i| < |diag i|` in every row. -/
-- GAP(N18): the block pivot tests as in `solveTridiagonal`; for `m = 1` the test `s = 0` should
-- be `|s| ≤ machinePrec · (|d₀| + |l₀| + |u₀|)`, and the bordering pivot test `α = 0` should be
-- `|α| ≤ machinePrec · (|d₀| + |u₀ w₁| + |l₀ w_{m-1}|)`.
def solveCyclicTridiagonal {m : ℕ} {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs]
    [HasFlatRepr Y Rs nY] [AddGroupOps Y] [SMul R Y] (lower diag upper : R^[m]) (b : Y^[m]) :
    Option (Y^[m]) :=
  Impl.LinearAlgebra.Tridiagonal.solveCyclic lower diag upper b

/-! ## Cholesky factorization -/

namespace Cholesky

/-- Cholesky factorization `A = L Lᵀ` of a symmetric positive definite matrix. Reads only the
lower triangle of `A` (the diagonal included), so `A` is taken to be the symmetric matrix with
that lower triangle. The result is `none` when a pivot `Aᵢᵢ - ∑ⱼ<ᵢ Lᵢⱼ²` is not positive, i.e.
(at `ℝ`) exactly when that matrix is not positive definite; at `Float`, the same test on the
computed pivots. -/
-- GAP(N18): the pivot test `pivot ≤ 0` guards the square root and the divisions by `Lⱼⱼ`; it
-- should be `pivot ≤ machinePrec · Aᵢᵢ`.
def factor (A : R^[I, I]) : Option (Cholesky R I) :=
  Impl.LinearAlgebra.Cholesky.factor A

/-- Solves `A x = b` from the Cholesky factor `c` of `A`: forward substitution with `L`, then
back substitution with `Lᵀ`. Total: indefiniteness was already reported by `factor`. -/
def solve (c : Cholesky R I) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.Cholesky.solve c b

end Cholesky

end SciLeanReborn.LinearAlgebra
