module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Basic
public import SciLeanReborn.LinearAlgebra.Impl.Arnoldi
public import SciLeanReborn.LinearAlgebra.Impl.CG
public import SciLeanReborn.LinearAlgebra.Impl.Cholesky
public import SciLeanReborn.LinearAlgebra.Impl.Givens
public import SciLeanReborn.LinearAlgebra.Impl.GMRES
public import SciLeanReborn.LinearAlgebra.Impl.Hessenberg
public import SciLeanReborn.LinearAlgebra.Impl.Lanczos
public import SciLeanReborn.LinearAlgebra.Impl.LU
public import SciLeanReborn.LinearAlgebra.Impl.QR
public import SciLeanReborn.LinearAlgebra.Impl.Ritz
public import SciLeanReborn.LinearAlgebra.Impl.Schur
public import SciLeanReborn.LinearAlgebra.Impl.SVD
public import SciLeanReborn.LinearAlgebra.Impl.Tridiagonal
public import SciLeanReborn.LinearAlgebra.Spec.Arnoldi
public import SciLeanReborn.LinearAlgebra.Spec.CG
public import SciLeanReborn.LinearAlgebra.Spec.Cholesky
public import SciLeanReborn.LinearAlgebra.Spec.Givens
public import SciLeanReborn.LinearAlgebra.Spec.GMRES
public import SciLeanReborn.LinearAlgebra.Spec.Hessenberg
public import SciLeanReborn.LinearAlgebra.Spec.Lanczos
public import SciLeanReborn.LinearAlgebra.Spec.LeastSquares
public import SciLeanReborn.LinearAlgebra.Spec.LU
public import SciLeanReborn.LinearAlgebra.Spec.QR
public import SciLeanReborn.LinearAlgebra.Spec.Ritz
public import SciLeanReborn.LinearAlgebra.Spec.Schur
public import SciLeanReborn.LinearAlgebra.Spec.SVD
public import SciLeanReborn.LinearAlgebra.Spec.Triangular
public import SciLeanReborn.LinearAlgebra.Spec.Tridiagonal
public import SciLeanReborn.LinearAlgebra.Theory.Arnoldi
public import SciLeanReborn.LinearAlgebra.Theory.CG
public import SciLeanReborn.LinearAlgebra.Theory.CGBound
public import SciLeanReborn.LinearAlgebra.Theory.Chebyshev
public import SciLeanReborn.LinearAlgebra.Theory.Cholesky
public import SciLeanReborn.LinearAlgebra.Theory.EckartYoung
public import SciLeanReborn.LinearAlgebra.Theory.Francis
public import SciLeanReborn.LinearAlgebra.Theory.GMRES
public import SciLeanReborn.LinearAlgebra.Theory.LU
public import SciLeanReborn.LinearAlgebra.Theory.Lanczos
public import SciLeanReborn.LinearAlgebra.Theory.Hessenberg
public import SciLeanReborn.LinearAlgebra.Theory.Householder
public import SciLeanReborn.LinearAlgebra.Theory.Jacobi
public import SciLeanReborn.LinearAlgebra.Theory.JacobiFinish
public import SciLeanReborn.LinearAlgebra.Theory.LeastSquares
public import SciLeanReborn.LinearAlgebra.Theory.MinNorm
public import SciLeanReborn.LinearAlgebra.Theory.QR
public import SciLeanReborn.LinearAlgebra.Theory.QRAlgorithm
public import SciLeanReborn.LinearAlgebra.Theory.Ritz
public import SciLeanReborn.LinearAlgebra.Theory.Rotation
public import SciLeanReborn.LinearAlgebra.Theory.Schur
public import SciLeanReborn.LinearAlgebra.Theory.SVD
public import SciLeanReborn.LinearAlgebra.Theory.Krylov
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Linear algebra

Dense matrices `R^[I, J]` and vectors `R^[I]`, over index types `I`, `J`.

* **Direct solves** (`LU.factor`, `LU.solve`, `LU.lower`, `LU.upper`, `LU.det`): LU with partial
  pivoting. `solveUpperTriangular`, `solveLowerTriangular`: substitution. `solveTridiagonal`,
  `solveCyclicTridiagonal`: the Thomas algorithm and its cyclic variant, for values in any value
  space. `Cholesky.factor`, `Cholesky.solve`: for symmetric positive definite matrices.
* **QR and least squares** (`QR.factor`, `QR.applyQT`, `QR.applyQ`, `QR.q`, `QR.r`, `givens`,
  `lstsq`): Householder QR in the compact form of `QR` with the implicit `Q`, Givens rotations,
  and least squares by QR. The reflectors are `householderMatrix` (`Theory/Householder.lean`).
* **Schur form and eigenvalues** (`hessenberg`, `schur`, `Schur.eigenvalues`): Hessenberg
  reduction by Householder similarities, the real Schur form by the Francis double-shift QR
  algorithm with deflation, and the eigenvalues as real and imaginary parts read from its
  diagonal blocks; real arithmetic only, no complex scalars. Schur's theorem (`schur_theorem`,
  `schur_theorem_real`) and the shapes `IsUpperHessenberg`, `IsQuasiUpperTriangular`
  (`Theory/Schur.lean`) are pure mathematics on Mathlib matrices.
* **Singular value decomposition** (`svd`, `SVD.truncate`, `lstsqMinNorm`): the SVD by one-sided
  Jacobi sweeps, its truncation (Eckart–Young, `eckart_young`), and the minimum-norm least
  squares solution with a relative rank threshold `rcond`. The predicate `IsSVD` and the
  truncation `svdTruncate` (`Theory/SVD.lean`) are pure mathematics on Mathlib matrices.
* **Krylov subspaces** (`arnoldi`, `lanczos`, `lanczosCoeffs`, `Arnoldi.vec`, `Lanczos.vec`,
  `Arnoldi.ritzValues`, `Lanczos.ritzValues`): matrix-free on operators `R^[I] → R^[I]`; the
  Arnoldi process with modified Gram–Schmidt, the Lanczos recurrence for symmetric operators and
  its storage-free form with only `α` and `β`, both with an exact breakdown test and without
  reorthogonalization, and the Ritz values through `schur`. The Krylov spaces `krylov`
  (`Theory/Krylov.lean`) are pure mathematics.
* **Krylov solvers** (`cgInPlace`, `cg`, `gmresInPlace`, `gmres`): preconditioned conjugate
  gradients and restarted GMRES with right preconditioning, matrix-free, with in-place operators
  writing into solver-owned buffers (memory `O(n)` and `O(restart · n)`) and the pure variants
  defined from them; SciPy's stopping test. The energy norm `energyNorm` is in
  `Theory/Krylov.lean`.

Skeleton for review: the bodies are `sorry` except those that delegate to an existing `Impl`
(`LU.factor`, `LU.solve`, `solveUpperTriangular`, `solveTridiagonal`, `solveCyclicTridiagonal`),
and so are the proofs that no existing `Spec` lemma gives. Later steps add the other topics.

Every function is total: failure is reported by `Option` (a pivot that is exactly zero at
`Float`) or, for the iterative methods, by `Status`, never by `panic`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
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
right-hand side `b` has values in a value space `Y` (`R`, or vectors `R^[J]` for the spline
moments). `none` when a pivot of the forward sweep is exactly zero; this does not happen for
strictly row diagonally dominant systems. -/
-- GAP(N18): the pivot test `βᵢ = 0` should be `|βᵢ| ≤ machinePrec · (|lᵢ| |c'ᵢ₋₁| + |dᵢ|)`.
def solveTridiagonal {n : ℕ} {Y : Type} {nY : ℕ} [HasDefaultFlatRepr Y Rs]
    [HasFlatRepr Y Rs nY] [ValueSpace Y R] (lower diag upper : R^[n]) (b : Y^[n]) :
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
    [HasFlatRepr Y Rs nY] [ValueSpace Y R] (lower diag upper : R^[m]) (b : Y^[m]) :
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

/-! ## QR factorization and least squares -/

namespace QR

/-- Householder QR of `A : R^[I, J]` in the compact form of `QR` (LAPACK `geqrf`): for each
column `j` the reflector `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ` zeroes the entries of column `j` below the diagonal
and is applied to the later columns, `vⱼ` is stored below the diagonal with the leading entry
`vⱼ[j] = 1` implicit, and `τⱼ = 2 / vⱼᵀ vⱼ`, so that `Hⱼ = householderMatrix vⱼ`. Then
`A = Q R` with `Q = H₀ ⋯ Hₙ₋₁`. Total: a column that is already zero below the diagonal gives
`τⱼ = 0` (`Hⱼ = 1`). The intended case is `nJ ≤ nI`; for a wide matrix, see `QR`.
Cost `O(m n²)`. -/
-- GAP(N18): the zero-column test `‖A[j.., j]‖ = 0` should be `‖A[j.., j]‖ ≤ machinePrec · ‖A‖`.
def factor (A : R^[I, J]) : QR R I J :=
  Impl.LinearAlgebra.QR.factor A

/-- `Qᵀ b` for the implicit full `Q = H₀ ⋯ Hₙ₋₁` of `f`, a vector in `R^[I]`: the reflectors
`H₀, H₁, …` applied in this order to `b`. Cost `O(m n)` and no matrix is formed. -/
def applyQT (f : QR R I J) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.QR.applyQT f b

/-- `Q b` for the implicit full `Q` of `f`: the reflectors `Hₙ₋₁, …, H₀` applied in this order to
`b`. Cost `O(m n)`. -/
def applyQ (f : QR R I J) (b : R^[I]) : R^[I] :=
  Impl.LinearAlgebra.QR.applyQ f b

/-- The thin `Q` of `f`, the first `nJ` columns of the full `Q`, as a matrix `R^[I, J]` with
`Qᵀ Q = 1`: column `j` is `Q eⱼ`. Meant for `nJ ≤ nI`. Cost `O(m n²)`. -/
def q (f : QR R I J) : R^[I, J] :=
  Impl.LinearAlgebra.QR.q f

/-- The factor `R` of `f`, upper triangular and square, `R^[J, J]`: the entries of `f.qr` on and
above the diagonal (rows `j < nJ`), `0` below. Meant for `nJ ≤ nI`. -/
def r (f : QR R I J) : R^[J, J] :=
  Impl.LinearAlgebra.QR.r f

end QR

/-- The Givens rotation of `(a, b)`: returns `(c, s)` such that the rotation
`[[c, s], [-s, c]]` maps `(a, b)` to `(r, 0)` with `r = √(a² + b²) ≥ 0`. Sign convention:
`r` is nonnegative, so `c = a / r` and `s = b / r` (`c` has the sign of `a`). For `a = b = 0` the
result is `(1, 0)`. Computed without overflow of `a²` and `b²`. -/
-- GAP(N18): the test `r = 0` should be `r ≤ machinePrec · scale`, with `scale` the norm of the
-- column that `(a, b)` comes from.
def givens (a b : R) : R × R :=
  Impl.LinearAlgebra.givens a b

/-- Least squares `min_x ‖A x - b‖` by QR: `QR.factor A`, then `Qᵀ b` (`QR.applyQT`), then back
substitution with `R` on the first `nJ` entries. Reads all of `A` and `b`. The result is `none`
when `R` has an exactly zero diagonal entry (`A` is rank deficient, then the minimizer is not
unique), and for a wide matrix `nJ > nI`; the minimum-norm minimizer in that case is the SVD
route. Cost `O(m n²)`. -/
-- GAP(N18): the test `rⱼⱼ = 0` should be `|rⱼⱼ| ≤ machinePrec · ‖A‖` (a numerical rank test).
def lstsq (A : R^[I, J]) (b : R^[I]) : Option (R^[J]) :=
  Impl.LinearAlgebra.QR.lstsq A b

/-! ## Hessenberg reduction, real Schur form and eigenvalues -/

/-- Hessenberg reduction `A = Q H Qᵀ` by Householder similarities (LAPACK `gehrd` and `orghr`):
for each column `j < n - 2`, the reflector `Pⱼ = householderMatrix vⱼ` acting on the rows
`j + 1, …, n - 1` zeroes column `j` below the first subdiagonal and is applied on both sides,
`H ← Pⱼ H Pⱼ`; then `Q = P₀ ⋯ Pₙ₋₃` is formed. `H` is upper Hessenberg (`IsUpperHessenberg`,
`Theory/Schur.lean`) and the entries below its first subdiagonal are exactly zero. Total: a column
that is already zero below the subdiagonal gives `Pⱼ = 1`, as in `QR.factor`. Cost `O(n³)`. -/
-- GAP(N18): the zero-column test `‖A[j+1.., j]‖ = 0` should be
-- `‖A[j+1.., j]‖ ≤ machinePrec · ‖A‖`.
def hessenberg (A : R^[I, I]) : Hessenberg R I :=
  Impl.LinearAlgebra.hessenberg A

/-- The real Schur form `A = Q T Qᵀ` (`Schur`) by the Francis double-shift QR algorithm (LAPACK
`hseqr`/`lahqr`, Golub–Van Loan Alg. 7.5.2). First `hessenberg A` gives `Q` and `T := H`. Then,
on an active window of rows and columns `l, …, m` (initially all of them):

* **Deflation test.** A subdiagonal entry `t[i+1, i]` of the current iterate *deflates* when
  `t[i+1, i] = 0 ∨ |t[i+1, i]| ≤ cfg.tol * (|t[i, i]| + |t[i+1, i+1]|)`, with the current
  diagonal entries; it is then set to exactly `0`. Before every step the test is applied from
  the bottom `i = m - 1` upwards to `i = l`; at the first entry that deflates, the window becomes
  the rows and columns `i + 1, …, m` below it. With `cfg.tol ≤ 0` only exact zeros deflate, and
  `A = Q T Qᵀ` stays exact (at `ℝ`).
* **Blocks.** A window of size `1` is a finished `1 × 1` block; a window of size `2` is finished
  by one rotation that splits it into two `1 × 1` blocks when its eigenvalues are real and
  otherwise standardizes it to `[[a, b], [c, a]]` with `b c < 0` (LAPACK `lanv2`); then `m`
  moves above the finished block and the window is reset.
* **QR step.** Otherwise one Francis double-shift step (the shifts are the eigenvalues of the
  trailing `2 × 2` block of the window, with an exceptional shift after every `10` steps without
  deflation) is chased through the window. Every step is an orthogonal similarity applied to the
  full rows and columns of `T` and accumulated into `Q`, and counts as one iteration.

The status is `converged` when every block is finished, and `maxIter` when `cfg.maxIter` steps
(`30 * n` for `cfg.maxIter = 0`) did not finish them. Every deflation changes `T` by its deflated
entry: with `cfg.tol > 0`, `T` is the Schur form of a nearby matrix and `A = Q T Qᵀ` holds only up
to those entries (`schur_spec`). Reads `cfg.tol` and `cfg.maxIter` only. Cost `O(n³)`. -/
-- GAP(N18): the default `cfg.tol = 0` never deflates at `Float`; the test should be
-- `|t[i+1, i]| ≤ max (cfg.tol, machinePrec) · (|t[i, i]| + |t[i+1, i+1]|)`, or
-- `≤ machinePrec · ‖A‖` when both diagonal entries are zero. The real-eigenvalue test of the
-- `2 × 2` blocks (`lanv2`: `δ ≥ 0`) should be `δ ≥ machinePrec · scale²`, `scale` the largest
-- entry of the block.
def schur (A : R^[I, I]) (cfg : Config R := {}) : Schur R I :=
  Impl.LinearAlgebra.schur A cfg

/-- The eigenvalues read from the diagonal blocks of `s.t`, as their real parts and imaginary
parts (LAPACK `wr` and `wi`). The blocks are read from the top: at row `i`, a `2 × 2` block on
the rows `i, i + 1` when `i + 1 < n` and `t[i+1, i] ≠ 0`, otherwise a `1 × 1` block. A `1 × 1`
block gives `t[i, i]` with imaginary part `0`. A `2 × 2` block `[[a, b], [c, d]]` with
`δ = ((a - d) / 2)² + b c < 0` gives the conjugate pair `(a + d) / 2 ± i √(-δ)`, adjacent, the
one with positive imaginary part first; with `δ ≥ 0` (not produced by `schur` at `ℝ`) the two real
eigenvalues `(a + d) / 2 ± √δ`. For a quasi-upper-triangular `s.t` these are the eigenvalues of
`s.t` with multiplicity (`schur_eigenvalues`); after `maxIter` they are only estimates. -/
def Schur.eigenvalues (s : Schur R I) : R^[I] × R^[I] :=
  Impl.LinearAlgebra.Schur.eigenvalues s

/-! ## Singular value decomposition and minimum-norm least squares -/

/-- The singular value decomposition `A = U Σ Vᵀ` (`SVD`) by one-sided Jacobi (Hestenes; Demmel,
*Applied Numerical Linear Algebra*, Alg. 5.11; LAPACK `gesvj` without its preconditioning), the
recommendation for the review; the alternative is Golub–Kahan bidiagonalization followed by
implicit QR on the bidiagonal (LAPACK `gesvd`), faster for large matrices but with a
backward-error statement only. Start with `W := A` and `V := 1`; a sweep visits the column pairs
`(i, j)`, `i < j`, in the row-cyclic order `(0, 1), (0, 2), …, (0, n-1), (1, 2), …`. For a pair,
with `α = ‖wᵢ‖²`, `β = ‖wⱼ‖²`, `γ = wᵢᵀ wⱼ`:

* **Stopping test.** The pair is skipped when `γ = 0 ∨ |γ| ≤ cfg.tol * √(α β)`, i.e.
  `|wᵢᵀ wⱼ| ≤ tol ‖wᵢ‖ ‖wⱼ‖`; with `cfg.tol ≤ 0`, only exactly orthogonal pairs are skipped.
* **Rotation.** Otherwise `ζ = (β - α) / (2 γ)`, `t = sign ζ / (|ζ| + √(1 + ζ²))` (`sign 0 = 1`),
  `c = 1 / √(1 + t²)`, `s = c t`, and `(wᵢ, wⱼ) ← (c wᵢ - s wⱼ, s wᵢ + c wⱼ)`, the same rotation
  of the columns `vᵢ, vⱼ` of `V`. At `ℝ` this makes `wᵢᵀ wⱼ = 0` exactly.

The status is `converged` after a sweep that rotates no pair (so every pair passes the test at
the final `W`), and `maxIter` after `cfg.maxIter` sweeps (`30` for `cfg.maxIter = 0`) that all
rotated; `iterations` counts the sweeps, the final rotation-free one included. Then, for every
status, `σⱼ = ‖wⱼ‖`, the columns of `W` and `V` are permuted (stably) so that `σ` is
**nonincreasing**, `σ₀ ≥ σ₁ ≥ ⋯ ≥ 0`, and `uⱼ = wⱼ / σⱼ` for `σⱼ > 0`, `uⱼ = 0` for `σⱼ = 0`.
Since every rotation is exact at `ℝ`, `W = A V` with `V` orthogonal throughout, so
`A = U Σ Vᵀ` holds for every status and every `cfg.tol`; the tolerance only bounds the loss of
orthogonality of `U`, `|uᵢᵀ uⱼ| ≤ cfg.tol` on `converged` (`svd_spec`). Meant for `nJ ≤ nI` (see
`SVD`). Reads `cfg.tol` and `cfg.maxIter` only. Cost `O(m n²)` per sweep. -/
-- GAP(N18): the default `cfg.tol = 0` never stops at `Float`; the test should be
-- `|γ| ≤ max cfg.tol (machinePrec · √nI) · √(α β)` (LAPACK `gesvj`). The zero test `σⱼ = 0` before
-- `uⱼ = wⱼ / σⱼ` should be `σⱼ ≤ machinePrec · σ₀`.
def svd (A : R^[I, J]) (cfg : Config R := {}) : SVD R I J :=
  Impl.LinearAlgebra.svd A cfg

/-- The truncation `∑_{i < k} σᵢ uᵢ vᵢᵀ` of `s` to its first `k` terms, a matrix of rank at most
`k` (`svdTruncate`, `Theory/SVD.lean`). For a converged SVD at `cfg.tol = 0` it is a best
approximation of `A` of rank at most `k` in the spectral norm (`SVD.truncate_isMin`). For
`k ≥ nJ` it is `U Σ Vᵀ`. Cost `O(m n k)`. -/
def SVD.truncate (s : SVD R I J) (k : ℕ) : R^[I, J] :=
  Impl.LinearAlgebra.SVD.truncate s k

/-- The minimum-norm least squares solution `x = ∑ᵢ (uᵢᵀ b / σᵢ) vᵢ` through `s := svd A cfg`
(LAPACK `gelss`, NumPy `lstsq`), where the sum runs over the singular values kept by the rank
test `0 < σᵢ ∧ rcond * σ₀ < σᵢ`; the others are treated as zero. With `rcond ≤ 0` every positive
singular value is kept, and `x` is the pseudoinverse solution `A⁺ b`. Accepts every shape, rank
deficient and wide matrices included.
The result is a `Result` so that it carries the status of the SVD: `x`, the recomputed
`residualNorm = ‖b - A x‖`, `status = s.status` and `iterations = s.iterations` (sweeps), and
`matvecs = 1` (the residual). On `maxIter` the `x` is computed from the unconverged `s` and is
not the minimizer. Cost: that of `svd A cfg`, plus `O(m n)`. -/
-- GAP(N18): the rank test `rcond * σ₀ < σᵢ` guards the division by `σᵢ`; the threshold should
-- be at least `machinePrec · max nI nJ · σ₀` (the NumPy default `rcond`).
def lstsqMinNorm (A : R^[I, J]) (b : R^[I]) (rcond : R) (cfg : Config R := {}) :
    Result R (R^[J]) :=
  Impl.LinearAlgebra.lstsqMinNorm A b rcond cfg

/-! ## Krylov subspaces: Arnoldi, Lanczos and Ritz values

The operator is a function `A : R^[I] → R^[I]` (matrix-free); at `ℝ` the theorems take a linear
map `A : ℝ^[I] →ₗ[ℝ] ℝ^[I]` applied as a function. -/

/-- The Arnoldi process with modified Gram–Schmidt (Saad, *Iterative Methods for Sparse Linear
Systems*, Alg. 6.2): `v₀ = b / ‖b‖`; for `j = 0, …, k - 1`: `w = A vⱼ`, then for `i = 0, …, j`
`hᵢⱼ = vᵢᵀ w` and `w ← w - hᵢⱼ vᵢ`, then `hⱼ₊₁ⱼ = ‖w‖`. **Breakdown test**: exact,
`hⱼ₊₁ⱼ = 0`, with no tolerance (there is no `cfg`); then `steps = j` and the process stops,
otherwise `vⱼ₊₁ = w / hⱼ₊₁ⱼ`. Without a breakdown `steps = k`. The layout of the result, also
at a breakdown, is that of `Arnoldi`; for `b = 0` the result is zero with `steps = 0`.
**No reorthogonalization**: one Gram–Schmidt pass per step (the recommendation for the review;
a second pass, "twice is enough", would be an option). `k` applications of `A`; memory
`O((k + 1) n)`, cost `O(k² n)` plus the applications. -/
-- GAP(N18): the breakdown test `hⱼ₊₁ⱼ = 0` should be `hⱼ₊₁ⱼ ≤ machinePrec · ‖A vⱼ‖`.
def arnoldi (A : R^[I] → R^[I]) (b : R^[I]) (k : ℕ) : Arnoldi R I k :=
  Impl.LinearAlgebra.arnoldi A b k

/-- The Lanczos three-term recurrence for a symmetric `A` (Saad, Alg. 6.15, Paige's ordering):
`v₀ = b / ‖b‖`, `v₋₁ = 0`, `β₋₁ = 0`; for `j = 0, …, k - 1`: `w = A vⱼ - βⱼ₋₁ vⱼ₋₁`,
`αⱼ = vⱼᵀ w`, `w ← w - αⱼ vⱼ`, `βⱼ = ‖w‖`. **Breakdown test**: exact, `βⱼ = 0`; then
`steps = j` and the process stops, otherwise `vⱼ₊₁ = w / βⱼ`. The layout is that of `Lanczos`
(as `Arnoldi`); for `b = 0` the result is zero with `steps = 0`. **No reorthogonalization** (the
recommendation for the review: at `Float` the basis loses orthogonality as Ritz values converge,
which later phases measure; full or selective reorthogonalization against the stored basis
would be an option of `lanczos` only). `A` is not checked to be symmetric. `k` applications of
`A`, cost `O(k n)` plus the applications, memory `O((k + 1) n)` for the basis. -/
-- GAP(N18): the breakdown test `βⱼ = 0` should be `βⱼ ≤ machinePrec · ‖A vⱼ‖`.
def lanczos (A : R^[I] → R^[I]) (b : R^[I]) (k : ℕ) : Lanczos R I k :=
  Impl.LinearAlgebra.lanczos A b k

/-- The storage-free Lanczos recurrence: the `α` and `β` of `lanczos A b k` (the same recurrence
and breakdown test) without the basis, keeping only `vⱼ₋₁`, `vⱼ` and `w`. Memory `O(n)` for the
recurrence and `O(k)` for the result, the form for eigenvalue estimates of large operators. -/
-- GAP(N18): the breakdown test `βⱼ = 0` should be `βⱼ ≤ machinePrec · ‖A vⱼ‖`.
def lanczosCoeffs (A : R^[I] → R^[I]) (b : R^[I]) (k : ℕ) : LanczosCoeffs R k :=
  Impl.LinearAlgebra.lanczosCoeffs A b k

/-- The vector `vⱼ` of `a`, row `j` of `a.basis` (zero for `j > a.steps`). -/
def Arnoldi.vec {k : ℕ} (a : Arnoldi R I k) (j : Fin (k + 1)) : R^[I] :=
  have : Inhabited R := ⟨0⟩
  a.basis.curry[j]

/-- The vector `vⱼ` of `l`, row `j` of `l.basis` (zero for `j > l.steps`). -/
def Lanczos.vec {k : ℕ} (l : Lanczos R I k) (j : Fin (k + 1)) : R^[I] :=
  have : Inhabited R := ⟨0⟩
  l.basis.curry[j]

/-- The size `m = min (a.steps + 1) k` of the Ritz block of `a`: `k` without a breakdown
(`Hₖ`), `steps + 1` after one (the invariant block). -/
def Arnoldi.ritzSize {k : ℕ} (a : Arnoldi R I k) : ℕ := min (a.steps + 1) k

/-- The Ritz block of `a`: the leading `m × m` block of `a.h`, `m = a.ritzSize`, entry
`(i, j)` is `a.h[i, j]`. It is square because `m ≤ k`; after a breakdown it is the matrix of `A`
on the invariant Krylov space. -/
def Arnoldi.ritzBlock {k : ℕ} (a : Arnoldi R I k) : R^[a.ritzSize, a.ritzSize] :=
  Impl.LinearAlgebra.Arnoldi.ritzBlock a

/-- The size `m = min (c.steps + 1) k` of the Ritz block of `c`, as for `Arnoldi.ritzSize`. -/
def LanczosCoeffs.ritzSize {k : ℕ} (c : LanczosCoeffs R k) : ℕ := min (c.steps + 1) k

/-- The Ritz block of `c`: the leading `m × m` block of the symmetric tridiagonal `Tₖ`,
`m = c.ritzSize`, with `α₀, …, α_{m-1}` on the diagonal and `β₀, …, β_{m-2}` on the sub- and
superdiagonal. -/
def LanczosCoeffs.ritzBlock {k : ℕ} (c : LanczosCoeffs R k) : R^[c.ritzSize, c.ritzSize] :=
  Impl.LinearAlgebra.LanczosCoeffs.ritzBlock c

/-- The Ritz values of `a`: the eigenvalues of `a.ritzBlock`, the leading `m × m` block of `a.h`
with `m = a.ritzSize`, computed by `schur` of that block with `cfg` and read by
`Schur.eigenvalues` as real and imaginary parts `(re, im)`, in its order (conjugate pairs
adjacent). The entries from `m` on are `0`. The status of the Schur iteration is not returned;
on `maxIter` the values are estimates, and the theorems below that need the exact values state
the status of `schur a.ritzBlock cfg` as a hypothesis. Cost `O(m³)`. -/
def Arnoldi.ritzValues {k : ℕ} (a : Arnoldi R I k) (cfg : Config R := {}) : R^[k] × R^[k] :=
  Impl.LinearAlgebra.Arnoldi.ritzValues a cfg

/-- The Ritz values of the coefficients `c`: the eigenvalues of `c.ritzBlock`, the leading
`m × m` block of the symmetric tridiagonal `Tₖ` with `m = c.ritzSize`, which are real; computed
by `schur` of that block with `cfg` (the symmetric tridiagonal QR algorithm, LAPACK `steqr`, is
the `O(m²)` alternative), sorted in ascending order in the entries `0, …, m - 1`; the entries
from `m` on are `0`. The status of the Schur iteration is not returned, as for
`Arnoldi.ritzValues`. Cost `O(m³)`. -/
def LanczosCoeffs.ritzValues {k : ℕ} (c : LanczosCoeffs R k) (cfg : Config R := {}) : R^[k] :=
  Impl.LinearAlgebra.LanczosCoeffs.ritzValues c cfg

/-- The Ritz values of `l`, those of its coefficients (`LanczosCoeffs.ritzValues`). -/
def Lanczos.ritzValues {k : ℕ} (l : Lanczos R I k) (cfg : Config R := {}) : R^[k] :=
  l.toLanczosCoeffs.ritzValues cfg

/-! ## Krylov solvers: conjugate gradients and GMRES

Matrix-free, in the API style of `ODE.solveFinalInPlace`: the operator and the preconditioner are
given in place, `A x y` returns `A x` written into the scratch buffer `y` and `M r z` returns
`M r` written into `z`; the solver owns these buffers, allocates all its buffers once, and
consumes `x0`, whose buffer becomes the iterate. The pure `cg` and `gmres` are defined from the
in-place ones, so their equality is definitional (`cgInPlace_eq`, `gmresInPlace_eq`).

**Stopping test** (both, as SciPy): `‖r‖ ≤ max (cfg.rtol * ‖b‖) cfg.atol`, for the residual
`r = b - A x` that the recurrence tracks (equal to the true residual at `ℝ`), checked for `x0`
before the first step and after every step. `cfg.maxIter = 0` selects `10 * n`. The result
(`Result`) has the recomputed `residualNorm = ‖b - A x‖`, the status, the number of steps in
`iterations`, and in `matvecs` the applications of `A`, the initial and final residuals
included; applications of `M` are not counted. Restarts, preconditioners and further solvers
(MINRES, BiCGSTAB) are review questions; the recommendation is CG and restarted GMRES only. -/

/-- Preconditioned conjugate gradients (Saad, Alg. 9.1) for a symmetric positive definite `A`,
in place, with a symmetric positive definite preconditioner `M ≈ A⁻¹` (default: none). With
`r₀ = b - A x₀`, `z₀ = M r₀`, `p₀ = z₀`, `ρ₀ = r₀ᵀ z₀`, one **iteration** is
`q = A p`, `δ = pᵀ q`, `α = ρ / δ`, `x ← x + α p`, `r ← r - α q`, then the stopping test, then
`z = M r`, `ρ' = rᵀ z`, `p ← z + (ρ' / ρ) p`. **Breakdown** (status `breakdown`, returning the
current `x`) when `ρ₀ ≤ 0`, `δ ≤ 0` or `ρ' ≤ 0`, i.e. `A` or `M` is not positive definite on the
current direction, or `r = 0` without passing a negative stopping threshold; it does not happen
for symmetric positive definite `A` and `M` before `r = 0`. Status
`converged` when the stopping test passes, `maxIter` after `cfg.maxIter` iterations.
`matvecs = iterations + 2`. Buffers: `x` (from `x0`), `r`, `z`, `p`, `q`; memory `O(n)`.
Cost per iteration: one `A`, one `M` and `O(n)`. -/
-- GAP(N18): the breakdown tests should be `δ ≤ machinePrec · ‖p‖ ‖q‖` and
-- `ρ ≤ machinePrec · ‖r‖ ‖z‖` (for `ρ₀` and `ρ'`).
def cgInPlace (A : R^[I] → R^[I] → R^[I]) (b x0 : R^[I]) (cfg : Config R := {})
    (M : R^[I] → R^[I] → R^[I] := fun r _ => r) : Result R (R^[I]) :=
  Impl.LinearAlgebra.cgInPlace A b x0 cfg M

/-- Conjugate gradients for a pure operator and preconditioner, defined from `cgInPlace` (which
then ignores its buffers). -/
def cg (A : R^[I] → R^[I]) (b x0 : R^[I]) (cfg : Config R := {})
    (M : R^[I] → R^[I] := fun r => r) : Result R (R^[I]) :=
  cgInPlace (fun x _ => A x) b x0 cfg (fun r _ => M r)

/-- Restarted GMRES(`restart`) (Saad, Alg. 6.9 and 9.5) with **right preconditioning**, in place:
it solves `A M u = b` and returns `x = x₀ + M V y`, so the stopping test is on the true
residual `b - A x` (the recommendation for the review; left preconditioning would test
`M (b - A x)`). A **cycle** starts from `r₀ = b - A x`, `β = ‖r₀‖`, `v₀ = r₀ / β`; its step `j`
(one **iteration**) is an Arnoldi step on `A M` with modified Gram–Schmidt (as `arnoldi`),
`w = A (M vⱼ)`, `hᵢⱼ`, `hⱼ₊₁ⱼ = ‖w‖`; the earlier Givens rotations (`givens`) are applied to
column `j` of `H̄`, a new one zeroes `hⱼ₊₁ⱼ` and updates `g = β e₀`, so that `|gⱼ₊₁|` is the
residual norm of the least squares solution over the cycle's Krylov space. Then the stopping
test with `‖r‖ = |gⱼ₊₁|`. A cycle ends when the test passes, after `restart` steps (`0` means no
restart), at `cfg.maxIter` iterations in total, or when `hⱼ₊₁ⱼ = 0`; then `y` solves the
triangular system by back substitution and `x ← x + M (V y)`. A step with `hⱼ₊₁ⱼ = 0` is a
**lucky breakdown**: if the rotated diagonal `rⱼⱼ ≠ 0` the residual is zero and the status is
`converged`; if `rⱼⱼ = 0` (`A M` singular on the Krylov space) the status is `breakdown` and `x`
is the minimizer over the previous steps (which minimizes over this Krylov space too). A cycle
with `β = 0` (possible only with a negative stopping threshold) takes no step and reports
`converged`, since `x` is exact. Otherwise `converged` when the test passes and `maxIter` after
`cfg.maxIter` iterations (counted over all cycles). `iterations` counts the Arnoldi steps, the
breakdown step included; `matvecs = iterations + cycles + 1`, where every started cycle computes
one residual. Buffers, allocated once: the basis of `restart + 1` vectors, `H̄` of size
`(restart + 1) × restart`, the rotations, `g`, `w`, `z = M vⱼ` and `x` (from `x0`); memory
`O(restart · n)`. -/
-- GAP(N18): the breakdown tests should be `hⱼ₊₁ⱼ ≤ machinePrec · ‖A (M vⱼ)‖` and
-- `|rⱼⱼ| ≤ machinePrec · ‖H̄‖`; the start test `β = 0` should be `β ≤ machinePrec · ‖b‖`.
def gmresInPlace (A : R^[I] → R^[I] → R^[I]) (b x0 : R^[I]) (cfg : Config R := {})
    (M : R^[I] → R^[I] → R^[I] := fun r _ => r) (restart : ℕ := 20) : Result R (R^[I]) :=
  Impl.LinearAlgebra.gmresInPlace A b x0 cfg M restart

/-- Restarted GMRES for a pure operator and preconditioner, defined from `gmresInPlace` (which
then ignores its buffers). -/
def gmres (A : R^[I] → R^[I]) (b x0 : R^[I]) (cfg : Config R := {})
    (M : R^[I] → R^[I] := fun r => r) (restart : ℕ := 20) : Result R (R^[I]) :=
  gmresInPlace (fun x _ => A x) b x0 cfg (fun r _ => M r) restart

/-! ## Specification

All statements are at `R := ℝ`, except `cgInPlace_eq` and `gmresInPlace_eq`, which hold at a
general `R`. Matrices go through `Tensor.matrixEquiv (K := ℝ)`, which reads a
`ℝ^[I, I]` as a `Matrix (Fin nI) (Fin nI) ℝ`, and through Mathlib's predicates. -/

/-! ### LU -/

/-- `LU.factor` computes a pivoted LU factorization: if `LU.factor A = some f`, then the row map
of `f` is a bijection, `L` is unit lower triangular, `U` is upper triangular with a nonzero
diagonal, and `L * U = P A`, i.e. `(L * U) i j = A (rowPerm f i) j`.
Proof: routine (`Spec.LinearAlgebra.LU.factor_spec`, once `LU.lower` and `LU.upper` are
implemented, since `matrixEquiv (LU.lower f)` is its `lower f`). -/
theorem LU.factor_spec (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
    Function.Bijective (LU.rowPerm f) ∧
      (Tensor.matrixEquiv (K := ℝ) (LU.lower f)).IsLowerTriangular ∧
      (∀ i, Tensor.matrixEquiv (K := ℝ) (LU.lower f) i i = 1) ∧
      (Tensor.matrixEquiv (K := ℝ) (LU.upper f)).IsUpperTriangular ∧
      (∀ i, Tensor.matrixEquiv (K := ℝ) (LU.upper f) i i ≠ 0) ∧
      Tensor.matrixEquiv (K := ℝ) (LU.lower f) * Tensor.matrixEquiv (K := ℝ) (LU.upper f) =
        Matrix.of fun i j => Tensor.matrixEquiv (K := ℝ) A (LU.rowPerm f i) j :=
  Spec.LinearAlgebra.LU.factor_spec A f h

/-- The LU correctness lemma: if `LU.factor A = some f`, then `LU.solve f b` solves `A x = b`.
Proof: routine (`Spec.LinearAlgebra.LU.mulVec_solve`). -/
theorem LU.mulVec_solve (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) (b : ℝ^[I]) :
    A *ᵥ LU.solve f b = b :=
  Spec.LinearAlgebra.LU.mulVec_solve A f h b

/-- Partial pivoting fails only for singular matrices: `LU.factor A` succeeds iff `A` is
invertible.
Proof: routine (`Spec.LinearAlgebra.LU.factor_isSome_iff`: `⇒` from
`Spec.LinearAlgebra.LU.factor_spec` and `Theory.LinearAlgebra.LU.det_eq_of_lu`, as
`det A = ±∏ U i i ≠ 0`; `⇐` by `Spec.LinearAlgebra.LU.factorLoop_isSome`: the pivot is a partial
pivot (`Spec.LinearAlgebra.LU.pivotRow_isPartialPivot`), and by
`Theory.LinearAlgebra.LU.exists_pivot_of_isUnit` the column of an invertible matrix has a nonzero
entry at or below the diagonal). -/
theorem LU.factor_isSome_iff (A : ℝ^[I, I]) :
    (LU.factor A).isSome ↔ IsUnit (Tensor.matrixEquiv (K := ℝ) A) :=
  Spec.LinearAlgebra.LU.factor_isSome_iff A

/-- The determinant of the factored matrix: if `LU.factor A = some f`, then `LU.det f` is the
determinant of `A`.
Proof: routine (`Spec.LinearAlgebra.LU.det_eq`: `LU.factor_spec` and `Matrix.det_mul`,
`Matrix.det_of_isUpperTriangular` in `Theory.LinearAlgebra.LU.det_eq_of_lu`, plus the sign of
`rowPerm f`). -/
theorem LU.det_eq (A : ℝ^[I, I]) (f : LU ℝ I) (h : LU.factor A = some f) :
    LU.det f = (Tensor.matrixEquiv (K := ℝ) A).det :=
  Spec.LinearAlgebra.LU.det_eq A f h

/-! ### Triangular systems -/

/-- `solveUpperTriangular` solves `U x = b` for an upper triangular `U` with a nonzero diagonal.
Proof: routine (`Spec.LinearAlgebra.solveUpperTriangular_spec`:
`Spec.LinearAlgebra.LU.solveUpper_spec` for the packed factor with `perm = id`, whose `upper`
is `U`). -/
theorem solveUpperTriangular_spec (U : ℝ^[I, I]) (b : ℝ^[I])
    (hU : (Tensor.matrixEquiv (K := ℝ) U).IsUpperTriangular)
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) U i i ≠ 0) :
    U *ᵥ solveUpperTriangular U b = b :=
  Spec.LinearAlgebra.solveUpperTriangular_spec U b hU hd

/-- `solveLowerTriangular` solves `L x = b` for a lower triangular `L` with a nonzero diagonal.
Proof: routine (`Spec.LinearAlgebra.solveLowerTriangular_spec`: induction on the row, as
`Spec.LinearAlgebra.LU.solveLower_spec`). -/
theorem solveLowerTriangular_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : (Tensor.matrixEquiv (K := ℝ) L).IsLowerTriangular)
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) L i i ≠ 0) :
    L *ᵥ solveLowerTriangular L b = b :=
  Spec.LinearAlgebra.solveLowerTriangular_spec L b hL hd

/-- With `unitDiagonal`, `solveLowerTriangular` solves `L x = b` for a unit lower triangular `L`
(ones on the diagonal), without reading the diagonal.
Proof: routine (`Spec.LinearAlgebra.solveLowerTriangular_unit_spec`: `solveLower_spec` for the
packed factor with `perm = id`, whose `lower` is `L`). -/
theorem solveLowerTriangular_unit_spec (L : ℝ^[I, I]) (b : ℝ^[I])
    (hL : (Tensor.matrixEquiv (K := ℝ) L).IsLowerTriangular)
    (hd : ∀ i, Tensor.matrixEquiv (K := ℝ) L i i = 1) :
    L *ᵥ solveLowerTriangular L b true = b :=
  Spec.LinearAlgebra.solveLowerTriangular_unit_spec L b hL hd

/-! ### Tridiagonal systems

`Spec.LinearAlgebra.Tridiagonal.triApply l d u x i` is row `i` of the tridiagonal product:
`l i • x (i - 1) + d i • x i + u i • x (i + 1)`, where the first term is dropped for `i = 0` and
the last for `i = n - 1`. `cycApply` is row `i` of the cyclic product, with `l i` at column
`(i - 1) mod m` and `u i` at column `(i + 1) mod m`. -/

/-- A result `some x` of `solveTridiagonal` solves the system, for values in `ℝ^[J]`: every row
of the product equals the right-hand side.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solve_spec`). -/
theorem solveTridiagonal_spec {n : ℕ} {J : Type} {nJ : ℕ} [IndexType J nJ]
    (lower diag upper : ℝ^[n]) (b x : (ℝ^[J])^[n])
    (h : solveTridiagonal lower diag upper b = some x) (i : Fin n) :
    Spec.LinearAlgebra.Tridiagonal.triApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solve_spec lower diag upper b x h i

/-- A result `some x` of `solveTridiagonal` solves the system, for values in `ℝ`.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solve_spec_real`). -/
theorem solveTridiagonal_spec_real {n : ℕ} (lower diag upper : ℝ^[n]) (b x : ℝ^[n])
    (h : solveTridiagonal lower diag upper b = some x) (i : Fin n) :
    Spec.LinearAlgebra.Tridiagonal.triApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solve_spec_real lower diag upper b x h i

/-- `solveTridiagonal` succeeds on strictly row diagonally dominant systems, for any value
space: if `|lower i|` (for `0 < i`) plus `|upper i|` (for `i + 1 < n`) is less than `|diag i|` in
every row, the result is `some`.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solve_isSome_of_dominant`). -/
theorem solveTridiagonal_isSome_of_dominant {n : ℕ} {Y : Type} {nY : ℕ}
    [HasDefaultFlatRepr Y (Vector ℝ)] [HasFlatRepr Y (Vector ℝ) nY] [ValueSpace Y ℝ]
    (lower diag upper : ℝ^[n]) (b : Y^[n])
    (hdom : ∀ i : Fin n, (if 0 < (i : ℕ) then |lower[i]| else 0) +
      (if (i : ℕ) + 1 < n then |upper[i]| else 0) < |diag[i]|) :
    (solveTridiagonal lower diag upper b).isSome :=
  Spec.LinearAlgebra.Tridiagonal.solve_isSome_of_dominant lower diag upper b hdom

/-- A result `some x` of `solveCyclicTridiagonal` solves the cyclic system, for values in
`ℝ^[J]`.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec`). -/
theorem solveCyclicTridiagonal_spec {m : ℕ} {J : Type} {nJ : ℕ} [IndexType J nJ]
    (lower diag upper : ℝ^[m]) (b x : (ℝ^[J])^[m]) (i : Fin m)
    (h : solveCyclicTridiagonal lower diag upper b = some x) :
    Spec.LinearAlgebra.Tridiagonal.cycApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec lower diag upper b x i h

/-- A result `some x` of `solveCyclicTridiagonal` solves the cyclic system, for values in `ℝ`.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec_real`). -/
theorem solveCyclicTridiagonal_spec_real {m : ℕ} (lower diag upper : ℝ^[m]) (b x : ℝ^[m])
    (i : Fin m) (h : solveCyclicTridiagonal lower diag upper b = some x) :
    Spec.LinearAlgebra.Tridiagonal.cycApply (lower[·]) (diag[·]) (upper[·]) (x[·]) i = b[i] :=
  Spec.LinearAlgebra.Tridiagonal.solveCyclic_spec_real lower diag upper b x i h

/-- `solveCyclicTridiagonal` succeeds on strictly row diagonally dominant cyclic systems
(`|lower i| + |upper i| < |diag i|` in every row), for any value space.
Proof: routine (`Spec.LinearAlgebra.Tridiagonal.solveCyclic_isSome_of_dominant`). -/
theorem solveCyclicTridiagonal_isSome_of_dominant {m : ℕ} {Y : Type} {nY : ℕ}
    [HasDefaultFlatRepr Y (Vector ℝ)] [HasFlatRepr Y (Vector ℝ) nY] [ValueSpace Y ℝ]
    (lower diag upper : ℝ^[m]) (b : Y^[m])
    (hdom : ∀ i : Fin m, |lower[i]| + |upper[i]| < |diag[i]|) :
    (solveCyclicTridiagonal lower diag upper b).isSome :=
  Spec.LinearAlgebra.Tridiagonal.solveCyclic_isSome_of_dominant lower diag upper b hdom

/-! ### Cholesky

`Cholesky.factor` reads only the lower triangle of `A`; the statements are for a symmetric `A`,
where this is the whole matrix. -/

/-- `Cholesky.factor` computes `A = L Lᵀ`: if `Cholesky.factor A = some c` for a symmetric `A`,
then `L` is lower triangular with a positive diagonal and `L * Lᵀ = A`.
Proof: routine (`Spec.LinearAlgebra.Cholesky.factor_spec`: the loop invariant
`Spec.LinearAlgebra.Cholesky.FactorInv` says that the finished rows satisfy
`Theory.LinearAlgebra.Cholesky.RowsInv`, `Lᵢⱼ = (Aᵢⱼ - ∑ₖ<ⱼ Lᵢₖ Lⱼₖ) / Lⱼⱼ` and
`Lᵢᵢ = √(Aᵢᵢ - ∑ₖ<ᵢ Lᵢₖ²)`, through `factorInv_step`, `row_fst` and `row_snd`; then
`Theory.LinearAlgebra.Cholesky.factor_of_rowsInv`). -/
theorem Cholesky.factor_spec (A : ℝ^[I, I]) (c : Cholesky ℝ I)
    (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) (h : Cholesky.factor A = some c) :
    (Tensor.matrixEquiv (K := ℝ) c.l).IsLowerTriangular ∧
      (∀ i, 0 < Tensor.matrixEquiv (K := ℝ) c.l i i) ∧
      Tensor.matrixEquiv (K := ℝ) c.l * Matrix.transpose (Tensor.matrixEquiv (K := ℝ) c.l) =
        Tensor.matrixEquiv (K := ℝ) A :=
  Spec.LinearAlgebra.Cholesky.factor_spec A c hA h

/-- For a symmetric `A`, `Cholesky.factor A` succeeds iff `A` is positive definite.
Proof: routine (`Spec.LinearAlgebra.Cholesky.factor_isSome_iff`: `⇒` from
`Spec.LinearAlgebra.Cholesky.factor_spec` and `Theory.LinearAlgebra.Cholesky.posDef_of_factor`;
`⇐` by `Spec.LinearAlgebra.Cholesky.factorLoop_isSome`, since every pivot of a positive definite
matrix is positive, `Theory.LinearAlgebra.Cholesky.pivot_pos_of_posDef`, through
`Spec.LinearAlgebra.Cholesky.row_pivot_pos`). -/
theorem Cholesky.factor_isSome_iff (A : ℝ^[I, I])
    (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) :
    (Cholesky.factor A).isSome ↔ (Tensor.matrixEquiv (K := ℝ) A).PosDef :=
  Spec.LinearAlgebra.Cholesky.factor_isSome_iff A hA

/-- The Cholesky solve: if `Cholesky.factor A = some c` for a symmetric `A`, then
`Cholesky.solve c b` solves `A x = b`.
Proof: routine (`Spec.LinearAlgebra.Cholesky.mulVec_solve`: `A = L Lᵀ` by
`Spec.LinearAlgebra.Cholesky.factor_spec`, then `Spec.LinearAlgebra.solveLowerTriangular_spec`
for `L y = b` and `Spec.LinearAlgebra.Cholesky.solveTransposed_spec` for `Lᵀ x = y`). -/
theorem Cholesky.mulVec_solve (A : ℝ^[I, I]) (c : Cholesky ℝ I)
    (hA : (Tensor.matrixEquiv (K := ℝ) A).IsSymm) (h : Cholesky.factor A = some c) (b : ℝ^[I]) :
    A *ᵥ Cholesky.solve c b = b :=
  Spec.LinearAlgebra.Cholesky.mulVec_solve A c hA h b

/-! ### QR and least squares

`QR.q f` is the thin `Q` and `QR.applyQT f` applies the implicit full `Qᵀ`: they are related
through the index map `Fin.castLE h : Fin nJ → Fin nI` (for `h : nJ ≤ nI`), which sends column `j`
of the thin `Q` to the entry `j` of a vector in `R^[I]`: the first `nJ` entries of `Qᵀ b`
(`applyQT`) are `(thin Q)ᵀ b`. -/

/-- The Householder reflector is symmetric.
Proof: routine (`Matrix.transpose_sub`, `Matrix.vecMulVec` is symmetric in `v v`). -/
theorem householderMatrix_transpose {n : ℕ} (v : Fin n → ℝ) :
    Matrix.transpose (householderMatrix v) = householderMatrix v :=
  Theory.LinearAlgebra.Householder.householderMatrix_transpose v

/-- The Householder reflector of a nonzero vector is orthogonal: `Hᵀ H = 1`.
Proof: routine (`H² = 1` from `(v vᵀ)² = (vᵀ v) v vᵀ`, and `Hᵀ = H`). -/
theorem householderMatrix_orthogonal {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    Matrix.transpose (householderMatrix v) * householderMatrix v = 1 :=
  Theory.LinearAlgebra.Householder.householderMatrix_orthogonal v hv

/-- `QR.factor` computes a QR factorization: for `nJ ≤ nI`, the thin `Q` and `R` of
`QR.factor A` satisfy `Q * R = A`, `Qᵀ * Q = 1`, and `R` is upper triangular.
Proof: routine (`Spec.LinearAlgebra.QR.factor_spec`: the Impl column loop is the recurrence
`Theory.LinearAlgebra.QR.qrLoop`, whose invariant gives `A = Q R` with `Q = H₀ ⋯ Hₖ₋₁`
orthogonal, `Theory.LinearAlgebra.QR.inv_final_thin`). -/
theorem QR.factor_spec (A : ℝ^[I, J]) (h : nJ ≤ nI) :
    Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A)) *
        Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A)) = Tensor.matrixEquiv (K := ℝ) A ∧
      Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A))) *
        Tensor.matrixEquiv (K := ℝ) (QR.q (QR.factor A)) = 1 ∧
      (Tensor.matrixEquiv (K := ℝ) (QR.r (QR.factor A))).IsUpperTriangular :=
  Spec.LinearAlgebra.QR.factor_spec A h

/-- The implicit `Q` of a factorization computed by `QR.factor` is orthogonal: `QR.applyQ` and
`QR.applyQT` are inverse to each other. This is about `QR.factor A`, not about an arbitrary
`f : QR ℝ I J`: a hand-built `tau` other than `0` or `2 / vⱼᵀ vⱼ` makes `Hⱼ` non-orthogonal.
Proof: routine (`Spec.LinearAlgebra.QR.applyQ_applyQT`: the reflectors are applied in opposite
orders, and each is an involution by `householderMatrix_orthogonal`; a `τ = 0` reflector is the
identity). -/
theorem QR.applyQ_applyQT (A : ℝ^[I, J]) (b : ℝ^[I]) :
    QR.applyQ (QR.factor A) (QR.applyQT (QR.factor A) b) = b ∧
      QR.applyQT (QR.factor A) (QR.applyQ (QR.factor A) b) = b :=
  Spec.LinearAlgebra.QR.applyQ_applyQT A b

/-- The implicit `Q` of `QR.factor A` preserves the Euclidean norm (as for
`QR.applyQ_applyQT`, not for an arbitrary `f : QR ℝ I J`).
Proof: routine (`Spec.LinearAlgebra.QR.applyQT_norm`: each reflector `Hⱼ = householderMatrix vⱼ`
or `1` is orthogonal by `householderMatrix_orthogonal`). -/
theorem QR.applyQT_norm (A : ℝ^[I, J]) (b : ℝ^[I]) :
    ‖QR.applyQT (QR.factor A) b‖ = ‖b‖ :=
  Spec.LinearAlgebra.QR.applyQT_norm A b

/-- The link between the implicit and the formed `Q`: for `nJ ≤ nI`, the first `nJ` entries of
`QR.applyQT f b` (through `Fin.castLE h`) are `(thin Q)ᵀ b`. This holds for every `f : QR ℝ I J`,
whatever `tau` is, since each `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ` is symmetric.
Proof: routine (`Spec.LinearAlgebra.QR.applyQT_eq_q`: `QR.q f` is `Q` applied to the first `nJ`
unit vectors, so `(thin Q)ᵀ b` has entries `eⱼᵀ Qᵀ b`). -/
theorem QR.applyQT_eq_q (f : QR ℝ I J) (h : nJ ≤ nI) (b : ℝ^[I]) (j : Fin nJ) :
    Tensor.finvecEquiv (K := ℝ) (QR.applyQT f b) (Fin.castLE h j) =
      Matrix.mulVec (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (QR.q f)))
        (Tensor.finvecEquiv (K := ℝ) b) j :=
  Spec.LinearAlgebra.QR.applyQT_eq_q f h b j

/-- `givens a b = (c, s)` is a rotation that maps `(a, b)` to `(r, 0)`: `c² + s² = 1`,
`c a + s b = √(a² + b²)` and `-s a + c b = 0`.
Proof: routine (`Spec.LinearAlgebra.givens_spec`: cases `a = b = 0` and otherwise `c = a / r`,
`s = b / r`). -/
theorem givens_spec (a b : ℝ) :
    (givens a b).1 ^ 2 + (givens a b).2 ^ 2 = 1 ∧
      (givens a b).1 * a + (givens a b).2 * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -(givens a b).2 * a + (givens a b).1 * b = 0 :=
  Spec.LinearAlgebra.givens_spec a b

/-- The result of `lstsq` is a least squares solution: it minimizes `‖A x - b‖`.
Proof: routine (`Spec.LinearAlgebra.QR.lstsq_isMin`: `R x = (Qᵀ b)₁` gives the normal equations,
which minimize the residual). -/
theorem lstsq_isMin (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : lstsq A b = some x)
    (y : ℝ^[J]) : ‖A *ᵥ x - b‖ ≤ ‖A *ᵥ y - b‖ :=
  Spec.LinearAlgebra.QR.lstsq_isMin A b x h y

/-- `lstsq` succeeds iff `A` has full column rank, i.e. `x ↦ A x` is injective (this needs
`nJ ≤ nI`, and `lstsq` returns `none` for a wide matrix).
Proof: routine (`Spec.LinearAlgebra.QR.lstsq_isSome_iff`: `R` has a nonzero diagonal iff
`A = Q R` is injective; for `nJ > nI` a nontrivial kernel). -/
theorem lstsq_isSome_iff (A : ℝ^[I, J]) (b : ℝ^[I]) :
    (lstsq A b).isSome ↔ Function.Injective (Tensor.matrixEquiv (K := ℝ) A).mulVec :=
  Spec.LinearAlgebra.QR.lstsq_isSome_iff A b

/-- With full column rank (which `lstsq A b = some x` implies, by `lstsq_isSome_iff`), the least
squares solution is the unique minimizer.
Proof: routine (`Spec.LinearAlgebra.QR.lstsq_unique`: `‖A y - b‖² = ‖A x - b‖² + ‖A (y - x)‖²`
since `A x - b` is orthogonal to the range of `A`, and `A` is injective). -/
theorem lstsq_unique (A : ℝ^[I, J]) (b : ℝ^[I]) (x : ℝ^[J]) (h : lstsq A b = some x)
    (y : ℝ^[J]) (hy : ‖A *ᵥ y - b‖ ≤ ‖A *ᵥ x - b‖) : y = x :=
  Spec.LinearAlgebra.QR.lstsq_unique A b x h y hy

/-! ### Schur's theorem, Hessenberg reduction and the real Schur form

Schur's theorem is pure mathematics on Mathlib matrices. Mathlib has the spectral theorem for
Hermitian matrices (`Matrix.IsHermitian.spectral_theorem`, `Analysis/Matrix/Spectrum.lean`) and,
for endomorphisms over an algebraically closed field, the existence of eigenvalues and the
spanning generalized eigenspaces (`Module.End.exists_eigenvalue`,
`Module.End.iSup_maxGenEigenspace_eq_top`, `LinearAlgebra/Eigenspace/Triangularizable.lean`), but
no unitary triangularization of a matrix: the proofs below build on those.

The computed form is exact only without inexact deflation: `schur_spec` bounds the deflated part
`Qᵀ A Q - T` in the Frobenius norm for every status, and `schur_spec_exact` gives `A = Q T Qᵀ`
for `cfg.tol ≤ 0`. -/

/-- Schur's theorem: every complex square matrix is unitarily similar to an upper triangular
matrix, `A = U T Uᴴ`.
Proof: hard (not in Mathlib for matrices: induction on `n`, with a unit eigenvector from
`Module.End.exists_eigenvalue` extended to an orthonormal basis
(`Orthonormal.exists_orthonormalBasis_extension`) and the theorem for the compression to its
orthogonal complement; the reindexing between `Fin (n + 1)` and `Fin 1 ⊕ Fin n` is the work). -/
theorem schur_theorem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ T : Matrix (Fin n) (Fin n) ℂ,
      T.IsUpperTriangular ∧ A = U * T * star U :=
  Theory.LinearAlgebra.Schur.schur_theorem A

/-- Schur's theorem, real form: every real square matrix is orthogonally similar to a
quasi-upper-triangular matrix, `A = Q T Qᵀ` (`IsQuasiUpperTriangular`, `Theory/Schur.lean`).
Proof: hard (induction on `n` as `schur_theorem`, splitting off a real invariant subspace of
dimension `1` (a real eigenvalue and eigenvector) or `2` (for a nonreal eigenvalue with
eigenvector `u + i v`, the span of `u` and `v`), so that the diagonal blocks are `1 × 1` or
`2 × 2`; it does not follow from `schur_theorem` directly, since `U` is complex). -/
theorem schur_theorem_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ T : Matrix (Fin n) (Fin n) ℝ,
      IsQuasiUpperTriangular T ∧ A = Q * T * Matrix.transpose Q :=
  Theory.LinearAlgebra.Schur.schur_theorem_real A

/-- `hessenberg` is an exact orthogonal similarity: `Q` is orthogonal, `H` is upper Hessenberg
and `A = Q H Qᵀ` (a finite number of exact reflections at `ℝ`).
Proof: routine (`Spec.LinearAlgebra.hessenberg_spec`: the Impl column loop is the recurrence
`Theory.LinearAlgebra.Hessenberg.hessLoop`, whose invariant gives `A = Q H Qᵀ` with `Q = P₀ ⋯ Pₙ₋₃`
orthogonal (each `Pⱼ` symmetric, `Pⱼ Pⱼ = 1`, `houseTau_orth`) and the zeros of the finished
columns kept, since `Pⱼ` fixes `e_c` for `c ≤ j` and acts on rows `> j` only; `hessLoop_final`). -/
theorem hessenberg_spec (A : ℝ^[I, I]) :
    Tensor.matrixEquiv (K := ℝ) (hessenberg A).q ∈ Matrix.orthogonalGroup (Fin nI) ℝ ∧
      IsUpperHessenberg (Tensor.matrixEquiv (K := ℝ) (hessenberg A).h) ∧
      Tensor.matrixEquiv (K := ℝ) A =
        Tensor.matrixEquiv (K := ℝ) (hessenberg A).q *
          Tensor.matrixEquiv (K := ℝ) (hessenberg A).h *
          Matrix.transpose (Tensor.matrixEquiv (K := ℝ) (hessenberg A).q) :=
  Spec.LinearAlgebra.hessenberg_spec A

/-- What `schur` computes, for every status: `Q` is orthogonal, `T` is upper Hessenberg, and the
deflated part `E = Qᵀ A Q - T` is small in the Frobenius norm,
`‖E‖_F² ≤ 2 n² tol² ‖A‖_F²`, so `T` is exactly the Schur form of the nearby matrix
`A - Q E Qᵀ`. On `converged`, `T` is quasi-upper-triangular. `E` is not supported on the
deflated subdiagonal entries: the later steps act on the blocks on both sides of a deflated
entry and spread it over the block below the diagonal; only its Frobenius norm is kept.
Proof: routine (`Spec.LinearAlgebra.schur_spec`: the Impl iteration is the Theory recurrence
`Theory.LinearAlgebra.Schur.schurT`, whose invariants give: every step is an orthogonal similarity,
which keeps `‖·‖_F`; a deflation of an entry `ε` adds `ε` to `E` and removes it from `T`, so
`‖T‖_F² + ∑ ε² = ‖A‖_F²`, and the deflation test gives
`|ε| ≤ tol (|tᵢᵢ| + |tᵢ₊₁ᵢ₊₁|) ≤ √2 tol ‖A‖_F`; a subdiagonal position deflates a nonzero entry at
most once, so `‖E‖_F ≤ ∑ |ε| ≤ (n - 1) √2 tol ‖A‖_F`. On `converged` every block is finished
and the `2 × 2` blocks are separated by zero subdiagonal entries). -/
theorem schur_spec (A : ℝ^[I, I]) (cfg : Config ℝ) (s : Schur ℝ I) (hs : schur A cfg = s) :
    Tensor.matrixEquiv (K := ℝ) s.q ∈ Matrix.orthogonalGroup (Fin nI) ℝ ∧
      IsUpperHessenberg (Tensor.matrixEquiv (K := ℝ) s.t) ∧
      (∑ i, ∑ j, (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.q) *
            Tensor.matrixEquiv (K := ℝ) A * Tensor.matrixEquiv (K := ℝ) s.q -
          Tensor.matrixEquiv (K := ℝ) s.t) i j ^ 2 ≤
        2 * (nI : ℝ) ^ 2 * cfg.tol ^ 2 * ∑ i, ∑ j, Tensor.matrixEquiv (K := ℝ) A i j ^ 2) ∧
      (s.status = .converged → IsQuasiUpperTriangular (Tensor.matrixEquiv (K := ℝ) s.t)) :=
  Spec.LinearAlgebra.schur_spec A cfg s hs

/-- Without inexact deflation (`cfg.tol ≤ 0`, e.g. the default `0`), `schur` is an exact
orthogonal similarity for every status: `A = Q T Qᵀ`. With `cfg.tol > 0` this is false in
general (a deflated entry is set to zero), see `schur_spec`.
Proof: routine (`Spec.LinearAlgebra.schur_spec_exact`: with `cfg.tol ≤ 0` only exact zeros
deflate, so `E = 0` in the invariant of `schur_spec`; then `Q` orthogonal gives `A = Q T Qᵀ`). -/
theorem schur_spec_exact (A : ℝ^[I, I]) (cfg : Config ℝ) (s : Schur ℝ I) (hs : schur A cfg = s)
    (htol : cfg.tol ≤ 0) :
    Tensor.matrixEquiv (K := ℝ) A =
      Tensor.matrixEquiv (K := ℝ) s.q * Tensor.matrixEquiv (K := ℝ) s.t *
        Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.q) :=
  Spec.LinearAlgebra.schur_spec_exact A cfg s hs htol

/-- The eigenvalues read by `Schur.eigenvalues` are those of `A` with multiplicity: with
`cfg.tol ≤ 0` and `converged`, the characteristic polynomial of `A`, mapped to `ℂ`, is
`∏ᵢ (X - (re i + im i * I))` for `(re, im) = s.eigenvalues`. With `cfg.tol > 0` they are the
eigenvalues of the nearby matrix of `schur_spec` instead.
Proof: routine (`Spec.LinearAlgebra.schur_eigenvalues`: `A = Q T Qᵀ` by `schur_spec_exact` with
`Q` orthogonal, so `A` and `T` have the same characteristic polynomial; `T` is block triangular, so
it is the product over the diagonal blocks by `Matrix.BlockTriangular.charpoly`; a `2 × 2` block
`[[a, b], [c, d]]` has `X² - (a + d) X + (a d - b c) = (X - λ) (X - λ̄)` over `ℂ` with `λ` read as
in `Schur.eigenvalues`, `Theory.LinearAlgebra.Schur.charpoly_map_eq_prod_blockEigs`). -/
theorem schur_eigenvalues (A : ℝ^[I, I]) (cfg : Config ℝ) (s : Schur ℝ I) (hs : schur A cfg = s)
    (htol : cfg.tol ≤ 0) (hc : s.status = .converged) :
    (Tensor.matrixEquiv (K := ℝ) A).charpoly.map (algebraMap ℝ ℂ) =
      ∏ i, (Polynomial.X - Polynomial.C (⟨Tensor.finvecEquiv (K := ℝ) s.eigenvalues.1 i,
        Tensor.finvecEquiv (K := ℝ) s.eigenvalues.2 i⟩ : ℂ)) :=
  Spec.LinearAlgebra.schur_eigenvalues A cfg s hs htol hc

/-! ### Singular value decomposition, Eckart–Young and minimum-norm least squares

`IsSVD A U σ V` (`Theory/SVD.lean`) is a thin SVD `A = U diag σ Vᵀ` in which only the columns of
`U` with `σᵢ > 0` are constrained (orthonormal), so that it covers rank-deficient and wide `A`.
One-sided Jacobi keeps `A = U Σ Vᵀ` exactly at `ℝ` for every status and every `cfg.tol`; what
the tolerance relaxes is the orthogonality of `U`, so the exact `IsSVD` and everything that
follows from it (singular values, Eckart–Young, the minimum-norm solution) is claimed only for
`cfg.tol ≤ 0` (e.g. the default `0`) and `converged`. -/

/-- What `svd` computes. For every status: `V` is orthogonal, `A = U Σ Vᵀ`, `σ` is nonnegative
and nonincreasing, a column of `U` with `σⱼ = 0` is zero and one with `σⱼ > 0` is a unit vector.
On `converged`, the columns are orthogonal up to the stopping test, `|uᵢᵀ uⱼ| ≤ cfg.tol` for
`i ≠ j`. On `converged` with `cfg.tol ≤ 0`, it is an exact `IsSVD`: for a rank-deficient `A` of
rank `r`, `σᵢ > 0` exactly for `i < r`, the first `r` columns of `U` are orthonormal and the
others are zero (so `Uᵀ U ≠ 1` unless `r = nJ`). No shape assumption is needed (see `SVD`).
Proof: routine (`Spec.LinearAlgebra.svd_spec`: the Impl is the Theory recurrence `svdT`
(`Spec.LinearAlgebra.matrixEquiv_svd`); loop invariant of the sweeps: `W = A V` and `V`
orthogonal, since every rotation is orthogonal and applied to both; the final permutation keeps
it; `σⱼ uⱼ = wⱼ` in both cases of `uⱼ`; on `converged` every pair passes the stopping test at the
final `W`, and `uᵢᵀ uⱼ = wᵢᵀ wⱼ / (σᵢ σⱼ)`, `Theory.LinearAlgebra.SVD.svdT_spec`). -/
theorem svd_spec (A : ℝ^[I, J]) (cfg : Config ℝ) (s : SVD ℝ I J) (hs : svd A cfg = s) :
    Tensor.matrixEquiv (K := ℝ) s.v ∈ Matrix.orthogonalGroup (Fin nJ) ℝ ∧
      Tensor.matrixEquiv (K := ℝ) A =
        Tensor.matrixEquiv (K := ℝ) s.u * Matrix.diagonal (Tensor.finvecEquiv (K := ℝ) s.sigma) *
          Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.v) ∧
      (∀ j, 0 ≤ Tensor.finvecEquiv (K := ℝ) s.sigma j) ∧
      Antitone (Tensor.finvecEquiv (K := ℝ) s.sigma) ∧
      (∀ j, Tensor.finvecEquiv (K := ℝ) s.sigma j = 0 →
        ∀ i, Tensor.matrixEquiv (K := ℝ) s.u i j = 0) ∧
      (∀ j, 0 < Tensor.finvecEquiv (K := ℝ) s.sigma j →
        (Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.u) * Tensor.matrixEquiv (K := ℝ) s.u)
          j j = 1) ∧
      (s.status = .converged → ∀ i j, i ≠ j →
        |(Matrix.transpose (Tensor.matrixEquiv (K := ℝ) s.u) * Tensor.matrixEquiv (K := ℝ) s.u)
          i j| ≤ max cfg.tol 0) ∧
      (s.status = .converged → cfg.tol ≤ 0 →
        IsSVD (Tensor.matrixEquiv (K := ℝ) A) (Tensor.matrixEquiv (K := ℝ) s.u)
          (Tensor.finvecEquiv (K := ℝ) s.sigma) (Tensor.matrixEquiv (K := ℝ) s.v)) :=
  Spec.LinearAlgebra.svd_spec A cfg s hs

/-- The diagonal of an `IsSVD` is unique: it is the sequence of singular values of `A` as a
linear map between Euclidean spaces (Mathlib's `LinearMap.singularValues`, the square roots of
the eigenvalues of `Aᵀ A` in nonincreasing order).
Proof: routine (`Theory.LinearAlgebra.SVD.sigma_eq_singularValues`: `Aᵀ A = V diag (σ²) Vᵀ` by
`IsSVD.orthonormal`, since the columns of `U` with `σᵢ = 0` are multiplied by `0`; so `σᵢ²` are the
eigenvalues of `Aᵀ A` with multiplicity, sorted as in `LinearMap.sq_singularValues_fin`). -/
theorem IsSVD.sigma_eq_singularValues {m n : ℕ} {A U : Matrix (Fin m) (Fin n) ℝ}
    {σ : Fin n → ℝ} {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (i : Fin n) :
    σ i = (Matrix.toEuclideanLin A).singularValues i :=
  Theory.LinearAlgebra.SVD.sigma_eq_singularValues h i

/-- The singular values computed by `svd` on `converged` with `cfg.tol ≤ 0` are those of `A`.
Proof: routine (`Spec.LinearAlgebra.svd_sigma_eq_singularValues`: `svd_spec` and
`IsSVD.sigma_eq_singularValues`). -/
theorem svd_sigma_eq_singularValues (A : ℝ^[I, J]) (cfg : Config ℝ) (s : SVD ℝ I J)
    (hs : svd A cfg = s) (hc : s.status = .converged) (htol : cfg.tol ≤ 0) (i : Fin nJ) :
    Tensor.finvecEquiv (K := ℝ) s.sigma i =
      (Matrix.toEuclideanLin (Tensor.matrixEquiv (K := ℝ) A)).singularValues i :=
  Spec.LinearAlgebra.svd_sigma_eq_singularValues A cfg s hs hc htol i

open scoped Matrix.Norms.L2Operator in
/-- **Eckart–Young** (Eckart–Young–Mirsky), in the **spectral norm** `‖·‖₂` (Mathlib's
`Matrix.l2OpNorm` through the scoped instances of `Matrix.Norms.L2Operator`): for an SVD
`A = U diag σ Vᵀ`, the truncation `svdTruncate U σ V k` is a best approximation of `A` among the
matrices of rank at most `k`. Pure mathematics on Mathlib matrices.
Proof: routine (`Theory.LinearAlgebra.SVD.eckart_young`: `‖A - Aₖ‖₂ ≤ σₖ` (or `0` for
`k ≥ n`), since `A - Aₖ = ∑_{i ≥ k} σᵢ uᵢ vᵢᵀ` with orthonormal `uᵢ`, `vᵢ` for `σᵢ > 0`; for
`rank B ≤ k`, `B` restricted to the span of `v₀, …, vₖ` has a nonzero kernel vector `x`, by
`LinearMap.finrank_range_add_finrank_ker`, and `‖(A - B) x‖ = ‖A x‖ ≥ σₖ ‖x‖`). -/
theorem eckart_young {m n : ℕ} {A U : Matrix (Fin m) (Fin n) ℝ} {σ : Fin n → ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (h : IsSVD A U σ V) (k : ℕ) (B : Matrix (Fin m) (Fin n) ℝ)
    (hB : B.rank ≤ k) : ‖A - svdTruncate U σ V k‖ ≤ ‖A - B‖ :=
  Theory.LinearAlgebra.SVD.eckart_young h k B hB

/-- `SVD.truncate s k` is `svdTruncate` of the factors of `s`, so it has rank at most `k`; this
holds for every `s : SVD ℝ I J`.
Proof: routine (`matrixEquiv_truncate`: the flat loops of `Impl` are the entrywise
`∑_{l < k} σₗ uᵢₗ vⱼₗ`, `Theory.LinearAlgebra.SVD.svdTruncate_apply`; the rank by
`Theory.LinearAlgebra.SVD.rank_svdTruncate_le`, from `Matrix.rank_mul_le_left`, `_right` and a
diagonal with at most `k` nonzero entries). -/
theorem SVD.truncate_spec (s : SVD ℝ I J) (k : ℕ) :
    Tensor.matrixEquiv (K := ℝ) (SVD.truncate s k) =
        svdTruncate (Tensor.matrixEquiv (K := ℝ) s.u) (Tensor.finvecEquiv (K := ℝ) s.sigma)
          (Tensor.matrixEquiv (K := ℝ) s.v) k ∧
      (Tensor.matrixEquiv (K := ℝ) (SVD.truncate s k)).rank ≤ k :=
  Spec.LinearAlgebra.SVD.truncate_spec s k

open scoped Matrix.Norms.L2Operator in
/-- Eckart–Young for `svd`: on `converged` with `cfg.tol ≤ 0`, `SVD.truncate s k` is a best
approximation of `A` of rank at most `k` in the spectral norm (as `eckart_young`).
Proof: routine (`Spec.LinearAlgebra.SVD.truncate_isMin`: `svd_spec`, `SVD.truncate_spec` and
`eckart_young`). -/
theorem SVD.truncate_isMin (A : ℝ^[I, J]) (cfg : Config ℝ) (s : SVD ℝ I J) (hs : svd A cfg = s)
    (hc : s.status = .converged) (htol : cfg.tol ≤ 0) (k : ℕ)
    (B : Matrix (Fin nI) (Fin nJ) ℝ) (hB : B.rank ≤ k) :
    ‖Tensor.matrixEquiv (K := ℝ) A - Tensor.matrixEquiv (K := ℝ) (SVD.truncate s k)‖ ≤
      ‖Tensor.matrixEquiv (K := ℝ) A - B‖ :=
  Spec.LinearAlgebra.SVD.truncate_isMin A cfg s hs hc htol k B hB

/-- `lstsqMinNorm` with `rcond ≤ 0`, `cfg.tol ≤ 0` and a converged SVD returns the minimum-norm
least squares solution: `x` minimizes `‖A x - b‖`, and every other minimizer has a norm at
least `‖x‖`. Any shape and any rank. With `rcond > 0` it is the minimum-norm solution for the
truncated matrix instead, and with `cfg.tol > 0` only approximately.
Proof: routine (`Spec.LinearAlgebra.lstsqMinNorm_spec`: `x = V Σ⁺ Uᵀ b` is `pinvSolve` of the
`IsSVD` given by `svd_spec`; then `Aᵀ (A x - b) = 0`, the normal equations, so `x` is a
minimizer, and `x` lies in the span of the `vᵢ` with `σᵢ > 0`, the row space of `A`, so it is the
minimizer of least norm: `Theory.LinearAlgebra.SVD.IsSVD.pinvSolve_isMinNorm`). -/
theorem lstsqMinNorm_spec (A : ℝ^[I, J]) (b : ℝ^[I]) (rcond : ℝ) (cfg : Config ℝ)
    (r : Result ℝ (ℝ^[J])) (hr : lstsqMinNorm A b rcond cfg = r) (hc : r.status = .converged)
    (hrcond : rcond ≤ 0) (htol : cfg.tol ≤ 0) :
    (∀ y : ℝ^[J], ‖A *ᵥ r.x - b‖ ≤ ‖A *ᵥ y - b‖) ∧
      ∀ y : ℝ^[J], ‖A *ᵥ y - b‖ ≤ ‖A *ᵥ r.x - b‖ → ‖r.x‖ ≤ ‖y‖ :=
  Spec.LinearAlgebra.lstsqMinNorm_spec A b rcond cfg r hr hc hrcond htol

/-! ### Krylov subspaces: Arnoldi and Lanczos

Exact arithmetic at `ℝ` only: the loss of orthogonality at `Float` is measured in tests, never
stated. `krylov A b j` (`Theory/Krylov.lean`) is `span {b, A b, …, Aʲ⁻¹ b}`. The indexing at a
breakdown is that of `Arnoldi`: `v₀, …, v_steps` exist in both cases, and `steps < k` means that
step `steps` broke down, `h[steps + 1, steps] = 0`. The characteristic polynomial of `A` is
taken in the coordinates of `ℝ^[I]` (`LinearEquiv.conj` by `Tensor.finvecEquiv`), since `ℝ^[I]`
has no `Module.Finite` instance. -/

/-- The Arnoldi vectors `v₀, …, v_steps` are orthonormal (for `b ≠ 0`), `steps ≤ k`, and the
rows after `steps` are zero.
Proof: routine (`Spec.LinearAlgebra.arnoldi_orthonormal`: `arnoldi` at `ℝ` is the Theory mirror
`arnoldiT`, and `Theory.LinearAlgebra.Krylov.arnoldiT_orthonormal` by the loop invariant
`ArnoldiInv`: `w` is orthogonal to `v₀, …, vⱼ` after the modified Gram–Schmidt pass, which for
orthonormal `vᵢ` subtracts the projections `(vᵢᵀ A vⱼ) vᵢ` (`mgsT_eq`); `vⱼ₊₁ = w / ‖w‖` with
`‖w‖ > 0`). -/
theorem arnoldi_orthonormal (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ I k) (ha : arnoldi A b k = a) :
    a.steps ≤ k ∧
      Orthonormal ℝ (fun j : {j : Fin (k + 1) // (j : ℕ) ≤ a.steps} => a.vec j) ∧
      ∀ j : Fin (k + 1), a.steps < (j : ℕ) → a.vec j = 0 :=
  Spec.LinearAlgebra.arnoldi_orthonormal A b hb k a ha

/-- The Arnoldi vectors span the Krylov spaces: `span {v₀, …, vⱼ} = K_{j+1}(A, b)` for
`j ≤ steps`.
Proof: routine (`Spec.LinearAlgebra.arnoldi_span`, from `Theory.LinearAlgebra.Krylov.arnoldiT_span`:
induction on `j`, `vⱼ₊₁ ∈ span {A vⱼ, v₀, …, vⱼ}` and, as `hⱼ₊₁ⱼ ≠ 0`,
`A vⱼ ∈ span {v₀, …, vⱼ₊₁}`; `A Kⱼ₊₁ ⊆ Kⱼ₊₂`). -/
theorem arnoldi_span (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (k : ℕ) (a : Arnoldi ℝ I k)
    (ha : arnoldi A b k = a) (j : Fin (k + 1)) (hj : (j : ℕ) ≤ a.steps) :
    Submodule.span ℝ (a.vec '' Set.Iic j) = krylov A b ((j : ℕ) + 1) :=
  Spec.LinearAlgebra.arnoldi_span A b k a ha j hj

/-- The Arnoldi relation `A Vₖ = Vₖ₊₁ H̄ₖ`, column by column: `A vⱼ = ∑ᵢ hᵢⱼ vᵢ` for every
`j < k`, with `H̄ₖ` upper Hessenberg (`hᵢⱼ = 0` for `i > j + 1`) and a positive subdiagonal
before the breakdown. After a breakdown the relation still holds: at `j = steps` because
`h[steps + 1, steps] = 0`, and for `j > steps` because `vⱼ = 0` and column `j` is zero.
Proof: routine (`Spec.LinearAlgebra.arnoldi_relation`, from
`Theory.LinearAlgebra.Krylov.arnoldiT_relation`: the Gram–Schmidt step gives
`‖w‖ vⱼ₊₁ = A vⱼ - ∑ᵢ≤ⱼ hᵢⱼ vᵢ`; `A 0 = 0`). -/
theorem arnoldi_relation (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (k : ℕ) (a : Arnoldi ℝ I k)
    (ha : arnoldi A b k = a) :
    (∀ j : Fin k, A (a.vec j.castSucc) =
        ∑ i : Fin (k + 1), Tensor.matrixEquiv (K := ℝ) a.h i j • a.vec i) ∧
      (∀ (i : Fin (k + 1)) (j : Fin k), (j : ℕ) + 1 < i → Tensor.matrixEquiv (K := ℝ) a.h i j = 0) ∧
      ∀ j : Fin k, (j : ℕ) < a.steps → 0 < Tensor.matrixEquiv (K := ℝ) a.h j.succ j :=
  Spec.LinearAlgebra.arnoldi_relation A b k a ha

/-- A breakdown (`steps < k`, for `b ≠ 0`) means an invariant subspace, and the Ritz values of
the invariant block are exact: `h[steps + 1, steps] = 0`, the Krylov space `K_{steps+1}(A, b)`
is `A`-invariant, and the characteristic polynomial of the leading
`(steps + 1) × (steps + 1)` block of `H̄ₖ` divides that of `A`, so its eigenvalues (the Ritz
values of `Arnoldi.ritzValues`) are eigenvalues of `A` with multiplicity.
Proof: routine (`Spec.LinearAlgebra.arnoldi_breakdown`: the entry by
`Theory.LinearAlgebra.Krylov.arnoldiT_h_breakdown`, invariance from the relation and the span
(`arnoldiT_invariant`); the block is the matrix of `A` restricted to `K_{steps+1}` in the
orthonormal basis `v₀, …, v_steps`, and in a basis that extends it the matrix of `A` is block upper
triangular, so `Matrix.charpoly_fromBlocks_zero₂₁` and `LinearMap.charpoly_toMatrix` give the
divisibility (`charpoly_dvd_of_invariant`)). -/
theorem arnoldi_breakdown (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (hb : b ≠ 0) (k : ℕ)
    (a : Arnoldi ℝ I k) (ha : arnoldi A b k = a) (hs : a.steps < k) :
    Tensor.matrixEquiv (K := ℝ) a.h (Fin.succ ⟨a.steps, hs⟩) ⟨a.steps, hs⟩ = 0 ∧
      (∀ x ∈ krylov A b (a.steps + 1), A x ∈ krylov A b (a.steps + 1)) ∧
      (Matrix.submatrix (Tensor.matrixEquiv (K := ℝ) a.h) (Fin.castLE (Nat.le_succ_of_le hs))
          (Fin.castLE (Nat.succ_le_of_lt hs))).charpoly ∣
        ((Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).conj A).charpoly :=
  Spec.LinearAlgebra.arnoldi_breakdown A b hb k a ha hs

/-- For a symmetric `A`, Lanczos is Arnoldi: the same `steps` and basis, `α` is the diagonal and
`β` the subdiagonal of `H̄ₖ`, and the square block `Hₖ` of `H̄ₖ` is symmetric and tridiagonal.
The storage-free `lanczosCoeffs` gives the same `α`, `β` and `steps` as `lanczos`.
Proof: routine (`Theory/Lanczos.lean`, `lanczosT_eq_arnoldiT`: along the Arnoldi invariant,
`hᵢⱼ = vᵢᵀ A vⱼ = (A vᵢ)ᵀ vⱼ = 0` for `i + 1 < j`, since `A vᵢ ∈ span {v₀, …, vᵢ₊₁}`, and
`hⱼ₋₁ⱼ = hⱼⱼ₋₁ = βⱼ₋₁`, so the Gram–Schmidt pass is the three-term recurrence; `Spec/Lanczos.lean`
transfers `lanczos` and `lanczosCoeffs` at `ℝ` to `lanczosT` and `lanczosCoeffsT`, and the
storage-free recurrence gives the same coefficients). -/
theorem lanczos_eq_arnoldi (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric) (b : ℝ^[I]) (k : ℕ)
    (l : Lanczos ℝ I k) (hl : lanczos A b k = l) (a : Arnoldi ℝ I k) (ha : arnoldi A b k = a) :
    l.steps = a.steps ∧ l.basis = a.basis ∧
      (∀ j : Fin k, Tensor.finvecEquiv (K := ℝ) l.alpha j =
        Tensor.matrixEquiv (K := ℝ) a.h j.castSucc j) ∧
      (∀ j : Fin k, Tensor.finvecEquiv (K := ℝ) l.beta j =
        Tensor.matrixEquiv (K := ℝ) a.h j.succ j) ∧
      (∀ i j : Fin k, Tensor.matrixEquiv (K := ℝ) a.h i.castSucc j =
        Tensor.matrixEquiv (K := ℝ) a.h j.castSucc i) ∧
      (∀ i j : Fin k, (i : ℕ) + 1 < j → Tensor.matrixEquiv (K := ℝ) a.h i.castSucc j = 0) ∧
      lanczosCoeffs A b k = l.toLanczosCoeffs :=
  Spec.LinearAlgebra.lanczos_eq_arnoldi A hA b k l hl a ha

/-- The Ritz values of `a` are those of its Ritz block: the entries `i < m` of
`a.ritzValues cfg` are the real and imaginary parts of `(schur a.ritzBlock cfg).eigenvalues`
(the entries of `Fin m` sent into `Fin k` by `Fin.castLE`), and the entries from `m` on are `0`.
Proof: routine (`Spec/Ritz.lean`: unfold `Arnoldi.ritzValues`; the entries `i < m` are read
through the padding, the others are `0`; no hypothesis on `cfg`). -/
theorem Arnoldi.ritzValues_spec {k : ℕ} (a : Arnoldi ℝ I k) (cfg : Config ℝ) :
    (∀ i : Fin a.ritzSize,
      Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i) =
        Tensor.finvecEquiv (K := ℝ) (schur a.ritzBlock cfg).eigenvalues.1 i ∧
      Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i) =
        Tensor.finvecEquiv (K := ℝ) (schur a.ritzBlock cfg).eigenvalues.2 i) ∧
    ∀ i : Fin k, a.ritzSize ≤ i →
      Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 i = 0 ∧
        Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 i = 0 :=
  Spec.LinearAlgebra.Arnoldi.ritzValues_spec a cfg

/-- The Ritz values of `a` are the eigenvalues of its Ritz block, with multiplicity: with
`cfg.tol ≤ 0` and a converged Schur iteration of the block, the characteristic polynomial of the
block, mapped to `ℂ`, is `∏ᵢ (X - (re i + im i * I))` over the first `m` Ritz values.
Proof: routine (`Spec/Ritz.lean`: `schur_eigenvalues` for the block, and the first clause of
`Arnoldi.ritzValues_spec` rewrites the eigenvalues as the Ritz values). -/
theorem Arnoldi.ritzValues_charpoly {k : ℕ} (a : Arnoldi ℝ I k) (cfg : Config ℝ)
    (htol : cfg.tol ≤ 0) (hc : (schur a.ritzBlock cfg).status = .converged) :
    (Tensor.matrixEquiv (K := ℝ) a.ritzBlock).charpoly.map (algebraMap ℝ ℂ) =
      ∏ i : Fin a.ritzSize, (Polynomial.X - Polynomial.C
        (⟨Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i),
          Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i)⟩
          : ℂ)) :=
  Spec.LinearAlgebra.Arnoldi.ritzValues_charpoly a cfg htol hc

/-- The Ritz values of the coefficients `c` are the sorted eigenvalues of its Ritz block: the
entries `i < m` of `c.ritzValues cfg` are a permutation of the real parts of
`(schur c.ritzBlock cfg).eigenvalues`, in ascending order, and the entries from `m` on are `0`.
Proof: routine (`Spec/Ritz.lean`: unfold `LanczosCoeffs.ritzValues`; the sort is `SVD.perm` of
the negated values, that is `sortPerm` (Phase 5's `perm_real`), whose sorted values are
monotone (`sortPerm_antitone`); the entries from `m` on are `0`; no hypothesis on `cfg`). -/
theorem LanczosCoeffs.ritzValues_spec {k : ℕ} (c : LanczosCoeffs ℝ k) (cfg : Config ℝ) :
    (∃ σ : Equiv.Perm (Fin c.ritzSize), ∀ i : Fin c.ritzSize,
      Tensor.finvecEquiv (K := ℝ) (c.ritzValues cfg) (Fin.castLE (min_le_right _ _) i) =
        Tensor.finvecEquiv (K := ℝ) (schur c.ritzBlock cfg).eigenvalues.1 (σ i)) ∧
    Monotone (fun i : Fin c.ritzSize =>
      Tensor.finvecEquiv (K := ℝ) (c.ritzValues cfg) (Fin.castLE (min_le_right _ _) i)) ∧
    ∀ i : Fin k, c.ritzSize ≤ i → Tensor.finvecEquiv (K := ℝ) (c.ritzValues cfg) i = 0 :=
  Spec.LinearAlgebra.LanczosCoeffs.ritzValues_spec c cfg

/-- The Ritz values of the coefficients `c` are the real eigenvalues of its Ritz block, with
multiplicity: with `cfg.tol ≤ 0` and a converged Schur iteration of the block (a symmetric
matrix, so the imaginary parts are zero), the characteristic polynomial of the block, mapped to
`ℂ`, is `∏ᵢ (X - ritzᵢ)` over the first `m` Ritz values.
Proof: routine (`Spec/Ritz.lean`: `schur_eigenvalues` for the block; the block is symmetric
(`isSymm_lanczos_ritzBlock`), so its Schur factor `T = Qᵀ B Q` (`schur_spec_exact`) is symmetric
and quasi-triangular, and every `blockEigs` reading is real (`blockEigs_im_of_isSymm`: a `2 × 2`
block has `b = c`, so `δ = p² + c² ≥ 0`); the sort permutation of `LanczosCoeffs.ritzValues_spec`
does not change the product, `Equiv.prod_comp`). -/
theorem LanczosCoeffs.ritzValues_charpoly {k : ℕ} (c : LanczosCoeffs ℝ k) (cfg : Config ℝ)
    (htol : cfg.tol ≤ 0) (hc : (schur c.ritzBlock cfg).status = .converged) :
    (Tensor.matrixEquiv (K := ℝ) c.ritzBlock).charpoly.map (algebraMap ℝ ℂ) =
      ∏ i : Fin c.ritzSize, (Polynomial.X - Polynomial.C (algebraMap ℝ ℂ
        (Tensor.finvecEquiv (K := ℝ) (c.ritzValues cfg) (Fin.castLE (min_le_right _ _) i)))) :=
  Spec.LinearAlgebra.LanczosCoeffs.ritzValues_charpoly c cfg htol hc

/-- Ritz values exact at a breakdown, for Arnoldi: if the recurrence breaks down (`steps < k`,
`b ≠ 0`), `cfg.tol ≤ 0` and the Schur iteration of the block converged, every Ritz value
`re + im * I` of `a` (the first `m = steps + 1` entries) is an eigenvalue of `A`, i.e. a root of
its characteristic polynomial mapped to `ℂ`.
Proof: routine (`Spec/Ritz.lean`: `Arnoldi.ritzValues_charpoly` makes the Ritz value a root of
the mapped characteristic polynomial of the block, which at a breakdown (`steps < k`, so
`min (steps + 1) k = steps + 1`) is that of the leading block of `H̄ₖ`
(`charpoly_arnoldi_ritzBlock`, `Matrix.charpoly_reindex`); by `arnoldi_breakdown` it divides that of
`A`, and the mapped polynomials keep the divisibility). -/
theorem Arnoldi.ritzValues_exact_of_breakdown (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b : ℝ^[I]) (hb : b ≠ 0)
    (k : ℕ) (a : Arnoldi ℝ I k) (ha : arnoldi A b k = a) (hs : a.steps < k) (cfg : Config ℝ)
    (htol : cfg.tol ≤ 0) (hc : (schur a.ritzBlock cfg).status = .converged)
    (i : Fin a.ritzSize) :
    (((Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).conj A).charpoly.map
      (algebraMap ℝ ℂ)).IsRoot
        ⟨Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).1 (Fin.castLE (min_le_right _ _) i),
          Tensor.finvecEquiv (K := ℝ) (a.ritzValues cfg).2 (Fin.castLE (min_le_right _ _) i)⟩ :=
  Spec.LinearAlgebra.Arnoldi.ritzValues_exact_of_breakdown A b hb k a ha hs cfg htol hc i

/-- Ritz values exact at a breakdown, for Lanczos: for a symmetric `A`, if the recurrence breaks
down (`steps < k`, `b ≠ 0`), `cfg.tol ≤ 0` and the Schur iteration of the block converged, every
Ritz value of `l` (the first `m = steps + 1` entries) is an eigenvalue of `A`.
Proof: routine (`Spec/Ritz.lean`: `LanczosCoeffs.ritzValues_charpoly` makes the Ritz value a root
of the mapped characteristic polynomial of the block; `lanczos_eq_arnoldi` (`α` and `β` are the
diagonal and subdiagonal of the symmetric tridiagonal `H̄ₖ`) with the Hessenberg zeros of
`arnoldi_relation` identify the block, at a breakdown, with the leading block of `H̄ₖ`
(`charpoly_lanczos_ritzBlock`), whose polynomial divides that of `A` by `arnoldi_breakdown`; a
root over `ℂ` of a mapped real polynomial at a real point is a real root,
`Polynomial.isRoot_map_iff`). -/
theorem Lanczos.ritzValues_exact_of_breakdown (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric)
    (b : ℝ^[I]) (hb : b ≠ 0) (k : ℕ) (l : Lanczos ℝ I k) (hl : lanczos A b k = l)
    (hs : l.steps < k) (cfg : Config ℝ) (htol : cfg.tol ≤ 0)
    (hc : (schur l.toLanczosCoeffs.ritzBlock cfg).status = .converged)
    (i : Fin l.toLanczosCoeffs.ritzSize) :
    ((Tensor.finvecEquiv (K := ℝ) (I := I) (X := ℝ)).conj A).charpoly.IsRoot
      (Tensor.finvecEquiv (K := ℝ) (l.ritzValues cfg) (Fin.castLE (min_le_right _ _) i)) :=
  Spec.LinearAlgebra.Lanczos.ritzValues_exact_of_breakdown A hA b hb k l hl hs cfg htol hc i

/-! ### Krylov solvers

The in-place solvers with buffer-ignoring operators are the pure ones, at a general `R`. The
other statements are at `ℝ` in exact arithmetic, for a linear `A`, with `M` the identity, and
about the iterate that the run actually returns (the stopping test may stop it early):
`iterations` is the dimension of the Krylov space it is optimal over. `energyNorm A x` is
`√⟪x, A x⟫` (`Theory/Krylov.lean`). -/

/-- An in-place operator and preconditioner that ignore their buffers and compute `Ap` and `Mp`
give `cg Ap b x0 cfg Mp`.
Proof: routine (`funext`, then `rfl`). -/
theorem cgInPlace_eq (A : R^[I] → R^[I] → R^[I]) (Ap : R^[I] → R^[I])
    (hA : ∀ x y, A x y = Ap x) (M : R^[I] → R^[I] → R^[I]) (Mp : R^[I] → R^[I])
    (hM : ∀ r z, M r z = Mp r) (b x0 : R^[I]) (cfg : Config R) :
    cgInPlace A b x0 cfg M = cg Ap b x0 cfg Mp := by
  obtain rfl : A = fun x _ => Ap x := funext fun x => funext (hA x)
  obtain rfl : M = fun r _ => Mp r := funext fun r => funext (hM r)
  rfl

/-- As `cgInPlace_eq`, for `gmresInPlace`.
Proof: routine (`funext`, then `rfl`). -/
theorem gmresInPlace_eq (A : R^[I] → R^[I] → R^[I]) (Ap : R^[I] → R^[I])
    (hA : ∀ x y, A x y = Ap x) (M : R^[I] → R^[I] → R^[I]) (Mp : R^[I] → R^[I])
    (hM : ∀ r z, M r z = Mp r) (b x0 : R^[I]) (cfg : Config R) (restart : ℕ) :
    gmresInPlace A b x0 cfg M restart = gmres Ap b x0 cfg Mp restart := by
  obtain rfl : A = fun x _ => Ap x := funext fun x => funext (hA x)
  obtain rfl : M = fun r _ => Mp r := funext fun r => funext (hM r)
  rfl

/-- CG is optimal in the energy norm: for a symmetric positive definite `A` with `A x⋆ = b`, the
returned `x` lies in `x₀ + K_k(A, r₀)` with `k = iterations` and `r₀ = b - A x₀`, and minimizes
`‖y - x⋆‖_A` over it. For every status: a breakdown happens only at `r = 0` here.
Proof: medium (`Spec.LinearAlgebra.cg_minimizes`: `cg` at `ℝ` is the Mathlib-only recurrence
`cgT` (`cg_real`); its residuals are orthogonal and its directions `A`-conjugate, by induction on
the steps (`CGInv`), so `x - x⋆` is `A`-orthogonal to `K_k(A, r₀)`, the Galerkin condition
(`cgT_galerkin`), and `cgT_minimizes` expands `⟪e + d, A (e + d)⟫`). -/
theorem cg_minimizes (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 xstar : ℝ^[I]) (hstar : A xstar = b)
    (cfg : Config ℝ) (r : Result ℝ (ℝ^[I])) (hr : cg A b x0 cfg = r) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations,
        energyNorm A (r.x - xstar) ≤ energyNorm A (x0 + y - xstar) :=
  Spec.LinearAlgebra.cg_minimizes A hA hpos b x0 xstar hstar cfg r hr

/-- Finite termination of CG: for a symmetric positive definite `A`, with `rtol = atol = 0` and
an iteration limit of at least `n = nI` (`cfg.maxIter = 0` selects `10 n`), the run converges in
at most `n` iterations to the exact solution.
Proof: medium (`Spec.LinearAlgebra.cg_finite_termination`: `cg` at `ℝ` is the Mathlib-only
recurrence `cgT` (`cg_real`); while the loop runs the residual is nonzero and orthogonal to `Kⱼ`
(`CGInv`), so the Krylov spaces grow strictly and `Kₙ = ⊤`, where the residual is `0` and the
stopping test `‖r‖ ≤ 0` passes; no breakdown before, by `hpos` (`cgT_finite_termination`)). -/
theorem cg_finite_termination (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)) (b x0 : ℝ^[I]) (cfg : Config ℝ)
    (hrtol : cfg.rtol = 0) (hatol : cfg.atol = 0) (hmax : cfg.maxIter = 0 ∨ nI ≤ cfg.maxIter)
    (r : Result ℝ (ℝ^[I])) (hr : cg A b x0 cfg = r) :
    r.status = .converged ∧ r.iterations ≤ nI ∧ A r.x = b :=
  Spec.LinearAlgebra.cg_finite_termination A hA hpos b x0 cfg hrtol hatol hmax r hr

/-- The condition-number bound of CG: if `μ ‖x‖² ≤ ⟪x, A x⟫ ≤ L ‖x‖²` with `0 < μ` and `A`
symmetric, `A x⋆ = b` and `κ = L / μ`, then the returned `x` after `k = iterations` steps has
`‖x - x⋆‖_A ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ ‖x₀ - x⋆‖_A`.
Proof: medium (`Spec.LinearAlgebra.cg_error_le`: `cg` at `ℝ` is `cgT` (`cg_real`); from
`cgT_minimizes`, `x₀ + y - x⋆ = p(A) (x₀ - x⋆)` for `y = q(A) r₀ ∈ Kₖ` and the shifted Chebyshev
polynomial `p = 1 + X q` of degree `≤ k` with `max_{[μ, L]} |p| ≤ 2 ((√κ - 1) / (√κ + 1))ᵏ`
(`exists_poly_chebyshev_bound`, from `T_k(cosh θ) = cosh (k θ)`); the spectral theorem for `A`
reduces `‖p(A) e‖_A` to `max |p|` on `[μ, L]` (`energyNorm_aeval_le`); `cgT_error_le`). -/
theorem cg_error_le (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (hA : A.IsSymmetric) (μ L : ℝ) (hμ : 0 < μ)
    (hlow : ∀ x, μ * ‖x‖ ^ 2 ≤ inner ℝ x (A x)) (hup : ∀ x, inner ℝ x (A x) ≤ L * ‖x‖ ^ 2)
    (b x0 xstar : ℝ^[I]) (hstar : A xstar = b) (cfg : Config ℝ) (r : Result ℝ (ℝ^[I]))
    (hr : cg A b x0 cfg = r) :
    energyNorm A (r.x - xstar) ≤
      2 * ((Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)) ^ r.iterations *
        energyNorm A (x0 - xstar) :=
  Spec.LinearAlgebra.cg_error_le A hA μ L hμ hlow hup b x0 xstar hstar cfg r hr

/-- GMRES minimizes the residual: for a linear `A`, without preconditioning and without a
restart within the run (`restart = 0` or `iterations ≤ restart`), the returned `x` lies in
`x₀ + K_k(A, r₀)` with `k = iterations` and `r₀ = b - A x₀`, and minimizes `‖b - A y‖` over it.
For every status (after a breakdown `x` minimizes over the smaller space, which gives the same
minimum).
Proof: medium (`Spec.LinearAlgebra.gmres_minimizes`: `gmres` at `ℝ` is the Mathlib-only
recurrence `gmresT` (`gmres_real`); without a restart within the run its result is that of the
first cycle (`gmresT_minimizes`), whose invariant (`GmresInv`, `cycleT_post`) holds the Arnoldi
relation in the basis `U` rotated by the Givens rotations, `A vₗ = Σ_{i ≤ l} Rᵢₗ Uᵢ` with `R`
upper triangular, and `r₀ = Σᵢ gᵢ Uᵢ`; back substitution solves `R y = g` (`backSolveT_spec`), so
the residual is one term `gₜ Uₜ` of the last basis vector (`0` after a lucky breakdown with
`rⱼⱼ ≠ 0`), orthogonal to `A K_k`, and Pythagoras gives the minimum (`GmresPost.minimizes`)). -/
theorem gmres_minimizes (A : ℝ^[I] →ₗ[ℝ] ℝ^[I]) (b x0 : ℝ^[I]) (cfg : Config ℝ) (restart : ℕ)
    (r : Result ℝ (ℝ^[I])) (hr : gmres A b x0 cfg (fun v => v) restart = r)
    (hrestart : restart = 0 ∨ r.iterations ≤ restart) :
    r.x - x0 ∈ krylov A (b - A x0) r.iterations ∧
      ∀ y ∈ krylov A (b - A x0) r.iterations, ‖b - A r.x‖ ≤ ‖b - A (x0 + y)‖ :=
  Spec.LinearAlgebra.gmres_minimizes A b x0 cfg restart r hr hrestart

end SciLeanReborn.LinearAlgebra
