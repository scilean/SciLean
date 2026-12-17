/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic

/-!
# Linear algebra: options and results

What the functions of `SciLean.LinearAlgebra` return, and their options.

* **Factorizations:** `LU`, `Cholesky`, `QR`, `Hessenberg`, `Schur`, `SVD`.
* **Krylov decompositions:** `Arnoldi`, `Lanczos`, and `LanczosCoeffs` without the basis.
* **Options:** `Config` for `SciLean.LinearAlgebra.schur` and `SciLean.LinearAlgebra.svd`,
  `KrylovConfig` for `SciLean.LinearAlgebra.cg` and `SciLean.LinearAlgebra.gmres`.
* **Results of iterative methods:** `Result`, `Status`.

A matrix is `R^[I, J]`, with rows indexed by `I` and columns by `J`; a vector is `R^[I]`. The fields
of `LU` and `QR` are packed storage: use the functions that form or apply the factors.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

/-- A factorization $P A = L U$ of a square matrix, from `SciLean.LinearAlgebra.LU.factor`: $L$ is
unit lower triangular, $U$ upper triangular and $P$ a row permutation. To use it, see
`SciLean.LinearAlgebra.LU.solve`, `SciLean.LinearAlgebra.LU.det`, `SciLean.LinearAlgebra.LU.lower`
and `SciLean.LinearAlgebra.LU.upper`. -/
structure LU (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- Both factors, packed in one matrix: $U$ on and above the diagonal, and the entries of $L$
  strictly below it. The unit diagonal of $L$ is not stored. -/
  lu : R^[I, I]
  /-- The row permutation: `perm[i]` is the row of the original matrix that is now row `i`, so row
  `i` of $P A$ is row `perm[i]` of $A$. -/
  perm : Vector (Fin nI) nI

/-- A factorization $A = L L^T$ of a symmetric positive definite matrix, from
`SciLean.LinearAlgebra.Cholesky.factor`. To use it, see `SciLean.LinearAlgebra.Cholesky.solve`. -/
structure Cholesky (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- The factor $L$ itself, not packed: lower triangular with a positive diagonal, and zero above
  the diagonal. -/
  l : R^[I, I]

/-- A Householder factorization $A = Q R$ of `A : R^[I, J]`, from `SciLean.LinearAlgebra.QR.factor`,
in the compact form of LAPACK `geqrf`. The matrix is meant to be tall or square, `nJ ≤ nI`. A wide
matrix is accepted: $R$ is then upper trapezoidal, and only the first `nI` reflectors exist.

$Q$ is the product of reflectors $H_j = 1 - τ_j v_j v_j^T$, of size `nI × nI`, and is not stored as
a
matrix. To use it, see `SciLean.LinearAlgebra.QR.applyQ`, `SciLean.LinearAlgebra.QR.applyQT`,
`SciLean.LinearAlgebra.QR.q` and `SciLean.LinearAlgebra.QR.r`. -/
structure QR (R : Type) {Rs : Type} [RealModelOps R Rs] (I J : Type) {nI nJ : ℕ}
    [IndexType I nI] [IndexType J nJ] where
  /-- $R$ on and above the diagonal. Below the diagonal of column `j`, the entries of $v_j$: its
  entry at row `j` is an implicit `1`, and its entries above row `j` are zero. -/
  qr : R^[I, J]
  /-- The scalars $τ_j$ of the reflectors. `0` means that $H_j$ is the identity, which holds when
  the
  column was already zero below the diagonal and for `j ≥ nI`. -/
  tau : R^[J]

/-- A reduction $A = Q H Q^T$ of a square matrix, from `SciLean.LinearAlgebra.hessenberg`, with $Q$
orthogonal and $H$ upper Hessenberg (zero below the first subdiagonal). -/
structure Hessenberg (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- The orthogonal factor $Q$, as a matrix. -/
  q : R^[I, I]
  /-- The upper Hessenberg factor $H$. Its entries below the first subdiagonal are exactly zero. -/
  h : R^[I, I]

/-- Why an iterative method stopped: `SciLean.LinearAlgebra.schur`, `SciLean.LinearAlgebra.svd`, and
through `Result` the solvers `SciLean.LinearAlgebra.cg`, `SciLean.LinearAlgebra.gmres` and
`SciLean.LinearAlgebra.lstsqMinNorm`. -/
inductive Status where
  /-- The stopping test passed. For `SciLean.LinearAlgebra.gmres`, this includes a step that reached
  the exact solution. -/
  | converged
  /-- The iteration limit was reached without passing the stopping test. The result is the last
  iterate. -/
  | maxIter
  /-- A solver could not continue. `SciLean.LinearAlgebra.cg`: the operator or the preconditioner is
  not positive definite along the current direction. `SciLean.LinearAlgebra.gmres`: the operator is
  singular on the space searched so far. -/
  | breakdown
  deriving Repr, DecidableEq, Inhabited

/-- A real Schur form $A = Q T Q^T$ of a square matrix, from `SciLean.LinearAlgebra.schur`. $Q$ is
orthogonal and $T$ is quasi-upper-triangular: block upper triangular with `1 × 1` and `2 × 2`
diagonal blocks, where each `2 × 2` block holds a pair of complex conjugate eigenvalues. The
eigenvalues of $A$ are those of the diagonal blocks; `SciLean.LinearAlgebra.Schur.eigenvalues` reads
them. Everything is real: no complex scalars are used.

With a positive `Config.tol`, the equation holds only up to the entries set to zero, so $T$ is the
Schur form of a nearby matrix (see `SciLean.LinearAlgebra.schur_spec`). -/
structure Schur (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- The orthogonal factor $Q$, as a matrix. -/
  q : R^[I, I]
  /-- The factor $T$. Its entries below the first subdiagonal are zero. -/
  t : R^[I, I]
  /-- `Status.converged` when $T$ is quasi-upper-triangular. `Status.maxIter` when the budget ran
  out: $Q$ is still orthogonal and $T$ upper Hessenberg, but $T$ may not have the block form yet. -/
  status : Status
  /-- The number of QR steps taken. `0` is possible, when the matrix already has the block form. -/
  iterations : ℕ

/-- A thin singular value decomposition $A = U Σ V^T$ of `A : R^[I, J]`, from
`SciLean.LinearAlgebra.svd`. It is meant for `nJ ≤ nI`. A wide matrix is accepted, and gets at least
`nJ - nI` zero singular values with zero columns in $U$; for a wide matrix the decomposition of the
transpose is cheaper. -/
structure SVD (R : Type) {Rs : Type} [RealModelOps R Rs] (I J : Type) {nI nJ : ℕ}
    [IndexType I nI] [IndexType J nJ] where
  /-- The left singular vectors, as columns. A column whose singular value is positive has norm `1`,
  and these columns are orthogonal up to `Config.tol` when `status` is `Status.converged`.

  A column whose singular value is zero is zero, so for a rank-deficient matrix $U^T U ≠ 1$. At
  `Float` this also applies to a singular value of at most machine precision times the largest one,
  which stays in `sigma` as a tiny number. -/
  u : R^[I, J]
  /-- The singular values, nonnegative and in nonincreasing order. -/
  sigma : R^[J]
  /-- The right singular vectors, as columns: an orthogonal matrix. -/
  v : R^[J, J]
  /-- `Status.converged` after a sweep that rotated no column pair, `Status.maxIter` when the budget
  ran out first. $A = U Σ V^T$ holds in both cases, but after `Status.maxIter` the columns of $U$ may
  not be orthogonal and `sigma` may not be the singular values yet. -/
  status : Status
  /-- The number of sweeps over all column pairs, including the last one that rotated nothing. -/
  iterations : ℕ

/-- An Arnoldi decomposition $A V_k = V_{k+1} H̄_k$ of dimension `k`, from
`SciLean.LinearAlgebra.arnoldi`, started at a vector `b`. The vectors $v_0 = b / ‖b‖, v_1, …$ are
orthonormal for the inner product of the state type `X`, whose norm is $‖v‖ = √(re ⟪v, v⟫)$. `K` is
the scalar of that inner product: `K := R` for real vectors, `K := Complex64` over `R := Float` for
complex ones. The binders `Ks`, `Kc` and `nK` describe how `K` is stored in a tensor.

The method stops early at a **breakdown**: at step `steps < k`, $A v_{steps}$ lies in the span of
the vectors so far, which is then an invariant subspace of $A$. Later vectors and columns are zero.
For `b = 0` everything is zero and `steps = 0`. -/
structure Arnoldi (K X : Type) {Ks Kc : Type} {nK : ℕ} [HasDefaultFlatRepr K Ks]
    [ArrayType Ks Kc] [HasFlatRepr K Ks nK] (k : ℕ) where
  /-- The vectors $v_0, …, v_k$: entry `j` is $v_j$ for `j ≤ steps`, and zero after that. -/
  basis : Array X
  /-- `basis` has `k + 1` entries. -/
  basis_size : basis.size = k + 1
  /-- The upper Hessenberg matrix $H̄_k$, of size `(k + 1) × k`: column `j` holds the coefficients
  of
  $A v_j$ in the basis, so $A v_j = ∑_i h_{ij} v_i$. Each subdiagonal entry $h_{j+1j}$ is real and
  nonnegative.

  At a breakdown, column `steps` still holds its coefficients, and later columns are zero. The entry
  below its diagonal is zero at `ℝ`, and at `Float` a number at the level of rounding. -/
  h : K^[k + 1, k]
  /-- The number of steps that produced a new vector, at most `k`. `steps < k` means a breakdown at
  step `steps`, or `b = 0`, and is not a failure. On a space of dimension `n`, `k ≥ n` always breaks
  down at `ℝ`. At `Float` rounding can hide that; see `SciLean.LinearAlgebra.arnoldi`. -/
  steps : ℕ

/-- The coefficients of a Lanczos decomposition of dimension `k` of a symmetric operator, without
the basis, from `SciLean.LinearAlgebra.lanczosCoeffs`. They define the symmetric tridiagonal matrix
$T_k$ with diagonal `alpha` and off-diagonals `beta`, from the recurrence
$A v_j = β_{j-1} v_{j-1} + α_j v_j +
β_j v_{j+1}$. -/
structure LanczosCoeffs (R : Type) {Rs : Type} [RealModelOps R Rs] (k : ℕ) where
  /-- The diagonal $α_j$. Zero after index `steps`; a breakdown step still computes its entry. -/
  alpha : R^[k]
  /-- The off-diagonal $β_j$. `beta[k - 1]` couples to the next vector and is not part of $T_k$.
  Zero
  after index `steps`. Entry `steps` is zero at `ℝ` at a breakdown, and at `Float` a number at the
  level of rounding. -/
  beta : R^[k]
  /-- The number of steps that produced a new vector, at most `k`. `steps < k` means a breakdown at
  step `steps`, or a zero start vector. At a breakdown the span of the vectors so far is an
  invariant subspace, and the Ritz values of the leading `(steps + 1) × (steps + 1)` block are exact
  eigenvalues. -/
  steps : ℕ

/-- A Lanczos decomposition $A V_k = V_{k+1} T̄_k$ of dimension `k` of a symmetric operator on a
state
type `X` with a real inner product, from `SciLean.LinearAlgebra.lanczos`: the coefficients of
`LanczosCoeffs` together with the basis. -/
structure Lanczos (R : Type) {Rs : Type} [RealModelOps R Rs] (X : Type) (k : ℕ) extends
    LanczosCoeffs R k where
  /-- The vectors $v_0, …, v_k$: entry `j` is $v_j$ for `j ≤ steps`, and zero after that. -/
  basis : Array X
  /-- `basis` has `k + 1` entries. -/
  basis_size : basis.size = k + 1

/-- The iteration limit and the tolerance of `SciLean.LinearAlgebra.schur` and
`SciLean.LinearAlgebra.svd`. The defaults suit both. -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The iteration limit: QR steps of `SciLean.LinearAlgebra.schur`, sweeps of
  `SciLean.LinearAlgebra.svd`. `0` selects a default: `30 * n` QR steps for a matrix of size `n`, or
  `30` sweeps. -/
  maxIter : ℕ := 0
  /-- The tolerance of the stopping tests. `SciLean.LinearAlgebra.schur` sets a subdiagonal entry
  $t_{i+1,i}$ to zero when $|t_{i+1,i}| ≤ tol (|t_{i,i}| + |t_{i+1,i+1}|)$.
  `SciLean.LinearAlgebra.svd` rotates a pair of columns $w_i, w_j$ only when
  $|w_i^T w_j| > tol ‖w_i‖ ‖w_j‖$.

  The default `0` means exact at `ℝ`. At `Float` the tests still have a floor at machine precision,
  so the default normally converges. A larger value stops earlier and gives a less accurate result.
  -/
  tol : R := 0

/-- The tolerances and the iteration limit of `SciLean.LinearAlgebra.cg` and
`SciLean.LinearAlgebra.gmres`. They stop when $‖b - A x‖ ≤ max(rtol ‖b‖, atol)$.

`maxIter` has no default, since a general state type has no dimension: write
`{ maxIter := 100 }`, or `KrylovConfig.ofDim n` when the space has dimension `n`. -/
structure KrylovConfig (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The tolerance relative to $‖b‖$. The default `1e-5`, as in SciPy, is loose for many uses. -/
  rtol : R := 1e-5
  /-- The absolute tolerance. Off by default. -/
  atol : R := 0
  /-- The iteration limit: the number of CG steps, or of GMRES steps over all restarts. -/
  maxIter : ℕ

section Defaults

variable {R Rs : Type} [RealModelOps R Rs]

/-- A `KrylovConfig` for a space of dimension `n`: `maxIter := 10 * n` and the default tolerances.
-/
def KrylovConfig.ofDim (n : ℕ) : KrylovConfig R :=
  { maxIter := 10 * n }

end Defaults

/-- What `SciLean.LinearAlgebra.cg`, `SciLean.LinearAlgebra.gmres` and
`SciLean.LinearAlgebra.lstsqMinNorm` return. Check `status` before using `x`. `X` is the type of the
solution. -/
structure Result (R X : Type) where
  /-- The solution found, or the last iterate if `status` is not `Status.converged`. -/
  x : X
  /-- The norm of the residual $b - A x$, recomputed from the returned `x`. At `Float` it can differ
  from the residual that the stopping test used, by a lot for an ill-conditioned operator. -/
  residualNorm : R
  /-- Why the solver stopped. -/
  status : Status
  /-- The number of iterations. A step that broke down can be included; each solver says. -/
  iterations : ℕ
  /-- The number of applications of the operator, including those for the initial and the final
  residual. Applications of a preconditioner are not counted. -/
  matvecs : ℕ

/-- Whether `status` is `Status.converged`. -/
def Result.converged {R X : Type} (r : Result R X) : Bool := r.status = .converged

end SciLean.LinearAlgebra
