/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.LinearAlgebra.Internal.Impl.Hessenberg
public import SciLean.LinearAlgebra.Internal.Impl.Schur
public import SciLean.LinearAlgebra.Internal.Impl.SVD

/-!
# Linear algebra: eigenvalues and singular values

* `schur`, then `Schur.eigenvalues`: the eigenvalues of a square matrix. Start here for eigenvalues.
* `hessenberg`: the reduction that `schur` starts with.
* `svd`: the singular value decomposition. Start here for singular values.
* `SVD.truncate`: the best low-rank approximation.
* `lstsqMinNorm`: minimum-norm least squares, for any shape and rank.

For a large operator, see `SciLean.LinearAlgebra.lanczos` and `SciLean.LinearAlgebra.arnoldi`.
`SciLean.LinearAlgebra.EigenSpec` states what these functions guarantee.
-/

@[expose] public section

namespace SciLean.LinearAlgebra

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ## Hessenberg reduction, real Schur form and eigenvalues -/

/-- Reduces a square matrix to upper Hessenberg form, $A = Q H Q^T$, with Householder reflectors
applied on both sides. Costs $O(n^3)$. You usually want `schur`, which starts with this.

* `A`: the matrix.

Returns a `SciLean.LinearAlgebra.Hessenberg`. It cannot fail. -/
def hessenberg (A : R^[I, I]) : Hessenberg R I :=
  Impl.LinearAlgebra.hessenberg A

/-- Computes the real Schur form $A = Q T Q^T$ of a square matrix, with the Francis double-shift QR
algorithm (LAPACK `hseqr`). Costs $O(n^3)$. Pass the result to `Schur.eigenvalues` to read the
eigenvalues.

* `A`: the matrix.
* `cfg` (`SciLean.LinearAlgebra.Config`): `cfg.maxIter` limits the QR steps (`0`: `30 * n`).
  `cfg.tol` is the tolerance for setting a subdiagonal entry to zero. The defaults are good.

Returns a `SciLean.LinearAlgebra.Schur` whose `status` (`SciLean.LinearAlgebra.Status`) is:
* `.converged`: $T$ has the block form.
* `.maxIter`: the limit was reached. $Q$ is orthogonal and $T$ upper Hessenberg, but $T$ may not
  have the block form, so its eigenvalues are unreliable.

With `cfg.tol > 0`, $T$ is the Schur form of a nearby matrix and $A = Q T Q^T$ holds only
approximately; `SciLean.LinearAlgebra.schur_spec` bounds the difference.

```lean
-- A rotation block and the eigenvalue 2.
let A : Float^[3, 3] :=
  ⊞[[0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 2.0]]
let s := LinearAlgebra.schur A
(LinearAlgebra.Schur.eigenvalues s)
-- s.status is .converged, the real parts are (0, 0, 2) and the
-- imaginary parts are (1, -1, 0).
```
-/
def schur (A : R^[I, I]) (cfg : Config R := {}) : Schur R I :=
  Impl.LinearAlgebra.schur A cfg

/-- The eigenvalues in a Schur form `s`, as a pair `(re, im)` of their real and imaginary parts.

The order follows the diagonal of `s.t`, so the eigenvalues are not sorted. A complex conjugate pair
takes two adjacent entries, with the positive imaginary part first. Each eigenvalue appears with its
multiplicity.

Check `s.status` first: unless it is `.converged`, $T$ may not have the block form and these numbers
are unreliable. A `2 × 2` block is recognized by a subdiagonal entry that is not exactly zero. -/
def Schur.eigenvalues (s : Schur R I) : R^[I] × R^[I] :=
  Impl.LinearAlgebra.Schur.eigenvalues s

/-! ## Singular value decomposition and minimum-norm least squares -/

/-- Computes the singular value decomposition $A = U Σ V^T$ of `A : R^[I, J]`, with one-sided Jacobi
sweeps (LAPACK `gesvj` without its preconditioning). It is accurate but slower than
bidiagonalization on large matrices: each sweep costs $O(m n^2)$ for $m$ rows and $n$ columns.

* `A`: the matrix. It is meant to be tall or square, `nJ ≤ nI`; for a wide matrix, see
  `SciLean.LinearAlgebra.SVD`.
* `cfg` (`SciLean.LinearAlgebra.Config`): `cfg.maxIter` limits the sweeps (`0`: `30`). `cfg.tol` is
  how orthogonal the columns of $U$ must be. The defaults are good.

Returns a `SciLean.LinearAlgebra.SVD`, with the singular values in nonincreasing order. Its `status`
(`SciLean.LinearAlgebra.Status`) is:
* `.converged`: a sweep rotated no pair, so the columns of $U$ are orthogonal up to `cfg.tol`.
* `.maxIter`: the limit was reached. $A = U Σ V^T$ still holds, but $U$ may be less orthogonal and
  `sigma` may not be the singular values yet.

At `Float`, a matrix of low rank gets singular values near zero rather than exact zeros, and a value
of at most machine precision times the largest gets a zero column in $U$.

```lean
let s := LinearAlgebra.svd (⊞[[3.0, 0.0], [0.0, 1.0]] : Float^[2, 2])
s.sigma
-- ⊞[3.0, 1.0]
```
-/
def svd (A : R^[I, J]) (cfg : Config R := {}) : SVD R I J :=
  Impl.LinearAlgebra.svd A cfg

/-- Keeps the first `k` terms of a singular value decomposition: the matrix $∑_i σ_i u_i v_i^T$ with
$i < k$, of rank at most `k`. Costs $O(m n k)$. With `.converged` and `cfg.tol ≤ 0`, this is a best
approximation of the matrix of rank at most `k` in the spectral norm (Eckart–Young).

* `s`: the decomposition.
* `k`: how many terms to keep. `0` gives the zero matrix, and `k ≥ nJ` gives $U Σ V^T$.

```lean
LinearAlgebra.SVD.truncate
  (LinearAlgebra.svd (⊞[[3.0, 0.0], [0.0, 1.0]] : Float^[2, 2])) 1
-- ⊞[[3.0, 0.0], [0.0, 0.0]]
```
-/
def SVD.truncate (s : SVD R I J) (k : ℕ) : R^[I, J] :=
  Impl.LinearAlgebra.SVD.truncate s k

/-- Finds the minimum-norm `x` minimizing $‖A x - b‖$, through the SVD, as `numpy.linalg.lstsq`
does. It accepts every shape and rank, including rank-deficient and wide matrices. Its cost is that
of `svd`, plus $O((m + n) n)$. For a full-rank problem, `SciLean.LinearAlgebra.lstsq` is faster.

* `A`: the matrix.
* `b`: the right-hand side.
* `rcond`: singular values at most `rcond` times the largest are treated as zero. `0` keeps every
  positive one, which at `Float` still means above `max nI nJ` times machine precision times the
  largest, the default of NumPy. This argument has no default.
* `cfg` (`SciLean.LinearAlgebra.Config`): passed to `svd`.

Returns a `SciLean.LinearAlgebra.Result` where `status` and `iterations` are those of `svd`,
`residualNorm` is $‖b - A x‖$, and `matvecs` is `1`. With `.maxIter`, `x` is computed from an
unconverged decomposition and is not the minimizer. `.breakdown` does not occur.

```lean
-- Rank 1: the second column is twice the first.
let A : Float^[3, 2] := ⊞[[1.0, 2.0], [2.0, 4.0], [3.0, 6.0]]
(LinearAlgebra.lstsqMinNorm A ⊞[1.0, 2.0, 3.0] 0).x
-- ⊞[0.2, 0.4]
```
-/
def lstsqMinNorm (A : R^[I, J]) (b : R^[I]) (rcond : R) (cfg : Config R := {}) :
    Result R (R^[J]) :=
  Impl.LinearAlgebra.lstsqMinNorm A b rcond cfg

end SciLean.LinearAlgebra
