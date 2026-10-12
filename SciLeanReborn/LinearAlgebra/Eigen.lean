module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Hessenberg
public import SciLeanReborn.LinearAlgebra.Internal.Impl.Schur
public import SciLeanReborn.LinearAlgebra.Internal.Impl.SVD

/-!
# Linear algebra: Eigen

* `hessenberg`, `schur`, `Schur.eigenvalues`: Hessenberg reduction, the real Schur form by the Francis double-shift QR algorithm, and the eigenvalues as real and imaginary parts; real arithmetic only.
* `svd`, `SVD.truncate`, `lstsqMinNorm`: the SVD by one-sided Jacobi sweeps, its truncation (Eckart-Young) and the minimum-norm least squares solution with a relative rank threshold.

The statements about these functions are in `SciLeanReborn.LinearAlgebra.EigenSpec`; the bodies delegate to
`LinearAlgebra/Internal/Impl`.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]
variable {I : Type} {nI : ℕ} [IndexType I nI]
variable {J : Type} {nJ : ℕ} [IndexType J nJ]

/-! ## Hessenberg reduction, real Schur form and eigenvalues -/

/-- Hessenberg reduction `A = Q H Qᵀ` by Householder similarities (LAPACK `gehrd` and `orghr`):
for each column `j < n - 2`, the reflector `Pⱼ = householderMatrix vⱼ` acting on the rows
`j + 1, …, n - 1` zeroes column `j` below the first subdiagonal and is applied on both sides,
`H ← Pⱼ H Pⱼ`; then `Q = P₀ ⋯ Pₙ₋₃` is formed. `H` is upper Hessenberg (`IsUpperHessenberg`,
`Internal/Theory/Schur.lean`) and the entries below its first subdiagonal are exactly zero. Total: a column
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
`k` (`svdTruncate`, `Internal/Theory/SVD.lean`). For a converged SVD at `cfg.tol = 0` it is a best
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

end SciLeanReborn.LinearAlgebra
