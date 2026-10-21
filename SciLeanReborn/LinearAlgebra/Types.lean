module

public import SciLeanReborn.Basic

/-!
# Linear algebra: shared types

The types shared by the `Impl` and `Spec` modules and re-exported by
`SciLeanReborn.LinearAlgebra`:

* factorizations: `LU`, `Cholesky`, `QR`, `Hessenberg`, `Schur`, `SVD`;
* Krylov decompositions on a general state type `X`: `Arnoldi`, `Lanczos` and the storage-free
  form `LanczosCoeffs`;
* the options and results of the iterative methods: `Config`, `KrylovConfig`, `Status`, `Result`.

Conventions. A matrix is `R^[I, J]` for index types `I` (rows) and `J` (columns), a vector is
`R^[I]`; `Fin`/`ℕ` sizes appear only for counts such as the Krylov dimension `k`. Factorizations
are structures with named fields, not tuples. Their fields are the packed storage of the
algorithms; the matrices they represent (`L`, `U`, `Q`, ...) are formed by the accessors of
`SciLeanReborn.LinearAlgebra`. Every entry point is total: failure is reported by the `Status`
of the result (iterative methods) or by `Option` (`LU`, `Cholesky`), never by an exception.
-/

@[expose] public section

namespace SciLeanReborn.LinearAlgebra

open NumLean

/-- A packed LU factorization `P A = L U`: `lu` holds the unit lower factor `L` strictly below
the diagonal and `U` on and above it; `perm` is the row permutation from partial pivoting, with
`(P A)[i, j] = A[perm[i], j]`. -/
structure LU (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- `L` (unit, strictly below the diagonal) and `U`, packed. -/
  lu : R^[I, I]
  /-- The row permutation from partial pivoting: `perm[i]` is the original row now at row `i`. -/
  perm : Vector (Fin nI) nI

/-- A Cholesky factorization `A = L Lᵀ` of a symmetric positive definite matrix `A`. Only the
lower triangle of `A` (the diagonal included) is read. -/
structure Cholesky (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- The lower triangular factor `L` with positive diagonal; the entries above the diagonal are
  zero (`l` is `L` itself, not packed). -/
  l : R^[I, I]

/-- A Householder QR factorization `A = Q R` of `A : R^[I, J]` in the compact form of LAPACK
`geqrf`. The intended case is a tall (or square) matrix, `nJ ≤ nI`. A wide matrix is also
accepted: only the first `nI` reflectors exist, `tau[j] = 0` (so `Hⱼ = 1`) for `j ≥ nI`, and `R`
is upper trapezoidal; the least-squares entry points require `nJ ≤ nI`. The orthogonal factor
`Q` is implicit: `Q = H₀ ⋯ Hₙ₋₁` with `n = nJ` and `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ`, a matrix of size
`nI × nI`; `SciLeanReborn.LinearAlgebra` has accessors that apply `Q` and `Qᵀ` to a vector and
form `Q` explicitly. -/
structure QR (R : Type) {Rs : Type} [RealModelOps R Rs] (I J : Type) {nI nJ : ℕ}
    [IndexType I nI] [IndexType J nJ] where
  /-- `R` on and above the diagonal; below the diagonal, the Householder vector `vⱼ` of the
  reflector `Hⱼ` in column `j`, whose leading entry `vⱼ[j] = 1` is implicit and whose entries
  above row `j` are zero. -/
  qr : R^[I, J]
  /-- The reflector scalars `τⱼ` of `Hⱼ = 1 - τⱼ vⱼ vⱼᵀ`; `τⱼ = 0` for the identity. -/
  tau : R^[J]

/-- A Hessenberg reduction `A = Q H Qᵀ` of a square matrix, with `Q` orthogonal and `H` upper
Hessenberg (`H[i, j] = 0` for `i > j + 1`); the first step of the Schur form. -/
structure Hessenberg (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- The orthogonal factor `Q`, formed explicitly. -/
  q : R^[I, I]
  /-- The upper Hessenberg factor `H`; the entries below the first subdiagonal are zero. -/
  h : R^[I, I]

/-- Why an iterative method stopped (`Schur`, `SVD`, and the Krylov solvers through `Result`). -/
inductive Status where
  /-- The stopping test passed. A lucky breakdown with zero residual is `converged`. -/
  | converged
  /-- `Config.maxIter` iterations without passing the stopping test. -/
  | maxIter
  /-- A zero or invalid denominator in a Krylov recurrence, e.g. `pᵀ A p ≤ 0` in CG. -/
  | breakdown
  deriving Repr, DecidableEq, Inhabited

/-- A real Schur decomposition `A = Q T Qᵀ` of a square matrix `A`, with `Q` orthogonal and `T`
quasi-upper-triangular: block upper triangular with `1 × 1` and `2 × 2` diagonal blocks, where
each `2 × 2` block has a pair of complex conjugate eigenvalues. Only the real form is computed;
there are no complex scalars. The eigenvalues of `A` are those of the diagonal blocks. The
equation `A = Q T Qᵀ` is exact only for the deflation threshold `Config.tol = 0`: with a positive
threshold, `T` is the Schur form of a nearby matrix (see `LinearAlgebra.schur_spec`). -/
structure Schur (R : Type) {Rs : Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] where
  /-- The orthogonal factor `Q`, formed explicitly. -/
  q : R^[I, I]
  /-- The quasi-upper-triangular factor `T`; the entries below the first subdiagonal are zero. -/
  t : R^[I, I]
  /-- `converged`, or `maxIter` if the QR iteration did not deflate within the budget (then
  `q` and `t` are the last iterate: `Q` is orthogonal and `T` upper Hessenberg, but `T` is not yet
  quasi-triangular). -/
  status : Status
  /-- Number of QR iterations (shifted QR steps) taken. -/
  iterations : ℕ

/-- A thin singular value decomposition `A = U Σ Vᵀ` of `A : R^[I, J]`, meant for `nJ ≤ nI`. A
wide matrix is factored by the same sweeps, with at least `nJ - nI` zero singular values and zero
columns of `U`; the SVD of `Aᵀ` with the factors swapped is cheaper. -/
structure SVD (R : Type) {Rs : Type} [RealModelOps R Rs] (I J : Type) {nI nJ : ℕ}
    [IndexType I nI] [IndexType J nJ] where
  /-- The left singular vectors as columns. A column with `σⱼ > 0` is a unit vector, and these
  columns are orthonormal on `converged` (exactly at `Config.tol = 0`, at `ℝ`); a column with
  `σⱼ = 0` is zero, so for a rank-deficient `A` only the first `rank A` columns are orthonormal
  and `Uᵀ U ≠ 1`. -/
  u : R^[I, J]
  /-- The singular values `σ₀ ≥ σ₁ ≥ ⋯ ≥ 0`, nonnegative and nonincreasing. -/
  sigma : R^[J]
  /-- The right singular vectors as columns: `V` is orthogonal. -/
  v : R^[J, J]
  /-- `converged`, or `maxIter` if the off-diagonal threshold `Config.tol` was not reached. -/
  status : Status
  /-- Number of sweeps (one-sided Jacobi sweeps over all column pairs). -/
  iterations : ℕ

/-- An Arnoldi decomposition of dimension `k`, started at a vector `b ≠ 0`: `A Vₖ = Vₖ₊₁ H̄ₖ`,
where `Vₖ` has the vectors `v₀ = b / ‖b‖, …, vₖ₋₁`, orthonormal for the inner product `⟪·, ·⟫` of
the state type `X` (conjugate-linear in the first argument) and its norm `‖v‖ = √(re ⟪v, v⟫)`. The
scalar `K` is that of the inner product (`K := R` for real vectors, `K := Complex64` over
`R := Float` for complex ones); the binders `{Ks Kc nK}` are the tensor storage of `K`, which
`h : K^[k + 1, k]` needs (GAP(N23)). Step `j` (`j < k`) computes column `j` of `H̄ₖ` from `A vⱼ`
and, unless it breaks down, the next vector `vⱼ₊₁`. After `steps` steps the recurrence has
produced `v₀, …, v_steps`, both without and with a breakdown:
* without a breakdown, `steps = k` and the vectors are `v₀, …, vₖ`;
* with a breakdown at step `steps < k`, `h[steps + 1, steps] = 0`: `A v_steps` lies in the span
  of `v₀, …, v_steps`, which is then an invariant subspace (the Krylov space `K_{steps+1}`).
  Column `steps` of `h` still holds the coefficients of `A v_steps`; the vectors of `basis` after
  `steps` and the columns of `h` after `steps` are zero.
For `b = 0` everything is zero and `steps = 0`. -/
structure Arnoldi (K X : Type) {Ks Kc : Type} {nK : ℕ} [HasDefaultFlatRepr K Ks]
    [ArrayType Ks Kc] [HasFlatRepr K Ks nK] (k : ℕ) where
  /-- The basis vectors `v₀, …, vₖ`: entry `j` is `vⱼ` for `j ≤ steps` and zero after. -/
  basis : Array X
  /-- There are `k + 1` of them. -/
  basis_size : basis.size = k + 1
  /-- The upper Hessenberg matrix `H̄ₖ` of size `(k + 1) × k`: column `j` holds the coefficients
  of `A vⱼ = ∑ᵢ≤ⱼ₊₁ h[i, j] vᵢ`, with `h[i, j] = ⟪vᵢ, A vⱼ⟫` for `i ≤ j` (after the earlier
  projections) and the real `h[j + 1, j] = ‖wⱼ‖`, the norm of the new vector before
  normalization. -/
  h : K^[k + 1, k]
  /-- Number of steps that produced a new vector, `steps ≤ k`; `steps < k` iff the recurrence
  broke down, at step `steps`. -/
  steps : ℕ

/-- The coefficients of a Lanczos decomposition of dimension `k` of a symmetric matrix, without
the basis: the storage-free form of `Lanczos`, with memory `O(k)` for the result and `O(n)` for
the recurrence. The tridiagonal matrix `Tₖ` has diagonal `alpha[0..k)` and sub/superdiagonal
`beta[0..k-1)`, and the recurrence is `A vⱼ = βⱼ₋₁ vⱼ₋₁ + αⱼ vⱼ + βⱼ vⱼ₊₁` with
`αⱼ = vⱼᵀ A vⱼ`; `beta[k - 1]` is the norm of the last residual vector (the coupling to `v_k`)
and is not part of `Tₖ`. -/
structure LanczosCoeffs (R : Type) {Rs : Type} [RealModelOps R Rs] (k : ℕ) where
  /-- The diagonal `αⱼ`; zero after index `steps` (`α_steps` is computed also at a
  breakdown). -/
  alpha : R^[k]
  /-- The off-diagonal `βⱼ`; zero from index `steps` on (`β_steps = 0` is the breakdown). -/
  beta : R^[k]
  /-- Number of steps that produced a new vector, `steps ≤ k`, as in `Arnoldi.steps`;
  `steps < k` iff the recurrence broke down at step `steps` (`β_steps = 0`: an invariant
  subspace, and the Ritz values of the leading `(steps + 1) × (steps + 1)` block of `Tₖ` are
  exact eigenvalues). -/
  steps : ℕ

/-- A Lanczos decomposition `A Vₖ = Vₖ₊₁ T̄ₖ` of dimension `k` of a symmetric (real) operator `A`
on a state type `X` with a real inner product: the coefficients of `LanczosCoeffs` together with
the basis. There is a second structure rather than an optional basis, so that the storage-free form
has no basis field at all and the types say which form a function returns. -/
structure Lanczos (R : Type) {Rs : Type} [RealModelOps R Rs] (X : Type) (k : ℕ) extends
    LanczosCoeffs R k where
  /-- The basis vectors `v₀, …, vₖ`: entry `j` is `vⱼ` for `j ≤ steps` and zero after, as in
  `Arnoldi.basis`. -/
  basis : Array X
  /-- There are `k + 1` of them. -/
  basis_size : basis.size = k + 1

/-- Tolerances and the iteration limit of the iterative methods `Schur` and `SVD`. Each field says
which methods read it; the others ignore it. The Krylov solvers `cg` and `gmres` take a
`KrylovConfig` instead, so no method reads `rtol` and `atol` any more; the structure keeps its
shape (generalization plan, settled 4). -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Relative tolerance of a residual test `‖b - A x‖ ≤ max (rtol * ‖b‖) atol` (SciPy default);
  read by no method (the Krylov solvers take `KrylovConfig.rtol`). -/
  rtol : R := 1e-5
  /-- Absolute tolerance of the residual test above (SciPy default); read by no method (the
  Krylov solvers take `KrylovConfig.atol`). -/
  atol : R := 0
  /-- Maximum number of iterations: shifted QR iterations of `Schur`, or sweeps of `SVD`. `0`
  selects a default that depends on the size `n` of the problem: `30 * n` for `Schur` and `30`
  for `SVD`. -/
  maxIter : ℕ := 0
  /-- The deflation threshold of the QR algorithm in `Schur` (a subdiagonal entry `t[i+1, i]`
  is set to zero when `|t[i+1, i]| ≤ tol * (|t[i, i]| + |t[i+1, i+1]|)`, see
  `LinearAlgebra.schur`) and the off-diagonal threshold of the `SVD` sweeps (a column pair
  `wᵢ, wⱼ` is rotated only when `|wᵢᵀ wⱼ| > tol ‖wᵢ‖ ‖wⱼ‖`, see `LinearAlgebra.svd`). At `ℝ`,
  `tol = 0` means exact. -/
  tol : R := 0

/-- Tolerances and the iteration limit of the Krylov solvers `cg` and `gmres`: the stopping test
is `‖b - A x‖ ≤ max (rtol * ‖b‖) atol`; `maxIter` is the number of CG steps or GMRES steps
(without restarts) and has no default, since a general state type `X` has no dimension. -/
structure KrylovConfig (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Relative tolerance of the residual test (SciPy default). -/
  rtol : R := 1e-5
  /-- Absolute tolerance of the residual test (SciPy default). -/
  atol : R := 0
  /-- Maximum number of iterations; no default. -/
  maxIter : ℕ

/-- The configuration of the former default at dimension `n`: `maxIter := 10 * n`, SciPy's
tolerances. -/
def KrylovConfig.ofDim {R Rs : Type} [RealModelOps R Rs] (n : ℕ) : KrylovConfig R :=
  { maxIter := 10 * n }

/-- The result of a Krylov solver. `X` is any state type. -/
structure Result (R X : Type) where
  /-- The computed solution (or the last iterate). -/
  x : X
  /-- The recomputed residual norm `‖b - A x‖` at the returned `x`, not the value that the
  recurrence tracks. -/
  residualNorm : R
  /-- Why the solver stopped. -/
  status : Status
  /-- Number of iterations taken. -/
  iterations : ℕ
  /-- Number of applications of the operator `A`, including those for the initial and the final
  residual. Applications of a preconditioner are not counted. -/
  matvecs : ℕ

/-- Whether the solver reports success. -/
def Result.converged {R X : Type} (r : Result R X) : Bool := r.status = .converged

end SciLeanReborn.LinearAlgebra
