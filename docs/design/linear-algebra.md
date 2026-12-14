# Linear algebra: design

The `SciLean.LinearAlgebra` area: dense factorizations, least squares, eigenvalues and singular values, and
matrix-free Krylov methods, written once for a generic scalar, run at `Float` and proved at `ℝ`. The design shared by
all areas (layering, statement categories, scalars, the NumLean gaps `N<k>`) is in [overview.md](overview.md); this
document covers only what is particular to linear algebra.

## What the area offers

The umbrella `SciLean/LinearAlgebra.lean` has the "you want / use" table; each public file has a module docstring that
is the API reference.

| File | Contents |
|---|---|
| `SciLean/LinearAlgebra/Types.lean` | factorization structures, Krylov decompositions, `Config`, `KrylovConfig`, `Result` |
| `SciLean/LinearAlgebra/Direct.lean` | `LU`, triangular, tridiagonal (plain and cyclic) and `Cholesky` solves |
| `SciLean/LinearAlgebra/LeastSquares.lean` | Householder `QR` with implicit `Q`, `givens`, full-rank `lstsq` |
| `SciLean/LinearAlgebra/Eigen.lean` | `hessenberg`, `schur`, `Schur.eigenvalues`, `svd`, `SVD.truncate`, `lstsqMinNorm` |
| `SciLean/LinearAlgebra/Krylov.lean` | `arnoldi`, `lanczos`, `lanczosCoeffs`, the Ritz blocks and Ritz values |
| `SciLean/LinearAlgebra/Iterative.lean` | `cg`, `gmres` and their in-place forms `cgInPlace`, `gmresInPlace` |

Each of the five topic files has a `…Spec.lean` twin with the theorems. The implementation is under
`SciLean/LinearAlgebra/Internal/`: `Impl/` (generic code over `[RealModelOps R Rs]`), `Theory/` (the algorithms as
recurrences on Mathlib matrices and inner product spaces, Mathlib imports only) and `Spec/` (proofs that the `Impl` at
`ℝ` is the `Theory` recurrence). Every public definition and theorem is a one-line delegation to `Internal/`.

Other areas use the dense solvers: Newton for systems (`RootFinding`) and Newton optimization call `LU.factor`/`solve`,
the cubic splines and the compact finite-difference schemes call the tridiagonal solves, and the Poisson operators of
`FiniteDifferences` call `cg`.

## API decisions

- **Matrices are `R^[I, J]` over index types.** Rows and columns keep their index types; `Fin` and `ℕ` appear only for
  counts (the Krylov dimension `k`, `restart`). The tall factorizations (`QR`, `SVD`, `lstsq`) are meant for
  `nJ ≤ nI`; `QR.factor` and `svd` accept every shape, `lstsq` returns `none` for a wide matrix.
- **Factorizations are structures with packed storage and accessors.** `LU` holds the packed factors and the row
  permutation, `QR` the compact `geqrf` form (`qr`, `tau`) with an implicit `Q`. The unpacked matrices are formed only
  on request (`LU.lower`, `QR.q`, `QR.r`), and the status and iteration count of `Schur` and `SVD` travel with the
  factors. This is the form LAPACK computes and keeps the storage of the implementation.
- **`Q` stays implicit.** Least squares needs only `Qᵀ b`, which `applyQT` gives in `O(m n)`; forming `Q` costs
  `O(m n²)` time and `m n` storage. `QR.applyQT_eq_q` relates the two.
- **Failure: `Option` for direct methods, `Status` for iterative ones.** A direct factorization or solve (`LU.factor`,
  `Cholesky.factor`, `lstsq`, the tridiagonal solves) fails because of a property of the input and has no partial
  result, so it returns `none`. An iterative method (`schur`, `svd`, `cg`, `gmres`, `lstsqMinNorm`) always has a best
  iterate, and why it stopped (`converged`, `maxIter`, `breakdown`) is information, so it returns a `Status` with the
  result. No function panics.
- **Two option structures.** `Config` (`maxIter`, `tol`) serves `schur` and `svd`, where `maxIter = 0` selects a
  default (`30 n` QR steps, `30` sweeps) and `tol = 0` means exact at `ℝ`. `KrylovConfig` (`rtol := 1e-5`, `atol := 0`,
  `maxIter` without a default) serves `cg` and `gmres`. A general state type has no dimension, so the Krylov limit has
  no default; `KrylovConfig.ofDim n` gives `maxIter := 10 n`. The `rtol` default is SciPy's.
- **Krylov methods are matrix-free on any state type.** The operator is a function `A : X → X` on any `X` with
  NumLean's operation mixins (`AddGroupOps`, `SMul K X`, `Axpy K X`, `Inner K X`) and norm (`RNorm X R`): `R^[I]`,
  products, nested tensors, `Complex64^[I]`. Bases are `Array X` with a size proof, read by
  `Arnoldi.vec`/`Lanczos.vec`. The norm is `‖v‖₂`, which must be `√(re ⟪v, v⟫)` (`LawfulRNormInner` in the
  theorems). Rejected: computing it as `√(re (inner K v v))`, which needs no `RNorm` but fixes the kernel. On tensors
  NumLean computes `‖v‖₂²` as `re (inner K v v)` today, so both cost the same; with `RNorm`, a later dedicated kernel
  (no conjugation, one operand) needs no change here.
- **The inner-product scalar `K` is named at the call** (`cg (K := Float) …`, `gmres (K := Complex64) …`,
  `lanczos (R := Float) …`). `X` does not determine it and NumLean has no class that names it.
- **In-place forms define the pure ones.** `cgInPlace`/`gmresInPlace` take `A x y` writing `A x` into a solver-owned
  buffer `y`; `cg`/`gmres` are defined from them with buffer-ignoring operators, so `cgInPlace_eq` and
  `gmresInPlace_eq` hold by definition. Large problems need the in-place form, and both share one body.
- **A storage-free Lanczos.** `lanczosCoeffs` keeps only `α`, `β` and `steps` (memory `O(k)` beyond the recurrence),
  next to the basis-storing `lanczos`; both run the same step function, so their coefficients agree bit for bit.
- **Ritz values do not return the inner Schur status.** `Arnoldi.ritzValues : R^[k] × R^[k]` and
  `LanczosCoeffs.ritzValues : R^[k]` keep plain return types. Their theorems go through the public `ritzBlock`
  (size `ritzSize = min (steps + 1) k`) and take the status of `schur ritzBlock cfg` as a hypothesis; the docstrings
  tell the user to check it.
- **Preconditioners are operator arguments**, default none. GMRES preconditions on the right, so its stopping test
  stays on the true residual.
- **Counts are part of the contract.** `Result.residualNorm` is recomputed as `‖b - A x‖`; `matvecs` counts
  applications of `A`, not of `M`: `iterations + 2` for CG, `iterations + cycles + 1` for GMRES.

## Algorithm decisions

The cited sources are Golub–Van Loan, Trefethen–Bau, Demmel, Higham and Saad. Every `Impl` is written one function
per event (step, test, update), so that the `Theory` copy follows it definition by definition and the `Spec` proof is
a loop induction on top of kernel lemmas.

- **LU**: Gaussian elimination with partial pivoting, `P A = L U`. `LU.det` is the diagonal product times the sign of
  the permutation, from an `O(n²)` inversion count.
- **Cholesky**: the row-oriented (Cholesky–Banachiewicz) form, reading only the lower triangle; the statements assume
  a symmetric `A`. `Cholesky.solve` back-substitutes with `Lᵀ` in place on `L`, without a transposed copy.
- **Triangular solves** read only their triangle; `solveLowerTriangular … unitDiagonal` never reads the diagonal.
- **Tridiagonal**: the Thomas algorithm and a cyclic variant; the right-hand side may be any value type with flat
  storage (several right-hand sides as `R^[J]`).
- **QR**: Householder reflectors with the LAPACK `dgeqr2`/`dlarfg` conventions (`β = -sign(α) √(α² + s)` with
  `sign 0 = +1`, `τ = (β - α) / β`, the leading `1` of `v` implicit). A column already zero below the diagonal gets
  `τ = 0`, as does every `j ≥ min nI nJ`, so `QR.factor` is total with an orthogonal `Q` for every shape; the sign of
  the diagonal of `R` is not normalized. `QR.q` forms column `c` as `applyQ` of the unit vector `e_c`, sharing one
  kernel with `applyQ` (not the `dorg2r` backward accumulation), which makes its specification immediate.
- **Givens**: `r = m √((a/m)² + (b/m)²)` with `m = max(|a|, |b|)`, so `a²` does not overflow. GMRES on a complex `K`
  uses `givensK` (real cosine, complex sine), which reduces to `givens` at `ℝ`.
- **`lstsq`**: back substitution with `R` on the first `nJ` entries of `Qᵀ b`; `none` for a wide matrix or a
  (numerically) zero diagonal entry of `R`.
- **Eigenvalues**: Householder reduction to Hessenberg form, then the Francis double-shift QR iteration
  (`dlahqr`-style) on a window of unfinished rows, with deflation tested from the bottom, `lanv2` standardization of
  `2 × 2` blocks, and an exceptional shift after every `10` steps without deflation. The result is the real Schur form;
  `Schur.eigenvalues` reads `(re, im)` from its `1 × 1` and `2 × 2` blocks, conjugate pairs adjacent with the positive
  imaginary part first.
- **SVD**: one-sided Jacobi (Hestenes; LAPACK `gesvj` without preconditioning): row-cyclic pairs, Rutishauser
  rotations, stop after a sweep that rotates nothing, then `σⱼ = ‖wⱼ‖` with a stable descending sort. It is short,
  uses the same loops as the rest of the area, is accurate for small singular values, and keeps `A = U Σ Vᵀ` exactly at
  `ℝ` for every `tol`, so the tolerance relaxes only the orthogonality of `U`. `SVD.truncate` is the rank-`k` sum and
  `lstsqMinNorm` is `V Σ⁺ Uᵀ b` over the singular values above `rcond σ₀`.
- **Arnoldi**: modified Gram–Schmidt, one pass, no reorthogonalization. The Hessenberg matrix is kept as a flat
  `Vector K ((k + 1) * k)` during the recurrence and read into `K^[k + 1, k]` at the end (see N23 below).
- **Lanczos**: the three-term recurrence in Paige's ordering, no reorthogonalization. It is the recurrence the theorems
  are about and the only form that works without a stored basis. Ritz values of Lanczos are sorted ascending; those
  of Arnoldi follow `Schur.eigenvalues`.
- **CG**: preconditioned conjugate gradients (Saad, Alg. 9.1), buffers allocated once, vector updates by
  `Axpy.axpy`. The stopping test always precedes a breakdown test, so at `ℝ` a zero residual is `converged`, and the
  budget test precedes any application of `M`.
- **GMRES**: restarted GMRES with right preconditioning (Saad, Alg. 6.9 and 9.5), the Arnoldi step shared with
  `arnoldi`, Givens rotations of the Hessenberg column in place, back substitution in `K`. `restart = 0` means no
  restart (cycle length `cfg.maxIter`, allocated up front).

### Zero tests

Every test that guards a division or a breakdown compares with machine precision times a scale of the quantity,
`isTiny x scale := |x| ≤ machinePrec · scale` (`Internal/Impl/Scalar.lean`), never with `0` or a bare constant. At `ℝ`
`machinePrec = 0`, so the test is exactly `x = 0` (`isTiny_real`) and the `Spec` proofs need no extra hypothesis; at
`Float` it catches rounding-level pivots (`SciLeanTests/NearSingular.lean`). The scales are per site: `max |Aᵢⱼ|` for
LU, QR and `lstsq`; `|Aᵢᵢ|` for Cholesky; `|a| + |d|` for Schur deflation; `‖A vⱼ‖` for the Arnoldi, Lanczos and GMRES
breakdowns. A `NaN` counts as tiny, so the method stops instead of dividing by it. `machineEps` is a `noinline` copy of
`ROps.machinePrec`, because the inlined `Float` literal goes through a slow `Float.ofScientific` in every iteration.

CG takes the full scales (`‖p‖ ‖q‖`, `‖r‖ ‖z‖`) only at the first iteration; afterwards it scales by the previous
Rayleigh quotients of `M A` and `M`, which costs no inner product per iteration. Full scales each iteration were
measured at 1.39 times the run time of the CG benchmark.

The user tolerance `Config.tol` of `schur` and `svd` sits on top of this floor: with the default `0` the methods
converge at `Float` through the machine-precision test and are exact at `ℝ`.

## Scalars and complex scope

The dense methods are generic over a real scalar `[RealModelOps R Rs]` and cover `Float` and `ℝ` with one code path.
The eigenvalue algorithm stays real: the real Schur form with eigenvalues as `(re, im)`, not a complex Schur form.

The Krylov methods `cg`, `gmres` and `arnoldi` take `{K} [RCOps R K]`, real or complex; `lanczos`, `lanczosCoeffs`
and all Ritz values are real only (`K = R`). Complex `K` is implemented and tested (`Complex64^[I]` in
`SciLeanTests/LinearAlgebraGeneral.lean`, the Crank–Nicolson step of the Schrödinger example), but every theorem is at
`K := ℝ`: complex Krylov is tested, not proved. Complex Ritz values, complex Lanczos and a complex Schur form are not
offered.

`RCOps R K` carries no tensor storage for `K` (gap N23), so the Hessenberg matrix of Arnoldi and the rotation storage
of GMRES are `Vector K _`, marked `GAP(N23)`. Only the `Arnoldi.h : K^[k + 1, k]` result needs the three storage
binders `[HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK]`; `gmres` needs none.

## What is proved and what is tested

All theorems are at `ℝ`, in exact arithmetic, and the area has no `sorry` (checked with `grep`). Matrices are read
through `Tensor.matrixEquiv (K := ℝ)` as Mathlib matrices and vectors through `Tensor.linearEquivFun`; no `GetElem`
appears inside the arithmetic of a statement.

- **Direct** (`DirectSpec.lean`): `P A = L U` with the triangular shapes, `LU` succeeds iff `A` is invertible, the
  determinant, the triangular and tridiagonal solves (and existence for diagonally dominant systems), `A = L Lᵀ` and
  Cholesky succeeds iff `A` is positive definite.
- **QR and least squares** (`LeastSquaresSpec.lean`): `A = Q R` with `Q` orthogonal, the reflectors and `givens`,
  `lstsq` minimizes `‖A x - b‖`, succeeds iff `A` has full column rank, and is then the unique minimizer.
- **Eigen and SVD** (`EigenSpec.lean`): Schur's theorem in complex and real form on Mathlib matrices, `hessenberg_spec`;
  `schur_spec` bounds `‖Qᵀ A Q - T‖_F² ≤ 2 n² tol² ‖A‖_F²` for every status and `schur_spec_exact` gives `A = Q T Qᵀ`
  for `tol ≤ 0`; `schur_eigenvalues` (the computed values are the roots of the characteristic polynomial);
  `svd_spec`, the singular values equal Mathlib's `singularValues`, Eckart–Young in the spectral norm, the truncation
  is optimal, and `lstsqMinNorm` returns the minimum-norm minimizer. The exact claims need `tol ≤ 0` and `.converged`.
- **Krylov** (`KrylovSpec.lean`): orthonormality, span and the Arnoldi relation, breakdown means an invariant
  subspace, Lanczos equals Arnoldi for a symmetric operator, Ritz values are the eigenvalues of the Ritz block and
  exact after a breakdown.
- **Solvers** (`IterativeSpec.lean`): CG minimizes the energy-norm error over `x₀ + Kₖ`, terminates in at most
  `dim X` steps, and satisfies the condition-number bound `2 ((√κ - 1)/(√κ + 1))ᵏ` (`cg_error_le`, from Mathlib's
  Chebyshev polynomials). GMRES minimizes the residual over `x₀ + Kₖ` (`gmres_minimizes`) for `M = id` and a run
  without a restart.

The Krylov theorems are stated on a generic `X` at the level `Krylov` of `SciLean/Basic.lean`
(`NormedAddCommGroup`, `NormedSpace ℝ`, `Inner ℝ`, `AdjointSpace ℝ`, `Axpy ℝ`, `LawfulAxpy ℝ`), with sizes in
`‖x‖₂ = √⟪x, x⟫` (`RNorm X ℝ`, `LawfulRNormInner ℝ X`), not `‖·‖`, because Mathlib's
norm on a product is the max norm. The Mathlib-only `Theory` is applied at `WithLp 2 X` through the transport lemmas of
`Internal/Spec/L2.lean`; `WithLp` never appears in a public statement or an `Impl`.

Floating-point accuracy is measured, never stated: `SciLeanTests/LinearAlgebra.lean` checks the `Float` results
against SciPy and NumPy (reference values in `SciLeanTests/reference/plan_values.py`, NumPy models of the CG, GMRES,
Arnoldi and Lanczos recurrences for statuses and counts), `LinearAlgebraGeneral.lean` runs the Krylov methods at
products, nested tensors and `Complex64^[I]`, and `NearSingular.lean` checks the zero tests. Known `Float` effects,
documented in the docstrings: Lanczos and modified Gram–Schmidt Arnoldi/GMRES lose orthogonality as Ritz values or the
residual converge, so a converged eigenvalue can repeat among Lanczos Ritz values; `lstsq` and `LU.factor` decide rank
only numerically.

## Performance

There are no native factorization or Krylov kernels in NumLean (gap N9), so every method is a Lean loop over flat
storage, reading matrices at typed `Fin` pairs. The dense factorizations are meant for `n` up to about 100, where they
are several times slower than LAPACK. A Krylov iteration costs `O(n)` plus the operator and the preconditioner, with
memory `O(n)` (`O(m n)` for GMRES with cycle length `m`). The benchmarks against SciPy are
`SciLeanTests/bench/problems/linalg.*.json`.

## Rejected alternatives

- **Tuples of unpacked matrices** instead of factorization structures: they lose the packed storage and force forming
  `L`, `U`, `Q` even when only a solve is needed.
- **Always forming `Q`**: `O(m n²)` work and `m n` storage that least squares does not need.
- **A `Status` for direct methods**: there is no partial result to return, and `Option` is what the callers in other
  areas already match on.
- **A complex scalar for eigenvalues**: NumLean has no class that the real algorithms, their `ℝ` specifications and a
  complex scalar could share; the real Francis algorithm covers `Float` and `ℝ` with one code path. Schur's theorem is
  stated over `ℂ` as well, so a complex Schur form can be added without changing the real one.
- **Golub–Kahan bidiagonalization for the SVD**: faster for large `n`, but longer, with different loops, and not
  needed for `n ≲ 100`.
- **Reorthogonalization in Lanczos** (full or selective): it needs the stored basis, so it cannot apply to
  `lanczosCoeffs`, and it is not the recurrence the theorems state.
- **Left preconditioning in GMRES**: the stopping test would be on the preconditioned residual.
- **A dimension-based default for `KrylovConfig.maxIter`** (`0 ↦ 10 n`): a general state type has no dimension.
- **A nested tensor `R^[k + 1, I]` as the Krylov basis**: it fixes the state type to `R^[I]`; `Array X` works for any
  `X`.
- **Exact zero tests or bare thresholds such as `1e-12`**: exact tests miss rounding-level pivots at `Float`, and a
  bare threshold ignores the scale of the quantity.
- **`dorg2r`-style accumulation for `QR.q`**: a second kernel to prove, where `applyQ` on unit vectors reuses one.

## Open

- **Native kernels (N9).** Dense factorizations and Krylov building blocks as compiled NumLean kernels with model laws;
  until then the dense methods suit only small matrices.
- **Complex storage (N23).** A real-case instance of NumLean's `ComplexModelOps` (or real and complex twins) would
  remove the `Vector K` storage and the storage binders of `Arnoldi`.
- **Complex scope.** Proofs at `K := ℂ`; complex Ritz values, complex Lanczos and a complex Schur form.
- **Naming `K`.** Krylov calls name the inner-product scalar until NumLean has a class that determines it from `X`.
- **More Krylov methods.** MINRES, BiCGSTAB, LSQR and flexible GMRES; reorthogonalization as an option of `lanczos`
  and `arnoldi`.
- **Stronger GMRES theorem.** `gmres_minimizes` covers only `M = id` and a run without a restart.
- **CG breakdown scale.** The Rayleigh-quotient scales catch a quotient that falls by `1 / machinePrec` in one
  iteration, not one that falls slowly to the rounding level.
- **Ritz status.** Returning the inner Schur status with the Ritz values would change their return types.
- **Rounding bounds.** No theorem bounds the `Float` error of any method; accuracy is only tested.
- **Out of scope so far**: sparse direct solvers, matrix functions (`expm`, `logm`), structured matrices
  (Toeplitz, circulant), generalized eigenproblems.
