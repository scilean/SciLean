# SciLeanReborn: public linear algebra API

Workflow-allowed-paths: SciLeanReborn/, SciLeanReborn.lean, SciLeanRebornTests/, SciLeanRebornTests.lean, README.md, COMPARISON.md, comparison.json, docs/, scripts/, ai/notes/
Workflow-allowed-escapes: sorry

## Status

Written 2026-10-08. **Start only after the fill plan (`ai/notes/scilean_reborn_fill_plan.md`,
PR #3) is merged into `master`.** This plan builds on its layout and on its linear algebra
support code.
It runs in parallel with the ODE plan (`ai/notes/scilean_reborn_ode_plan.md`). Both append to the same
places (root imports, `Examples.lean`, test registration, `plan_values.py`, `README.md`,
`design.md`, `comparison.json` and its generated files): keep additions local to the area's own entries so that the second PR merges with small conflicts, and do not treat
timings measured while the other plan runs as final.

`LinearAlgebra` exists only as support code for the other areas: `LinearAlgebra/Impl/LU.lean`
(dense LU with partial pivoting, triangular solves, failure by `Option`),
`LinearAlgebra/Impl/Tridiagonal.lean` (Thomas `solve`, cyclic `solveCyclic`),
`LinearAlgebra/Impl/Scalar.lean` (scalar helpers), and their `Spec/` proofs (`factor_spec`,
`mulVec_solve`, `solve_spec`, `solveCyclic_spec`). There is no base file: the fill plan left a
full linear algebra area for later (design §11 Q11). This plan gives the area a public API,
first as a reviewed skeleton (Phase 1), then fills it in, one topic per phase.

## Scope

Topics, each with a proposed shape (Phase 1 settles names and signatures):

1. **Gaussian elimination and LU**: LU with partial pivoting (`P A = L U`), solve, determinant;
   the existing `Impl.LinearAlgebra.LU` becomes public.
2. **Cholesky**: `A = L Lᵀ` for symmetric positive definite `A`, solve; failure exactly when
   `A` is not positive definite (at `ℝ`).
3. **Orthogonal matrices and QR**: Householder reflections and Givens rotations, `A = Q R`
   with `Q` orthogonal and `R` upper triangular, `Q` applied implicitly or formed.
4. **Least squares**: full rank by QR; rank deficient by SVD (minimum-norm solution).
5. **Schur's theorem and eigenvalues**: Schur's theorem in Theory; computed real Schur form
   by Hessenberg reduction and the shifted QR algorithm; eigenvalues from its diagonal blocks.
6. **Singular value decomposition**: `A = U Σ Vᵀ`, `U`, `V` orthogonal, `σ₁ ≥ … ≥ 0`.
7. **Krylov subspaces, Arnoldi and Lanczos**: orthonormal Krylov bases, the Arnoldi relation
   `A Vₖ = Vₖ₊₁ H̃ₖ`, Lanczos for symmetric `A` (tridiagonal `Tₖ`), Ritz values as eigenvalue
   approximations.
8. **Krylov solvers**: conjugate gradients for SPD systems, GMRES for general ones (others
   only if the review asks), preconditioners as operator arguments.

Out of scope unless the review adds them: sparse matrix formats, native BLAS/LAPACK kernels
(NumLean gap N9), complex matrices beyond what Schur's theorem needs, generalized
eigenproblems, matrix functions.

## Conventions

- The fill plan's **Layout** and **What every phase delivers** sections apply unchanged:
  base file delegates everything, `Theory/` is Mathlib only, `Impl/` is NumLean generic in
  `[RealModelOps R Rs]`, `Spec/` connects them at `ℝ`, proof tags, names (`<Ns>` is
  `LinearAlgebra`), tests against SciPy reference values, comparison table, Findings, and the
  general exit criterion.
- **References**: Golub and Van Loan, *Matrix Computations*; Trefethen and Bau, *Numerical
  Linear Algebra*; Demmel, *Applied Numerical Linear Algebra*; Higham, *Accuracy and Stability
  of Numerical Algorithms*; Saad, *Iterative Methods for Sparse Linear Systems* and *Numerical
  Methods for Large Eigenvalue Problems*.
- **API style settled for ODE on 2026-10-08**: write function types in full, no abbreviations
  for operator types; large problems get storage-free variants and in-place,
  destination-passing variants, and the pure variants are defined from the in-place ones so
  that their equality is definitional.
- **Exact arithmetic at `ℝ`.** Spec proves that the Impl at `ℝ` is the Theory recurrence, so
  exact-arithmetic theorems (finite termination of CG, the Arnoldi relation, `P A = L U`) hold
  for the implementation at `ℝ`. Floating-point accuracy is measured in tests and recorded in
  Findings, never stated as a theorem.
- Other areas' Impl keep calling `Impl.LinearAlgebra.LU` and `Tridiagonal`; their names and
  behaviour do not change.
- Before stating a Theory theorem, check Mathlib (Schur triangulation, spectral theorem,
  Gram–Schmidt, positive definite matrices) and reuse it instead of restating it.

## Phase 1: Public API skeleton

Written in the style of the existing base files and **stopped for review**: the phase ends with a
`decision` asking Tomáš to review the skeleton.

1. `SciLeanReborn/LinearAlgebra/Basic.lean`: the area's types: factorization structures (LU,
   Cholesky, QR, Schur, SVD), `Config`, `Status`, `Result` for the iterative methods.
2. `SciLeanReborn/LinearAlgebra.lean`: entry points for every topic of the Scope, matrices as
   `R^[I, J]`, Krylov methods matrix-free on operators `R^[I] → R^[I]`. Entry points with an
   existing Impl (LU, triangular, tridiagonal solves) delegate to it now; all others are `sorry`.
3. Specification theorems at `ℝ` for every entry point, each with its proof tag. At least:
   - LU: `P A = L U`, `L` unit lower, `U` upper triangular; `solve` gives `A x = b` when the
     factorization succeeds; partial pivoting fails only for singular `A`.
   - Cholesky: `A = L Lᵀ` with positive diagonal; it succeeds iff `A` is positive definite.
   - QR: `A = Q R`, `Qᵀ Q = 1`, `R` upper triangular; a Householder reflector is orthogonal and
     symmetric.
   - Least squares: the result minimizes `‖A x - b‖`; with full rank it is the unique minimizer;
     the SVD route returns the minimum-norm minimizer.
   - Schur: Schur's theorem in Theory; the computed form satisfies `A = Q T Qᵀ` with `Q`
     orthogonal and `T` quasi-upper-triangular on success; its eigenvalues are those of `A`.
   - SVD: `A = U Σ Vᵀ` with orthogonal `U`, `V` and ordered nonnegative `σ`; best rank-`k`
     approximation (Eckart–Young).
   - Arnoldi and Lanczos: orthonormal basis of the Krylov space `Kₖ(A, b)`, the Arnoldi
     relation, `Hₖ` tridiagonal for symmetric `A`, breakdown means an invariant subspace (Ritz
     values exact).
   - CG: in exact arithmetic `xₖ` minimizes the `A`-norm error over `x₀ + Kₖ`, termination in
     at most `n` steps, the condition-number convergence bound. GMRES: `xₖ` minimizes the
     residual over `x₀ + Kₖ`.
4. `Examples.lean`: one small example per topic at `Float`; a test scaffold.

Questions the phase answers in this note for the review (with a recommendation each):
factorizations as structures with accessors or as tuples; failure by `Option` or by `Status`;
real Schur form only, or complex scalars for eigenvalues; rectangular index types `I`, `J` and
how `Q` is represented (implicit reflectors or formed); which Krylov solvers beyond CG and
GMRES (MINRES, BiCGSTAB), restarts and preconditioners; in-place and storage-free variants for
the Krylov methods; performance targets given N9 (Lean loops, fine for `n ≲ 100`).

Exit criterion: the general one with `sorry` allowed in the new entry points and theorems; the
gate judges the skeleton against the existing base files for style; the phase ends with the
review `decision`. After the review, the remaining phases are revised to match the decided API.

## Phase 2: Direct methods: Gaussian elimination, LU, Cholesky, triangular solves

Theory: Gaussian elimination with partial pivoting as a recurrence, existence of `P A = L U`,
determinant from the factors; Cholesky existence and uniqueness for SPD matrices (Mathlib's
positive definiteness). Impl: the existing LU made public; Cholesky (outer-product or
row-oriented form, as the cited pseudocode); triangular solves. Spec: the base theorems.

## Phase 3: Orthogonal transformations, QR and full-rank least squares

Theory: Householder reflections and Givens rotations, existence of QR, least squares by QR
(normal equations, uniqueness with full rank). Impl: Householder QR with implicit `Q`, applying
`Qᵀ`, forming `Q`; least squares by QR. Spec: the base theorems.

## Phase 4: Schur's theorem and eigenvalues

Theory: Schur's theorem (from Mathlib if present), real Schur form, Hessenberg reduction by
similarity. Impl: Hessenberg reduction and the shifted QR algorithm (deflation, double shifts
for real matrices) with an iteration limit and a `Status`. Spec: the computed form is an
orthogonal similarity on success; convergence of the QR algorithm is `Proof: hard` at most.

## Phase 5: Singular value decomposition and rank-deficient least squares

Theory: existence of the SVD, Eckart–Young, minimum-norm least squares through the
pseudoinverse. Impl: Golub–Kahan bidiagonalization and implicit QR on the bidiagonal (or
one-sided Jacobi, as decided in Phase 1). Spec: the factorization identities on success.

## Phase 6: Krylov subspaces: Arnoldi, Lanczos, Ritz values

Theory: Krylov spaces, the Arnoldi relation, Lanczos as Arnoldi for symmetric `A`, Ritz
values and the breakdown theorem. Impl: Arnoldi with modified Gram–Schmidt, Lanczos with the
three-term recurrence (reorthogonalization as decided in Phase 1), eigenvalue approximation by
the eigenvalues of `Hₖ` or `Tₖ` (Phase 4's QR algorithm, or Phase 2's tridiagonal tools).

## Phase 7: Krylov solvers: conjugate gradients and GMRES

Theory: CG's optimality over `x₀ + Kₖ`, finite termination, the convergence bound; GMRES's
residual minimization. Impl: CG and preconditioned CG, GMRES with restarts, matrix-free on
operators, with the in-place variants decided in Phase 1. Spec: the base theorems at `ℝ`.

## Findings
