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

**State after Phase 1 (2026-10-08):** the public API skeleton exists and the owner has reviewed
and merged it (review PR #7), accepting the recommendations for Q1–Q9 below. The API is
`LinearAlgebra/Basic.lean` (types), `LinearAlgebra.lean` (entry points and theorems) and the
Mathlib-only `LinearAlgebra/Theory/{Householder,Schur,SVD,Krylov}.lean` (definitions only).
Phases 2–7 replace the `sorry` bodies and prove the `sorry` theorems; the base files are the
contract and change only by a `decision`. Before Phase 1, `LinearAlgebra` was only support code
for the other areas: `LinearAlgebra/Impl/LU.lean`
(dense LU with partial pivoting, triangular solves, failure by `Option`),
`LinearAlgebra/Impl/Tridiagonal.lean` (Thomas `solve`, cyclic `solveCyclic`),
`LinearAlgebra/Impl/Scalar.lean` (scalar helpers), and their `Spec/` proofs (`factor_spec`,
`mulVec_solve`, `solve_spec`, `solveCyclic_spec`). The fill plan left a full linear algebra area
for later (design §11 Q11). This plan gave the area a public API, first as a reviewed skeleton
(Phase 1, done), and fills it in, one topic per phase.

**State after Phase 2:** the direct methods are complete. `LU` (`factor`, `solve`, `lower`, `upper`,
`det`, `rowPerm`), `solveUpperTriangular`, `solveLowerTriangular`, the tridiagonal solves and
`Cholesky` (`factor`, `solve`) are implemented, and all their theorems are proved without
`sorry`, with `Theory/LU.lean` and `Theory/Cholesky.lean` (Mathlib only). The `linalg.lu`,
`linalg.tridiag` and `linalg.cholesky` comparison rows are `done`, and there is a `linalg.lu`
benchmark. Phases 3–7 still have `sorry` bodies and theorems.

**State after Phase 3:** orthogonal transformations and full-rank least squares are complete.
`QR` (`factor` in compact `geqrf` form with `tau` and an implicit `Q`, wide input allowed,
`applyQT`, `applyQ`, `q`, `r`), `givens` and `lstsq` (`none` for wide or exactly rank-deficient
`R`) are implemented, and the ten base theorems (`householderMatrix_transpose`,
`householderMatrix_orthogonal`, `QR.factor_spec`, `QR.applyQ_applyQT`, `QR.applyQT_norm`,
`QR.applyQT_eq_q`, `givens_spec`, `lstsq_isMin`, `lstsq_isSome_iff`, `lstsq_unique`) are
one-line delegations without `sorry`, with `Theory/QR.lean` and `Theory/LeastSquares.lean`
(Mathlib only). The `linalg.qr` comparison row is updated and there is a `linalg.qr` benchmark.
Phases 4–7 still have `sorry` bodies and theorems.

**State after Phase 4:** the Schur form and the eigenvalues are complete. `hessenberg` (Householder
similarities, `Q` formed explicitly), `schur` (Francis double-shift QR with deflation, `lanv2`,
exceptional shifts, an iteration limit and a `Status`) and `Schur.eigenvalues` (`(re, im)` from the
blocks) are implemented, and the base theorems `hessenberg_spec`, `schur_spec`, `schur_spec_exact`
and `schur_eigenvalues` are one-line delegations without `sorry`, with `Theory/Hessenberg.lean`,
`Theory/Rotation.lean`, `Theory/Francis.lean`, `Theory/QRAlgorithm.lean` and the extended
`Theory/Schur.lean` (Mathlib only). `schur_theorem` and `schur_theorem_real` are stated and left
`sorry` (`Proof: hard`). The `linalg.eigen` comparison row is `done` and there is a `linalg.eigen`
benchmark. Phases 5–7 still have `sorry` bodies and theorems.

**State after Phase 5:** the SVD and minimum-norm least squares are complete. `svd` (one-sided
Jacobi, thin, any shape, stable descending sort, a `Status` and the sweep count), `SVD.truncate`
and `lstsqMinNorm` are implemented, and the seven base theorems `svd_spec`,
`IsSVD.sigma_eq_singularValues`, `svd_sigma_eq_singularValues`, `eckart_young`,
`SVD.truncate_spec`, `SVD.truncate_isMin` and `lstsqMinNorm_spec` are one-line delegations
without `sorry`, with `Theory/Jacobi.lean`, `Theory/JacobiFinish.lean`, `Theory/EckartYoung.lean`,
`Theory/MinNorm.lean` and the extended `Theory/SVD.lean` and `Theory/LeastSquares.lean` (Mathlib
only); no `Proof: hard` theorem is left `sorry`. `Examples.svd` and `Examples.lineFitMinNorm` are
computable. The `linalg.svd` comparison row is `done` and there is a `linalg.svd` benchmark.
Phases 6–7 still have `sorry` bodies and theorems.

**State after Phase 6:** the Krylov subspaces and the Ritz values are complete. `arnoldi`
(modified Gram–Schmidt, one pass, exact breakdown test), `lanczos` (Paige's ordering) and the
storage-free `lanczosCoeffs` (same coefficients bit for bit), `Arnoldi.ritzBlock`,
`LanczosCoeffs.ritzBlock`, `Arnoldi.ritzValues` and `LanczosCoeffs.ritzValues` (through `schur`) are
implemented, and the eleven base theorems `arnoldi_orthonormal`, `arnoldi_span`,
`arnoldi_relation`, `arnoldi_breakdown`, `lanczos_eq_arnoldi`, `Arnoldi.ritzValues_spec`,
`LanczosCoeffs.ritzValues_spec`, `Arnoldi.ritzValues_charpoly`, `LanczosCoeffs.ritzValues_charpoly`,
`Arnoldi.ritzValues_exact_of_breakdown` and `Lanczos.ritzValues_exact_of_breakdown` are one-line
delegations without `sorry`, with `Theory/Arnoldi.lean`, `Theory/Lanczos.lean`,
`Theory/Ritz.lean` and the extended `Theory/Krylov.lean` (Mathlib only); no `Proof: hard` theorem
is left `sorry`. `Examples.ritzValues` is computable. The `linalg.eigen-iterative` comparison row
is `done` and there is a `linalg.eigen-iterative` benchmark. Phase 7 still has `sorry` bodies and
theorems (the Krylov solvers `cgInPlace`, `gmresInPlace` and their theorems).

**State after Phase 7:** the Krylov solvers are complete and the plan is done. `cgInPlace`
(preconditioned CG on in-place operators, buffers `x, r, z, p, q`, `matvecs = iterations + 2`) and
`gmresInPlace` (restarted GMRES with right preconditioning, modified Gram–Schmidt, Givens
rotations, `matvecs = iterations + cycles + 1`) are implemented, `cg` and `gmres` are defined from
them, and `cgInPlace_eq`, `gmresInPlace_eq`, `cg_minimizes`, `cg_finite_termination`,
`cg_error_le` and `gmres_minimizes` are proved (one-line delegations without `sorry`; `#print
axioms` shows only `propext`, `Classical.choice` and `Quot.sound`), with `Theory/CG.lean`,
`Theory/Chebyshev.lean`, `Theory/CGBound.lean` and `Theory/GMRES.lean` (Mathlib only), `Impl/CG.lean`,
`Impl/GMRES.lean`, `Spec/CG.lean` and `Spec/GMRES.lean`. No `Proof: hard` theorem of the phase is
left `sorry` (`cg_error_le` was proved from Mathlib's Chebyshev polynomials); the only `sorry`
left in the area are the two `Proof: hard` Schur theorems of Phase 4. `Examples.cgLaplacian` and
`Examples.gmresConvection` are computable. The `linalg.iterative` comparison row is `done` and there
is a `linalg.iterative` benchmark.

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
- **Zero tests and NumLean gap N18** (owner guidance, 2026-10-08). NumLean cannot yet give
  generic code machine precision times a scale, so zero tests that guard a division or a
  breakdown (pivots, the Cholesky diagonal, Householder and Givens norms, Lanczos/Arnoldi
  breakdown, CG/GMRES denominators, step-size or error ratios) stay exact (`req`, the `ℝ`
  behaviour of the future fix) and are each marked `-- GAP(N18): <the scale it should use>`,
  e.g. `|pivot| ≤ machinePrec · ‖A‖`. Never compare with a bare constant like `1e-12`. Exact tests
  that are correct as exact (point identity, empty interval, exact node hit) are not marked.
  A new gap starts at N19. Every implementation in Phases 2–7 follows this; the area is
  refactored around the NumLean field once it exists. The Phase 1 marks are in `LinearAlgebra.lean`,
  `Impl/LU.lean` and `Impl/Tridiagonal.lean`.
- Before stating a Theory theorem, check Mathlib (Schur triangulation, spectral theorem,
  Gram–Schmidt, positive definite matrices) and reuse it instead of restating it.

## Phase 1: Public API skeleton [done]

Done. Written in the style of the existing base files and stopped for review; the owner has
reviewed and merged it (PR #7). All four items below exist.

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
Met: the owner reviewed and merged the skeleton (PR #7), and Phases 2–7 below were revised to
match the decided API.

### Skeleton: settled details and questions for the review

The skeleton is `LinearAlgebra/Basic.lean` (types), `LinearAlgebra.lean` (entry points and
theorems), and the Mathlib-only `LinearAlgebra/Theory/{Householder,Schur,SVD,Krylov}.lean`
(definitions, no theorems). The owner reviewed and accepted it (PR #7); Q1–Q9 below are decided
as recommended. The review also kept the Ritz-value return types (see the settled details).

Settled by the planner:

- The public `LU` structure moved from `Impl` to `Basic.lean` as `SciLeanReborn.LinearAlgebra.LU`;
  `Impl.LinearAlgebra.LU` is an `abbrev` of it, so `RootFinding`, `Optimization`, their `Spec`
  files and the tests did not change.
- Shapes: matrices are `R^[I, J]` with index types; the tall factorizations (`QR`, `SVD`,
  `lstsq`) are meant for `nJ ≤ nI`; `Fin` and `ℕ` appear only for counts (the Krylov dimension
  `k`, `restart`). `QR.factor` accepts a wide matrix (`tau j = 0` for `j ≥ nI`), `svd` accepts every
  shape, `lstsq` returns `none` for `nJ > nI`.
- The Schur and SVD theorems have a backward-error form: `Qᵀ A Q - T` and `A - U Σ Vᵀ` are
  bounded in terms of `cfg.tol`, and the exact identities (`A = Q T Qᵀ`, `IsSVD`, Eckart–Young,
  the minimum-norm solution) are claimed only at `tol ≤ 0` and `converged`. The statement that
  only the deflated subdiagonal entries of `Qᵀ A Q - T` are nonzero is false, because the later QR
  steps spread a deflated entry (see the docstring of `schur_spec`).
- Zero tests that guard a division or a breakdown (pivots, the Cholesky diagonal, Householder
  and Givens norms, Jacobi and `rcond` tests, Arnoldi/Lanczos breakdown, the CG and GMRES
  denominators) are exact tests, each marked `GAP(N18)` with the scale it should use.
- The Ritz values keep their return types (`Arnoldi.ritzValues : R^[k] × R^[k]`,
  `LanczosCoeffs.ritzValues : R^[k]`) and do not return the status of the inner `schur`. Their
  specification goes through the public accessors `Arnoldi.ritzBlock` and
  `LanczosCoeffs.ritzBlock` (the leading `m × m` block, `m = ritzSize = min (steps + 1) k`):
  `ritzValues_spec` says that the first `m` entries are the eigenvalues of `schur ritzBlock cfg`
  (sorted, for Lanczos), `ritzValues_charpoly` that they are the roots of the block's
  characteristic polynomial when `cfg.tol ≤ 0` and `(schur ritzBlock cfg).status = .converged`
  (the hypothesis states the status that the entry point drops), and
  `Arnoldi.ritzValues_exact_of_breakdown` / `Lanczos.ritzValues_exact_of_breakdown` that after a
  breakdown they are eigenvalues of `A` (the plan's "Ritz values exact"). The review kept
  these return types: `ritzValues` does not return the Schur status, and the theorems take it as a
  hypothesis. Returning the `Status` with the values (as Q2 does for the iterative methods) would
  change the return type and `Examples.ritzValues`; it is only a possible later change and needs
  a `decision`. Phase 6 implements the current types.
- Already delegating: `LU.factor`, `LU.solve`, `solveUpperTriangular` (through the new
  `Impl.LinearAlgebra.LU.solveUpperTriangular`), `solveTridiagonal`, `solveCyclicTridiagonal`;
  `LU.rowPerm`, `Arnoldi.vec`, `Lanczos.vec`, `cg` and `gmres` (defined from the in-place forms)
  have bodies. Every other entry point is `sorry`.
- Theorems that already hold by one term or a short proof: `LU.mulVec_solve`, the tridiagonal
  `_spec` and `_isSome_of_dominant` theorems (from `Spec.LinearAlgebra.Tridiagonal`),
  `solveUpperTriangular_spec`, `cgInPlace_eq` and `gmresInPlace_eq`. The others are `sorry` with
  a proof tag; `Cholesky.factor_isSome_iff`, `schur_theorem`, `schur_theorem_real` and
  `cg_error_le` were tagged `Proof: hard` (Phase 2 proved `Cholesky.factor_isSome_iff`; the
  other three remain).

Questions answered by the review (each with options; the recommendation is the decision):

- **Q1. Factorizations: structures with accessors, or tuples?** Options: (a) structures with
  packed storage (`LU`, `Cholesky`, `QR`, `Hessenberg`, `Schur`, `SVD`) and accessors that unpack
  (`LU.lower`, `QR.q`, `QR.r`); (b) tuples of the unpacked matrices. *Recommendation:* (a). It is
  the form LAPACK computes (`getrf`, `geqrf`), it keeps the storage of the Impl, the status and
  the iteration count travel with the factors, and the unpacked matrices are formed only when
  asked for.
- **Q2. Failure: `Option` or `Status`?** *Recommendation:* `Option` for the direct factorizations
  and solves (`LU.factor`, `Cholesky.factor`, `lstsq`, the tridiagonal solves), as the existing
  LU does: failure is a property of the input (a zero pivot, a non-positive pivot, a rank
  deficient `R`) and there is no partial result. `Status` for the iterative methods (`schur`,
  `svd`, `cg`, `gmres`, `lstsqMinNorm`), where there is always a best iterate and the reason for
  stopping (`converged`, `maxIter`, `breakdown`) is information.
- **Q3. Real Schur form only, or complex scalars?** Options: (a) real Schur form, with
  eigenvalues as `(re, im)` vectors read from the `1 × 1` and `2 × 2` blocks (`Schur.eigenvalues`);
  (b) a complex scalar type. *Recommendation:* (a). All the generic code is over a real scalar
  `[RealModelOps R Rs]` (NumLean has `Complex64` types, but no class that the area's algorithms
  and their `ℝ` specifications could share with `R`), the real algorithm (Francis double shift)
  stays in `R`, and `Float` and `ℝ` are covered by the same code. Schur's theorem is stated in both forms in `Theory` (`schur_theorem` over `ℂ`,
  `schur_theorem_real`), so (b) can be added later without changing (a).
- **Q4. Rectangular index types, and how is `Q` represented?** Options: (a) implicit reflectors
  (`QR.qr`, `QR.tau`) with `applyQ`/`applyQT` in `O(m n)` and a thin `q` formed on request;
  (b) always form `Q`. *Recommendation:* (a), with the index types `I`, `J` and `nJ ≤ nI` for the
  tall case. Least squares needs only `Qᵀ b`, and forming `Q` costs `O(m n²)` and `m n` storage.
  The link between the two is `QR.applyQT_eq_q` (first `nJ` entries through `Fin.castLE`).
- **Q5. Which Krylov solvers, restarts and preconditioners?** *Recommendation:* CG (with an SPD
  preconditioner) and GMRES(restart) with right preconditioning now, which is what the skeleton
  has (`cg`, `gmres`; the preconditioner is an argument, default none). Right preconditioning
  keeps the stopping test on the true residual. MINRES, BiCGSTAB, LSQR and flexible variants
  only if asked.
- **Q6. In-place and storage-free variants.** The skeleton has `cgInPlace` and `gmresInPlace`
  (the operator `A x y` writes into a solver-owned buffer, as `ODE.solveFinalInPlace`; the pure
  `cg`, `gmres` are defined from them, so the equalities are definitional) and the storage-free
  `lanczosCoeffs` (`LanczosCoeffs`: only `α`, `β`, `steps`, memory `O(k)`, next to the
  storing `lanczos`). *Recommendation:* keep all three. They are the form large problems need,
  and CG and GMRES use one body.
- **Q7. Performance targets (N9).** There are no native kernels: Lean loops over flat storage.
  *Recommendation:* dense factorizations (LU, Cholesky, QR, Schur, SVD) for `n ≲ 100`, within a
  small factor of a naive C triple loop; a Krylov iteration costs `O(n)` plus the operator and
  the preconditioner, with memory `O(n)` (`O(restart · n)` for GMRES). Native LAPACK-style
  kernels stay NumLean gap N9.
- **Q8. SVD algorithm (left to Phase 1 by Phase 5).** Options: (a) one-sided Jacobi (Hestenes);
  (b) Golub–Kahan bidiagonalization with implicit QR. *Recommendation:* (a), which the skeleton
  documents (row-cyclic pairs, the stopping test `|wᵢᵀwⱼ| ≤ tol‖wᵢ‖‖wⱼ‖`, 30 sweeps by default):
  it is short, has the same loops as the rest of the area, is accurate for small singular values,
  and its factorization `A = U Σ Vᵀ` holds for every `tol`. It is slower than (b) for large
  `n`, which does not matter for `n ≲ 100`.
- **Q9. Lanczos reorthogonalization (left to Phase 1 by Phase 6).** Options: (a) none; (b) full
  reorthogonalization against the stored basis; (c) selective. *Recommendation:* (a) now, with an
  exact breakdown test: it is the three-term recurrence of the theorems and the only form that
  works storage-free (`lanczosCoeffs`). The loss of orthogonality is a numerical effect, so the
  theorems hold at `ℝ`; (b) can be added as an option of `lanczos` (it needs the basis). *Phase 6 implemented (a)*; its Findings
  have the measured loss of orthogonality.

Conventions fixed by the skeleton, which Phases 2–7 keep:

- Theorem statements go through `matrixEquiv` / `finvecEquiv`; no `GetElem` inside arithmetic.
  Nested tensors (bases) are read through the `Arnoldi.vec` / `Lanczos.vec` accessors.
- Stopping tests of the iterative methods are the exact formulas in the docstrings (Schur
  deflation, Jacobi `|wᵢᵀwⱼ| ≤ tol‖wᵢ‖‖wⱼ‖`, CG/GMRES `‖r‖ ≤ max (rtol ‖b‖) atol`);
  `maxIter = 0` selects `10n` (CG, GMRES), `30n` (Schur), 30 sweeps (SVD); `Result.residualNorm`
  is recomputed and `matvecs` counts applications of `A`, not of the preconditioner.
- Krylov indexing: `steps` counts the steps that produced a new vector, so `v₀ … v_steps` exist;
  a breakdown at `steps < k` means `h[steps+1, steps] = 0`; rows and columns after `steps` are 0.
- `cgInPlace_eq` and `gmresInPlace_eq` are proved at a general `R`; their `#print axioms` shows
  `sorryAx` only because the bodies of `cgInPlace` and `gmresInPlace` are `sorry`. Phase 7 removed
  it (the bodies are implemented; `#print axioms` shows only `propext`, `Classical.choice`,
  `Quot.sound`).
- `Proof: hard` theorems: `schur_theorem`, `schur_theorem_real`, `cg_error_le` (and
  `Cholesky.factor_isSome_iff`, proved in Phase 2); they may stay `sorry` with the plan's reason
  if the phase cannot prove them.

The remaining phases (2 to 7) below were revised after the review to match this API: each
phase implements the `sorry` bodies of its topic in `Impl/`, states the algorithm in `Theory/`,
proves the topic's `sorry` theorems in `Spec/`, makes the base theorems one-line delegations,
adds the tests against SciPy values (the scaffold is `SciLeanRebornTests/LinearAlgebra.lean`,
with `runBase` for the base names), and updates `Examples.lean` (the `noncomputable` examples
become computable), the comparison row and Findings.

## Phase 2: Direct methods: Gaussian elimination, LU, Cholesky, triangular solves [done]

All of this is done (see the settled details below). The original scope:

Already done before the phase: `LU` is public (`Basic.lean`), and `LU.factor`, `LU.solve`, `LU.rowPerm`,
`solveUpperTriangular`, `solveTridiagonal`, `solveCyclicTridiagonal` delegate, with
`LU.mulVec_solve`, the tridiagonal theorems and `solveUpperTriangular_spec` proved.
Done in the phase (were `sorry`): `LU.lower`, `LU.upper`, `LU.det`, `solveLowerTriangular`, `Cholesky.factor`,
`Cholesky.solve`; theorems `LU.factor_spec`, `LU.factor_isSome_iff`, `LU.det_eq`,
`solveLowerTriangular_spec`, `solveLowerTriangular_unit_spec`, `Cholesky.factor_spec`,
`Cholesky.factor_isSome_iff` (tagged hard, proved), `Cholesky.mulVec_solve`. Theory: Gaussian elimination with
partial pivoting as a recurrence, existence of `P A = L U`, determinant from the factors;
Cholesky existence and uniqueness for SPD matrices (Mathlib's positive definiteness); the
Cholesky statements assume a symmetric `A` (`factor` reads the lower triangle). Impl: Cholesky
(outer-product or row-oriented form, as the cited pseudocode, the pivot test marked `GAP(N18)`),
lower-triangular solves. Spec: the base theorems.

### Phase 2: settled details

- File layout: `Theory/LU.lean`, `Theory/Cholesky.lean` (Mathlib only), `Impl/Cholesky.lean`,
  `Spec/Triangular.lean`, `Spec/Cholesky.lean`; `Impl/LU.lean` and `Spec/LU.lean` are extended.
- The packed Spec theorem of the old `LU.factor_spec` is renamed
  `Spec.LinearAlgebra.LU.factor_spec_packed`; `Spec.LinearAlgebra.LU.factor_spec` states the base
  theorem with `LU.lower` and `LU.upper`. The Spec LU loop is proved through the Theory recurrence.
- `LU.det` takes the sign of the row permutation by an inversion count, `O(n²)`, and multiplies the
  diagonal of `U`.
- `Cholesky.factor` is the row-oriented (dot-product) form; the pivot test is marked `GAP(N18)`.
- `Cholesky.solve` does forward substitution with `L`, then back substitution with `Lᵀ` in place
  on `L`, without a transposed copy.
- `Cholesky.factor_isSome_iff` turned out routine and is proved (its proof tag is `routine`; the
  Phase 1 notes above that call it hard are superseded); no `Proof: hard` theorem of this phase is
  left `sorry`.
- Theory (Mathlib only):
  - `Theory/LU.lean` has `factorLoop piv fuel k M σ` (swap, `eliminate`, `none` on a zero pivot),
    the invariant `Inv A k M σ` with `inv_zero`, `inv_step`, `inv_final`, `factorLoop_spec` (any
    `piv` with `k ≤ piv M k`) and `factorLoop_spec_of_partialPivot`, `exists_pivot_of_isUnit`,
    `factorLoop_isSome_of_isUnit`, `exists_lu` and `det_eq_of_lu`.
  - `Theory/Cholesky.lean` has `pivot`, `RowsInv A L m` (the row formulas), `posDef_of_factor`,
    `factor_of_rowsInv`, `rowsInv_of_factor`, `factor_unique`, `pivot_pos_of_posDef`, `chol` and
    `exists_factor`.
- Spec: the Impl LU loop is shown to follow the Theory recurrence (`FactorInv` is Theory's `Inv`
  of the flat state read as a matrix, with `rmap perm` as the row map), so no invariant algebra is
  duplicated. `Cholesky.factor_spec_symmLower` holds for any `A` (the factor is that of the
  symmetric matrix built from the lower triangle); `Cholesky.factor_spec` is the symmetric case.
  Two-variable `for_all_fast` loops use a different NumLean instance and are tied to the plain loop
  by `forAllIn'_rco_mprod`.
- Triangular solves: `solveLowerTriangular L b unitDiagonal` is `solveLower` on `⟨L, id⟩` when the
  flag is set (the diagonal is never read) and the in-place `solveLowerDiag` otherwise; the entries
  above the diagonal are never read.
- `Cholesky.factor` reads only `j ≤ i` and returns `L` with zeros above the diagonal.
- Tests compare with SciPy (`lu`, `det`, `solve_triangular`, `cholesky`, `cho_solve`) with the
  tolerances stated at each check; `plan_values.py` holds the values. Benchmark `linalg.lu`
  (100×100, `Float`): Lean is about 33× slower than SciPy's LAPACK (N9).
- Stale base texts: see the Findings below.

**Findings (Phase 2).** No `Proof: hard` theorem is left `sorry`: `Cholesky.factor_isSome_iff`
(tagged hard) is proved and now tagged `routine`. GAPs used: N18 for the exact LU pivot test and
the Cholesky pivot test `rle pivot 0` (design §12 lists the Cholesky site) and N9 for performance;
no new gap was added. Timings of benchmark `linalg.lu` (100×100, diagonal 20, off-diagonal
`1/(1+|i-j|)`, `b_i = i+1`, 100 repetitions, each call including the matrix construction): Lean
`Float` median 11.9 ms (min 8.0 ms); SciPy 1.16.2 `lu_factor`/`lu_solve` median 0.357 ms (min
0.348 ms); Lean is about 33× slower (N9). They were measured while the ODE plan may have been
running, so they are not final (see Status). Measured `Float` accuracy (never a theorem): benchmark
error 5.7e-14 against NumPy; 50×50 `max |L U - P A|` within 1e-12; 50×50 `det` within relative
1e-10 of NumPy; 50×50 lower triangular residual within 1e-12, and 1e-9 for the unit-diagonal
variant (garbage on the diagonal); 50×50 Cholesky `max |L Lᵀ - A|` within 1e-12 and the
`Cholesky.solve` residual within 1e-12 (SciPy reaches 1.1e-14); the 3×3 dyadic cases match SciPy
exactly at 1e-15/1e-14. Awkward base API and open questions for Tomáš: two base texts are stale and
need a base-file `decision` to refresh: the `LU.factor_spec` docstring ("once `LU.lower` and
`LU.upper` are implemented") and the 'Skeleton for review' paragraph of the module docstring of
`LinearAlgebra.lean`. The Higham §10.1 Algorithm 10.2 citation in `Impl/Cholesky.lean` was written
from memory and is unchecked (step s7).

## Phase 3: Orthogonal transformations, QR and full-rank least squares [done]

All of this is done (see the settled details below). The original scope: `Theory/Householder.lean`
had `householderMatrix v = 1 - (2 / v·v) • vecMulVec v v`. Done in the phase (were `sorry`):
`QR.factor` (compact `geqrf` form, `tau`, implicit `Q`; wide input allowed), `QR.applyQT`,
`QR.applyQ`, `QR.q` (thin), `QR.r`, `givens` (`r ≥ 0`, `(1, 0)` at `a = b = 0`), `lstsq` (`none`
for `nJ > nI`); theorems `householderMatrix_transpose`, `householderMatrix_orthogonal`,
`QR.factor_spec`, `QR.applyQ_applyQT`, `QR.applyQT_norm` (both for `QR.factor A`),
`QR.applyQT_eq_q`, `givens_spec`, `lstsq_isMin`, `lstsq_isSome_iff`, `lstsq_unique`. Theory:
existence of QR, least squares by QR (normal equations, uniqueness with full rank). Impl:
Householder QR with implicit `Q`, applying `Qᵀ`, forming `Q`; least squares by QR; the
zero-column, `r = 0` and zero-diagonal tests keep their `GAP(N18)` marks. Spec: the base
theorems.

### Phase 3: settled details

- File layout: `Theory/Householder.lean` (extended with the general reflector `1 - τ v vᵀ`),
  `Theory/QR.lean`, `Theory/LeastSquares.lean` (Mathlib only), `Impl/QR.lean`, `Impl/Givens.lean`,
  `Spec/QR.lean`, `Spec/Givens.lean`, `Spec/LeastSquares.lean`; `Spec/Norm.lean` is extended with
  `norm_sq_eq_dotProduct`. `Impl/QR.lean` imports `Impl/LU.lean` (for `solveUpperTriangular`).
- Conventions (`Impl/QR.lean`, LAPACK `dgeqr2`/`dlarfg`): `β = -sign(α) √(α² + s)` with `sign 0 = +1`
  (`α = 0` gives `-√…`), `τⱼ = (β - α) / β`, `vⱼ = (1, a[j+1.., j] / (α - β))`, the diagonal becomes
  `β`. A column that is exactly zero below the diagonal changes nothing, `τⱼ = 0` and the diagonal
  keeps its sign. `τⱼ = 0` for `j ≥ min nI nJ`, so a wide matrix is accepted and `QR.factor` is
  total with an orthogonal `Q` for every shape. `applyQT`/`applyQ` never test `τ` for zero.
- `QR.q` forms column `c < nI` as `applyQ` of the unit vector `e_c` (shared kernel, helpers
  `unitVec` and `setColumn`), not by the `dorg2r` backward accumulation on an identity buffer; this
  makes `Spec.matrixEquiv_q` (`q = Q * E`) immediate; it does redundant work for the reflectors `j > c`, which leave `e_c` unchanged.
  Columns `c ≥ nI` (wide `f`) are zero.
- `QR.r` is built with `Tensor.ofFn` over a flat index and reads `i ≤ j`, `i < nI`.
  `lstsq` is `none` for `nI < nJ` and for an exactly zero diagonal entry of `R`
  (`hasZeroDiag`, `GAP(N18)`), otherwise `LU.solveUpperTriangular (r f) c` with `c` the first `nJ`
  entries of `applyQT f b` (no new back substitution).
- `givens` computes `r = m √((a/m)² + (b/m)²)` with `m = max(|a|, |b|)` (no overflow of `a²`, `b²`
  for `1e300`); `m = 0` gives `(1, 0)` (`GAP(N18)`).
- Theory recurrence: `qrStep`/`qrLoop` on packed matrices, the invariant `Inv A k M τ`
  (`A = qAcc M τ k * rPart k M`, the τ condition for `j < k`, and `τ j = 0` for `j ≥ k`),
  `qAcc`, `qAccT`, `qTail`, `qAcc_orthogonal`, `inv_final` and `inv_final_thin`, `exists_qr`. The
  per-column algebra is `houseBeta`, `houseTau`, `houseVec` with `houseTau_orth` and
  `reflector_house_mulVec`. Least squares: `normal_of_qr`, `isMin_of_normal`,
  `eq_of_normal_of_injective`, `injective_iff_diag_ne_zero`, `not_injective_of_lt`.
- Spec route: the Impl loop is shown to follow the Theory recurrence on flat storage
  (`subColumnSq_eq`, `reflectorDot_eq`, `ent_scaleColumn`, `ent_reflectorUpdate`, `mat_step`,
  `stepLoop_eq`, `factor_inv`), the vector kernels follow the reflector products
  (`vec_applyQTLoop`, `vec_applyQLoop`), `matrixEquiv_q`/`matrixEquiv_r` read the thin `Q` and `R`,
  and the base theorems are assembled from these (`factor_spec`, `applyQ_applyQT`, `applyQT_norm`,
  `applyQT_eq_q`, `lstsq_isMin`, `lstsq_isSome_iff`, `lstsq_unique`). `applyQT_eq_q` and
  `matrixEquiv_q` hold for every `f`, `matrixEquiv_q` without the hypothesis `nJ ≤ nI`.
- Theory/Householder: `reflector`, `reflector_transpose` (no hypothesis on `τ`), `reflector_orthogonal`; `householderMatrix` is `reflector (2 / v·v) v`.
- Tests compare with SciPy (`qr` raw, full and economic) and NumPy (`lstsq`); `plan_values.py`
  holds the values. Benchmark `linalg.qr` (200×50 `lstsq`, `Float`).

**Findings (Phase 3).** No `Proof: hard` theorem is left `sorry`; all ten base theorems of the
topic are routine and `#print axioms` shows only propext, Classical.choice and Quot.sound. GAPs
used: N18 (the QR zero-column test `req s 0`, the Givens test `max(|a|, |b|) = 0`, the `lstsq`
diagonal test; listed in design §12), N9 (flat Lean loops) and N11 (flat indices); no new gap.
Collinear nonzero columns give a rounding-level nonzero `R` diagonal at `Float`, so `lstsq`
returns `some` of a meaningless solution instead of `none` (N18; the test is not asserted).
Timings of benchmark `linalg.qr` (200×50, diagonal 10, off-diagonal `1/(1+|i-j|)`, `b_i = i+1`,
100 repetitions, each call including the matrix construction), several runs on a shared machine
(load average 6.5 to 7.2): Lean `Float` median 5.1 to 12.6 ms (min 4.9 to 11.4 ms), SciPy 1.16.2
`qr(mode='economic')` plus `solve_triangular` median 0.44 ms (min 0.40 ms), error 5.7e-14 for
both; Lean is about 11 to 28 times slower than LAPACK (N9). The timings are noisy because other
work runs on the machine. Measured `Float` accuracy (never a theorem): 4×3 and 3×3 `qr`/`tau`/`R`
within 1e-14 and 1e-12 of SciPy; 50×30 `max |Q R - A|` and `max |Qᵀ Q - I|` within 1e-13, round
trips and `|‖Qᵀ b‖ - ‖b‖|` within 1e-12, sums of `qr`, `tau`, `R` within relative 1e-10; 50×10
`lstsq` within 1e-12 of NumPy and `max |Aᵀ (A x - b)|` within 1e-12 (NumPy 9.7e-15). Awkward base
API and open questions for Tomáš: three base texts are stale and need a base-file `decision`:
(1) the `GAP(N18)` comment of `QR.factor` names `‖A[j.., j]‖`, while the docstring and the Impl
test the entries strictly below the diagonal (`‖A[j+1.., j]‖`, exactly zero); (2) the base proof
sketches that the Spec proved differently (`lstsq_isMin` goes through the normal equations,
`lstsq_unique` through `eq_of_normal_of_injective`, `QR.applyQ_applyQT` through the orthogonality
of `qAcc`, not the `Householder` lemmas one by one); (3) the 'Skeleton for review' paragraph of the
module docstring of `LinearAlgebra.lean`.

## Phase 4: Schur's theorem and eigenvalues [done]

All of this is done except the two `Proof: hard` theorems (see the settled details below, and the
Findings). The original scope: `Theory/Schur.lean` has `IsUpperHessenberg` and `IsQuasiUpperTriangular` (Mathlib has no
Hessenberg shape or matrix triangularization). Done in the phase (were `sorry`): `hessenberg`, `schur`
(Francis double shift, the deflation test `t[i+1,i] = 0 ∨ |t[i+1,i]| ≤ cfg.tol (|t[i,i]| +
|t[i+1,i+1]|)`, `lanv2` for `2 × 2` blocks), `Schur.eigenvalues` (conjugate pairs adjacent,
positive imaginary part first); theorems `schur_theorem` (over `ℂ`, hard), `schur_theorem_real`
(hard), `hessenberg_spec`, `schur_spec` (Frobenius backward-error bound; `Qᵀ A Q - T` is not
supported on the deflated entries), `schur_spec_exact` (`tol ≤ 0`), `schur_eigenvalues`. Impl:
Hessenberg reduction and the shifted QR algorithm with an iteration limit and a `Status`.
Spec: the computed form is an orthogonal similarity; convergence of the QR algorithm is
`Proof: hard` at most. The Ritz values of Phase 6 use `schur`.

### Phase 4: settled details

- File layout: `Theory/Hessenberg.lean`, `Theory/Rotation.lean`, `Theory/Francis.lean`,
  `Theory/QRAlgorithm.lean` (Mathlib only; `Theory/Schur.lean` extended with the block reading and
  the characteristic polynomial), `Impl/Hessenberg.lean` (imports `Impl/QR.lean`), `Impl/Schur.lean`
  (imports `Impl/Hessenberg.lean` and `Impl/Givens.lean`), `Spec/Hessenberg.lean` (imports
  `Spec/QR.lean`) and `Spec/Schur.lean` (imports `Spec/Hessenberg.lean`, `Spec/Givens.lean`). The
  route is Impl → Theory mirror (`hessStep`/`hessLoop`, `lanv2T`, `francisStepT`, `schurT`, one
  definition per Impl function, formula by formula) → Spec (the kernels at `ℝ` are the mirrors, the
  loops follow by induction) → base delegation; the base statements are unchanged.
- `Impl/Hessenberg.lean` (imports `Impl/QR.lean` for `QR.flatIdx`): flat row-major `n × n`
  storage, `for_all_fast` loops, no allocation in inner loops, `abbrev Hessenberg R I`.
- Shared kernels in `Impl.LinearAlgebra.Hessenberg` (reused by `schur`): `reflectRows n k0 k1 h v τ a`
  applies `1 - τ v vᵀ` from the left: for every column `c < n`, `w = Σ_{i∈[k0,k1)} v[i] a[i, c]`,
  then `a[i, c] -= τ w v[i]`; `reflectCols` from the right: for every row `r < n`,
  `w = Σ_{i∈[k0,k1)} a[r, i] v[i]`, then `a[r, i] -= τ w v[i]`. `v` is read only on `[k0, k1)`.
  Both act on full rows and columns, with no skipped ranges, so at `ℝ` each is exactly a matrix
  product, with no zero-pattern hypothesis.
- Column step `Hessenberg.step n j (hj : j + 2 < n) a q v`: pivot `p = j + 1`, `α = a[p, j]`,
  `s = Σ_{i>p} a[i, j]²`. `s = 0` (`req`, `GAP(N18)`) changes nothing (`Pⱼ = 1`). Otherwise the
  `dlarfg` conventions of `QR.step` (`β = -sign(α) √(α² + s)`, `sign 0 = +1`, `τ = (β - α)/β`,
  `v[p] = 1`, `v[i] = a[i, j]/(α - β)` for `i > p`); then in this order `a := reflectRows p n v τ a`,
  the write `a[p, j] := β`, `a[i, j] := 0` for `i > p` (the exact values of the left product at `ℝ`;
  it must come after `reflectRows`), `a := reflectCols p n v τ a`, `q := reflectCols p n v τ q`.
  The Householder vector lives in a work vector `v : R^[n]` passed through the steps (zero at the
  start, entries outside `[p, n)` stale and never read).
- `Hessenberg.reduce n a q v` runs the columns `j < n - 2` from `q = 1` (`Hessenberg.identity`) and
  is the flat core `schur` reuses; `hessenberg A` reindexes to flat storage, calls `reduce` and
  reindexes back. `n ≤ 2` gives `H = A`, `Q = 1`.
- Tests: `scipy.linalg.hessenberg(A, calc_q=True)` (`dgehrd`/`dorghr`, the same `dlarfg` signs): `H`
  and `Q` agree entry by entry (5×5 generic, 5×5 with a zero column), 1×1, 2×2, and a 50×50
  matrix (identities, sums). Values in `reference/plan_values.py`.
- `Theory/Hessenberg.lean`: `hessStep` mirrors `Hessenberg.step` formula by formula (reflector `P` of
  the column at the pivot `p = j + 1`, `P * H`, the write of column `j` from `p` down, `· * P`,
  `Q * P`), `hessLoop` runs the columns `j + 2 < n`; the write is a no-op (`writeCol_noop`), so a
  step is `(P * H * P, Q * P)`. The invariant `HessInv A k H Q` (`Qᵀ Q = 1`, `A = Q H Qᵀ`, zeros
  below the subdiagonal in the columns `< k`) gives `hessLoop_final` and `exists_hessenberg`.
- `Spec/Hessenberg.lean`: `mat_reflectRows`/`mat_reflectCols` hold for every `τ`, `v`, `a` (the
  Theory reflector of `vecOn k0 k1 v`); `mat_step` is `hessStep` (the buffer `v` is not part of
  the statement: only its entries on `[p, n)` are read, and `setVector` rewrites them each step);
  `reduce_eq` is `hessLoop … (n - 2)`; `Spec.LinearAlgebra.hessenberg_spec` is the base statement,
  from `hessLoop_final`. The three-variable loop uses `forAllIn'_rco_result₃`.
- Stale base text for the Findings: the `GAP(N18)` comment of the base `hessenberg` (in
  `LinearAlgebra.lean`) names `‖A[j+1.., j]‖`, while the docstring and the Impl test the entries
  below the subdiagonal, `‖A[j+2.., j]‖` (`Σ_{i>p} a[i, j]²` with `p = j + 1`). A base-file
  `decision` fixes the text; the Impl and its test carry the correct mark.
- `Impl/Schur.lean` (imports `Impl/Hessenberg.lean` and `Impl/Givens.lean`): `Schur.eigenvalues`
  reads `(re, im)` from the blocks of the flat copy of `s.t` through `Schur.eigenvaluesFlat`, a
  `for_all_fast` loop with a skip flag over the rows: a `2 × 2` block at row `i` when `i + 1 < n`
  and `t[i+1, i] ≠ 0` (`req`: an exact test by design, since `schur` writes exact zeros; not a
  GAP(N18) site), else `(t[i,i], 0)`. A block `[[a, b], [c, d]]`: `p = (a - d)/2`, `δ = p² + b c`,
  `mid = (a + d)/2`; `δ < 0` gives `(mid, √(-δ))` then `(mid, -√(-δ))`, `δ ≥ 0` gives
  `(mid + √δ, 0)` then `(mid - √δ, 0)` (NumPy lists the smaller real eigenvalue first). Tested on
  hand-made `Schur` values against `numpy.linalg.eigvals`. `Examples.schurEigenvalues` stayed
  `noncomputable` until `schur` was implemented (s8).
- QR algorithm kernels in `Impl/Schur.lean`, namespace `Impl.LinearAlgebra.Schur`, on flat
  row-major `n × n` storage. Rotations: `G` is the identity with the block `[[cs, -sn], [sn, cs]]`
  at `i, i + 1`; `rotateRows n i hi cs sn a` is `Gᵀ a` (for every column,
  `(xᵢ, xᵢ₊₁) ← (cs xᵢ + sn xᵢ₊₁, cs xᵢ₊₁ - sn xᵢ)`), `rotateCols` is `a G` (the same formula on
  the columns `i, i + 1` of every row).
- `lanv2 n i hi t q` returns `(Gᵀ T G, Q G)` at `ℝ` for the block `[[a, b], [c, d]]` at `i, i + 1`,
  `p = (a - d)/2`, `δ = p² + b c`. The `if` is `rlt δ 0` (complex) first, `GAP(N18)`. Real
  (`δ ≥ 0`): `z = p + sign(p) √δ` (`sign 0 = +1`), `(cs, sn) = givens z c`, rotate the rows and
  columns of `t` (rows first), write `t[i+1, i] := 0`, then rotate the columns of `q`. Complex:
  `req a d` changes nothing; otherwise `σ = b + c`, `τ = m √((σ/m)² + ((a - d)/m)²)` with
  `m = max(|σ|, |a - d|)` (`> 0`), `cs = √((1 + |σ|/τ)/2)`, `sn = -(p/(τ cs)) sign(σ)`
  (`sign 0 = +1`); rotate `t` (rows, columns) and `q`, then `t[i,i] = t[i+1,i+1] := ` the mean of
  the rotated diagonal. It assumes `c ≠ 0` and does not test it (the caller does). These are
  the `dlanv2` decisions and rotations, without its intermediate cases (`c = 0`, `b = 0`, a
  second rotation for `δ ≈ 0`): `scipy.linalg.schur(B, output='real')` of a 2×2 matrix is
  `dlanv2` (`dlahqr` does no QR step for `n = 2`), and `T` and `Z` agree to `1e-14`.
- `francisStep n lo hi (h : lo + 3 ≤ hi ∧ hi ≤ n) exc t q v` returns `(t, q, v)`. The shift data
  `(s, p)` are read from the input `t`, with the exceptional shift `h = 0.75 w + t[m,m]`,
  `s = h + h`, `p = h² + 0.4375 w²`. The first column `(x₀, y₀, z₀)` is GVL 7.5.1. The loop
  `k ∈ [lo, hi - 1)` calls `bulge`, which reads `(x, y, z)` from column `k - 1` for `k > lo`
  (`z = 0` for `r = 2`, at `k = hi - 2`) and calls `chase n k r h write x y z t q v`. `chase`
  tests `req (y² + z²) 0` (`GAP(N18)`, nothing changes), then uses the `dlarfg` signs of
  `Hessenberg.step`, writes `v` at `[k, k + r)`, and does `reflectRows`, then `setBulge n (k-1) k r β`
  (only for `write`, i.e. `k > lo`: `β` at row `k`, zeros at rows `(k, k + r)` of column `k - 1`),
  then `reflectCols` on `t`, then `reflectCols` on `q`. All on full rows and columns, so entries
  outside the window that are exactly zero stay exactly zero at `Float` too.
- Tests (`checkSchurKernels`, Impl only): `lanv2` against SciPy on four generic 2×2 blocks (both
  signs of `p` and `σ`), an already standard block (unchanged, exactly), and two 4×4 cases (block
  at rows 1, 2, with `Q` orthogonal: the full `G4ᵀ T4 G4` and `Q4 G4`, references from SciPy's
  `Z`). Francis steps on two 6×6 upper Hessenberg matrices, on the full window: the similarity
  (`1e-12`), the orthogonality (`1e-13`) and the exact zeros are checked after every step. `F1`
  deflates a complex pair (`t[4,3] < 1e-12` within 10 steps, the trailing block's eigenvalues
  equal to NumPy's to `1e-12`), and `F2` a real eigenvalue (`t[5,4]`). The same is checked with
  exceptional shifts at some steps.
- `schur` control flow (`Impl/Schur.lean`, each event its own function for the Theory mirror).
  `Schur.State R n`: `t`, `q`, `v`, the window `lo ≤ hi ≤ n` (proofs `hlo`, `hhi` in the
  structure; `hi` is the number of unfinished leading rows), `its`, `kdefl`, `conv`. Start:
  `(H, Q)` of `Hessenberg.reduce` (the core of `hessenberg`), `v = 0`, `[0, n)`, `its = kdefl = 0`,
  `conv = false`; `maxIt = Schur.maxIters n cfg.maxIter` (`30 n` for `0`).
  - `negligible tol a c d = req c 0 || rle |c| (tol (|a| + |d|))` (the base `GAP(N18)` comment is
    repeated there); `deflationIndex` scans `i = hi - 2` down to `lo` (a `for_all_fast` loop over
    `j`, `i = hi - 2 - j`, keeping the first hit) and returns `Option {i // lo ≤ i ∧ i + 2 ≤ hi}`;
    `scan` writes `t[i+1, i] := 0`, `lo := i + 1`, `kdefl := 0` (nothing if `none`).
  - `finishBlock`: `hi := lo`, `lo := 0`, `kdefl := 0`. `finishPair s (h : s.hi - s.lo = 2)`:
    `lanv2` at row `lo` (`t[lo+1, lo] ≠ 0` there, since the scan did not deflate it), then
    `finishBlock`.
  - `inner tol fuel s` (fuel `n + 1`): `scan`; `hi = 0` returns; `hi - lo = 1` → `finishBlock` and
    recurse; `hi - lo = 2` → `finishPair` and recurse; otherwise return.
  - `qrStep s (h : s.lo + 3 ≤ s.hi)`: `francisStep` with `exc = decide (0 < kdefl ∧ kdefl % 10 = 0)`,
    then `its + 1`, `kdefl + 1`.
  - `outer tol maxIt fuel s` (fuel `maxIt + 1`): `inner … (n + 1)`; `hi = 0` → return with
    `conv := true`; `its = maxIt` → return; `lo + 3 ≤ hi` → `qrStep` and recurse; else return
    (unreachable). `iterate n tol maxIt t q` starts it; `schur A cfg` reindexes and sets
    `status = if conv then converged else maxIter`, `iterations = its`. The base `schur` is
    `Impl.LinearAlgebra.schur A cfg`.
  - The structure fields are destructured before the arrays are updated, so `t`, `q`, `v` stay
    unique (no copies).
- `schur` tests (Impl and base, `tol = 2.220446049250313e-16`): convergence, the measured
  iteration counts, `Q T Qᵀ = A` and `Qᵀ Q = I`, exact quasi-triangular shape, and sorted
  eigenvalues against `numpy.linalg.eigvals`; the cyclic permutation needs the exceptional shift
  (without it, a NumPy model of the iteration does not converge in `90` steps). `Examples.schur`
  converges with the default `tol = 0` in 0 steps (exact zeros); at `Float`, `tol = 0` does not
  deflate a generic matrix until an entry underflows to an exact `0`, which depends on rounding
  (the real 3×3 test matrix converges in 11 steps instead of 1, tested; a NumPy model runs it to
  `maxIter`); see the Findings for what happens on larger matrices.
- `Theory/Rotation.lean` (Mathlib only; namespace `Theory.LinearAlgebra.Schur`): `rotAt n i cs sn`
  is the identity with `[[cs, -sn], [sn, cs]]` at rows and columns `i, i + 1` (the identity if
  `i + 1 ≥ n`), `Gᵀ * M` and `M * G` are the entries of `rotateRows`/`rotateCols`
  (`rotAt_transpose_mul_apply`, `mul_rotAt_apply`), `blockOf_rotConj` the `2 × 2` product inside the
  block, and `rotConj_isUpperHessenberg` (hypotheses `T[i, i-1] = 0`, `T[i+2, i+1] = 0`) with
  `rotConj_zero_left`/`rotConj_zero_right`/`rotConj_subdiag_unchanged`. `frobSq` with `frobSq_conj`
  and the triangle inequality for `√frobSq`. `lanv2T` mirrors `Schur.lanv2` formula by formula
  (`blockDisc`, `scaledNorm`, `givensT` through `Real.sqrt`); `lanv2T_real` (`(z, c)` is an
  eigenvector, the rotated `(i+1, i)` entry is exactly `0`) and `lanv2T_complex` (`cs² + sn² = 1`,
  equal rotated diagonal entries) make both exact writes no-ops: `lanv2T_eq_conj` says
  `lanv2T T Q i = (Gᵀ T G, Q G)` for an orthogonal `G`, the real branch needing `T[i+1, i] ≠ 0`.
- `Theory/Francis.lean` (namespace `Theory.LinearAlgebra.Schur`; imports `Theory/QR`,
  `Theory/Rotation`, `Theory/Schur`; no NumLean, no `sorry`): `bulgeVec n k x y z` (the vector at
  rows `k, k+1, k+2`), `chaseT` (mirror of `chase`: `belowSq (bulgeVec …) k = 0` changes nothing;
  else `P * T`, the write of column `k - 1` on rows `[k, k + r)` when `write ∧ 0 < k`, `· * P`,
  `Q * P`, with `P = reflector (houseTau u k) (houseVec u k)`), `bulgeT` (mirror of `bulge`),
  `chaseLoop … k` (state after the loop indices `< k`; an index `j` runs `bulgeT` iff
  `lo ≤ j ∧ j + 2 ≤ hi`, so the Spec loop induction starts at `lo` with
  `chaseLoop_of_le`), `francisStepT` (shift data with `|·|` and the literals `0.75`, `0.4375`, the
  first column, `chaseLoop … (hi - 1)`). The proofs hold for every first column:
  `chaseRefl` is the reflector (`chaseRefl_orth`), `chaseT_eq` the write no-op (needs column
  `k - 1` equal to `bulgeVec` from row `k` down), `ChaseInv lo hi k T` the bulge invariant
  (`InBulge`: `(k+1, k-1)`, `(k+2, k-1)`, `(k+2, k)` for `k > lo` in rows `< hi`, plus
  `T[lo, lo-1] = T[hi, hi-1] = 0`), `chaseInv_conj` its preservation (pure index reasoning through
  the support lemmas `reflector_mul_apply_out`, `mul_reflector_apply_out`,
  `reflector_mul_apply_colZero`, `mul_reflector_apply_rowZero`), `chaseLoop_spec`,
  `francisStepT_similar` (`∃ P, Pᵀ P = 1 ∧ francisStepT = (Pᵀ T P, Q P)`) and `francisStep_spec`
  (upper Hessenberg, the two boundary entries `0`, subdiagonal entries with `p + 1 < lo` or
  `p ≥ hi` unchanged), for an upper Hessenberg `T` with the two boundary entries `0`.
- `Theory/QRAlgorithm.lean` (namespace `Theory.LinearAlgebra.Schur`; imports `Theory/Francis` and
  `Theory/Hessenberg`; no NumLean, no `sorry`): `QRState n` (`T`, `Q`, `lo`, `hi`, `its`, `kdefl`,
  `conv : Bool`; no work vector, no proof fields), `ent T i j` (`0` out of range), `setEnt`,
  `negligibleT tol a c d` (`c = 0 ∨ |c| ≤ tol (|a| + |d|)`), `subNegl tol T m` (the test of
  `t[m+1, m]` through `ent`), `deflSearch tol T hi k` (the Impl loop with its found flag as an
  `Option`; pass `j` tests `m = hi - 2 - j`, the Impl's `hi - 1 - j` is `m + 1`),
  `deflationIndexT = deflSearch … (hi - lo - 1)`, `scanT`, `finishBlockT`, `finishPairT` (a `dite`
  on `lo + 1 < n` around `lanv2T`), `innerT`, `qrStepT s (h : lo + 3 ≤ hi ∧ hi ≤ n)`, `outerT` (its
  `dite` tests `lo + 3 ≤ hi ∧ hi ≤ n` where the Impl tests `lo + 3 ≤ hi`; equal under the
  invariant), `maxItersT`, `iterateT`, `schurT A tol maxIter` (from `hessLoop A 1 (n - 2)`).
  `SchurInv`: `Qᵀ Q = 1`, upper Hessenberg, `lo ≤ hi ≤ n`, `T[lo, lo-1] = T[hi, hi-1] = 0`, the
  finished part quasi-triangular (from row `hi`), `conv → hi = 0`. `scanT_inv` also gives that the
  window left by the scan has no negligible subdiagonal entry (`deflSearch_spec`), which supplies
  the `T[lo+1, lo] ≠ 0` of `lanv2T_eq_conj` in `finishPairT_inv`. `schurT_structure`: `Q` orthogonal,
  `T` upper Hessenberg, `conv → IsQuasiUpperTriangular T`, for every `tol` and `maxIter`.
  Backward error (same file): `zeroCount T` (`Z`, zero subdiagonal entries among `p < n - 1`, read
  through `ent`), `ErrBound A tol T Q` (`√frobSq (Qᵀ A Q - T) ≤ Z · √2 · max tol 0 · √frobSq A`
  and `frobSq T ≤ frobSq A`), kept separately from `SchurInv` and not stored in `QRState`; the
  "window nonzero after a scan" fact is the post-condition `WinOK` of `innerT_err` (proved from
  the fuel `n + 1 > hi`), which `qrStepT_err` needs. `abs_add_abs_diag_le` and
  `frobSq_eq_zero_iff` are in `Theory/Rotation.lean`. Results: `schurT_backward` (the base
  `schur_spec` sum form, `2 n² tol²`, via `Z ≤ n - 1 ≤ n`, `max tol 0 ² ≤ tol²`) and
  `schurT_exact` (`tol ≤ 0` gives `A = Q T Qᵀ`).
- `Spec/Schur.lean` (namespace `Spec.LinearAlgebra.Schur`; imports `Impl/Schur`,
  `Theory/QRAlgorithm`, `Spec/Hessenberg`, `Spec/Givens`; no `sorry`): `mat_rotateRows`,
  `mat_rotateCols`, `givens_real`, `scaledNorm_real`, `lanv2_real`, `chase_real` (needs
  `r = 3 ∨ z = 0`), `bulge_real`, `chaseAll_real`, `francisStep_real`, and for the control flow
  `stateT` (Impl state → `QRState`), `deflationIndex_real` (`(deflationIndex …).map Subtype.val =
  deflationIndexT …`), `scan_real`, `finishBlock_real`, `finishPair_real`, `qrStep_real`. The
  Impl's literals are `instOfScientificOfRatCast` (`ofScientific_real` rewrites them) and its
  `2`, `1`, `0` and operations go through NumLean's instances: they are Mathlib's only up to
  instance unfolding, so `split_ifs` does not see Impl and Theory conditions as equal; the proofs
  use `by_cases` on the Theory-form condition with `simp only [h, ↓reduceIte]` (which matches
  up to instances) and close the rest by `rfl`. To make the loop lemma statable, the reflector
  loop of `Impl…Schur.francisStep` was moved into `Schur.chaseAll` (behaviour unchanged; the
  shift data is now `let sp := …; let s := sp.1; let p := sp.2`, as in `francisStepT`).
- `Spec/Schur.lean`, the loops: `inner_real`/`outer_real` (induction on the fuel) and
  `iterate_real` say that the Impl loops, read through `stateT`, are `innerT`, `outerT`, `iterateT`;
  `matrixEquiv_schur` reads `schur A cfg` through `matrixEquiv` as `schurT (matrixEquiv A) cfg.tol
  cfg.maxIter` (`Q`, `T`, `status = converged ↔ conv`, `iterations = its`), the start by
  `Hessenberg.reduce_eq`. `Spec.LinearAlgebra.schur_spec` and `schur_spec_exact` are the base
  statements (hypothesis `Impl.LinearAlgebra.schur A cfg = s`, defeq to the base `schur`), from
  `schurT_structure`, `schurT_backward`, `schurT_exact`; the base theorems are one-term delegations.
- `Theory/Schur.lean` eigenvalues (no `sorry`; imports `Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff`,
  `Mathlib.Analysis.Real.Sqrt`, `Mathlib.LinearAlgebra.Complex.Module`): `ent` moved here from
  `Theory/QRAlgorithm.lean` (same namespace and name). `secondRow T : ℕ → Prop` is the skip flag
  of `eigenvaluesFlat` (`secondRow (i+1) ↔ ¬secondRow i ∧ i + 1 < n ∧ ent T (i+1) i ≠ 0`),
  `blockVal a b c d first : ℂ` the `2 × 2` values (`first` = the `+` one), `blockEigs T i` the
  reading (`blockVal … false` on a second row with the block at `i - 1`, `blockVal … true` on a
  block start, `⟨t[i, i], 0⟩` otherwise). `blockIdx T i` (`i - 1` on a second row, else `i`) gives
  `Matrix.BlockTriangular`; `charpoly_block` handles one block (`1 × 1` as an upper triangular
  subtype block, `2 × 2` reindexed to `Fin 2` by `Equiv.ofBijective ![xa, xb]`);
  `charpoly_map_eq_prod_blockEigs` and `charpoly_eq_of_orthogonal_conj` (unit `⟨Q, Qᵀ, …⟩`,
  `Matrix.charpoly_units_conj`) are the results for `schur_eigenvalues`.
- `Spec/Schur.lean`, the eigenvalues: `eigenvaluesFlat_spec` runs the skip-flag loop with the
  invariant `EigInv` (flag = `secondRow T k`; entries `< k` are `blockEigs`; the second row of a
  started block is written with its start) and `eigenvalues_eq` reads it through `finvecEquiv`.
  `Spec.LinearAlgebra.schur_eigenvalues` (hypothesis `Impl.LinearAlgebra.schur A cfg = s`) is the
  base statement: `schur_spec_exact` gives `A = Q T Qᵀ`, `charpoly_eq_of_orthogonal_conj` the
  equal characteristic polynomials, `schur_spec` the quasi-triangular `T` on `converged`, and
  `charpoly_map_eq_prod_blockEigs` the product; the base theorem is a one-term delegation, and the
  Phase 4 topic has no `sorry` left in the base file.
- Benchmark `linalg.eigen` (`SciLeanRebornTests/bench/problems/linalg.eigen.json`; Lean runner entry
  `("LinearAlgebra.schur", "dense_nonsymmetric")`, SciPy runner `linalg_eigen`): `schur` with
  `tol = 2.220446049250313e-16` and `Schur.eigenvalues` on the 100×100 matrix
  `(((13 i + 29 j + 7 i j + 3 i² + 11 j²) % 103) - 51) / 51` (full rank, condition number 1034,
  largest eigenvalue condition number 12, 45 complex pairs); the output is the checksum
  `Σ re + Σ |im|`, reference `249.9637704578003` from `scipy.linalg.eigvals`. The SciPy runner
  times `schur(output='real')` (which forms `Z`, as ours forms `Q`) and the block reading. The same
  matrix is a test (`schurA100`: 190 QR steps, `max |Q T Qᵀ - A| ≤ 1e-11`, `max |Qᵀ Q - I| ≤
  1e-12`, the checksum at `1e-9`). The comparison row is `done` with `bench: true`.

**Findings (Phase 4).** Two `Proof: hard` theorems are left `sorry`: `schur_theorem` (over `ℂ`) and
`schur_theorem_real`, since Mathlib has no unitary or orthogonal triangularization of a matrix
(only the spectral theorem for Hermitian matrices and the triangularizable generalized eigenspaces
of an endomorphism over an algebraically closed field; the induction needs a unit eigenvector
extended to an orthonormal basis and the reindexing between `Fin (n + 1)` and `Fin 1 ⊕ Fin n`).
Every other base theorem of the topic (`hessenberg_spec`, `schur_spec`, `schur_spec_exact`,
`schur_eigenvalues`) is a one-line delegation, proved without `sorry`, and `#print axioms` shows
only propext, Classical.choice and Quot.sound; `Theory/Hessenberg.lean`, `Theory/Rotation.lean`,
`Theory/Francis.lean` and `Theory/QRAlgorithm.lean` have no `sorry`, and `schur_theorem`,
`schur_theorem_real` show `sorryAx`. No `Theory/` module imports NumLean. Gaps used: N18 (the
Hessenberg zero column `req s 0`, the bulge reflector test `s₂ = 0`, the `lanv2` test `δ ≥ 0`,
and the deflation test with the default `tol = 0`; all in design §12), N9 (flat Lean loops), N11
(flat indices), N3 (`rlt`/`rle`) and N4 (the exceptional-shift literals `0.75`, `0.4375`, which
the Spec reads through `ofScientific_real`); no new gap. Timings of benchmark `linalg.eigen`
(100×100, 190 QR steps, `tol = 2.22e-16`, 20 repetitions, each call including the matrix
construction): on a quiet machine Lean `Float` median 0.066 s (min 0.065 s) and SciPy 1.16.2
`schur(output='real')` plus the block reading median 0.0061 s (min 0.0061 s), checksum error 2.3e-13
(Lean) and 2.8e-14 (SciPy); Lean is about 11 times slower than LAPACK (N9). Under load (average 3
to 5) Lean took a median 0.12 to 0.19 s (min 0.10 to 0.16 s) and SciPy 0.02 to 0.15 s (min 0.016 to
0.114 s), so the timings are noisy when other work runs on the machine. Measured `Float` accuracy (never a theorem): `hessenberg` 5×5 within 1e-13
of SciPy, 50×50 `max |Q H Qᵀ - A|` and `max |Qᵀ Q - I|` within 1e-12 (SciPy: 1.8e-15, 7.8e-16) and
sums within relative 1e-10; `lanv2` within 1e-14 of `scipy.linalg.schur` of a 2×2 block; every
`schur` test case `max |Q T Qᵀ - A| ≤ 1e-12 · max |A|`, `max |Qᵀ Q - I| ≤ 1e-13`, the sorted
eigenvalues within 1e-10 of the largest `|λ|` of NumPy's. QR step counts (`tol = 2.22e-16`): 0 for
`Examples.schur`, 1 for a real 3×3, 4 for a complex 4×4, 2 for a repeated eigenvalue, 0 for the
repeated symmetric 3×3, 0 for a defective 2×2, 7 for a symmetric 5×5, 15 for the cyclic
permutation (it needs the exceptional shift), 100 for the 50×50 matrix of the Hessenberg tests
and 190 for the 100×100 benchmark matrix (about 2 per eigenvalue).

Question for Tomáš (default threshold). With the default `cfg.tol = 0` only exact zeros deflate,
which at `Float` does not end in `converged` on general inputs: the iteration runs to `maxIter`
(`30 n` steps) unless a subdiagonal entry underflows to an exact `0`, which depends on rounding
(the real 3×3 test matrix: 11 steps in Lean, `maxIter` in a NumPy model of the same iteration).
The converged entries keep shrinking into the underflow range, where the unscaled norm of the
bulge reflector (`Schur.chase`, the `dlarfg` formula without its rescaling) loses precision and
`Q` stops being orthogonal (`max |Qᵀ Q - I| = 0.12` for the 50×50 test matrix after 1500 steps,
4.5 minutes). This also affects the Ritz values of Phase 6 (`ritzValues` calls `schur` on the
Ritz block with the caller's `cfg`): the default config would give estimates only. Options:
(1) the N18 fix `max (cfg.tol, machinePrec) (|a| + |d|)` in `negligible` once NumLean has
`machinePrec` (no API change; recommended; the `ℝ` behaviour is unchanged since `machinePrec = 0`
there); (2) additionally a scaled reflector norm in `chase`, as in `givens`, so that `Q` stays
orthogonal on the long run; (3) change the default of `Config.tol` (a base-file `decision`, which
also changes the `SVD` off-diagonal threshold). Until then the tests and the benchmark pass
`tol = 2.220446049250313e-16`.

Stale base texts that need a base-file `decision` (statements and signatures are unchanged; these
two texts were not touched): (1) the `GAP(N18)` comment of `hessenberg` names `‖A[j+1.., j]‖`, while the
docstring and the Impl test the entries below the subdiagonal (`‖A[j+2.., j]‖`, exactly zero);
(2) the 'Skeleton for review' paragraph of the module docstring of `LinearAlgebra.lean`. The proof
tags of the four proved theorems were updated to the routes the Spec took (`hessLoop`,
`schurT`, `blockEigs`); the Spec proved them through the Theory recurrences, not by the sketches of
the skeleton, and nothing else in the base text of the topic is stale.

## Phase 5: Singular value decomposition and rank-deficient least squares [done]

All of this is done and no `Proof: hard` theorem is left `sorry` (see the settled details below,
and the Findings). The original scope: decided in Phase 1 (Q8): one-sided Jacobi (Hestenes), Golub–Kahan stays the alternative.
`Theory/SVD.lean` has `IsSVD A U σ V` (thin, covers rank-deficient and wide `A`) and
`svdTruncate`. To do (`sorry` now): `svd` (row-cyclic pairs, Rutishauser rotations, final stable
sort), `SVD.truncate`, `lstsqMinNorm`; theorems `svd_spec` (`A = U Σ Vᵀ` for every `tol`;
`IsSVD` only for `tol ≤ 0` and converged), `IsSVD.sigma_eq_singularValues`,
`svd_sigma_eq_singularValues`, `eckart_young` (spectral norm), `SVD.truncate_spec`,
`SVD.truncate_isMin`, `lstsqMinNorm_spec`. Theory: existence of the SVD, Eckart–Young,
minimum-norm least squares through the pseudoinverse. Impl: Jacobi sweeps; the Jacobi test, the
`σⱼ = 0` guard and the `rcond` rank test keep their `GAP(N18)` marks. Spec: the factorization
identities on success.
From Phase 4: `Config.tol` is shared with `schur` and defaults to `0`, which at `Float` only stops
on exact zeros (Phase 4 Findings, option 3 changes the default for both). Recommendation, not a
settled rule: the Phase 5 tests and benchmark pass an explicit `tol = 2.220446049250313e-16` until
the N18 fix, as the Phase 4 ones do. The exactness theorems that take `htol : cfg.tol ≤ 0`
(`svd_sigma_eq_singularValues`, `SVD.truncate_isMin`, `lstsqMinNorm_spec`) hold at `ℝ`; such tests
check them only numerically. The Frobenius-norm lemmas `frobSq`, `frobSq_conj` and
`frobSq_eq_zero_iff` of `Theory/Rotation.lean` are for square `Matrix (Fin n) (Fin n) ℝ`, not for
the rectangular `m × n` matrices of `svd`.

### Phase 5: settled details

- File layout: `Theory/Jacobi.lean` (imports `Theory/SVD.lean`), `Theory/JacobiFinish.lean`
  (imports `Theory/Jacobi.lean`), `Theory/EckartYoung.lean` (imports `Theory/SVD.lean`),
  `Theory/MinNorm.lean` (imports `Theory/SVD.lean` and `Theory/LeastSquares.lean`), all Mathlib only
  in the namespace `Theory.LinearAlgebra.SVD`; `Theory/SVD.lean` extended (`exists_isSVD`,
  `sigma_eq_singularValues`, `svdTruncate_apply`, `rank_svdTruncate_le`) and
  `Theory/LeastSquares.lean` (`minNorm_of_normal_of_eq_transpose_mulVec`); `Impl/SVD.lean` (imports
  `Impl/QR.lean` for `QR.flatIdx`, `Impl/Hessenberg.lean` for `Hessenberg.identity`,
  `Impl/Scalar.lean`) and `Spec/SVD.lean` (imports `Spec/QR.lean`, `Spec/Hessenberg.lean`,
  `Spec/Schur.lean`, `Spec/LeastSquares.lean`, `Spec/Norm.lean`). Base `LinearAlgebra.lean`:
  `svd`, `SVD.truncate`, `lstsqMinNorm` delegate to `Impl`, the seven theorems to `Theory` or
  `Spec`; the import lines of the four new Theory modules and of `Impl/SVD` were added.
- Flat storage and kernels (`Impl/SVD.lean`, namespace `SVD`): `W : R^[m * n]` and `V : R^[n * n]`
  row-major (`QR.flatIdx`), `for_all_fast` loops that allocate nothing in the inner loops, scalars
  compared only through `req`/`rle`/`rlt`/`rabs`. One function per event: `colDots` (the three
  accumulators `α, β, γ` in one row loop), `skip`, `rotation`, `rotateCols` (for `W` with `m` rows
  and for `V` with `n` rows), `pair`, `sweep` (the nested loops `i ∈ [0, n)`, `j ∈ [i + 1, n)`),
  `maxSweeps` (`30` for `cfg.maxIter = 0`), `iterate` (structural recursion on the fuel; the count
  includes the final rotation-free sweep, and fuel `0` gives `(w, v, its, false)`); then
  `colNorms`, `order`, `perm`, `finish`; `truncateFlat`, `minNorm`, `residual`. The `svd` reindexes
  `A` in and the results out as `schur` does.
- The order: `SVD.order n σ = (List.finRange n).mergeSort (fun a b => rle σ[b] σ[a])`: Lean core's
  `List.mergeSort` is stable and has `List.pairwise_mergeSort` and `List.mergeSort_perm`
  (`Array.qsort` is not stable), so equal singular values keep the column order; `perm` reads the
  `k`-th element with the length proof `length_order`. The Theory copy `orderT` / `sortPerm`
  (`List.Nodup.getEquivOfForallMemList`) is an `Equiv`, which makes `V.submatrix id π` orthogonal
  by `submatrix_transpose_mul_self`.
- The Theory copy and the Spec route: `Theory/Jacobi.lean` mirrors each kernel on
  `Matrix (Fin m) (Fin n) ℝ` (`colDotsT`, `skipT`, `rotationT`, `rotateColsT`, `pairT`, with the
  loop step `pairAtT` on `ℕ` indices and a bounds `dite`, `sweepRowT`, `sweepT` as folds over
  `List.range` and `List.range'`, `iterateT`) and proves the invariant `W = A V ∧ Vᵀ V = 1`
  (`JacInv`, with `rotateColsT_eq_mul` and `jacobiRot_orthogonal`), the no-rotation fact
  `sweepT_rot_false` through the flat fold over `pairsT`, and `iterateT_conv`; `Theory/JacobiFinish`
  adds `finishT`, `svdT` and `svdT_spec` (the eight clauses of the base `svd_spec`). The Spec
  proves each Impl kernel equal to its copy with no hypothesis on the data (`colDots_real`,
  `skip_real`, `rotation_real`, `mat_rotateColsT`, `pair_real`, `sweep_real`, `iterate_real`,
  `colNorms_real`, `perm_real`, `finish_real`, `ent_addLoop`/`truncateFlat_real`,
  `minNorm_cLoop`/`minNorm_xLoop`/`minNorm_real`) with the Phase 4 technique (`by_cases` on the
  Theory-form condition, then `simp only [h, ↓reduceIte]`); `matrixEquiv_svd` and
  `finvecEquiv_lstsqMinNorm` read the results through `matrixEquiv`/`finvecEquiv`. Existence
  (`exists_isSVD`) goes through the spectral theorem for `Aᵀ A`, Eckart–Young through the
  dimension count `rank (B W) ≤ k < k + 1` for the first `k + 1` columns `W` of `V`, minimum norm
  through `x = Aᵀ z` and Pythagoras.
- Theory names and shapes (all Mathlib only, no `sorry`): `exists_isSVD A : ∃ U V, IsSVD A U
  (fun i => (toEuclideanLin A).singularValues i) V`; `sigma_eq_singularValues` (through
  `charpoly (T* T) = charpoly (diagonal σ²)` and `sort_roots_charpoly_eq_eigenvalues`);
  `transpose_mul_self_of_orthonormal` (general in `V`, reused by Eckart–Young) and
  `IsSVD.transpose_mul_self`; `opNorm_sub_svdTruncate_le` and `le_opNorm_sub_of_rank_le` (under
  `open scoped Matrix.Norms.L2Operator`, the norm of the base `eckart_young`) with the helpers
  `svdTail`, `tailBound`; `pinvSolve U σ V thr b = V *ᵥ c` with `cᵢ = (Uᵀ b)ᵢ / σᵢ` if
  `0 < σᵢ ∧ thr < σᵢ` (what `lstsqMinNorm` computes with `thr = rcond · σ₀`) and
  `IsSVD.pinvSolve_isMinNorm` for `thr ≤ 0`. The `IsSVD.*` lemmas live in the namespace
  `Theory.LinearAlgebra.SVD`, so call them as `IsSVD.normal_pinvSolve h hthr b`; the dot
  notation `h.normal_pinvSolve` does not resolve. `IsSVD.pinvSolve_eq_transpose_mulVec` holds for
  every `thr` (its `thr ≤ 0` argument is unused). Spec: `matrixEquiv_svd`, `svd_spec`,
  `svd_sigma_eq_singularValues`, `finvecEquiv_lstsqMinNorm` and `lstsqMinNorm_spec` in
  `Spec.LinearAlgebra`, `SVD.truncate_spec` and `SVD.truncate_isMin` in
  `Spec.LinearAlgebra.SVD`, with the base statement and `hs : Impl.LinearAlgebra.svd A cfg = s`
  (`svd_spec`, `svd_sigma_eq_singularValues`, `SVD.truncate_isMin`) or
  `hr : Impl.LinearAlgebra.lstsqMinNorm A b rcond cfg = r` (`lstsqMinNorm_spec`);
  `SVD.truncate_spec` holds for every `s`, and `matrixEquiv_svd` and `finvecEquiv_lstsqMinNorm`
  are about the Impl calls directly.
- The test tolerance: every `svd`, `SVD.truncate` and `lstsqMinNorm` test passes
  `tol = 2.220446049250313e-16` (the plan's recommendation) and converges with it; the
  fallback `√nI · 2.22e-16` was not needed for any converging case (Jacobi's attainable
  orthogonality `|uᵢᵀ uⱼ|` is `≤ 1.2 eps` on the 50×30 and 100×50 matrices, within the `+ 1e-15`
  allowance of the test) and did not help the wide 2×3, which ends in `maxIter` for every `tol`
  tried (see the Findings). The default `tol = 0` is tested separately (`Examples.svd`,
  `Examples.lineFitMinNorm`, and a generic 5×3 that runs 30 sweeps).
- Benchmark `linalg.svd` (`SciLeanRebornTests/bench/problems/linalg.svd.json`; Lean runner entry
  `("LinearAlgebra.svd", "dense_rect")`, SciPy runner `linalg_svd`): `svd` with
  `tol = 2.220446049250313e-16` on the 100×50 matrix
  `(((13 i + 29 j + 7 i j + 3 i² + 11 j²) % 103) - 51) / 51` (the leading block of the `linalg.eigen`
  matrix; full column rank, condition number 4.06); the output is the checksum `Σ σ`, reference
  `275.5999045529858` from `scipy.linalg.svdvals`. The SciPy runner times
  `svd(a, full_matrices=False)` (which forms `U` and `Vh`, as ours forms `U` and `V`). The same
  matrix is a test (`svdA100`: 10 sweeps, `max |U Σ Vᵀ - A| = 1.3e-14`, `max |Vᵀ V - I| =
  1.2e-14`, the checksum at relative `1e-12`). The comparison row is `done` with `bench: true`.

**Findings (Phase 5).** No `Proof: hard` theorem is left `sorry`: all seven base theorems of the
topic (`svd_spec`, `IsSVD.sigma_eq_singularValues`, `svd_sigma_eq_singularValues`, `eckart_young`,
`SVD.truncate_spec`, `SVD.truncate_isMin`, `lstsqMinNorm_spec`) are one-line delegations, proved
without `sorry`, and `#print axioms` shows only propext, Classical.choice and Quot.sound for each.
The existence of the SVD (`exists_isSVD`) and Eckart–Young, expected to be hard, were routine
through Mathlib's spectral theorem for the symmetric `T* T` and `LinearMap.singularValues`. The
Theory modules have no `sorry` and no NumLean import; every new public declaration has a docstring
with a `Proof:` tag. Gaps used: N18 (the Jacobi test `SVD.skip`, the `σⱼ = 0` guard of
`SVD.finish`, the `rcond` test of `lstsqMinNorm`; all in design §12), N9 (flat Lean loops), N11
(flat indices), N3 (`rlt`/`rle`) and N10 (`rabs`); no new gap. Timings of benchmark `linalg.svd`
(100×50, 10 sweeps, `tol = 2.22e-16`, 20 repetitions, each call including the matrix
construction; load average 1.6): Lean `Float` median 0.0120 s (min 0.0117 s) and SciPy 1.16.2
`svd(full_matrices=False)` (`gesdd`) median 0.00185 s (min 0.00168 s), checksum error 1.1e-13
(Lean) and 5.7e-14 (SciPy): Lean is about 6.5 times slower than LAPACK (N9). Measured `Float`
accuracy (never a theorem): every `svd` test case has `σ` within relative 1e-12 of
`scipy.linalg.svdvals`, `max |U Σ Vᵀ - A| ≤ 1.3e-14` and `max |Vᵀ V - I| ≤ 1.2e-14` (`9e-16`
and `4e-16` on the 5×3), unit columns of `U` within `8e-16` and `|uᵢᵀ uⱼ| ≤ 1.2 eps`; the singular
vectors agree with NumPy to `1e-12` up to the sign of each pair; `SVD.truncate` agrees with
`U[:, :k] diag(s[:k]) Vh[:k]` to `1e-12`; `lstsqMinNorm` agrees with `numpy.linalg.lstsq` and
`scipy.linalg.pinv` to `1e-12`. Sweep counts (`tol = 2.22e-16`, the final rotation-free sweep
included): 1 for an orthogonal `W` (`Examples.svd`) and for the ties `diag(2, 1, 2)`, 2 for a zero
column, 3 for the generic 5×3, 6 for the rank-deficient 4×3, 8 for the 50×10 least squares matrix,
9 for the 50×30, 10 for the 100×50 benchmark matrix (about `n / 5`).

What Jacobi does at `Float` with the default `tol = 0` (`GAP(N18)`): the test `γ = 0 ∨ |γ| ≤ 0`
is exact, so a generic matrix never stops on it and runs to `maxIter` (`30` sweeps; the generic
5×3), but the rotations are orthogonal at every sweep, so `A = U Σ Vᵀ` and `Vᵀ V = I` stay at
rounding level after any number of sweeps (checked at 30): unlike the Francis iteration there is
no loss of orthogonality, only a wasted tail of sweeps. `Examples.svd` (`W` already orthogonal:
`γ = 0` exactly) and `Examples.lineFitMinNorm` (one column pair: the second sweep finds an exact
`0`) converge in 1 and 2 sweeps, so the default threshold does not hurt the examples. This bears
on the Phase 4 default-threshold question as follows: `cfg.tol` is shared, and option 1 (the N18
test `max (cfg.tol, machinePrec · √nI)` of `gesvj`) fixes both `schur` and `svd`; option 3 (a
default `tol = eps`) would make every generic SVD test converge in 3 to 10 sweeps, as the tests
with explicit `tol` do. **New finding:** a relative threshold is not enough for the wide 2×3
test matrix `[[1,2,3],[4,5,6]]`, which ends in `maxIter` after 30 sweeps for `tol` from 1 to 100
times eps (the only input found with this behaviour): three columns in `ℝ²` have `σ₂ = 0`, the dependent column is
shrunk by about `eps` per rotation until `α = ‖wⱼ‖²` underflows to `0`, so that the threshold
`tol √(α β)` is `0` while `γ` of its denormal entries is not; the rotation then is the identity
(`ζ²` overflows, `t = 0`) and an overflow-safe `t` does not clear them either (tried in a scratch
copy). Every output other than
the status is right (`σ₂ = 0` exactly, its column of `U` exactly `0`, `A = U Σ Vᵀ`, `V`
orthogonal, the first two singular vectors as NumPy's, and `lstsqMinNorm` returns the correct
minimum-norm solution with status `maxIter`). The rank-deficient 4×3 (column 2 = column 0 +
column 1) does converge with `tol = eps`, in 6 sweeps, and the 4×3 with an exactly zero column in
2; why the wide case differs, and which other inputs with an exactly zero singular value behave
like it, was not investigated, so the exact trigger is not established beyond the wide 2×3 case.
The likely fix (not tried) is an absolute floor as in `gesvj` (a column with
`‖wⱼ‖ ≤ machinePrec · ‖A‖` is treated as zero and skipped); that is part of the N18 refactor, not
of this phase. Related: at `rcond = 0` the `rcond` test of
`lstsqMinNorm` keeps the rounding-level `σ₂` of the rank-deficient 4×3 test matrix (`x ≈ 3e15`,
tested), which is why the tests pass NumPy's default `rcond = max(m, n) · eps` (`machinePrec · max nI nJ · σ₀`,
the N18 threshold); `lstsqMinNorm` needs no default of its own as `rcond` is an argument.

Stale base texts that need a base-file `decision` (statements and signatures are unchanged; these
texts were not touched): (1) the 'Skeleton for review' paragraph of the module docstring of
`LinearAlgebra.lean` (it lists the bodies that delegate as of Phase 1 and says the proofs are
`sorry`); (2) the docstring of `svd_spec` states the orthogonality bound as `|uᵢᵀ uⱼ| ≤ cfg.tol`
while the statement has `max cfg.tol 0` (the same for `cfg.tol ≥ 0`); (3) the `SVD.status`
docstring (`maxIter` "if the off-diagonal threshold `Config.tol` was not reached") does not say
that at `Float` an input with an exactly zero singular value can end in `maxIter` also for a positive
`tol` (the wide 2×3 test; the rank-deficient 4×3 test converges) (N18).
The proof tags of the seven theorems were updated to the routes the Spec took (`svdT`,
`pinvSolve`, `exists_ker_mem_span_cols`); the sketches differed in the dimension count of
`eckart_young` (done with `rank (B W) ≤ k`, not by intersecting two subspaces) and in
`sigma_eq_singularValues` (through the characteristic polynomial and `sort_roots_charpoly_eq_eigenvalues`),
and nothing else in the base text of the topic is stale.

## Phase 6: Krylov subspaces: Arnoldi, Lanczos, Ritz values [done]

All of this is done and no `Proof: hard` theorem is left `sorry` (see the settled details below,
and the Findings). The original scope: `Theory/Krylov.lean` has `krylov A b k` (and `energyNorm`, used in Phase 7). Decided in Phase 1
(Q9): no reorthogonalization, exact breakdown tests (`GAP(N18)` marks). `Arnoldi.vec` and
`Lanczos.vec` are done. To do (`sorry` now): `arnoldi` (modified Gram–Schmidt, one pass),
`lanczos` (three-term recurrence, Paige ordering), `lanczosCoeffs` (storage-free),
`Arnoldi.ritzSize`, `LanczosCoeffs.ritzSize`, `Arnoldi.ritzBlock`, `LanczosCoeffs.ritzBlock`,
`Arnoldi.ritzValues`, `LanczosCoeffs.ritzValues` (`Lanczos.ritzValues` delegates); theorems
`arnoldi_orthonormal`, `arnoldi_span`, `arnoldi_relation`, `arnoldi_breakdown`,
`lanczos_eq_arnoldi`, `ritzValues_spec`, `ritzValues_charpoly`, `ritzValues_exact_of_breakdown`
(Arnoldi and Lanczos). Theory: the Arnoldi relation, Lanczos as Arnoldi for symmetric `A`, Ritz
values and the breakdown theorem. Impl: as above; Ritz values are the eigenvalues of the leading
block of `Hₖ` or `Tₖ` through `schur` (Phase 4). Spec: the base theorems.
From Phase 4: `schur` with the default `cfg.tol = 0` runs to `maxIter` on a generic block at
`Float`, so the Ritz value tests pass `tol = 2.220446049250313e-16`, and the default config gives
estimates only until the Phase 4 Findings question is settled. `ritzValues_spec` has no `tol`
hypothesis and holds for every `cfg`. The charpoly and eigenvalue statements (`schur_eigenvalues`,
`ritzValues_charpoly`, `ritzValues_exact_of_breakdown`) assume `cfg.tol ≤ 0` and `converged`, which
at `Float` the default rarely reaches: they stay valid at `ℝ`, but the `tol = 2.22e-16` tests check
them only numerically.

### Phase 6: settled details

- The Arnoldi base theorems (`arnoldi_orthonormal`, `arnoldi_span`, `arnoldi_relation`,
  `arnoldi_breakdown`) delegate to `Spec/Arnoldi.lean`, which reads `arnoldi` at `ℝ` as the
  Mathlib-only mirror `arnoldiT` (`Theory/Arnoldi.lean`) on `E := ℝ^[I]`. Their `Proof:` tags now
  name that route. Two places differ from the skeleton sketches: the invariance in
  `arnoldi_breakdown` uses `arnoldi_relation` and `arnoldi_span` as sketched, but the divisibility
  goes through `Matrix.charpoly_fromBlocks_zero₂₁` on a `Basis.sumExtend` of the orthonormal
  vectors (`charpoly_dvd_of_invariant`, `Theory/Ritz.lean`), not through
  `Matrix.BlockTriangular.charpoly`; and it is applied on `Fin nI → ℝ` to `finvecEquiv.conj A`
  directly, since `ℝ^[I]` has no `Module.Finite` instance.
- Two NumLean gaps are used by the Spec: `GAP(N16)` now also covers the inner product
  (`Spec.LinearAlgebra.dot_eq_inner_tensor`, `Tensor.dot` is not definitionally the
  `InnerProductSpace` inner), and the new `GAP(N19)` (no `curry`/`uncurry` lemmas) is worked around
  by `curry_uncurry`, `curry_zero` and `get_zero_nested` in `Spec/Arnoldi.lean`.
- File layout: `Theory/Krylov.lean` (extended: `krylov_zero`, `mem_krylov_iterate`,
  `mem_krylov_self`, `krylov_mono`, `krylov_succ`, `map_mem_krylov_succ`,
  `krylov_eq_of_invariant`), `Theory/Arnoldi.lean` (imports `Theory/Krylov.lean`; namespace
  `Theory.LinearAlgebra.Krylov`), `Theory/Lanczos.lean` (imports `Theory/Arnoldi.lean`),
  `Theory/Ritz.lean` (imports `Theory/Schur.lean` for `blockEigs`; `charpoly_dvd_of_invariant` and
  the real eigenvalues of symmetric blocks), all Mathlib only; `Impl/Arnoldi.lean`,
  `Impl/Lanczos.lean`, `Impl/Ritz.lean` (imports `Impl/Schur.lean`, `Impl/SVD.lean` for the sort,
  `Impl/Arnoldi.lean`, `Impl/Lanczos.lean`); `Spec/Arnoldi.lean` (imports `Spec/LU.lean`,
  `Spec/QR.lean`, `Spec/Norm.lean`, `Spec/Scalar.lean`), `Spec/Lanczos.lean` (imports
  `Spec/Arnoldi.lean`) and `Spec/Ritz.lean` (imports `Spec/Schur.lean`, `Spec/SVD.lean`,
  `Spec/Arnoldi.lean`, `Spec/Lanczos.lean`). The base `LinearAlgebra.lean` has the new import
  lines, the four Ritz definitions and `arnoldi`, `lanczos`, `lanczosCoeffs` delegate to `Impl`,
  the eleven theorems to `Spec`; docstrings and statements are unchanged, only the `Proof:` tags.
- Storage (`Impl/Arnoldi.lean`, `Impl/Lanczos.lean`): the basis is a nested
  `Tensor (Tensor R I) (Fin (k + 1))` (rows read and written as whole vectors, with
  `Inhabited R := ⟨0⟩`, the instance of `Arnoldi.vec`), returned as `R^[k + 1, I]` by `uncurry`;
  `h` is flat `R^[(k + 1) * k]` at `QR.flatIdx` and reindexed to `R^[k + 1, k]` at the end;
  `α`, `β` are `R^[k]`. Vectors are NumLean vector operations (`Tensor.dot`, `-`, `•`,
  `RNorm.rnorm`; the scalings are `(1 / β) • w`). One function per event: `Arnoldi.mgs`, `step`
  (returns `(basis, h, cont)`), `loop` (structural recursion on the fuel, `j` where it stopped
  is `steps`), `arnoldi`; `Lanczos.step` (returns `(α, β, v', cont)`, shared), `loop` (storing),
  `coeffsLoop` (storage-free, keeps `vⱼ₋₁`, `vⱼ`, `βⱼ₋₁`), `lanczos`, `lanczosCoeffs`. A zero
  `b` gives the zero result with `steps = 0` and no application of `A`; `k = 0` gives `v₀` only.
  The only `GAP(N18)` sites are the two exact breakdown tests (`req beta 0`); the `b = 0` test is
  exact by design.
- Theory mirrors: `setEntry`, `mgsStepT`, `mgsT` (a `List.foldl` over `List.range (j + 1)`),
  `stepT`, `loopT`, `arnoldiT` with the structure `ArnoldiT`; `lanczosStepT`, `lanczosLoopT`,
  `lanczosCoeffsLoopT`, `lanczosT`, `lanczosCoeffsT` with `LanczosCoeffsT` and `LanczosT`.
  Storage is `V : ℕ → E` and `H : ℕ → ℕ → ℝ` inside the loops (written by `Function.update` and
  `setEntry`), restricted to `Fin` at the end. The invariants are `ArnoldiInv` (at the start of
  step `j`) and `ArnoldiPost` (the result), with `loopT_arnoldiPost`; `lanczosLoopT_eq` runs the
  two loops together along `ArnoldiInv` (the three-term `w` is the Gram–Schmidt result because
  `⟪vᵢ, A vⱼ⟫ = 0` for `i + 1 < j`), and `lanczosCoeffsLoopT_eq` is the induction that the
  storage-free loop gives the coefficients of the storing one (any `A`).
- Spec route: `mgs_real` (the `for_all_fast` loop is the fold of `mgsStepT`, through
  `LU.forAllIn'_rco_mprod` and `LU.forAllIn'_rco_result`), `step_real`, `loop_real` and
  `arnoldi_real` (the vectors through `vec`, `matrixEquiv h` and `steps`), `Spec/Lanczos.lean`
  likewise (`vecN` reads `α`, `β`) and `lanczosCoeffs_eq`, proved at `ℝ` from the two reads and
  `lanczosCoeffsT_eq` (the Impl equality at a general `R` would be a loop induction with the
  nested `get`/`set` lemmas at `R`, not done). The Ritz blocks are read through `matrixEquiv`
  (`matrixEquiv_arnoldi_ritzBlock`, `matrixEquiv_lanczos_ritzBlock`, `isSymm_lanczos_ritzBlock`);
  `ritzValues_spec` for Arnoldi is `pad_get`; for Lanczos the permutation is
  `sortPerm (vec (-re))` and monotonicity is `sortPerm_antitone` of the negated values.
- The sort: `Ritz.sortAsc m x` reads `x` through `SVD.perm m (-x)`: `SVD.order` is the stable
  nonincreasing sort, so on `-x` it is the stable nondecreasing sort of `x` (negation is exact at
  `Float`), and Phase 5's `perm_real` and `sortPerm_antitone` apply unchanged; no ascending
  `orderT` was added.
- The charpoly statements: `ritzValues_charpoly` for Arnoldi is `schur_eigenvalues` of the block
  with the first clause of `ritzValues_spec`. For Lanczos the block is symmetric
  (`isSymm_lanczos_ritzBlock`), so the Schur factor `T = Qᵀ B Q` is symmetric
  (`isSymm_of_orthogonal_conj`) and quasi-triangular, every `blockEigs` reading is real
  (`blockVal_im_of_eq`: a `2 × 2` block has `b = c`, so `δ = p² + c² ≥ 0`), and the sort
  permutation is removed by `Equiv.prod_comp`. At a breakdown (`steps < k`, so
  `min (steps + 1) k = steps + 1`) the block is the submatrix of `arnoldi_breakdown` reindexed by
  `finCongr` (`charpoly_arnoldi_ritzBlock`, `Matrix.charpoly_reindex`); for Lanczos
  `charpoly_lanczos_ritzBlock` identifies the tridiagonal block entry by entry with it, through
  `lanczos_eq_arnoldi` and the Hessenberg zeros of `arnoldi_relation`; a complex root of a mapped
  real polynomial at a real point is a real root (`Polynomial.isRoot_map_iff`).
- Tests (`SciLeanRebornTests/LinearAlgebra.lean`, `checkArnoldiWith`, `checkLanczosWith`,
  `checkRitzWith`, called from `run` for the Impl and `runBase` for the base names; references in
  `reference/plan_values.py`, NumPy 2.3.3 and SciPy 1.16.2; SciPy has no fixed-`k` Arnoldi or
  Lanczos, so the references are NumPy models of the same recurrences): Arnoldi on a generic
  nonsymmetric 6×6 with `k = 4` (`h` and `v₀…v₄` against the model at `1e-12`, relation and
  orthogonality at `1e-13`), on the 50×50 Hessenberg-test matrix with `k = 20` (relation and
  orthogonality `1e-12`, model `9e-16`, `4e-16`; a few entries and `Σ h` at relative `1e-10`); the
  cyclic shift of size 3 (exact breakdown, `steps = 2`) and `diag(2, 3, 5)` with `b = e₀`
  (`steps = 0`), `b = 0` and `k = 0` with an operator returning `NaN`; Lanczos on a symmetric 8×8
  with `k = 5` (`α`, `β`, basis at `1e-12`) and 50×50 with `k = 20` (relation `1e-12`,
  orthogonality `1e-11`, agreement with `arnoldi` at `1e-11`/`1e-10`), `lanczosCoeffs` equal to
  the coefficients of `lanczos` bit for bit in every case, and the dyadic exact breakdown
  `diag(1, 1, 3, 3)` with `b = (1, 1, 1, 1)` (`steps = 1`); Ritz values (`tol = 2.22e-16`)
  against `numpy.linalg.eigvals` of `H₄` and `eigvalsh` of `T₅`, `T₂₀` at `1e-10`, the cube
  roots of unity at the shift's breakdown and `{1, 3}` at the dyadic one, zero padding, the Ritz
  blocks exactly, and `Examples.ritzValues` with the default config (`1e-12`).
- Benchmark `linalg.eigen-iterative`: `lanczosCoeffs` and `LanczosCoeffs.ritzValues` with
  `tol = 2.220446049250313e-16`, 60 steps on the matrix-free 1D Laplacian of size 2000 with
  `b = 1` (`laplacian1d` in the catalogue of both runners), checksum the largest Ritz value
  `3.9972590937950976` from a float64 NumPy model, tolerance `1e-8`; the SciPy runner times the
  same recurrence with NumPy vector operations and `eigh_tridiagonal` (no fixed-`k` Lanczos in
  SciPy). The comparison row keeps the note that there is no restarted eigensolver or partial SVD.

## Phase 7: Krylov solvers: conjugate gradients and GMRES [done]

All of this is done and no `Proof: hard` theorem is left `sorry` (see the settled details below,
and the Findings). The original scope: `cg` and `gmres` are defined from `cgInPlace` and `gmresInPlace`, and `cgInPlace_eq`,
`gmresInPlace_eq` are proved. To do (`sorry` now): the bodies of `cgInPlace` (preconditioned CG,
breakdown on `ρ₀ ≤ 0`, `pᵀAp ≤ 0`, `ρ' ≤ 0`, `matvecs = iterations + 2`, buffers `x, r, z, p, q`)
and `gmresInPlace` (right preconditioning, modified Gram–Schmidt, Givens rotations,
`matvecs = iterations + cycles + 1`, memory `O(restart · n)`); theorems `cg_minimizes`,
`cg_finite_termination`, `cg_error_le` (hard: Chebyshev bound), `gmres_minimizes` (no restart
within the run). Theory: CG's optimality over `x₀ + Kₖ`, finite termination, the convergence
bound; GMRES's residual minimization. Impl: the in-place bodies, matrix-free on operators, the
denominators and breakdown tests marked `GAP(N18)`. Spec: the base theorems at `ℝ`; `sorryAx`
disappears from `#print axioms` of `cgInPlace_eq` and `gmresInPlace_eq`.
From Phase 6, to reuse: GMRES's modified Gram–Schmidt is `Impl.LinearAlgebra.Arnoldi.mgs` (Spec:
`mgs_real`, Theory: `mgsT`, `mgsT_eq`, `mgsT_inner_eq_zero`, and the invariant `ArnoldiInv` /
`ArnoldiPost` with `arnoldiT_relation`, `arnoldiT_hessenberg`, `arnoldiT_subdiag_pos`,
`arnoldiT_span`); `Theory/Krylov.lean` has `krylov_succ`, `map_mem_krylov_succ` and
`krylov_eq_of_invariant`. Inner products at `ℝ` go through `Spec.LinearAlgebra.dot_eq_inner_tensor`
(`GAP(N16)`); a basis stored as a nested tensor needs `[Inhabited R]` and the `curry`/`uncurry`
lemmas of `Spec/Arnoldi.lean` (`GAP(N19)`); `Lanczos`-style breakdown tests are the exact `req β 0`
(`GAP(N18)`), and a `b = 0` start is an exact test that applies no operator.

### Phase 7: settled details

- File layout. Mathlib only: `Theory/CG.lean` (imports `Theory/Krylov.lean`; the mirror `cgT`, the
  invariant, the Galerkin theorem, minimization, finite termination), `Theory/Chebyshev.lean`
  (Mathlib's Chebyshev polynomials only), `Theory/CGBound.lean` (imports `Theory/CG.lean` and
  `Theory/Chebyshev.lean`), `Theory/GMRES.lean` (imports `Theory/Arnoldi.lean`, `Theory/CG.lean` for
  `CGOutcome`, `Theory/Rotation.lean` for `givensT`); `Impl/CG.lean`, `Impl/GMRES.lean` (imports
  `Impl/Arnoldi.lean` for `Arnoldi.mgs`, `Impl/Givens.lean`, `Impl/QR.lean` for `flatIdx`);
  `Spec/CG.lean` (imports `Impl/CG.lean`, `Theory/CG.lean`, `Theory/CGBound.lean`,
  `Spec/Norm.lean`, `Spec/Scalar.lean`) and `Spec/GMRES.lean` (imports `Spec/Arnoldi.lean`,
  `Spec/Lanczos.lean`, `Spec/Schur.lean` for `givens_real`, `Spec/CG.lean` for `CG.statusOf`).
  The base `LinearAlgebra.lean` has the import lines and the bodies of `cgInPlace` and
  `gmresInPlace` delegate to `Impl`, the six theorems to `Spec`; statements, signatures and
  docstrings are unchanged, only the `Proof:` tags (the `Proof: hard` of `cg_error_le` and the
  `planned` ones now name their routes).
- The buffer protocol: `A x y` returns `A x` written into `y`, `M r z` returns `M r` written into
  `z`, and the solvers pass their own buffers (`q` and `z` for CG, `w` and `z` for GMRES), so an
  operator that really writes into its buffer is tested equal to the pure one; at `ℝ` the Spec
  reads operators that ignore their buffers (`fun x _ => A x`), which is the base `cg` and `gmres`.
- CG, the order of the tests (`Impl/CG.lean`; `CG.threshold` is `max (rtol ‖b‖) atol`, the stopping
  test `‖r‖ ≤ thr`, `CG.maxIters` `10 n` for `maxIter = 0`): the stopping test for `x₀`
  (`converged`, 0 iterations); `z₀ = M r₀`, `ρ₀ ≤ 0` (`breakdown`, 0 iterations); per iteration
  `q = A p`, `δ = pᵀ q`, `δ ≤ 0` (`breakdown`, the iteration counted, `x` unchanged), `α = ρ / δ`,
  `x`, `r` updated, the iteration counted, the stopping test (`converged`), the budget (`maxIter`,
  before any `M`), `z = M r`, `ρ' ≤ 0` (`breakdown`), `p`. The stopping test always precedes a
  breakdown test, so a zero residual with a nonnegative threshold is `converged` (this is what the
  finite termination proof uses). `residualNorm = ‖b - A x‖` is recomputed with one more `A` into
  the `q` buffer and `matvecs = iterations + 2` (including the initial and the final residual).
- GMRES, the order (`Impl/GMRES.lean`): one cycle is `start` (`v₀ = r₀ / β`, `g = β e₀`, `g` reset
  on a restart), then steps `z = M vⱼ`, `w = A z`, `Arnoldi.mgs` (the modified Gram–Schmidt of
  Phase 6, reused), `hⱼ₊₁ⱼ = ‖w‖`, the earlier rotations on the column (`applyRotations`), the new
  one (`rotate`: `givens`, `h[j, j] = rⱼⱼ`, `h[j + 1, j] = 0`, `g[j + 1] = -s gⱼ`, `g[j] = c gⱼ`);
  `hⱼ₊₁ⱼ = 0` is a lucky breakdown (`converged` if `rⱼⱼ ≠ 0`, `breakdown` with one solution
  column fewer if `rⱼⱼ = 0`), otherwise `vⱼ₊₁ = w / hⱼ₊₁ⱼ` and the stopping test `|gⱼ₊₁| ≤ thr`.
  The driver (`GMRES.outer`, fuel `maxIt + 1` cycles) computes the true residual of `x` at every
  cycle start, counts the cycle, and tests `β ≤ thr` (`converged`), `β = 0` (`converged`, only with
  a negative threshold), `maxIt ≤ its` (`maxIter`), then runs the cycle with the budget
  `maxIt - its`, `backSolve`, `z ← M (V y)`, `x ← x + z`; only a full cycle with budget left is
  followed by another, and the budget wins over a restart (so a run that uses the budget exactly
  at the end of a cycle starts no further cycle). The cycle length is `restart`, `maxIt` for
  `restart = 0`; the storage (basis `(m + 1)` nested vectors, flat `h`, `cs`, `sn`, `g`, buffers)
  is allocated once, at the full cycle length (so `restart = 0` on a problem of size `n` allocates
  a flat `h` of `(10 n + 1) · 10 n` entries up front, see the Findings); `matvecs = iterations +
  cycles + 1` where `cycles` counts the started cycles, each of which computes one residual, and
  the final residual is the `+ 1`.
- Theory mirrors: `cgThresholdT`, `cgLoopT`, `cgT` with `CGOutcome` (`converged`, `breakdown`,
  `maxIter`, the local copy of `Status`); `GMRESStoreT` (basis `ℕ → E`, `H : ℕ → ℕ → ℝ` by
  `setEntry`, `cs sn g : ℕ → ℝ` by `Function.update`), `startT`, `rotPassStepT`/`applyRotationsT`
  (a fold over `List.range j`), `rotateT`, `gmresStepT` (`mgsT`, the step operator `A (M v)`),
  `cycleT`, `backStepT`/`backSolveT`, `combineT`, `gmresOuterT`, `gmresT`; the operator buffers do
  not exist in the mirror.
- Spec route: `CG.loop_real` and `cg_real` (induction on the fuel; `dot_eq_inner_tensor`,
  `rnorm_eq_norm_tensor`, `rle_real`, `rmax_real`); for GMRES the storage is read by `storeN`
  (`basisN`, `hN`, `vecN`), the loops through `LU.forAllIn'_rco_result` and the local
  `forAllIn'_range'_foldl` (the inner loop of the back substitution and the combination are
  `List.range'` folds), then `step_real`, `cycle_real`, `outer_real` (any storage: the cycle
  reuses it) and `gmres_real` from the zero storage. The status is `CG.statusOf` of the outcome.
- Theory route of each theorem. `cg_minimizes`: the CG invariant `CGInv` (`x - x₀ ∈ Kⱼ`,
  `r = b - A x ∈ Kⱼ₊₁`, `r ⊥ Kⱼ`, `p ∈ Kⱼ₊₁`, `p` `A`-conjugate to `Kⱼ`, `ρ = ‖r‖²`) is carried
  through the loop for every outcome (`cgLoopT_galerkin`: breakdown only at `r = 0`, so also the
  breakdown stops satisfy it), so `x - x⋆` is `A`-orthogonal to `Kₖ` and Pythagoras
  (`energyNorm_le_add_of_orth`) gives the minimum. `cg_finite_termination`: while `r ≠ 0` the
  Krylov spaces grow strictly (`CGResInv.krylov_lt`, `r ∈ Kⱼ₊₁` orthogonal to `Kⱼ`), so after at
  most `n` iterations `Kₙ = ⊤` and `r = 0`, where the zero threshold passes; the dimension is
  `finrank ℝ ℝ^[I] = nI` through a local `FiniteDimensional` instance. `cg_error_le`:
  `exists_poly_chebyshev_bound` (`Chebyshev.T` composed with the affine map of `[μ, L]` to
  `[-1, 1]`, `|T_k| ≤ 1` there, and `T_k((L + μ)/(L - μ)) ≥ ((√κ + 1)/(√κ - 1))ᵏ / 2` through
  `cosh (k θ)`, `θ = log ((s + 1)/(s - 1))`), the spectral reduction `energyNorm_aeval_le` on the
  eigenvector basis of the symmetric `A` (the bounds `μ ≤ λᵢ ≤ L` from the two hypotheses at the
  unit eigenvectors), `aeval_mem_krylov` (`deg < k` gives `p(A) b ∈ Kₖ`) and `p = (divX p) X + 1`.
  `gmres_minimizes`: the rotation algebra (a Givens rotation of the coefficients and of the basis
  pair keeps `Σ aₗ Uₗ`, orthonormality and span), the first-cycle invariant `GmresInv` (the Arnoldi
  relation in the rotated basis `U = rotBasisUpTo`: `A vₗ = Σ_{i ≤ l} Rᵢₗ Uᵢ`, `R` upper
  triangular with positive diagonal, `r₀ = Σ gᵢ Uᵢ`), `cycleT_post` for every outcome,
  `backSolveT_spec` (`R y = g`), so the residual is `gₜ Uₜ` (zero after a lucky breakdown with
  `rⱼⱼ ≠ 0`), orthogonal to `A Kₖ`, and Pythagoras (`GmresPost.minimizes`); a run without a
  restart within the run (`restart = 0 ∨ iterations ≤ restart`) is the first cycle
  (`gmresT_minimizes`). The theorem is for `M = id`, as the base statement.
- Tests (`SciLeanRebornTests/LinearAlgebra.lean`; references in `reference/plan_values.py`):
  `checkCGWith` on the Impl and the base `cgInPlace`, `checkCGPure` (the base `cg` equal to
  `cgInPlace` bit for bit), `checkGMRESCycle`, `checkGMRESWith`, `checkGMRESPure`,
  `Examples.cgLaplacian` and `Examples.gmresConvection`; cases and tolerances are documented at
  each check (CG and GMRES entries and sums within `1.3e-15` / `3.6e-15` of the NumPy models,
  tolerance `1e-13`; the exact lucky breakdowns of the cyclic and nilpotent shifts; the three CG
  breakdowns on dyadic data; GMRES(2) stagnating on the cyclic shift).
- Benchmark `linalg.iterative`: `LinearAlgebra.cg` on the matrix-free 1D Laplacian of size 1000
  with `b = 1`, `rtol = 1e-10`, `atol = 0` (`laplacian1d` in the catalogue of both runners),
  output the largest entry `125250.0` (error `0`: CG terminates exactly after `n / 2 = 500`
  iterations on this dyadic data), `evals` the applications of `A` (`502` in Lean with the two
  residuals, `500` in SciPy); the SciPy runner is `scipy.sparse.linalg.cg` on a `sparse.diags`
  matrix.

## Findings

- Phase 7, nothing is `Proof: hard` left `sorry`: the one hard theorem of the phase, `cg_error_le`,
  is proved (a Chebyshev polynomial bound from Mathlib's `Chebyshev.T` and a spectral reduction on
  the eigenvector basis), and `#print axioms` of `cgInPlace_eq`, `gmresInPlace_eq`, `cg_minimizes`,
  `cg_finite_termination`, `cg_error_le` and `gmres_minimizes` shows only `propext`,
  `Classical.choice` and `Quot.sound`; the base files have no `sorry` of their own
  (`schur_theorem` and `schur_theorem_real` delegate to the two `Proof: hard` `sorry`s of
  `Theory/Schur.lean`, Phase 4), no `Theory/` module imports NumLean and every public declaration of the
  phase has a docstring. NumLean gaps used: `GAP(N18)` (the three CG breakdown tests `δ ≤ 0`,
  `ρ₀ ≤ 0`, `ρ' ≤ 0`; the GMRES lucky breakdown tests `hⱼ₊₁ⱼ = 0` and `rⱼⱼ = 0`, and the start test
  `β = 0`; all exact), `GAP(N16)` (the inner product in `hpos`, and no `Module.Finite` instance
  for `ℝ^[I]`: a local one from `Tensor.finvecEquiv`), `GAP(N19)` (the GMRES basis is a nested
  tensor, read through `basisN`; `basisN_curry_zero` is local), `GAP(N9)` (Lean loops, no Krylov
  kernels), `GAP(N7)` (three temporaries per CG iteration: `α • p`, `α • q`, `β • p`; `(1/β) • r₀`,
  `(1/hⱼ₊₁ⱼ) • w`, `yᵢ • vᵢ` and `x + z` in GMRES) and `GAP(N11)` (the rotated Hessenberg storage
  is flat). No new gap.
- Phase 7, what the theorems do not say. `cg_minimizes`, `cg_finite_termination` and `cg_error_le`
  are for `M = id` (the base statements); a symmetric positive definite preconditioner needs the
  same proofs in the `M`-inner product, not done. `gmres_minimizes` is without preconditioner and
  without a restart within the run; for the restarted run no convergence statement is made (GMRES(m)
  can stagnate: the cyclic shift with `restart = 2` returns `x = 0` after every cycle and ends in
  `maxIter`, tested) and right preconditioning is the same theorem for `A M`, not stated. At `Float`
  the exact breakdown tests only fire on exactly dependent data: an `A` that is positive definite
  only in exact arithmetic or nearly singular continues with a rounding-level `δ`, `ρ'` or
  `hⱼ₊₁ⱼ`.
- Phase 7, measured `Float` behaviour (NumPy models of the recurrences, the same arithmetic as the
  Lean code to the order of summation). CG, tracked against recomputed residual: at the stopping
  iteration of the 50×50 tests the tracked `‖r‖` and the recomputed `‖b - A x‖` agree to `1.8e-15`
  (`choleskyD50`, 8 iterations, `3.4e-10`), `7e-17` (`cgScaled50`, 21 iterations, `4.9e-9`) and
  `2e-16` (Jacobi, 8 iterations, `3.8e-10`); when the iteration is continued past convergence the
  tracked residual goes to `1e-57` while the recomputed one stagnates at `2.4e-14`, `3.9e-14` and
  `2.3e-14` (the attainable accuracy); on the benchmark (the 1D Laplacian of size 1000, `b = 1`) the
  two agree at every iteration (`566.39…`, `354.26…`, `142.13…`, `2.0` after 100, 250, 400, 499
  iterations) and both are exactly `0` after 500, with the exact integers as the solution (so the
  default iteration limit `10 n` and `rtol` do not matter there). The Laplacian of size 20 (10
  iterations) and the generic tests give the same iteration counts in Lean, the NumPy model and
  SciPy's callback (8, 21 and 8 for the three 50×50 CG cases, 27 and 32 for the two unpreconditioned
  GMRES ones, 10 for the convection stencil). GMRES with modified Gram–Schmidt: on the diagonally
  dominant nonsymmetric `gmresA50` the basis loses orthogonality as the residual converges,
  `max |Vᵀ V - I|` is `6e-13`, `4e-9`, `6e-5` and `0.6` after 10, 20, 30 and 40 steps (the
  residual `|g|` is `1e-2`, `2e-6`, `2e-10`, `9e-15`), but the least squares residual `|gⱼ₊₁|`
  and the solution stay right (the true residual of `x = V y` equals `|g|` to rounding, and the
  stopping test fires at step 27); on `hessA50` (condition number 1589) the loss is `7e-14` after 49
  steps, and on the nonnormal convection stencil of size 200 it is `1e-14` for cycles of 50, 100
  and 150 steps; the Arnoldi relation residual stays at `1e-15` to `6e-14`. The Lean code
  agrees with the model to `3.6e-15` in entries and sums.
- Phase 7, memory of `gmresInPlace` with `restart = 0` (not blocking, not changed): the cycle
  length is then `maxIt`, which is `10 n` for `maxIter = 0`, and the storage is allocated once at
  that length, whatever number of steps the run needs. The flat Hessenberg `h` has `(m + 1) · m`
  entries and the basis `(m + 1) · n`: for `n = 1000`, `m = 10000` that is about `1e8` entries
  (about 800 MB) for `h` and `1e7` (80 MB) for the basis, even when the run converges in a few
  steps. The documented contract is memory `O(restart · n)`, which the call meets only when
  `restart` is given (a sensible `restart` is `20` to `50`); with `restart = 0` the caller should
  set a small `cfg.maxIter` too. Fixes that keep the base statements: size the storage by
  `min m n` (in exact arithmetic a cycle breaks down after at most `n` steps; at `Float` the
  exact test may not fire, so the cycle would then have to end as a full one), or grow it by
  doubling; both change the settled storage protocol, so the owner decides.
- Phase 7, benchmark `linalg.iterative` (`n = 1000`, `rtol = 1e-10`, 20 repetitions after a warm-up
  call, eleven runs of each runner on this machine, `uptime` load average `1.3` to `1.9`): in the
  three quiet runs Lean has minimum `8.8` to `9.0 ms` (medians `9.5` to `9.7 ms`) and
  `scipy.sparse.linalg.cg` `6.1` to `6.7 ms`, so Lean is about 1.5 times slower; in eight later
  runs with other plans running both were noisy, Lean `9.3` to `16.7 ms` and SciPy `11.1` to
  `13.8 ms` (minima), which is parity within the noise; errors `0` for both. Not final.
- Stale base texts that need a base-file `decision` (statements and signatures are unchanged; not
  touched), in addition to the two of Phase 6 below: (3) the docstring of `gmresInPlace` calls the
  right preconditioning and the true-residual stopping test "the recommendation for the review",
  and the module docstring of the Krylov solvers section (and the docstring of `cg`) calls restarts,
  preconditioners and further solvers "review questions"; all of it is now the implemented and
  tested behaviour; (4) the 'Skeleton for review' paragraph of the module docstring (1 below) still
  says that the Krylov bodies and proofs are `sorry`.
- Phase 6, nothing is `Proof: hard`: all eleven base theorems of the phase are proved at `ℝ` and
  `#print axioms` of each shows only `propext`, `Classical.choice` and `Quot.sound`. NumLean gaps
  used: `GAP(N18)` (the two exact breakdown tests, and `schur`'s deflation test inherited by the
  Ritz values), `GAP(N16)` (now also the inner product: `Tensor.dot` is not definitionally the
  `InnerProductSpace` inner, `Spec.LinearAlgebra.dot_eq_inner_tensor`), `GAP(N19)` (new: no
  `curry`/`uncurry` lemmas and no `LawfulZero` for a tensor of tensors; `curry_uncurry`,
  `uncurry_curry`, `curry_zero`, `get_zero_nested` are local), `GAP(N9)` (Lean loops, no Krylov
  kernels), `GAP(N7)` (`w - a • v` allocates one temporary per projection) and `GAP(N11)` (the
  Hessenberg storage `h` is flat). One more observation: `HasFlatRepr (Tensor X I) Ks _` needs
  `[Inhabited K]`, so every Impl function that stores a nested tensor takes `[Inhabited R]` and
  `arnoldi`/`lanczos` supply `⟨0⟩` (the instance of `Arnoldi.vec`); this is part of N19.
- Phase 6, measured `Float` behaviour (NumPy model of the recurrence, the same arithmetic as the
  Lean code to the order of summation; the tests check the Lean code at the tolerances above).
  The Arnoldi relation residual `max |A Vₖ - Vₖ₊₁ H̄ₖ|` is `9e-16` (50×50, `k = 20`) and
  `1.3e-15` (`k = 40`); the one-pass modified Gram–Schmidt keeps `max |Vᵀ V - I|` at `4e-16` for
  `k = 20` and `8e-16` for `k = 40` on that matrix. The Lanczos recurrence without
  reorthogonalization loses orthogonality as Ritz values converge: on a symmetric 50×50 matrix
  `max |Vᵀ V - I|` is `4e-16`, `6e-14`, `8e-10`, `5e-5` and `0.4` after 10, 20, 30, 40 and 49 steps
  (relation residual `1.3e-15` at `k = 20`), while on the benchmark's 1D Laplacian of size 2000 with
  `b = 1` it stays at `2e-14` after 60 and 200 steps, since the extreme Ritz values converge
  slowly there. A mathematical breakdown of a generic matrix is not detected at `Float`: for the
  3×3 matrix `[[4,1,2],[1,3,0],[2,-1,1]]` with `b = (1, 2, 3)` and `k = 4` the model has
  `h[3, 2] = 1.0e-15` and `steps = 4` (GAP(N18)); exact breakdowns (the cyclic shift,
  `diag(2, 3, 5)` with `b = e₀`, the dyadic `diag(1, 1, 3, 3)`) are detected.
- Phase 6, `Examples.ritzValues` with the default `cfg.tol = 0` (measured): `schur` of the 5×5
  tridiagonal block runs to `maxIter` (`150 = 30 n` iterations; the status is not returned by
  `ritzValues`) but the five Ritz values are right to `4.0e-15` against `eigvalsh(T₅)`
  (`5.2e-17, 1.1e-16, 1.1e-15, 4.0e-15, 4.0e-15` entry by entry); with `tol = 2.22e-16` the same
  block converges in 7 iterations with error `2.2e-15`. The test tolerance is `1e-12`. So at this
  size the default config gives correct values and a status the caller cannot see; the Phase 4
  question (N18 deflation threshold, or a default `tol = eps`) decides whether `ritzValues`
  should also return the status.
- Phase 6, benchmark `linalg.eigen-iterative` (`n = 2000`, `k = 60`, `tol = eps`, 20 repetitions
  after a warm-up call, eight runs of each runner on this machine, `uptime` load average `0.9` to
  `1.9`): Lean minimum `12.1 ms` (medians `12.4` to `13.2 ms`, one noisier run `16.8 ms`), SciPy
  runner (the same recurrence in NumPy on a `sparse.diags` matrix, then `eigh_tridiagonal`)
  minimum `1.06 ms` in one quiet run and `1.57 ms` in the others (medians `1.6` to `1.8 ms`, one
  noisier run `3.1 ms`), so Lean is about 7 to 8 times slower; errors against the reference
  `2.7e-15` (Lean) and `0` (the runner is the model). Not final: other plans may have been
  running.
- Stale base texts that need a base-file `decision` (statements and signatures are unchanged; not
  touched): (1) the 'Skeleton for review' paragraph of the module docstring of `LinearAlgebra.lean`
  still lists only the Phase 1 delegations and says the proofs are `sorry`; (2) the docstring of
  `arnoldi` and `lanczos` call the single Gram–Schmidt pass and the absence of reorthogonalization
  "the recommendation for the review", which is now the implemented and tested behaviour (the
  Phase 6 measurements above bear on the reorthogonalization question: Lanczos needs it once
  Ritz values converge, Arnoldi's modified Gram–Schmidt did not need it on the tested sizes).
- Phase 5, `svd` with the default `cfg.tol = 0` at `Float` (`GAP(N18)`): the Jacobi test stops only
  on exact zeros, so a generic matrix runs the `30` sweeps to `maxIter`, with `A = U Σ Vᵀ` and
  `Vᵀ V = I` at rounding level (no loss of orthogonality, unlike Phase 4's long run). The wide 2×3
  test matrix ends in `maxIter` also with `tol = eps`: its dependent column underflows (`α = 0`
  makes the threshold `0`), so the N18 fix probably needs an absolute floor, not only a relative
  `max (cfg.tol, machinePrec · √nI)`; the rank-deficient 4×3 test converges, and the exact trigger
  was not established beyond the wide case. See the Phase 5 Findings above.
- Phase 4 (s8), `schur` with the default `cfg.tol = 0` at `Float` (`GAP(N18)`): nothing deflates
  but exact zeros, so a generic matrix converges only where entries underflow to an exact `0`
  (rounding-dependent: the real 3×3 test matrix takes 11 steps instead of 1) and otherwise runs to
  `maxIter` (`30 n` steps). The converged subdiagonal entries keep shrinking into the underflow range (`≈ 1e-160` and below), where the unscaled norm
  `√(x² + y² + z²)` of the bulge reflector (`Schur.chase`, the `dlarfg` formula without its
  rescaling) loses precision. `Q` then stops being orthogonal: `max |Qᵀ Q - I| = 0.12` for the
  50×50 test matrix (measured in Lean: 1500 steps, about 4.5 minutes, because of the subnormal
  arithmetic), and `0.11` for a symmetric 5×5 matrix in a NumPy model. With a positive `tol`
  (e.g. `2.22e-16`) every test matrix converges well before that. The fix is the N18 deflation
  threshold `max (cfg.tol, machinePrec)`; a scaled reflector norm (as in `givens`) would also
  keep `Q` orthogonal. Both change settled conventions, so the owner decides.
