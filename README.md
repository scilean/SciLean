# SciLean

(Repository and Lean namespace are still called `SciLean`; the name is going to be dropped.)

Basic numerical algorithms in Lean 4, each with a **mathematical specification** and a **fast
implementation**, connected by proved theorems: quadrature, interpolation, ODE solvers, root
finding, optimization, linear algebra and finite differences (stencils, grid operators, ENO/WENO
conservation laws and compact schemes).

This is the "SciPy, but verified" layer described in
the blog post *A Vision for Scientific Computing Library in Lean* (2026-02-22; source
`MyLeanBlog/Blog/Posts/VisionForSciLean.lean`): state the mathematical meaning first, implement it efficiently, and prove one theorem
connecting the practical implementation (tolerances, early stopping, logging, buffers) to the
clean specification.

## Relation to other projects

- **[NumLean](https://github.com/scilean/NumLean)** (git dependency on its `master`, locked in `lake-manifest.json`): multidimensional arrays (`Tensor X I`,
  `R^[n]`), scalar operation classes (`RealModelOps`, `ROps`, …), BLAS-level kernels, folds and
  fast loops (`for_all_fast`). SciLean's implementations are written on NumLean, generic in
  the scalar `{R : Type} [RealModelOps R Rs]` and in the state type `X` (through NumLean's mixins,
  see Design), and run at `Float`.
- **[SciLean](https://github.com/lecopivo/SciLean)** (legacy, dormant): the original library.
  SciLean restarts its numerics on NumLean, keeping the ideas (the Optim.jl-style
  optimization interface, ODE steppers, integer-coordinate interpolation) and dropping the
  `sorry`-based proofs and the container-polymorphic vector types.
- **NumLeanAD** (not a dependency yet): automatic differentiation. Derivatives enter
  SciLean as plain value-and-derivative functions (`fdf`, `fg`, `fgh`), so NumLeanAD can
  supply them later and differentiate through the (generic, pure) solvers.

## Design

- **Where to look.** `SciLean.lean` lists the areas; each `SciLean/<Area>.lean` is the
  umbrella with a map of its files. Everything outside `<Area>/Internal/` is the public API and is
  written to be read:
  - `<Area>/Types.lean`: the shared structures (`Config`, `Status`, `Result`, factorizations).
  - `<Area>/Basic.lean` and `<Area>/Spec.lean`: the entry points, and the statements about them
    (what they compute, what they guarantee). A large area has one pair per topic instead:
    `LinearAlgebra/Direct.lean` and `LinearAlgebra/DirectSpec.lean`, and so on. A topic may add
    category files `<Topic>Spec.lean`, `<Topic>Consistency.lean`, … (design §2.2) next to `Basic.lean`,
    without a `<Topic>.lean`.
- **`<Area>/Internal/` is machine-written** and not meant to be read; the statements above are the
  contract. Entry points are `def`s that call `Internal/Impl/`, theorems are one-line applications
  of `Internal/Spec/` or `Internal/Theory/` theorems.
  - `Internal/Theory/`: mathematics on Mathlib types only (`ℝ`, `Matrix`, `EuclideanSpace`, …).
  - `Internal/Impl/`: NumLean implementation, generic in `[RealModelOps R Rs]`, runs at `Float`.
  - `Internal/Spec/`: proves at `ℝ` that `Impl` satisfies `Theory`. The `Impl` of LU and
    tridiagonal solves in `LinearAlgebra/Internal/Impl/` is shared with root finding,
    interpolation and optimization.
- `scripts/check_layout.py` checks the rules: every module outside `Internal/` is listed in its
  umbrella, and the files outside `Internal/` stay short and free of long proofs.
- **States are general vector spaces.** Implementations are generic in the scalar and in the state
  type `X` (`R^[I]`, nested tensors, products, `Complex64^[I]` over `Float`), carried by NumLean's
  mixins, one per operation (`AddGroupOps`, `SMul`, `Axpy`, `Inner`, `RNorm`, and `CopyInto` for
  in-place forms); component-wise algorithms (dense factorizations, stencils, `ErrorNorm.wrms`,
  `Y^[n]` tables) keep `R^[I]` or take `HasFlatRepr`/`HasDefaultFlatRepr`. See `ai/notes/design.md` §3.
- Examples are not in the library: they live in the top-level Lake library `SciLeanExamples` (not a
  default target, not imported by `SciLean`; `SciLeanTests` imports it, so `lake build SciLeanTests`
  builds every example, and `lake build SciLeanExamples` builds it alone). One human file
  `SciLeanExamples/<Name>.lean` per example (with its guarantee in `SciLeanExamples/<Name>Spec.lean`
  where it has one), its machine-written code under
  `SciLeanExamples/<Name>/Internal/`, namespaces `SciLean.Examples.…`; the umbrella
  `SciLeanExamples.lean` imports them all. `SciLeanExamples/Usage.lean` and
  `SciLeanExamples/UsageGeneral.lean` are the usage tour (a product state `(u, p)` through the
  explicit ODE solver and GMRES, a complex Schrödinger model); tests live in `SciLeanTests/<Area>.lean`.
  `SciLeanExamples/Schrodinger.lean`: the ground-state energy of an electron on a ring (a periodic
  1D potential) and its
  derivative in a parameter of the potential, with the convergence theorems in
  `SciLeanExamples/SchrodingerSpec.lean`. Both theorems are proved without `sorry`, assuming a
  ground state exists.
- Equivalents in SciPy/Julia/GSL and the benchmark problems: [`COMPARISON.md`](COMPARISON.md).

Read the plan notes in [`ai/notes/`](ai/notes/) (`scilean_reborn_*_plan.md`) for the plans
and [`ai/notes/design.md`](ai/notes/design.md) for the algorithms (its §2.1 layout and §4 core
abstractions are superseded).

## Status

**Complex scope.** Complex `K` is implemented and tested (CG, GMRES, Arnoldi, the Schrödinger example),
but every Spec is at `K := ℝ`, so complex Krylov is tested, not proved. Ritz values are real only and
Lanczos is real only: complex Ritz values and complex Lanczos are not offered. This is a recorded scope
decision.

The thin public API is in place (PR #2: root finding, quadrature, interpolation, optimization).
The fill plan completes it: Phase 0 the layout, Phases 1–4 the four areas,
Phase 5 the ODE public API skeleton. Phase 1 is done: root finding (`bisection`, `brent`,
`findZero`, `secant`, `newton`, `newtonSystem`, with the dense LU it uses) is implemented and
proved, tested against SciPy and benchmarked. Phase 2 is done: quadrature (`Rule` constructors with
`apply`/`composite`, the checked `gaussLegendre`, `gaussKronrod`, `clenshawCurtis`, `trapezoid`,
`simpson`, adaptive `integrate` and `integrateOn`) is implemented and proved except the exact
Peano-kernel bound of the composite Gauss rule (the one `Proof: hard` `sorry`), tested against
SciPy and benchmarked; the composite rules have proved consistency, stability, convergence and floating-point rounding bounds (`Rule.composite_rounding_le`, `Rule.composite_rounding_integral_le`) checked at `Float`. Phase 3 is done: interpolation (`nearest`, `linear`, the cubic spline with
its four boundary conditions by the Thomas tridiagonal solves, barycentric Lagrange,
`chebyshevNodes`, `deriv`, `integral`, `Interp2D.eval`) is implemented and proved except the
clamped spline bound `5/384 h⁴` (Hall–Meyer; the one `Proof: hard` `sorry`), tested against SciPy
and benchmarked. Phase 4 is done: optimization (`minimize` with `gradientDescent`, `lbfgs`, and `minimizeBFGS`
× `fixed`, `backtracking`, `strongWolfe`, `minimizeNewton`, `nelderMead`, `minimize1D`,
`goldenSection`) is implemented and proved, including the `gdStep_rate` bound (Nesterov 2.1.14),
with no `sorry` left, tested against SciPy and benchmarked. Phase 5 wrote the ODE public API
skeleton (`solve`, `solveFixed`, `Result.eval`, `solveUntil`, `step`, and the final-state solvers
`solveFinal`, `solveFixedFinal`, `solveUntilFinal` with in-place variants that keep memory
`O(state)`; the explicit methods `euler`,
`midpoint`, `heun`, `ralston`, `heunEuler`, `rk4`, `dopri5`, `tsit5` and `custom` tableaus given as
data `Tableau R s`; the error theorems and the specification claims at ℝ); the skeleton was revised
after the owner's review of 2026-10-08. ODE Phase 1 implemented `step`, `stepError` and `errorNorm`
and proved the one-step theorems. ODE Phase 2 is done: the fixed-step solvers `solveFixed`,
`solveFixedFinal` and `solveFixedFinalInPlace` are implemented and proved (`solveFixed_eq_iterate`,
`solveFixed_sizes`, `solveFixedFinal_eq`, `solveFixed_error_le` with the discrete Grönwall bound),
tested by convergence tables of every method and the Lotka–Volterra RK4 example against SciPy.
ODE Phase 3 is done: the adaptive solver `solve` with `solveFinal` and `solveFinalInPlace`
(initial step, error control, FSAL, step doubling) is implemented and proved (`solve_accepted`,
`solve_ts_strictMono`, `solve_sizes`, `solve_success_end`, `solve_error_le`), tested against SciPy
`solve_ivp`; `solve_tendsto` stays `sorry`. ODE Phase 4 is done: the dense output `Result.eval` (cubic Hermite,
with the error bound `solve_eval_error_le`) and the event solvers `solveUntil` and
`solveUntilFinalInPlace` (Brent on the interpolant) are implemented and proved (`solve_eval_node`,
`solve_eval_error_le`, `solveUntilFinalInPlace_eq`, `solveUntilFinal_eq`), tested against the exact
solution and SciPy. ODE Phase 5 is done, and with it the ODE plan: examples for every entry point
(`SciLeanExamples/Usage.lean`), the method-of-lines heat equation with an in-place right-hand side on `n = 2001`
unknowns (exact semi-discrete solution, bitwise agreement with the out-of-place and storing solvers,
RK45's counts), a test that the final-state in-place path keeps its memory independent of the step
count and allocates no state-sized buffer per step, and benchmarks against SciPy `solve_ivp` on the
Lotka–Volterra, Van der Pol, decay and heat problems (the storing `solve` is about 4 times faster
than SciPy's on the small ones, with identical step counts). Everything in the ODE area is
implemented and proved at ℝ except `solve_tendsto`, which stays `sorry` (`Proof: hard`).

The linear algebra plan (`ai/notes/scilean_reborn_linalg_plan.md`) wrote the public API skeleton of
the area, stopped for the owner's review: `LinearAlgebra/Types.lean` (the factorization structures
`LU`, `Cholesky`, `QR`, `Hessenberg`, `Schur`, `SVD`, the Krylov decompositions `Arnoldi` and
`Lanczos`, and `Config`/`Status`/`Result`) and `LinearAlgebra.lean` (LU, triangular and
tridiagonal solves, Cholesky, Householder QR and least squares, Hessenberg and real Schur form,
SVD and minimum-norm least squares, Arnoldi, Lanczos and Ritz values, and the matrix-free `cg` and
`gmres` with in-place variants), with the specification theorems at ℝ. Bodies and proofs are
`sorry` except the direct solvers of Phase 2, the orthogonal transformations of Phase 3 and the
Schur form and eigenvalues of Phase 4, the SVD of Phase 5, the Krylov subspaces of Phase 6 and the Krylov solvers of Phase 7, which are implemented, proved and tested (and benchmarked against SciPy): LU with partial pivoting (`LU.factor`, `solve`, `lower`, `upper`,
`det`, `factor_spec`, `factor_isSome_iff`, `det_eq`), the lower and upper triangular solves,
Cholesky (`factor`, `solve`, `factor_spec`, `factor_isSome_iff`, `mulVec_solve`) and the
tridiagonal solves. Phase 2 is done and no `Proof: hard` theorem of it is left `sorry`
(`Cholesky.factor_isSome_iff` turned out routine and is proved). Phase 3 is done: Householder QR in
the compact `geqrf` form (`QR.factor`, `QR.applyQT`, `QR.applyQ`, `QR.q`, `QR.r`), `givens` and
full-rank least squares by QR (`lstsq`) are implemented, proved (`householderMatrix_transpose`,
`householderMatrix_orthogonal`, `QR.factor_spec`, `QR.applyQ_applyQT`, `QR.applyQT_norm`,
`QR.applyQT_eq_q`, `givens_spec`, `lstsq_isMin`, `lstsq_isSome_iff`, `lstsq_unique`, none `Proof:
hard`), tested against SciPy and NumPy and benchmarked (`linalg.qr`). Phase 4 is done: the
Hessenberg reduction (`hessenberg`), the real Schur form by the Francis double-shift QR algorithm
(`schur`, with deflation, `2 × 2` standardization, exceptional shifts and an iteration limit) and
`Schur.eigenvalues` are implemented, proved (`hessenberg_spec`, `schur_spec`, `schur_spec_exact`,
`schur_eigenvalues`), tested against SciPy and NumPy and benchmarked (`linalg.eigen`);
`schur_theorem` and `schur_theorem_real` are stated and left `sorry` (`Proof: hard`). Phase 5 is
done: the thin SVD by one-sided Jacobi (`svd`, row-cyclic sweeps with Rutishauser rotations and a
final stable sort), the truncation `SVD.truncate` and the minimum-norm least squares `lstsqMinNorm`
are implemented, proved (`svd_spec`, `IsSVD.sigma_eq_singularValues`,
`svd_sigma_eq_singularValues`, `eckart_young` in the spectral norm, `SVD.truncate_spec`,
`SVD.truncate_isMin`, `lstsqMinNorm_spec`; none `Proof: hard`, no `sorry` left), tested against
SciPy and NumPy and benchmarked (`linalg.svd`). Phase 6 is done: the Arnoldi process (`arnoldi`,
modified Gram–Schmidt, one pass), the Lanczos three-term recurrence (`lanczos`, and `lanczosCoeffs`
without the basis, with the same coefficients bit for bit), the Ritz blocks and the Ritz values
(`Arnoldi.ritzValues`, `LanczosCoeffs.ritzValues` through `schur`) are implemented on matrix-free
operators with an exact breakdown test and no reorthogonalization, proved at ℝ (`arnoldi_orthonormal`,
`arnoldi_span`, `arnoldi_relation`, `arnoldi_breakdown`, `lanczos_eq_arnoldi`, `ritzValues_spec`,
`ritzValues_charpoly`, `ritzValues_exact_of_breakdown` for Arnoldi and Lanczos; none `Proof: hard`,
no `sorry` left in the Krylov subspaces section), tested against NumPy models of the same
recurrences and `eigvals`/`eigvalsh` of the Ritz blocks, and benchmarked (`linalg.eigen-iterative`:
60 Lanczos steps and the Ritz values on the 1D Laplacian of size 2000, against the same recurrence
in NumPy, since SciPy has no fixed-`k` Lanczos); `Examples.ritzValues` is computable. Phase 7 is
done: preconditioned conjugate gradients (`cgInPlace`, and `cg` defined from it) and restarted
GMRES with right preconditioning (`gmresInPlace` and `gmres`; modified Gram–Schmidt, Givens
rotations) are implemented on matrix-free in-place operators, with the stopping tests, breakdown
statuses and counts (`matvecs = iterations + 2`, `iterations + cycles + 1`) of their docstrings,
proved at ℝ (`cgInPlace_eq`, `gmresInPlace_eq`; `cg_minimizes` (optimality in the energy norm),
`cg_finite_termination`, `cg_error_le` (the condition-number bound, through a Chebyshev polynomial
bound proved from Mathlib's Chebyshev polynomials) and `gmres_minimizes` (without a restart within
the run); none `Proof: hard` is left `sorry`), tested against `scipy.sparse.linalg.cg` and `gmres`
and NumPy models of the same recurrences, and benchmarked (`linalg.iterative`: CG on the 1D
Laplacian of size 1000); `Examples.cgLaplacian` and `Examples.gmresConvection` are computable. The
only `sorry` left in the linear algebra area is the two `Proof: hard` Schur theorems of Phase 4
(`schur_theorem`, `schur_theorem_real`, in `LinearAlgebra/Internal/Theory/Schur.lean`). The questions for the review are in
the plan note.

The finite differences plan (`ai/notes/scilean_reborn_findiff_plan.md`) has written the public API skeleton of the area
`FiniteDifferences` (namespace `FinDiff`) and stopped for the owner's review: `Types.lean`
(`Stencil`, `Boundary`, `Derivatives.Config`/`Status`/`Result`, `Reconstruction`,
`ConservationLaw`, `Limiter`, `Flux`, `Scheme`, `Compact`), six topic files with their `…Spec`
files (`Stencils`:
Fornberg weights and named stencils; `Derivatives`: `derivative` with Richardson extrapolation,
`gradient`, `jacobian`, `hessian`; `Operators`: 1D and 2D Laplacians, matrix and tridiagonal
form, `poisson1D`; `Reconstruction`: ENO2/3, WENO3, WENO5-JS, WENO-Z; `ConservationLaws`: fluxes,
limiters, WENO and MUSCL right-hand sides, `cflStep`, SSP-RK2/3 tableaus; `Compact`: Lele's
tridiagonal schemes), the Mathlib-only definitions in `Internal/Theory/`, the examples of
`SciLeanExamples/Usage.lean` and a test scaffold. Bodies and proofs are `sorry`; only the data of `Types.lean`
is run by the tests. The questions for the review are in the plan note. Phase 2 is done:
`fornberg`, `Stencil.uniform`, the eight named stencils, `Stencil.applyAt` and
`Stencil.apply` / `applyInPlace` with every `Boundary` (periodic, Dirichlet, Neumann, one-sided
Fornberg windows) are implemented and proved at ℝ (the 15 theorems of `StencilsSpec`, none
`Proof: hard`, no `sorry`): the Vandermonde system and uniqueness of the weights, the
correctness of Fornberg's recursion, exactness on polynomials of degree `< k`, the Taylor bound,
the closed forms of the named stencils and the entry formula of `apply`. They are tested against
Fornberg's tables, the NumPy Vandermonde solve (nonuniform nodes), a NumPy model of every
boundary on small arrays, and the measured orders of `central2` / `central4` on `sin`.
Phase 3 is done: `derivative` (the automatic step, every point evaluated once, the Richardson
table with its stopping rules), `gradient`, `jacobian` and `hessian` are implemented and proved
at ℝ (the 15 theorems of `DerivativesSpec`, none `Proof: hard`, no `sorry`): the table is the
Theory recurrence, the truncation bounds `h² M / 6` and `h⁴ M / 288`, the coordinate formulas.
They are tested against SciPy (`differentiate.derivative` / `jacobian` / `hessian` and
`optimize.approx_fprime`) and benchmarked (`diff.finite`), and `Examples.rosenbrockFD` and
`Examples.circleLineFD` pass an FD gradient to `Optim.minimize` and an FD Jacobian to
`Roots.newtonSystem`.
Phase 4 is done: the grid operators `Stencil.applyAxis` (on `R^[n, m]`, flat row-major storage), `laplacian2D` (and in
place), `Stencil.toMatrix`, `Stencil.tridiagonal`, `laplacian1D` and `poisson1D` (Dirichlet, by `solveTridiagonal`) are
implemented, and `Examples.poisson2D` solves `−Δu = f` by `cg`. All 14 theorems of `OperatorsSpec` are proved (no
`sorry`, axioms only `propext`, `Classical.choice`, `Quot.sound`): `toMatrix` and `tridiagonal` against `apply`,
`laplacian2D` as the sum of the axis operators, symmetry and positive definiteness of the Dirichlet negative Laplacian,
its sine eigenvectors (the eigenvalue theorem turned out `Proof: medium`, not `hard`), second-order consistency
(`h² M / 12`), constants in the kernel of the Neumann/periodic/one-sided operators, and `poisson1D` solves the
tridiagonal system and succeeds for `h ≠ 0`. They are tested against `scipy.sparse.diags`, `solve_banded` and SciPy's
`cg` iteration counts (31, 66, 132, 266 for `b = 1` at `n = 16 … 128`) with measured second order, and benchmarked
(`pde.operators`: the 2D Laplacian at `512 × 512` about 2.6× NumPy, the `cg` solves at `128 × 128`). The `oneSided`
decision (b): boundary rows keep the formal order, using a window of `max k (order + derivative)` nodes.
Phase 5 is done: `reconstruct` / `reconstructInPlace` return the left and right interface values `(u⁻, u⁺)` of
cell averages for the five methods (`eno2`, `eno3`, `weno3`, `weno5` Jiang–Shu, `wenoZ5`; any `ε`, `p`) with
periodic, Dirichlet, Neumann (at unit spacing) and one-sided (nearest cell) ghost cells, in one loop that writes
both buffers once. The `ReconstructionSpec` theorems are all proved (no `sorry`, axioms only `propext`,
`Classical.choice`, `Quot.sound`), including the two that were planned `Proof: hard`: the substencil coefficients and
their exactness, positivity, normalization and the min/max bound of the weights, polynomial exactness of every
method, `reconstruct_periodic` / `reconstructInPlace_eq`, and the smooth-data weight bounds and the fifth order
of WENO5-JS and WENO-Z with explicit constants (for fixed `ε`, `h ≤ 1`; the constants grow like `ε^{-p}`). They are
tested against a NumPy model of the same formulas (the 9 configurations × 4 boundaries), exact polynomial
reconstructions (degree `< r` to `2e-16`), measured orders on `sin` (ENO2 2, ENO3 3, WENO5 and WENO-Z 5, WENO-Z about
6× more accurate) and the overshoot on steps (`≤ 1e-11` for the default `ε`), and benchmarked (`pde.weno`: WENO5 at
`n = 10⁵`, about 2.5–4.5× faster than vectorized NumPy). The cell-average conventions, the ghost rules (an open
question for the owner) and the numbers are in the plan note.
Phase 6 is done: `rhs` / `rhsInPlace` (WENO5 by flux splitting `f^± = (f ± α u) / 2`, or MUSCL with the minmod, van Leer,
superbee and monotonized-central limiters, for the Lax–Friedrichs, global Lax–Friedrichs and Rusanov fluxes, with every
`Boundary`), `cflStep` and the tableaus `sspRK2` / `sspRK3` (for `ODE.Method.custom`) are implemented, and
`Examples.advectionWENO` and `Examples.burgersMUSCL` integrate them by `ODE.solveFixedFinalInPlace`. All 21 theorems of
`ConservationLawsSpec` are proved (no `sorry`, axioms only `propext`, `Classical.choice`, `Quot.sound`): flux
consistency and monotonicity, Sweby's region, `rhsInPlace` is the Theory flux-difference formula, periodic
conservation, constants have zero right-hand side, the SSP convex-combination identities of the custom tableaus, and
Harten's lemma (forward Euler with the Lax–Friedrichs flux is TVD under the CFL condition), which turned out routine and
is proved, not `Proof: hard`. They are tested against a NumPy model (3 laws × 12 schemes × 4 boundaries), the measured
orders on linear advection (WENO5 5 in space, MUSCL-minmod about 2 in `L¹`), Burgers shocks and rarefactions against
the exact solutions (first order in `L¹`), conservation to rounding and the total variation of MUSCL-minmod, and
benchmarked (`pde.conservation`: Burgers by WENO5 + SSP-RK3 at `n = 10⁴` to `t = 1`, about 2× faster than vectorized
NumPy). Phase 7 is done and the plan is finished: the compact (Padé) schemes of Lele (`Compact.first4`,
`first6`, `second4`, `applyPeriodic` by the cyclic and `applyClosed` with the one-sided closures by the plain
tridiagonal solve) are implemented and proved at ℝ (all 21 theorems of `CompactSpec`, no `sorry`, axioms only
`propext`, `Classical.choice`, `Quot.sound`): the closed forms of the right sides, exactness on polynomials of degree
`≤ 4` / `5` / `6`, the Taylor bounds, strict diagonal dominance for `|α| < 1/2`, the solve is the unique solution of
the system, and the solvability of Lele's closures, which are not diagonally dominant (`first4`, `first6` for
`n ≥ 4`, `second4` for `n ≥ 5`). By the owner's decision of 2026-10-16, `applyClosed` is `none` for `n < 4` and
`applyClosed_closure` assumes that the closure reads the nodes `0 … 3`. They are tested against `scipy.linalg.solve_banded`
and `solve_circulant` (the solve only), the measured orders (4, 6 and 3 with the closures), and benchmarked
(`pde.compact`: the sixth-order derivative at `n = 10⁵`, about 1.3–1.7× the time of SciPy).

The stiff ODE plan (`ai/notes/scilean_reborn_stiff_plan.md`) has written the public API skeleton of the implicit
solvers (mass-matrix form with an invertible `M`) and Newton–Krylov, and stopped for the owner's review (Phase 1; the run stops
with a `decision`). It adds to `ODE`: the types `ImplicitTableau`, `ImplicitMethod` (`theta`, `backwardEuler`,
`crankNicolson`, `sdirk2`, `esdirk32`, `esdirk43`, `bdf`, `customDIRK`), the stage-solver oracle `StageSolver`
(`applyMass`, Jacobian, factorization and solve; `M` is invertible and applied only through `applyMass`, so no solver
takes a mass argument), `ImplicitConfig`, `ImplicitStatus` and the results; the functions
`stepImplicit`, `solveImplicit`, `solveImplicitFixed`, the final-state and in-place solvers, the adapters
`StageSolver.dense` (LU) and `StageSolver.krylov` (GMRES), both taking the mass operator, in
`ODE/Implicit.lean`, with the statements of `ODE/ImplicitMethodsSpec.lean` and `ODE/ImplicitSpec.lean` over the
Mathlib-only Theory in `ODE/Internal/Theory/` (DIRK and θ steps, order conditions, stability functions, variable-step
BDF2). It adds to `RootFinding`: `newtonKrylov` / `newtonKrylovInPlace` (matrix-free inexact
Newton with GMRES, Eisenstat–Walker forcing and a backtracking line search) with their statements and the
inexact-Newton Theory. Bodies and proofs are `sorry` except the data (the method helpers, the θ, backward Euler and
SDIRK2 tableaus, the pure variants defined from the in-place ones), the definitional `…InPlace_eq` equalities and the
stage residual bound; the `Proof: hard` statements are BDF2 zero stability, the DIRK order theorem and
the inexact-Newton local convergence. By the owner's decision of 2026-10-19, `FiniteDifferences` has the public
directional difference `Derivatives.jvp` / `jvpInPlace` (the matrix-free fallback of `newtonKrylov`), implemented,
proved at ℝ (`DerivativesSpec`: the stencil formula, `forward1`, the reuse of a known `f x`, consistency, the in-place
equality) and tested. The settled details and the questions for the review are in the plan note.

The generalization plan (`ai/notes/scilean_reborn_generalization_plan.md`) lets the algorithms work on general vector
spaces `X` (products, nested tensors, complex states with real time) through the NumLean mixins instead of `R^[I]`.
The plan is finished (Phases 1–7 are done): the Krylov methods (CG, GMRES, Arnoldi, Lanczos, Ritz values) run on a general state type `X` with a named scalar `K` and a `KrylovConfig`, their theorems are stated on a generic `AdjointSpace` `X`, and they are tested at `Float^[n]`, a product, a nested tensor and `Complex64^[I]`; the quadrature rules and adaptive integration take values in a generic `Y` (their theorems are stated at a generic value type in `rnorm`) and are tested at a product, a nested tensor and `Complex64^[I]`, while interpolation and tridiagonal tables stay `Y^[n]` with `HasDefaultFlatRepr Y` (tensors and products of them); the explicit ODE solvers (`step`, `solveFixed*`, `solve*`, `solveUntil*`, dense output) run on a general `X` with a trailing error norm (`ErrorNorm`: `wrms`, `normwise`), their theorems are stated at a generic `X` (the error bounds in `rnorm`), and they are tested at a product (a split oscillator), a nested tensor and a complex Schrödinger model with real time; Phase 5 put the implicit ODE API (`StageSolver R X σ` with `.dense` on flat storage and `.krylov`, `stepImplicit`, `solveImplicit*` with the same trailing error norm), Newton–Krylov (`NewtonKrylov.Config.ofDim`) and the finite-difference Jacobian-vector product on a general `X` (the JVP implemented, proved and tested at a product, a nested tensor and `Complex64^[I]`; the implicit solvers and Newton–Krylov keep `sorry` bodies for the stiff plan). Phase 6 put the optimizers on a general `X` (`minimize` with `gradientDescent` and `lbfgs`, line searches by `Axpy.axpy`/`Inner.inner`, the L-BFGS history an `Array X` ring, `minimizeBFGS` at `R^[I]`, theorems at a generic `X` including `gdStep_rate` through `WithLp 2 X`), tested at a product, a nested tensor and `Complex64^[I]` against flat twins. Phase 7 added the examples (`SciLeanExamples/UsageGeneral.lean`: a staggered-grid acoustic model with the product state `(u, p)` through the explicit ODE solver and GMRES, and a complex Schrödinger model by `ODE.solve` and a Crank–Nicolson step with `gmres (K := Complex64)`), the documentation (`design.md` §3 and §12, `COMPARISON.md`) and the benchmark re-run against the start of the plan: no row regresses on its median, with the same evaluation counts and errors, and the only slower row by minimum time is `optim.lbfgs` at `Float^[2]` (0.137 → 0.19 ms, NumLean gap N27, accepted). The stiff ODE plan is ready to resume on the generalized API.

## Build

Requires the Mathlib cache. NumLean is a git dependency on `github.com/scilean/NumLean` `master`,
locked to a commit in `lake-manifest.json` (bump with `lake update NumLean`) and fetched into
`.lake/packages/NumLean` by Lake.

```bash
lake exe cache get        # Mathlib oleans; never build Mathlib from source
lake build SciLean SciLeanTests scileantests SciLeanExamples
lake exe scileantests     # run-time tests
lake exe scileanbench     # benchmarks
```

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`. The executables link NumLean's native
library (`.lake/packages/NumLean/.lake/build/lib/libNumLeanNative.so`).

## Documentation and CI

The website and API documentation live in the separate SciLeanDocs repository
(<https://scilean.github.io/>), updated once per toolchain bump; it does not cover SciLean yet.
`scripts/comparison_site.py` regenerates `COMPARISON.md` and `docs/index.html` from `comparison.json`.

`.github/workflows/ci.yml` builds the library and runs the tests. While `scilean/NumLean` is private,
it fetches through the read-only App `scilean-ci`, whose key is the repository secret
`SCILEAN_CI_APP_KEY`.
