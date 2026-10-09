# SciLeanReborn

Basic numerical algorithms in Lean 4, each with a **mathematical specification** and a **fast
implementation**, connected by proved theorems: quadrature, interpolation, ODE solvers, root
finding and optimization (plus the dense linear solves they need).

This is the "SciPy, but verified" layer described in
the blog post *A Vision for Scientific Computing Library in Lean* (2026-02-22; source
`MyLeanBlog/Blog/Posts/VisionForSciLean.lean`): state the mathematical meaning first, implement it efficiently, and prove one theorem
connecting the practical implementation (tolerances, early stopping, logging, buffers) to the
clean specification.

## Relation to other projects

- **[NumLean](../NumLean)** (dependency, by path): multidimensional arrays (`Tensor X I`,
  `R^[n]`), scalar operation classes (`RealModelOps`, `ROps`, …), BLAS-level kernels, folds and
  fast loops (`for_all_fast`). SciLeanReborn's implementations are written on NumLean, generic in
  the scalar `{R : Type} [RealModelOps R Rs]`, and run at `Float`.
- **[SciLean](https://github.com/lecopivo/SciLean)** (legacy, dormant): the original library.
  SciLeanReborn restarts its numerics on NumLean, keeping the ideas (the Optim.jl-style
  optimization interface, ODE steppers, integer-coordinate interpolation) and dropping the
  `sorry`-based proofs and the container-polymorphic vector types.
- **NumLeanAD** (not a dependency yet): automatic differentiation. Derivatives enter
  SciLeanReborn as plain value-and-derivative functions (`fdf`, `fg`, `fgh`), so NumLeanAD can
  supply them later and differentiate through the (generic, pure) solvers.

## Design

- `SciLeanReborn/<Area>.lean` and `<Area>/Basic.lean` are the public API; they delegate everything:
  entry points are `def`s that call the `<Area>/Impl/` functions (Impl is internal; users see only the base names), theorems are one-line applications of
  `<Area>/Spec/` or `<Area>/Theory/` theorems.
- `Theory/`: mathematics on Mathlib types only (`ℝ`, `Matrix`, `EuclideanSpace`, …).
- `Impl/`: NumLean implementation, generic in `[RealModelOps R Rs]`, runs at `Float`.
- `Spec/`: proves at `ℝ` that `Impl` satisfies `Theory`. `LinearAlgebra/` is a public area (`LinearAlgebra.lean`, `LinearAlgebra/Basic.lean`) with Theory/Impl/Spec of its own; its `Impl/` (LU, tridiagonal) is still shared with root finding, interpolation and optimization.
- `SciLeanReborn/Examples.lean` is built separately; tests live in `SciLeanRebornTests/<Area>.lean`.
- Equivalents in SciPy/Julia/GSL and the benchmark problems: [`COMPARISON.md`](COMPARISON.md).

Read [`ai/notes/scilean_reborn_fill_plan.md`](ai/notes/scilean_reborn_fill_plan.md) for the plan
and [`ai/notes/design.md`](ai/notes/design.md) for the algorithms (its §2.1 layout and §4 core
abstractions are superseded).

## Status

The thin public API is in place (PR #2: root finding, quadrature, interpolation, optimization).
The fill plan completes it: Phase 0 the Theory/Impl/Spec layout, Phases 1–4 the four areas,
Phase 5 the ODE public API skeleton. Phase 1 is done: root finding (`bisection`, `brent`,
`findZero`, `secant`, `newton`, `newtonSystem`, with the dense LU it uses) is implemented and
proved, tested against SciPy and benchmarked. Phase 2 is done: quadrature (`Rule` constructors with
`apply`/`composite`, the checked `gaussLegendre`, `gaussKronrod`, `clenshawCurtis`, `trapezoid`,
`simpson`, adaptive `integrate` and `integrateOn`) is implemented and proved except the exact
Peano-kernel bound of the composite Gauss rule (the one `Proof: hard` `sorry`), tested against
SciPy and benchmarked. Phase 3 is done: interpolation (`nearest`, `linear`, the cubic spline with
its four boundary conditions by the Thomas tridiagonal solves, barycentric Lagrange,
`chebyshevNodes`, `deriv`, `integral`, `Interp2D.eval`) is implemented and proved except the
clamped spline bound `5/384 h⁴` (Hall–Meyer; the one `Proof: hard` `sorry`), tested against SciPy
and benchmarked. Phase 4 is done: optimization (`minimize` with `gradientDescent`, `bfgs`, `lbfgs`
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
(`Examples.lean`), the method-of-lines heat equation with an in-place right-hand side on `n = 2001`
unknowns (exact semi-discrete solution, bitwise agreement with the out-of-place and storing solvers,
RK45's counts), a test that the final-state in-place path keeps its memory independent of the step
count and allocates no state-sized buffer per step, and benchmarks against SciPy `solve_ivp` on the
Lotka–Volterra, Van der Pol, decay and heat problems (the storing `solve` is about 4 times faster
than SciPy's on the small ones, with identical step counts). Everything in the ODE area is
implemented and proved at ℝ except `solve_tendsto`, which stays `sorry` (`Proof: hard`).

The linear algebra plan (`ai/notes/scilean_reborn_linalg_plan.md`) wrote the public API skeleton of
the area, stopped for the owner's review: `LinearAlgebra/Basic.lean` (the factorization structures
`LU`, `Cholesky`, `QR`, `Hessenberg`, `Schur`, `SVD`, the Krylov decompositions `Arnoldi` and
`Lanczos`, and `Config`/`Status`/`Result`) and `LinearAlgebra.lean` (LU, triangular and
tridiagonal solves, Cholesky, Householder QR and least squares, Hessenberg and real Schur form,
SVD and minimum-norm least squares, Arnoldi, Lanczos and Ritz values, and the matrix-free `cg` and
`gmres` with in-place variants), with the specification theorems at ℝ. Bodies and proofs are
`sorry` except the LU, upper triangular and tridiagonal solves, which delegate to the existing
`Impl`, and the theorems that follow from the existing `Spec`. The questions for the review are in
the plan note; the remaining phases are revised after it.

## Build

Requires `../NumLean` (checked out next to this repository and built) and the Mathlib cache.

```bash
lake exe cache get        # Mathlib oleans; never build Mathlib from source
lake build SciLeanReborn SciLeanRebornTests scileantests SciLeanReborn.Examples
lake exe scileantests     # run-time tests
lake exe scileanbench     # benchmarks
```

Toolchain `leanprover/lean4:v4.34.1`, Mathlib `v4.34.1`. The executables link NumLean's native
library (`../NumLean/.lake/build/lib/libNumLeanNative.so`).
