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
  SciLeanReborn as explicit oracles (`DiffFn`, `JacFn`, `DiffObjective`) with stated laws, so
  NumLeanAD can fill them later and differentiate through the (generic, pure) solvers.

## Design

- Specifications on Mathlib types (`ℝ`, normed spaces, `EuclideanSpace`, `Matrix`), in
  `SciLeanReborn/<Area>/Spec/`.
- Implementations on NumLean in `SciLeanReborn/<Area>/`, proved equal to the specifications at
  `R = ℝ` in `SciLeanReborn/<Area>/Transfer/`.
- One set of core abstractions for all areas: `Tol` (absolute + relative tolerance), `Retcode`,
  `Stats`, `Iteration` (every method is a pure state machine run by one driver, with callbacks and
  traces), `Algorithm` (problem / algorithm / options / solution).

Read [`ai/notes/design.md`](ai/notes/design.md) for the architecture and
[`ai/notes/scilean_reborn_plan.md`](ai/notes/scilean_reborn_plan.md) for the phased plan.

## Status

Project skeleton only (2026-10-03). The plan has 15 phases: core abstractions, the ℝ model and
dense linear solves, scalar root finding, nonlinear systems, interpolation, domains and grids,
quadrature rules, adaptive quadrature, explicit/adaptive/implicit ODE solvers, line searches,
multivariate optimization, sensitivities, and an end-to-end parameter-fitting example.

## Build

Requires `../NumLean` (checked out next to this repository and built) and the Mathlib cache.

```bash
lake exe cache get        # Mathlib oleans; never build Mathlib from source
lake build                # libraries SciLeanReborn and SciLeanRebornTests
lake exe scileantests     # run-time tests
lake exe scileanbench     # benchmarks
```

Toolchain `leanprover/lean4:v4.34.1`, Mathlib `v4.34.1`. The executables link NumLean's native
library (`../NumLean/.lake/build/lib/libNumLeanNative.so`).
