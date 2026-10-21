# SciLeanReborn: algorithms on general vector spaces

Workflow-allowed-paths: SciLeanReborn/, SciLeanReborn.lean, SciLeanRebornTests/, SciLeanRebornTests.lean, README.md, COMPARISON.md, comparison.json, docs/, scripts/, ai/notes/
Workflow-allowed-escapes: sorry

## Status

Written 2026-10-21, after the port to NumLean `2be7e9c` (`66d6471`, the `Buffer` storage). Starts from
`master`. The stiff ODE plan (`scilean_reborn_stiff_plan.md`) is **paused after its Phase 1** and
resumes on the generalized API after this plan. Phase 1 writes the public API as a skeleton and
**stops for the owner's review** (a `decision`); Phases 2–7 fill it in.

## Why

States are `R^[I]` because of a design decision (`design.md` §3: "container polymorphism was
rejected"), not because of a NumLean limitation. Real problems need other state types: products
such as Navier–Stokes `(u, p) : R^[I] × R^[J]`, nested tensors, block systems, complex states with a
real time variable (Schrödinger), and LeanFEM's own vector types. NumLean now has the pieces
(`NumLean/Interfaces/Algebra/README.md`, "Vector spaces"): mixins, products with an L2 `rnorm` and an
`Inner`, real action on complex tensors, and `AdjointSpace` as the law class of an inner product.

## Binding decisions (owner, 2026-10-19 and 2026-10-21)

1. **One plan for all areas.** Krylov (CG, GMRES, Arnoldi, Lanczos), explicit and implicit ODE,
   Newton–Krylov, quadrature and interpolation values, the gradient-type optimizers. Absorb the
   fallout in one pass rather than per area.
2. **Mixins, no bundle.** Generic code takes one NumLean mixin per operation it uses, as in the
   NumLean README: an ODE solver
   `{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X] [RNorm X R]`, a Krylov
   method `{R K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]`. There is no
   `VectorSpaceOps` class and none may be introduced here (it creates diamonds; see the README).
   SciLeanReborn's local `ValueSpace` is replaced by the mixins and deleted.
3. **Escape hatches for component-wise algorithms.** Algorithms that genuinely need components keep
   them explicitly: either they stay on `R^[I]`, or they take `[HasFlatRepr X Ks n]` (dense
   Jacobians and LU, finite-difference gradients/Jacobians/Hessians, Nelder–Mead, dense BFGS,
   component-wise WRMS error norms, grid stencils), or they take a user linear-solve oracle (the
   `StageSolver` pattern: Newton steps and implicit stages never see the components). Phase 1
   assigns every entry point to one of: **general `X`**, **`X` + `HasFlatRepr`**, **stays `R^[I]`**.
4. **Replace, do not duplicate.** A generalized entry point replaces the `R^[I]` one (`R^[I]` is an
   instance of the mixins, so callers keep working). No `…X` twins of existing functions.
5. **Performance is unchanged at `R^[I]`.** In-place variants stay in place (unique buffers, `axpy`
   via the `Axpy` instance, which now exists on tensors: GAP(N7) is closed), and the ODE memory test
   (`testHeatMemory`: no buffer per step) keeps passing. Benchmarks of `scileanbench` are re-run in
   Phase 7 and must not regress by more than noise.
6. **Specifications stay at `ℝ`.** Theorems are about `R := ℝ`; the `Theory/` files are already
   abstract over a Mathlib `E` (`NormedAddCommGroup`, `InnerProductSpace ℝ`). How a generic `X` at
   `ℝ` meets those hypotheses is review question Q1 (Phase 1 probes it and recommends).

## Inventory (survey of `66d6471`, 2026-10-21)

VS = the Impl uses only vector-space operations on the state; IDX = it reads components.

| Area | Entry point | Today | Proposed class |
|---|---|---|---|
| LinearAlgebra | `cg(InPlace)`, `gmres(InPlace)`, `arnoldi`, `lanczos(Coeffs)`, `Arnoldi.vec`, `Lanczos.vec`, Ritz values | VS; GMRES/Arnoldi/Lanczos store the basis as `R^[k+1, I]` (curry/uncurry); default `maxIters = 10 nI` | general `X` |
| LinearAlgebra | LU, Cholesky, triangular, QR, `lstsq`, Schur, SVD | dense by nature | stays `R^[I]` |
| LinearAlgebra | `solveTridiagonal(Cyclic)` | VS on `Y` (via `ValueSpace`), IDX on the index | general `Y` |
| ODE explicit | `step`, `stepError`, `solveFixed*`, `Result.eval` | VS (`axpy`, `copyInto`) | general `X` |
| ODE explicit | `solve*`, `solveUntil*`, `errorNorm`, `initialStep` | `errorNorm` is a component-wise WRMS norm | general `X` with a pluggable error norm (Q3) |
| ODE implicit (skeleton) | `stepImplicit`, `stepBDF2`, `solveImplicit*`, `StageSolver R I σ` | `sorry` bodies; WRMS by contract | general `X`; `StageSolver R X σ` |
| ODE implicit | `StageSolver.dense` | assembles `M` and `W` densely, LU | `X` + `HasFlatRepr` (or stays `R^[I]`) |
| ODE implicit | `StageSolver.krylov` | VS (GMRES) | general `X` |
| RootFinding | `newtonKrylov(InPlace)` (skeleton) | VS + FD JVP | general `X` |
| RootFinding | `newtonSystem` | dense Jacobian, LU | stays `R^[I]` |
| FiniteDifferences | `jvp`, `jvpInPlace` | algorithm VS, Impl loops over components | general `X` (rewrite the Impl with vector ops) |
| FiniteDifferences | `gradient`, `jacobian`, `hessian`, stencils, operators, conservation laws | IDX by nature | stays (grid functions `R^[n]`, coordinate perturbations) |
| Optimization | `minimize` `.gradientDescent`, `.lbfgs` | VS algorithm; L-BFGS Impl uses a flat ring buffer `R^[memory·nI]` | general `X` (rewrite L-BFGS storage as `Array X` or a ring of `X`) |
| Optimization | `.bfgs`, `minimizeNewton`, `nelderMead` | dense `H`, LU, simplex | stays `R^[I]` |
| Quadrature | `apply`, `composite`, `integrate`, `integrateOn` | generic `Y` via `ValueSpace` | general `Y` (mixins) |
| Interpolation | all | generic `Y` via `ValueSpace` + `HasFlatRepr Y` to store `Y^[n]` tables | general `Y` (mixins) + storage requirement (Q5) |

## Review questions for Phase 1 (each with a recommendation; the owner answers)

- **Q1. Specifications for a generic `X` at `ℝ`.** Options: (a) state the Spec theorems for a
  generic `X` carrying NumLean's lawful mixins (`LawfulAddGroupOps`, `LawfulModuleOps ℝ X`,
  `AdjointSpace ℝ X`, `rnorm` = the `AdjointSpace` norm) and obtain the Mathlib structure that
  `Theory/` needs through NumLean's scoped bridges (`open scoped NumLean.Bridge`,
  `AdjointSpace.toCore`); (b) state them for a generic Mathlib `E` with a compatibility Prop
  (NumLean ops equal the Mathlib ones), which risks two `Add X` instances in one statement; (c)
  keep Spec theorems at concrete types (`ℝ^[I]`, `ℝ^[I] × ℝ^[J]`, nested tensors) and have
  only the Impl generic. Recommendation: (a), confirmed by a probe in Phase 1 (one Krylov theorem
  and one ODE theorem stated and proved at a generic `X`, plus their instances at `ℝ^[I]` and
  `ℝ^[I] × ℝ^[J]`); fall back to (c) for any area where (a) does not work.
- **Q2. Krylov scalar.** Real `R` only now, or `{R K} [RCOps R K]` (complex Krylov for Schrödinger
  and Helmholtz) in the same pass. Recommendation: `K` now for CG/GMRES/Arnoldi (the signatures
  are cheap to get right once; the complex tests can stay small), Lanczos real only.
- **Q3. ODE error norm on a general `X`.** Options: (a) a default norm-based test
  `rnorm e ≤ atol + rtol · max (rnorm x) (rnorm x')` (state-level tolerances) for every `X`, and the
  component-wise WRMS norm when `[HasFlatRepr X Ks n]` is available (selected in `Config`);
  (b) an error-norm function in `Config` (`X → X → X → R`) with the WRMS one as the default at
  `R^[I]`. Recommendation: (b) with ready-made `ErrorNorm.wrms` (needs `HasFlatRepr`) and
  `ErrorNorm.scalar` (mixins only); results at `R^[I]` unchanged.
- **Q4. Default iteration counts.** `maxIters = 10 nI` needs a dimension. Options: (a) a
  `dim : ℕ` argument or config field without default for general `X`; (b) the default when
  `[HasFlatRepr X Ks n]` is present, else required. Recommendation: (a) with a helper
  `Config.ofDim` and `R^[I]`-specialized defaults kept in examples.
- **Q5. Interpolation storage.** Tables `Y^[n]` need `HasFlatRepr Y`. Keep that requirement, or
  store tables as `Array Y` for general `Y`. Recommendation: keep `Y^[n]` (fast, already there), the
  mixins replace only `ValueSpace`.
- **Q6. Krylov bases in public results.** `Arnoldi.basis`/`Lanczos.basis : R^[k+1, I]` become
  `Array X` (or `Fin (k+1) → X`). Recommendation: `Array X` with a length proof, `vec` unchanged.
- **Q7. Names and stiff skeleton.** `StageSolver R I σ` → `StageSolver R X σ`; the implicit Phase 1
  docstrings say "WRMS"; they follow Q3.

## Phase 1: Public API skeleton, probes, review stop

- For every entry point of the inventory, write the generalized public signature (types, binders,
  docstrings with the contract) in the public layer; bodies of the generalized functions may be
  `sorry` (allowed in this phase only) where the Impl is not rewritten yet, but the library, tests
  and `scileantests` must build. Existing tests at `R^[I]` keep elaborating (instance resolution of
  the mixins at `R^[I]`, `Float` and `ℝ`); check with `#synth`/`example`s for `R^[I]`,
  `R^[I] × R^[J]`, `R^[I, J]` and `Complex64^[I]` over `Float`.
- Delete `ValueSpace` (`Basic.lean`) in favour of the mixins at its 25 use sites.
- The Q1 probe (`SciLeanRebornTests/Generalization/Probe.lean` or similar): one CG theorem and one
  explicit-ODE theorem at a generic `X` per Q1 (a), and their instances.
- Write `## Questions for review` into this note: Q1–Q7 with the probe results and anything new
  the skeleton revealed; then stop with a `decision`.

Exit criterion: builds (library, tests, `scileantests`), `sorry` only in bodies of generalized
entry points and Spec statements of this phase, questions written.

## Phase 2: Krylov methods on `X`

CG, GMRES (restart, preconditioner), Arnoldi, Lanczos, Ritz values on general `X` (per Q2/Q6);
bases as `Array X`; `maxIters` per Q4. Spec: the existing CG/GMRES/Arnoldi/Lanczos theorems at the
generic `X` (per Q1), instantiated at `ℝ^[I]` so every existing statement still holds. Tests:
`ℝ^[I]`, a product `R^[I] × R^[J]` (block-diagonal operator), nested `R^[I, J]`, `Complex64^[I]`
if Q2 = `K`. Benchmarks of CG/GMRES at `Float^[n]` do not regress.

## Phase 3: Quadrature, interpolation and tridiagonal values

Replace `ValueSpace` by the mixins in Quadrature, Interpolation and `solveTridiagonal(Cyclic)`
(done structurally in Phase 1; here the Spec side and tests). Values in products and complex
tensors tested.

## Phase 4: Explicit ODE on `X`

`step`, `stepError`, `solve*`, `solveFixed*`, `solveUntil*`, dense output on general `X`; error
norm per Q3; `initialStep` on the chosen norm. `Impl/Vec.lean`'s `axpy`/`copyInto` become the
`Axpy` instance and an in-place copy (keep the memory behaviour: `testHeatMemory` passes). Spec:
the RK/Hermite theorems at generic `X`. Tests: heat equation at `ℝ^[n]` (unchanged numbers), a
product system (e.g. a split velocity/position oscillator), a complex Schrödinger toy model
(complex state, real time).

## Phase 5: Implicit ODE skeleton, Newton–Krylov, FD JVP on `X`

`StageSolver R X σ`, `stepImplicit`, `stepBDF2`, `solveImplicit*` signatures on general `X`
(bodies stay `sorry`: they are the stiff plan's Phases 2+), `StageSolver.krylov` on `X`,
`StageSolver.dense` on `X` + `HasFlatRepr` (or `R^[I]`, per Phase 1). `newtonKrylov(InPlace)` on `X`
(implemented here if its skeleton body is the only missing piece, else left to the stiff plan).
`FinDiff.Derivatives.jvp`/`jvpInPlace` rewritten with vector operations on `X` and proved (their
Spec at generic `X`). Update the stiff plan note's "Skeleton: settled details" for the new types.

## Phase 6: Optimization on `X`

Gradient descent and L-BFGS on general `X` (L-BFGS history as `Array X` ring), line searches
already VS. BFGS, Newton, Nelder–Mead stay `R^[I]`. Spec theorems at generic `X` per Q1. Tests at
`ℝ^[n]` (same iterates as before within rounding) and a product.

## Phase 7: Examples, documentation, benchmarks, downstream notes

- Examples (`SciLeanReborn/Examples` or tests): a Navier–Stokes-like product state `(u, p)` through
  GMRES and the explicit ODE solver; a complex Schrödinger toy model.
- `design.md` §3 rewritten ("states are general vector spaces; component-wise escape hatches"),
  README, `COMPARISON.md` rows where signatures changed.
- `scileanbench` re-run; numbers in this note; `testHeatMemory` passes.
- Downstream notes (do not edit): LeanFEM uses `LinearAlgebra.cg` and `Quadrature.gaussLegendre`;
  list what changes for it (it also still needs its own port to NumLean `2be7e9c`).
- Stiff plan note: mark it ready to resume on the generalized API.
