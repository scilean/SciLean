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

| Area | Entry point | Today | Class as built (Phase 1; skeleton section) |
|---|---|---|---|
| LinearAlgebra | `cg(InPlace)`, `gmres(InPlace)`, `arnoldi`, `Arnoldi.vec`, `Arnoldi.ritzBlock/ritzValues` | VS; GMRES/Arnoldi/Lanczos store the basis as `R^[k+1, I]` (curry/uncurry); default `maxIters = 10 nI` | **general `X`**, scalar `K` named at every call (Q2), `KrylovConfig` with explicit `maxIter` (Q4), basis `Array X` (Q6); Ritz values real only (`K = R`). `LinearAlgebra` |
| LinearAlgebra | `lanczos(Coeffs)`, `Lanczos.vec`, `Lanczos.ritzValues` | as above | **general `X`**, real `R` only. `LinearAlgebra` |
| LinearAlgebra | LU, Cholesky, triangular, QR, `lstsq`, Schur, SVD | dense by nature | **stays `R^[I]`** (not in the skeleton) |
| LinearAlgebra | `solveTridiagonal(Cyclic)` | VS on `Y` (via `ValueSpace`), IDX on the index | **general `Y`** (mixins, done in s1) **+ `HasDefaultFlatRepr Y`** for the `Y^[n]` table (Q5): no products, no `Complex64^[I]`. `Values` |
| ODE explicit | `step`, `stepError`, `solveFixed*`, `Result.eval` | VS (`axpy`, `copyInto`) | **general `X`**; the in-place forms add `[CopyInto X]` (N20). `ODE` |
| ODE explicit | `solve*`, `solveUntil*`, `errorNorm`, `initialStep` | `errorNorm` is a component-wise WRMS norm | **general `X`** with an `ErrorNorm R X` argument: `wrms` (**`X` + `HasFlatRepr`**) is the default there, `normwise` (mixins, `RNorm X R`) elsewhere (Q3). `ODE` |
| ODE implicit (skeleton) | `stepImplicit`, `stepBDF2`, `solveImplicit*`, `StageSolver R I σ` | `sorry` bodies; WRMS by contract | **general `X`**; `StageSolver R X σ` (Q7); the same `ErrorNorm`. `ODE.Implicit` |
| ODE implicit | `StageSolver.dense` | assembles `M` and `W` densely, LU | **`X` + `HasFlatRepr X Rs n`**, Jacobian oracle `R → X → R^[n, n]` (Q7). `ODE.Implicit` |
| ODE implicit | `StageSolver.krylov` | VS (GMRES) | **general `X`** with `K := R`, `maxIter` explicit. `ODE.Implicit` |
| RootFinding | `newtonKrylov(InPlace)` (skeleton) | VS + FD JVP | **general `X`** (`Inner R X`, `RNorm X R`, `CopyInto X`); `NewtonKrylov.Config.ofDim`. `RootFinding` |
| RootFinding | `newtonSystem` | dense Jacobian, LU | **stays `R^[I]`** |
| FiniteDifferences | `jvp`, `jvpInPlace` | algorithm VS, Impl loops over components | **general `X`, `Y`** (vector operations; Phase 5 rewrites the Impl). `FinDiff` |
| FiniteDifferences | `gradient`, `jacobian`, `hessian`, stencils, operators, conservation laws | IDX by nature | **stays** (grid functions `R^[n]`, coordinate perturbations) |
| Optimization | `minimize` `.gradientDescent`, `.lbfgs` | VS algorithm; L-BFGS Impl uses a flat ring buffer `R^[memory·nI]` | **general `X`**; `Method` is split, L-BFGS history `Array X`. `Optim` |
| Optimization | `.bfgs` | dense `H`, LU | **stays `R^[I]`**, as its own entry point `minimizeBFGS` (the `Method` split). `Optim` |
| Optimization | `minimizeNewton`, `nelderMead` | dense Hessian / simplex | **stays `R^[I]`** |
| Quadrature | `apply`, `composite`, `integrate`, `integrateOn` | generic `Y` via `ValueSpace` | **general `Y`** (mixins, done in s1; `[RNorm Y R]` only for the adaptive ones). `Values` |
| Interpolation | all | generic `Y` via `ValueSpace` + `HasFlatRepr Y` to store `Y^[n]` tables | **general `Y`** (mixins, done in s1) **+ `HasDefaultFlatRepr Y`** for the tables (Q5). `Values` |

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

## Questions for review

Phase 1 stops here for the owner's review. Report only what is new: for each of Q1–Q7 the owner's
answer (2026-10-21) in one line, what the skeleton (`SciLeanRebornTests/Generalization/Skeleton.lean`)
and the probe (`SciLeanRebornTests/Generalization/Probe.lean`) found, and the new questions with
options and a recommendation. Where the survey above assumed something that the skeleton refuted, the
item says so.

### Q1: specifications at a generic `X`

Owner: Mathlib normed space `[NormedAddCommGroup X] [NormedSpace ℝ X]`, `[InnerProductSpace ℝ X]`
only where an inner product is needed; `ℝ^[I]` must stay an instance.

Found (probe parts 1 and 2, all theorems proved, axioms `[propext, Classical.choice, Quot.sound]`):
- **The survey was wrong about `RNorm`.** `RNorm X ℝ` is derived globally from
  `NormedAddCommGroup X` (the bridge `instNormedAddGroupOpsOfNormedAddCommGroup`, `rnorm x = ‖x‖` by
  `rfl`), as are `AddGroupOps X`, `SMul ℝ X` and `Inner ℝ X` (from `InnerProductSpace`). **`Axpy ℝ X`
  is the one missing mixin**: the Spec takes `[Axpy ℝ X] [LawfulAxpy ℝ X]` as hypotheses. No other
  compatibility hypothesis and no local instance is needed.
- **`ℝ^[I]`**: `cgInit_spec`, `cgIter_spec` (the CG invariant, the residual update, the exact line
  search on the energy), `eulerStep_lipschitz` and `errRatio_eq` apply to `cgIter`/`eulerStep`/
  `errRatio` elaborated with the library's instances (`Tensor.instAxpy`, `Tensor.instInnerTensor`,
  `Tensor.instRNorm`), by `with_reducible_and_instances rfl` round trips. Option (a) of the plan
  works at `ℝ^[I]`.
- **Products `ℝ^[I] × ℝ^[J]` are where it breaks, in two ways.**
  - Mathlib has no `InnerProductSpace ℝ (A × B)`, so the CG theorem does not instantiate (a
    commented example fails with "failed to synthesize"; the full application times out at `whnf`).
  - The Mathlib norm of a product is the **max norm**, NumLean's `rnorm` is **L2**. At `ℝ × ℝ`:
    `rnorm (3, 4) = 5` (`rnorm_three_four`) and `‖(3, 4)‖ = 4` (`norm_three_four`); the library's
    `errRatio 1 0 0 0 (3, 4)` is 5, the theorem's ratio there is 4; the two `RNorm` instances are
    provably unequal. So the Mathlib recipe instantiates at the product but describes a ratio the
    library does not compute.
- **Three routes at a product**, all probed:
  1. **`AdjointSpace` (Krylov).** `[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X]
     [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]` (`cgIter_spec_adjoint`, `cgInit_spec_adjoint`;
     the proof is the same, with NumLean's primed lemmas). Works at `ℝ^[I]` (via
     `instAdjointSpaceOfInnerProductSpace`) and at `ℝ^[I] × ℝ^[J]` with exactly the library's
     instances (`instInnerProd`, `instAxpyProd`, `instAddGroupOpsProd`, `instAdjointSpaceProd`).
     Norms in statements must be `norm₂` (`√⟪x, x⟫ = requiv (rnorm x)`), never `‖·‖`.
  2. **NumLean's norm (error control).** Statements in `rnorm` with NumLean's lawful classes
     (`eulerStep_lipschitz_rnorm`), reusing the Mathlib theorem through `open scoped NumLean.Bridge`.
     NumLean has no law `rnorm (a • v) = |a| rnorm v` (N24), so it is a hypothesis `hsmul`, proved at
     `ℝ^[I]` and at products. Instantiates at both with the library's instances.
  3. **`WithLp 2 (A × B)`.** The norm agrees (`norm_toLp_eq_rnorm`, `errRatio_toLp`), but it has no
     `Axpy` (only the opt-in, unfused `Axpy.ofSMulAdd`), `WithLp` is a structure so a statement
     does not apply to a product state, and every Impl function needs a transport lemma
     (`cgIter_toLp`, `eulerStep_toLp`). Not recommended.
  A fourth variant, the hypothesis `rnorm = ‖·‖` (`errRatio_eq_of_rnorm_eq_norm`), holds at `ℝ^[I]`
  by `rfl` and is false at `ℝ × ℝ`.
- **`ℂ^[I]` with real scalars.** `NormedSpace ℝ (ℂ^[I])` resolves (via `NormedSpace.complexToReal`)
  with `SMul ℝ` and `RNorm`; `Axpy ℝ (ℂ^[I])` and `Inner ℝ (ℂ^[I])` do not exist (N22), so the
  theorems instantiate only with a local `Axpy.ofSMulAdd`, and a real inner product only through the
  local `InnerProductSpace.complexToReal`. The skeleton runs complex states as `Complex64^[I]` over
  `Float`. Complex `K` for Krylov (`InnerProductSpace ℂ X`) and `RNorm` of complex scalars were
  not probed.

**Recommendation.** Krylov Spec theorems over **`AdjointSpace`** (route 1; every
`InnerProductSpace` is one, it covers products, `ℝ^[I]` is an instance); ODE and other statements
that carry a norm in **`rnorm`** with the lawful NumLean classes (route 2), the Mathlib
normed-space form only for norm-free facts and in `Theory/`, which route 2 reuses through the
bridge. `Theory/` stays Mathlib-only and is applied to `X` through the bridge, or restated over
`AdjointSpace`. Drop `WithLp`. Request the module norm law from NumLean (N24).
**Open for the owner:** is `AdjointSpace`, which departs from the answer's "`InnerProductSpace ℝ X`",
accepted? The alternative is to keep the Mathlib statements and to exclude products from the Krylov
Spec (state them at `ℝ^[I]` and `ℝ^[I, J]` only).

### Q2: the Krylov scalar

Owner: `{R K} [RCOps R K]` for CG, GMRES and Arnoldi; Lanczos real only.

Found (`LinearAlgebra` section):
- **Binders.** `{R Rs} [RealModelOps R Rs] {K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X]
  [Inner K X]`. `[RealModelOps R Rs]` is needed in addition to `RCOps R K`, which carries no `sqrt`,
  `rle`/`rlt` or literals of `R`; `Result R X` and `LanczosCoeffs R k` need it too. No `[RNorm X R]`:
  every norm is `√(re ⟪v, v⟫)`. At `K := R := Float` there is a single `RCOps Float Float` path.
  Lanczos: `[RealModelOps R Rs] [SMul R X] [Axpy R X] [Inner R X]`.
- **New: `K` cannot be inferred.** `X` does not determine `K` (`Complex64^[I]` has `SMul`, `Axpy`
  and `Inner` over `Float` and over `Complex64`), so `Inner ?K X` is stuck: every call writes
  `cg (K := Float) …`, unless the expected type fixes it (`Arnoldi K X k` does, `Result R X` does
  not); likewise `lanczos (R := Float)`. Options: (a) the named argument (built); (b) an explicit
  argument `cg K A b x0 cfg`; (c) a real and a complex entry point (twins, against the plan).
  Recommendation: (a).
- **Storage of `K^[m, n]`** (`Arnoldi.h : K^[k + 1, k]`): the three binders `{Ks Kc nK}
  [HasDefaultFlatRepr K Ks] [ArrayType Ks Kc] [HasFlatRepr K Ks nK]`, which resolve at `Float` and
  `Complex64` (`Buffer Complex64 16`). NumLean has no complex analogue of `RealModelOps` (N23).
- **Complex Givens** for GMRES are in the contract (complex rotations with a real cosine); the
  Hermitian conventions (`⟪·,·⟫` conjugate-linear in the first argument, complex CG needs Hermitian
  positive definite `A` and `M`) are in the docstrings.
- **Ritz values are real only** (`K = R`): `schur` is the real Schur form. Complex Ritz values need
  a complex Schur form (not offered; a LinearAlgebra gap, N23).
- The call sites that change in Phase 2 are listed in the section comment.

### Q3: the normwise error test

Owner (amended 14:55): keep the custom, state-dependent error norm, pluggable, with `ErrorNorm.wrms`
(default at `R^[I]` and every `HasFlatRepr` state) and `ErrorNorm.normwise` (any normed `X`); the
same norms serve `initialStep` and the implicit solvers.

Built (`ODE`, `ODE.Implicit`): `structure ErrorNorm R X` with `eval : R → R → X → X → X → R`
(`rtol atol x xNew e`; scalars instead of a `Config`, so `Config` and `ImplicitConfig` share the
norms), `class ErrorNorm.Default R X` choosing by instance search (`wrms` with `[HasFlatRepr X Rs n]`,
`normwise` at lower priority), and a trailing argument `(errNorm : ErrorNorm R X := by exact
ErrorNorm.Default.norm)` of the adaptive solvers, `errorNorm` and the implicit solvers. `Config`
is unchanged. Compiled checks: the default is `wrms` at `Float^[I]`, `Float^[I] × Float^[J]` and
`Float^[I, J]`, `normwise` at `Complex64^[I]`. The inventory, the type-synonym answer and the
recommendation (below) are the s10 work. Open: **whether `normwise` is rescaled by `1/√n` at
`R^[I]`** (recommendation below: no).

Under the amended Q3 (owner, 2026-10-21 14:55) the default error norm at `R^[I]` (and at every
state with `HasFlatRepr`) stays `ErrorNorm.wrms`, so **no test, example or bench number changes**;
the table predicts what `ErrorNorm.normwise` would give if it were used instead, as **L2** (the
Euclidean `rnorm` of `R^[I]`, what the skeleton's `normwise` computes) and as **RMS** (`normwise`
with the norm `‖v‖₂/√n` of an RMS type synonym).

Source: `SciLeanRebornTests/reference/ode_error_norm.py` (SciPy 1.16.2 `RK45`/`RK23` with the
error ratio and `select_initial_step` made pluggable; run `python3 -I` from the repository root).
Its self-check confirms that mode `wrms` reproduces stock `solve_ivp` bitwise on every problem
(nfev, steps, `y(t1)`, event times, dense output), so the WRMS column is today's numbers: RK45 is
`dopri5`, RK23 is `bsMethod` (whose Lean `evals` is `nfev + accepted − 1`). The last column is the
script's problem id. Counts are accepted/rejected/nfev; `e/s` is the error against the DOP853
reference in units of `atol + rtol · max |ref|` (`testSolveSciPy` bounds it by 600).

Kinds: (A) asserted against SciPy literals; (B) Lean against the Lean reference loop or exact
solutions: pass/fail does not depend on the norm, but numbers quoted in docstrings would change;
(C) `n = 1`: WRMS equals both normwise ratios, no change; (D) printed only, or bench rows.

| Test or row | Kind | n | WRMS (today) | `normwise` L2 | RMS | Script |
|---|---|---|---|---|---|---|
| `testErrorNorm` 3 components (literal) | A | 3 | 0.901640 | 0.999564 | 0.999245 | `UNIT` |
| `testErrorNorm` `err = 0` | A | 3 | 0 | 0 | 0 | `UNIT0` |
| `testExamples` `lotkaVolterraErrorNorm` | A | 2 | 4.70478e-7 | 5.16937e-7 | 5.16918e-7 | `STEP` |
| `testControl` `initialStep` LV `1e-8` | A | 2 | 0.00570601 | 0.00553447 | 0.00557161 | `IS-LV` |
| `testControl` `initialStep` VdP defaults | A | 2 | 0.000499750 | 0.0794408 | 0.0794441 | `IS-VdP` |
| `testControl` `initialStep` LV backward | A | 2 | 0.00567092 | 0.00550239 | 0.00553932 | `IS-LVb` |
| `testSolveSciPy` LV `1e-8` dopri5 | A | 2 | 406/20/2558, e/s 8.4 | 400/25/2552, 25 | 393/28/2528, 31 | `LV8` |
| `testSolveSciPy` LV `1e-8` bs3 | A | 2 | 5338/0/16016 | 4888/0/14666 | 4727/0/14183 | `LV8` |
| `testSolveSciPy` LV defaults dopri5 | A | 2 | 56/22/470, e/s 184 | 51/13/386, 264 | 52/11/380, 295 | `LVd` |
| `testSolveSciPy` LV defaults bs3 | A | 2 | 170/27/593 | 124/22/440 | 124/22/440 | `LVd` |
| `testSolveSciPy` LV backward dopri5 | A | 2 | 398/18/2498, e/s 42 | 388/20/2450, 47 | 381/19/2402, 51 | `LVb8` |
| `testSolveSciPy` LV backward bs3 | A | 2 | 5172/0/15518 | 4656/0/13970 | 4510/0/13532 | `LVb8` |
| `testSolveSciPy` VdP defaults dopri5 | A | 2 | 52/20/434, e/s 36 | 47/17/386, 6.2 | 47/17/386, 24 | `VdPd` |
| `testSolveSciPy` VdP defaults bs3 | A | 2 | 130/37/503 | 111/30/425 | 110/30/422 | `VdPd` |
| `testSolveSciPy` VdP `1e-6/1e-9` dopri5 | A | 2 | 176/63/1436, e/s 4.2 | 148/45/1160, 6.4 | 148/45/1160, 6.4 | `VdP6` |
| `testSolveSciPy` VdP `1e-6/1e-9` bs3 | A | 2 | 1320/41/4085 | 1056/0/3170 | 1056/0/3170 | `VdP6` |
| `testSolveSciPy` `x' = −2tx²` defaults | C | 1 | 8/1/56; bs3 11/1/38 | same | same | `XDd` |
| `testSolveSciPy` `x' = −2tx²` `1e-8/1e-10` | C | 1 | 32/3/212; bs3 336/5/1025 | same | same | `XD8` |
| `testHeat` (e) counts, `n = 2001`, `t1 = 1e-5` | A | 2001 | 30/7/224 | 21/8/176 | 21/8/176 | `HEAT-5` |
| `testHeat` (e) middle value | A | 2001 | 0.50034524068 | 0.50034519187 | 0.50034520239 | `HEAT-5` |
| `testHeat` (b) max error (bound `3e-7`) | B | 2001 | 1.33e-7 | 9.16e-7 | 9.35e-7 | `HEAT-5` |
| `testHeat` (d) `heatUntil`, `|t − t*|` (`1e-6`) | A | 51 | 448/76/3146, 3.5e-8 | 448/75/3140, 2.8e-8 | 448/75/3140, 3.0e-8 | `HEAT-EV` |
| `lotkaVolterraEvent` (`testUntilLotkaVolterra`, `testExamples`), t | A | 2 | 2/1/20, 0.1397107 | 2/1/20, 0.1396546 | 2/1/20, 0.1396546 | `EV-LVd` |
| LV event at `1e-8` (`plan_values.py` only), t | D | 2 | 10/0/62, 0.13993938731 | 10/0/62, 0.13993938978 | 10/0/62, 0.13993938975 | `EV-LV8` |
| `lotkaVolterraAt` (`testEvalLotkaVolterra`), `sol(7.5)₀` | A | 2 | 406/20/2558, 3.5535064 | 400/25/2552, 3.5535066 | 393/28/2528, 3.5535067 | `DENSE` |
| `testSolveFinal` dopri5 pendulum defaults | B | 2 | 12/4/98 | 12/3/92 | 12/3/92 | `PEN-d` |
| `testSolveFinal` dopri5 pendulum `1e-6` | B | 2 | 37/3/242 | 37/1/230 | 36/1/224 | `PEN-6` |
| `testSolveFinal` dopri5 pendulum `1e-6`, `initStep 1` | B | 2 | 36/4/241 | 36/2/229 | 35/2/223 | `PEN-6h1` |
| `testSolveFinal` dopri5 decay (3 configs) | C | 1 | 7/0/44, 16/0/98, 15/1/97 | same | same | `DEC-*` |
| `testBouncingBall`, each of 3 bounces | B | 2 | 6/0/38 | 3/0/20 | 3/0/20 | `BALL-1..3` |
| `testUntilBackward` oscillator, `|t + π/2|` | B | 2 | 5/0/32, 1.8e-4 | 3/0/20, 2.6e-4 | 3/0/20, 2.6e-4 | `EV-OSCb` |
| `testUntilEvent`/`Evals` pendulum defaults | B | 2 | 4/1/32 | 4/1/32 | 4/1/32 | `EV-PENd` |
| `testUntilEvent`/`Evals` pendulum `1e-6` | B | 2 | 10/0/62 | 11/0/68 | 10/0/62 | `EV-PEN6` |
| `testEvalError` oscillator defaults | B | 2 | 9/0/56 | 7/0/44 | 7/0/44 | `OSCd` |
| `testEvalError` oscillator `1e-8` | B | 2 | 48/0/290 | 48/0/290 | 46/0/278 | `OSC8` |
| `testHeatMemory` adaptive to `1000 h` | B | 4000 | 464/80/3266 | 461/68/3176 | 461/68/3176 | `MEM-1e3` |
| `testHeatMemory` adaptive to `10⁴ h` | B | 4000 | 4812/802/33686 | 4801/785/33518 | 4801/785/33518 | `MEM-1e4` |
| bench `ode.explicit` (LV `1e-8`), error (`tol 1e-6`) | D | 2 | 2558 evals, 1.4e-7 | 2552, 4.3e-7 | 2528, 5.3e-7 | `LV8` |
| bench `ode.explicit.vdp`, error (`tol 1e-4`) | D | 2 | 1436 evals, 8.5e-6 | 1160, 1.3e-5 | 1160, 1.3e-5 | `VdP6` |
| bench `ode.explicit.decay` | C | 1 | 212 evals, 1.2e-9 | same | same | `XD8` |
| bench `ode.explicit.heat`, error (`tol 2e-7`) | D | 2001 | 33776 evals, 4.7e-8 | 33686, **6.8e-7** | 33656, 1.3e-7 | `HEAT-3` |

Not in the table, because the script cannot predict them or the norm cannot change them:
- **No SciPy twin.** `tsit5`, `rk4` (step doubling), `heunEuler`, `euler`, `lateEuler` and the
  other test tableaux in `testSolve`, `testSolveFinal`, `testSolveSciPy` (3), the `testUntil*`
  tests and `testEvalNodes`. All of these compare against the Lean reference loop or bound an
  error (B). Two docstring totals that include them would change: `testSolve` "110 runs, 6389
  stored points" and `testSolveFinal` "120 rejected attempts in total". `testEvalError`'s quoted
  Hermite errors (2.6e-3, 4.3e-7) and its error/bound ratios also come from Lean's own dense
  output, so they would change with the steps. The asserted bound of `solve_eval_error_le` holds
  for any step sequence.
- **`n = 1` (C).** `testUntilDecay`, the decay rows of `testUntilNoEvent`, `testUntilEvent`,
  `testUntilEvals`, `testUntilBackward` and `testEvalError`, and `testErrorNorm`'s `n = 0` case
  (0 by convention).
- **Bitwise identities and structure (B).** `solveFinal = solve.final`,
  `lotkaVolterraFinal = lotkaVolterra.final`, the in-place variants, `testFindStep`, and the
  `maxSteps`, `minStep` and `maxStep` statuses. `testControl`'s caps (`maxStep = 1e-3` still binds;
  the interval cap holds for any norm), `testAttempt` (no norm) and `testUntilNoEvent` do not
  depend on the norm. The two pure-control kinds of `testHeatMemory` behave the same under every
  norm:
  - `rejected` (`rtol = 0`, `atol = 1e-300`) rejects every attempt under all three norms;
  - `accepted` (`rtol = atol = 1`) has ratios of about 1e-17 under all three, from a one-off check
    of 200 attempts at `h = 0.4 Δx²`, `n = 4000`.
- **Fixed-step solvers.** `solveFixed*`, `heatFixed`, `lotkaVolterraRK4`, `testFixedConvergence`,
  `testObservedOrder`, the FinDiff conservation-law runs and the bench rows that use them have no
  error test, so they are unaffected. The implicit solvers are `sorry` skeletons with no numbers.

Mismatches between the script's `wrms` counts and the counts quoted in the test docstrings:
**none**. The script agrees with every quoted count:
- the dopri5 counts of `testSolveFinal` (pendulum 12/4, 37/3, 36/4; decay 7/0, 16/0, 15/1);
- `testHeat` 30/7/224;
- `testHeatMemory` 464 and 4812;
- the bouncing ball's 6 steps and 38 evals;
- the backward oscillator's 5 steps;
- the `testSolveSciPy` rows.

Under `normwise`, two asserted checks would fail outright in addition to the SciPy-parity literals:
- `testHeat` (b), max error ≤ `3e-7`: the error would be 9.2e-7 (L2) or 9.4e-7 (RMS);
- the `ode.explicit.heat` bench tolerance `2e-7`: L2 gives 6.8e-7.

The heat equation is where a normwise test is weakest. Its components near the boundary are small,
WRMS controls them with the scale `atol + rtol |xᵢ|`, and a normwise test lets them carry an error
of about `rtol · ‖x‖`. Also at risk, but not computed: `testUntilBackward`'s oscillator tolerance
`1e-3` on Lean's cubic Hermite event. That case would take 3 instead of 5 steps, and the Lean
measurement was 3.5e-4 at 5 steps.

**Can a type synonym recover WRMS?** Let
`WRMS(e; x, x') = √((1/n) Σᵢ (eᵢ / (atol + rtol · max(|xᵢ|, |x'ᵢ|)))²)`.
- With the RMS synonym `N(v) = ‖v‖₂/√n`, the normwise ratio is
  `N(e) / (atol + rtol · max(N(x), N(x'))) = ‖e‖₂ / (√n · atol + rtol · max(‖x‖₂, ‖x'‖₂))`.
  - For `rtol = 0` it is `‖e‖₂ / (√n · atol) = √((1/n) Σ eᵢ²) / atol = WRMS` for all `e, x, x'`.
  - For `n = 1` both are `|e| / (atol + rtol · max(|x|, |x'|))` for all `e, x, x'`.
  - The L2 ratio (the plain `rnorm` of `R^[I]`) equals WRMS for `n = 1` only. At `rtol = 0` it is
    `√n · WRMS`.
- For `rtol > 0` and `n ≥ 2`, no norm `N` on the type, combined with any scalar `c(x, x')` (for
  instance a formula in `N(x)` and `N(x')`), reproduces WRMS. Proof:
  - At `x = x' = a`, `e ↦ WRMS(e; a, a)` is the weighted 2-norm with weights
    `wᵢ = 1/(atol + rtol |aᵢ|)`, divided by `√n`. Its unit ball is an ellipsoid with semi-axes
    `√n (atol + rtol |aᵢ|)`.
  - At `a = (1, 0, …)` the first two semi-axes are in the ratio `(atol + rtol) : atol`. At
    `a = (0, 1, …)` they are in the ratio `atol : (atol + rtol)`. These differ when `rtol > 0`, so
    the two ellipsoids are not scalar multiples of each other. If `atol = 0`, take `a = (1, 2, …)`
    and `(2, 1, …)` instead.
  - A normwise test `N(e) / c(x, x') ≤ 1` accepts the set `c(x, x') · B_N`, which has the same
    shape `B_N` for every state.
  - Hence `N(e)/c(a, a) = WRMS(e; a, a)` cannot hold at both states.
- A type's norm cannot depend on the state, so no type synonym can reproduce WRMS.
- Consequence: every SciPy-parity test at `R^[I]` has `rtol > 0`:
  - `testSolveSciPy`: `rtol` 1e-8, 1e-3 and 1e-6;
  - `testHeat` (e): `1e-6`;
  - `testControl`'s initial steps: 1e-8 and 1e-3;
  - `lotkaVolterraErrorNorm` and `testErrorNorm`: `1e-3`;
  - the `lotkaVolterraEvent` and `heatUntil` references: `1e-3` and `1e-6`.

  All of them have `n ≥ 2`, except the two `x' = −2tx²` rows, which are `n = 1`. Only
  `ErrorNorm.wrms` keeps them, and that is what the amended Q3 does.

**Recommendation on the open point (L2 or RMS for `normwise` at `R^[I]`): keep `normwise` as the
plain `rnorm` of the state (L2 at `R^[I]`). Do not rescale it by `1/√n`.**
- **The counts barely differ.** With `rtol · ‖x‖ ≫ atol`, as in every row above, L2 and RMS give
  nearly the same counts. Over the script's 29 runs with `n ≥ 2`, their nfev differ by at most
  4.3%. The one exception is `EV-PEN6`, where L2 takes one extra step (68 against 62). At
  `n = 51`, `2001` and `4000` they are equal or within 0.1%. Both differ from WRMS by far more, up
  to 47% (the bouncing ball). Neither choice keeps SciPy parity, and at `R^[I]` WRMS is the default
  anyway.
- **`normwise` cannot know `n` where it is needed.** `normwise` exists for states without
  `HasFlatRepr` (e.g. `Complex64^[I]`). There, `n` is unknown to it, so a `1/√n` inside `normwise`
  could only apply at `R^[I]`, where it is not the default. It would also break the contract "the
  norm of the state type" that Q3 gave.
- **What RMS would buy.** RMS keeps the meaning of `atol` as a per-component tolerance:
  - It equals WRMS at `rtol = 0`, while L2 is `√n` times stricter there.
  - Its initial steps are slightly closer to WRMS: LV gives 0.005572 against 0.005534, with
    0.005706 for WRMS.
  - Its `ode.explicit.heat` error stays within the row's tolerance (1.3e-7 against 6.8e-7).

  A user who wants this attaches it by an RMS type synonym, as Q3 already allows.
- **Document the scaling.** The `normwise` docstring should say that at `R^[I]` `atol` is a
  whole-vector tolerance (`√n` stricter than SciPy's per component) and that `rtol` is relative to
  `‖x‖₂`. Small components, such as the heat equation near its boundary, then get an error of
  about `rtol · ‖x‖₂`, which is why `wrms` remains the default wherever `HasFlatRepr` exists.

### Q4: iteration counts

Owner: an explicit dimension, a helper `Config.ofDim`, `R^[I]` defaults in examples.

Built: Krylov solvers take a new `KrylovConfig R` (`rtol := 1e-5`, `atol := 0`, `maxIter` **without
a default**) as an explicit argument with no default value, and `KrylovConfig.ofDim n` is
`maxIter := 10 * n`, today's rule. The shared `LinearAlgebra.Config` keeps its shape (`schur` and
`svd` read it, `maxIter = 0 ↦ 30 n`). `StageSolver.krylov` takes `maxIter : ℕ` explicitly, placed
before the defaulted arguments. `NewtonKrylov.Config.ofDim n` is `{ innerMaxIter := 10 * n }`; the
`innerMaxIter = 0 ↦ 10 n` rule is dropped. Phase 2 adds `KrylovConfig` to `LinearAlgebra/Types.lean`.
**New question:** `NewtonKrylov.innerMaxIter` keeps the dimension-free default `100`, while
`KrylovConfig.maxIter` has none. Recommendation: keep `100` (a nested solver rarely needs the
dimension, and the field is not required of a user who only changes `rtol`); make it default-free
only if the owner wants one rule everywhere.

### Q5: interpolation storage

Owner: keep `Y^[n]` tables (`HasFlatRepr Y`); the mixins replace only `ValueSpace`.

Found (`Instances`, `Values`): the table needs `HasDefaultFlatRepr Y Ks`, which is **missing on
products** (`Float^[I] × Float^[J]`, `ℝ^[I] × ℝ^[J]`: only `HasFlatRepr` exists) and **on
`Complex64`, `Complex64^[I]` over `Buffer Float`** and `ℂ^[I]` over `Array ℝ` (which have no
`HasFlatRepr` either). So `Interp.interp1D` and `solveTridiagonal` elaborate for `Float`,
`Float^[J]`, `Float^[I, J]` and the real analogues, but **not** for product or complex-tensor
values; a product value is passed as two tables. `Quad.Rule.apply` and `Quad.integrate` need no
tables and take products and `Complex64^[J]`. Request upstream: N21 (product instance), N22
(complex tensors). Recommendation: keep `Y^[n]` as answered and wait for N21; if the owner wants
product and complex values in interpolation now, the alternative is an `Array Y` table (slower, one
boxed value per node, no `Tensor` kernels).

### Q6: Krylov bases

Owner: `Array X`.

Built: `Arnoldi K X k` has `basis : Array X`, `basis_size : basis.size = k + 1`, the Hessenberg
`h : K^[k + 1, k]` and `steps`; `Lanczos R X k` extends the library's `LanczosCoeffs R k` with
`basis : Array X` and its size proof; `vec j` reads a basis vector. The public result no longer goes through
`Tensor.curry`/`uncurry` (the N19 lemmas).

### Q7: `StageSolver R X σ`

Owner: `StageSolver R X σ`; the implicit docstrings follow Q3.

Built (`ODE.Implicit`): the fields `init`, `applyMass`, `jacobian`, `factor`, `solve` of the library's
`StageSolver R I σ` with `R^[I]` replaced by `X`; the tolerance paragraph reads
`rnorm (r - W δ) ≤ tol * rnorm r` in the norm of `X`; the Newton and error tests use the
`ErrorNorm` of Q3. The `StageSolver.dense` choice: **`X` with `[HasFlatRepr X Rs n]`**, a Jacobian
oracle `jac : R → X → R^[n, n]` and the state `R^[n, n] × Option (LU R (Fin n))`. Reasons: a dense LU
needs an indexing of the components (`HasFlatRepr` gives it, as for `ErrorNorm.wrms`); it covers
products and `R^[I, J]`, which keeping `R^[I]` would exclude; `Complex64^[I]` has no `HasFlatRepr` and
a complex LU is out of scope, so complex states use `.krylov`. `StageSolver.krylov` is GMRES at
`K := R` with `[Inner R X]` and `[CopyInto X]`.
- **New finding (N25):** the flat length is `nI * 1` at `R^[I]` and `nI * 1 + nJ * 1` at a product, so
  at a generic `I` the Jacobian is typed `Float^[nI * 1, nI * 1]` (`Float^[3, 3]` works at a numeral).
  Recommendation: ask NumLean to normalize the instance (`n = nI`).
- **New question (also `newtonKrylov`, `minimize`):** the contracts name `rnorm` of `X` for the
  residual and gradient tests, but GMRES and the line searches measure with the Hilbert norm of
  `Inner R X`. They agree at `R^[I]`, at products and at `Complex64^[I]` over `Float`, and by
  definition in the Q1 route 1 statements (`norm₂ = requiv (rnorm ·)`); a state whose `RNorm` and
  `Inner` disagree would break the contracts. Options: (a) keep both mixins and document the
  agreement as a hypothesis of the Spec (built); (b) `krylov`, `newtonKrylov`, `minimize` take no
  `RNorm` and test with `√(re ⟪v, v⟫)`. Recommendation: (a) for `newtonKrylov` and `minimize`, whose
  contracts already cite `rnorm`; (b) for `StageSolver.krylov`, which has only the GMRES residual.

### New items

- **The in-place copy mixin `CopyInto X`** (`copyInto : X → X → X`, N20, marked `GAP(N20)` in
  the skeleton). NumLean 2be7e9c has no in-place copy mixin and `Impl.ODE.copyInto` is `R^[I]` only;
  `Axpy` cannot replace it (`0 • dst` turns a `NaN` in `dst` into `NaN`). The in-place solvers
  (ODE, implicit, `newtonKrylovInPlace`, `jvpInPlace`) need it; the pure `step`, `stepError`,
  `solve`, `solveFixed`, `solveUntil`, `Result.eval`, `stepImplicit`, `stepBDF2`, `solveImplicit`
  and `solveImplicitFixed` do not (a fresh buffer is `0 : X`). Instances: tensors over any element
  storage (so `Complex64^[I]` too) and products. Options: (a) a local class, to propose upstream
  (built, recommended); (b) require it for every ODE solver, so `solve` can reuse buffers
  (the cost: one more binder everywhere, no gain unless Phase 4 measures one); (c) no class, the
  in-place solvers stay at `R^[I]`/`HasFlatRepr` (against Binding decision 5 for general `X`).
  Phase 4 moves the class from the skeleton to `SciLeanReborn/Basic.lean`.
- **The `Method` split of `minimize`** (`Optim`). `.bfgs` needs a dense `H` and LU, so it cannot take a
  general `X`. Built: `Method R` has `gradientDescent ls | lbfgs memory ls`; `.bfgs` becomes the
  entry point `minimizeBFGS q x0 ls cfg` at `R^[I]`, implemented as the library's `Impl.Optim.bfgs`.
  Only the `.bfgs` call sites change (`SciLeanRebornTests/Optimization.lean`, `Examples`).
  Alternatives: (b) keep `.bfgs` in `Method` and gate it by `[HasFlatRepr X Rs n]`, which an
  inductive constructor cannot express, so `minimize` would need `HasFlatRepr` for every method
  or reject `.bfgs` at run time; (c) a second `minimize` at `R^[I]` (a twin, against Binding decision
  4). Recommendation: the split (a). `minimizeNewton`, `nelderMead`, `minimize1D` and
  `goldenSection` are unchanged. L-BFGS keeps its history as `S Y : Array X`, `ρ : Array R`,
  `head`, `count`, `γ`.
- **The 400-line limit.** `ODE/Types.lean` has 387 lines and `ODE/Implicit.lean` 379. The new public
  declarations are `ErrorNorm` (`wrms`, `normwise`, `Default`), `CopyInto` and, in `Implicit`, the
  widened `StageSolver` docstrings. Recommendation: `ErrorNorm` and `CopyInto` go to a new public
  file `ODE/ErrorNorm.lean` (listed in the `ODE` umbrella), `CopyInto` itself to
  `SciLeanReborn/Basic.lean`; `ODE/Implicit.lean` splits into the solvers and the adapters
  (`ODE/ImplicitAdapters.lean`) in Phase 5. `check_layout.py` enforces the limit.
- **The shared mixins on products are L2, the Mathlib norm there is max** (Q1): every Spec statement
  about a norm at a product must be in `rnorm`/`norm₂`.
- **Not covered by the skeleton, by design:** `newtonSystem`, `gradient`, `jacobian`, `hessian`,
  the stencils, grid operators, conservation laws and compact schemes stay at `R^[I]` / `R^[I, J]`
  (examples check that they still elaborate); `derivative` is scalar.

### The `sorry` audit

`git grep -n sorry` of `SciLeanReborn` and `SciLeanRebornTests` against `master`: the library has no
new `sorry`, `Probe.lean` has none (its one match is "no `sorryAx`" in a docstring), and the only
new `sorry`s are the **26 bodies** below in `SciLeanRebornTests/Generalization/Skeleton.lean`
(the other matches are comments). No closed `sorry` constant and no
`sorry` in an `Instances`/`Values`/`Calls` check.
- `LinearAlgebra` (5): `cgInPlace`, `gmresInPlace`, `arnoldi`, `lanczos`, `lanczosCoeffs`.
- `ODE` (9): `step`, `stepError`, `solve`, `solveFixed`, `Result.eval`, `solveUntil`,
  `solveFinalInPlace`, `solveFixedFinalInPlace`, `solveUntilFinalInPlace`.
- `ODE.Implicit` (8): `stepImplicit`, `stepBDF2`, `solveImplicitFinalInPlace`,
  `solveImplicitFixedFinalInPlace`, `solveImplicit`, `solveImplicitFixed`, `StageSolver.dense`,
  `StageSolver.krylov`.
- `RootFinding` (1): `newtonKrylovInPlace`.
- `FinDiff.Derivatives` (2): `jvp`, `jvpInPlace`.
- `Optim` (1): `minimize`.

`scripts/check_layout.py` passes. The module docstring of `Skeleton.lean` lists its sections as built.

Phase 1 stops here for the owner's review.
