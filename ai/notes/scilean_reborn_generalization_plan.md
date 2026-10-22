# SciLeanReborn: algorithms on general vector spaces

Workflow-allowed-paths: SciLeanReborn/, SciLeanReborn.lean, SciLeanRebornTests/, SciLeanRebornTests.lean, README.md, COMPARISON.md, comparison.json, docs/, scripts/, ai/notes/
Workflow-allowed-escapes: sorry

## Status

Written 2026-10-21, after the port to NumLean `2be7e9c` (`66d6471`, the `Buffer` storage). Starts from
`master`. The stiff ODE plan (`scilean_reborn_stiff_plan.md`) was **paused after its Phase 1** and
is ready to resume on the generalized API. **The plan is done (Phases 1–7).**

**Complex scope (owner, 2026-10-22).** Complex `K` is implemented and tested (CG, GMRES, Arnoldi, the
Schrödinger example), but every Spec is at `K := ℝ`: complex Krylov is tested, not proved. Ritz values are
real only and Lanczos is real only; complex Ritz values and complex Lanczos are not offered. This is a
recorded scope decision.

**State after the PR 16 review (round 1, 2026-10-22).** Settled 11 records the decisions. Shared binders
are in `variable` lines, one `section` per binder set (public, `*Spec.lean` and `Internal/` files). The
local classes `LawfulRNorm` and `LawfulRNormInner` (`GAP(N24)`, `SciLeanReborn/Basic.lean`, instances in
`LinearAlgebra/Internal/Spec/Norm.lean`) replace the hypotheses `hadd`/`hsmul`/`hcont`/`hnorm`. The Specs
use three levels of instance arguments for `X`, tabulated in the module docstring of `Basic.lean`. The
low-priority `ErrorNorm.Default` instance from `normwise` is deleted: states without flat storage pass
`ErrorNorm.normwise`. The dead fields `LinearAlgebra.Config.rtol`/`atol` are deleted. `design.md` §3, N22
and N24 and the downstream notes are updated; N20, N23, N25, N27 and naming `K` at Krylov calls go to the
next NumLean gap sweep.

**State after Phase 7 (done).** Examples: `SciLeanReborn/ExamplesGeneral.lean` (a staggered-grid acoustic
model with the product state `(u, p)` through the explicit ODE solver and GMRES, s3; a complex Schrödinger
model by `ODE.solve` and a Crank–Nicolson step by `gmres (K := Complex64)`, s4), with run-time tests. The
stale public docstrings are fixed (s2), `design.md` §3 and §12 are rewritten (s5, s6), the `COMPARISON`
rows and the README are updated (s1, s9). The `scileanbench` re-run (s7) shows no row regressing on its
median and identical counts and errors; the only slower row by minimum time is `optim.lbfgs` at `Float^[2]`
(0.137 → 0.19 ms, N27), which the owner accepted on 2026-10-22 (marked `GAP(N27)` at `lbfgsDirection`).
`testHeatMemory` passes. The downstream notes for LeanFEM are in "Downstream: LeanFEM", and the stiff
plan is marked ready to resume (s8).

**State after Phase 6 (done).** The optimizers run on a general `X`; see "State after Phase 6" under
Phase 6 below. Phases 1–7 are done.

**Phase 6, s9.** The review skeleton is gone: `SciLeanRebornTests/Generalization/Skeleton.lean` and its
import are deleted, with no `sorry` body left from it. Its `Instances` section (the `inferInstance`
checks and the commented-out missing `HasDefaultFlatRepr`/`HasFlatRepr` instances, N21/N22) moved to
`SciLeanRebornTests/Generalization/Instances.lean` (namespace `SciLeanReborn.GeneralizationTests`).
`Probe.lean` stays.

**State after Phase 5 (done).** The implicit ODE API (`StageSolver R X σ`, `stepImplicit`, `stepBDF2`, the
six `solveImplicit*`, the adapters `StageSolver.dense` and `StageSolver.krylov`), `newtonKrylov(InPlace)` and
the finite-difference `jvp`/`jvpInPlace` run on a general `X` (`Y`) with the skeleton signatures; the
skeleton has only its `Optim` section left (1 `sorry` body, `minimize`). The bodies of the implicit solvers,
the adapters and `newtonKrylovInPlace` stay `sorry`: they are the stiff plan's Phase 2+. The details are
under Phase 5 below.

**State after Phase 4 (done).** The explicit ODE solvers (`step`, `stepError`, `solve*`, `solveFixed*`,
`solveUntil*`, `Result.eval`) run on a general `X` with the skeleton signatures and a trailing
`errNorm : ErrorNorm R X`; the Spec theorems are stated at a generic `X` (RK/Hermite in the
`AddCommGroup`/`Module`/`Axpy`/`LawfulAxpy` recipe, error bounds in `rnorm`); the skeleton has no `ODE`
section any more (12 `sorry` bodies). The details, the benchmarks and the cost of the pure solvers'
by-value copies (for the owner) are under Phase 4 below.

**State after Phase 3 (done).** The quadrature theorems are stated at a generic value type `Y` in
`RNorm.rnorm` and tested at `ℝ^[I] × ℝ^[J]`, `ℝ^[I, J]` and `ℂ^[I]`; the skeleton has no `Values`
section any more (21 `sorry` bodies). The details are under Phase 3 below.

**State after Phase 2 (done).** CG, GMRES, Arnoldi, Lanczos and the Ritz values run on a general `X`
with the skeleton signatures (`KrylovConfig`, `K` named at the call, bases `Array X`), and every Krylov
Spec theorem is stated at a generic `AdjointSpace` `X` with `norm₂`; the skeleton's `LinearAlgebra`
section is deleted (21 `sorry` bodies left). The details and benchmarks are under Phase 2 below.

**State after Phase 1 (done, reviewed 2026-10-21, owner: "Proceed to Phase 2").** `ValueSpace` is
deleted; its use sites carry the NumLean mixins they use. The library keeps its working `R^[I]` entry
points; the reviewed signatures are in `SciLeanRebornTests/Generalization/Skeleton.lean` (namespace
`SciLeanReborn.Skeleton`, one section per area: `LinearAlgebra`, `ODE`, `ODE.Implicit`, `RootFinding`,
`FinDiff`, `Optim`, plus `Instances` and `Values`; 26 `sorry` bodies at the end of Phase 1, 21 after Phase 2, with no `LinearAlgebra` section left; Phase 3 deleted `Values`) and the Q1 probe in `SciLeanRebornTests/Generalization/Probe.lean` (proved, no `sorry`). **Phases 2–6 replace each library
entry point in place with its skeleton signature (no twins) and delete it from the skeleton**; the
skeleton module and its `sorry`s disappear with Phase 6. The owner's answers are in
"Settled by the Phase 1 review" below and bind Phases 2–7. NumLean stays pinned at `2be7e9c`.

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
   `{R Rs} [RealModelOps R Rs] {X} [AddGroupOps X] [SMul R X] [Axpy R X]` (+ `[CopyInto X]` in place,
   + an `ErrorNorm R X` argument when adaptive; `[RNorm X R]` only where `rnorm` is used), a Krylov
   method `{R Rs} [RealModelOps R Rs] {K} [RCOps R K] {X} [AddGroupOps X] [SMul K X] [Axpy K X]
   [Inner K X]` (as built in the skeleton). There is no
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
| ODE implicit (skeleton) | `stepImplicit`, `stepBDF2`, `solveImplicit*`, `StageSolver R I σ` | `sorry` bodies; WRMS by contract | **general `X`**; `StageSolver R X σ` (Q7); the same `ErrorNorm`. Built in Phase 5 (library, `sorry` bodies). `ODE.Implicit` |
| ODE implicit | `StageSolver.dense` | assembles `M` and `W` densely, LU | **`X` + `HasFlatRepr X Rs n`**, Jacobian oracle `R → X → R^[n, n]` (Q7). Built in Phase 5 (`ODE/ImplicitAdapters.lean`). `ODE.Implicit` |
| ODE implicit | `StageSolver.krylov` | VS (GMRES) | **general `X`** with `K := R`, `maxIter` explicit. Built in Phase 5 (`ODE/ImplicitAdapters.lean`). `ODE.Implicit` |
| RootFinding | `newtonKrylov(InPlace)` (skeleton) | VS + FD JVP | **general `X`** (`Inner R X`, `RNorm X R`, `CopyInto X`); `NewtonKrylov.Config.ofDim`. Built in Phase 5 (`sorry` body). `RootFinding` |
| RootFinding | `newtonSystem` | dense Jacobian, LU | **stays `R^[I]`** |
| FiniteDifferences | `jvp`, `jvpInPlace` | algorithm VS, Impl loops over components | **general `X`, `Y`** (vector operations; rewritten and proved in Phase 5). `FinDiff` |
| FiniteDifferences | `gradient`, `jacobian`, `hessian`, stencils, operators, conservation laws | IDX by nature | **stays** (grid functions `R^[n]`, coordinate perturbations) |
| Optimization | `minimize` `.gradientDescent`, `.lbfgs` | VS algorithm; L-BFGS Impl uses a flat ring buffer `R^[memory·nI]` | **general `X`**; `Method` is split, L-BFGS history `Array X`. `Optim` |
| Optimization | `.bfgs` | dense `H`, LU | **stays `R^[I]`**, as its own entry point `minimizeBFGS` (the `Method` split). `Optim` |
| Optimization | `minimizeNewton`, `nelderMead` | dense Hessian / simplex | **stays `R^[I]`** |
| Quadrature | `apply`, `composite`, `integrate`, `integrateOn` | generic `Y` via `ValueSpace` | **general `Y`** (mixins, done in s1; `[RNorm Y R]` only for the adaptive ones). `Values` |
| Interpolation | all | generic `Y` via `ValueSpace` + `HasFlatRepr Y` to store `Y^[n]` tables | **general `Y`** (mixins, done in s1) **+ `HasDefaultFlatRepr Y`** for the tables (Q5). `Values` |

## Settled by the Phase 1 review (owner, 2026-10-21; binding for Phases 2–7; item 10 added 2026-10-22; item 11 added 2026-10-22 by the PR 16 review)

These supersede the original recommendations of the questions below (kept for the record) and the
"Binding decisions" where they differ.

1. **Specs (Q1).** Krylov Spec theorems over `[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X]
   [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]`, with norms written `norm₂` (`√⟪x, x⟫`), **never
   `‖·‖`** (the Mathlib norm of a product is the max norm). Statements that carry a norm (ODE error
   control) are in `rnorm` with NumLean's lawful classes and the hypothesis
   `rnorm (a • v) = |a| rnorm v` (`hsmul`). `Theory/` stays Mathlib-only and is reached through the
   bridge (`open scoped NumLean.Bridge`). No `WithLp`, no new `Norm2` class: the L2 norm is the
   inner-induced `norm₂`, the computable norm is `RNorm`. `ℝ^[I]` stays an instance of every statement.
   **As built in Phase 2:** the unchanged Mathlib-only `Theory/` is applied at `WithLp 2 X` (NumLean's
   scoped instances) through the transport lemmas of `LinearAlgebra/Internal/Spec/L2.lean`; `WithLp`
   stays inside `Internal/Spec` proofs, never in a public statement or an Impl. Later areas that need
   a Theory on a generic `X` (ODE, optimization) reuse this pattern, and a `Theory/` definition that
   only needs `Inner` is weakened to `[AddCommGroup E] [Module ℝ E] [Inner ℝ E]` (as `energyNorm`).
2. **Krylov scalar (Q2).** `{R K} [RCOps R K]` for CG, GMRES, Arnoldi; Lanczos real only. `K` cannot
   be inferred: the call site names it, `cg (K := Float) …`, `lanczos (R := Float) …`.
3. **Error norm (Q3).** `ErrorNorm R X` is a **trailing argument** of the adaptive solvers, `errorNorm`,
   `initialStep` and the implicit solvers, with the instance-search default `ErrorNorm.Default`
   (`wrms` wherever `[HasFlatRepr X Rs n]`, else `normwise`). `eval : R → R → X → X → X → R`
   (`rtol atol x xNew e`), so `Config` and `ImplicitConfig` are unchanged and share the norms.
   `ErrorNorm.wrms` is today's component-wise WRMS (so every existing number, including the SciPy
   parity `dopri5 steps 56 (RK45 56)`, is unchanged at `R^[I]`). `ErrorNorm.normwise` is plain
   `rnorm e / (atol + rtol · max (rnorm x) (rnorm xNew))` (L2 at `R^[I]`), **not** rescaled by `1/√n`;
   an RMS norm is attached by a type synonym with its own `RNorm`. The Theory/Spec side states
   error-control results for an arbitrary error norm where possible.
4. **Iteration counts (Q4).** `KrylovConfig R` (`rtol := 1e-5`, `atol := 0`, `maxIter` **without
   default**) is an explicit argument without default value; `KrylovConfig.ofDim n` is `maxIter :=
   10 * n`. `StageSolver.krylov` takes `maxIter : ℕ` explicitly. `NewtonKrylov.Config.innerMaxIter`
   **keeps its default `100`**, plus `NewtonKrylov.Config.ofDim n`; the rule `innerMaxIter = 0 ↦ 10 n`
   is dropped. The shared `LinearAlgebra.Config` keeps its shape (`schur`, `svd`).
5. **Interpolation tables (Q5).** Keep `Y^[n]` (`HasDefaultFlatRepr Y`): no product or
   `Complex64^[I]` values in `interp*`/`solveTridiagonal` until N21/N22; a product value is passed as
   two tables. `Quad` takes products and complex tensors.
6. **Krylov bases (Q6).** `Array X` with a size proof; `vec j` reads one.
7. **Implicit ODE (Q7).** `StageSolver R X σ`. `StageSolver.dense` is on `X` with
   `[HasFlatRepr X Rs n]` (Jacobian oracle `R → X → R^[n, n]`; note N25 for the flat length).
   `StageSolver.krylov` drops `RNorm` and measures with `√⟪v, v⟫`. `newtonKrylov` and `minimize` keep
   both `RNorm` and `Inner`, with `rnorm`/inner-norm agreement as a **Spec hypothesis**.
8. **Structure.** A local `CopyInto X` (`GAP(N20)`) for the in-place solvers only (ODE, implicit,
   `newtonKrylovInPlace`, `jvpInPlace`); it goes to `SciLeanReborn/Basic.lean` (Phase 4). `minimize`'s
   `Method` is split: `gradientDescent ls | lbfgs memory ls`; `.bfgs` becomes the entry point
   `minimizeBFGS` at `R^[I]`. `ErrorNorm` lives in a new public `ODE/ErrorNorm.lean` (in the `ODE`
   umbrella; Phase 4). `ODE/Implicit.lean` splits in Phase 5 (`ODE/ImplicitAdapters.lean`), and
   `ODE/Types.lean` (387 lines) must stay under 400.
9. **NumLean gaps N20–N25: not requested now** (NumLean stays pinned). Phases 2–6 keep the local
   workarounds, marked `GAP(N<k>)`; `design.md` §12 lists them as future requests. **N24 in its
   stronger form:** a lawful mixin `rnorm x = √⟪x, x⟫` (at `ℝ` via `requiv`) wherever both `RNorm` and
   `Inner` exist; it implies the scaling law and would later replace the `hsmul` and the
   norm-agreement Spec hypotheses by instance arguments.
10. **Phase 7 answers (owner, 2026-10-22).** (a) A public docstring that no longer matches the code
    may be fixed by a step as a comment-only edit (no declaration, binder, statement, default or import
    changes); anything beyond that stays a `decision`. (b) The `optim.lbfgs` slowdown at `Float^[2]`
    (0.137 → 0.19 ms) is accepted as the cost of NumLean's `Tensor` operations (N27, marked
    `GAP(N27)`); it is not worked around locally and is fixed by the next NumLean gap sweep.
11. **PR 16 review decisions (owner, 2026-10-22, round 1).** Revises settled 1, 3, 4, 7 and 9.
    (a) **Style.** Shared implicit and instance binders go into `variable` lines, one `section` per
    binder set, in public, `*Spec.lean` and `Internal/` files. Signatures keep only explicit
    arguments, defaults and the return type; `K` is still named at Krylov calls (`(K := K)`).
    (b) **GAP(N24) as built.** Local Prop classes in `SciLeanReborn/Basic.lean`, next to
    `CopyInto`/`LawfulCopyInto`: `LawfulRNorm X` (triangle inequality, `rnorm (c • v) = |c| * rnorm v`,
    continuity) and `LawfulRNormInner ℝ X` (`rnorm v = norm₂ ℝ v`). They replace the hypotheses
    `hadd`/`hsmul`/`hcont`/`hnorm` as instance arguments. This revises settled 1 ("`rnorm` + `hsmul`
    hypothesis"), 7 (agreement "as a Spec hypothesis") and 9 (the stronger form is built locally as
    these classes). The docstrings of `newtonKrylov`, `minimize` and `StageSolver.krylov` name
    `LawfulRNormInner` as the assumption on `X`.
    (c) **Three Spec levels for `X`**, one `section` each, documented in the module docstring of
    `SciLeanReborn/Basic.lean`: (1) NumLean operations only (`AddGroupOps`, `SMul ℝ`, `Axpy ℝ`,
    `CopyInto`): structural statements using no law; (2) `AddCommGroup`/`Module ℝ`/`Axpy`/`LawfulAxpy`
    plus `RNorm`/`LawfulRNorm` for error bounds (`Normed…` only where derivatives or `∫` need the
    topology); (3) Krylov/optimization rates over `NormedAddCommGroup`/`NormedSpace ℝ`/`Inner`/
    `AdjointSpace`/`Axpy`/`LawfulAxpy`.
    (d) **Error norm.** Revises settled 3: the low-priority `ErrorNorm.Default` instance from
    `normwise` is deleted. `wrms` stays the default for flat storage; other states pass
    `errNorm := ErrorNorm.normwise` (or their own) explicitly. `normwise` stays unscaled L2.
    (e) **Config.** Revises settled 4: the dead fields `LinearAlgebra.Config.rtol`/`atol` are deleted.
    The downstream notes list all breaking changes.
    (f) **Complex scope.** Complex Krylov is tested, not proved (every Spec is at `K := ℝ`); complex
    Ritz values and complex Lanczos are not offered.
    (g) **Out of scope**, for the next NumLean gap sweep: N23 (complex `K` storage; keep `GAP(N23)`),
    N25 (`nI * 1`), N20 (`CopyInto` stays local), N24 upstream (the lawful norm classes move to NumLean
    later), N27, and naming `K` at Krylov calls (needs a NumLean class naming the inner-product scalar).

## Review questions for Phase 1 (answered; kept for the record)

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

## Phase 1: Public API skeleton, probes, review stop [done]

Done (the owner chose to put the skeleton in the tests, not the library):

- [x] Every entry point of the inventory has its generalized public signature (binders, docstrings
  with the contract) in `SciLeanRebornTests/Generalization/Skeleton.lean`, with `sorry` bodies where
  the Impl is not rewritten (26) and `#synth`/`example` checks at `R^[I]`, `R^[I] × R^[J]`,
  `R^[I, J]`, `Complex64^[I]` over `Float` and the call shapes of the existing tests. The library
  keeps its `R^[I]` entry points; Phases 2–6 replace them in place and delete the skeleton section.
- [x] `ValueSpace` deleted (`Basic.lean`); the mixins at its use sites (`[RNorm Y R]` only in
  `integrate`, `integrateOn`, `Quadrature/Internal/Impl/Adaptive.lean`).
- [x] The Q1 probe (`SciLeanRebornTests/Generalization/Probe.lean`): a CG theorem and an explicit-ODE
  theorem at a generic `X`, proved, with instances at `ℝ^[I]` and `ℝ^[I] × ℝ^[J]`.
- [x] `SciLeanRebornTests/reference/ode_error_norm.py`: SciPy RK45/RK23 with a pluggable error norm,
  the source of the Q3 inventory.
- [x] `## Questions for review` (Q1–Q7, new items, the `sorry` audit), answered by the owner
  (above). `design.md` §12 has the gap rows N20–N25.

Exit criterion met: builds (library, tests, `scileantests`), `sorry` only in the skeleton bodies.

## Phase 2: Krylov methods on `X` [done]

CG, GMRES (restart, preconditioner), Arnoldi, Lanczos, Ritz values on general `X`, with the
signatures of the skeleton's `LinearAlgebra` section (settled 2, 4, 6): `K` named at the call site,
`KrylovConfig` (added to the public `LinearAlgebra/Types.lean`) with `maxIter` explicit and
`KrylovConfig.ofDim`, bases `Array X`, Ritz values real only. The call sites that change (tests,
`Examples`, Poisson, `NewtonKrylov`, `StageSolver.krylov`, the basis-reading test helpers and the
`KrylovSpec` statements) are listed in the skeleton's section comment. Spec: the existing
CG/GMRES/Arnoldi/Lanczos theorems over `AdjointSpace` with `norm₂` (settled 1), instantiated at
`ℝ^[I]` so every existing statement still holds. Tests: `ℝ^[I]`, a product `R^[I] × R^[J]`
(block-diagonal operator), nested `R^[I, J]`, `Complex64^[I]` with `K := Complex64`. Benchmarks of
CG/GMRES at `Float^[n]` do not regress.

### Phase 2 baseline

Taken at commit `1c3354a` (before any Krylov change; plus the new `linalg.iterative.gmres` problem),
on the five Krylov problems copied to a temporary directory: `lake exe scileanbench DIR` and
`python3 SciLeanRebornTests/bench/run_scipy.py DIR`, three runs each. Times in ms: the median over
the three runs of the reported `median_s`, and the smallest `min_s` of the three runs; `evals` as
reported (Lean's `matvecs` includes the initial and final residuals, SciPy counts iterations). All
rows are `status: ok` within `tol`. Phase 2 must stay within noise of the Lean columns (the runs
differ by up to ~15 %, `pde.operators.cg2d` by up to ~25 %).

| problem | Lean median | Lean min | Lean evals | SciPy median | SciPy min | SciPy evals |
| --- | --- | --- | --- | --- | --- | --- |
| `linalg.iterative` (CG, 1D Laplacian, n = 1000) | 8.30 | 8.18 | 502 | 17.56 | 16.05 | 500 |
| `linalg.iterative.gmres` (GMRES(20), convection, n = 200) | 9.55 | 7.21 | 482 | 82.46 | 78.11 | 458 |
| `linalg.eigen-iterative` (Lanczos, k = 60, n = 2000) | 28.92 | 22.50 | 60 | 4.16 | 2.88 | 60 |
| `pde.operators.cg2d` (CG, 2D Laplacian, n = 128) | 426.6 | 337.7 | 266 | 139.3 | 105.1 | 266 |
| `pde.operators.poisson2d` (CG, one iteration, n = 128) | 6.81 | 5.03 | 1 | 9.97 | 8.17 | 1 |

**After s2 (CG on `X`, generic Impl with `Axpy.axpy`, no temporaries).** Same procedure, eight runs of
the three CG rows (median of the reported medians, smallest `min_s`), all `status: ok`, `evals`
unchanged:

| problem | Lean median | Lean min | Lean evals |
| --- | --- | --- | --- |
| `linalg.iterative` | 6.69 | 5.27 | 502 |
| `pde.operators.cg2d` | 401.8 | 314.3 | 266 |
| `pde.operators.poisson2d` | 6.69 | 5.05 | 1 |

Not slower than the baseline beyond noise (the three vector updates no longer allocate). The CG
numbers are unchanged: the iteration counts (10 for the Laplacian of size 20, SciPy's 31, 66, 132,
266) and `matvecs = iterations + 2`.

**After s3 (Arnoldi, Lanczos and Ritz values on `X`, `Vector X` basis, `Axpy.axpy` projections).**
Same procedure, eight runs of `linalg.eigen-iterative` (median of the reported medians, smallest
`min_s`), all `status: ok` (error `2.7e-15`), `evals` unchanged:

| problem | Lean median | Lean min | Lean evals |
| --- | --- | --- | --- |
| `linalg.eigen-iterative` | 28.72 | 22.00 | 60 |

Not slower than the baseline (28.92, 22.50). The Arnoldi, Lanczos and Ritz numbers of the tests are
unchanged: the NumPy models at `1e-12`, the exact breakdowns, and `lanczosCoeffs` equal to the
coefficients of `lanczos` bit for bit.

**After s6 (GMRES on `X`, generic `Arnoldi.mgs`, `axpy` combination, `givensK`).** Same procedure,
eight runs of `linalg.iterative.gmres` (median of the reported medians, smallest `min_s`), all
`status: ok` (error `4.4e-9`, as at the baseline), `evals` unchanged:

| problem | Lean median | Lean min | Lean evals |
| --- | --- | --- | --- |
| `linalg.iterative.gmres` | 5.27 | 4.10 | 482 |

Faster than the baseline (9.55, 7.21): the projections of the Gram–Schmidt pass and the terms of
`combine` no longer allocate. The GMRES numbers of the tests are unchanged: the NumPy cycle model
at `1e-12`, the exact lucky breakdowns, the SciPy comparisons, the counts (27, 12, 32, 13; the
stagnating GMRES(2) at `10 n = 30`), and the bitwise `combine = Σ yᵢ vᵢ` check.

**s8 (the CG Spec on a generic `X`).** `cg_minimizes`, `cg_finite_termination` and `cg_error_le`
are stated at `{X} [NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
[Axpy ℝ X] [LawfulAxpy ℝ X]` with `norm₂ ℝ` (settled 1); the symmetry is
`∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫`, the dimension `Module.finrank ℝ X` (`[FiniteDimensional ℝ X]`). The
unchanged Mathlib-only Theory is applied at `E := WithLp 2 X` with NumLean's scoped instances
(`open scoped NumLean.AdjointSpace`: the inner product of `X` and the norm `norm₂ ℝ ∘ ofLp`), to the
operator conjugated by `WithLp.linearEquiv`; the transport lemmas are in
`LinearAlgebra/Internal/Spec/L2.lean`. **`WithLp` is used only inside the `Internal/Spec` proofs**:
it appears in no statement of the public layer and in no Impl. `Theory/Krylov.lean`'s `energyNorm`
now takes `[AddCommGroup E] [Module ℝ E] [Inner ℝ E]` (Mathlib only). The former `ℝ^[I]`
statements are derived in `SciLeanRebornTests/LinearAlgebraGeneral.lean` (`A.IsSymmetric`,
`norm₂_eq_norm`, `finrank_tensor_real`), which also applies the three theorems at
`ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]`. `FiniteDimensional ℝ (ℝ^[I])` is a local instance (GAP(N26)).

**s9 (the Arnoldi, Lanczos and Ritz Spec on a generic `X`).** Every `KrylovSpec.lean` theorem is
stated at the same `X` and delegates in one line, with no `sorry` and only the standard axioms. The
Impl is read on `WithLp 2 X` through `toLp`: the basis through `Arnoldi.basisL`, and the operator
through `L2.lift` (`L2.liftLin`). The Theory is unchanged. The statements changed as follows.
- `arnoldi_orthonormal` states orthonormality entry by entry,
  `inner ℝ (a.vec i) (a.vec j) = if i = j then 1 else 0` for `i, j ≤ steps`, because Mathlib's
  `Orthonormal` needs an `InnerProductSpace`.
- `lanczos_eq_arnoldi`, `charpoly_lanczos_ritzBlock` and `Lanczos.ritzValues_exact_of_breakdown`
  take the symmetry as `∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫`.
- `arnoldi_breakdown` and the two `ritzValues_exact_of_breakdown` take `[FiniteDimensional ℝ X]`
  and use `LinearMap.charpoly A`.
- The Ritz statements are at `Arnoldi ℝ X k` for any `X`.

`arnoldiT_charpoly_dvd` (Spec) now holds on any finite dimensional inner product space. The
`ℝ^[I]` Gram–Schmidt reading that GMRES used then was `Arnoldi.mgs_real_tensor` (deleted in s10). The tests
(`LinearAlgebraGeneral.lean`, section `KrylovSpec`) derive the former `ℝ^[I]` statements:
`Orthonormal` through `orthonormal_iff_ite`, `A.IsSymmetric` directly, and the charpoly of
`finvecEquiv.conj A` by `LinearEquiv.charpoly_conj` with the N26 instance. They also apply the
theorems at `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]`, and check the axioms of all eleven with `#guard_msgs`.

**s10 (the GMRES Spec on a generic `X`).** `gmres_minimizes` is stated at the same `X`, with
`norm₂ ℝ (b - A r.x) ≤ norm₂ ℝ (b - A (x0 + y))`, and delegates in one line, with no `sorry` and
only the standard axioms. `Spec/GMRES.lean` reads the storage on `WithLp 2 X` (`storeN`, the basis
through `Arnoldi.basisL`) and re-proves `zero_real`, `start_real`, `step_real` (through the generic
`Arnoldi.mgs_real`), `cycle_real`, `combine_real` (through `toLp`, `List.foldl_hom`), `outer_real`
and `gmres_real` (iterate through `ofLp`, `residualNorm = norm₂ ℝ (b - A x)`) against the
unchanged `gmresT` for `L2.lift A` and `L2.lift M`; `applyRotations_real`, `rotate_real` and
`backSolve_real` hold no state vector and are unchanged. `Arnoldi.mgs_real_tensor` is deleted. The
`RootFinding` statements calling `gmres` at `ℝ^[I]` are unchanged. The tests (section `GMRESSpec`)
derive the former `ℝ^[I]` statement with `‖·‖` by `norm₂_eq_norm`, apply the theorem at
`ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]`, and check its axioms with `#guard_msgs`. All Krylov statements of
the plan are now at a generic `AdjointSpace` `X`.

**After Phase 2 (s11).** Same procedure as the baseline (a temporary directory with the five Krylov
problems, `lake exe scileanbench DIR` and `run_scipy.py DIR`, three runs each; median of the
reported medians, smallest `min_s`), at commit `9ff2ed0`. All rows `status: ok`, `evals` and errors
unchanged. SciPy's `pde.operators.cg2d` median (1019.7) is one slow run of three (the baseline was
139.3), so only the Lean columns are compared.

| problem | baseline median | baseline min | after median | after min | evals | error |
| --- | --- | --- | --- | --- | --- | --- |
| `linalg.iterative` (CG) | 8.30 | 8.18 | 6.64 | 6.25 | 502 | 0 |
| `linalg.iterative.gmres` (GMRES(20)) | 9.55 | 7.21 | 5.42 | 5.10 | 482 | 4.4e-9 |
| `linalg.eigen-iterative` (Lanczos) | 28.92 | 22.50 | 28.59 | 26.97 | 60 | 2.7e-15 |
| `pde.operators.cg2d` (CG 2D) | 426.6 | 337.7 | 400.0 | 315.8 | 266 | 5.3e-15 |
| `pde.operators.poisson2d` (CG, 1 iteration) | 6.81 | 5.03 | 6.42 | 5.00 | 1 | 6.7e-16 |

SciPy after: 3.33 / 2.72 (Lanczos), 16.64 / 16.20 (CG), 85.04 / 76.50 (GMRES), 113.6 min (cg2d),
10.25 / 8.12 (poisson2d). No row is slower beyond noise: the medians are equal or better. The
Lanczos `min` (26.97 against 22.50; 22.00 in the eight runs of s3) is the spread of a run dominated
by one 60-step recurrence on `n = 2000`; its median is unchanged. CG and GMRES are faster (the
update, projection and `combine` temporaries are gone).

**State after Phase 2.**
- *Public declarations.* `KrylovConfig R` (`maxIter` explicit, `rtol`, `atol`) with
  `KrylovConfig.ofDim n` (`maxIter := 10 n`) in `LinearAlgebra/Types.lean`; `Arnoldi K X k` and
  `Lanczos R X k` carry `basis : Array X`; `cgInPlace`/`cg`, `gmresInPlace`/`gmres`, `arnoldi`,
  `lanczos`, `lanczosCoeffs`, `Arnoldi.vec`, `Lanczos.vec`, `Arnoldi.ritz*`, `LanczosCoeffs.ritz*`
  have the skeleton signatures: `{R Rs} [RealModelOps R Rs] {K} [RCOps R K] {X} [mixins]`, `K` named at
  the call (`cg (K := Float) …`), an explicit `KrylovConfig`, Ritz values real only. `Config` is read
  by no Krylov method any more (it keeps its shape).
- *Internal choices.* `Impl.LinearAlgebra.innerNorm K v = √(re ⟪v, v⟫)`; `givensK` (complex Givens,
  `givensK_real` reduces it to `givens`); the Hessenberg matrix, the rotation sines and the
  right-hand side `g` are `Vector K _` (GAP(N23)), the basis a `Vector X (m + 1)`; all updates are
  `Axpy.axpy`. `WithLp 2 X` appears only inside the `Internal/Spec` proofs (`Spec/L2.lean`:
  `lift`, `liftLin`, `krylov_lift`, `toLp_axpy`, …), never in a statement or an Impl; the Theory is
  unchanged except that `energyNorm` takes `[AddCommGroup E] [Module ℝ E] [Inner ℝ E]`. The local
  instance `FiniteDimensional ℝ (ℝ^[I])` is GAP(N26).
- *Statement forms.* Every Krylov theorem is at `{X} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]` with `norm₂ ℝ`; symmetry as
  `∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫`; dimension as `Module.finrank ℝ X` with `[FiniteDimensional ℝ X]`;
  `arnoldi_orthonormal` entry by entry; `LinearMap.charpoly` for the breakdown statements. All are
  one-line delegations with only the standard axioms (`#guard_msgs` in the tests).
- *Call sites changed.* `Examples` (`cgLaplacian`, `gmresConvection`, `poisson2D`), the tests
  (`LinearAlgebra`, `FiniteDifferences`, their basis-reading helpers), `Bench.lean`, and the
  `NewtonKrylov` statements (`gmres (K := ℝ)`, `KrylovConfig` literal). `NewtonKrylov.Config` and
  `StageSolver.krylov` are unchanged. **For Phase 5:** the docstrings of `NewtonKrylov.Config.innerMaxIter`
  (`RootFinding/Types.lean`) and of `StageSolver.krylov` (`ODE/Implicit.lean`) still describe
  gmres's former `0 ↦ 10 n` default; with `KrylovConfig` the limit is explicit.
- *Tests* (`SciLeanRebornTests/LinearAlgebraGeneral.lean`, plus the unchanged `ℝ^[I]` numbers of
  `LinearAlgebra.lean`): CG, Arnoldi, Lanczos, Ritz values and GMRES at `Float^[5] × Float^[7]`
  against `Float^[12]`, `Float^[6, 6]` against `Float^[36]`, and `Complex64^[8]` with
  `K := Complex64` (against NumPy), with exact breakdowns, restart, preconditioner, `givensK`, and
  `noncomputable` calls at `ℝ^[I]`.
- *Skeleton.* 21 `sorry` bodies, no `LinearAlgebra` section left; the only other `sorry` are the
  existing `Proof: hard` theorems and the ODE/implicit skeleton parts of Phases 4–6.

## Phase 3: Quadrature, interpolation and tridiagonal values [done]

`ValueSpace` is gone (Phase 1); the mixins are in place in Quadrature, Interpolation and
`solveTridiagonal(Cyclic)`. Here: the Spec side and tests. Quadrature values in products and complex
tensors are tested; interpolation and tridiagonal tables stay `Y^[n]` with `HasDefaultFlatRepr Y`
(settled 5), so product and `Complex64^[I]` values are not available there (N21/N22) and are not
tested; a product value is two tables.

### Statement forms

The recipe for every Phase 3 quadrature theorem (settled 1 and 7):

- `R := ℝ` and `{Y : Type}` carry only the Mathlib structure the statement needs:
  `[AddCommGroup Y] [Module ℝ Y]` for the rule formulas, otherwise `[NormedAddCommGroup Y]
  [NormedSpace ℝ Y]`, plus `[CompleteSpace Y]` where `∫` appears.
- NumLean's priority-50 bridges (`instAddGroupOpsOfAddCommGroup`,
  `instNormedAddGroupOpsOfNormedAddCommGroup`) supply the `AddGroupOps Y` the Impl takes; `SMul ℝ Y`
  comes from `Module ℝ Y`.
- Where the library computes `rnorm` (`integrate`, `integrateOn`) or a statement measures a value,
  `[RNorm Y ℝ]` is an explicit binder, so that it is NumLean's L2 `instRNormProd` at a product, not
  the bridged max norm.
- Statements are in `RNorm.rnorm`, never `‖·‖`. The laws a statement uses are hypotheses:
  `hsmul : ∀ (c : ℝ) (v : Y), RNorm.rnorm (c • v) = |c| * RNorm.rnorm v` (N24),
  `hadd : ∀ u v : Y, RNorm.rnorm (u + v) ≤ RNorm.rnorm u + RNorm.rnorm v`,
  `hcont : Continuous (RNorm.rnorm : Y → ℝ)`.
- No NumLean lawful normed class is used: a `NormedAddGroupOps ℝ Y` binder would bring a second
  `AddGroupOps Y`.
- Every statement must apply, with exactly the library's instances, to the library's calls at
  `ℝ^[J]` (the former statement is derived from it), at `ℝ^[I] × ℝ^[J]` and at `ℝ^[I, J]`, and at
  `ℂ^[I]` where its `SMul ℝ (ℂ^[I])` allows; `SciLeanRebornTests/ValuesGeneral.lean` has the
  `example`s.
- Interpolation and the tridiagonal solves keep their Spec at `ℝ^[J]` (settled 5).

Findings of s1 (`Rule.apply_eq`, `Rule.composite_eq`, `integral_univ_eq_transformed` at a generic
`Y`): the `AddCommGroup` bridge meets the library's instances at instance transparency at
`ℝ^[I] × ℝ^[J]`, `ℝ^[I, J]` and `ℂ^[I]` (`AddGroupOps` is `instAddGroupOpsOfAddCommGroup`, `SMul ℝ`
is the `Module ℝ` one; checked with `with_reducible_and_instances rfl`), so no `NormedAddCommGroup`
fallback and no instance equality for `ℂ^[I]` is needed. The proofs are the old ones.

Findings of s2 (`integrate_converged`, `integrate_value_eq`, `integrateOn_univ`, and all of
`Internal/Spec/Adaptive.lean`, at `{Y} [AddCommGroup Y] [Module ℝ Y] [RNorm Y ℝ]`): the segment error
is the Impl's own `RNorm.rnorm (K - G)`, so `rnorm_eq_norm_tensor` is no longer used there. The
only law is `hneg : ∀ v : Y, RNorm.rnorm (-v) = RNorm.rnorm v` of `integrate_converged` (the value of
`b < a` is negated; `hsmul` is not needed). It holds at `ℝ^[J]` (`norm_neg`), at `ℝ^[I] × ℝ^[J]` with
`instRNormProd` (componentwise, `rnorm_prod_def`), at `ℝ^[I, J]`, and at `ℂ^[I]`
(`LawfulNormedAddGroupOps.rnorm_neg`). `ℂ^[I]` has the library's `RNorm` (`√(re ⟪x, x⟫)`), so all
three theorems apply there. Later bounds that negate a value should take `hneg` the same way.

Findings of s3 (`Rule.trapezoid_composite_error_le`): the laws `hadd`, `hsmul`, `hcont` make `rnorm`
a continuous `Seminorm.of`; the Theory (`Theory/Seminorm.lean`, Mathlib only) has
`exists_dual_le_seminorm` (Hahn–Banach on the line `ℝ ∙ v`), `seminorm_iteratedDerivWithin_le` (any
order `k`) and `trapezoid_composite_error_le_seminorm`, from which the `‖·‖` theorem is derived with
`normSeminorm`. With `[NormedAddCommGroup Y]` the Mathlib `+`, `-`, `•` of the statement meet the
library's calls (the `AddCommGroup` bridge) with no further work. The laws hold at `ℝ^[J]` and
`ℝ^[I, J]` from `rnorm = ‖·‖`; at the product `hsmul` is proved by hand, `hadd` is NumLean's
`LawfulNormedAddGroupOps.rnorm_add_le` and `hcont` follows from `rnorm_prod_def`; at `ℂ^[I]`
(`NormedSpace.complexToReal`, the library's `SMul ℝ` and `rnorm`) from `LawfulRNormOver.requiv_eq`.
The Gauss–Legendre bound (s4) reuses these three laws and the seminorm lemmas.

Findings of s4 (`Rule.gaussLegendre_composite_error_le`, in `rnorm` at `{Y} [NormedAddCommGroup Y]
[NormedSpace ℝ Y] [CompleteSpace Y] [RNorm Y ℝ]` with `hadd`, `hsmul`, `hcont`): the reduction to
the scalar case was blocked at the endpoints. The old sorry'd theorem bounds the global
`iteratedDeriv (2 * n) (φ ∘ f)` on `Icc a b`, which at `a`, `b` need not be `φ (iteratedDeriv
(2 * n) f)`, since `f` is only `ContDiffOn` on `Icc a b`. **Restatement of the one `Proof: hard`
theorem:** it is now `Theory.Quad.gaussLegendre_composite_error_le_within`, the same statement at a
real Banach space `E` with the hypothesis
`hM : ∀ x ∈ Set.Icc a b, ‖iteratedDerivWithin (2 * n) f (Set.Icc a b) x‖ ≤ M`. That is no weaker
than the old one: the global hypothesis implies it by `seminorm_iteratedDerivWithin_le`. It is
still the area's only `sorry`, tagged `Proof: hard`. Derived from it in `Theory/Gauss.lean`:
`gaussLegendre_composite_error_le_seminorm` (a continuous seminorm `p` with
`p (iteratedDeriv (2 * n) f) ≤ M`; scalar instance applied to `φ ∘ f` with `φ` from
`exists_dual_le_seminorm`; `a = b` is trivial). Also derived: the old `‖·‖` statement
`gaussLegendre_composite_error_le` (via `normSeminorm`, unchanged), and
`gaussLegendre_perturb_composite_seminorm` (`p ≤ K ‖·‖` by
`Seminorm.bound_of_continuous_normedSpace`). The Spec proof builds the seminorm with `Seminorm.of`,
as for the trapezoid. In `ValuesGeneral.lean` the theorem applies with the s3 laws at `ℝ^[J]` (the
old `‖·‖` form is derived), `ℝ^[I] × ℝ^[J]`, `ℝ^[I, J]` and `ℂ^[I]`; its dependencies are the standard
three plus `sorryAx`.

**State after Phase 3.**
- *Statement forms.* The recipe above: `{Y}` with `[AddCommGroup Y] [Module ℝ Y]` (rule formulas),
  `[AddCommGroup Y] [Module ℝ Y] [RNorm Y ℝ]` (adaptive integration) or `[NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y] [RNorm Y ℝ]` (the composite error bounds), statements in
  `RNorm.rnorm`. The `rnorm` laws are hypotheses: `hneg` (`integrate_converged`), and `hadd`, `hsmul`,
  `hcont` (the trapezoid and Gauss–Legendre bounds). The Mathlib-only seminorm lemmas are in
  `Theory/Seminorm.lean` (`exists_dual_le_seminorm`, `seminorm_iteratedDerivWithin_le`), with
  `trapezoid_composite_error_le_seminorm`, `gaussLegendre_composite_error_le_seminorm` and
  `gaussLegendre_perturb_composite_seminorm` in the Theory files.
- *Restated public theorems* (one-line delegations): `Rule.apply_eq`, `Rule.composite_eq`,
  `integral_univ_eq_transformed`, `integrate_converged`, `integrate_value_eq`, `integrateOn_univ` and
  `Rule.trapezoid_composite_error_le` depend only on `propext`, `Classical.choice` and `Quot.sound`;
  `Rule.gaussLegendre_composite_error_le` also depends on `sorryAx`, through the `Proof: hard`
  theorem below (as does `Theory.Quad.gaussLegendre_composite_error_le_seminorm`).
- *The `Proof: hard` Gauss theorem* is restated as `Theory.Quad.gaussLegendre_composite_error_le_within`
  (hypothesis on `iteratedDerivWithin (2 * n) f (Set.Icc a b)`; no weaker than the old one). It is
  still the quadrature area's only `sorry`.
- *`ℂ^[I]`.* No obstruction: `AddGroupOps` and `SMul ℝ` of the library are the `AddCommGroup` bridge
  and `Module ℝ` instances (checked by `rfl`), `rnorm` is the library's, and the laws come from
  `LawfulRNormOver.requiv_eq`; all quadrature theorems apply.
- *Interpolation and tridiagonal.* The Spec stays at `ℝ^[J]` (settled 5); tables stay `Y^[n]` with
  `HasDefaultFlatRepr Y`, so products and `Complex64^[I]` are not values there (N21/N22); a product
  value is two tables (`interpPair`). No Impl changed in Phase 3, so no benchmark was run.
- *Tests* (`SciLeanRebornTests/ValuesGeneral.lean`): the `example`s deriving the former `ℝ^[J]`
  statements and applying the theorems at the three types, with `#guard_msgs` checks of the dependencies of the theorems; `run`:
  `Rule.apply`, `Rule.composite`, `integrate`, `integrateOn` at `Float^[3] × Float^[2]`,
  `Float^[2, 3]`, `Complex64^[3]` against the flat runs and closed forms; `interp1D` (all methods and
  boundary conditions) and `solveTridiagonal(Cyclic)` at `(Float^[2, 3])^[7]` against six scalar
  tables (bit for bit); the call shapes at `Float`, `Float^[J]`, `Float^[I, J]` and `ℝ`, with the
  product and `Complex64^[J]` shapes commented out.
- *Skeleton.* The `Values` section is deleted; 21 `sorry` bodies remain (ODE 9, implicit 8,
  `newtonKrylov` 1, `jvp` 2, `minimize` 1).

## Phase 4: Explicit ODE on `X` [done]

`step`, `stepError`, `solve*`, `solveFixed*`, `solveUntil*`, dense output on general `X` with the
signatures of the skeleton's `ODE` section. Error norm per settled 3: `ErrorNorm`, `ErrorNorm.wrms`,
`ErrorNorm.normwise` and `ErrorNorm.Default` in the new public `ODE/ErrorNorm.lean`, the trailing
`errNorm` argument, `initialStep` on the same norm; `Config` unchanged and all existing numbers
unchanged at `R^[I]`. `CopyInto` (with its tensor and product instances) moves from the skeleton to
`SciLeanReborn/Basic.lean`; the in-place solvers take it, the pure ones do not.
`Impl/Vec.lean`'s `axpy` becomes the `Axpy` instance and `copyInto` the `CopyInto` instance (keep the
memory behaviour: `testHeatMemory` passes). Keep `ODE/Types.lean` under 400 lines. Spec: the
RK/Hermite theorems at generic `X`, error control for an arbitrary error norm, norm-carrying
statements in `rnorm` with `hsmul` (settled 1). Tests: heat equation at `ℝ^[n]` (unchanged numbers), a
product system (e.g. a split velocity/position oscillator), a complex Schrödinger toy model
(complex state, real time).

### Phase 4 baseline

Taken at commit `f488afb` (before any Phase 4 change), on the five ODE rows that run `ODE.solve`,
`ODE.solveFinalInPlace` and `ODE.solveFixedFinalInPlace`, copied to a temporary directory
(`ode.explicit`, `ode.explicit.vdp`, `ode.explicit.decay`, `ode.explicit.heat`, `pde.conservation`):
`lake build scileanbench`, then `lake exe scileanbench DIR` and `python3 SciLeanRebornTests/bench/run_scipy.py DIR`,
three runs each. Times in ms: the median over the three runs of the reported `median_s`, and the
smallest `min_s` of the three runs; `evals` and the error as reported (the error of the first run).
For `pde.conservation` the benchmark output is `abs_sum = h ∑|uᵢ|` at t1 and the error is
`|abs_sum - reference|` against the NumPy value 3.9999204023267754; SciPy's error is `0.0` because
the reference is the NumPy/SciPy value itself, and the two runners agree to 7.7e-13. All rows are
`status: ok`.

| problem | Lean median | Lean min | Lean evals | Lean error | SciPy median | SciPy min | SciPy evals | SciPy error |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `ode.explicit` | 3.62 | 2.84 | 2558 | 1.44e-7 | 29.05 | 20.57 | 2558 | 1.44e-7 |
| `ode.explicit.vdp` | 2.08 | 1.87 | 1436 | 8.46e-6 | 15.64 | 11.02 | 1436 | 8.46e-6 |
| `ode.explicit.decay` | 0.290 | 0.207 | 212 | 1.16e-9 | 1.877 | 1.472 | 212 | 1.16e-9 |
| `ode.explicit.heat` | 983.6 | 952.4 | 33776 | 4.00e-8 | 1142 | 914.4 | 33776 | 4.67e-8 |
| `pde.conservation` | 8613 | 7829 | 9552 | 7.68e-13 | 20938 | 19126 | 9552 | 0.0 |

Individual Lean medians of the three runs (ms): `ode.explicit` 3.60 / 3.62 / 3.86, `vdp` 2.08 / 2.01 /
2.17, `decay` 0.29 / 0.30 / 0.29, `heat` 1004 / 984 / 975, `pde.conservation` 8509 / 8613 / 8818. Later
steps must stay within this noise (a few percent on the long rows, ~10 % on the short ones) and keep
`evals` and the errors.

`testHeatMemory` (`lake exe scileantests`), per step, at this commit:

| case | buffers per step | small allocations per step | other |
| --- | --- | --- | --- |
| `fixed` | -0.000968 (zero) | 57 | -0.25 faults |
| `accepted` | 0.000968 (zero) | 158 | 0.25 faults |
| `rejected` | -0.000968 (zero) | 155 | -0.25 faults |
| storing control | 5.0 | 58 | 1291 faults |

(`faults per buffer` 258.25 at n = 131072.) Also printed: heat memory fixed n = 4000, 1000 steps +4 kB
and 10000 steps +4 kB; adaptive 464 steps +4 kB and 4812 steps +4 kB; storing control 1000 steps
+63596 kB (`xs, dxs` 62500 kB). Later steps must keep the buffers per step of `fixed`, `accepted` and
`rejected` at zero (up to the ±0.001 measurement offset) and the small allocations not above these.

### Phase 4 after

Same procedure and rows as the baseline, at commit `5d85281` (after s14), three runs each; the same
columns (ms; the baseline in brackets). All rows `status: ok`, `evals` and errors identical to the
baseline.

| problem | Lean median | Lean min | Lean evals | Lean error | SciPy median | SciPy min |
| --- | --- | --- | --- | --- | --- | --- |
| `ode.explicit` | 2.61 (3.62) | 2.31 (2.84) | 2558 | 1.44e-7 | 22.30 (29.05) | 20.00 (20.57) |
| `ode.explicit.vdp` | 1.46 (2.08) | 1.28 (1.87) | 1436 | 8.46e-6 | 11.74 (15.64) | 10.72 (11.02) |
| `ode.explicit.decay` | 0.220 (0.290) | 0.188 (0.207) | 212 | 1.16e-9 | 2.122 (1.877) | 1.515 (1.472) |
| `ode.explicit.heat` | 826.2 (983.6) | 775.1 (952.4) | 33776 | 4.00e-8 | 952.9 (1142) | 912.6 (914.4) |
| `pde.conservation` | 7956 (8613) | 7395 (7829) | 9552 | 7.68e-13 | 19520 (20938) | 18464 (19126) |

Individual Lean medians (ms): `ode.explicit` 3.27 / 2.60 / 2.61, `vdp` 1.81 / 1.46 / 1.41, `decay` 0.220 /
0.223 / 0.213, `heat` 826 / 782 / 828, `pde.conservation` 7543 / 7956 / 8444. No Lean row is slower than
the baseline beyond noise (the SciPy columns moved by the same order, so part of the difference is the
machine's load). SciPy's `evals` and errors are unchanged too.

`testHeatMemory` after Phase 4 (baseline in brackets): buffers per step `fixed` -0.000968 (zero),
`accepted` 0.000968 (zero), `rejected` -0.000968 (zero), storing control **7.999 (5.0)**; small
allocations per step `fixed` 57 (57), `accepted` 157 (158), `rejected` 154 (155), storing 49 (58);
faults per step of the storing control 2066 (1291). Fixed n = 4000: 1000 and 10000 steps +4 kB; adaptive
464 and 4812 steps +4 kB; storing control 1000 steps +63564 kB (63596 kB). The in-place kinds still
allocate no state-sized buffer per step; the storing control grows by the 3 buffers of settled 8 (see the
by-value copy cost below).

### Phase 4 notes

- **`CopyInto` and `LawfulCopyInto` (s2).** `CopyInto` (`copyInto : X → X → X`, `GAP(N20)`), its
  tensor instance (`TensorType.copySlice`, identity layouts, any element storage) and its
  componentwise product instance are in `SciLeanReborn/Basic.lean`, with the law
  `class LawfulCopyInto (X) [CopyInto X] : Prop` (`copyInto_eq : copyInto x dst = x`, the lawful
  form N20 proposes, in the style of NumLean's `LawfulAxpy`), its product instance (one line) in the
  same file and its instance at `ℝ^[I]` (any `IndexType I`, so `ℝ^[I, J]` too) in
  `ODE/Internal/Spec/Vec.lean`. The law is a separate class so that generic Impl code takes only
  `[CopyInto X]` and only the Spec proofs take `[LawfulCopyInto X]`. The ODE kernels call
  `Axpy.axpy` and `CopyInto.copyInto`; `Impl/Vec.lean` is deleted. `Spec.ODE.axpy_eq` stays as
  `Axpy.axpy a x y = y + a • x` at `ℝ^[I]` (from `LawfulAxpy.axpy_eq`, which has `a • x + y`), and
  `Spec.ODE.copyInto_eq` is `LawfulCopyInto.copyInto_eq`.
- **`ErrorNorm` (s3).** `ODE/ErrorNorm.lean` holds `ErrorNorm`, `ErrorNorm.Default`, `ErrorNorm.wrms`
  (one line, delegating to the generic Impl loop `Impl.ODE.wrmsNorm rtol atol x xNew e` in
  `Impl/Error.lean`, which reads `HasFlatRepr.getComp`) and `ErrorNorm.normwise`, with the two
  `Default` instances; it imports `Impl/Error.lean`, so the adaptive Impl (s4 on) imports it, not the
  other way round. `Impl.ODE.errorNorm cfg x x' e` is replaced by `wrmsNorm cfg.rtol cfg.atol x x' e`
  in `Control`, `Adaptive` and the Spec. The public `errorNorm` is generic in `X` with the trailing
  `errNorm`, whose default is spelled `SciLeanReborn.ODE.ErrorNorm.Default.norm`, so that a caller
  need not open `SciLeanReborn.ODE`. At `R^[I]` the flat length is `nI * 1` (`GAP(N25)`), so
  `wrmsNorm` divides by `(nI * 1 : R)`, equal to `nI`: all numbers are unchanged (`testErrorNorm`
  literal `0.9016402019834`, the SciPy step counts, `dopri5 steps 56 (RK45 56)` and so on).
  `Spec.ODE.errorNorm_eq` (`rfl`) relates the public `errorNorm` at `ℝ^[I]` to `wrmsNorm`;
  `wrmsNorm_nonneg` and `errorNorm_nonneg` follow. `normwise` is checked at `Float^[3]` against the
  L2 value `0.999563754612624` of `reference/ode_error_norm.py` (`UNIT`). The `Default` checks are
  in `SciLeanRebornTests/ODEGeneral.lean`.
- **Heat row after s3** (`ode.explicit.heat`, `lake exe scileanbench` on a copy of the problem file,
  three runs): Lean median 989 / 794 / 774 ms against the baseline 984 ms (the first run is on a
  busy machine; evals `33776` and error `4.00e-8` unchanged); `ode.explicit` 3.53 / 2.79 / 2.92 ms
  against 3.62. `getComp` is no slower than `reindex` and `get`, so the loop reads the flat storage
  through `getComp` and no change was needed.
- **The adaptive solvers take `errNorm` (s4).** `Impl.ODE.initialStep`, `adaptiveLoop`, `adaptiveRun`,
  `adaptiveSolve`, `solveWith`, `solveFinalInPlaceWith`, `solve`, `solveFinalInPlace`, `solveUntil`
  and `solveUntilFinalInPlace` take an `errNorm : ErrorNorm R (R^[I])` (right after `cfg` in the
  internal ones, last in `solve`, `solveFinalInPlace`, `solveUntil`, `solveUntilFinalInPlace`), and
  test with `errNorm.eval cfg.rtol cfg.atol x xNew e`; `Impl.ODE.errorNorm` is gone. The public
  `solve`, `solveFinal`, `solveFinalInPlace`, `solveUntil`, `solveUntilFinal` and
  `solveUntilFinalInPlace` stay at `R^[I]` with the trailing defaulted `errNorm`. `initialStep`
  computes `d0`, `d1`, `d2` with it, and its zero test `req d1 0 && req d2 0` is now
  `rle (rmax d1 d2) 0`, the `max d1 d2 ≤ machinePrec` of the `GAP(N18)` comment, the same for
  nonnegative values; `initialStep_pos` therefore holds for every error norm, with no hypothesis on
  its sign. The public statements `solve_accepted` (with `errorNorm cfg … errNorm ≤ 1`),
  `solve_success_end`, `solve_ts_strictMono`, `solve_sizes`, `solve_eval_node`, `solve_error_le`,
  `solve_eval_error_le`, `solveFinal_eq`, `solveUntilFinal_eq`, `solveFinalInPlace_eq` and
  `solveUntilFinalInPlace_eq` take `errNorm`; `solve_tendsto` is unchanged (default norm, `sorry`).
  `testNormwise` reproduces the `l2` column of the Q3 table through `ErrorNorm.normwise`
  (accepted/rejected/`evals` 400/25/2552, 51/13/386, 388/20/2450, 47/17/386, 148/45/1160 and the
  three initial steps `0.005534465915429862`, `0.07944076516659533`, `0.005502393892376133`); no
  mismatch. All other ODE numbers are unchanged. Heat row after s4 (three runs): Lean median
  929 / 907 / 887 ms against 984 ms, `ode.explicit` 3.48 / 2.86 / 3.40 ms against 3.62 ms,
  `ode.explicit.vdp` 1.84 / 1.61 / 1.95 ms against 2.08 ms; `evals` and errors unchanged.
  `testHeatMemory`: buffers per step still zero; the small allocations per step are one more than
  before s4 (`129` accepted, `126` rejected, from the indirect call of `errNorm.eval`), still below
  the baseline.
- **The kernels on a general `X`, the pure entry points and the cost of settled 8 (s5).**
  `stageArg`, `stagesLoop`, `stages`, `combine`, `addCombination`, `stepWith`, `step`,
  `stepErrorEmbedded`, `stepErrorDoubling`, `stepError`, `fixedLoop`, `solveFixedFinalInPlace`,
  `firstStageIsDerivative`, `fixedStore`, `solveFixed`, `hermite`, `findStep` and `Result.eval` are
  generic in `{X} [AddGroupOps X] [SMul R X] [Axpy R X]`; `[CopyInto X]` only on `stageArg`,
  `stagesLoop`, `stages`, `combine`, `stepWith`, `stepErrorEmbedded`, `fixedLoop` and
  `solveFixedFinalInPlace`. The pure `step`, `stepError` and `solveFixed` run the same kernels with
  `Impl.ODE.copyByValue : CopyInto X := ⟨fun x _ => x⟩` (`@[instance_reducible]`, lawful by `rfl`:
  `Spec.ODE.copyByValue_lawful`), so they need no `CopyInto` and compute bitwise today's values. The
  public `step`, `stepError`, `solveFixed`, `Result.eval`, `solveFixedFinalInPlace` and
  `solveFixedFinal` have the skeleton signatures; the adaptive Impl and solvers stay at `R^[I]`
  (tensor `CopyInto`). The Spec stays at `ℝ^[I]`; the kernel lemmas (`stageArg_eq`, `combine_eq`,
  `stagesLoop_eq`, `stages_eq`, `stageArg_eq_theory`, `stepWith_eq_rkStep`, `stepErrorEmbedded_eq`,
  `fixedLoop_step_eq`, `fixedLoop_fst_eq`, `fixedLoop_fixedStore`) take any
  `[CopyInto (ℝ^[I])] [LawfulCopyInto (ℝ^[I])]`, so they cover the tensor instance and
  `copyByValue`; `solveFixedFinal_eq` compares the two loops through the iterates of `step`. Public
  statements are unchanged. The skeleton has 16 `sorry` bodies (ODE 4, implicit 8, `newtonKrylov` 1,
  `jvp` 2, `minimize` 1); the call shapes of the six moved functions compile in
  `SciLeanRebornTests/ODEGeneral.lean` at `Float^[n]`, the product, `Float^[I, J]`,
  `Complex64^[I]` and `ℝ^[I]`.
  *Cost of settled 8, for the owner.* A pure solver has no `CopyInto`, so the copy shares `x` and the
  next in-place write copies it. In RK4 (`testHeatMemory`, the storing control `ODE.solveFixed
  heatOut`, per step): before s5 `1291.25` faults, `5.00` buffers (4 right-hand side results and the
  state copy); after s5 `2066` faults, `8.00` buffers (those 5 and 3 stage arguments: stages 2, 3
  and 4 each start from the shared `x`, stage 1 is `x` itself). The control's expected count is now
  `8`, explained in the `testHeatMemory` docstring. The in-place solvers (`fixed`, `accepted`,
  `rejected`) still show `0` buffers per step. The pure solvers `step`, `stepError` and
  `solveFixed` therefore allocate `s - 1` more state-sized buffers per step than with a
  `CopyInto`; option (b) of the Phase 1 item (a `CopyInto` for every ODE solver) would remove them,
  at the price of one more binder everywhere. Small allocations per step (printed): `fixed`
  `57`, `accepted` `157`, `rejected` `154`, storing `49`, against `51`, `129`, `126`, `52` after s4
  and the Phase 4 baseline `57`, `158`, `155`, `58`: the generic kernels pass the instances
  as arguments again and return to the baseline count. Timings (three runs each, ms; baseline):
  `ode.explicit.heat` 862 / 774 / 1038 (984), `ode.explicit` 2.81 / 2.95 / 3.59 (3.62),
  `ode.explicit.vdp` 1.58 / 1.57 / 2.00 (2.08), `pde.conservation` (`solveFixedFinalInPlace`)
  8031 / 8016 / 7663 (8613); `evals` and errors unchanged.
- **The adaptive and event solvers on a general `X` (s6).** `initialStep`, `embeddedEstimate`,
  `attemptEmbedded`, `attemptDoubling`, `evalFirst`, `swapFirstLast`, `adaptiveLoop`, `adaptiveRun`,
  `adaptiveSolve`, `solveFinalInPlaceWith`, `solveWith`, `solveFinalInPlace`, `solve`, `eventCheck`,
  `solveUntil` and `solveUntilFinalInPlace` are generic in `{X} [AddGroupOps X] [SMul R X]
  [Axpy R X]` with `errNorm : ErrorNorm R X`; `[CopyInto X]` is on `initialStep`, the attempt
  kernels, `adaptiveRun`, `adaptiveSolve`, `solveWith`, `solveFinalInPlaceWith`,
  `solveFinalInPlace` and `solveUntilFinalInPlace`. The pure `solve` and `solveUntil` run the loop
  with `copyByValue`. The public `solve`, `solveUntil`, `solveFinalInPlace`, `solveUntilFinalInPlace`,
  `solveFinal` and `solveUntilFinal` have the skeleton signatures and docstrings (general `X`,
  trailing `errNorm`, `[CopyInto X]` on the in-place and the final-state ones). The module
  docstrings of `ODE/Types.lean`, `ODE/Basic.lean` and the `ODE.lean` umbrella no longer say the state
  is `R^[I]` (the implicit items are left to Phase 5). The Spec stays at `ℝ^[I]` and uses the tensor
  `CopyInto`: the by-value `solve`/`solveUntil` are reduced to it by one lemma,
  `Spec.ODE.copyByValue_eq_tensor` (two lawful `CopyInto` instances are equal, `copyInto_ext`; deleted
  in s12), so
  `solve_of_ne/eq`, `solveUntil_of_ne/eq` (now stated at `ℝ`) and with them `solveFinal_eq` and
  `solveUntilFinal_eq` need no generic-instance version of the loop lemmas. Public statements are
  unchanged. The skeleton's `ODE` section is deleted (12 `sorry` bodies: implicit 8, `newtonKrylov`
  1, `jvp` 2, `minimize` 1); its call shapes, with the `CopyInto` instance checks, are in
  `SciLeanRebornTests/ODEGeneral.lean`. All ODE numbers are unchanged and `testHeatMemory` passes
  (storing control `8` buffers per step, in-place kinds `0`; small allocations per step `57`, `157`,
  `154`, `49`). Timings of the four `ode.explicit*` rows, three runs (ms; baseline): `ode.explicit`
  3.26 / 2.58 / 3.25 (3.62), `ode.explicit.vdp` 1.43 / 1.44 / 1.78 (2.08), `ode.explicit.decay`
  0.264 / 0.220 / 0.265 (0.290), `ode.explicit.heat` 946 / 859 / 991 (984); `evals` and errors
  unchanged, so the storing `solve` rows pay nothing measurable for the copies by value.
- **Spec at a general `X`: the recipe (s9).** The one-step and fixed-step statements are stated at
  `R := ℝ` and `{X : Type}` with
  `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]`, plus `[Inhabited X]` where
  `xs[n]!` is read (`solveFixed_eq_iterate`) and `[CopyInto X] [LawfulCopyInto X]` for the in-place
  and final-state solvers (`solveFixedFinal_eq`; `solveFixedFinalInPlace_eq` is at a general `R` and
  `X` with `[CopyInto X]` only). NumLean's priority-50 `AddCommGroup` bridge gives the library's
  `AddGroupOps X` and `Module ℝ X` its `SMul ℝ X`. The kernel lemmas (`Spec/Step.lean`,
  `Spec/Fixed.lean` but `solveFixed_error_le`, `Spec/Dense.lean` `hermite_eq`, `eval_eq_findStep`,
  `eval_eq_hermite`, `eval_node`) use `Spec.ODE.axpy_eq_add_smul` (`Axpy.axpy a x y = y + a • x`,
  from `LawfulAxpy.axpy_eq`) in place of the `ℝ^[I]`-only `axpy_eq`, and `LawfulCopyInto.copyInto_eq`.
  `Theory.ODE.hermite`, `hermite_left`, `hermite_right` and `hermite_sub_hermite` are over
  `[AddCommGroup E] [Module ℝ E]` (the rest of `Theory/Hermite.lean` stays normed); `Theory.ODE.rkStep`
  was already algebraic. The adaptive statements, `solveFixed_error_le` and the dense-output error
  bound stay at `ℝ^[I]` (they measure a norm; the `rnorm` step is next). Findings: the library's
  instances at `ℝ^[I]`, `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]` meet the general statements by plain
  unification (the 33 `example`s of `ODEGeneral.lean` restate each statement at those types and prove
  it from the general one, with no `with_reducible` workaround and no new `abbrev` like `axpyInst`);
  `Spec/Attempt.lean`, `Spec/Adaptive.lean` and the FinDiff `SSP.lean`/`Harten.lean` needed no
  change. At `ℂ^[I]` there is no `Axpy ℝ (ℂ^[I])`, so the statements do not apply. The eleven
  statements depend only on `propext`, `Classical.choice`, `Quot.sound` (`#guard_msgs`).
- **Spec at a general `X`: the attempt kernels and the step size control (s10, Internal only).**
  `Spec/Attempt.lean` (`thStages`, `thStep`, `thStages_zero`, `thStages_last`, `embeddedEstimate_eq`,
  `attemptEmbedded_eq`, `attemptEmbedded_fsal`, `stepErrorEmbedded_eq`, `attemptEmbedded_contract`,
  `swapFirst_eq`, `attemptDoubling_eq`, `attemptDoubling_fsal`, `attemptDoubling_contract`) is at the
  recipe's `{X} [AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]` with the kernels'
  `[CopyInto X] [LawfulCopyInto X]`. `Spec/Control.lean`: `initialStep_pos` is at a general `Y`
  (`[AddCommGroup Y] [Module ℝ Y] [Axpy ℝ Y] [CopyInto Y]`, no law, any `errNorm`); `wrmsNorm_nonneg`,
  `errorNorm_eq` and `errorNorm_nonneg` are at any `X` with `[HasFlatRepr X (Array ℝ) n]`; the scalar
  lemmas (`capStep_pos`, `capStep_initStep_pos`, `stepFactor_ge`, `stepFactor_pos`, `stepDir_*`) have
  no state. `Spec/Adaptive.lean`, `Spec/Event.lean` and `Spec/Dense.lean` instantiate them at `ℝ^[I]`
  unchanged, and no public file changed.
- **Spec at a general `X`: the adaptive loop's structural theorems and the events (s11).**
  `Spec/Adaptive.lean` up to the induction principles (`adaptiveLoop_record/inv/success`, the
  `adaptiveRun_*` and `adaptiveSolve_*` lifts, `StoreSizes`, the `solveWith`/`solveFinalInPlaceWith`/
  `solve`/`solveFinalInPlace` wrappers, `solveFinal_eq`, `solve_sizes`, `solve_success_end(_of_req)`,
  `LoopPreserves(Until)`, `adaptiveLoop_induct(_until)`, `adaptiveRun_induct(_until)`) and
  `Spec/Event.lean` are stated at a general `R` and `{X} [AddGroupOps X] [SMul R X] [Axpy R X]` with an
  arbitrary `errNorm : ErrorNorm R X`: no law is used, so no Mathlib structure is needed. The lemmas
  on the loops that copy take `[ci : CopyInto X]` (named, so that the pure `solve`, whose copies are
  `Impl.ODE.copyByValue`, applies them with `(ci := copyByValue)`). The pure and the in-place solvers
  are compared (`solveFinal_eq`, `solveUntilFinal_eq`) through `copyInto_ext`: two lawful `CopyInto`
  instances are equal, so `copyByValue = ci` and the loop lemmas apply unchanged; this replaces the
  tensor-only `copyByValue_eq_tensor` (deleted in s12 with `solve_of_ne_tensor`, which only the
  chain lemmas used). The chain part (`AcceptedChain` and what follows) was left at `ℝ^[I]` here and
  is generalized in s12. Public: `solve_sizes`,
  `solve_success_end`, `solveFinal_eq`, `solveUntilFinal_eq` (`[CopyInto X] [LawfulCopyInto X]`),
  `solveFinalInPlace_eq` and `solveUntilFinalInPlace_eq` are at a general `X` with `errNorm`, in the
  library's mixins `[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]` rather than the `AddCommGroup`/`Module`
  of the recipe (the statements use no law, so the mixin form is the more general one, and a call at
  the product or at `ℝ^[I, J]` supplies the library's own instances), as one-line delegations;
  `ODE/Spec.lean` is under 400 lines. `ODEGeneral.lean` restates them at `ℝ^[I]`, `ℝ^[I] × ℝ^[J]` and
  `ℝ^[I, J]` and checks that they depend only on `propext`, `Classical.choice`, `Quot.sound`.
- **Spec at a general `X`: the accepted steps and times and the dense output at the nodes (s12).**
  The chain part of `Spec/Adaptive.lean` is at `R := ℝ` and a general `X`, for an arbitrary
  `errNorm : ErrorNorm ℝ X` (the acceptance test is `errNorm.eval cfg.rtol cfg.atol … ≤ 1`). The file
  has three sections. `Structural` (general `R`, `[AddGroupOps X] [SMul R X] [Axpy R X]`) also holds
  `evalFirst_zero`, `swapFirstLast_zero` and `fsalReady_of_isFsal`. `Chain` has
  `[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X] [Inhabited X]` and holds the definitions `AcceptedChain`,
  `StoreChain`, `AttemptContract`, `StoreDxs` and `TimeChain`, with `acceptedChain_single`,
  `AcceptedChain.push`, `loopPreserves_storeChain`, `loopPreserves_storeDxs`,
  `adaptiveRun_storeChain`, `adaptiveRun_storeDxs`, `time_step` and `loopPreservesUntil_time`; they
  use no law, so the definitions keep the library's mixins as binders. `ChainLaws` has
  `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inhabited X]` (the structure of the
  attempt contracts of s10) and holds `adaptiveSolve_storeChain`, `adaptiveSolve_storeDxs`
  (`[CopyInto X] [LawfulCopyInto X]`), `solve_accepted`, `solve_dxs`, `adaptiveRun_timeChain`,
  `adaptiveSolve_timeChain` and `solve_ts_strictMono`; the time ones use `initialStep_pos` and no
  law, so they `omit [LawfulAxpy ℝ X] [Inhabited X]`. The pure `solve` is related to the loops with
  `(ci := copyByValue)` and `copyByValue_lawful`, so `solve_of_ne_tensor` and
  `copyByValue_eq_tensor` are deleted. `Spec/Dense.lean`'s `solve_eval_node` is at the same general
  `X`. `solve_error_le_of_lipschitz` and `solve_eval_error_le` keep their `ℝ^[I]` binders and
  instantiate the generic lemmas (the `rnorm` steps generalize them). Public: `solve_accepted`
  (`[Inhabited X]`, with `errorNorm cfg … errNorm ≤ 1`), `solve_ts_strictMono` (no `LawfulAxpy`) and
  `solve_eval_node` (`[Inhabited X]`) are at a general `X` with the recipe's
  `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X]` and delegate in one line; `solve_tendsto`
  is unchanged but for its docstring, which says that convergence fails for an arbitrary error norm
  (one that is identically `0` accepts every step). `ODE/Spec.lean` is 339 lines. `ODEGeneral.lean`
  restates the three at `ℝ^[I]` (the former forms, with the default `wrms`), `ℝ^[I] × ℝ^[J]` and
  `ℝ^[I, J]`, applies `solve_accepted` at `ℝ^[I]` with the error norm that is identically `0`, and
  checks their axioms (only `propext`, `Classical.choice`, `Quot.sound`).
- **The global error bounds in `rnorm` (s13).** `Theory/Lipschitz.lean` (`rkStages_lipschitz`,
  `rkIncrement_lipschitz`, `rkStep_lipschitz`, with the new `seminorm_sum_le`) and
  `Theory/Gronwall.lean` (`iterate_error_le`, `chain_error_le`, `chain_error_le_times`) are over
  `[AddCommGroup E] [Module ℝ E]` with an explicit `p : Seminorm ℝ E` and the Lipschitz hypothesis
  `∀ t u v, p (f t u - f t v) ≤ L * p (u - v)`; they replace the `‖·‖` forms under the same names
  (nothing else used those), so the Theory is still Mathlib only. `Spec/Fixed.lean` has
  `solveFixed_error_le_seminorm` (general `X` with `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X]
  [LawfulAxpy ℝ X]`, no `Inhabited`) and `solveFixed_error_le` in `RNorm.rnorm` at
  `{X} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ]` with
  `hadd` and `hsmul` as hypotheses (`Seminorm.of`, as `Rule.trapezoid_composite_error_le`).
  `Spec/Adaptive.lean` has `solve_error_le_of_lipschitz_seminorm` and `solve_error_le_seminorm` (in
  `ChainLaws`, without `Inhabited`: the proof takes `⟨0⟩`) and `solve_error_le_of_lipschitz` and
  `solve_error_le` in `rnorm`. The public `solveFixed_error_le` and `solve_error_le` (any
  `errNorm`) are restated the same way, with the Lipschitz bound `∀ t u v, rnorm (f t u - f t v) ≤
  L * rnorm (u - v)` and `hloc` in `rnorm`, as one-line delegations (`ODE/Spec.lean` is 356 lines);
  `hy` stays a hypothesis of both (it is unused, as before). `solve_eval_error_le` and
  `solve_tendsto` stay at `ℝ^[I]`. `ODEGeneral.lean` derives the former `‖·‖`/`LipschitzWith`
  statements at `ℝ^[I]` through `rnorm_eq_norm_tensor` and `LipschitzWith.norm_sub_le`, applies the
  bounds at `ℝ^[I] × ℝ^[J]` (the laws `rnorm_add_prod`, `rnorm_smul_prod` of `ValuesGeneral.lean`,
  for the L2 `instRNormProd`) and at `ℝ^[I, J]`, and checks the axioms (standard three only).
- **The dense-output bound in `rnorm` (s14).** `Theory/Hermite.lean`: `norm_hermite_sub_hermite_le`
  is over `[AddCommGroup E] [Module ℝ E]` with an explicit `p : Seminorm ℝ E` (it moved to the
  algebraic section); `norm_sub_hermite_le`, `norm_sub_hermite_le'` and `norm_hermite_error_le` take a
  continuous seminorm `p` (`hp : Continuous p`) with `p y⁗ ≤ M`, and use
  `Theory.Quad.exists_dual_le_seminorm` in place of `exists_dual_vector''` (the ODE Theory now
  imports the Mathlib-only `Quadrature/Internal/Theory/Seminorm.lean`). They replace the `‖·‖`
  forms under the same names (nothing else used those; the norm is `normSeminorm ℝ E`).
  `Spec/Dense.lean` has `solve_eval_error_le_seminorm` and `solve_eval_error_le` in `rnorm` at
  `{X} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inhabited X]
  [RNorm X ℝ]` with `hadd`, `hsmul`, `hcont` and any `errNorm` (`Seminorm.of`; its coercion is
  `rnorm` by definition, so `hcont` is passed as is). `[Inhabited X]` is needed for `r.xs[i]!`, as
  in `solve_eval_node`. The public `solve_eval_error_le` is restated the same way as a one-line
  delegation (`ODE/Spec.lean` is 365 lines); `solve_tendsto` is the only `ℝ^[I]` statement left
  there. `ODEGeneral.lean` derives the former `‖·‖`/`LipschitzWith` statement at `ℝ^[I]`, applies
  the bound at `ℝ^[I] × ℝ^[J]` (`rnorm_cont_prod`) and `ℝ^[I, J]` (`rnorm_cont_tensor`), and checks
  the axioms (standard three only).

**State after Phase 4.**
- *Public declarations.* `SciLeanReborn.CopyInto` (tensor and componentwise product instances) and
  `LawfulCopyInto` (`copyInto_eq : copyInto x dst = x`; the instance at `ℝ^[I]` is in
  `ODE/Internal/Spec/Vec.lean`) in `SciLeanReborn/Basic.lean`; `ODE/ErrorNorm.lean` with `ErrorNorm`,
  `ErrorNorm.Default`, `ErrorNorm.wrms` and `ErrorNorm.normwise`; the public `errorNorm` generic in `X`;
  the trailing defaulted `errNorm` on `solve`, `solveFinal`, `solveFinalInPlace`, `solveUntil`,
  `solveUntilFinal`, `solveUntilFinalInPlace` and the statements about them. `step`, `stepError`,
  `solveFixed`, `Result.eval` are generic in `{X} [AddGroupOps X] [SMul R X] [Axpy R X]` with no `CopyInto`;
  `solveFixedFinalInPlace`, `solveFixedFinal`, `solveFinalInPlace`, `solveUntilFinalInPlace` and the
  final-state ones take `[CopyInto X]`. `Config` and `ODE/Types.lean` (under 400 lines) are unchanged
  in substance; `Impl/Vec.lean` is deleted.
- *Internal choices.* (1) `Impl.ODE.copyByValue : CopyInto X := ⟨fun x _ => x⟩` (lawful by `rfl`) serves
  the pure solvers, which therefore need no `CopyInto`. **Cost, for the owner:** a pure solver shares
  `x` with its stage arguments, so the next in-place write copies: `s - 1` more state-sized buffers per
  step than with a `CopyInto` (the storing control of `testHeatMemory` goes from 5 to 8 buffers per RK4
  step, 1291 to 2066 faults; its expected count is now 8). The in-place solvers are unaffected (0
  buffers per step) and the storing `solve` rows of the benchmark pay nothing measurable. Option (b) of
  the Phase 1 item, a `CopyInto X` binder on every ODE solver, would remove the 3 buffers at the price
  of one more binder on the pure entry points; the decision is the owner's. (2) `wrmsNorm`
  (`Impl/Error.lean`) is the generic WRMS loop over `HasFlatRepr.getComp`, dividing by the flat length
  `(nI * 1 : R)` at `R^[I]` (N25), so all numbers are unchanged. (3) The `initialStep` zero test is
  `rle (rmax d1 d2) 0` instead of `req d1 0 && req d2 0` (the same for nonnegative norms), so
  `initialStep_pos` holds for every error norm.
- *Statement forms.* The Phase 4 recipe: `R := ℝ`, `{X}` with `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X]
  [LawfulAxpy ℝ X]` (plus `[Inhabited X]` where `xs[n]!` is read, `[CopyInto X] [LawfulCopyInto X]` for
  the final-state solvers); statements that use no law keep the library's mixins. The `rnorm` laws are
  hypotheses (`hadd`, `hsmul`, `hcont`) of `solveFixed_error_le`, `solve_error_le` and
  `solve_eval_error_le`, which are in `RNorm.rnorm` at `{X} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Axpy ℝ X] [LawfulAxpy ℝ X] [RNorm X ℝ]` over the Mathlib-only seminorm versions; the Theory
  (`Lipschitz`, `Gronwall`, `Hermite`) is over a seminorm `p`. Error control holds for an arbitrary
  `errNorm`. `solve_tendsto` stays at `ℝ^[I]` with the default norm (`sorry`): convergence fails for an
  arbitrary error norm.
- *Tests.* `SciLeanRebornTests/ODEGeneral.lean`: the `example`s restating every generic statement at
  `ℝ^[I]`, `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]` with `#guard_msgs` checks of the dependencies; run-time tests of the split
  oscillator at `Float^[3] × Float^[3]` (bit for bit against `Float^[6]`), a nested `Float^[2, 3]` matrix
  ODE, `testNormwise` (the L2 counts of the Q3 table), and the complex Schrödinger toy model at
  `Complex64^[16]` over `Float` with real time. Heat, `testHeatMemory` and all other numbers at `R^[I]`
  unchanged.
- *Skeleton.* The `ODE` section is deleted; 12 `sorry` bodies remain (implicit 8, `newtonKrylov` 1,
  `jvp` 2, `minimize` 1).

## Phase 5: Implicit ODE skeleton, Newton–Krylov, FD JVP on `X` [done]

`StageSolver R X σ`, `stepImplicit`, `stepBDF2`, `solveImplicit*` signatures on general `X`
(bodies stay `sorry`: they are the stiff plan's Phases 2+), with the `ErrorNorm` of Phase 4 serving
the error test, the Newton norm and the initial step. `StageSolver.krylov` on `X` (`K := R`, no
`RNorm`, `maxIter` explicit, `√⟪v, v⟫`), `StageSolver.dense` on `X` + `[HasFlatRepr X Rs n]` (N25:
the Jacobian is typed by the flat length). `ODE/Implicit.lean` is split (solvers and adapters,
`ODE/ImplicitAdapters.lean`) to stay under 400 lines. `newtonKrylov(InPlace)` on `X`
(`NewtonKrylov.Config.ofDim`, `innerMaxIter` default 100, `rnorm`/inner-norm agreement as a Spec
hypothesis; implemented here if its skeleton body is the only missing piece, else left to the stiff
plan). `FinDiff.Derivatives.jvp`/`jvpInPlace` rewritten with vector operations on `X` (`jvpInPlace`
with `CopyInto`) and proved (their Spec at generic `X`). Update the stiff plan note's "Skeleton:
settled details" for the new types.

### State after Phase 5

*Public declarations.*
- `FinDiff.Derivatives.jvp`, `jvpInPlace` on `X → Y` (`[AddGroupOps X] [SMul R X] [Axpy R X] [RNorm X R]`,
  `[AddGroupOps Y] [SMul R Y] [Axpy R Y]`; `jvpInPlace` adds `[CopyInto X] [CopyInto Y]`). Implemented and
  proved; `updateInto` is deleted.
- `ODE.StageSolver R X σ` (`ODE/Types.lean`), `ODE.stepImplicit`, `stepBDF2`, `solveImplicit`,
  `solveImplicitFixed`, `solveImplicitFinal(InPlace)`, `solveImplicitFixedFinal(InPlace)` (`ODE/Implicit.lean`)
  with the trailing `errNorm : ErrorNorm R X` (default `ErrorNorm.Default.norm`); `[CopyInto X]` only on the
  in-place and final-state ones. The error test, the Newton norm and the initial step are in `errNorm`.
- `ODE.StageSolver.dense` (`X` + `[HasFlatRepr X Rs n]`, Jacobian oracle `R → X → R^[n, n]`, N25: `n` is the
  flat length, `nI * 1` at `R^[I]`) and `StageSolver.krylov` (`[Inner R X] [CopyInto X]`, `maxIter` explicit,
  no `RNorm`, measures with `√⟪v, v⟫`) in the new public `ODE/ImplicitAdapters.lean` (in the `ODE` umbrella).
- `Roots.NewtonKrylov.Config.ofDim n` (`innerMaxIter := 10 * n`), `Roots.newtonKrylovInPlace` and
  `newtonKrylov` on `X` (`[AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R] [CopyInto X]`, inner
  GMRES with `K := R`). `innerMaxIter` keeps its default `100`; the limit is taken as given (`0` makes the
  inner solve fail with `innerSolveFailed`), the rule `0 ↦ 10 n` is gone.

*Internal choices.* The pure `jvp` has no `CopyInto` argument: it uses a local by-value `copyByValue` instance
(`FiniteDifferences` must not import `ODE`). The JVP accumulator starts from the first stencil term
(`wl • copyInto term acc`), then is scaled by `(1/h^derivative) • acc`; `v = 0` (and `k = 0`) returns `0`
without calling `f`; `jvpInPlace` then returns a freshly allocated `0`, not `dst`, which is at odds with its
"nothing is allocated but by `f`" docstring (to settle when the stiff plan implements
`newtonKrylovInPlace`). `ODE/Implicit.lean` (352 lines) was split to `ODE/ImplicitAdapters.lean` (81 lines);
`ODE/Types.lean` has 387 lines.

*Statement forms and law hypotheses.* JVP: generic `X`, `Y` (`AddCommGroup`, `Module ℝ`, `Axpy`, `LawfulAxpy`,
explicit `[RNorm X ℝ]`, `CopyInto`/`LawfulCopyInto`), with `hdef : ‖v‖ ≤ 0 → v = 0` and `hz : ‖0‖ = 0` as
hypotheses where used; proved, with the dependencies of each theorem checked in the tests. Implicit solvers (`ImplicitSpec.lean`):
`StageSolver.prepared`, `IsImplicitSolverStep`, `solveImplicit_accepted`, `_sizes`, `_success_end`,
`_ts_strictMono`, `solveImplicitFixed_grid`, `solveImplicitFinal_eq`, `solveImplicitFixedFinal_eq` at a generic
`X` with `[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]`, `[Inhabited X]` where `xs[i]!` is read, `[CopyInto X]
[LawfulCopyInto X]` for the `…Final_eq`, and an explicit `errNorm`; proofs `sorry` (stiff plan). The two
`…InPlace_eq` are proved (`rfl`) at a general `R`, `X`. The step residual bounds
`stepImplicit_backwardEuler_residual_le(_one)` stay at `ℝ^[I]` (they carry `‖·‖` and `M : ℝ^[I] ≃L[ℝ] ℝ^[I]`);
a general form in `rnorm` is left to the stiff plan. `stepImplicit_theta_linear` takes a flat Jacobian
`Af : ℝ^[nI * 1, nI * 1]` related to `Amat` through `ofVector ∘ HasFlatRepr.toVector` (the test checks the
hypotheses are satisfiable at `ℝ^[Fin 2]`). Newton–Krylov Spec (`NewtonKrylovSpec.lean`): the result
statements at a generic `X` in `RNorm.rnorm` (`residual_le` gets `hnn : ∀ v, 0 ≤ rnorm v`); `first_step` and
`local_convergence` follow the Krylov recipe (`AdjointSpace`, `norm₂`) with the **`rnorm`/inner-norm agreement
`hnorm : ∀ v, rnorm v = norm₂ ℝ v` as a hypothesis** and `finrank ℝ X ≤ cfg.innerMaxIter`; proofs `sorry`
(`local_convergence` is `Proof: hard`), except `newtonKrylovInPlace_eq` (`rfl`), whose dependency check still shows
`sorryAx` because the statement mentions `newtonKrylovInPlace`.

*`newtonKrylov` stays a `sorry` body, left to the stiff plan's Phase 2.* There is no Impl for it, its Spec is
unproved and the Eisenstat–Walker and line-search formulas of its docstring are from memory and unchecked
against the papers, so implementing it here would not have been "the only missing piece".

*Tests.* `SciLeanRebornTests/FiniteDifferences.lean` (`testJvpGeneral`: product against the flat state, bitwise
with an explicit step and within `1e-12` with the automatic one; nested `Float^[2, 3]`; a holomorphic map on
`Complex64^[4]`; `jvpInPlace` bitwise `jvp` with reused buffers; the zero direction without evaluation; the
theorem instances at the product and `ℝ^[I, J]`, with checks of what they depend on), `RootFinding.lean`
(call shapes of `newtonKrylov(InPlace)` and `Config.ofDim`, the Spec instances at `ℝ^[I]` and the product) and
`ODEGeneral.lean` (`section Implicit`: call shapes at `Float^[3]`, `Float^[n]`, the product, `Float^[I, J]`,
`Complex64^[I]`, and the generic solver statements at `ℝ^[I]`, the product and `ℝ^[I, J]`).

*Skeleton.* `Skeleton.lean` has only the `Optim` section: **1 `sorry` body** (`minimize`). The library has 9
`sorry` bodies of the stiff plan (6 in `ODE/Implicit.lean`, 2 in `ODE/ImplicitAdapters.lean`, 1 in
`RootFinding/NewtonKrylov.lean`), unchanged from the skeleton. The stiff plan's "Skeleton: settled details"
is updated for the new types.

## Phase 6: Optimization on `X` [done]

Gradient descent and L-BFGS on general `X` (L-BFGS history as `S Y : Array X` ring, `ρ : Array R`),
line searches already VS. `Method` is split (settled 8): `gradientDescent ls | lbfgs memory ls`, and
`.bfgs` becomes `minimizeBFGS q x0 ls cfg` at `R^[I]`; the `.bfgs` call sites (`Optimization` tests,
`Examples`) change. Newton and Nelder–Mead stay `R^[I]`. Spec theorems at generic `X` over
`AdjointSpace`/`norm₂` (settled 1), `rnorm`/inner-norm agreement as a hypothesis. Tests at `ℝ^[n]`
(same iterates as before within rounding) and a product. Phase 6 deletes `Skeleton.lean` (and its
import in `SciLeanRebornTests.lean`) once no section is left; `Probe.lean` stays as the record of the
Q1 results.

### Phase 6 baseline

Taken at commit `08e38ff` (before any Phase 6 change to `SciLeanReborn/`) on the four descent rows
`optim.gd`, `optim.bfgs`, `optim.lbfgs`, `optim.newton` and a new row `optim.lbfgs.large`, copied to a
temporary directory: `lake build scileanbench`, then `lake exe scileanbench DIR` and
`python3 SciLeanRebornTests/bench/run_scipy.py DIR`, three runs each. Times in ms: the median over the
three runs of the reported `median_s`, and the smallest `min_s` of the three runs; `evals` and the
error as reported (the error of the first run). All rows are `status: ok`; SciPy has no gradient
descent row (`unsupported`).

`optim.lbfgs.large` (`SciLeanRebornTests/bench/problems/optim.lbfgs.large.json`, runner
`timeLbfgsChain` in `Bench.lean`, `optim_lbfgs_large` in `run_scipy.py`): the chained Rosenbrock
`Σ_{i<n-1} 100 (x_{i+1} - x_i²)² + (1 - x_i)²` at `Float^[n]` with a runtime `n = 200`, value and
gradient in one `for_all_fast` pass, from `x0 = (-1.2, 1, -1.2, 1, …)`, `.lbfgs 10 .strongWolfe`,
`gtol = 1e-6`, `maxIter = 5000`; SciPy `L-BFGS-B` with `rosen`, `rosen_der`, `maxcor = 10`. The
error is the max-norm distance of `x` to `(1, …, 1)`. `n = 1000`, as suggested, does not fit: the
number of iterations grows like `5 n` (SciPy: 4943 iterations at `n = 1000`, 1011 at `n = 200`), a
run would take seconds, and with `maxIter = 1000` both libraries stop at a non-converged point
(`f ≈ 787`, error ≈ 1). At `n = 200` both converge.

| problem | Lean median | Lean min | Lean evals | Lean error | SciPy median | SciPy min | SciPy evals | SciPy error |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `optim.gd` | 0.0137 | 0.0125 | 15 | 0 | unsupported | | | |
| `optim.bfgs` | 0.178 | 0.164 | 51 | 2.43e-11 | 6.79 | 5.94 | 41 | 1.11e-12 |
| `optim.lbfgs` | 0.137 | 0.127 | 51 | 1.31e-10 | 7.55 | 3.54 | 46 | 2.82e-11 |
| `optim.newton` | 0.0544 | 0.0498 | 29 | 1.21e-10 | 29.8 | 22.6 | 107 | 7.27e-10 |
| `optim.lbfgs.large` | 53.2 | 48.8 | 1189 | 1.66e-9 | 246.5 | 123.7 | 1201 | 1.98e-8 |

Individual Lean medians of the three runs (ms): `optim.gd` 0.0137 / 0.0129 / 0.0137, `optim.bfgs`
0.167 / 0.178 / 0.178, `optim.lbfgs` 0.138 / 0.129 / 0.137, `optim.newton` 0.0581 / 0.0544 / 0.0508,
`optim.lbfgs.large` 53.6 / 53.2 / 50.4. (SciPy medians for noise: `optim.lbfgs` 7.55 / 3.74 / 7.71,
`optim.lbfgs.large` 246.5 / 133.1 / 249.2: the SciPy `L-BFGS-B` timings are bimodal on this machine.)
Later steps must stay within this noise (~10 % on the tiny 2-dimensional rows, ~5 % on
`optim.lbfgs.large`) and keep `evals` and the errors; the iterates themselves are recorded in the
asserted literals of `SciLeanRebornTests/Optimization.lean` (s1).

### Phase 6 after

Same procedure as the baseline (`lake exe scileanbench DIR` on a copy of the five problems, three
runs, Lean only; SciPy is unchanged), at the end of Phase 6. The first three runs happened to be on
a busy machine (medians up to 2–3 times higher, e.g. `optim.lbfgs.large` 82 / 37 / 24 ms); the table
is from three further runs on a quiet machine. Median over the three runs of `median_s`, smallest
`min_s`, in ms; `evals`, error and `status: ok` are identical to the baseline in every run.

| problem | baseline median | after median | after min | evals | error | individual medians after |
| --- | --- | --- | --- | --- | --- | --- |
| `optim.gd` | 0.0137 | 0.0107 | 0.0083 | 15 | 0 | 0.0089 / 0.0120 / 0.0107 |
| `optim.bfgs` | 0.178 | 0.136 | 0.120 | 51 | 2.43e-11 | 0.136 / 0.164 / 0.128 |
| `optim.lbfgs` | 0.137 | 0.192 | 0.162 | 51 | 1.31e-10 | 0.165 / 0.192 / 0.215 |
| `optim.newton` | 0.0544 | 0.0446 | 0.0381 | 29 | 1.21e-10 | 0.0427 / 0.0446 / 0.0451 |
| `optim.lbfgs.large` | 53.2 | 19.6 | 17.0 | 1189 | 1.66e-9 | 23.7 / 19.5 / 19.6 |

`gd`, `bfgs` and `newton` are faster than the baseline or within noise, and `optim.lbfgs.large` is
2.7 times faster (the flat loops are replaced by `Inner.inner`/`Axpy.axpy`, whose per-element work
dominates at `n = 200`). The one regression is the known one of s5: `optim.lbfgs` at `Float^[2]`
(0.137 → 0.19 ms; 0.265 in s5 and 0.25–0.55 on the busy runs): the fixed per-call cost of the
`Tensor` operations (shape/stride vectors rebuilt, NumLean gap N27) outweighs the two-element loop.
It is not fixable here without a flat twin of the step. The remaining rows did not change (the
descent loop, the line searches and BFGS only changed in their binders).

### Phase 6 s5: L-BFGS on a general `X`

`LBFGSMem R X memory` holds `S Y : Array X`, `ρ : Array R`, `head`, `count` and `γ`; the arrays grow
by `push` up to `memory` slots and are then overwritten by `Array.set`, so there is no `Inhabited X`
and no zero element. The coefficient scratch `α` is a local array of the direction (`push` in the
first loop, read back in the second), so it is not a field. `lbfgsDirection` and `lbfgsUpdate` use
`Inner.inner`, `Axpy.axpy`, `•` and `Neg`, `ringIdx` (still needed by `NelderMead.lean`) moved
there, and `rowDot`, `rowAxpy` and the `GAP(N11)` comment of `LBFGS.lean` are gone. The s1 record
passes with no literal changed (the left-to-right sum of `Tensor.dot` and the order of the fused
`axpy` agree with the old flat loops), and so do the memory-0 bitwise checks.

Measured as in the baseline (same four rows plus the large one, `lake exe scileanbench DIR`, three
runs, Lean only, after the rewrite). Median / smallest `min_s` in ms; `evals` and errors are those
of the baseline in every run.

| problem | baseline median | after median | after min | individual medians after |
| --- | --- | --- | --- | --- |
| `optim.gd` | 0.0137 | 0.0126 | 0.0110 | 0.0118 / 0.0127 / 0.0126 |
| `optim.bfgs` | 0.178 | 0.155 | 0.152 | 0.164 / 0.155 / 0.155 |
| `optim.lbfgs` | 0.137 | 0.265 | 0.249 | 0.262 / 0.265 / 0.270 |
| `optim.newton` | 0.0544 | 0.0475 | 0.0358 | 0.0376 / 0.0544 / 0.0475 |
| `optim.lbfgs.large` | 53.2 | 22.6 | 16.0 | 22.0 / 24.7 / 22.6 |

`optim.lbfgs.large` (`n = 200`, memory 10) is 2.4 times faster than the flat-loop version, and
`gd`, `bfgs` and `newton` (not touched by this step) are within noise. **`optim.lbfgs` at
`Float^[2]` regresses from 0.137 to 0.265 ms (about 1.9 times).** Cause: with `n = 2` the work per
generic call is tiny, and each `Inner.inner`, `Axpy.axpy`, `•` and `Neg` on a tensor rebuilds its
shape and stride vectors (`loopShape`, `loopStrides`, `HTuple.toVector`: small allocations, seen in
the generated C of the specializations) before the loop, while the old code ran fused flat loops on
unboxed `Float`s. A step has about 4 such calls per stored pair (two in each loop), i.e. of the
order of 1000 calls over the run (51 evals, at most 50 iterations), which for the 0.13 ms difference
is around 100 ns per call (an estimate; I did not time a single call). It is
not fixable in this library without giving up the generic `Inner`/`Axpy` contract of the step (a
flat special case would be a twin), so it is recorded as NumLean gap N27 in `design.md` §12 and
left. At `n = 200` the per-element work dominates and the version is faster.

### Phase 6 s6: the split of `Method`

`Method R` has exactly `gradientDescent` and `lbfgs`; `.bfgs` is the entry point
`Optim.minimizeBFGS fg x0 ls cfg` at `R^[I]` (`Optimization/Basic.lean`, body `Impl.Optim.bfgs`,
default `ls := .strongWolfe`). `Impl.Optim.minimize` dispatches the two methods;
`Spec.Optim.minimize_bfgs_eq` is the unfolding lemma of `Impl.Optim.bfgs`, and
`minimize_eq_descentLoop` has no `bfgs` case. So that the split loses no guarantee of the former
`.bfgs` calls, `Optimization/Spec.lean` has `minimizeBFGS_converged`, `minimizeBFGS_f` and
`minimizeBFGS_antitone` (hypothesis `ls.Armijo`) at `ℝ^[I]`, the statements of `minimize_converged`,
`minimize_f` and `minimize_antitone` with `method` replaced by `ls`; they are one-line delegations to
`Spec.Optim.minimizeBFGS_*`, which are built from the new `Spec.Optim.bfgs_eq_descentLoop` and
`descentLoop_converged`, `descentLoop_f`, `descentLoop_antitone`. Their `#print axioms` checks are in
`SciLeanRebornTests/Optimization.lean` (the standard three). `Optimization/Basic.lean` and
`Internal/Spec/Minimize.lean` now import `Impl/BFGS.lean` themselves, since `Impl/Minimize.lean` no
longer does.

Call sites changed: `bfgsTests`, the s1 record and the '## BFGS' docstring section of
`SciLeanRebornTests/Optimization.lean` (`Optim.minimizeBFGS f x0 ls cfg`; the record is unchanged),
the bench row (`Bench.lean`: `Optim.minimizeBFGS rosenbrockFg x0 .strongWolfe cfg`). The bench key is
renamed from `Optim.minimize.bfgs` to `Optim.minimizeBFGS` in `Bench.lean`, `optim.bfgs.json`,
`run_scipy.py` and the `bench/README.md` row (like `Optim.minimizeNewton`). `Examples.lean` has no
`.bfgs` call. `comparison.json`, `COMPARISON.md` and `docs/index.html` still say
`Optim.minimize (.bfgs ls)`: they are for Phase 7. The skeleton keeps its own `Skeleton.Optim.Method`
and `minimizeBFGS`, which compile unchanged.

### Phase 6 s7: public `minimize` on a general `X`

`Optim.minimize` (`Optimization/Basic.lean`) has the skeleton's signature,
`{X} [AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R]`, `fg : X → R × X`, `Result R X`,
with the skeleton's docstring as the contract (extended by the sentence that `rnorm` and the
Hilbert norm of `Inner R X` are assumed to agree). `Impl.Optim.minimize` and
`Impl.Optim.gradientDescent` are generic in `X` as well. The public Spec statements stay at `ℝ^[I]`
(they instantiate `X := ℝ^[I]`), and `Spec/Minimize.lean` needed no change. The docstrings of the
`Optimization` umbrella, `Types.lean` (`Result`, `Config.gtol`) and `Basic.lean` no longer say
`R^[I]` for `minimize`. `Skeleton.lean` has only `Instances` left and no `sorry`; the `Optim` call
shapes are in `SciLeanRebornTests/OptimizationGeneral.lean` (`Float^[2]`, `minimizeBFGS`, the FD
gradient, the product quadratic `quadFG`, `Float^[I, J]`, `Complex64^[I]`, and the unchanged
`minimizeNewton`, `nelderMead`, `minimize1D`, `goldenSection`). `Examples` and the existing tests
compile unchanged and the s1 record passes; `optim.gd`, `optim.lbfgs` and `optim.lbfgs.large` run at
the s5 times (0.0113, 0.226, 23.3 ms). Skeleton deletion itself is left to the end of the phase
(`Instances` stays until then).

### Phase 6 s8: run-time tests at a product, a nested tensor and `Complex64^[I]`

`SciLeanRebornTests/OptimizationGeneral.lean` has `run` (called from `Main.lean`); its module
docstring lists the tests. Gradient descent and L-BFGS (memory 0, 1, 5, 10) with `.fixed 0.1`,
`.backtracking` and `.strongWolfe` on two quadratics at `Float^[3] × Float^[2]` (uncoupled and
coupled) against the flat twin `Float^[5]`, on `½ ‖A X - B‖²_F` at `Float^[2, 3]` against
`Float^[6]`, and on a Hermitian quadratic at `Complex64^[3]` over `Float` against its closed-form
minimizer. Findings: the counts agree and in fact all 30 product and 15 nested runs are bitwise
equal to the flat ones, although the sum orders differ (the product's `inner` is the sum of the
component products: `(1e8, 1, 1, 1, 1)` gives `...002` against `...000`); `lbfgs 0` equals
`gradientDescent` bitwise on the product; at `Complex64^[3]` the value `f z* ≈ -9` makes the line
search stall once the decrease of `f` is below `1e-15` (`‖∇f‖` about `1e-7`), so the default
`gtol = 1e-8` ends in `.lineSearchFailed` at the minimizer (to printing precision), and the tests
use `gtol = 1e-6` and accept both statuses for the default.

### Phase 6 s10: the `minimize` statements at a generic `X`

`minimize_f`, `minimize_antitone`, `minimize_gradientDescent_fixed_eq` and `minimize_converged`
(`Optimization/Spec.lean`) are stated at `ℝ` and a general `X` as one-line delegations to
`Spec.Optim.minimize_*` (`Internal/Spec/Minimize.lean`, section `General`, which also has
`minimize_gradientDescent_eq`, `minimize_lbfgs_eq` and `minimize_eq_descentLoop` at a general `X`).
All four use the recipe of the descent-loop Spec, `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X]
[LawfulAxpy ℝ X] [Inner ℝ X] [RNorm X ℝ]`, with no `AddGroupOps` and `SMul` binder: the library's
mixins alone do not suffice, because `descentLoop_f`, `_antitone`, `_converged` and `_fixed` go
through the line-search laws (`axpy_trial`). `_converged` reads `norm₂ ℝ (fg r.x).2 ≤ cfg.gtol` with
`hnorm : ∀ v : X, RNorm.rnorm v = norm₂ ℝ v` (only `Inner ℝ X` is needed for `norm₂`, not the
Krylov recipe); `_gradientDescent_fixed_eq` ends in
`Nat.iterate (fun x => x - α • (fg x).2) cfg.maxIter x0`. `Optim.gdStep`, `gdStep_eq_add_neg`, the
`minimizeBFGS_*` and `minimizeNewton_step` stay at `ℝ^[I]`. The module docstring of `Spec.lean`
describes the forms. `OptimizationGeneral.lean` derives the former `ℝ^[I]` statements
(`converged_tensor` via `hnorm_tensor` and `norm₂_eq_norm`, `fixed_eq_tensor` via
`gdStep_eq_add_neg`), applies the four at `ℝ^[I] × ℝ^[J]` (`hnorm_prod` from NumLean's
`requiv_rnorm_prod_eq_norm₂`) and at `ℝ^[I, J]` (`hnorm_tensor` at the index `I × J`), and
`#guard_msgs` check the axioms of the public statements and of these theorems (the standard three).

### Phase 6 s11: `gdStep_rate` at a generic `AdjointSpace` `X`

The public `gdStep_rate` (`Optimization/Spec.lean`) is stated at `{X} [NormedAddCommGroup X]
[NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]` (settled 1) for `f : X → ℝ` and a gradient oracle
`g : X → X`, with `hg : ∀ x v, HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (g x) v) 0`,
`ConvexOn ℝ Set.univ f`, `hL : ∀ x y, norm₂ ℝ (g x - g y) ≤ L * norm₂ ℝ (x - y)`, and concludes
`f (Nat.iterate (fun x => x - α • g x) k x0) - f z ≤ norm₂ ℝ (x0 - z) ^ 2 / (2 * α * k)`; a one-line
delegation to `Spec.Optim.gdStep_rate` (new `Internal/Spec/GradientDescent.lean`). The Theory
(`Theory/GradientDescent.lean`, Mathlib only) states `descent_lemma`, `convex_first_order`,
`gdStep_le`, `gdStep_sub_le` and `gdStep_rate` at a real inner product space `E` without
`CompleteSpace`, for the oracle `g` with the same line-derivative hypothesis and
`‖g x - g y‖ ≤ L ‖x - y‖`; the new `hasDerivAt_line_of_oracle` shifts `hg` from `t = 0` to any `t`
(`HasDerivAt.comp_sub_const`). `gdStep` and `hasDerivAt_line` (for `gradient f`, `[CompleteSpace E]`)
stay for `Optim.gdStep` and for deriving `hg`; the former `gradient f` form of the rate is not kept
in the library, since nothing uses it (it is derived in the tests). The Spec applies the Theory at
`E := WithLp 2 X` to `f ∘ ofLp` and `L2.lift g`: `hg` by `WithLp.ofLp_add`/`ofLp_smul` (the inner
product is that of `X` by definition), convexity by `ConvexOn.comp_linearMap` along
`WithLp.linearEquiv`, the norms by `L2.norm_toLp`, the iterates by the local `lift_gdStep` and
`L2.iterate_lift`; `L2.lean` needed no new lemma. `OptimizationGeneral.lean` derives the former
`ℝ^[I]` statement (`gdStep_rate_tensor`), applies the rate at `ℝ^[I] × ℝ^[J]` and `ℝ^[I, J]`, and
composes it with `minimize_gradientDescent_fixed_eq` at `ℝ^[I]` and the product
(`minimize_rate_tensor`, `minimize_rate_prod`); `#guard_msgs` checks the axioms (standard three).

### State after Phase 6

*Public declarations.* `Method` has exactly `gradientDescent ls` and `lbfgs memory ls` (settled 8).
BFGS is the entry point `Optim.minimizeBFGS fg x0 ls cfg` at `R^[I]` (default `.strongWolfe`), with the
statements `minimizeBFGS_converged`, `_f` and `_antitone` (Armijo hypothesis), one-line delegations.
`Optim.minimize` is on a general `X` with `[AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X]
[RNorm X R]`, `fg : X → R × X`, returning `Result R X`; its docstring is the skeleton's contract.
Newton, Nelder–Mead and the one-dimensional methods stay at `R^[I]` (`R`).

*Internal choices.* The line-search trials are `Axpy.axpy α d x` (fused, one temporary fewer) and the
slopes `Inner.inner R (grad o') d`; the descent loop, `lbfgs` and `lsXxx` are generic in `X`. The
L-BFGS history is a ring `S Y : Array X`, `ρ : Array R`, grown by `push` up to `memory` slots and then
overwritten by `Array.set` (no zero element, no `Inhabited X`); per iteration it allocates the pair
`s`, `y`, one copy of `g`, and an `O(memory)` coefficient array. `ringIdx` moved to `NelderMead.lean`.

*Statement forms.* `minimize_f`, `_antitone`, `_gradientDescent_fixed_eq`, `_converged` are at `ℝ` and
a general `X` with the recipe `[AddCommGroup X] [Module ℝ X] [Axpy ℝ X] [LawfulAxpy ℝ X] [Inner ℝ X]
[RNorm X ℝ]`; `_converged` takes `hnorm : ∀ v, RNorm.rnorm v = norm₂ ℝ v` and concludes in `norm₂`.
`gdStep_rate` is at `[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]` with an
oracle `g`, proved through `WithLp 2 X` (Theory at an inner product space, Mathlib only).

*Tests.* `Optimization.lean` keeps the s1 iterate record (unchanged literals);
`OptimizationGeneral.lean` has the call shapes, the run-time comparisons at `Float^[3] × Float^[2]`,
`Float^[2, 3]` and `Complex64^[3]` over `Float` (15 methods each), and derives the former `ℝ^[I]`
statements. `Skeleton.lean` is deleted; the instance checks are in `Generalization/Instances.lean`;
`Probe.lean` stays.

*Benchmarks.* See "Phase 6 after": no regression beyond the known `optim.lbfgs` at `Float^[2]` (N27).

*For Phase 7 (done in s1).* The `optim.bfgs` row of `comparison.json`, `COMPARISON.md` and `docs/index.html`
read `Optim.minimize (.bfgs ls)`; it is now `Optim.minimizeBFGS`.

*For the owner (gate review of Phase 6; not blocking).* `optim.lbfgs` at `Float^[2]` went from 0.137 to
0.19 ms (about 40 %), against Binding decision 5 ("performance unchanged at `R^[I]`"). The cause is the
fixed per-call cost of NumLean's `Tensor` operations (N27); a local fix needs a flat twin of the L-BFGS
step, which Binding decision 4 forbids. `optim.lbfgs.large` is 2.7 times faster and the other rows are
within noise. Settled in Phase 7: accepted (owner, 2026-10-22), to be fixed by the next NumLean gap sweep.

## Phase 7: Examples, documentation, benchmarks, downstream notes [done]

Checklist (step in brackets): comparison rows and `optim.bfgs` [s1]; `optim.lbfgs` regression settled [s2,
s6]; docstring leftovers of Phases 2 and 3 [s2]; examples [s3, s4]; `design.md` §12 [s6]; `design.md` §3 and
README [s5, s9]; `COMPARISON.md` [s1]; benchmark re-run and `testHeatMemory` [s7]; downstream notes and
stiff plan [s8].

- The `optim.bfgs` row of `comparison.json`, `COMPARISON.md` and `docs/index.html`:
  `Optim.minimize (.bfgs ls)` → `Optim.minimizeBFGS` (Phase 6, s6).
- Settle the `optim.lbfgs` regression at `Float^[2]` (0.137 → 0.19 ms, N27; see "State after Phase 6"):
  accept it or ask NumLean for a fix, in the benchmark re-run below (binding: "Settled by the Phase 1
  review", item 10).
  **Owner (2026-10-22): option (A), accepted; to be fixed by the next NumLean gap sweep (N27).**
- Documentation leftovers of Phase 3 (public files): `SciLeanReborn/Basic.lean` item 3
  (`the theorems stay at ℝ^[J]`) and the `SciLeanReborn/Quadrature.lean` umbrella (`Y is R or a tensor`)
  were stale: the quadrature theorems are at a generic `Y` in `rnorm`. **Fixed in s2.**
- Documentation leftover of Phase 2: the section docstring of `LinearAlgebra/Krylov.lean` (line 35)
  said the theorems take `A : ℝ^[I] →ₗ[ℝ] ℝ^[I]`; they are at a generic `X`.
  **Owner (2026-10-22): option (A), "you can fix the doc strings"; fixed in step s2 (Phase 3 and Phase 2 leftovers, and the other stale public docstrings found by a grep).**
- Examples (`SciLeanReborn/Examples` or tests): a Navier–Stokes-like product state `(u, p)` through
  GMRES and the explicit ODE solver; a complex Schrödinger toy model.
- `design.md` §12: N20–N25 stay listed as future NumLean requests (settled 9), each with the local
  workaround that the phases use; record there which workarounds the generalization added, and
  restate N24 in its stronger form (a lawful mixin `rnorm x = √⟪x, x⟫`).
- `design.md` §3 rewritten ("states are general vector spaces; component-wise escape hatches"),
  README, `COMPARISON.md` rows where signatures changed.
- `scileanbench` re-run; numbers in this note; `testHeatMemory` passes. **Done (s7):** see "Phase 7
  benchmarks" below.
- Downstream notes (do not edit): LeanFEM uses `LinearAlgebra.cg` and `Quadrature.gaussLegendre`;
  list what changes for it (it also still needs its own port to NumLean `2be7e9c`). **Done (s8):** see
  "Downstream: LeanFEM" below.
- Stiff plan note: mark it ready to resume on the generalized API. **Done (s8):** `scilean_reborn_stiff_plan.md`,
  "Generalization (2026-10-22)".

### Phase 7 benchmarks

Taken at `40d2b2d` (HEAD after s6), for the end of the plan (Binding decision 5). **Baseline:** the plan's
start commit `66d6471`, its prebuilt `scileanbench` binary and its own problem files (38 problems; its
`optim.bfgs` entry key is the old `Optim.minimize.bfgs`, and `linalg.iterative.gmres` and
`optim.lbfgs.large` did not exist yet). **HEAD:** `lake build scileanbench scileantests`, then
`lake exe scileanbench` on the 40 problems of HEAD. Three interleaved rounds (HEAD, then the baseline
binary, then the next round); the table has the median over the three rounds of the reported `median_s`
and the smallest `min_s`, in ms (baseline | HEAD). `evals`, `error` and `status` are as reported; for
every one of the 38 common rows they are **identical** to the baseline's in all three rounds (and `status`
is `ok` everywhere), and for the Krylov, ODE and optimization rows they match the phase tables above
(`linalg.iterative` 502, `linalg.iterative.gmres` 482, `linalg.eigen-iterative` 60, `pde.operators.cg2d`
266, `ode.explicit` 2558 / 1.44e-7, `.vdp` 1436 / 8.46e-6, `.decay` 212 / 1.16e-9, `.heat` 33776 / 4.00e-8,
`pde.conservation` 9552 / 7.68e-13, `optim.gd` 15 / 0, `.bfgs` 51 / 2.43e-11, `.lbfgs` 51 / 1.31e-10,
`.newton` 29 / 1.21e-10, `.lbfgs.large` 1189 / 1.66e-9).

**The machine was not quiet.** Other sessions kept the load average at 5–13 (18 cores) during the
rounds, and at 15–22 during the re-checks. Single medians moved by factors of 2 to 5: the second round
of the baseline (e.g. `linalg.eigen` 1113 ms against 197) and the third round of HEAD (about twice its
other rounds on the short rows) are such outliers. The median over three rounds absorbs one outlier per
binary; the smallest `min_s` is the least load-dependent number and is the one to read for the short
rows. The individual medians are not recorded here. A row regresses if HEAD's median exceeds
the baseline's by more than the spread (10 % on rows under 1 ms, 5 % on long rows); by that rule **no row
regresses on its median**, and by the smallest `min_s` only `optim.lbfgs` is slower (below). Where HEAD
is faster, it is the Phase 2 and Phase 4 kernels (CG on `X`, the generic explicit ODE solvers), as in the
per-phase tables.

| problem | baseline median / min | HEAD median / min | evals | error | status | remark |
| --- | --- | --- | --- | --- | --- | --- |
| `diff.finite` | 0.0856 / 0.0732 | 0.0805 / 0.0679 | 101 | 0.00177 | ok | no regression |
| `diff.finite.jacobian` | 0.0994 / 0.0912 | 0.0967 / 0.0868 | 51 | 1.22e-06 | ok | no regression |
| `interp.grid2d` | 0.0223 / 0.0204 | 0.0213 / 0.0192 | 400 | 0.00138 | ok | no regression |
| `interp.lagrange` | 0.0147 / 0.0132 | 0.0142 / 0.0126 | 20 | 0 | ok | no regression |
| `interp.linear` | 0.0025 / 0.00239 | 0.00255 / 0.00239 | 100 | 0.000106 | ok | no regression |
| `interp.spline` | 0.0162 / 0.0156 | 0.016 / 0.0148 | 100 | 2.22e-09 | ok | no regression |
| `linalg.eigen` | 213 / 186 | 198 / 181 | 1 | 2.27e-13 | ok | no regression |
| `linalg.eigen-iterative` | 34.6 / 30.8 | 32.6 / 29.1 | 60 | 2.66e-15 | ok | no regression |
| `linalg.iterative` | 9.52 / 8.64 | 7.23 / 6.75 | 502 | 0 | ok | no regression; faster (Phase 2 s2: CG on `X` with `Axpy.axpy`, no temporaries); Phase 2 after 6.69 / 5.27 ms |
| `linalg.iterative.gmres` | no baseline | 5.8 / 5.38 | 482 | 4.42e-09 | ok | no baseline at `66d6471` (row added in Phase 2); Phase 2 baseline (`1c3354a`) 9.55 / 7.21 ms |
| `linalg.lu` | 2.29 / 2.22 | 2.23 / 2.07 | 1 | 5.68e-14 | ok | no regression |
| `linalg.qr` | 4.35 / 3.79 | 4.09 / 3.55 | 1 | 5.68e-14 | ok | no regression |
| `linalg.svd` | 28.4 / 25.4 | 27.9 / 23.7 | 1 | 1.14e-12 | ok | no regression |
| `ode.explicit` | 7.97 / 4.77 | 3.78 / 3.23 | 2558 | 1.44e-07 | ok | no regression; faster (Phase 4); Phase 4 after 2.61 / 2.31 ms |
| `ode.explicit.decay` | 0.453 / 0.309 | 0.284 / 0.257 | 212 | 1.16e-09 | ok | no regression; faster (Phase 4); Phase 4 after 0.220 / 0.188 ms |
| `ode.explicit.heat` | 1575 / 1153 | 1074 / 991 | 33776 | 4e-08 | ok | no regression; faster (Phase 4); Phase 4 after 826 / 775 ms |
| `ode.explicit.vdp` | 4.47 / 2.28 | 1.97 / 1.81 | 1436 | 8.46e-06 | ok | no regression; faster (Phase 4); Phase 4 after 1.46 / 1.28 ms |
| `optim.1d` | 0.00928 / 0.0054 | 0.00532 / 0.00505 | 18 | 7.33e-09 | ok | no regression |
| `optim.bfgs` | 0.37 / 0.179 | 0.175 / 0.161 | 51 | 2.43e-11 | ok | no regression; baseline file has the key `Optim.minimize.bfgs`, HEAD `Optim.minimizeBFGS`; same problem; Phase 6 after 0.136 / 0.120 ms |
| `optim.gd` | 0.0285 / 0.0139 | 0.0121 / 0.0117 | 15 | 0 | ok | no regression; faster or equal (Phase 6 after 0.0107 / 0.0083 ms) |
| `optim.lbfgs` | 0.279 / 0.135 | 0.248 / 0.228 | 51 | 1.31e-10 | ok | slower by minimum time at `Float^[2]` (N27), accepted by the owner on 2026-10-22; see below |
| `optim.lbfgs.large` | no baseline | 26 / 24.5 | 1189 | 1.66e-09 | ok | no baseline at `66d6471` (row added in Phase 6); Phase 6 baseline (`08e38ff`) 53.2 / 48.8 ms, Phase 6 after 19.6 / 17.0 ms |
| `optim.neldermead` | 0.329 / 0.193 | 0.2 / 0.178 | 205 | 3.92e-07 | ok | no regression |
| `optim.newton` | 0.0933 / 0.0624 | 0.0552 / 0.0503 | 29 | 1.21e-10 | ok | no regression; faster or equal (Phase 6 after 0.0446 / 0.0381 ms) |
| `pde.compact` | 41.9 / 21.4 | 25.3 / 20 | 100000 | 2.4e-14 | ok | no regression |
| `pde.conservation` | 20770 / 10256 | 9939 / 8898 | 9552 | 7.68e-13 | ok | no regression; faster (Phase 4); Phase 4 after 7956 / 7395 ms |
| `pde.operators` | 22.7 / 20.9 | 22.5 / 21.2 | 262144 | 8.85e-09 | ok | no regression |
| `pde.operators.cg2d` | 475 / 415 | 448 / 387 | 266 | 5.26e-15 | ok | no regression |
| `pde.operators.poisson2d` | 8.35 / 6.86 | 7.59 / 6.75 | 1 | 6.66e-16 | ok | no regression |
| `pde.weno` | 8.72 / 6.15 | 6.74 / 6.04 | 100000 | 1.4e-11 | ok | no regression |
| `quad.adaptive` | 0.00557 / 0.00454 | 0.00476 / 0.00444 | 45 | 2.22e-16 | ok | no regression |
| `quad.composite` | 0.915 / 0.556 | 0.593 / 0.522 | 5000 | 1.43e-07 | ok | no regression |
| `quad.gauss` | 0.538 / 0.408 | 0.469 / 0.415 | 20 | 4.44e-16 | ok | no regression |
| `quad.infinite` | 0.0727 / 0.0597 | 0.0661 / 0.06 | 465 | 4.44e-16 | ok | no regression |
| `quad.vector` | 0.00891 / 0.00735 | 0.00777 / 0.00732 | 15 | 5.55e-17 | ok | no regression |
| `roots.bisection` | 0.00504 / 0.00402 | 0.00465 / 0.00418 | 43 | 5.17e-14 | ok | no regression |
| `roots.brent` | 0.00243 / 0.00196 | 0.0021 / 0.00199 | 9 | 0 | ok | no regression |
| `roots.newton` | 0.00198 / 0.00161 | 0.00168 / 0.00159 | 5 | 0 | ok | no regression |
| `roots.secant` | 0.00194 / 0.00152 | 0.00163 / 0.00151 | 8 | 0 | ok | no regression |
| `roots.system` | 0.0169 / 0.0142 | 0.0148 / 0.0141 | 8 | 0 | ok | no regression |

**`optim.lbfgs` at `Float^[2]` (N27): accepted, not reopened.** The owner accepted it on 2026-10-22 (to
be fixed by the next NumLean gap sweep). Measured again: smallest `min_s` 0.228 ms against 0.135 ms in
the three rounds (1.7 times), and in a re-check of eight interleaved runs of the two binaries on a
directory with only this problem, 0.286 ms against 0.147 ms (1.9 times) on a busy machine and
0.750 ms against 0.425 ms (1.8 times) on a busier one (medians of the eight medians 0.82 against 0.46 ms
and 1.26 against 0.71 ms). That is the 0.137 → 0.19 ms (Phase 6) and 0.25 ms (s5) of the earlier notes:
the fixed per-call cost of NumLean's `Tensor` operations at two elements. `evals`, the error and the
iterates are unchanged. `optim.lbfgs.large` (n = 200) is 53 ms in the Phase 6 baseline and about 26 ms
here (19.6 ms in the Phase 6 after run on a quiet machine).

**Re-check of the other near-threshold rows.** No row exceeded the rule, so none needed the eight-run
check. `roots.bisection` (smallest `min_s` 4 % above the baseline, the largest ratio after `optim.lbfgs`)
was checked anyway with eight interleaved runs on a directory with only that problem: median of the
medians 0.0201 ms (HEAD) against 0.0206 ms (baseline), smallest `min_s` 0.0128 against 0.0139 ms:
no regression (the absolute numbers are inflated by the load, the ratio is 1).

**For the owner.** No regression beyond the accepted `optim.lbfgs`. The SciPy runner was not run (not
needed: the verdicts compare Lean with Lean).

**`testHeatMemory`** (`lake exe scileantests`, which passes: "scileantests: all tests passed"), per
step, at HEAD, next to the Phase 4 baseline (`f488afb`) and the Phase 4 after (`5d85281`):

| case | buffers per step: baseline / Phase 4 after / HEAD | small allocations per step: baseline / Phase 4 after / HEAD | faults per step: baseline / Phase 4 after / HEAD |
| --- | --- | --- | --- |
| `fixed` | -0.000968 / -0.000968 / -0.000968 | 57 / 57 / 57 | -0.25 / -0.25 / -0.25 |
| `accepted` | 0.000968 / 0.000968 / 0.000968 | 158 / 157 / 157 | 0.25 / 0.25 / 0.25 |
| `rejected` | -0.000968 / -0.000968 / -0.000968 | 155 / 154 / 154 | -0.25 / -0.25 / -0.25 |
| storing control | 5.0 / 7.999 / 7.999 | 58 / 49 / 49 | 1291 / 2066 / 2066 |

HEAD column as printed by a run of `lake exe scileantests` (`heat buffers fixed: -0.250000 faults,
-0.000968 buffers, 57.000000 small allocations per step`, and likewise `accepted` 0.250000 faults,
0.000968 buffers, 157; `rejected` -0.250000, -0.000968, 154; `storing` 2065.75 faults, 7.999 buffers,
49). The `∓0.000968` buffers and `±0.25` faults of the in-place kinds are a measurement offset of about
1/1033 of a buffer per step (the same as in the Phase 4 baseline), i.e. **zero buffers per step**; the
sign of the offset varies between runs, and one further run at HEAD printed `0.000000` for these
cases. The in-place kinds (`fixed`, `accepted`, `rejected`) stay at **zero buffers per step** (the
offset is unchanged from the baseline), the small allocations are not above the baseline, and the storing control keeps the 8 buffers of the by-value
copies explained in "Phase 4 notes". The `n = 4000` lines: fixed, 1000 and 10000 steps +4 kB (states
320 MB); adaptive, 464 and 4812 steps +4 kB (states 153 MB); storing control, 1000 steps +63212 kB
(`xs, dxs` 62500 kB; Phase 4 after 63564 kB, baseline 63596 kB). The adaptive step counts 464 and
4812 are the WRMS counts of the Q3 table.

### Downstream: LeanFEM

Read from `~/Documents/LeanFEM` (not edited): its plan `ai/notes/leanfem_scileanreborn_alignment_plan.md`,
Phase 4, replaces LeanFE's own CG (`LeanFE/Assembly/Impl/CG.lean`: `cg A b x0 tol maxIter` with the Jacobi
preconditioner `1 / diag A`, `CGResult`) by `SciLeanReborn.LinearAlgebra.cg`, and the Gauss–Jacobi rules by
`Quadrature.Rule.gaussLegendre` with `Rule.gaussLegendre_exact`; it also plans to use `cg_finite_termination`,
`cg_minimizes` and `cg_error_le`. It was written against `66d6471` / `master`. What changes, with the
declarations at HEAD:

*The solver call.*
- `cg` is `LinearAlgebra.cg (K := R) A b x0 cfg M` with the scalar of the inner product **named**
  (`K := ℝ` or `K := Float`; `K` cannot be inferred, settled 2). `cfg : KrylovConfig R` replaces
  `Config R`: `KrylovConfig` has `rtol` (`1e-5`), `atol` (`0`) and **`maxIter` without a default**; the old
  rule `maxIter = 0 ↦ 10 n` is gone, so a call writes `{ KrylovConfig.ofDim n with rtol := … }` or
  `{ rtol := …, maxIter := … }` (`KrylovConfig.ofDim n` has `maxIter := 10 * n`). `LinearAlgebra.Config` no
  longer has a meaning for CG or GMRES (`schur` and `svd` read it). The stopping test is
  `‖r‖ ≤ max (cfg.rtol * ‖b‖) cfg.atol`, as the old `tol * ‖b‖` with `atol = 0`; LeanFE's `b = 0` convention
  (`≤ tol`) becomes `cfg.atol`.
- `M` is the pure preconditioner `X → X` **after `cfg`** (as before), default the identity: the Jacobi
  preconditioner is `fun r => minv ⊙ r`. The result is `LinearAlgebra.Result R X` with `x`, `residualNorm`
  (recomputed `‖b - A x‖`, not the recurrence's), `status : Status` (`converged`, `maxIter`, `breakdown`;
  replaces `CGResult.converged : Bool`), `iterations` and `matvecs`.
- `cgInPlace` is the matrix-free form: `A : X → X → X` writes `A x` into the scratch buffer `y` (`A x y`) and
  `M : X → X → X` writes `M r` into `z` (`M r z`); the solver owns the buffers and consumes `x0`.
  `cg` is defined from it (`cgInPlace_eq`). A CSR `matVec` that allocates its output fits `cg`; one that can
  write into a buffer fits `cgInPlace`.
- `X` is a general state type with `[AddGroupOps X] [SMul K X] [Axpy K X] [Inner K X]`; `R^[Fin n]` is one
  (`Float^[n]` at run time). `[RealModelOps R Rs]` and `[RCOps R K]` are needed; at `K := R := Float` there is a
  single path.

*The theorems.* `cg_minimizes`, `cg_finite_termination` and `cg_error_le` (`LinearAlgebra/IterativeSpec.lean`)
are stated at a generic `X` with `[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X]
[Axpy ℝ X] [LawfulAxpy ℝ X]`, norms in `norm₂ ℝ x = √⟪x, x⟫`, never `‖·‖`:
- symmetry is `hA : ∀ u v, inner ℝ (A u) v = inner ℝ u (A v)` (for `A : X →ₗ[ℝ] X`) and positivity
  `hpos : ∀ x, x ≠ 0 → 0 < inner ℝ x (A x)`; the call is `cg (K := ℝ) A b x0 cfg = r` with
  `cfg : KrylovConfig ℝ`;
- the dimension is `Module.finrank ℝ X` with `[FiniteDimensional ℝ X]`: `cg_finite_termination` needs
  `hmax : Module.finrank ℝ X ≤ cfg.maxIter` (the old disjunct `cfg.maxIter = 0 ∨ nI ≤ cfg.maxIter` is gone)
  and concludes `r.iterations ≤ Module.finrank ℝ X`;
- `cg_error_le` takes `hlow`/`hup` in `norm₂ ℝ x ^ 2`.

*Recovering the former `ℝ^[I]` forms* (done as `example`s in `SciLeanRebornTests/LinearAlgebraGeneral.lean`,
section `CGSpec`): `ℝ^[I]` is an instance of the hypotheses; `norm₂ ℝ x = ‖x‖` is `NumLean.norm₂_eq_norm`;
`hA` is `A.IsSymmetric` (the same statement); `Module.finrank ℝ (ℝ^[I]) = nI` is
`Spec.LinearAlgebra.finrank_tensor_real`, and `FiniteDimensional ℝ (ℝ^[I])` comes from the local
`Spec.LinearAlgebra.instFiniteDimensionalTensorReal` (`GAP(N26)`: NumLean has no `Module.Finite` on real
tensors). The Krylov space and the energy norm in the statements are `LinearAlgebra.krylov` and
`LinearAlgebra.energyNorm`. For LeanFEM's `ℝ^[Fin n]` tensors this gives back exactly the statements it
planned, with `finrank_tensor_real` instead of `nI` and `rw [norm₂_eq_norm]`.

*Quadrature.* Check with `git diff 66d6471 -- SciLeanReborn/Quadrature`: **`Rule.gaussLegendre n δ :
CertifiedRule R n` (fields `rule`, `status`) and `Rule.gaussLegendre_exact` (scalar polynomials, `|rule.apply
p.eval a b - ∫ x in a..b, p.eval x| ≤ C * δ`) are unchanged**, as are `Rule.gaussLegendre_certified` and
`Rule.gaussLegendre_nodes_weights`. What changed is the value type: `Rule.apply` and `Rule.composite` take
any `Y` with `[AddGroupOps Y] [SMul R Y]` (they had `[ValueSpace Y R]`), `integrate`/`integrateOn` add
`[RNorm Y R]`, and `Rule.apply_eq` / `Rule.composite_eq` are at `{Y : Type} [AddCommGroup Y] [Module ℝ Y]`
(they were at `ℝ^[J]`); the error theorems carry `rnorm` with `[LawfulRNorm Y]` as an instance argument
instead of `hadd`, `hsmul`, `hcont` (`Rule.gaussLegendre_composite_error_le`,
`Rule.trapezoid_composite_error_le`). For LeanFEM's scalar
integrands (`Y := ℝ`, `Float`) every call elaborates as before; a `ValueSpace` instance argument is gone
from any signature it wrote.

*Breaking changes (complete list, PR 16 review included).*
- `ValueSpace` is removed (mixins instead).
- `minimize` `.bfgs` becomes the entry point `minimizeBFGS` at `R^[I]`.
- `KrylovConfig.maxIter` has no default (`KrylovConfig.ofDim n`); `NewtonKrylov.Config.ofDim n`.
- `NewtonKrylov.Config.innerMaxIter = 0` now means no inner iterations (it fails) instead of `10 n`.
- `LinearAlgebra.Config.rtol`/`atol` are deleted (`Config` has `maxIter` and `tol`; Krylov tolerances are in `KrylovConfig`).
- No default error norm for states without flat storage (`Complex64^[I]`): pass `errNorm := ErrorNorm.normwise`.
- The quadrature error bounds take `[LawfulRNorm Y]` instead of `hadd`/`hsmul`/`hcont`; the Newton–Krylov and `minimize_converged` theorems take `[LawfulRNormInner ℝ X]` instead of `hnorm`.
- The implicit-argument order of the public declarations changed with the `variable` layout (affects only `@`-explicit calls).

*`ValueSpace` is deleted* (generalization Phase 1): LeanFEM code that named `ValueSpace Y R` writes the
mixins it uses instead (`AddGroupOps Y`, `SMul R Y`, `RNorm Y R`).

*Still to do in LeanFEM, not part of this plan:* its own port to NumLean `2be7e9c` (the `Buffer` storage). At
its current commit LeanFEM is written against the older NumLean (`variable {Rs : ℕ → Type} [RealModelOps R
Rs]`, the `R^[Fin n]` of that version); SciLeanReborn at HEAD has `Rs : Type` and does not build against
that NumLean, so LeanFEM cannot build against this version before the port. That port, the rename
LeanFE → LeanFEM and Phase 4 of its plan are LeanFEM's work. Whether `AddGroupOps R`/`SMul R R` follow from
`RealModelOps R Rs` at a generic `R` (the instances `Quadrature.Rule.apply` needs at `Y := R`) was not
checked here.

## Questions for review

Written at the Phase 1 stop, now answered (see "Settled by the Phase 1 review"). For each of Q1–Q7 the owner's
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
**Owner's decision (review, 21:10): accepted** — `AdjointSpace` for the Krylov Spec, `norm₂`, `rnorm`
with `hsmul` for norm-carrying statements, no `WithLp`, no `Norm2` class. N24 (the module norm law) is
**not requested now**; in its stronger form it is a lawful mixin `rnorm x = √⟪x, x⟫`; the
`design.md` §12 row N24 states only the scaling law, and Phase 7 brings it to this form.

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
recommendation (below) are the s10 work. **Owner's decision (review): `normwise` is plain `rnorm`
(L2), not rescaled by `1/√n`; RMS through a type synonym; `wrms` stays the default wherever
`HasFlatRepr`.**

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
only if the owner wants one rule everywhere. **Owner: keep `100`.**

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
  `Inner R X`. **Owner: (a) for `newtonKrylov` and `minimize`, (b) for `StageSolver.krylov`.** They agree at `R^[I]`, at products and at `Complex64^[I]` over `Float`, and by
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
  Phase 4 moved the class from the skeleton to `SciLeanReborn/Basic.lean` (with `LawfulCopyInto`) and
  built option (a); the pure ODE solvers use `Impl.ODE.copyByValue`, whose cost, and option (b), are
  recorded under "State after Phase 4".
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
- **The 400-line limit.** `ODE/Types.lean` has 388 lines (after Phase 4; `ODE/ErrorNorm.lean` holds
  `ErrorNorm`, as recommended below) and `ODE/Implicit.lean` 379. The new public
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
(Phase 4 deleted the `ODE` section: 12 bodies remain, in `ODE.Implicit`, `RootFinding`,
`FinDiff.Derivatives` and `Optim`. Phase 5 deleted the `ODE.Implicit`, `RootFinding` and `FinDiff` sections:
only `Optim` (1 body, `minimize`) remains.)
(Phase 6 filled `minimize` and deleted `Skeleton.lean`: no skeleton `sorry` is left.)

Phase 1 passed its review (owner, 2026-10-21 21:10: options (a) on all items, NumLean gaps deferred;
see "Settled by the Phase 1 review"). Phase 2 starts from the skeleton.
