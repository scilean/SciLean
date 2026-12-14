# SciLean: design overview

SciLean is a library of basic numerical algorithms (linear algebra, root finding, interpolation, quadrature,
optimization, ODEs, finite differences) written on NumLean. Each algorithm runs at `Float` and comes with theorems at
`ℝ` about what it computes. This document covers what all areas share: principles, layout, scalars and state types,
how the areas depend on each other, AD, performance, and what is proved. The areas are described in
[linear-algebra](linear-algebra.md), [root-finding](root-finding.md), [interpolation](interpolation.md),
[quadrature](quadrature.md), [optimization](optimization.md), [ode](ode.md),
[finite-differences](finite-differences.md) and [examples](examples.md).

## Principles

- **State the meaning first.** Every algorithm has a mathematical target (an integral, a root, a minimizer, the
  solution of an initial value problem, the interpolated function), stated with Mathlib (`intervalIntegral`,
  `HasDerivAt`, `deriv`, `gradient`, …). The implementation is proved to compute a clean description of the
  algorithm, and that description is proved to approximate the target.
- **Engineering does not change the mathematics.** Tolerances, early stopping, status codes, buffers and in-place
  updates live in the implementation. Theorems say what the returned value is whatever the stopping rule did
  (for example, the result of a fixed-step solver is an iterate of the step; a `.converged` status implies the
  tested quantity is below its tolerance).
- **Canonical domains plus transport.** Rules and interpolants are built on reference domains (quadrature rules on
  `[-1, 1]`, uniform grids) and moved to the physical domain by a map: affine for bounded intervals, `t / (1 - t)`
  and `t / (1 - t²)` for half-lines and the line (`SciLean.Quad.integrateOn`).
- **Fast by construction.** Allocation-free inner loops, in-place updates of uniquely owned tensors, BLAS-level
  tensor operations, and measurement against SciPy on the same machine (see Performance).
- **Ready for AD.** Generic scalars, pure code, and derivatives passed as explicit functions, so that an AD library
  can supply them later or differentiate through the solvers.
- **Small scope, complete vertical slices.** Each area ships few methods, each with an implementation, its
  theorems and tests, rather than many unverified methods.

## Layering and layout

### Three layers and the theorems between them

| Layer | What | Types |
|---|---|---|
| Mathematics | the target, and approximation theorems (rates, exactness, bracket invariants) | Mathlib: `ℝ`, normed spaces, `Matrix`, `EuclideanSpace` |
| Algorithm description | the algorithm in exact arithmetic: pure step functions, fixed iteration counts | Mathlib types, noncomputable allowed |
| Implementation | NumLean code with tolerances, statuses, buffers | generic `R` with `[RealModelOps R Rs]`, `R^[I]`, general `X` |

The theorems:

- **Implementation = description.** The implementation itself, instantiated at `R := ℝ`, computes the description.
  When the algorithm uses only `+`, `•` and norms on the state, the description is stated directly on the generic
  state `X` and the proof is unfolding plus the laws of the fused operations (`Axpy`, `LawfulAxpy`). When it uses
  components (factorizations, Jacobians, Hessians), the proof goes through NumLean's equivalences of tensors with
  Mathlib's `Matrix` and `EuclideanSpace` (`Tensor.matrixEquiv`, `Tensor.euclideanEquiv`).
- **Description ⇒ mathematics.** Convergence orders, exactness degrees, bracket invariants, descent conditions,
  under stated hypotheses (smoothness, Lipschitz constants).
- **Imperative kernels** (`for_all_fast` loops, in-place writes) get a functional form first: NumLean's lawful loops
  rewrite to `List.foldl` (`LawfulForAllIn'.forAllIn'_eq_foldl`), and the shared reasoning principles for such
  loops are in `SciLean/Internal/Spec/Loop.lean`. The fold is then related to the description.
- **Rounding.** Error bounds for the computation in floating point are a statement category of their own (below),
  generic over NumLean's rounding laws.

Rejected: container-polymorphic programs (one program over abstract containers, as legacy SciLean's `VectorType`).
Specifications are written by hand on Mathlib types, and implementations on NumLean types, with per-operation
lemmas between them; this keeps `impl = spec` proofs to unfolding and rewriting.

### The files of an area

`SciLean.lean` imports the area umbrellas; each `SciLean/<Area>.lean` imports and lists the area's public files.
Everything outside `<Area>/Internal/` is public API, written to be read:

- `<Area>/Types.lean`: the shared structures (`Config`, `Status`, `Result`, methods, factorizations).
- `<Area>/Basic.lean` and `<Area>/Spec.lean`: the entry points and the theorems about them. A large area has one
  pair per topic instead (`LinearAlgebra/Direct.lean` and `DirectSpec.lean`, `FiniteDifferences/Stencils.lean`
  and `StencilsSpec.lean`, …).
- Entry points are `def`s that call `Internal/Impl/`; public theorems are one-line applications of theorems in
  `Internal/Spec/` or `Internal/Theory/`.

`<Area>/Internal/` holds the proofs and the implementation, and is not meant to be read:

- `Internal/Theory/`: mathematics on Mathlib types only.
- `Internal/Impl/`: the NumLean implementation, generic in `[RealModelOps R Rs]`.
- `Internal/Spec/`: proves at `ℝ` that `Impl` satisfies `Theory`.

`Impl` and `Spec` files are shared across areas where an algorithm is shared (LU, tridiagonal solves and the scalar
helpers in `LinearAlgebra/Internal/` are used by root finding, interpolation, optimization and finite differences).
`scripts/check_layout.py` enforces the layout: every public module is in its umbrella, public files have at most
400 lines and no proof body longer than a few lines, and public docstrings contain no internals or project history
(`CLAUDE.md` gives the docstring style).

Examples are not part of the library. They live in the Lake library `SciLeanExamples` (not a default target, not
imported by `SciLean`; `SciLeanTests` imports it, so `lake build SciLeanTests` builds them). Each example is one
readable file `SciLeanExamples/<Name>.lean`, its guarantee in `SciLeanExamples/<Name>Spec.lean`, and its code under
`SciLeanExamples/<Name>/Internal/`, with namespaces `SciLean.Examples.…`.

Conventions:

- Library files use `module`, `public import` and `@[expose] public section`, as NumLean. Test files are plain
  files (`allowNonModules` in `lakefile.toml`), so `#eval` and `#guard_msgs` work without `meta import`.
- Shared implicit and instance binders go into `variable` lines, one `section` per binder set; signatures keep the
  explicit arguments, defaults and the return type.
- Statements are readable: named binders before the colon, `let`-named constants, `R^[n]` with `x[i]`, no
  hand-flattened indices.
- Proof sketches go in a `--` comment under the docstring; `Proof: hard` there marks open work.

Rejected: the earlier layout with `<Area>/Spec/` directories importing only Mathlib and `<Area>/Transfer/`
directories for the `impl = spec` theorems, with `…Spec` suffixes on definitions. The current split puts what a user
reads (entry points and statements) in short public files and everything else under `Internal/`.

### Statement categories

A topic may split its statements by kind into separate public files, each created only when the topic has such
statements. The entry points stay in `Basic.lean` (or the topic file of a large area); there is no extra
`<Topic>.lean` for the categories. The Quadrature topic `Composite` (`Rule.apply`, `Rule.composite`) is laid out
this way and is so far the only one:

| File | Statements |
|---|---|
| `<Topic>Spec.lean` | exact semantics at `ℝ`: what the algorithm computes, termination, a-posteriori certificates |
| `<Topic>Consistency.lean` | local truncation error, order conditions, exactness degrees |
| `<Topic>Stability.lean` | growth of perturbations, zero- and A-stability |
| `<Topic>Convergence.lean` | global error orders, iteration rates |
| `<Topic>Rounding.lean` | floating-point error bounds |

- **Sensitivity is a property of the problem**, not of a solver. It is stated once, in a file named after the
  problem (`Quadrature/IntegralSensitivity.lean`), deliberately outside the topic prefix, and the solver's
  stability file cites it.
- **Spec is kept next to Rounding.** The rounding bound at `u = η = 0` does not replace the `ℝ` statement: its
  corollary (`Rule.composite_rounding_eq_of_exact`) needs finiteness and boundedness hypotheses that the readable
  Spec statement (`composite_eq`, a definition unfolding for every `m` and every module `Y`) does not.
- **Rounding statements are generic** over `[LawfulRoundingROps R]`, with the constants `unitRoundoff R` and
  `underflowBound R`. `Float` and `Float32` enter only through their instances, never by name in a statement; `ℝ` is
  the case `u = η = 0`. The evaluation error of a user function is a hypothesis (elementary functions would go
  through NumLean's `ElementaryFnAccuracy`). Bounds are conditional on finite results, as NumLean's are, and
  finiteness of intermediate values is a written-out predicate (`Rule.CompositeFinite`), because NumLean's model
  does not propagate finiteness through `/` or through a user function. Smallness conditions are explicit
  hypotheses (`Rounding.GammaValid`, `underflowBound R ≤ unitRoundoff R`).
- **Only order-independent float facts**: error bounds and finiteness, never identities that fix an evaluation
  order. A bound may use the loop structure of the algorithm, not a particular association of `+`.
- **Definitions** used by the statements (`Rule.ExactToDegree`, `Rule.CompositeFinite`) live in the first category
  file that needs them; a headline combining several categories (convergence, rule data and rounding) lives in
  the last one in the import chain and says which categories it combines.
- **Cost.** In the pilot, Rounding was about two thirds of the work: about 1500 lines of internal proof for under
  200 public lines, against roughly 1–4 internal lines per public line for the other categories. Plan it as a
  separate piece of work, after the norm convention of the topic is fixed.

## Scalars, states and values

**Scalar.** Every implementation is generic in `{R : Type} {Rs : Type} [RealModelOps R Rs]`. It runs at `Float`
(and `Float32`) and is proved at `R := ℝ`, which NumLean provides as a model. There is no universe polymorphism
(AD and `ℕ`-indexed loops need `Type`). Scientific literals work at a generic scalar, so defaults read `1e-8`;
NumLean compiles float literals to constants. Machine precision comes from NumLean (`ROps.machinePrec`).

Rejected: specifications over any lawful `R`. Mathlib's analysis is over `ℝ`, and every lawful `R` is isomorphic to
it, so the theorems are at `ℝ` only.

**States and values are general vector spaces.** ODE states, Krylov vectors, optimization variables, integrands
and interpolated values live in a type `X` (or `Y`) that carries only the operations the function uses. Each is a
separate NumLean mixin, and a signature lists what it needs:

| Class | Needed for |
|---|---|
| `[AddGroupOps X] [SMul R X]` | adding and scaling |
| `[Axpy R X]` | the fused update `y + a • x` |
| `[Inner K X]` | inner products (Krylov methods, optimization) |
| `[RNorm X R]` | taking a norm |
| `[CopyInto X]` | the in-place functions |

Instances exist at `R^[I]`, nested tensors, products (with the L2 `‖·‖₂` and `Inner`), and `Complex64^[I]` over
`Float` with a real time variable; `R` itself lacks `Inner`. `R^[I]` is an instance of everything, so callers of the
former `R^[I]`-only functions are unaffected.

Rejected alternatives:

- **A bundle class** (`VectorSpaceOps`, or SciLean's former local `ValueSpace`/`ValueOps`): bundles create instance
  diamonds with the mixins. Not to be introduced.
- **States fixed to `R^[I]`**: real problems need products (`(u, p)` of a staggered grid), nested tensors, complex
  states with real time, and downstream vector types.
- **Twins** (`…X` versions next to the `R^[I]` functions): a generalized entry point replaces the old one.

**The Krylov scalar.** The scalar `K` of an inner product is not determined by `X`, so a call names it:
`cg (K := Float) A b x0 cfg`. CG, GMRES and Arnoldi take `{R K} [RCOps R K]`; Lanczos and Ritz values are real only.
Complex Krylov is implemented and tested, not proved: every statement is at `K := ℝ`.

**Iteration limits** for a general `X` cannot default to `10 · dim`, so `KrylovConfig` has an explicit `maxIter`
without default, with `KrylovConfig.ofDim n` as the helper.

**Component-wise escape hatches.** Algorithms that read components say so in their signature:

- stay at `R^[I]`: dense LU, Cholesky, QR, Schur, SVD, `newtonSystem`, `minimizeBFGS` (dense inverse Hessian),
  `minimizeNewton`, `nelderMead`, the finite-difference gradient, Jacobian and Hessian, stencils and grid operators;
- take `[HasFlatRepr X Rs n]`: the component-wise error norm `ODE.ErrorNorm.wrms`;
- take `[HasDefaultFlatRepr Y Rs]`: the `Y^[n]` tables of interpolation and tridiagonal solves.

`minimize` (gradient descent, L-BFGS with history `Array X`), the explicit ODE solvers, quadrature, `jvp` and the
Krylov methods (bases `Array X`) run on a general `X`.

**The ODE error norm** is a trailing argument `errNorm : ErrorNorm R X` of the adaptive solvers. `ErrorNorm.wrms`
(SciPy's weighted RMS norm, so step counts match `solve_ivp`) is the default, found through the class
`ErrorNorm.Default`, which has an instance only for flat storage. `ErrorNorm.normwise` (`‖·‖₂`-based, unscaled L2)
must be passed explicitly, for example for `Complex64^[I]`. Rejected: a low-priority fallback to `normwise`, because
it silently changes meaning with the dimension (`√n` times `wrms` when `atol` dominates) and overflows for large
components.

**Collections.** `Y^[n]` (NumLean packs nested tensors flat, so scalar and vector data share one representation),
or `Array X` where the elements are general states (Krylov bases, the L-BFGS history).

### Specifications on a general `X`

Theorems are stated at `ℝ` on a generic `X`, at one of three levels of instance arguments, one `section` each (the
table is in the module docstring of `SciLean/Basic.lean`):

1. `NumLeanOps`: the operations only; structural statements needing no law (sizes, end points, agreement of the
   in-place and pure forms).
2. `Lawful`: `AddCommGroup`, `Module ℝ`, `Axpy`, `LawfulAxpy`; for error bounds also `[RNorm X ℝ] [LawfulRNorm X]`,
   and `Normed…` instances where derivatives or integrals need a topology.
3. `Krylov`: `NormedAddCommGroup`, `NormedSpace ℝ`, `Inner ℝ`, `AdjointSpace ℝ`, `Axpy`, `LawfulAxpy`, with norms
   written `‖x‖₂ = √⟪x, x⟫` (`RNorm X ℝ`, `LawfulRNormInner ℝ X`); for Krylov methods and optimization rates.

Norms on a general `X` are NumLean's `‖·‖₂` and `‖·‖₂²`, not Mathlib's `‖·‖`, which on a product is the max norm, while
the algorithms use L2. For the same reason `X` is not an `InnerProductSpace`. The norm laws are instance arguments
from NumLean: `LawfulRNorm X` (continuous seminorm) and `LawfulRNormInner ℝ X` (`‖v‖₂ = √⟪v, v⟫`, for methods
using both); they are separate from the operations because rounded float norms break them. Exceptions use `‖·‖`:
statements at fixed types (`ℝ^[I]`), and some bounds on a normed space, such as the Quadrature `Composite`
statements, whose theory is stated for a continuous seminorm so it can be generalized.

`Internal/Theory/` stays Mathlib-only. A generic `X` reaches it through `WithLp 2 X` inside `Internal/Spec` proofs
only (the transport lemmas of `LinearAlgebra/Internal/Spec/L2.lean`), never in a public statement or an `Impl`.

Rejected alternatives for these statements: a generic Mathlib `E` with a Prop saying NumLean's operations agree
with Mathlib's (it puts two `Add X` instances in one statement); statements only at concrete types (`ℝ^[I]`,
products), which would leave the general entry points without guarantees.

## Results and options

Each area that iterates has its own small `Config`, `Result` and `Status`, listing only the outcomes that area can
produce; interpolation has none. Callers check `status` before using a result. Methods are inductive types with
parameters (`ODE.Method.dopri5`, `Optim.Method.lbfgs memory ls`, `Optim.LineSearch.strongWolfe c₁ c₂`), and options
have defaults so that `cfg := {}` works.

Rejected: a shared solver vocabulary (one `Tol`, `Retcode` and `Stats` for all areas, an `Iteration` state machine
with one generic driver and callbacks, an `Algorithm` class with a generic `solve`). Each area's status type would
have carried cases it can never produce, and the per-area types are smaller to read and to state theorems about.

## How the areas use each other

Dependencies go through shared `Internal/Impl` and `Internal/Theory` files, not through public entry points.

| User | Uses | How |
|---|---|---|
| all areas | Linear algebra | scalar helpers (`LinearAlgebra/Internal/Impl/Scalar.lean`), norm lemmas |
| Root finding | Linear algebra | LU for `newtonSystem` |
| Quadrature | Root finding | Gauss–Legendre nodes as roots of Legendre polynomials, by Newton |
| Quadrature | Interpolation | interpolatory rules: exactness via Lagrange theory |
| Interpolation | Linear algebra | spline moments by tridiagonal solves |
| Interpolation | Quadrature | integrals of barycentric interpolants by a Gauss–Legendre rule |
| ODE | Root finding | event location by bracketing on the dense output |
| ODE | Interpolation, Quadrature | cubic Hermite dense output (`ODE.Result.eval`), its error via Lagrange theory and seminorms |
| Optimization | Linear algebra, Root finding | LU for BFGS and Newton; the Newton theory of root finding |
| Finite differences | Linear algebra | tridiagonal solves for compact schemes, `poisson1D` |
| Finite differences | ODE | SSP Runge–Kutta tableaus and step theory for conservation laws |
| Finite differences | Interpolation, Quadrature | stencil weights by Lagrange theory and rule exactness |

## Automatic differentiation

NumLeanAD is not a dependency. The design keeps three plug-in points:

1. **Derivatives as explicit arguments.** Functions that need a derivative take it as a plain function returning
   value and derivative together: `fdf : R → R × R` (`Roots.newton`), `fg : X → R × X` (`Optim.minimize`),
   `fgh` (`minimizeNewton`). The requirement is in the type, there is no run-time "derivative missing" failure, and
   theorems state the agreement with the true derivative as a hypothesis or instantiate with `deriv`. An AD library
   can supply these functions later, with a proof of the hypothesis. Without AD: hand-written derivatives or the
   finite differences of `FiniteDifferences/Derivatives.lean` (`gradient`, `jacobian`, `jvp`), which carry their own
   error bounds but are not exact.
2. **Differentiating through solvers.** Implementations are generic in `R`, pure (no `IO` or `ST` in the
   mathematics) and have fold specifications for their loops, so a dual-number scalar or source transformation sees
   ordinary Lean functions. Adaptive control flow (step rejection, line-search branches) is piecewise; the
   derivative is that of the executed branch.
3. **Derivative rules of solution maps** instead of differentiating iterations: implicit function theorem for
   roots, forward sensitivities for ODEs, differentiation under the integral, the envelope theorem for minima. The
   Schrödinger example (`SciLeanExamples/Schrodinger.lean`) uses this route: the derivative of a ground-state
   energy in a parameter of the potential, with convergence theorems in `SchrodingerSpec.lean`.

## Performance

Rules, measured in this project and in NumLean's earlier users:

- **Hot loops** are `for_all_fast i in a...b do` with few `let mut` scalars, or tail recursion with scalar
  arguments; never core `for` with mutable tuples. `for_all_fast` has no `break`, so loops with early exit
  (Newton, line search, step control) are outer loops over BLAS-level operations, where per-iteration overhead does
  not matter.
- **Vector work** uses NumLean's tensor operations and the fused `Axpy`; they write into their left operand when it
  is unique.
- **Uniqueness**: one owner per buffer; read sizes and values before passing a tensor on (reading afterwards forces
  a copy); update state structures with `{ s with … }` in tail position.
- **Matrix access** in loops at `Fin` pairs of the matrix reindexed to `Fin m × Fin n`: NumLean computes the offset
  in `USize`; a hand-written flat index `i * n + j` in `ℕ` was about 2.5× slower.
- **Closures in structures.** The compiler specializes on instances and function arguments, not on a structure whose
  fields are functions. `@[specialize law]` on `rhsInPlace` (conservation laws) gives each call site with a known
  law direct unboxed calls (4.3× faster). Do not specialize on arguments carrying literals: the copy rebuilt the
  literal on every pass of the loop.
- **In-place entry points.** Pure entry points (`ODE.solve`, `f : R → X → X`) are the default and are fast for small
  states. For large states the allocation of the right-hand side dominates: on a heat equation with `n = 2001` the
  in-place solvers (`solveFinalInPlace`, `f : R → X → X → X` writing into its last argument) were 1.6–3.7× faster
  and allocate no buffer per step. So both exist, with theorems that they agree (`solveFinalInPlace_eq`).
- **Allocations** are checked by reading the generated C (`lean_alloc_ctor`, `lean_box_float`, `lean_apply_*` in the
  specialized copy). At run time, buffers come from `mi_malloc` without a heartbeat, so `SciLeanTests/ODE.lean`
  (`testHeatMemory`) counts minor page faults and peak memory in child processes with mimalloc's arena allocation
  disabled.
- **Measurement**: compiled executables only (`lake exe scileanbench`; `#eval` does not run native kernels at full
  speed), minimum of several runs, results forced, machine load checked. Problems are defined once in
  `SciLeanTests/bench/problems/` and run both by the Lean runner and by `SciLeanTests/bench/run_scipy.py`
  (`docs/benchmarks.md`).

## What is proved and what is tested

| Kind of statement | Proved | Tested | Why |
|---|---|---|---|
| implementation at `ℝ` = description (steps, rules, factorizations) | ✓ | | the point of the library; finite per-operation lemmas |
| invariants (brackets, accepted steps, Armijo on success, monotone times) | ✓ | | follow from the code's own checks |
| exactness degrees, interpolation conditions, order conditions | ✓ | | algebra |
| convergence (bisection, fixed-step RK via discrete Grönwall, Newton step, gradient descent, Krylov) | ✓ | | Mathlib has the tools |
| floating-point error bounds | where a Rounding file exists | ✓ at `Float` | costly; so far Quadrature `Composite` |
| heuristics (step control, line-search efficiency, reliability of error estimates) | | ✓ | not theorems; checked on standard problems |
| performance | | ✓ (bench) | measured, with allocation checks |
| reference values | | ✓ | closed forms, tables, SciPy and Julia outputs |

- There is no `sorry` in the library. Where a hard step is not proved, the theorem takes it as an explicit
  hypothesis and says so (the ODE global error bounds assume a local error `C h^(p+1)` rather than deriving it from
  smoothness), and a `Proof: hard` comment marks the open work.
- An error estimate is never called a bound. A tolerance is a stopping rule on a computed estimate; theorems about
  the true error are either a priori with hypotheses on derivatives, or conditional on the reliability of the
  estimate.
- Run-time tests are `SciLeanTests/<Area>.lean` modules with `run : IO Unit` (throws on failure), called from
  `SciLeanTests/Main.lean` (`lake exe scileantests`). Files ending in `General` test general states (products,
  nested tensors, `Complex64^[I]`); `SciLeanTests/Generalization/` checks the instances. Compile-time checks
  (`example`, `#guard`) live in the same files. Tests state where each reference value comes from
  (`SciLeanTests/reference/` holds the scripts that produced some).
- Rounding bounds are tested for non-vacuity at `Float`: the bound is evaluated and must be small.

## Relation to other libraries

| Library | Kept | Changed |
|---|---|---|
| Optim.jl | method / config / result split; x, f, g convergence tests; line searches as a separate type (backtracking, strong Wolfe); L-BFGS two-loop, BFGS | options folded into small `Config`s; mutation replaced by pure functions on unique tensors; tracing and exceptions replaced by `Status` |
| DifferentialEquations.jl, SciPy `solve_ivp` | method choice per call; `atol + rtol · max(‖x‖, ‖x'‖)` with the weighted RMS norm; dense output by Hermite interpolation; events by root finding on dense output | pure right-hand side by default, in-place forms for large states; no ensemble machinery (an ensemble is a bigger state) |
| QuadGK.jl | adaptive Gauss–Kronrod (G7K15 default), bisecting the worst segment, vector-valued integrands with a norm, infinite intervals by a change of variables | — |
| Roots.jl | bracketing methods (bisection, Brent), Newton, secant, `xtol`/`rtol`/`ftol` | — |
| Interpolations.jl | grids on a canonical domain plus a map to physical coordinates | few methods: linear, cubic spline, Lagrange/barycentric, 2D grids |
| SciLean (legacy) | ODE steppers, Optim.jl-style optimization, integer-coordinate interpolation, Newton with explicit derivative | `sorry`-based proofs, `limit` statements (replaced by explicit rates), container-polymorphic `VectorType`, its scalar hierarchy, simp-based fusion (fused operations are explicit) |

## Open questions

- **Rollout of the statement categories.** Only Quadrature `Composite` uses them. Candidates, in a sensible order:
  finite-difference stencils (closest to the pilot), fixed-step explicit Runge–Kutta (richest structure, and its
  error bounds are in `‖·‖₂`, so the norm convention must be settled first), interpolation, triangular and LU
  solves (classical backward-error analysis, and a test of problem-level sensitivity files), root finding (its
  decisions are float comparisons, so a rounding bound conditional on a finite result says little).
- **A fixed place for predicates and cross-category headlines** (for example in `<Topic>Spec.lean` and a summary
  file) once a second topic repeats the pattern; and whether smallness hypotheses of rounding bounds should be
  bundled.
- **Local error of Runge–Kutta methods** from smoothness and order conditions (Butcher series), so that the ODE
  error bounds lose their local-error hypothesis.
- **Implicit (stiff) ODE solvers and Newton–Krylov** are not implemented; the inexact Newton theory exists in
  `RootFinding/Internal/Theory/NewtonKrylov.lean`. The planned design passes a user linear-solve oracle for the
  stage equations, so that implicit steps never read components of a general `X`.
- **Complex Krylov proofs**: everything is stated at `K := ℝ`.
- **AD integration**: supplying derivative functions with proofs of the derivative hypotheses, and registering the
  derivative rules of solution maps.
