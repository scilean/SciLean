# SciLeanReborn API: layout, signatures, specifications, theorem statements

Workflow-allowed-paths: SciLeanReborn/, SciLeanReborn.lean, SciLeanRebornTests/, SciLeanRebornTests.lean, ai/notes/
Workflow-allowed-escapes: sorry

## Status

Written 2026-10-03, no phase started. This plan sets the library's API before anything is
implemented: the directory layout, the types, the implementation signatures, the specifications
and the statements of the main theorems. Tomáš reviews each phase on its PR before the next phase
starts. The implementations and proofs come afterwards, in a separate plan that fills in this
skeleton (`ai/notes/scilean_reborn_plan.md` will be rewritten for that).

Sources:
- **`ai/notes/design.md`**, the architecture. Read it first. Its §11 recommendations count as
  decided unless a phase finds a problem with one; record that under the phase's *Questions for
  review*.
- **`ai/notes/scilean_reborn_plan.md`**, the full implementation plan. Its phase items list
  the declarations of each area, and the phases below point to them. Its rules about proofs
  (no `sorry`, named `Prop`s) and about tests and benchmarks do **not** apply to this plan.
- **Branch `archive/scilean-reborn-v1`**, an earlier run of the implementation plan: Core is
  implemented and passed its gate; dense LU is in progress. Read it for signatures that already
  work (`git show archive/scilean-reborn-v1:<path>`), and reuse them where they fit. Do not copy
  implementations or proofs into this plan: here they are `sorry`.

## What every phase delivers

1. **Layout.** The modules of the phase's area, as in design §2.1: implementation files,
   `Spec/` files (Mathlib only, never NumLean) and `Transfer/` files (both). Every module starts
   with a docstring saying what it holds and how it relates to the others. Every module is
   imported by `SciLeanReborn.lean`.
2. **Types in full.** Structures, classes, inductives and instances that make up the API:
   problems, options with defaults, solutions, algorithm states, `Retcode`, oracles, and so on.
   Written out completely, because they are the API. An instance whose fields are algorithms may
   be `sorry` in those fields.
3. **Implementations as signatures.** Every L3 function with its final signature and binders
   (`{R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]`, or the weakest class that suffices; no
   universe polymorphism) and a docstring saying what it computes, its return codes and its
   cost. The body is `sorry`. One-liners whose body is obvious (accessors, `Add` on `Stats`) may
   be written out.
4. **Specifications in full.** L1 targets (Mathlib objects: `IsODESolution`, `IsMinOn`,
   integrals) and L2 algorithm specs (`bisectStepSpec`, `rkStepSpec`, `luSpec`, …) are written
   out: they are what the theorems mean, and a `sorry` spec would make its statement impossible
   to review. A long L2 spec, such as a whole Brent step, may be `sorry` only with a docstring
   that defines it precisely. List every such spec under the phase's *Questions for review*.
5. **Theorem statements.** The theorems listed for the phase, as ordinary `theorem`s with proof
   `sorry`: transfer (`<impl>_eq_<spec>` at `ℝ`), driver and invariant theorems, and the
   mathematics (L2 → L1). Hard analysis that the implementation plan made a named `Prop`
   (Kantorovich, spline `O(h⁴)`, the Gauss error, and so on) is an ordinary theorem here too.
   Every theorem's docstring ends with one tag:
   - `Proof: routine.` Unfolding, simp, algebra.
   - `Proof: planned.` A real proof with a known route; say the route in one sentence, e.g.
     "discrete Gronwall" or "IVT".
   - `Proof: hard.` It may stay `sorry` for a long time; say why it is still worth stating.
6. **Names and conventions** follow design §2.1: implementation `foo`, L2 spec `fooSpec`,
   transfer `foo_eq_fooSpec`, descriptive math names, a docstring on every public declaration,
   and library files with `module` / `public import` / `@[expose] public section`.
7. **No tests, no benchmarks, no performance work.** `SciLeanRebornTests` only changes as far as
   the build needs it. Compile-time `example`s that show how the API is used are welcome in
   `SciLeanRebornTests/<Area>.lean`, with `sorry` allowed.
8. **One API per area; no structure without a job.** Each area has one entry point that does
   not depend on the algorithm: the algorithm is a value passed to it, so switching algorithms
   changes that argument and nothing else, except an input the new method really requires (for
   example a derivative). The entry point is built on Core's `Algorithm` class, so it needs no
   class of its own. The algorithm is always passed explicitly: a default `(alg : A := Brent.mk)`
   does not typecheck for a generic `A`. Further rules:
   - The inputs are plain data: the instance's problem type is the function and its starting
     data as a pair. A problem structure only when several pieces of data travel together, as
     for an ODE (`f`, `t0`, `t1`, `x0`). Never one that only wraps a function and a starting
     point, and never fields that some algorithms ignore.
   - One options structure and one solution type per area, shared by all its algorithms.
     Parameters of one method live in that method's structure, not in the shared options.
   - Callbacks: the `…M` entry point is the only implementation; the plain one is the same
     function at `Id`.
   - Reuse Core's types (oracles such as `DiffFn`, `JacFn`, and `Tol`) and don't wrap them again.

   The names the phases below list are candidates; this rule decides. Every structure or class a
   phase adds goes under *Questions for review* with one line on its job.
9. **Questions for review.** Each phase ends by adding a short list under its heading in this
   note (the plan updater does this). The list covers every deviation from design.md, every spec
   left `sorry`, every open choice the phase had to make, and every place where an earlier
   phase's API turned out awkward. This list is what Tomáš reads first.

Exit criterion of every phase: `lake build` succeeds. `sorry` appears only in implementation
bodies, proofs, and specs listed under *Questions for review*. No other warnings. Every listed
declaration exists with its docstring and proof tag. The gate also judges whether the statements
say what the area needs, at the right generality, and whether the areas fit together (design §6).

## Phase 1: Core and dense linear algebra

The shared vocabulary and the linear solves the other areas use. Covers implementation-plan
Phases 1–2 (design §3, §4, §5.1).

1. Core types and functions: `Core/Scalar` (`rle`, `rlt`, `rabs`, `rmax`, `rmin`, `rsign`,
   `rclamp`, the `Literals` namespace), `Core/Tol`, `Core/Retcode` (`Retcode`, `Stats`),
   `Core/Iteration` (`Iteration`, `Control`, `RunResult`, `run`, `runM`), `Core/Trace`,
   `Core/Algorithm` (`SolveOptions`, class `Algorithm`, `solve`, `solveM`), `Core/Oracle`
   (`DiffFn`, `VecFn`, `JacFn`, `Objective`, `DiffObjective`, `HessObjective`, the
   finite-difference constructors), `Core/Value` (`ValueOps`).
2. `Core/Real`: the `RealModelOps ℝ` and `LawfulRealModel ℝ` instances, written out (GAP(N1)),
   with the diamond `example`s stated.
3. `Core/VecOps`: signatures of `axpy`, `axpby`, `scal`, `lincomb`, `maxAbs`, `sumSq`,
   `wrmsNorm`, `Tensor.mapR`, `Tensor.zipWithR`.
4. Specs: `Core/Spec/Tol` (`Tol.Accepts`, `wrmsNormSpec`), `Core/Spec/Oracle` (the `Lawful`
   predicates), `Core/Spec/Value` (`LawfulValueOps`), `LinearAlgebra/Spec/Dense`
   (`solveLowerSpec`, `solveUpperSpec`, `luSpec`, `tridiagSpec`).
5. Linear algebra signatures: `solveLower`, `solveUpper`, `LU R n`, `LU.factor`, `LU.solve`,
   `LU.solveInPlace`, `Tridiag.solve`.
6. Statements: `run_state`, `run_iters_le`, `run_stop`, `run_eq_runM`, `run_invariant`,
   `runM_spec`, `solve_eq_solveM`, `solveM_spec`, `Tol.accepts_iff`; the `@[scilean_transfer]`
   lemmas of implementation-plan Phase 2 item 4; `solveLower_eq_spec`, `solveUpper_eq_spec`,
   `LU.factor_spec`, `LU.solve_spec`, `LU.factor_ok_of_det_ne_zero`, `Tridiag.solve_spec`,
   `Tridiag.pivots_ne_zero_of_diagDominant`.
7. Remove the skeleton placeholder `SciLeanReborn/Basic.lean` and its uses in the tests.

## Phase 2: Root finding

Scalar roots and nonlinear systems behind one API. Covers implementation-plan Phases 3–4
(design §5.2), but replaces the problem structures and per-kind entry points of design §5.2 with
the API below (rule 8).

1. **The API.** Shared by scalar equations and systems:
   - `ZeroOptions R` extends `SolveOptions`, with `xtol`, `ftol : Tol R` and `eps : R`. For
     systems the tolerances apply to `wrmsNorm`; the docstring says so.
   - `ZeroSolution X` has `x : X`, `fx : X`, `retcode : Retcode` and `stats : Stats`, for
     `X = R` and `X = Tensor R I`.
   - `Roots.findZeroM (alg : A) (f : F) (x0 : X0) (opts : ZeroOptions R) (cb)` and
     `Roots.findZero` (the same function at `Id`), defined through `solve`/`solveM` with problem
     type `F × X0`. The instance fixes `F` and `X0`:

   | Algorithm | `F` | `X0` |
   |---|---|---|
   | `Bisection`, `Brent` | `R → R` | bracket `R × R` |
   | `Secant` | `R → R` | two starting points `R × R` |
   | `Newton` | `DiffFn R` | `R` |
   | `SafeNewton` | `DiffFn R` | bracket `R × R` |
   | `Newton` (systems) | `JacFn R I I` | `Tensor R I` |

   Switching between `Bisection` and `Brent` changes only `alg`. `Newton` is one structure,
   holding the damping parameters (`maxDamping`, the Armijo factor), with a scalar instance and a
   system instance.
2. **Algorithms.** The algorithm structures and their state structures written out in full, the
   `Algorithm` instances, and each step function (body `sorry`).
3. **`SimplifiedNewton`** is a component of implicit ODE steps, not a user-facing method:
   `SimplifiedNewton.solve (lu : LU R nI) (r : Tensor R I → Tensor R I) (x0 : Tensor R I)
   (opts : ZeroOptions R) : ZeroSolution (Tensor R I)`, with `maxIters` and `kappa` in its
   structure. Under *Questions for review*, say whether Phase 5 should instead make implicit
   methods generic over their nonlinear solver (`BackwardEuler NL`, design §4.5), which would
   need an instance here.
4. **Specs.** `IsRoot`, `SignChange`, `bisectStepSpec`, `BrentInvariant`, `brentStepSpec`,
   `newtonStepSpec`, `newtonSystemStepSpec`, the simplified-Newton map.
5. **Statements.** `bisect_signChange`, `bisect_width`, `exists_root_mem_bracket`,
   `bisect_error_le`; Brent invariant preservation and the `success` bracket width;
   `newton_quadratic` and its convergence corollary; the simplified-Newton contraction theorem;
   Newton–Kantorovich; the transfer theorems of implementation-plan Phase 3 item 6 and Phase 4
   item 5; and the unified API's driver theorem: `findZero` returns the finished state of
   `step^[k] (init …)` (from `solveM_spec`).
6. **Usage examples** in `SciLeanRebornTests/RootFinding.lean` (compile-time only): the same
   bracket problem solved with `Bisection` and with `Brent`; Newton on a scalar `DiffFn` and on a
   2×2 system; a traced run through `findZeroM` with `Callback.record`.

## Phase 3: Interpolation, domains and grids

Covers implementation-plan Phases 5–6 (design §5.3). `Interp1D` is shared with ODE dense output
and quadrature, so its shape matters most here.

1. `Interp1D` and `LawfulInterp1D`, `Extrapolation`, interval search, `PiecewiseLinear`,
   `CubicHermite` (and `cubicHermiteMin`), `CubicSpline` with boundary conditions,
   `Barycentric` (and `chebyshevNodes2`), `IntervalMap` with its constructors, `GridLinear2`,
   `GridLinear3`.
2. Specs: the interpolants as functions `ℝ → E`, `cubicSplineSpec`, Lagrange through Mathlib,
   `IntervalMap.Lawful`, bilinear as a composition of 1D specs.
3. Statements: interpolation conditions (all four), Hermite derivative conditions,
   `piecewiseLinear_error_le`, `integral` = the integral (each), the cubic spline `O(h⁴)` error,
   the search postcondition, change of variables (finite and improper, for `halfInfinite` and
   `infinite`), reproduction of affine functions on grids, and the transfer theorems
   (`eval` = spec, spline moments solve the spline system, barycentric = Lagrange off the
   nodes).

## Phase 4: Quadrature

Covers implementation-plan Phases 7–8 (design §5.4).

1. `Rule`, `KronrodRule`, `Rule.apply`, `Rule.applyBatch`, `KronrodRule.applyWithError`; the
   fixed rules (`midpoint`, `trapezoid`, `simpson`, `gauss2`, `gauss3`), `gaussLegendre`,
   `gaussKronrod7`; `IntegralProblem`, `Domain` (`Icc`, `Ici`, `Iic`, `univ`), `QuadOptions`,
   `QuadSolution`, `Quad.integrate`, `Quad.integrateInterp`, `Quad.integrateFn`; algorithms
   `FixedRule`, `QuadGK`.
2. Specs: `Rule.applySpec`, `Rule.ExactFor`, interpolatory weights, `Partition`, `adaptiveSpec`.
3. Statements: interpolatory exactness, the Gauss theorem, `ExactFor` of each fixed rule,
   composite trapezoid error, Legendre orthogonality, the Gauss error bound, a perturbation bound
   for computed rules (design Q12), `integral_eq_sum_of_partition`,
   `integral_sub_le_of_reliable`, the transport of infinite domains, the `QuadGK` state
   invariant, and the transfer theorems.

## Phase 5: ODEs

Explicit, adaptive and implicit solvers, dense output and events. Covers implementation-plan
Phases 9–11 (design §5.5).

1. `ODEProblem`, `JacODEProblem`, `ODEOptions`, `ODESolution` (and `ODESolution.final`),
   `ODE.solve`, `ODE.solveM`; `Tableau` over `ℚ`, `TableauR`, `Tableau.toR`, the six tableaux;
   `rkStep`; algorithms `Euler`, `Heun`, `RK4`, `ExplicitRK`, `BS3`, `DP5`, `BackwardEuler`,
   `Trapezoid`, `ImplicitMidpoint`, `SDIRK2`; step control; dense output and the
   `Interp1D (ODESolution R I) R (Tensor R I)` instance; `ContinuousEvent`.
2. Specs: `IsODESolution`, `rkStageSpec`, `rkStepSpec`, `Tableau.HasOrder`, the implicit stage
   specs (`backwardEulerStepSpec`, …), the stability functions.
3. Statements: `HasOrder` for each tableau, `globalError_le`, the Euler and Heun local errors,
   the general RK local error, Lipschitz `rkStepSpec`, `rkStep_eq_rkStepSpec`,
   `ODE.solve_accepted_steps`, dense output interpolation, event times as roots,
   `implicit_step_near_spec`, the stability results (A- and L-stability), and the transfer of
   implicit steps.

## Phase 6: Optimization

Line searches, univariate and multivariate methods. Covers implementation-plan Phases 12–13
(design §5.6).

1. Class `LineSearch`, `LineSearchResult`, `BackTracking`, `StrongWolfe`, the initial-step
   policies; `GoldenSection`, `BrentMin`, `Optim.minimize1D`; `OptimProblem`, `OptimOptions`,
   `OptimSolution`, the convergence assessment, `Optim.minimize`, `Optim.minimizeM`;
   `GradientDescent`, `BFGS`, `LBFGS`, `Newton`, `NelderMead`.
2. Specs: `Armijo`, `StrongWolfeCond`, `gdStepSpec`, `bfgsUpdateSpec`, `lbfgsTwoLoopSpec`, the
   stationarity and minimum targets.
3. Statements: the acceptance theorems of the line searches, existence of strong-Wolfe steps,
   `cubicHermiteMin` minimality, the `BrentMin` bracket invariant, the descent lemma, gradient
   descent convergence (`∑ ‖∇f xₖ‖² < ∞`), BFGS keeping positive definiteness, strong Wolfe ⇒
   `yᵀs > 0`, the two-loop recursion = `Hₖ g`, the Newton step, and the transfer theorems.

## Phase 7: Sensitivities, AD bridge, the parameter-fit statement

Covers implementation-plan Phases 14–15 (design §6, §7), without implementing the example.

1. `ParamODEProblem`, `forwardSensitivity`, `ODESolution.sensitivities`.
2. Specs and statements: the sensitivity equation (spec, transfer, and `SensitivityEquation`);
   the derivative rules of solution maps (implicit root, parameter integral, envelope theorem);
   the bridge statements for NumLeanAD (`HasFDerivAt` ⇒ `DiffObjective.Lawful`, and so on).
3. `Examples/ParameterFit`: `ParameterFitProblem` and the statements connecting the computed
   loss and gradient to the spec loss (implementation-plan Phase 15 item 3), with the
   definitions of the example's data and loss as signatures. This phase shows whether the
   areas compose. Put every friction it finds under *Questions for review*.
