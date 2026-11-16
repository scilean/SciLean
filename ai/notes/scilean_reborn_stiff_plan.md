# SciLean: implicit ODE solvers in mass-matrix form, Newton–Krylov

Workflow-allowed-paths: SciLean/, SciLean.lean, SciLeanTests/, SciLeanTests.lean, README.md, COMPARISON.md, comparison.json, docs/, scripts/, ai/notes/
Workflow-allowed-escapes: sorry

## Status

Written 2026-10-16. Starts from `master` **after the finite differences plan is merged** (do not
launch while `scilean_reborn_findiff_plan.md` is unfinished; Phases 3 and 6 use its grid
operators). Owner decisions of 2026-10-16 are binding (below). The plan adds the `ode.stiff`
area announced in `ODE/Types.lean` ("implicit methods … will get a separate entry point with its
own method type") and in `design.md` §5 (`BackwardEuler NL`, `SDIRK2 NL`, `SimplifiedNewton`),
extended to mass-matrix problems with an invertible `M`, plus matrix-free Newton–Krylov in
`RootFinding`. Phase 1 writes the public API as a skeleton and **stops for the owner's review**
(a `decision`); Phases 2–6 fill it in.

**Generalization (2026-10-22).** The states of this plan are general vector spaces `X`, not only
`R^[I]` (the generalization plan, Phase 5; see "Skeleton: settled details", items 1, 4, 14, 16, 17, and
"Phase 1 as built"). The text below that still says `R^[I]` describes the Phase 1 skeleton; the settled
details are authoritative. **Ready to resume on the generalized API** (generalization plan, Phase 7,
2026-10-22): the owner's word starts Phase 2. The hand-over:
- **`sorry` bodies** (checked with `grep -n sorry`): 9 in the library, all in the public skeleton files:
  6 in `ODE/Implicit.lean` (`stepImplicit`, `stepBDF2`, `solveImplicitFinalInPlace`,
  `solveImplicitFixedFinalInPlace`, `solveImplicit`, `solveImplicitFixed`), 2 in `ODE/ImplicitAdapters.lean`
  (`StageSolver.dense`, `StageSolver.krylov`) and 1 in `RootFinding/NewtonKrylov.lean`
  (`newtonKrylovInPlace`; `newtonKrylov` is defined from it). There is no Impl for the implicit solvers or
  Newton–Krylov. `FiniteDifferences` (`jvp`, `jvpInPlace`) and the `…InPlace_eq` equalities are done.
  `ODE/Internal/Impl/ImplicitTableau.lean` has 8 `sorry` coefficient definitions (`esdirk32{A,B,C,BHat}`,
  `esdirk43{A,B,C,BHat}`: Phase 4 of this plan).
- **Spec proofs that are still `sorry`:** 11 in `ODE/ImplicitSpec.lean`
  (`stepImplicit_backwardEuler_residual_le`, `…_le_one`, `theta_error_le`, `crankNicolson_error_le`, and the
  solver statements `solveImplicit_accepted`, `_sizes`, `_success_end`, `_ts_strictMono`,
  `solveImplicitFixed_grid`, `solveImplicitFinal_eq`, `solveImplicitFixedFinal_eq` at a generic `X`), 32 in
  `ODE/ImplicitMethodsSpec.lean` (the method properties), and in `RootFinding/NewtonKrylovSpec.lean` the
  delegations (`newtonKrylov_fx`, `_residualNorm`, `_converged`, `_residual_le`, `_first_step`,
  `_local_convergence`) to the 6 `sorry`s of `RootFinding/Internal/Spec/NewtonKrylov.lean` (`newtonKrylovInPlace_eq`
  is proved); the `Proof: hard` ones
  are the Theory `sorry`s `bdf2_zeroStable` (`ODE/Internal/Theory/BDF.lean`), `dirk_error_le`
  (`ODE/Internal/Theory/Implicit.lean`), `inexactNewton_local_convergence`
  (`RootFinding/Internal/Theory/NewtonKrylov.lean`) and the run-level `newtonKrylov_local_convergence`.
  (`solve_tendsto` in `ODE/Spec.lean` is `Proof: hard` and not part of this plan.)
- **Open points from the generalization plan, "State after Phase 5":** (1) `jvpInPlace` returns a freshly
  allocated `0` for `v = 0` instead of `dst`, at odds with its "nothing is allocated but by `f`" docstring:
  settle it when `newtonKrylovInPlace` is implemented; (2) the step residual bounds
  `stepImplicit_backwardEuler_residual_le(_one)` are still at `ℝ^[I]` in `‖·‖` with
  `M : ℝ^[I] ≃L[ℝ] ℝ^[I]`: prove a general form in `rnorm`, or keep them; (3) the Eisenstat–Walker and
  line-search formulas of `newtonKrylov` are written from memory and not yet checked against the papers;
  (4) N25 for `StageSolver.dense`: the flat length is `nI * 1` at `R^[I]` and `nI * 1 + nJ * 1` at a product,
  so the Jacobian is typed `Float^[nI * 1, nI * 1]` at a generic `I` until NumLean normalizes the instance.
  Also: `newtonKrylov`'s `rnorm`/inner-norm agreement `hnorm : ∀ v, rnorm v = norm₂ ℝ v` is a hypothesis of
  its Spec; `StageSolver.krylov` measures with `√⟪v, v⟫` and has no `RNorm`.
- **Phase 6 examples** can follow `SciLeanExamples/UsageGeneral.lean`: a product state `(u, p)` through
  the explicit solver and GMRES, and a complex Schrödinger model (`Complex64^[16]` over `Float`, real time,
  `ErrorNorm.normwise`, a Crank–Nicolson step by `gmres (K := Complex64)`); the matching tests are
  `SciLeanTests/ExamplesGeneral.lean`. The implicit versions would replace the explicit
  `acoustic`/`schrodinger` and the hand-written `acousticStep`/`schrodingerCN` by `solveImplicit` with
  `StageSolver.krylov`.

**Review of Phase 1 (owner, 2026-10-19), applied:** `M` is invertible and singular `M` (DAEs) is
deferred to a later plan; `M` lives only in the stage-solver oracle (`StageSolver.applyMass`); the
answers to the review items are in "Skeleton: settled details" below. **The plan pauses after
Phase 1**: the owner merges it, and Phase 2 starts only on the owner's word.

Motivation: LeanFEM (`~/Documents/LeanFEM`, depends on SciLean by path) needs implicit time
stepping for `M u' = F(u)` (heat equation, then the momentum equation of Navier–Stokes with
Crank–Nicolson / θ-schemes / BDF2; the pressure constraint, a DAE, is for a later plan). Its gaps S4 (implicit steppers in mass-matrix form with a
stage-solver oracle) and S5 (matrix-free Newton–Krylov) are this plan.

## Binding decisions (owner, 2026-10-16)

- **Problem form: mass-matrix** `M x' = f(t, x)`, `x(t₀) = x₀`, states in `R^[I]`. `M` is a
  matrix-free linear operator `R^[I] → R^[I]` (identity by default), constant in `t` and `x`, and
  **invertible** (owner, 2026-10-19: the identity, an SPD FEM mass matrix or a lumped diagonal
  one). Singular `M` (DAEs) and fully implicit `F(t, x, x') = 0` (IDA style) are out of scope.
- **Methods:** the θ-method (backward Euler `θ = 1`, Crank–Nicolson `θ = ½`, shifted
  `θ = ½ + ε`) with optional Rannacher startup (a given number of backward-Euler half steps);
  SDIRK/ESDIRK, adaptive with embedded estimates (L-stable SDIRK2 with `γ = 1 − 1/√2`, an
  ESDIRK3(2) and an ESDIRK4(3), stiffly accurate, Kennedy–Carpenter); BDF with variable step,
  orders 1–2 (BDF2 is the standard Navier–Stokes integrator). Variable-order BDF1–5 and Radau IIA
  are out of scope (later plan); keep the method type open for them.
- **Solves inside a step: a stage-solver oracle plus adapters.** The core API takes an oracle
  holding the mass operator (`applyMass`) and a matrix-free linear solver for the stage matrix
  `W = M − hγ J(t, x)`: given `hγ`, the point `(t, x)` where
  the Jacobian is frozen, a right-hand side `r` and a tolerance, it returns `δ ≈ W⁻¹ r` and a
  status. The nonlinear stage equations are solved by **simplified Newton** with that oracle (the
  Jacobian frozen per step, as `design.md`'s `SimplifiedNewton`). Adapters build oracles:
  `dense` (a Jacobian oracle `R → R^[I] → R^[I × I]` and the mass operator, assembled once as a
  dense matrix, one LU per step from
  `LinearAlgebra.Direct`, reused across stages and Newton iterations) and `krylov` (a JVP oracle
  `R → R^[I] → R^[I] → R^[I]` and a preconditioner, GMRES from `LinearAlgebra.Iterative` with an
  Eisenstat–Walker forcing term). LeanFEM plugs its own oracle (CG/GMRES with its preconditioner).
  **Newton–Krylov** (`RootFinding`): matrix-free inexact Newton for `F x = 0` with a JVP oracle
  (or a finite-difference JVP from `FinDiff` when none is given), GMRES inner solves, line search.
- **Timing:** written now, launched after the finite differences plan.
- **A public FinDiff JVP (owner, 2026-10-19):** the finite-difference JVP fallback of
  `newtonKrylov` is not a local workaround in `RootFinding`: `FinDiff.Derivatives.jvp` /
  `jvpInPlace` (a directional difference `(∑ₗ wₗ f (x + oₗ h v)) / h`, automatic step
  `machinePrec ^ (1/(p+1)) (1 + ‖x‖)/‖v‖`, reusing a known `f x`) are public FinDiff entry points,
  implemented, proved and tested in `FiniteDifferences`. For this one addition the convention
  "other areas are used, never changed" is overridden.
- **Review of Phase 1 (owner, 2026-10-19):** (A) `M` must be invertible; singular `M` / DAEs
  (`AlgebraicErrorMode`, the `algebraic` mask, `consistentInit`, index-1 theorems, `Theory/DAE.lean`,
  the old Phase 6) move to a later, separate `DAE` plan; the explicit solvers get no mass matrix and
  there is no helper that pre-composes `f` with `M⁻¹`. (B) `M` lives only in the stage-solver oracle:
  the field `StageSolver.applyMass`, no `M` argument in `stepImplicit`, `stepBDF2` and the solvers,
  `StageSolver.dense jac (mass := identity)` assembling the dense `M` from the operator,
  `StageSolver.krylov jvp (mass := identity) …`; the oracle is a separate argument, never a field
  of `ImplicitConfig` (plain data), and Impl definitions that take it are `@[specialize oracle]`.
  (C) the answers to the review items below. (D) states stay `R^[I]`; generalizing the numerical
  areas to vector spaces is a separate, later plan. The plan pauses after Phase 1.

## Scope

1. **Stage solvers and Newton–Krylov**: the oracle type, the `dense` and `krylov` adapters,
   simplified Newton for the stage equations (convergence-rate monitoring `Θ = ‖Δₖ‖/‖Δₖ₋₁‖`,
   divergence and slow-convergence tests, Hairer–Wanner IV.8), `RootFinding.newtonKrylov`.
2. **θ-method**: fixed step, step doubling for an error estimate, Rannacher startup.
3. **SDIRK/ESDIRK adaptive**: tableaus as data (`ImplicitTableau R s`, lower triangular with
   constant diagonal `γ`, explicit first stage for ESDIRK), embedded estimates, the explicit
   solver's elementary step controller (item 8 below), step rejection on Newton failure.
4. **BDF variable step, orders 1–2**: variable-coefficient BDF2 with BDF1 startup, a
   predictor–corrector error estimate, step-ratio limits.
5. **Storage-free and in-place variants** as in the explicit area (`solveImplicitFinal`,
   `…InPlace`, pure variants defined from them), because the target states are FEM vectors.

Out of scope: **singular `M` / DAEs of any index, deferred to a later plan (owner's decision
2026-10-19)**, fully implicit `F(t, x, x') = 0`, variable-order BDF, Radau IIA, Rosenbrock
methods (a later plan; they reuse the oracle with `W` only), IMEX splitting (a later plan; keep
`f` a single function now), time-dependent `M`, automatic Jacobians (LeanAD provides JVPs to
callers; SciLean does not depend on LeanAD).

## Conventions

- **Layout**: the README's rules, checked by `scripts/check_layout.py`. New topic pairs:
  `SciLean/ODE/Implicit.lean` + `ODE/ImplicitSpec.lean` (problem form, methods, solvers,
  entry points; the statements about the methods are in the extra file
  `ODE/ImplicitMethodsSpec.lean`, so that `ImplicitSpec.lean` keeps room for the solver
  statements under 400 lines), `SciLean/RootFinding/NewtonKrylov.lean` +
  `RootFinding/NewtonKrylovSpec.lean`; new types in the areas' `Types.lean` (the plan names them;
  `ODE.Method` stays explicit only). Machine-written code under `ODE/Internal/{Theory,Impl,Spec}/`
  and `RootFinding/Internal/…`, namespaces as the areas use. Umbrella docstrings get the new
  files and the root table its rows. Human files under 400 lines, one-line delegations.
- **Public types are defined in `Types.lean`** with visible fields (structures and inductives),
  never as `abbrev … := Impl.…`; functions may delegate in one line.
- **API style**: function types written in full (no abbreviation for the operator or oracle
  types); methods and tableaus are data; in-place, destination-passing variants for everything
  that runs on large states, with the pure ones defined from them (definitional equality, as
  `cgInPlace_eq`, `solveFinalInPlace_eq`).
- **Machine precision**: every zero test and automatic tolerance is `machinePrec · scale`
  (`RCOps.machinePrec`, `0` at `ℝ`), the scale written in the docstring.
- **Exact arithmetic at `ℝ`**: Spec proves that the Impl at `ℝ` is the Theory step / iteration;
  orders, stability functions and convergence are Theory theorems. Floating-point behaviour and
  measured orders go to Findings and tests.
- **Theory reuses Mathlib and the existing ODE Theory**: `ContractingWith.fixedPoint` (stage
  equations for `hL < 1`), the one-step convergence theorem of the explicit area (discrete
  Grönwall, variable steps), `IsODESolution`, Mathlib's Picard–Lindelöf. For `M` invertible the
  problem is `x' = M⁻¹ f`; theorems for SPD `M` use the `M`-inner product.
- **Other areas are used, never changed**: `LinearAlgebra.Direct` (LU), `LinearAlgebra.Iterative`
  (`gmres`, `cg`), the explicit ODE step control (PI controller, `errorNorm`, initial step),
  `FinDiff` (`Derivatives.jvp` / `jvpInPlace` for the JVP fallback, added by the owner's decision of
  2026-10-19; grid Laplacians in tests). A needed change in another area's public files is a
  `decision`.
- **References**: Hairer–Wanner, *Solving ODEs II* (2nd ed., 1996: IV.6 SDIRK, IV.8 simplified
  Newton and step control, V BDF); Kennedy–Carpenter, *Diagonally implicit Runge–Kutta
  methods for ODEs: a review* (NASA/TM–2016–219173; ESDIRK3(2)4L[2]SA, ESDIRK4(3)6L[2]SA);
  Rannacher, *Finite element solution of diffusion problems with irregular data* (Numer. Math. 43,
  1984); Eisenstat–Walker (SISC 17, 1996; forcing terms); Knoll–Keyes, *Jacobian-free
  Newton–Krylov methods* (JCP 193, 2004); Dembo–Eisenstat–Steihaug (SINUM 19, 1982; inexact
  Newton); Grigorieff (variable-step BDF2 zero stability, ratio `< 1 + √2`); Shampine–Reichelt,
  *The MATLAB ODE suite* (SISC 18, 1997); Ascher–Petzold (1998); Brenan–Campbell–Petzold (1996).
  Cite equation or table numbers in docstrings; citations from memory are marked unchecked.
  Long coefficients (ESDIRK4) are typed from the paper's tables with every digit, cross-checked
  in `plan_values.py` against their order conditions in exact rationals or high precision.
- **Reference values**: SciPy `solve_ivp` (`Radau`, `BDF`) and `scipy.optimize.newton_krylov` for
  ODEs and Newton–Krylov (Robertson and the Hairer–Wanner / Bari stiff test set as ODEs), computed
  in `plan_values.py` (record versions).

## Phase 1: Public API skeleton [done]

Write the public API in the style of `ODE/Types.lean`, `ODE/Basic.lean`,
`LinearAlgebra/Iterative.lean` and their Spec files, and stop for the review:

1. Types (`ODE/Types.lean`, `RootFinding/Types.lean`): `ImplicitTableau R s`, `ImplicitMethod R`
   (`theta θ`, `backwardEuler`, `crankNicolson`, `sdirk2`, `esdirk32`, `esdirk43`, `bdf (maxOrder
   : ℕ)` with `maxOrder ≤ 2` now, `customDIRK`), the stage-solver oracle as a structure with its
   function type in full, `ImplicitConfig R` (tolerances, Newton limits and `κ` for the Newton
   stopping test, Rannacher steps, maximum step ratio), `ImplicitStatus`,
   `ImplicitResult R X` / `ImplicitFinalResult` (with Newton iterations, oracle calls, rejected
   steps), `NewtonKrylov.Config` / `Result`.
2. Entry points (`ODE/Implicit.lean`): `solveImplicit` / `solveImplicitFixed` (`f`, `t₀ t₁ x₀`,
   method, oracle with the mass operator, config), `…Final`, `…FinalInPlace`; `StageSolver.dense`,
   `StageSolver.krylov`. `RootFinding/NewtonKrylov.lean`:
   `newtonKrylov`, `newtonKrylovInPlace`.
3. Statements (`ImplicitSpec.lean`, `NewtonKrylovSpec.lean`), bodies and proofs `sorry` (this
   phase only): one-step formulas at `ℝ`; the stage equation residual theorem
   `‖y − stepSpec‖ ≤ r / (1 − hL)` (`design.md` §5); global error of the θ-method (order 1, order 2
   at `θ = ½`) and of SDIRK/ESDIRK fixed step (their orders, from the order conditions), for `M`
   invertible; every accepted adaptive step is a spec step; order conditions and stiff accuracy
   of the tableaus; stability functions (`R(∞) = 0` for the L-stable methods, `|R(∞)| = 1` for CN);
   BDF2 zero stability for step ratios `< 1 + √2` (`Proof: hard` allowed); Newton–Krylov local
   convergence under the inexact
   Newton condition (`Proof: hard`); `…InPlace_eq` definitional equalities.
4. Docstrings that fix the algorithms (as `cgInPlace`'s): Newton test and rates, error estimate
   per method, step-size formulas, what happens on oracle failure.
5. Findings: open questions for the review (oracle tolerance protocol; whether `M` is passed as an
   operator only or also as data for the dense adapter).

Exit criterion: everything builds with `sorry` only in this phase's bodies and statements; the
layout check passes; the run stops with a `decision` for the owner's review of the API. The review
took place on 2026-10-19 and its changes are applied (below); the plan pauses after Phase 1 until the
owner merges it.

### Phase 1 as built: API at a glance

The skeleton compiles; bodies and proofs are `sorry` as the exit criterion says, except the
definitions listed as "implemented". Layout: `ODE/Implicit.lean` + `ODE/ImplicitSpec.lean` (solver
statements) + `ODE/ImplicitMethodsSpec.lean` (method statements; an extra file so that the two spec
files stay under 400 lines), `RootFinding/NewtonKrylov.lean` + `NewtonKrylovSpec.lean`, Mathlib-only
Theory in `ODE/Internal/Theory/{Implicit,ImplicitStability,BDF}.lean` and
`RootFinding/Internal/Theory/NewtonKrylov.lean`, the tableau data in
`ODE/Internal/Impl/ImplicitTableau.lean`. After the owner's review of 2026-10-19 there are no DAE
declarations (no `Theory/DAE.lean`, no `consistentInit`, no `algebraic` mask) and no solver takes
a mass argument.

*Types* (`ODE/Types.lean`, namespace `ODE`):
- `ImplicitTableau R s`: `a`, `b`, `c`, `bHat` (a DIRK/ESDIRK tableau as data; the diagonal is read
  from `a`).
- `ImplicitMethod R`: `theta θ`, `backwardEuler`, `crankNicolson`, `sdirk2`, `esdirk32`,
  `esdirk43`, `bdf maxOrder`, `customDIRK tableau order`.
- `StageSolver R X σ` (generalization plan, Phase 5; was `StageSolver R I σ`): the oracle `init`,
  `applyMass` (`M v` into a solver-owned `dst`; `M` linear and invertible, applied only through it),
  `jacobian`, `factor`, `solve` (state `σ`).
- `ImplicitConfig R` (tolerances, step bounds, `kmax`, `kappa`, `linearRtol`, `jacobianRate`,
  `keepStep`, `maxStepRatio`, `maxNewtonFailures`, `rannacherSteps`; plain data, no functions).
- `ImplicitStatus`, `ImplicitFinalResult R X`, `ImplicitResult R X` (extends the former by `ts`,
  `xs`; `.final`, `.succeeded`).

*Types* (`RootFinding/Types.lean`, namespace `Roots.NewtonKrylov`): `Config R`, `Status`
(`converged`, `maxIter`, `lineSearchFailed`, `innerSolveFailed`, `stagnated`), `Result R X`.

*Functions* (`ODE/Implicit.lean`, bodies `sorry` unless marked; the oracle is a separate argument,
Phase 2 marks the Impl definitions that take it `@[specialize oracle]`):
- `ImplicitMethod.order`, `stages`, `tableau?`, `hasEmbedded`, `usesRannacher`, `isBDF`
  (implemented), with the coefficients of `theta`, `backwardEuler`, `sdirk2` implemented and the
  ESDIRK arrays `sorry` until Phase 4.
- `stepImplicit f t h x method oracle cfg eta`: one step by simplified Newton (the public one-step
  function, with the Newton tests of its docstring), no `M` argument; `stepBDF2`: one variable-step
  BDF2 step.
- `solveImplicit`, `solveImplicitFixed` (storing `ts`, `xs`); `solveImplicitFinalInPlace`,
  `solveImplicitFixedFinalInPlace` (in place, `sorry`); `solveImplicitFinal`,
  `solveImplicitFixedFinal` (pure, defined from the in-place ones, no `sorry`); none takes `M`.
- `StageSolver.dense jac (mass := identity)` (the mass operator in place; the dense `M` is assembled
  by applying it to the unit vectors once; LU of `M − hγ J` once per `(hγ, J)`),
  `StageSolver.krylov jvp (mass := identity) prec restart maxIter` (GMRES, right preconditioning).
- `RootFinding/NewtonKrylov.lean`: `newtonKrylovInPlace` (`sorry`), `newtonKrylov` (defined from
  it). `FiniteDifferences/Derivatives.lean`: `jvp`, `jvpInPlace` (implemented and proved, the
  decision of 2026-10-19).

*Statements* (`ImplicitMethodsSpec`, `ImplicitSpec`, `NewtonKrylovSpec`, `DerivativesSpec`): `M`
is the oracle's `applyMass` (hypothesis `∀ v dst, oracle.applyMass v dst = M v`, with `M`
invertible where needed). One-step closed forms of the four named tableaus and `stepImplicit` on a
linear problem (`StageSolver.dense` built from the mass operator); order conditions, embedded
orders, stiff accuracy; stability functions and `R(∞)`; BDF2 zero stability; the stage residual
bound; global errors of the θ-method, Crank–Nicolson and DIRK methods; the accepted-step
characterization and the result structure of the solvers; the `…InPlace_eq` equalities (proved by
`rfl`); the Newton–Krylov bookkeeping, monotone residual, first step as an inexact Newton step and
local convergence; the FinDiff `jvp` theorems (proved).

### Skeleton: settled details and the owner's answers

The review items of the skeleton and the owner's answers of 2026-10-19; Phases 2–6 take them as
given.

1. **Oracle tolerance protocol: (a).** `solve st r tol dst` returns `δ` with `‖r − Wδ‖ ≤ tol ‖r‖`,
   relative, in the norm of `X` (generalization plan, Phase 5: `rnorm` of `X`; the Euclidean norm at
   `R^[I]`; `StageSolver.krylov` has no `RNorm` and measures with `√⟪v, v⟫` of `Inner R X`, which
   agrees with `rnorm` at `R^[I]`, products and `Complex64^[I]` over `Float`); a direct solver ignores
   `tol`; the solver passes `tol = cfg.linearRtol` (`10⁻³`) at every Newton iteration, and the Newton
   stopping test `Θ/(1 − Θ) ‖Δ‖ ≤ κ` (`κ = cfg.kappa`, `0.1`) is in the norm of the error test, the
   trailing argument `errNorm : ErrorNorm R X` of the solvers (`ErrorNorm.wrms` by default wherever
   `X` has `HasFlatRepr`, else `normwise`; the same norm serves the error test, the Newton norm and the
   initial step), so `tol` and `κ` are independent. `krylov` maps `tol` to GMRES's `rtol` and
   `atol = 0`. Revisit an Eisenstat–Walker
   forcing term per Newton iteration in Phase 4 only if over-solving is measured.
2. **`M` as operator only: (b).** `M` is the oracle's `applyMass`; `StageSolver.dense` takes the
   mass operator only and assembles the dense `M` by applying it to the unit vectors once; `krylov`
   is operator-only. One source of truth, no `Mmat` argument.
3. *DAE error-control default*: settled by removal (no DAEs in this plan).
4. **Oracle structure: (a).** `StageSolver R X σ` (generalization plan, settled 7; was `StageSolver R I σ`)
   with an explicit state type `σ` and the parts `init`, `jacobian`, `factor`, `solve`, plus `applyMass`;
   the state used linearly, `x` and `r` borrowed, `dst` a solver-owned buffer. The oracle is a separate
   argument of the solvers, never a field of `ImplicitConfig`. The adapters are in
   `ODE/ImplicitAdapters.lean`: `StageSolver.dense` on `X` + `[HasFlatRepr X Rs n]` with the Jacobian oracle
   `R → X → R^[n, n]` typed by the flat length (N25: `nI * 1` at `R^[I]`, `nI * 1 + nJ * 1` at a product;
   no `Complex64^[I]`), and `StageSolver.krylov` on `X` with `[Inner R X] [CopyInto X]`, the iteration limit
   `maxIter : ℕ` explicit (no `10 n` default: `X` has no dimension) and no `RNorm`.
5. *The `algebraic` mask*: settled by removal.
6. **Public `stepImplicit`**: public, as `ODE.step`, without an `M` argument; the unit that
   Phases 3–5 test against the closed forms. A public `stepImplicitError` (gate question 6): no,
   not now.
7. **θ family as a two-stage ESDIRK: (a).** `theta θ` is the ESDIRK with `a = [[0,0],[1−θ,θ]]`,
   `b = (1−θ,θ)`, `c = (0,1)`; one code path serves θ, SDIRK and ESDIRK. A dedicated one-stage θ
   code that reuses `f t x` (FSAL-like) is a possible Phase 3 optimization (it changes counts, not
   values).
8. **Step controller: elementary + `keepStep`.** The explicit solver's elementary controller
   `0.9 · err^(−1/q)` clamped to `[0.2, 10]`, with the `keepStep` dead zone (keep `h` when the ratio
   is in `[1, 1.2]`, so the factorization survives). A PI controller (Gustafsson) only if Phase 4
   shows step-size oscillation on Robertson or Van der Pol, as an option in `ImplicitConfig`.
9. **SDIRK/ESDIRK error filter: as built.** `e = W⁻¹ ∑ᵢ (bᵢ − b̂ᵢ) gᵢ` (Shampine's filter, one
   extra `solve`): no `M⁻¹`, and it damps the stiff components that the raw difference
   overestimates. The identification `W⁻¹ M (x₁ − x̂₁)` is to be checked against Hairer–Wanner IV.8
   when the book is at hand (the docstring marks it unchecked).
10. **Non-stiffly-accurate `customDIRK`:** `stepImplicit` applies `M⁻¹` through the oracle at
    `hγ = 0` (`x₁ = x + ∑ bᵢ M⁻¹ gᵢ`), which is always valid for invertible `M`.
11. **No dense output** in this plan: `x' = M⁻¹ f` would need an oracle solve per evaluation, so
    `ImplicitResult` has no `eval` and no events (continuous extensions of the tableaus: a later
    plan).
12. *`consistentInit`*: settled by removal.
13. **Statuses: separate types.** `ImplicitStatus`: `success`, `maxSteps`, `stepTooSmall`,
    `newtonFailed`, `oracleFailed`. `NewtonKrylov.Status`: `converged`, `maxIter`,
    `lineSearchFailed`, `innerSolveFailed`, `stagnated`; `Roots.Status` is not changed.
14. **The FinDiff `jvp` API (decision of 2026-10-19):** `forward1` stays the default of
    `newtonKrylov`'s fallback (one evaluation per product, the inexact Newton test absorbs the
    error); `cfg` may choose `central2` later. Implemented, proved and tested. Generalization plan,
    Phase 5: `jvp`/`jvpInPlace` are on `X → Y` with vector operations (`Axpy`, `•`); `jvpInPlace` has
    `[RNorm X R] [CopyInto X] [CopyInto Y]` (the step `√ε (1 + ‖x‖)/‖v‖` is in `rnorm`), and the Spec is
    stated at a generic `X`, `Y`.
15. **Initial step: `f t0 x0`.** The initial-step heuristic uses `f t0 x0` as the derivative (exact
    for `M = 1`; for another `M` the first error tests correct it by rejections); it needs no
    oracle call. `M⁻¹ f` through the oracle at `hγ = 0` stays the documented alternative.
16. **Newton–Krylov defaults: keep, check in Phase 2.** `ftol = 6e-6`, `rtol = 0` (SciPy's
    `newton_krylov`), `eta0 = 0.1`, `etaMax = 0.9`, `γ = 0.9`, `α = 2`, a halving line search with
    `c = 10⁻⁴`; the forcing-term and line-search formulas are written from memory
    (Eisenstat–Walker 1994/1996), marked unchecked, and checked against the papers in Phase 2.
    Generalization plan, Phase 5: `newtonKrylov(InPlace)` are on `X` with
    `[AddGroupOps X] [SMul R X] [Axpy R X] [Inner R X] [RNorm X R] [CopyInto X]` (inner GMRES with
    `K := R`, `‖·‖` is `rnorm`). `innerMaxIter` keeps its default `100`; it is taken as given (`0` makes
    the inner solve fail with `innerSolveFailed`), the rule `0 ↦ 10 n` is gone, and
    `NewtonKrylov.Config.ofDim n` is `{ innerMaxIter := 10 * n }`. GMRES measures with `√⟪v, v⟫` while the
    line search uses `rnorm`: their agreement is a hypothesis of the Spec (`hnorm : rnorm v = norm₂ ℝ v`),
    not an instance argument. The body of `newtonKrylovInPlace` is still `sorry`: Phase 2 implements it.
17. ~~**States stay `R^[I]`** (owner, 2026-10-19).~~ **Superseded** by the generalization plan
    (`scilean_reborn_generalization_plan.md`, Phases 1–5): the states `X` of the implicit solvers,
    `StageSolver`, `newtonKrylov` and `jvp` are general vector spaces (`R^[I]`, products `R^[I] × R^[J]`,
    `R^[I, J]`, `Complex64^[I]` over `Float` with `.krylov`), the Spec statements are at a generic `X`
    where they use no norm law, and the Phase 2+ proofs are on that API. What stays at `ℝ^[I]`: the step
    residual bounds `stepImplicit_backwardEuler_residual_le(_one)` (they carry `‖·‖` and
    `M : ℝ^[I] ≃L[ℝ] ℝ^[I]`; prove a general form in `rnorm`, or keep them), and `newtonSystem`.

**`Proof: hard` statements** (the `sorry`s allowed to remain at the end of the plan):
`Theory.ODE.bdf2_zeroStable` (`BDF.lean`; public `bdf2_zeroStable`), `Theory.ODE.dirk_error_le`
(`Implicit.lean`; public `implicitDIRK_error_le`), `Theory.Roots.inexactNewton_local_convergence`
(`RootFinding/Internal/Theory/NewtonKrylov.lean`). The run-level `newtonKrylov_local_convergence`
(`RootFinding/Internal/Spec/NewtonKrylov.lean`, delegated from `NewtonKrylovSpec.lean`) is also
`Proof: hard`; it is a `sorry` in `Internal/Spec` because the Theory module cannot name
`newtonKrylov`: in Phase 2 it is proved from the Theory theorem (the line search accepts `λ = 1`
near the root), which leaves the Theory theorem as the only `sorry` of that area. So the list is
`bdf2_zeroStable`, `dirk_error_le`, `inexactNewton_local_convergence` and the run-level
`newtonKrylov_local_convergence` (the index-1 theorem went with the DAEs).

**`sorry` audit** (Phase 1 exit, against `master`): every new `sorry` is in a body or statement
of this phase — `ODE/Implicit.lean`, `ODE/Internal/Impl/ImplicitTableau.lean` (the ESDIRK
coefficient arrays), `ODE/ImplicitMethodsSpec.lean`, `ODE/ImplicitSpec.lean`,
`RootFinding/NewtonKrylov.lean` (the body), `RootFinding/Internal/Spec/NewtonKrylov.lean`
(statements) — or a `Proof: hard` Theory theorem (the three above); `FiniteDifferences` has none;
`newtonKrylovInPlace_eq`, the `…InPlace_eq` of the solvers and `stage_residual_le` are proved. Every
new theorem has a `Proof:` tag.

**As built after the generalization plan's Phase 5.** Layout: `ODE/Implicit.lean` (solvers),
`ODE/ImplicitAdapters.lean` (`StageSolver.dense`, `StageSolver.krylov`), `ODE/ImplicitSpec.lean`,
`ODE/ImplicitMethodsSpec.lean`, `RootFinding/NewtonKrylov.lean`. Types: `StageSolver R X σ`,
`ImplicitConfig R`, `ImplicitResult R X`; `stepImplicit`, `stepBDF2` and the `solveImplicit*` take a trailing
`errNorm : ErrorNorm R X`; only the in-place and final-state solvers take `[CopyInto X]`. Spec statements at
a generic `X` (`[AddGroupOps X] [SMul ℝ X] [Axpy ℝ X]`, `[Inhabited X]` where `xs[i]!` is read, `[CopyInto X]
[LawfulCopyInto X]` for the `…Final_eq`, explicit `errNorm`): `StageSolver.prepared`, `IsImplicitSolverStep`,
`solveImplicit_accepted`, `_sizes`, `_success_end`, `_ts_strictMono`, `solveImplicitFixed_grid`,
`solveImplicitFinal_eq`, `solveImplicitFixedFinal_eq` (proofs `sorry`); the `…InPlace_eq` are proved at a
general `R`, `X`. At `ℝ^[I]` stay `implicitStage_residual_le` (Theory, any normed `E`), the two step residual
bounds, the global errors of the exact steps (`E` normed) and `stepImplicit_theta_linear` (`ImplicitMethodsSpec`),
as built: it takes the flat Jacobian `Af : ℝ^[nI * 1, nI * 1]` related to `Amat` by `hAf` through
`ofVector ∘ HasFlatRepr.toVector` (a test checks it is satisfiable at `ℝ^[Fin 2]`). Newton–Krylov Spec at a
generic `X` with `hnorm`. The set of `sorry` declarations is the Phase 1 one.

Adjustments to later phases (details the skeleton settled): Phase 2 builds the oracle with the
`applyMass`/`jacobian`/`factor`/`solve` split (owner's decision 2026-10-19: `M` lives only in the
oracle, the solvers have no `M` argument; the dense adapter takes the in-place mass operator and
assembles `M` by applying it to the unit vectors once, then `M − hγ J` once per `(hγ, J)`; every Impl
definition that takes the oracle is `@[specialize oracle]`, `ImplicitConfig` stays plain data;
`krylov` maps `tol` to `rtol`), and `newtonKrylov` as in the docstring of `newtonKrylovInPlace`
(five statuses, halving line search; `‖·‖` is `rnorm` of `X`, the GMRES vectors are `X`, `jvpInPlace`
and the buffers use `CopyInto`, the inner limit is `cfg.innerMaxIter` as given); Phase 4 reuses the elementary controller of the explicit
solver, not a PI controller (PI is item 8); Phase 2 also tidies three public docstrings
(`ODE/Types.lean` near line 262, `ODE/Implicit.lean` near lines 69 and 371)
that still call the questions settled by the owner's answers above "review questions", and
Phase 3 may rename the local matrix `Mmat` in `stepImplicit_theta_linear` (it is that statement's test
matrix, not a second source of truth); Phase 5 implements the BDF2 stage as `stepBDF2` with the
two-step BDF1 startup of the `solveImplicit` docstring; Phase 6 also proves
`newtonKrylov_local_convergence` if it is still open.

## Phase 2: Stage solvers, simplified Newton, Newton–Krylov

Implement the oracle adapters and the nonlinear solvers: `StageSolver.dense` (assemble `M`
from the mass operator once, then `M − hγJ`, LU once per `(h, x)`, reuse), `StageSolver.krylov` (GMRES with right preconditioning,
forcing term), simplified Newton for a generic stage equation `M z − hγ f(t, z) = rhs` with the
`Θ` monitor (`Θ ≥ 1` diverged, predicted residual after `kmax` too large → fail), and
`newtonKrylov` (Eisenstat–Walker choice 2, backtracking line search on `‖F‖`, FD-JVP fallback
by `FinDiff.Derivatives.jvpInPlace` with `forward1` and `fx := some (F x)`, so the product costs one
evaluation of `F` with the step `√machinePrec · (1 + ‖x‖)/‖v‖`; `RootFinding/NewtonKrylov.lean`
imports `FiniteDifferences.Derivatives`). Theory: simplified Newton on a contraction
converges linearly; the residual-to-error bound. Spec: Impl at `ℝ` equals the Theory iteration.
Tests: small dense systems, a 1D Bratu problem with Newton–Krylov vs SciPy `newton_krylov`.
Comparison row `rootfinding.newtonKrylov`.

Exit criterion: the adapters and solvers implemented without `sorry`; their Phase 1 statements
proved (except `Proof: hard`); tests pass.

## Phase 3: θ-method

Implement fixed-step `solveImplicitFixed` for `theta θ` (and `backwardEuler`, `crankNicolson`):
step `M(x₁ − x₀) = h(θ f(t₁, x₁) + (1 − θ) f(t₀, x₀))`, Rannacher startup, step doubling estimate
for the adaptive `solveImplicit`. Theory: step spec as a fixed point, global error order 1 / 2,
`R(z) = (1 + (1−θ)z)/(1 − θz)` and its limits. Spec: transfer. Tests: Dahlquist test at large
`|hλ|`, the 1D heat equation `u' = Δₕ u` (FinDiff Laplacian) and its FEM form `M u' = −K u`
(tridiagonal P1 mass and stiffness matrices written in the test), measured orders 1 and 2, CN
oscillation at rough initial data with and without Rannacher startup (Findings).

Exit criterion: implemented, statements proved, tests and measured orders as stated.

## Phase 4: SDIRK and ESDIRK, adaptive

Implement `sdirk2`, `esdirk32`, `esdirk43` (tableaus, embedded weights), the adaptive driver
(elementary controller and initial step from the explicit area — see Phase 1 item 8 —, rejection
and `h/4` on Newton failure,
Jacobian reuse across steps while Newton converges fast), the fixed-step variant. Theory: order
conditions by `norm_num` on exact rationals (ESDIRK4 coefficients are rationals in
Kennedy–Carpenter), stiff accuracy, stability functions at `∞`, every accepted step is a spec
step. Tests: Robertson (`t₁ = 10¹¹`), Van der Pol `μ = 10³`, HIRES, vs SciPy `Radau`/`BDF`
references; work–precision data in Findings; comparison row `ode.stiff`.

Exit criterion: implemented, statements proved (or `Proof: hard` as allowed), tests pass with
the stated tolerances.

## Phase 5: BDF, variable step, orders 1–2

Implement variable-coefficient BDF2 with BDF1 startup, the predictor (extrapolation) and the
corrector-difference error estimate, step-ratio limit `ω ≤ ωmax < 1 + √2`, Newton per step with
the oracle. Theory: the variable-step BDF2 formula, consistency order 2, zero stability under the
ratio bound (`Proof: hard` allowed). Tests: the stiff set of Phase 4, the heat equation, order
measurement at fixed ratio; comparison with SciPy `BDF`.

Exit criterion: implemented, tests pass, statements proved where not `Proof: hard`.

## Phase 6: Large states, examples, benchmarks, audit

In-place and storage-free variants checked for allocation (as the explicit Phase 5), an example
`Examples` entry for the 2D heat equation with CN and the Krylov adapter (FinDiff 5-point
Laplacian, CG with Jacobi as the oracle), benchmarks against SciPy in Findings, README and
`design.md` §5 updated to the built API, `comparison.json` rows (`ode.stiff`,
`rootfinding.newtonKrylov`) and COMPARISON.md regenerated, the list of remaining `Proof: hard`
statements.

Exit criterion: the area documented and benchmarked; no `sorry` outside `Proof: hard` Theory
theorems; layout check passes.

## Algorithm text: Newton–Krylov

Newton–Krylov for `F x = 0`, in place, from `x0` (Brown–Saad inexact Newton with a
line search; Eisenstat–Walker, *Choosing the forcing terms in an inexact Newton method*, SIAM J.
Sci. Comput. 17 (1996) — the formulas below are from memory and unchecked against the paper).
`F x dst` returns `F x` written into the buffer `dst`, `jvp x v dst` returns `J(x) v` written
into `dst`, and the preconditioner `M r z` returns `M r` written into `z`, as for `gmresInPlace`;
the solver owns all buffers and allocates them once. `‖·‖` is `rnorm` of `X`, `ε` is
`machinePrec`, and `thr = max cfg.ftol (cfg.rtol * ‖F x0‖)`.

**Assumption on `X`.** The method assumes `rnorm v = √⟪v, v⟫` on `X`, i.e. `LawfulRNormInner ℝ X` (at
`ℝ`; at `Float` the analogue): GMRES stops in `√⟪v, v⟫`, the line search and the outer tests use
`rnorm`, and with a different `RNorm` they mix two norms.

**Iteration.** Start with `x₀`, `F₀ = F x₀`, `η₀ = cfg.eta0`. At the iterate `xₖ` with
`rₖ = ‖Fₖ‖`, `Fₖ = F xₖ`:
1. *Stopping.* `rₖ ≤ thr` gives `converged` (also for `k = 0`, with `0` iterations);
   `k = cfg.maxIter` gives `maxIter`.
2. *Inner solve.* `s` solves `J(xₖ) s = -Fₖ` by `LinearAlgebra.gmresInPlace` (with `K := R`) with
   the operator `v ↦ J(xₖ) v`, right-hand side `-Fₖ`, initial guess `0`, right preconditioner `M`,
   restart `cfg.restart`, `atol = 0`, `rtol = ηₖ` and `maxIter = cfg.innerMaxIter` (taken as
   given: Q4): it stops at `‖Fₖ + J(xₖ) s‖ ≤ ηₖ rₖ` (the inexact Newton condition) or at its
   limit. Its `iterations` go to `innerIterations` and its `matvecs` to `jvps`. The direction is
   used if `ρ = ‖Fₖ + J(xₖ) s‖ < rₖ` and `‖s‖ > ε (1 + ‖xₖ‖)` (also when GMRES stopped at its limit
   or with `breakdown`); otherwise the status is `innerSolveFailed` and the result is `xₖ`.
3. *Line search.* Backtracking on `‖F‖` along `s`: the trial step lengths are
   `λ_j = 2 ^ (-j)`, `j = 0, 1, …, cfg.maxBacktracks` (each reduction halves `λ`), with
   `x⁺ = xₖ + λ_j s` (`axpy`) and `F⁺ = F x⁺`. The first `j` with the sufficient-decrease test
   `‖F⁺‖ ≤ (1 - c λ_j (1 - ηₖ)) rₖ`, `c = cfg.decrease` (Eisenstat–Walker 1994), is accepted; a
   rejected trial point is a *backtrack*. A non-finite `‖F⁺‖` fails the test. If `j =
   cfg.maxBacktracks` is rejected the status is `lineSearchFailed` and the result is `xₖ`. Since
   `η < 1` the test at `λ = 1` is the usual `‖F⁺‖ < rₖ` with room for the inexactness of `s`.
4. *Update.* `xₖ₊₁ = x⁺`, `Fₖ₊₁ = F⁺`, `rₖ₊₁ = ‖F⁺‖`, `δ = λ_j ‖s‖`, one more iteration. Then
   the tests in this order: `rₖ₊₁ ≤ thr` → `converged`; `cfg.xtol > 0` and
   `δ ≤ cfg.xtol (1 + ‖xₖ₊₁‖)` → `converged`; `δ ≤ ε (1 + ‖xₖ₊₁‖)` → `stagnated`.
5. *Forcing term*, Eisenstat–Walker choice 2:
   `ηₖ₊₁ = γ (rₖ₊₁ / rₖ) ^ α`, with `γ = cfg.gamma = 0.9` and `α = cfg.alpha = 2`;
   the safeguard against a too fast drop: if `γ ηₖ ^ α > 1/10` then
   `ηₖ₊₁ = max ηₖ₊₁ (γ ηₖ ^ α)`; the oversolving safeguard `ηₖ₊₁ = max ηₖ₊₁ (thr / (2 rₖ₊₁))`;
   and the cap `ηₖ₊₁ = min ηₖ₊₁ cfg.etaMax` (`etaMax < 1`).
   (`rₖ₊₁ > thr ≥ 0`, so no division by zero.)

**Jacobian-vector product.** With `jvp = some J`, `J x v dst` is used as given. With `jvp = none`
the product is the directional difference `FinDiff.Derivatives.jvpInPlace` with `forward1`, the
automatic step `√ε (1 + ‖xₖ‖) / ‖v‖` (the `rnorm` of `X`) and the stored `Fₖ` as `fx`:
`J(xₖ) v ≈ (F (xₖ + h v) - Fₖ) / h`, one evaluation of `F` per product. These evaluations are not
in `evals`, they are the `jvps` (and `jvpInPlace` returns `0` for `v = 0` without evaluating `F`).

**Counts and result.** `Result.x` is the last accepted iterate, `fx = F x`, `residualNorm = ‖F x‖`,
`iterations` the accepted steps, `evals` the evaluations of `F` outside the JVP (`1` at `x0` and
one per trial point), `jvps`, `innerIterations` and `backtracks` as above. Every zero or
size test is relative to the working precision (`≤ ε · scale`, which is an exact zero test at
`ℝ`, where `ε = 0`), and the stopping tolerances are the user's. The solver never panics: all
failures are statuses.

**Buffers.** `x`, `Fₖ`, `s`, `x⁺` and `F⁺`, the three buffers of the finite-difference product
(shifted point, `F x`, output) and those of `gmresInPlace` (the basis of `restart + 1` vectors, the
Hessenberg matrix and the work vectors), allocated once, each filled by `CopyInto.copyInto`; memory
`O(restart · n)`. Cost per iteration: at most `innerMaxIter` JVPs and `maxBacktracks + 1`
evaluations of `F`, and `O(restart · n)` per GMRES step.


## Algorithm text: implicit ODE solvers

The implementer text that used to be in the public docstrings of the implicit ODE solvers, verbatim.

### Module text of `ODE/Implicit.lean`

#### ODE: implicit methods

Problems `M x' = f t x`, `x t0 = x0` on a general state `X` (`[AddGroupOps X] [SMul R X]
[Axpy R X]`, and `[CopyInto X]` for the in-place and final-state solvers), with a constant linear
mass operator `M : X → X` (assumed invertible: the identity, an SPD FEM mass matrix or a lumped
diagonal one), solved by the implicit methods `ImplicitMethod` with a stage-solver oracle
`StageSolver R X σ` (types in `SciLean.ODE.Types`). The adaptive solvers and `stepImplicit`
take the error norm as their trailing argument `errNorm : ErrorNorm R X` (`ODE/ErrorNorm.lean`). `M` lives only in the oracle (`StageSolver.applyMass`): the solvers
have no mass argument, and a plain `x' = f t x` call has no mass anywhere.

* `ImplicitMethod.order`, `stages`, `tableau?`, `hasEmbedded`, `usesRannacher`, `isBDF`: the
  method data; the coefficients are in `ODE/Internal/Impl/ImplicitTableau.lean`.
* `stepImplicit`: one step (the BDF1 step for `bdf`), with simplified Newton for the stages;
  `stepBDF2`: one variable-step BDF2 step.
* `solveImplicit`, `solveImplicitFixed`: adaptive and fixed-step solvers storing `ts`, `xs`.
* `solveImplicitFinal`, `solveImplicitFixedFinal`: final state only (memory `O(state)`), defined
  from `solveImplicitFinalInPlace`, `solveImplicitFixedFinalInPlace` (in-place `f`).
* `StageSolver.dense`, `StageSolver.krylov` (in `ODE/ImplicitAdapters.lean`): the oracle adapters
  (LU of `M - hγ J` on flat storage; GMRES on `v ↦ M v - hγ J v`), both taking the mass operator
  (default: the identity).

The oracle is a separate argument of the solvers, never a field of `ImplicitConfig`, which stays
plain data (it carries literals and must not be specialized). The bodies delegate to
`ODE/Internal/Impl` (`sorry` in this skeleton); there, every definition that takes the oracle
must be `@[specialize oracle]` (the stiff plan's Phase 2; `design.md`, *Closures in structure
arguments*), so that
the oracle's closures are called directly and unboxed at a call site with a known oracle.

#### Algorithms of the solvers

**Steps.** A step from `(t, x)` with step `h` is `stepImplicit` (stages, simplified Newton, its
tests and counts), except for the oracle calls, which follow the reuse rules below, and `η`,
which is carried from step to step (`1` at the start). For `bdf`, see *BDF*.

**Oracle reuse.** `jacobian` is called at `(t, x)` at the start of a step unless the Jacobian is
kept: after an accepted step whose Newton rate `Θ` (the largest last `Θₖ` over its stages, `0`
for a stage that stopped at `k = 0`) is `≤ cfg.jacobianRate`, the next step keeps it; a retry
after an error-test rejection keeps it if it was evaluated at this `(t, x)`. `factor st hγ` is
called only when `hγ` differs from the last `factor`'s (exact comparison of the computed values)
or the Jacobian changed since; with `cfg.keepStep` a proposed step ratio in `[1, keepStep]` keeps
`h`, so a step with a kept Jacobian needs no `factor`.

**Newton or oracle failure** (adaptive): the attempt is rejected, `newtonFailures` counted, `h`
divided by `4`, and the Jacobian re-evaluated at `(t, x)` if the failed attempt used a kept one;
`|h| < cfg.minStep` stops with `stepTooSmall`; `cfg.maxNewtonFailures` consecutive failures stop
with `newtonFailed` (`oracleFailed` if the last was the oracle's `breakdown`).

**Error estimate** `e` of an attempt with result `x₁`, by method:
* `theta`, `backwardEuler`, `crankNicolson`: step doubling. One step of `h` gives `x_F`, two
  steps of `h/2` give `x_H`, the accepted value; `e = (x_H - x_F) / (2ᵖ - 1)`, `p = method.order`
  (the error of `x_H`). The three steps share the Jacobian at `(t, x)`, with two `factor` calls.
* `sdirk2`, `esdirk32`, `esdirk43`, `customDIRK` with `bHat`: the embedded estimate, filtered:
  `e = W⁻¹ ∑ᵢ (bᵢ - b̂ᵢ) gᵢ` with the `W = M - hγ J` of the last implicit stage (one extra
  `solve`). This is `W⁻¹ M (x₁ - x̂₁)`, Shampine's filter (Hairer–Wanner IV.8 (8.19)–(8.20);
  unchecked): it needs no `M⁻¹`, and it damps the stiff components
  that the raw `x₁ - x̂₁` overestimates (`sdirk2`'s `b̂` is not L-stable). Recommended over the
  raw estimate, which needs `M⁻¹`. A `customDIRK` without `bHat` uses step doubling.
* `bdf`: the predictor–corrector difference times the variable-step constant (*BDF*).
The error norm is the argument `errNorm : ErrorNorm R X` (default `ErrorNorm.Default.norm`:
`wrms`, for a state with flat storage only; other states pass e.g. `ErrorNorm.normwise`), with the tolerances `cfg.rtol`,
`cfg.atol`: `err = errNorm.eval cfg.rtol cfg.atol x x₁ e`, as `errorNorm` of the explicit solvers.
An attempt is accepted iff `err ≤ 1`.

**Step size.** The explicit solver's elementary controller (`ODE.solve`, not PI; a PI controller
is a review question): `h_new = h · min(clamp(0.9 · err^(-1/q), 0.2, 10), cfg.maxStepRatio)`,
the factor `10` (before the cap) for `err = 0` and at most `1` after a rejection; then a factor in
`[1, keepStep]` becomes `1`, `|h_new|` is capped by `cfg.maxStep` if positive, and a step that
would pass `t1` ends exactly at `t1`. `q = p` with an embedded estimate, `p + 1` with step
doubling, and `k + 1` for BDFk.

**Initial step.** `cfg.initStep`, or for `0` the heuristic of `ODE.solve` (SciPy's
`select_initial_step`, with `q`) applied to `f t0 x0` as the derivative, in the error norm `errNorm`
(two extra evaluations of `f`). The choice is `f t0 x0`, not `M⁻¹ f t0 x0`: it is exact for
`M = 1`; for another `M` it is off by the scale of `M`, which the first error tests correct by
rejections, and it needs no oracle call (owner's decision 2026-10-19; `M⁻¹ f` through the oracle
at `hγ = 0` is valid for invertible `M` and stays the alternative).

**Rannacher startup** (`theta`, `backwardEuler`, `crankNicolson`; `m = cfg.rannacherSteps`).
Fixed step: each of the first `min m steps` steps of size `h` is replaced by two backward Euler
steps of size `h/2`, so the grid `t0 + n h` is kept and the half-step points are not stored.
Adaptive: each of the first `m` accepted steps is two backward Euler steps of `h/2` with the
step-doubling estimate of backward Euler (`p = 1`, `q = 2`).

**BDF** (`bdf k`, order `min (max k 1) 2`). With `hₙ = tₙ₊₁ - tₙ` and `ω = hₙ / hₙ₋₁`, the
variable-step BDF2 is `M ((1 + 2ω)/(1 + ω) xₙ₊₁ - (1 + ω) xₙ + ω²/(1 + ω) xₙ₋₁) = hₙ f tₙ₊₁ xₙ₊₁`
(Hairer–Wanner III.5; unchecked), i.e. one stage `M z = γ hₙ f tₙ₊₁ (xₙ + z) + ω²/(1 + 2ω) ·
M (xₙ - xₙ₋₁)` for `z = xₙ₊₁ - xₙ`, `γ = (1 + ω)/(1 + 2ω)`, solved by the Newton iteration of
`stepImplicit` from the predictor (`stepBDF2`). Startup: BDF1 steps (`stepImplicit`, from
`z⁰ = 0`) for the first step, estimated by step doubling (no history), and the second, estimated
with the linear predictor `xᵖ = xₙ + ω (xₙ - xₙ₋₁)`, `e = -ω (xₙ₊₁ - xᵖ)`; then BDF2 with the
quadratic predictor through `xₙ₋₂, xₙ₋₁, xₙ` and `e = -A hₙ³ / (Π - A hₙ³) · (xₙ₊₁ - xᵖ)`,
`A = (1 + ω)² / (ω (1 + 2ω))`,
`Π = hₙ (hₙ + hₙ₋₁) (hₙ + hₙ₋₁ + hₙ₋₂)` (`-2/7` at constant steps: the leading local errors of
corrector and predictor, by Milne's device). The ratio is limited by `ω ≤ ωmax = cfg.maxStepRatio`,
which must be `< 1 + √2` for zero stability (Grigorieff); a rejection or Newton failure keeps the
history and only changes `hₙ`.

**Statuses and counts.** `success` at `t1` (also for `t0 = t1`, with no step); `maxSteps` after
`cfg.maxSteps` attempts (accepted, rejected and failed in Newton); `stepTooSmall`, `newtonFailed`,
`oracleFailed` as above. `steps` the accepted steps, `rejected` the error-test rejections,
`newtonFailures` the failed attempts; `newtonIters`, `jacobians`, `factorizations`, `solves`
(Newton, filter and `M⁻¹` solves) and `evals` (as in `stepImplicit`, plus the initial step's)
over all attempts and the step-doubling substeps.

### `stepImplicit`

One step of `method` from `(t, x)` with step `h` for `M x' = f t x`, with the oracle `oracle`
(started from `oracle.init`) and the Newton options of `cfg`; for `bdf` it is the BDF1 step,
backward Euler (the variable-step BDF2 step needs the history, kept by the solvers). Returns
`(res, η)`: `res` is the step as an `ImplicitFinalResult` (`t + h` and `x₁`, status `success`,
`steps = 1`; on failure `t` and `x` unchanged, status `newtonFailed` or `oracleFailed`,
`steps = 0`, `newtonFailures = 1`; `rejected = 0`: there is no error test here), and `η` the last
Newton rate estimate, to pass as `eta` to the next step (`eta = 1` for a first step).

`M` is applied only through `oracle.applyMass`: in the Newton residual, in the recovery of the
`gᵢ` and in the error filter. The oracle is an argument, not a field of `cfg`; the stiff plan's Phase 2 marks the
Impl definition `@[specialize oracle]`. The error norm `errNorm` is used in the Newton iteration
only (below); there is no error test in a single step.

**Stages** (tableau `(a, b, c)` of `method.tableau?`), with `gⱼ = h f (t + cⱼ h) (x + zⱼ)`, the
Z-form `M zᵢ = ∑ⱼ≤ᵢ aᵢⱼ gⱼ` (Hairer–Wanner IV.8 (8.2a); unchecked), for `i = 0, …, s - 1`:
* `aᵢᵢ = 0` (only `i = 0`, the explicit first stage of an ESDIRK): `z₀ = 0`, `g₀ = h f t x`;
* `aᵢᵢ ≠ 0`: `zᵢ` by simplified Newton (below), then `gᵢ = (M zᵢ - ∑ⱼ<ᵢ aᵢⱼ gⱼ) / aᵢᵢ` from the
  stage equation, by one application of `M` (`oracle.applyMass`) and without evaluating `f` at the converged stage
  (an evaluation would amplify the Newton error by `‖h J‖`; Hairer–Wanner IV.8, unchecked).

**Update.** A stiffly accurate tableau (`b` equal to the last row of `a`) gives
`x₁ = x + zₛ₋₁`. Otherwise, if every `aᵢᵢ ≠ 0`, `x₁ = x + ∑ᵢ dᵢ zᵢ` with `dᵀ = bᵀ a⁻¹`
(Hairer–Wanner IV.8 (8.2b); unchecked), which needs no solve with `M`. A tableau that is neither
(an ESDIRK that is not stiffly accurate, only possible for `customDIRK`) needs
`x₁ = x + ∑ᵢ bᵢ M⁻¹ gᵢ`: the step applies `M⁻¹` by the oracle at `hγ = 0` (`factor st 0`, then
one `solve` per `gᵢ`), which is valid since `M` is invertible (a `breakdown` of the oracle ends
in `oracleFailed`).

**Oracle calls.** `jacobian st t x` once, at the start of the step. `factor st (h aᵢᵢ)` at the
first implicit stage and again at a stage whose `aᵢᵢ` differs from the previous implicit stage's
(once per step for SDIRK, ESDIRK and the θ family); a `breakdown` ends the step with
`oracleFailed`. Every `solve` gets the tolerance `cfg.linearRtol` (relative, as in
`StageSolver`) and a solver-owned buffer.

**Simplified Newton for stage `i`** (Hairer–Wanner IV.8; equation numbers unchecked). With the
residual `ρ(z) = ∑ⱼ<ᵢ aᵢⱼ gⱼ + aᵢᵢ h f (t + cᵢ h) (x + z) - M z` and the frozen
`W = M - h aᵢᵢ J`, iteration `k = 0, 1, …` solves `W Δₖ = ρ(zₖ)` by `solve` and sets
`zₖ₊₁ = zₖ + Δₖ`: one evaluation of `f`, one application of `M` (`oracle.applyMass`) and one `solve` per iteration. A
`solve` with `maxIter` still gives `Δₖ`; with `breakdown` the step ends with `oracleFailed`.
* Start: `z⁰ = (cᵢ / cⱼ) zⱼ` for the last earlier stage `j` with `cⱼ ≠ 0` (extrapolation linear
  in `c` through `z = 0` at `c = 0`), else `z⁰ = 0`.
* Norm: `‖v‖ := errNorm.eval cfg.rtol cfg.atol x x v`, with the scale of the state at the start of
  the step (`atol + rtol |xₗ|` for `wrms`; the scale must be positive, which is the caller's, e.g.
  `atol > 0`).
* Rate: for `k ≥ 1`, `Θₖ = ‖Δₖ‖ / ‖Δₖ₋₁‖` and `ηₖ = Θₖ / (1 - Θₖ)`; for `k = 0`,
  `η₀ = max(η', machinePrec) ^ 0.8`, where `η'` is the last `η` of the previous implicit stage, or
  `eta` for the first one (`radau5`'s `faccon`).
* Tests after iteration `k`, in this order:
  1. `‖Δₖ‖ ≤ machinePrec · ‖x + zₖ₊₁‖` (the increment is at the rounding level of the stage
     value): converged, `zᵢ = zₖ₊₁`;
  2. `k ≥ 1` and `Θₖ ≥ 1`: diverged, failure;
  3. `ηₖ ‖Δₖ‖ ≤ cfg.kappa`: converged, `zᵢ = zₖ₊₁`;
  4. `k ≥ 1` and `Θₖ ^ (kmax - 1 - k) / (1 - Θₖ) · ‖Δₖ‖ > cfg.kappa`: too slow, failure.
     After iteration `k` there are `kmax - 1 - k` iterations left, which shrink the increment
     to about `Θₖ ^ (kmax - 1 - k) · ‖Δₖ‖`; divided by `1 - Θₖ` it still exceeds `κ`. This is
     `radau5`'s `faccon · θ^(nit-1-newt) · dyno ≥ fnewt` with its 1-based `newt = k + 1`.
     `k` is 0-based here, so the exponent is one less than in the 1-based
     `Θₖ ^ (kmax - k)` of Hairer–Wanner IV.8 (unchecked);
  5. `k + 1 = cfg.kmax`: failure.
  Every failure ends the step with `newtonFailed`.
* Zero tests: test 1 is the `machinePrec · scale` test (at `ℝ`, `Δₖ = 0`). `Θₖ` divides by
  `‖Δₖ₋₁‖ > 0`, since test 1 or 3 would have stopped at `k - 1` (`kappa > 0`), and `ηₖ` by
  `1 - Θₖ > 0` after test 2. The tests `aᵢᵢ = 0`, `cⱼ = 0`, equal diagonal entries and stiff
  accuracy are exact on the tableau data, by design.

**Counts.** `newtonIters` the iterations of all stages; `jacobians = 1`; `factorizations` the
`factor` calls; `solves` the `solve` calls; `evals` the evaluations of `f` (one per Newton
iteration, plus `g₀` of an explicit first stage). Applications of `M` are not counted.

### `stepBDF2`

One variable-step BDF2 step (*Algorithms*, BDF) from `x` at `t` with step `h`, ratio
`ω = h / hₙ₋₁` and previous value `xp` at `t - h / ω`: the stage
`M z = γ h f (t + h) (x + z) + ω²/(1 + 2ω) M (x - xp)`, `γ = (1 + ω)/(1 + 2ω)`, `M` applied only
through `oracle.applyMass` (as in `stepImplicit`), by the simplified
Newton iteration of `stepImplicit` (its norm, rates, tests, failures and counts) started from the
predictor, `z⁰ = xpred - x`; `jacobian st t x` once and `factor st (h γ)` once. Returns
`(res, η)` as `stepImplicit`, with `res.x = x + z` on success.

### `solveImplicitFinalInPlace`

Adaptive final-state solve of `M x' = f t x`, `x t0 = x0` from `t0` to `t1` (`t1 < t0`
integrates backwards), in place: `f t x dst` returns `f t x` written into the solver-owned buffer
`dst` (`CopyInto.copyInto`). `M` is applied only through `oracle.applyMass`, in the Newton residual, in the recovery of
the `gᵢ` and in the error filter. The buffers (the state, from the consumed `x0`; per stage `zᵢ` and
`gᵢ`; the Newton residual and increment; the error estimate; the BDF history or the step-doubling
results) are allocated once: memory `O(s · n)` plus the oracle's state, whatever the number of
steps. Steps, error estimates (step doubling for `theta`, `backwardEuler`, `crankNicolson`; the
filtered embedded estimate for `sdirk2`, `esdirk32`, `esdirk43`, `customDIRK` with `bHat`; the
predictor–corrector difference for `bdf`), step-size control, initial step, Rannacher startup,
Newton failures, Jacobian reuse, statuses and counts: module docstring, *Algorithms*, with the
error test, the Newton norm and the initial step in the error norm `errNorm`. The oracle is an
argument; the Impl definition is `@[specialize oracle]` (the stiff plan's Phase 2).

### `solveImplicitFixedFinalInPlace`

`steps` equal steps of `h = (t1 - t0) / steps` in place, buffers as in
`solveImplicitFinalInPlace`; no error estimate, so no error test, but the Newton norm is
`errNorm`. Each step is `stepImplicit` with the oracle reuse
rules (*Algorithms*), `bdf` is BDF1 for the first step and BDF2 with `ω = 1` after (if
`maxOrder ≥ 2`), and Rannacher startup keeps the grid. A Newton or oracle failure, after one retry
with a fresh Jacobian if it was reused, stops at the last node with `newtonFailed` or
`oracleFailed`; otherwise the status is `success`. `steps = 0` returns `x0` at `t0`.

### `solveImplicit`

Adaptive solve storing the accepted points: the same steps, status and counts as
`solveImplicitFinal`, with `ts` (`t0` first, `t1` last on success) and `xs` the states there.
There is no dense output in this plan (`x' = M⁻¹ f t x` would need an oracle solve per
evaluation).

### `solveImplicitFixed`

Fixed-step solve storing every grid node `tₙ = t0 + n h` in `ts` and `xs` (not the Rannacher
half-step points): the same steps as `solveImplicitFixedFinal`; no dense output.

### Module text of `ODE/ImplicitAdapters.lean`

#### ODE: stage-solver adapters

The two oracles `StageSolver` (types in `SciLean.ODE.Types`) for the implicit solvers of
`SciLean.ODE.Implicit`, on a general state `X`:

* `StageSolver.dense`: LU of `W = M - hγ J` on the flat components of the state, for any `X` with
  flat storage `[HasFlatRepr X Rs n]`.
* `StageSolver.krylov`: matrix-free GMRES on `v ↦ M v - hγ J v`, for any `X` with the binders of
  GMRES (`[Inner R X]`), with the iteration limit `maxIter` explicit.

Both take the mass operator `mass` (default: the identity), which is also the oracle's
`applyMass`, so that `M` has one source of truth. The bodies are `sorry`: they are the stiff
plan's Phases 2+.

**The choice of `.dense` on flat storage.** A dense matrix needs an indexing of the components,
and `HasFlatRepr` is exactly that (the same hypothesis as `ErrorNorm.wrms` and the finite-difference
Jacobians); it covers product states (a coupled position/velocity system with a Jacobian) and
`R^[I, J]`. `Complex64^[I]` has no `HasFlatRepr` and a complex LU is out of scope, so it needs
`.krylov`. The Jacobian is typed by the flat length `n`: `HasFlatRepr` of `R^[I]` has `n = nI`, of
`R^[I, J]` `nI * nJ` and of a product `nI + nJ`, so at a generic `I` it is `R^[nI, nI]`.

### `StageSolver.dense`

The **dense** stage solver, on any state with flat storage `[HasFlatRepr X Rs n]` (module
docstring: the Jacobian is typed by the flat length, `nI` at `R^[I]`). `jac t x` is the Jacobian `∂f/∂x (t, x)` in the flat components, `R^[n, n]`; `mass v dst`
writes `M v` into `dst` (in place, default: the identity), which is also the oracle's `applyMass`,
so `M` has one source of truth. The dense `M` is assembled by applying `mass` to the unit vectors
(`HasFlatRepr.fromVector`) once, at the first `factor`. State: the last Jacobian, the assembled `M`
and the factorization of the last `factor`. `jacobian st t x` stores `jac t x` and drops the
factorization. `factor st hγ` assembles `W = M - hγ J` and factors it once by
`LinearAlgebra.LU.factor` on `Fin n`: `converged` with the factorization stored, or `breakdown` when
`LU.factor` returns `none`, a tiny pivot (exactly singular `W` at `ℝ`,
`|pivot| ≤ machinePrec · ‖W‖` at `Float`). `solve st r tol dst` is
`LinearAlgebra.LU.solve` on the stored factorization, between the flat vector
`HasFlatRepr.toVector r` and the result written back into `dst`, status `converged`; `tol` is
ignored (the solve is direct); without a factorization it returns `dst` unchanged with `breakdown`.
The factorization is reused by every stage and Newton iteration until the next `jacobian` or
`factor`.

### `StageSolver.krylov`

The **Krylov** (matrix-free) stage solver, in place, on any `X` with the binders of GMRES
(`[Inner R X]`: the Krylov scalar is the real `R`). `jvp t x v dst` writes `J(t, x) v` into `dst`,
`mass v dst` writes `M v` (default: the identity; it is also the oracle's `applyMass`), and the
right preconditioner `prec t x hγ r z` writes `P r ≈ W⁻¹ r` into `z` (default: none). State: the
frozen point `(t, x)` (a copy of `x`, by `CopyInto.copyInto`) and the last `hγ`; `jacobian st t x`
records the point, `factor st hγ` records `hγ` and returns `converged` (nothing is factored; a
preconditioner that factors would do so here). `solve st r tol dst` is
`LinearAlgebra.gmresInPlace` with right preconditioning for `W δ = r`, `W v = M v - hγ J(t, x) v`
(one scratch vector), zero initial guess, `restart`, the iteration limit `maxIter` (explicit: the
dimension of `X` is not known here, so there is no default; at `R^[I]` `10 * nI` is customary) and
the **tolerance mapping** `rtol := tol`, `atol := 0`: GMRES stops at `‖r - W δ‖ ≤ tol ‖r‖` in the
Hilbert norm `√⟪v, v⟫` of `Inner R X`, which is the contract of `StageSolver.solve` when it agrees
with `rnorm`: the method assumes `rnorm v = √⟪v, v⟫` on `X`, i.e. `LawfulRNormInner ℝ X` (at `ℝ`; at
`Float` the analogue), which holds at `R^[I]`, products and `Complex64^[I]` over `Float`. No `RNorm`
binder is needed here, but with a different `RNorm` on `X` the solver's `tol` is measured in another
norm than the solver's own error tests. The forcing is therefore the solver's
`tol ≤ cfg.linearRtol`; an Eisenstat–Walker choice per Newton iteration would be a smaller `tol`
passed by the solver. GMRES's status (`converged`, `maxIter`, `breakdown`) is returned as is.

### `ImplicitTableau` (`ODE/Types.lean`)

A diagonally implicit Runge–Kutta tableau with `s` stages, as data (like `Tableau`). With
`kᵢ = f (t + cᵢ h) (x + zᵢ)`, the stages in the mass-matrix Z-form are `M zᵢ = h ∑ⱼ≤ᵢ aᵢⱼ kⱼ`
(Hairer–Wanner IV.8; unchecked), solved for `i = 0, …, s - 1`: a nonlinear system with matrix
`M - h aᵢᵢ J` if `aᵢᵢ ≠ 0`; only the first stage may have `a₀₀ = 0` (explicit, `z₀ = 0`). The
diagonal is read from `a` (no `γ` field, which would duplicate it): SDIRK has `aᵢᵢ = γ`, ESDIRK
`a₀₀ = 0` and `aᵢᵢ = γ` after; for a general DIRK the solver refactors `W` whenever `aᵢᵢ` changes.
A **stiffly accurate** tableau (`bᵢ = aₛ₋₁,ᵢ`) has the step `x₁ = x + zₛ₋₁`, with no solve with
`M`; any other tableau needs an invertible `a`, and `x₁ = x + ∑ᵢ dᵢ zᵢ` with `dᵀ = bᵀ a⁻¹`. The
evaluation of the embedded estimate `h ∑ᵢ (bᵢ - b̂ᵢ) M⁻¹ kᵢ` is fixed in `solveImplicit`.

### `ImplicitMethod` (`ODE/Types.lean`)

Implicit methods for `solveImplicit` and `solveImplicitFixed`. "Stages" counts the nonlinear
systems per step. The family is open for variable-order BDF and Radau IIA (a later plan).

### `StageSolver` (`ODE/Types.lean`)

The **stage-solver oracle**: a linear solver for `W = M - hγ J` with `J ≈ ∂f/∂x (t, x)` frozen
at a point `(t, x)`, threading a state `σ` (Jacobian, factorization, preconditioner). The mass
operator `M` (linear and invertible) and the Jacobian (or JVP) of `f` are part of the oracle, so
`M` has one source of truth: the solver applies `M` only through `applyMass`. The preparation is split in two
so that work is reused (Hairer–Wanner IV.8): `jacobian` at most once per step, kept across steps
while Newton converges fast (`ImplicitConfig.jacobianRate`); `factor` once per step (per
distinct `aᵢᵢ` of a general DIRK) and when `h` changes, so a dense adapter does one LU per
`(hγ, t, x)`, reused across stages and Newton iterations; `solve` once per Newton iteration.

**Ownership.** The state is used linearly: `jacobian` and `factor` consume the state they get
(the solver keeps no other reference), so the oracle may update it in place; `init` is the state
before the first call. `x` and `r` are borrowed (copy `x` to keep it). `dst` is a solver-owned
buffer whose entries on entry are not read (the initial guess is `0`); `solve` writes `δ` into it
and returns it, as does `applyMass`. `solve` and `applyMass` only read the state.

**Tolerance.** `solve st r tol dst` returns `δ` with `rnorm (r - W δ) ≤ tol * rnorm r`, a relative
residual in the norm of `X` (a forcing term, as `rtol` of `gmres`; the Krylov adapter measures
`√⟪v, v⟫`, which is the same at `R^[I]`, products and `Complex64^[I]`); a direct solver may ignore
`tol`. The solver passes `tol ≤ ImplicitConfig.linearRtol`.

**Status** (`LinearAlgebra.Status`): `converged` when the bound holds; `maxIter` when an
iterative oracle stopped early (`δ` is still used; the Newton rate test catches poor
corrections); `breakdown` when `W` is singular (`factor`) or the solve failed: a Newton failure,
the step is retried with a smaller `h`.

### `ImplicitConfig` (`ODE/Types.lean`)

Tolerances, step bounds, Newton limits and options of the implicit solvers. A step is
accepted when the error norm (`ErrorNorm`, argument `errNorm` of the solvers) is `≤ 1`.

### `ImplicitMethod.theta`

The θ-method `M (x₁ - x₀) = h (θ f t₁ x₁ + (1 - θ) f t₀ x₀)`, `θ ∈ (0, 1]`: one implicit
  stage (an ESDIRK with explicit first stage, stiffly accurate); order 1, 2 at `θ = ½`; A-stable
  for `θ ≥ ½`, `R(∞) = -(1 - θ)/θ`, L-stable only at `θ = 1`; error estimate by step doubling.

### `ImplicitMethod.crankNicolson`

Crank–Nicolson, `theta ½`: order 2, one implicit stage, stiffly accurate, A-stable but not
  L-stable (`|R(∞)| = 1`; see `rannacherSteps`); error estimate by step doubling.

### `ImplicitMethod.esdirk32`

Kennedy–Carpenter ESDIRK3(2)4L[2]SA (NASA/TM–2016–219173; unchecked): order 3, four stages
  (an explicit first stage and three implicit ones with `γ ≈ 0.4358665215`), stage order 2,
  stiffly accurate, L-stable; embedded order 2.

### `ImplicitMethod.esdirk43`

Kennedy–Carpenter ESDIRK4(3)6L[2]SA (unchecked): order 4, six stages (explicit first, five
  implicit with `γ = 1/4`), stage order 2, stiffly accurate, L-stable; embedded order 3.

### `ImplicitMethod.bdf`

Variable-step BDF of order at most `maxOrder`: BDF1 for the first step, then the
  variable-coefficient BDF2 if `maxOrder ≥ 2`. Multistep, one implicit stage per step; stiff
  accuracy does not apply, but the new value solves the corrector equation; L-stable (`R(∞) = 0`). Error estimate from the difference of
  the corrector and the extrapolation predictor; step ratios below `1 + √2` (`maxStepRatio`).
  Orders 1–2 for now: `0` acts as `1`, values above `2` as `2` (until BDF3–5 are added).

### `ImplicitMethod.customDIRK`

A user-supplied tableau with `s` stages and the given order; the embedded solution, if
  any, has order `order - 1`. Stiffness properties are the tableau's; it must be stiffly
  accurate or have an invertible `a`; a tableau that is neither applies `M⁻¹` through the oracle
  at `hγ = 0`, which is valid since `M` is invertible.

### `ImplicitConfig.kappa`

The `κ` of the Newton stopping test `Θ/(1 - Θ) ‖Δₖ‖ ≤ κ`, in the error norm, with the rate
  `Θ = ‖Δₖ‖/‖Δₖ₋₁‖` (Hairer–Wanner IV.8 recommend `κ` between `10⁻²` and `10⁻¹`).

### `ImplicitConfig.jacobianRate`

Keep the Jacobian for the next step after an accepted step whose Newton rate was
  `Θ ≤ jacobianRate` (as `radau5`); a negative value evaluates it at every step.

### `ImplicitConfig.keepStep`

When the proposed step ratio `h_new / h` lies in `[1, keepStep]`, keep `h`, so that the
  factorization can be reused (`radau5`'s `1.2`); `1` disables this.

### `ImplicitConfig.maxStepRatio`

Largest step ratio `h_new / h`. BDF2 is zero stable only for ratios `< 1 + √2`
  (Grigorieff), so with `bdf` this must stay below `1 + √2`; the solver does not clip it.
