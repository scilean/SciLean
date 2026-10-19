# SciLeanReborn: implicit ODE solvers, DAEs in mass-matrix form, Newton–Krylov

Workflow-allowed-paths: SciLeanReborn/, SciLeanReborn.lean, SciLeanRebornTests/, SciLeanRebornTests.lean, README.md, COMPARISON.md, comparison.json, docs/, scripts/, ai/notes/
Workflow-allowed-escapes: sorry

## Status

Written 2026-10-16. Starts from `master` **after the finite differences plan is merged** (do not
launch while `scilean_reborn_findiff_plan.md` is unfinished; Phases 3, 6 and 7 use its grid
operators). Owner decisions of 2026-10-16 are binding (below). The plan adds the `ode.stiff`
area announced in `ODE/Types.lean` ("implicit methods … will get a separate entry point with its
own method type") and in `design.md` §5 (`BackwardEuler NL`, `SDIRK2 NL`, `SimplifiedNewton`),
extended to mass-matrix problems and semi-explicit DAEs, plus matrix-free Newton–Krylov in
`RootFinding`. Phase 1 writes the public API as a skeleton and **stops for the owner's review**
(a `decision`); Phases 2–7 fill it in.

Motivation: LeanFEM (`~/Documents/LeanFEM`, depends on SciLeanReborn by path) needs implicit time
stepping for `M u' = F(u)` (heat equation, then unsteady Stokes and Navier–Stokes with
Crank–Nicolson / θ-schemes / BDF2). Its gaps S4 (implicit steppers in mass-matrix form with a
stage-solver oracle) and S5 (matrix-free Newton–Krylov) are this plan.

## Binding decisions (owner, 2026-10-16)

- **Problem form: mass-matrix** `M x' = f(t, x)`, `x(t₀) = x₀`, states in `R^[I]`. `M` is a
  matrix-free linear operator `R^[I] → R^[I]` (identity by default), constant in `t` and `x`.
  Singular `M` gives semi-explicit DAEs: index 1 is supported with theorems (as named statements
  where the proof is hard, below); index 2 of Stokes type (`M = diag(M_u, 0)`, constraint
  `B u = 0`) is allowed, tested and documented, without convergence theorems. Fully implicit
  `F(t, x, x') = 0` (IDA style) is out of scope.
- **Methods:** the θ-method (backward Euler `θ = 1`, Crank–Nicolson `θ = ½`, shifted
  `θ = ½ + ε`) with optional Rannacher startup (a given number of backward-Euler half steps);
  SDIRK/ESDIRK, adaptive with embedded estimates (L-stable SDIRK2 with `γ = 1 − 1/√2`, an
  ESDIRK3(2) and an ESDIRK4(3), stiffly accurate, Kennedy–Carpenter); BDF with variable step,
  orders 1–2 (BDF2 is the standard Navier–Stokes integrator). Variable-order BDF1–5 and Radau IIA
  are out of scope (later plan); keep the method type open for them.
- **Solves inside a step: a stage-solver oracle plus adapters.** The core API takes a matrix-free
  linear solver for the stage matrix `W = M − hγ J(t, x)`: given `hγ`, the point `(t, x)` where
  the Jacobian is frozen, a right-hand side `r` and a tolerance, it returns `δ ≈ W⁻¹ r` and a
  status. The nonlinear stage equations are solved by **simplified Newton** with that oracle (the
  Jacobian frozen per step, as `design.md`'s `SimplifiedNewton`). Adapters build oracles:
  `dense` (a Jacobian oracle `R → R^[I] → R^[I × I]`, the matrix `M` dense, one LU per step from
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

## Scope

1. **Stage solvers and Newton–Krylov**: the oracle type, the `dense` and `krylov` adapters,
   simplified Newton for the stage equations (convergence-rate monitoring `Θ = ‖Δₖ‖/‖Δₖ₋₁‖`,
   divergence and slow-convergence tests, Hairer–Wanner IV.8), `RootFinding.newtonKrylov`.
2. **θ-method**: fixed step, step doubling for an error estimate, Rannacher startup.
3. **SDIRK/ESDIRK adaptive**: tableaus as data (`ImplicitTableau R s`, lower triangular with
   constant diagonal `γ`, explicit first stage for ESDIRK), embedded estimates, PI step control
   reused from the explicit solver, step rejection on Newton failure.
4. **BDF variable step, orders 1–2**: variable-coefficient BDF2 with BDF1 startup, a
   predictor–corrector error estimate, step-ratio limits.
5. **DAEs**: singular `M`; consistent initialization for semi-explicit index 1 (solve the
   algebraic equations for the algebraic components); error control that excludes or scales the
   algebraic components (an `algebraic` component mask, as `ode15s`'s `MassSingular`); the
   Stokes-type index-2 case documented and tested.
6. **Storage-free and in-place variants** as in the explicit area (`solveImplicitFinal`,
   `…InPlace`, pure variants defined from them), because the target states are FEM vectors.

Out of scope: fully implicit DAEs, index ≥ 2 theorems, variable-order BDF, Radau IIA, Rosenbrock
methods (a later plan; they reuse the oracle with `W` only), IMEX splitting (a later plan; keep
`f` a single function now), time-dependent `M`, automatic Jacobians (LeanAD provides JVPs to
callers; SciLeanReborn does not depend on LeanAD).

## Conventions

- **Layout**: the README's rules, checked by `scripts/check_layout.py`. New topic pairs:
  `SciLeanReborn/ODE/Implicit.lean` + `ODE/ImplicitSpec.lean` (problem form, methods, solvers,
  DAE entry points; the statements about the methods are in the extra file
  `ODE/ImplicitMethodsSpec.lean`, so that `ImplicitSpec.lean` keeps room for the solver
  statements under 400 lines), `SciLeanReborn/RootFinding/NewtonKrylov.lean` +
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
  Newton and step control, V BDF, VI–VII DAEs); Kennedy–Carpenter, *Diagonally implicit Runge–Kutta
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
  ODEs and Newton–Krylov; the DAE references are the Hairer–Wanner / Bari test set values
  (Robertson, the index-1 problems used) and exact solutions of linear test DAEs, computed in
  `plan_values.py` (record versions).

## Phase 1: Public API skeleton

Write the public API in the style of `ODE/Types.lean`, `ODE/Basic.lean`,
`LinearAlgebra/Iterative.lean` and their Spec files, and stop for the review:

1. Types (`ODE/Types.lean`, `RootFinding/Types.lean`): `ImplicitTableau R s`, `ImplicitMethod R`
   (`theta θ`, `backwardEuler`, `crankNicolson`, `sdirk2`, `esdirk32`, `esdirk43`, `bdf (maxOrder
   : ℕ)` with `maxOrder ≤ 2` now, `customDIRK`), the stage-solver oracle as a structure with its
   function type in full, `ImplicitConfig R` (tolerances, Newton limits and `κ` for the Newton
   stopping test, Rannacher steps, `algebraic` mask, maximum step ratio), `ImplicitStatus`,
   `ImplicitResult R X` / `ImplicitFinalResult` (with Newton iterations, oracle calls, rejected
   steps), `NewtonKrylov.Config` / `Result`.
2. Entry points (`ODE/Implicit.lean`): `solveImplicit` / `solveImplicitFixed` (mass operator,
   `f`, `t₀ t₁ x₀`, method, oracle, config), `…Final`, `…FinalInPlace`; `StageSolver.dense`,
   `StageSolver.krylov`; `consistentInit` for semi-explicit index 1. `RootFinding/NewtonKrylov.lean`:
   `newtonKrylov`, `newtonKrylovInPlace`.
3. Statements (`ImplicitSpec.lean`, `NewtonKrylovSpec.lean`), bodies and proofs `sorry` (this
   phase only): one-step formulas at `ℝ`; the stage equation residual theorem
   `‖y − stepSpec‖ ≤ r / (1 − hL)` (`design.md` §5); global error of the θ-method (order 1, order 2
   at `θ = ½`) and of SDIRK/ESDIRK fixed step (their orders, from the order conditions), for `M`
   invertible; every accepted adaptive step is a spec step; order conditions and stiff accuracy
   of the tableaus; stability functions (`R(∞) = 0` for the L-stable methods, `|R(∞)| = 1` for CN);
   BDF2 zero stability for step ratios `< 1 + √2` (`Proof: hard` allowed); index-1 convergence of
   stiffly accurate methods (`Proof: hard`); Newton–Krylov local convergence under the inexact
   Newton condition (`Proof: hard`); `…InPlace_eq` definitional equalities.
4. Docstrings that fix the algorithms (as `cgInPlace`'s): Newton test and rates, error estimate
   per method, step-size formulas, what happens on oracle failure.
5. Findings: open questions for the review (oracle tolerance protocol; whether `M` is passed as an
   operator only or also as data for the dense adapter; DAE error-control default).

Exit criterion: everything builds with `sorry` only in this phase's bodies and statements; the
layout check passes; the run stops with a `decision` for the owner's review of the API.

### Phase 1 as built: API at a glance

The skeleton compiles; bodies and proofs are `sorry` as the exit criterion says, except the
definitions listed as "implemented". `ODE/Types.lean` is at 398 lines, `Implicit.lean` at 391,
`ImplicitSpec.lean` at 380 (limit 400). Layout: `ODE/Implicit.lean` + `ODE/ImplicitSpec.lean`
(solver statements) + `ODE/ImplicitMethodsSpec.lean` (method statements; an extra file so that the
two spec files stay under 400 lines), `RootFinding/NewtonKrylov.lean` + `NewtonKrylovSpec.lean`,
Mathlib-only Theory in `ODE/Internal/Theory/{Implicit,ImplicitStability,BDF,DAE}.lean` and
`RootFinding/Internal/Theory/NewtonKrylov.lean`, the tableau data in
`ODE/Internal/Impl/ImplicitTableau.lean`.

*Types* (`ODE/Types.lean`, namespace `ODE`):
- `ImplicitTableau R s`: `a`, `b`, `c`, `bHat` (a DIRK/ESDIRK tableau as data; the diagonal is read
  from `a`).
- `ImplicitMethod R`: `theta θ`, `backwardEuler`, `crankNicolson`, `sdirk2`, `esdirk32`,
  `esdirk43`, `bdf maxOrder`, `customDIRK tableau order`.
- `StageSolver R I σ`: the oracle `init`, `jacobian`, `factor`, `solve` (state `σ`).
- `AlgebraicErrorMode` (`full`, `scaleByStep`, `exclude`); `ImplicitConfig R` (tolerances, step
  bounds, `kmax`, `kappa`, `linearRtol`, `jacobianRate`, `keepStep`, `maxStepRatio`,
  `maxNewtonFailures`, `rannacherSteps`, `algebraic`, `algebraicError`).
- `ImplicitStatus`, `ImplicitFinalResult R X`, `ImplicitResult R X` (extends the former by `ts`,
  `xs`; `.final`, `.succeeded`).

*Types* (`RootFinding/Types.lean`, namespace `Roots.NewtonKrylov`): `Config R`, `Status`
(`converged`, `maxIter`, `lineSearchFailed`, `innerSolveFailed`, `stagnated`), `Result R X`.

*Functions* (`ODE/Implicit.lean`, bodies `sorry` unless marked):
- `ImplicitMethod.order`, `stages`, `tableau?`, `hasEmbedded`, `usesRannacher`, `isBDF`
  (implemented), with the coefficients of `theta`, `backwardEuler`, `sdirk2` implemented and the
  ESDIRK arrays `sorry` until Phase 4.
- `stepImplicit`: one step by simplified Newton (the public one-step function, with the Newton
  tests of its docstring); `stepBDF2`: one variable-step BDF2 step.
- `solveImplicit`, `solveImplicitFixed` (storing `ts`, `xs`); `solveImplicitFinalInPlace`,
  `solveImplicitFixedFinalInPlace` (in place, `sorry`); `solveImplicitFinal`,
  `solveImplicitFixedFinal` (pure, defined from the in-place ones, no `sorry`).
- `StageSolver.dense jac Mmat` (LU of `M − hγ J` once per `(hγ, J)`), `StageSolver.krylov jvp M
  prec restart maxIter` (GMRES, right preconditioning), `consistentInit` (semi-explicit index 1,
  by `Roots.newtonKrylov`).
- `RootFinding/NewtonKrylov.lean`: `newtonKrylovInPlace` (`sorry`), `newtonKrylov` (defined from
  it). `FiniteDifferences/Derivatives.lean`: `jvp`, `jvpInPlace` (implemented and proved, the
  decision of 2026-10-19).

*Statements* (`ImplicitMethodsSpec`, `ImplicitSpec`, `NewtonKrylovSpec`, `DerivativesSpec`):
one-step closed forms of the four named tableaus and `stepImplicit` on a linear problem; order
conditions, embedded orders, stiff accuracy; stability functions and `R(∞)`; BDF2 zero stability;
the stage residual bound; global errors of the θ-method, Crank–Nicolson and DIRK methods; the
accepted-step characterization and the result structure of the solvers; `consistentInit_spec`;
the index-1 reduction and convergence; the `…InPlace_eq` equalities (proved by `rfl`); the
Newton–Krylov bookkeeping, monotone residual, first step as an inexact Newton step and local
convergence; the FinDiff `jvp` theorems (proved).

### Skeleton: settled details and questions for the review

Each item: what the skeleton does, the options, and the recommendation. Items marked *question*
are for the owner; the others record a detail that Phases 2–7 now take as given.

1. **Oracle tolerance protocol** (*question*). Skeleton: `solve st r tol dst` returns `δ` with
   `‖r − Wδ‖₂ ≤ tol ‖r‖₂`, relative, Euclidean norm; a direct solver ignores `tol`; the solver
   passes `tol = cfg.linearRtol` (`10⁻³`) at every Newton iteration, and the Newton stopping test
   `Θ/(1 − Θ) ‖Δ‖ ≤ κ` (`κ = cfg.kappa`, `0.1`) is in the weighted RMS norm of the error test, so
   `tol` and `κ` are independent (`tol` bounds the linear error relative to the step, `κ` the
   Newton error relative to the tolerance). `krylov` maps `tol` to GMRES's `rtol` and `atol = 0`.
   Options: (a) this; (b) an absolute tolerance in the weighted RMS norm, `‖r − Wδ‖_w ≤ κ·tol`,
   which ties the inner solve to the Newton test and is what a FEM oracle (a CG with a stopping
   rule in the energy norm) can honour directly; (c) a forcing-term protocol where the solver
   lowers `tol` with the Newton rate (Eisenstat–Walker choice 2 per iteration). Recommendation:
   (a) for Phases 2–4 (it is the contract of `gmres` and `cg`); revisit (c) in Phase 4 if the
   measured Krylov work in the Robertson/Van der Pol runs is dominated by over-solving.
2. **`M` as operator only, or also as dense data** (*question*). Skeleton: the solvers take the
   mass operator `M : R^[I] → R^[I] → R^[I]` (in place), and `StageSolver.dense` takes the matrix
   `Mmat : R^[I, I]` as well; the caller must pass consistent `M` and `Mmat`. Options: (a) this;
   (b) operator only, the dense adapter assembles `M` by applying it to the unit vectors (`n`
   applications, `O(n²)` memory it needs anyway), so there is one source of truth; (c) a
   `MassMatrix` structure holding the operator and an optional dense form. Recommendation: (b)
   for the adapter (the dense case is small, and a mismatch between `M` and `Mmat` is a silent
   error), keeping `krylov` operator-only; only if the assembly turns out too slow for banded `M`
   add the optional dense form (c) later.
3. **DAE error-control default** (*question*). Skeleton: `AlgebraicErrorMode := exclude`: the
   components with `cfg.algebraic i` are left out of the error norm. Options: `exclude`; `full`
   (like differential components, correct for index 1 where the algebraic components follow the
   differential ones, but then a bad Newton tolerance on them shows as rejections); `scaleByStep`
   (`radau5`'s `|h|` weight for index 2, unit dependent). Recommendation: `exclude` as default
   (safe for index 1 and the Stokes-type index 2), `full` documented for index 1 with tight
   tolerances; `scaleByStep` stays available and untested beyond a smoke test.
4. **Oracle structure** (*question*). Skeleton: `StageSolver R I σ` with an explicit state type
   `σ`, four fields (`init`, `jacobian`, `factor`, `solve`), the state used linearly (the oracle
   may update it in place), `x` and `r` borrowed, `dst` a solver-owned buffer, `M` and `J` inside
   the oracle. Options: (a) this (the Jacobian/factorization/solve split lets the solver keep a
   Jacobian across steps and refactor only when `hγ` changes, as `radau5`); (b) a single
   `prepare (t, x, hγ) → solve` closure (simpler, but one factorization per call and no Jacobian
   reuse); (c) `σ` hidden by an existential (`Σ σ`), at the cost of dependent types in the
   solvers. Recommendation: (a).
5. **Representation of the `algebraic` mask.** Skeleton: `ImplicitConfig.algebraic : ℕ → Bool`, a
   predicate on flat indices (`i : I` is algebraic iff `algebraic (toFin i).val`), since the
   config has no index type. Options: (a) this; (b) a mask vector `Option (R^[I])` (needs `I` in
   the config type); (c) a solver argument instead of a config field. Recommendation: (a) (a FEM
   user builds it from the pressure dof range), with (c) as the fallback if the flat-index
   predicate proves awkward for product index types.
6. **Public `stepImplicit`.** Skeleton: public, with `M` and `eta` arguments, returns the step and
   the last Newton rate, because the one-step statements (`stepImplicit_theta_linear`, the
   backward-Euler residual bound) need a function to be about. Options: public; internal with
   the statements over the solver's first step. Recommendation: public (as `ODE.step`); it is
   also the unit that Phases 3–5 test against the closed forms.
7. **θ family as a two-stage ESDIRK.** Skeleton: `theta θ` is the ESDIRK with `a = [[0,0],[1−θ,θ]]`,
   `b = (1−θ,θ)`, `c = (0,1)`, so one code path serves θ, SDIRK and ESDIRK; the explicit first
   stage costs one evaluation of `f` at `(t, x)`. Options: (a) this; (b) a dedicated one-stage θ
   code that reuses `f t x` from the previous step (FSAL-like). Recommendation: (a) now; (b) as a
   Phase 3 optimization if the evaluation count matters (it changes counts, not values).
8. **Step controller.** The Scope names a PI controller; the explicit solver actually uses the
   elementary controller `0.9 · err^(−1/q)` clamped to `[0.2, 10]`, which the skeleton reuses,
   adding the `keepStep` dead zone (keep `h` when the ratio is in `[1, 1.2]`, so the factorization
   survives). Options: (a) elementary (done); (b) PI (Gustafsson), smoother on stiff problems,
   with a new state to carry. Recommendation: (a) in Phases 3–5; consider PI in Phase 4 only if
   Robertson/Van der Pol show step-size oscillation, as an option in `ImplicitConfig`.
9. **SDIRK/ESDIRK error filter.** Skeleton: `e = W⁻¹ ∑ᵢ (bᵢ − b̂ᵢ) gᵢ` (Shampine's filter, one extra
   `solve`): no `M⁻¹`, so valid for singular `M`, and it damps the stiff components that the raw
   difference overestimates. Options: raw `h ∑(bᵢ−b̂ᵢ) M⁻¹ kᵢ` (needs `M⁻¹`, fails for singular
   `M`); the filter (done). Recommendation: the filter; the identification
   `W⁻¹ M (x₁ − x̂₁)` should be checked against Hairer–Wanner IV.8 when the paper is at hand (the
   docstring marks it unchecked).
10. **Non-stiffly-accurate `customDIRK` with singular `M`.** Skeleton: such a tableau needs
    `x₁ = x + ∑ bᵢ M⁻¹ gᵢ` (or `dᵀ = bᵀa⁻¹`), so `stepImplicit` applies `M⁻¹` through the oracle at
    `hγ = 0`, which reports `breakdown` for singular `M` and ends in `oracleFailed`. Options: (a)
    this; (b) reject at construction (a `Prop` that the tableau is stiffly accurate or the `a`
    invertible); (c) support `dᵀ = bᵀa⁻¹` (no `M⁻¹`, needs `a` invertible, which excludes ESDIRK).
    Recommendation: (a) now, and (b) in Phase 4 if no user needs such a tableau.
11. **No dense output.** `x' = M⁻¹ f` is unavailable for singular `M`, so `ImplicitResult` has no
    `eval` and no events. Options: none; (b) Hermite interpolation of `x` with slopes by `M⁻¹`
    for invertible `M` only; (c) continuous extensions of the tableaus (a later plan).
    Recommendation: none now; (c) later.
12. **Design of `consistentInit`.** Skeleton: `Roots.newtonKrylov` on the full unknown `z` with
    `Gᵢ z = zᵢ − x0ᵢ` for differential `i` and `Gₐ z = (f t0 (x0 ⊕ z))ₐ` for algebraic rows, with
    its finite-difference Jacobian-vector product, returning `(x0 ⊕ res.x, res)`. Options: (a) this
    (no extra oracle, any index type, the result carries the Newton–Krylov status); (b) simplified
    Newton with the oracle on the algebraic block (needs the block structure); (c) a user callback.
    Recommendation: (a), with a dense variant (`newtonSystem` on the algebraic block, exact
    Jacobian by `FinDiff.jacobian`) if the Krylov path is slow on small problems.
13. **Statuses.** `ImplicitStatus`: `success`, `maxSteps`, `stepTooSmall`, `newtonFailed`,
    `oracleFailed`. `NewtonKrylov.Status`: `converged`, `maxIter`, `lineSearchFailed`,
    `innerSolveFailed`, `stagnated`; `Roots.Status` (bracketing, `noBracket`, `singular`) is not
    changed. Options: reuse `Roots.Status` with more constructors (changes the public contract of
    an implemented area); the separate type (done). Recommendation: the separate types.
14. **The FinDiff `jvp` API (decision of 2026-10-19).** `Derivatives.jvp`/`jvpInPlace` with
    `forward1` default, the automatic step `machinePrec^(1/(order+1)) (1 + ‖x‖)/‖v‖`, `fx` for a
    known `f x`, `v = 0 ↦ 0`; the in-place form takes four caller-owned buffers. Settled, implemented,
    proved and tested. Open: whether `central2` (two evaluations, closer: `1.9e-10` vs `7.3e-8`
    measured) should be the default of `newtonKrylov`'s fallback; recommendation: keep `forward1`
    (one evaluation per product, the inexact Newton test absorbs the error) and let `cfg` choose
    later.
15. **Initial step for `M ≠ 1`.** The initial-step heuristic uses `f t0 x0` as the derivative
    (exact for `M = 1`). Options: that, with the first error tests correcting by rejections; `M⁻¹ f`
    through the oracle at `hγ = 0` (fails for singular `M`). Recommendation: the former.
16. **Newton–Krylov defaults.** `ftol = 6e-6`, `rtol = 0` (SciPy's `newton_krylov`), `eta0 = 0.1`,
    `etaMax = 0.9`, `γ = 0.9`, `α = 2`, a halving line search with `c = 10⁻⁴`. The forcing-term and
    line-search formulas are written from memory (Eisenstat–Walker 1994/1996) and marked
    unchecked; check them against the papers in Phase 2.

**`Proof: hard` statements** (the `sorry`s allowed to remain at the end of the plan):
`Theory.ODE.bdf2_zeroStable` (`BDF.lean`; public `bdf2_zeroStable`), `Theory.ODE.dirk_error_le`
(`Implicit.lean`; public `implicitDIRK_error_le`), `Theory.ODE.dirk_indexOne_error_le` (`DAE.lean`;
public `implicitDIRK_indexOne_error_le`), `Theory.Roots.inexactNewton_local_convergence`
(`RootFinding/Internal/Theory/NewtonKrylov.lean`). The run-level `newtonKrylov_local_convergence`
(`RootFinding/Internal/Spec/NewtonKrylov.lean`, delegated from `NewtonKrylovSpec.lean`) is also
`Proof: hard`; it is a `sorry` in `Internal/Spec` because the Theory module cannot name
`newtonKrylov`: in Phase 2 it is proved from the Theory theorem (the line search accepts `λ = 1`
near the root), which leaves the Theory theorem as the only `sorry` of that area.

**`sorry` audit** (Phase 1 exit, against `master`): every new `sorry` is in a body or statement
of this phase — `ODE/Implicit.lean`, `ODE/Internal/Impl/ImplicitTableau.lean` (the ESDIRK
coefficient arrays), `ODE/ImplicitMethodsSpec.lean`, `ODE/ImplicitSpec.lean`,
`RootFinding/NewtonKrylov.lean` (the body), `RootFinding/Internal/Spec/NewtonKrylov.lean`
(statements) — or a `Proof: hard` Theory theorem (the four above); `FiniteDifferences` has none;
`newtonKrylovInPlace_eq`, the `…InPlace_eq` of the solvers and `stage_residual_le` are proved. No
new line in the Lean files exceeds 100 characters and every new theorem has a `Proof:` tag.

Adjustments to later phases (details the skeleton settled): Phase 2 builds the oracle with the
`applyMass`/`jacobian`/`factor`/`solve` split (owner's decision 2026-10-19: `M` lives only in the
oracle, the solvers have no `M` argument; the dense adapter takes the in-place mass operator and
assembles `M` by applying it to the unit vectors once, then `M − hγ J` once per `(hγ, J)`; every Impl
definition that takes the oracle is `@[specialize oracle]`, `ImplicitConfig` stays plain data;
`krylov` maps `tol` to `rtol`), and `newtonKrylov` as in the docstring of `newtonKrylovInPlace`
(five statuses, halving line search); Phase 4 reuses the elementary controller of the explicit
solver, not a PI controller (PI is item 8); Phase 5 implements the BDF2 stage as `stepBDF2` with the
two-step BDF1 startup of the `solveImplicit` docstring; Phase 6's `consistentInit` is the
Newton–Krylov formulation of item 12; Phase 7 also proves `newtonKrylov_local_convergence` if it is
still open.

## Phase 2: Stage solvers, simplified Newton, Newton–Krylov

Implement the oracle adapters and the nonlinear solvers: `StageSolver.dense` (assemble
`M − hγJ`, LU once per `(h, x)`, reuse), `StageSolver.krylov` (GMRES with right preconditioning,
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

## Phase 6: DAEs in mass-matrix form

Singular `M`: `consistentInit` (Newton–Krylov on the algebraic equations for the masked components,
the differential ones fixed, as Phase 1 item 12), error control with the `algebraic` mask (excluded or scaled by `h`, as
documented), Newton scaling for algebraic rows. Theory: for semi-explicit index 1 with the
algebraic equations uniquely solvable (`∂g/∂z` invertible), the stiffly accurate methods reduce
to the ODE method on the underlying ODE (state the reduction; convergence `Proof: hard`).
Tests: Robertson as an index-1 DAE, a linear index-1 test with exact solution, a small
Stokes-type index-2 linear system (`M = diag(M_u, 0)`, `B u = 0`, exact solution) with the
θ-method and BDF2: velocity order and pressure behaviour measured and documented (no theorem),
including the effect of `θ = ½ + ε` and Rannacher startup on the pressure. Comparison row
`ode.dae`.

Exit criterion: index-1 tests at the stated accuracy, index-2 behaviour documented in Findings
and in the `solveImplicit` docstring.

## Phase 7: Large states, examples, benchmarks, audit

In-place and storage-free variants checked for allocation (as the explicit Phase 5), an example
`Examples` entry for the 2D heat equation with CN and the Krylov adapter (FinDiff 5-point
Laplacian, CG with Jacobi as the oracle), benchmarks against SciPy in Findings, README and
`design.md` §5 updated to the built API, `comparison.json` rows (`ode.stiff`, `ode.dae`,
`rootfinding.newtonKrylov`) and COMPARISON.md regenerated, the list of remaining `Proof: hard`
statements.

Exit criterion: the area documented and benchmarked; no `sorry` outside `Proof: hard` Theory
theorems; layout check passes.
