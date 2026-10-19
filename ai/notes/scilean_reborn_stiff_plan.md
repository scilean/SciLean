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
(PI controller and initial step from the explicit area, rejection and `h/4` on Newton failure,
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

Singular `M`: `consistentInit` (Newton on the algebraic equations for the masked components, the
differential ones fixed), error control with the `algebraic` mask (excluded or scaled by `h`, as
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
