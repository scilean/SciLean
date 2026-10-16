# SciLeanReborn: finite differences, ENO and WENO

Workflow-allowed-paths: SciLeanReborn/, SciLeanReborn.lean, SciLeanRebornTests/, SciLeanRebornTests.lean, README.md, COMPARISON.md, comparison.json, docs/, scripts/, ai/notes/
Workflow-allowed-escapes: sorry

## Status

Written 2026-10-15. Starts from `master` at `3cdb825` (the fill, ODE and linear algebra plans are
merged; the layout refactor PR #9 is merged; no other plan runs on this repository). The plan adds
a new area `FiniteDifferences` (namespace `FinDiff`): finite difference stencils on grids,
numerical differentiation of functions, grid differential operators, ENO/WENO reconstruction,
scalar conservation laws by the method of lines, and compact (Padé) schemes. Phase 1 writes the
public API as a skeleton, in the style of the existing areas, and **stops for the owner's review**
(a `decision`); Phases 2–7 fill it in, one topic per phase, after the review. Phases 2–4 are the
core of the area; Phases 5–6 are the ENO/WENO part; Phase 7 was optional and could be dropped at the
review; it was kept and is done.

**Current state (2026-10-16).** Phase 1 is done and reviewed: the skeleton (`Types.lean`, the six
topic and Spec file pairs, the Mathlib-only Theory definitions, examples, test scaffold, comparison
rows `pde.*`, README, `design.md` §5.7) is in, with `sorry` bodies and proof tags. The owner asked
for the API to be rethought (PR comment) and then approved the reworked API ("it looks good,
please continue"): the recommendations of Q1–Q10 below are **accepted as written**, and Phases 2–7
use the final signatures (see "API at a glance"). Implemented are the data and accessors of
`Types.lean` (`Stencil.isSymmetric`, `Reconstruction.order` / `ghostCells` and the `ε` / `p`
defaults of its constructors, the `Config` defaults, `Result.succeeded`), the literal compact
scheme data in `Compact.lean` (`first4`, `first6`, `second4`, `Closure.first3`, `Closure.second3`)
and the Mathlib-only Theory definitions. Phase 2 (Stencils) is done: `fornberg`,
`Stencil.uniform`, the named stencils, `Stencil.applyAt` / `apply` / `applyInPlace` with every
`Boundary`, and all 15 theorems of `StencilsSpec.lean` are proved (no `sorry`, axioms only
`propext`, `Classical.choice`, `Quot.sound`); `pde.stencils` is `done`. Phase 3 (numerical
differentiation of functions) is done: `derivative`, `gradient`, `jacobian` and `hessian` are
implemented, the 15 theorems of `DerivativesSpec.lean` are proved (no `sorry`, same axioms),
tested against SciPy and benchmarked; `diff.finite` is `done`; see "Settled details (as built)"
and the owner question under Phase 3. Phase 4 (grid operators) is done: `applyAxis`, `laplacian2D`,
`toMatrix`, `tridiagonal`, `laplacian1D`, `poisson1D` and `Examples.poisson2D` are implemented, the 14
theorems of `OperatorsSpec.lean` are proved (no `sorry`, same axioms), tested against SciPy and
benchmarked; `pde.operators` is `done`. Phase 5 (ENO and WENO reconstruction) is done:
`reconstruct` / `reconstructInPlace` for the five methods and every `Boundary`, all 20 theorems of
`ReconstructionSpec.lean` proved (no `sorry`, axioms only `propext`, `Classical.choice`, `Quot.sound`;
the two asymptotics and the fifth order turned out `Proof: medium`), tested against NumPy and benchmarked;
`pde.weno` is `done`; see "Settled details (as built)", the Findings and the owner question under Phase 5.
Phase 6 (scalar conservation laws) is done: `rhs` / `rhsInPlace` for WENO5 and MUSCL with every `Boundary`, the fluxes,
limiters, `cflStep`, `sspRK2` / `sspRK3`, the examples `advectionWENO` / `burgersMUSCL`, all 21 theorems of
`ConservationLawsSpec.lean` proved (no `sorry`, axioms only `propext`, `Classical.choice`, `Quot.sound`; Harten's lemma
for forward Euler with the Lax–Friedrichs flux included), tested against NumPy and benchmarked; `pde.conservation` is
`done`; see the Phase 6 "Settled details", Findings and axioms audit. Phase 7 (compact schemes) is done and the plan is finished (decision of 2026-10-16 on the closure-offset hypothesis, the `n < 4` guard and the solvability statements of Lele's closures: see the phase): `applyPeriodic`, `applyClosed`, `bands`, `rightSide`, all 21 theorems of `CompactSpec.lean` proved (no `sorry` left in the area, axioms only `propext`, `Classical.choice`, `Quot.sound`), tested against NumPy/SciPy and benchmarked; `pde.compact` is `done`; see the Phase 7 "Settled details", Findings and axioms audit. (Before Phase 7 still `sorry` were the entry
points of the topic file `Compact`, `Internal/Impl/Compact.lean` (`bands`, `rightSide`) and their Spec and Theory
theorems; they are implemented and proved in that phase. The order of the
`oneSided` rows (Phase 2 Findings) is decided (b) on 2026-10-16 and built in Phase 4 step s1. Open for
the owner, not blocking: the stop "estimate stops
decreasing" of `derivative` (question under Phase 3).

## Scope

Topics, each with a proposed shape (Phase 1 settles names and signatures):

1. **Stencils** (Fornberg): weights of the `m`-th derivative on arbitrary nodes (uniform offsets
   or nonuniform nodes `R^[k]`), computed by Fornberg's recursion; stencils as data (`Stencil`,
   like `Quad.Rule` and `ODE.Tableau`), applied to grid data `R^[n]` with a boundary treatment;
   the named stencils (forward/backward/central of orders 1–4, second derivative) built by
   Fornberg and checked against their closed forms.
2. **Numerical differentiation of functions**: `derivative` of `R → R` (central differences with
   Richardson extrapolation and an error estimate, as `scipy.differentiate.derivative` and
   `gsl_deriv_central`), `gradient`, `jacobian`, `hessian` of `R^[I] → R` and `R^[I] → R^[J]`
   (forward or central, step `∝ machinePrec^{1/2}` or `machinePrec^{1/3}` times the scale of
   `x`). This fills the `diff.finite` row of `comparison.json` (status `considered` today).
3. **Grid operators**: derivative operators on uniform grids with Dirichlet, Neumann and
   periodic boundary conditions, in 1D (`R^[n]`) and along one axis of `R^[n, m]`; the 1D and
   2D (5-point) Laplacians; operators as functions (for `LinearAlgebra.cg`, `gmres`, `lanczos`),
   as tridiagonal data (for `solveTridiagonal`) and as dense matrices (small `n`, for tests and
   `Theory`); in-place variants; the Poisson problem as the example.
4. **ENO and WENO reconstruction**: from cell averages to the two interface values `u⁻ᵢ₊₁/₂`,
   `u⁺ᵢ₊₁/₂`; ENO of orders 2 and 3 (stencil chosen by undivided differences), WENO3 and WENO5
   with the Jiang–Shu weights, WENO5 with the WENO-Z weights (Borges et al.); smoothness
   indicators `βₖ`; periodic or ghost-cell boundaries.
5. **Scalar conservation laws** `uₜ + f(u)ₓ = 0` by the method of lines: numerical fluxes
   (Lax–Friedrichs with a global `α`, Rusanov with `f'`), flux splitting with WENO reconstruction
   of `f^±` (the finite-difference WENO of Shu–Osher), MUSCL with the TVD limiters `minmod`,
   `vanLeer`, `superbee`, `mc`; the semidiscrete right-hand side `rhs : R^[n] → R^[n]` (and in
   place) for the ODE area; SSP-RK2/3 as `ODE.Tableau` data for `ODE.Method.custom`; linear
   advection and Burgers' equation as examples with measured convergence orders.
6. **Compact (Padé) schemes** (Lele 1992): tridiagonal 4th- and 6th-order first derivative, the
   4th-order second derivative, periodic (`solveCyclicTridiagonal`) and non-periodic with Lele's
   one-sided closures (`solveTridiagonal`).

Out of scope unless the review adds them: systems of conservation laws with characteristic
decomposition (Euler equations), multi-dimensional WENO, Riemann solvers beyond Rusanov,
summation-by-parts operators with SAT boundary treatment (a later plan; keep the operator API
able to hold them: an operator is data, not a closure), spectral differentiation (Interpolation,
Chebyshev), implicit time stepping of PDEs (needs the stiff ODE solvers), nonuniform grids beyond
the Fornberg weights, meshes and adaptivity (LeanFEM, LeanAMR), native kernels (NumLean gap N9).

## Conventions

- **Layout**: the README's current rules (after PR #9), checked by `scripts/check_layout.py`. The
  area is `SciLeanReborn/FiniteDifferences/`, umbrella `SciLeanReborn/FiniteDifferences.lean`
  (imported by `SciLeanReborn.lean`, with the area's file map and a row in the root table),
  shared types in `FiniteDifferences/Types.lean`, and one topic pair per Scope item:
  `Stencils.lean` + `StencilsSpec.lean`, `Derivatives.lean` + `DerivativesSpec.lean`,
  `Operators.lean` + `OperatorsSpec.lean`, `Reconstruction.lean` + `ReconstructionSpec.lean`,
  `ConservationLaws.lean` + `ConservationLawsSpec.lean`, `Compact.lean` + `CompactSpec.lean`.
  Machine-written code goes under `FiniteDifferences/Internal/Theory/` (Mathlib only),
  `Internal/Impl/` (NumLean, generic in `[RealModelOps R Rs]`) and `Internal/Spec/` (Impl
  satisfies Theory at `ℝ`), namespaces `Theory.FinDiff`, `Impl.FinDiff`, `Spec.FinDiff`; public
  declarations live in `SciLeanReborn.FinDiff`. Human files stay under 400 lines with one-line
  delegations; the fill plan's **What every phase delivers** applies with these paths (tests in
  `SciLeanRebornTests/FiniteDifferences.lean`, reference values in
  `SciLeanRebornTests/reference/plan_values.py`, comparison rows and benchmarks, Findings).
- **Machine precision**: NumLean gap N18 is fixed upstream (`RCOps.machinePrec`, `0` at `ℝ`).
  This area uses it from the start: every zero test and every automatic step size is
  `machinePrec · scale` with the scale written in the docstring; no `GAP(N18)` marks and no bare
  constants. At `ℝ` such a test is exact, so the Spec proofs are unaffected. Automatic step sizes
  (`derivative`, `gradient`, …) are `Float` behaviour: the theorems take the step `h` explicitly
  (`h ≠ 0`), and the automatic choice is documented and tested, never a theorem's subject.
- **Exact arithmetic at `ℝ`**: Spec proves that the Impl at `ℝ` is the Theory recurrence or
  formula; the order statements (polynomial exactness, Taylor bounds `C hᵖ sup|f⁽ᵏ⁾|`) are Theory
  theorems about those formulas. Floating-point accuracy and measured convergence orders go to
  Findings and tests, never to theorems.
- **Theory reuses Mathlib**: `Matrix.vandermonde` and `Matrix.det_vandermonde` (uniqueness of the
  stencil weights), `taylor_mean_remainder_lagrange` / `taylor_mean_remainder_bound` (truncation
  errors), `Polynomial` and `Polynomial.degree_lt` (exactness on polynomials), `Matrix.PosDef`
  (the discrete Laplacian), `Finset.sum` identities (conservation). Check before restating.
- **API style** (settled for ODE and linear algebra): function types written in full, no
  abbreviations for operator types; methods and stencils are data (`Stencil`, `Reconstruction`,
  `Limiter`, `Flux`, `Boundary`, `ConservationLaw`, `Compact` as structures or inductives in
  `Types.lean`), built once and applied by `apply`-style entry points; the operators that run on
  large grids have in-place, destination-passing variants (`applyInPlace`, `rhsInPlace`, like
  `ODE.solveFinalInPlace`), and the pure variants are defined from them so that their equality is
  definitional.
- **A type must abstract a pattern or carry a method or result as data** (owner's review,
  2026-10-15). `Stencil`, `Boundary` and `ConservationLaw` abstract a pattern shared by several
  entry points; `Reconstruction`, `Limiter`, `Flux`, `Scheme`, `Compact`, `Derivatives.Config` and
  `Result` are a method or a result as data, with only the fields their reader uses. Do not add a
  type that no entry point takes (as `UniformGrid` was), a field that no reader uses, functions
  hidden inside a method choice (as `Flux.rusanov f'` was), or a parallel per-topic type where a
  shared one exists (as `Kind` was next to `Stencil`). All grid entry points take their arguments
  in one order: implicit sizes, method, `bc`, `h`, data. New entry points in Phases 2–7 follow
  this, and a change of a public signature is a `decision`.
- **Other areas are used, never changed**: `LinearAlgebra.solveTridiagonal` /
  `solveCyclicTridiagonal` / `cg` / `lanczos` (operators, compact schemes, Poisson),
  `ODE.solveFixed` / `solveFinalInPlace` with `ODE.Method.custom` and the SSP tableaus defined in
  this area (no new constructor of `ODE.Method`; that would be a base-file change of another
  area, a `decision`), `Quad` / `Interp` only if a step needs them. The other areas' Impl keep
  their names and behaviour.
- **Grid conventions** (Phase 1 confirms them in `Types.lean`): node-centred data `u : R^[n]`
  with `uᵢ = u(x₀ + i h)`, `i = 0, …, n − 1`; cell averages for reconstruction on cells
  `[x₀ + i h, x₀ + (i + 1) h]`, interface values indexed by the left cell (`i + 1/2` ↔ `i`);
  periodic indices modulo `n`; nonperiodic boundaries through the `Boundary` data (ghost values
  or one-sided stencils). Reading and writing in hot loops goes through flat storage
  (`Tensor.get`/`set`, as the other areas do); no allocation inside loops.
- **References**: Fornberg, *Generation of finite difference formulas on arbitrarily spaced
  grids* (Math. Comp. 51, 1988); LeVeque, *Finite Difference Methods for Ordinary and Partial
  Differential Equations* (2007) and *Finite Volume Methods for Hyperbolic Problems* (2002);
  Shu, *Essentially non-oscillatory and weighted essentially non-oscillatory schemes for
  hyperbolic conservation laws* (ICASE 97-65, 1998); Jiang and Shu, *Efficient implementation of
  weighted ENO schemes* (JCP 126, 1996); Borges, Carmona, Costa, Don, *An improved WENO scheme*
  (JCP 227, 2008; WENO-Z); Harten, Engquist, Osher, Chakravarthy (JCP 71, 1987; ENO); Shu and
  Osher (JCP 77, 1988; flux splitting, SSP-RK3); Gottlieb, Shu, Tadmor, *Strong stability
  preserving high-order time discretization methods* (SIAM Review 43, 2001); Sweby (SIAM J.
  Numer. Anal. 21, 1984; TVD limiters); Lele, *Compact finite difference schemes with spectral-like
  resolution* (JCP 103, 1992). Cite the formula used (equation or table) in the Impl or Theory
  docstring; a citation written from memory is marked unchecked.
- **Reference values**: SciPy has `scipy.differentiate.*` and `optimize.approx_fprime` (Phase 3)
  and `scipy.linalg.solve_banded` / `scipy.sparse.diags` (Phases 4 and 7); Fornberg weights,
  ENO/WENO reconstructions and the conservation-law solutions have no SciPy equivalent, so
  `plan_values.py` gets short NumPy implementations of them (Fornberg: the Vandermonde solve;
  WENO5-JS and WENO-Z: the formulas of Jiang–Shu and Borges et al.; MUSCL and WENO advection and
  Burgers: forward in time with the same SSP-RK3), cross-checked in the script against exact
  polynomial reconstructions and the exact solutions (translation, the Burgers shock and
  rarefaction). The script records the SciPy and NumPy versions.

## Phase 1: Public API skeleton [done]

Write the public API of the area in the style of the existing base files (`ODE/Types.lean`,
`ODE/Basic.lean`, `LinearAlgebra/Direct.lean`, `LinearAlgebra/Krylov.lean` and their `Spec`
files) and stop for the review. **All four items are done** (the review has given its decision,
see the Status). The items and questions below are the phase's original wording; where they name
`Derivatives.Kind`, `UniformGrid`, `Flux` with `f'` or `Compact` coefficients `a`, `b`, the
settled API of "API at a glance" and the subsections after it replaces them:

1. `SciLeanReborn/FiniteDifferences/Types.lean`: the area's types. At least `Stencil R k`
   (offsets and weights, derivative order, formal order), `Boundary R` (periodic, Dirichlet with
   ghost values, Neumann, one-sided), `Derivatives.Config R` / `Status` / `Result R` for the
   numerical differentiation (step, Richardson levels, error estimate, evaluations),
   `Reconstruction R` (`eno2`, `eno3`, `weno3`, `weno5`, `wenoZ5`, with `ε` and `p`),
   `Limiter` (`minmod`, `vanLeer`, `superbee`, `mc`, `none`), `Flux R` (Lax–Friedrichs with `α`,
   Rusanov with `f'`), `Scheme R` (WENO with a `Reconstruction`, MUSCL with a `Limiter`), the
   compact scheme data `Compact R` (`α`, `a`, `b`, closures).
2. The six topic files with every entry point of the Scope, bodies `sorry` except definitions
   from other entry points (pure from in-place), and the six `…Spec.lean` files with the
   specification theorems at `ℝ`, each with its proof tag, `sorry`. At least:
   - Stencils: `fornberg nodes x₀ m` solves the Vandermonde system (unique weights), the stencil
     is exact on polynomials of degree `< k`, the Taylor bound `|(Stencil.apply f) x − f⁽ᵐ⁾ x| ≤
     C h^{k−m} sup |f⁽ᵏ⁾|` for uniform offsets, the named stencils equal their closed forms
     (`central2` is `(f(x+h) − f(x−h)) / 2h`, …), `apply` with periodic boundary is the convolution
     sum.
   - Derivatives: `derivative f x s cfg` with explicit step and no extrapolation is the central
     difference quotient; one Richardson level of an `O(h²)` central difference is `O(h⁴)` for
     `C⁵` functions; `gradient`, `jacobian`, `hessian` entries are the 1D formulas along the
     coordinates; the error estimate is the difference of the last two Richardson levels.
   - Operators: the matrix form equals the operator (`toMatrix s bc n *ᵥ u = apply s bc u`), the
     tridiagonal data equals the matrix, the 1D Dirichlet negative Laplacian is symmetric positive
     definite (`Matrix.PosDef`) with the eigenvalues `(4/h²) sin²(kπ/(2(n+1)))` (`Proof: hard`),
     the 2D Laplacian is the sum of the two axis operators, Neumann and periodic operators
     annihilate constants, consistency of second order (from the stencil theorem).
   - Reconstruction: the substencil reconstructions are exact for polynomials of degree `< r`
     from their cell averages; the combination of the three 3-cell reconstructions with the
     linear weights `d = (1/10, 3/5, 3/10)` is the 5-cell reconstruction; the nonlinear weights
     are convex (`ωₖ ≥ 0`, `Σ ωₖ = 1`), so the WENO value lies between the min and max of the
     substencil values; constants are reproduced; ENO chooses the stencil with the smaller
     undivided difference (by definition) and reconstructs a polynomial of degree `< r` exactly;
     on smooth data `ωₖ = dₖ + O(h²)` for WENO-JS and `O(h⁴)` for WENO-Z (`Proof: hard`), so
     WENO5 is fifth order on smooth data (`Proof: hard`).
   - Conservation laws: the fluxes are consistent (`F(u, u) = f(u)`) and monotone when
     `α ≥ sup |f'|` (Lax–Friedrichs) or by construction (Rusanov); the semidiscrete scheme
     conserves `Σ uᵢ` with periodic boundaries; the limiters lie in Sweby's TVD region
     (`0 ≤ φ(r) ≤ min(2r, 2)`, `φ(1) = 1`); the SSP-RK3 step of `ODE.step (.custom sspRK3 3)`
     equals the Shu–Osher convex combination of three forward Euler steps (routine), so it is
     TVD whenever forward Euler is; forward Euler with a monotone flux is TVD under the CFL
     condition (Harten's lemma, `Proof: planned`); the WENO rhs with constant data is zero.
   - Compact: the schemes are exact on polynomials of degree `≤ 4` (`≤ 6` for the sixth-order
     one), the tridiagonal system is strictly diagonally dominant for `|α| < 1/2`, so
     `solveTridiagonal` / `solveCyclicTridiagonal` return `some`
     (`LinearAlgebra.solveTridiagonal_isSome_of_dominant`), the Taylor bound of the interior
     scheme.
3. `Internal/Theory/*.lean` definitions (no theorems needed yet): `fornbergWeights` (Mathlib
   only, as the Vandermonde solution), the Taylor remainder form of the truncation error,
   `undividedDifference`, `enoStencil`, `smoothnessIndicator`, `wenoWeights`, `limiterPhi`,
   `laxFriedrichs`, `rusanov`, `sspRK3Step`; `Internal/Impl/Tableau.lean` or similar for the SSP
   tableaus if `Types.lean` needs them (as `ODE.Types` imports `Impl.ODE.Tableau`).
4. `Examples.lean`: one small example per topic at `Float` (`noncomputable` where the body is
   `sorry`): a central difference of `sin`, a Jacobian, the 1D Poisson solve, a WENO5
   reconstruction of a step, linear advection by WENO5 + SSP-RK3 through `ODE.solveFixed`, a
   compact derivative. A test scaffold `SciLeanRebornTests/FiniteDifferences.lean` registered in
   the test runner. `comparison.json`: `diff.finite` to `api`; new area `pde` ("Finite differences
   and conservation laws") with rows `pde.stencils`, `pde.operators`, `pde.weno`,
   `pde.conservation`, `pde.compact` (status `api`; SciPy has no equivalents beyond
   `sparse.diags` / `linalg.solve_banded`; Julia: `FiniteDifferences.jl`, `FiniteDiff.jl`,
   `SummationByPartsOperators.jl`, `MethodOfLines.jl`, `Oceananigans.jl` `WENO(order = 5)`,
   `Trixi.jl`; GSL: `gsl_deriv_*` only; Python `findiff`, `pyweno` go in the notes); run
   `scripts/comparison_site.py`; README row and status paragraph; `design.md` §5 gets a short
   §5.7 pointing to this plan.

Questions the phase answers in this note for the review, each with options and a
recommendation (the decided answers are then recorded here and Phases 2–7 revised to match):

- **Q1. Stencil representation.** (a) `Stencil R k` with `offsets : Fin k → ℤ` (or `Array Int`)
  and `weights : R^[k]`, `derivative : ℕ`, `order : ℕ`; (b) weights only, offsets implied as a
  centred window. *Recommendation:* (a): one-sided and asymmetric stencils (boundary closures,
  upwind) need their offsets, and the Theory theorem is about the pair.
- **Q2. Uniform grids: a `Grid` record or explicit `(x₀, h)` arguments?** *Recommendation:*
  explicit `h` on the entry points (the data `R^[n]` carries `n`; `x₀` is never needed by a
  difference operator) and a `UniformGrid R n` record only for the examples and the conservation
  laws, where `x₀` matters for the initial data and the exact solutions.
- **Q3. Boundaries.** (a) an inductive `Boundary R` (`periodic`, `dirichlet (left right : R)`
  with ghost values, `neumann (left right : R)` with ghost values from the one-sided second-order
  formula, `oneSided` switching to Fornberg stencils of the same order near the boundary);
  (b) ghost cells supplied by the caller as padded data. *Recommendation:* (a), the padded form
  is how (a) is implemented and the caller should not see it; wide stencils (WENO5 needs three
  ghost cells) are handled inside.
- **Q4. Numerical differentiation result.** (a) a `Result R` with the value, an error estimate,
  the number of evaluations and a `Status` (`converged`, `maxLevels`, `stepTooSmall`), as
  `gsl_deriv_central` and `scipy.differentiate.derivative`; (b) a bare value. *Recommendation:*
  (a) for `derivative`, and the bare tensors for `gradient`, `jacobian`, `hessian` (one fixed
  formula each, no extrapolation, as `approx_fprime`); the Richardson table and the automatic
  step (`machinePrec^{1/3} · max 1 |x|` for central, `machinePrec^{1/2}` for forward) in
  `Config`.
- **Q5. Operators: closures, tridiagonal data or dense matrices?** *Recommendation:* all three,
  with one body: `apply s bc h u` (and `applyInPlace`) is the operator, `tridiagonal s bc h n`
  gives the `(l, d, u)` arrays of a 3-point stencil for `solveTridiagonal`, `toMatrix s bc h n :
  R^[Fin n, Fin n]` is for small `n`, tests and Theory. The 2D operators act along an axis of
  `R^[n, m]` (`applyAxis`), the 5-point Laplacian is their sum; the Poisson examples use
  `solveTridiagonal` (1D) and `cg` with the closure (2D).
- **Q6. Reconstruction interface.** (a) `reconstruct method bc u : R^[n] × R^[n]` returning
  `u⁻ᵢ₊₁/₂` and `u⁺ᵢ₊₁/₂` for `i = 0, …, n − 1` (periodic: `n` interfaces; otherwise the last
  interface uses ghost cells); (b) a single biased reconstruction with a direction flag, called
  twice. *Recommendation:* (b) as the Impl (`reconstructLeft`, `reconstructRight`, sharing the
  smoothness indicators through mirrored stencils) and (a) as the entry point, since the schemes
  always need both; cell averages as input, which the finite-difference WENO (reconstructing split
  fluxes) also uses.
- **Q7. Conservation laws: how much of a solver?** (a) only `rhs` (+ `rhsInPlace`) and the SSP
  tableaus, time stepping through `ODE.solveFixed` / `solveFinalInPlace` in the examples; (b) a
  `solveConservationLaw` entry point with a CFL-based step. *Recommendation:* (a) plus one
  convenience `cflStep f' u h cfl` (the largest stable step), so that the ODE area is the only
  time integrator in the library; (b) only if the review asks.
- **Q8. What is proved and what is measured.** Proved at `ℝ`: exactness on polynomials,
  Taylor bounds, convexity of the WENO weights, consistency and monotonicity of the fluxes,
  conservation, the limiter region, the SSP convex-combination identity, diagonal dominance of
  the compact systems. `Proof: hard` (stated, may stay `sorry`): the WENO smooth-data weight
  asymptotics and fifth order, the Laplacian eigenvalues. `Proof: planned`: Harten's lemma.
  Measured only: convergence orders at `Float`, overshoots at discontinuities, timings.
  *Recommendation:* as listed; the review may move items between the groups.
- **Q9. Compact schemes: keep, and which?** *Recommendation:* keep Phase 7 as the last and
  optional phase with Lele's tridiagonal first-derivative schemes of orders 4 and 6 and the
  fourth-order second derivative, periodic and with Lele's third-order one-sided closures; the
  pentadiagonal and spectral-like families only if asked. Drop the phase if the review prefers a
  shorter plan.
- **Q10. Performance targets (N9).** *Recommendation:* every operator is `O(n k)` with no
  allocation in the loop; `rhs` for WENO5 computes the five-point formulas per interface in
  scalars; targets within a small factor of a NumPy-vectorized implementation for
  `n = 10⁴ … 10⁵` (benchmarks `pde.operators` and `pde.conservation`); native kernels stay gap
  N9.

Exit criterion: the general one with `sorry` allowed in the new entry points and theorems; the
gate judges the skeleton against the existing base files for style (docstrings as contracts,
full function types, data for methods, in-place variants), checks that no other area's file
changed, that `scripts/check_layout.py` passes and `lake exe scileantests` still passes; the
phase ends with the review `decision` (the questions above, answered in the plan note).

Outcome: the gate passed after the API was reworked in six steps (derivatives take a `Stencil`;
the window helpers moved to Theory and the WENO parameters have defaults; `ConservationLaw`;
`Compact` as a stencil; `UniformGrid` removed with one argument order; this note rewritten). The
owner reviewed the result on 2026-10-15 and accepted the recommendations of Q1–Q10 as written.

### API at a glance

**Reworked after the owner's PR comment of 2026-10-15** ("the public API does not look very
readable; it defines structures and types for the sake of defining them instead of abstracting
the common patterns; rethink it"). The first skeleton had a type per topic (`Derivatives.Kind`,
`UniformGrid`, `Compact` coefficients, window functions, `Flux` with functions, a `Config` that
three of its four readers ignored). The reworked API has a few shared abstractions and one
argument order:

- **`Stencil R k`** (offsets, unit-spacing weights, derivative, order) is the one object of
  "a finite difference formula". The difference quotient of `derivative`, `gradient` and
  `jacobian` is a `Stencil` applied by `Stencil.applyAt` (default `Stencil.central2`); grid
  operators are `Stencil.apply` / `applyAxis` / `toMatrix` / `tridiagonal`; a compact scheme is
  an implicit stencil, `Compact` = a left coupling `α` plus a right-hand `Stencil`.
- **`Boundary R`** (`periodic`, `dirichlet`, `neumann`, `oneSided`) is the one boundary
  treatment of every operator on grid data.
- **`ConservationLaw R` plus `Scheme R`**: the equation `uₜ + f(u)ₓ = 0` is one value
  (`flux`, `speed`), the method is `Scheme.weno rec` or `Scheme.muscl lim flux`, and
  `rhs law scheme bc h u` is the semidiscrete right-hand side. `Flux` and `Limiter` are plain
  choices (no functions).
- **One argument order.** Implicit sizes first, then `(method) (bc) (h) (data)`:
  `Stencil.apply s bc h u`, `laplacian1D bc h u`, `laplacian2D bc hx hy u`,
  `reconstruct method bc ū`, `rhs law scheme bc h u`, `Compact.applyPeriodic c h u`;
  `poisson1D h f (left right := 0)` is the one exception (Dirichlet only). No grid type; the
  spacing is always an argument.
- **Defaults are the standard scheme**: `.weno5` is Jiang–Shu with `ε = 1e-6`, `p = 2`;
  `.wenoZ5` is `ε = 1e-40`, `p = 1`; `Stencil.central2` and `step := none` (automatic step).

The six examples as the user writes them (`SciLeanReborn/Examples.lean`):

```lean
-- derivative of sin at 1, Richardson by default, with value / error / status
FinDiff.Derivatives.derivative Float.sin 1 FinDiff.Stencil.central2
-- Jacobian of (x, y) ↦ (x y, x + sin y)
FinDiff.Derivatives.jacobian (fun x : Float^[2] => ⊞[x[0] * x[1], x[0] + Float.sin x[1]]) ⊞[1.0, 2.0]
-- -u'' = 1 on (0, 1), u(0) = u(1) = 0, 99 nodes, h = 0.01
FinDiff.poisson1D 0.01 (Tensor.ofFn fun _ : Fin 99 => (1 : Float))
-- WENO5 interface values of a step (u⁻, u⁺)
FinDiff.reconstruct .weno5 (.dirichlet 0 1) ⊞[0.0, 0, 0, 0, 1, 1, 1, 1]
-- linear advection: flux u, speed 1, WENO5 + SSP-RK3 through the ODE area
ODE.solveFixed (fun _ u => FinDiff.rhs ⟨id, fun _ => 1⟩ .weno .periodic h u)
  0 t1 u0 steps (.custom FinDiff.sspRK3 3)
-- sixth-order compact derivative on a periodic grid
FinDiff.Compact.applyPeriodic FinDiff.Compact.first6 h u
```

The rest of this section records the settled details and the answers to Q1–Q10 for the new
signatures.

### Skeleton: settled details and questions for the review

Choices made in `FiniteDifferences/Types.lean` (names may still change at the review):

- **Unit-spacing weights.** `Stencil.weights` are for `h = 1`; the value at node `i` is
  `(∑ⱼ wⱼ u_{i+oⱼ}) / h ^ derivative`, and the entry points divide by `h ^ derivative`. So a
  `Stencil` is built once (by Fornberg) and used on any grid.
- **`Vector ℤ k` offsets.** `Stencil.offsets : Vector ℤ k` (as `LU.perm : Vector (Fin n) n`),
  signed grid units, with `weights : R^[k]` of the same length: Q1(a). `derivative` and `order`
  are fields (`order` is the formal order, the exponent of `h` in the error).
- **`Limiter.none`.** The piecewise-constant reconstruction (`φ ≡ 0`), so
  `Scheme.muscl .none flux` is the first-order scheme of Harten's lemma; an unlimited slope is not
  TVD and is not offered.
- **Ghost conventions.** `Boundary.dirichlet left right` gives the values at the ghost nodes `-1`
  and `n`; further ghosts of wide stencils are by linear extrapolation of the two nearest nodes.
  `neumann left right` gives the end derivatives; ghosts `u₋ⱼ = u_j - 2 j h left`,
  `uₙ₋₁₊ⱼ = u_{n-1-j} + 2 j h right`. `oneSided` uses shifted Fornberg stencils of the same width.
  `periodic` is indices modulo `n`. `Reconstruction.ghostCells` is the number of ghost cells
  provided per side (`2, 3, 2, 3, 3` for `eno2, eno3, weno3, weno5, wenoZ5`); see the interface
  convention below. The extrapolation rule for wide Dirichlet stencils is a choice for the review
  (Q3).
- **Default `ε` and `p`.** Jiang–Shu `ε = 1e-6`, `p = 2` for `weno3`/`weno5`; Borges et al.
  `ε = 1e-40`, `p = 1` for `wenoZ5`. They are the defaults of the constructor arguments, so
  `.weno5` alone is the standard scheme; the values are quoted from memory and unchecked
  (docstrings say so).
- **One value for the equation.** `ConservationLaw R` is `{ flux : R → R, speed : R → R }`
  (`f` and `f'`); `rhs law scheme bc h u`, `rhsInPlace` and `cflStep law u h cfl` take it, so the
  flux is given once and no entry point has a separate `f'`. `Flux` carries no functions:
  `laxFriedrichs α`, `globalLaxFriedrichs` and `rusanov`; `Flux.eval flux law α a b` takes the
  global speed `α` of the data (read by `globalLaxFriedrichs` only), which `rhs` computes with
  `ConservationLaw.globalSpeed`.
- **WENO splitting speed.** `Scheme.weno rec` splits `f^± = (f u ± α u) / 2` with the global
  `α = maxᵢ |f' uᵢ|` of the current data (`law.globalSpeed u`); there is no `Flux` argument.
  `Scheme.weno` is WENO5 and `Scheme.muscl` is minmod with Rusanov by default.
- **Numerical differentiation.** The difference quotient is a `Stencil` (default
  `Stencil.central2`), evaluated by `Stencil.applyAt`; there is no separate `Kind`.
  `derivative f x s cfg` takes `Derivatives.Config` = `step : Option R := none` (`none`
  automatic), `levels := 4`, `factor := 2`, `rtol := 1e-8`, `atol := 1e-12`, the fields that
  `derivative` reads. `gradient`, `jacobian` take `(s) (step : Option R)` and `hessian` only
  `(step : Option R)`, no `Config`. The Richardson exponents follow from the stencil:
  `s.order`, then `+ 2` per level if `s.isSymmetric`, else `+ 1`; the automatic step is
  `machinePrec ^ (1 / (s.order + s.derivative)) · max 1 |x|`. `Result` has `value`, `error`,
  `evals`, `levels`, `status`, `succeeded`.
- **Compact schemes.** A scheme is an implicit stencil: `Compact R k` has the left coupling `α`,
  a right-hand `Stencil R k` (`rhs`, with the derivative and the order of the scheme) and
  `closure : Option Closure`; `Closure` is the coupling `α₀` plus a one-sided `Stencil R 4`
  (mirrored at the right end). `first4`, `first6`, `second4` and the closures are literal
  stencil data, so their closed forms are Spec theorems (`…_rhs_applyAt`) as for the named
  stencils. `applyPeriodic c h u` and `applyClosed c h u` are the two entry points, each reading
  only what it uses; `bands` and `rightSide` are in `Internal/Impl/Compact.lean`. Lele's
  formulas are quoted from memory and marked unchecked.
- **No grid type.** The skeleton had a `UniformGrid R n` (`x₀`, `h`, `node`) that no entry point
  took; it is removed. Every grid operator has the shape `(method) (bc) (h) (data)` with the
  implicit sizes first (module docstring of `Types.lean`); `poisson1D h f (left right := 0)` is
  the one exception, with named Dirichlet values.
- **Entry points (topic files).** Stencils: `fornberg nodes x₀ m`, `Stencil.uniform offsets m`
  (unit spacing, no `h`), the named `Stencil.forward1/backward1/forward2/backward2/central2/
  central4/secondCentral2/secondCentral4` (defined from `uniform`, so their closed forms are
  theorems), `Stencil.isSymmetric`, `Stencil.applyAt s f x h` (a function at a point) and
  `Stencil.apply s bc h u` / `applyInPlace` (grid data with a `Boundary`; the pure variant is
  the in-place one into a zero buffer). Derivatives: `derivative f x s cfg`, `gradient f x s
  step`, `jacobian f x s step` (`R^[J, I]`, column `i` along coordinate `i`), `hessian f x step`
  (central, automatic step `machinePrec^{1/4}`). Operators: `Stencil.applyAxis` / `applyAxisInPlace`, `laplacian1D`,
  `laplacian2D` (both with `InPlace`), `Stencil.toMatrix`, `Stencil.tridiagonal`,
  `poisson1D h f (left right := 0)`.
  Reconstruction: `reconstruct` / `reconstructInPlace` only; the window-level pieces
  (`substencilWeights r l`, `substencilValue`, `smoothnessIndicator`, `wenoWeights`,
  `wenoZWeights`, `enoShift`, `weno5Value`, …) are the Theory definitions in
  `Internal/Theory/Reconstruction.lean`, and the Spec states `reconstruct` through the
  dispatching `windowValue`, which names them (Q6).
  Conservation laws: `ConservationLaw` (`flux`, `speed`), `ConservationLaw.globalSpeed`,
  `Flux.eval`, `Limiter.phi`, `rhs` / `rhsInPlace law scheme bc h u`, `cflStep law u h cfl`,
  `sspRK2`, `sspRK3 : ODE.Tableau R _`. Compact: `Compact.first4/first6/second4`,
  `Compact.Closure.first3/second3`, `Compact.applyPeriodic c h u`, `Compact.applyClosed c h u`.
- **`toMatrix` is the linear part.** With `dirichlet l r` or `neumann l r` the operator is affine,
  `apply s bc h u = toMatrix s bc h n *ᵥ u + apply s bc h 0`; the matrix and band data are the
  linear part (the boundary values enter the right-hand side, as in `poisson1D`).
- **`derivative` error estimate.** `error` is `|value - value of the previous level|`; with
  `levels = 0` the quotient with step `step / factor` is also evaluated (four evaluations).
  `Config.levels := 4`, `rtol := 1e-8`, `atol := 1e-12` are choices for the review.
- **Rusanov monotonicity is not claimed.** The local-speed Rusanov flux is monotone only where
  the local speed dominates `|f'|` on the interval between the states (convex `f`), and not in
  general as a function of both arguments; the Spec states consistency and
  `eval rusanov = Theory.rusanov f f'` (`= laxFriedrichs (max |f' a| |f' b|)`) and monotonicity
  for the Lax–Friedrichs flux with `α ≥ sup |f'|`. Harten's lemma (`Proof: planned`) is stated
  for the Lax–Friedrichs flux.
- **Compact closure semantics.** `applyClosed` uses the closure at both ends and reads no ghost
  values (it is the `Boundary.oneSided` case), so there is no `Boundary` argument: `applyPeriodic`
  is the cyclic case and `applyClosed` the one-sided one; a scheme without a closure returns
  `none` from `applyClosed`. Lele's closure `α₀ = 2` is not diagonally dominant; the `isSome`
  theorem needs `|α₀| < 1`, and the Lele closure's solvability is a Phase 7 statement.
- **Spec helpers.** The Spec files define `cellAverage`, `IsWindow`, `totalVariation`,
  `Compact.residual`, `Compact.Closure.residual` and `Derivatives.unitVec`, used only in
  statements.

**Interface convention (settled).** `reconstruct method bc ū` returns `(u⁻, u⁺)` with
`u⁻ᵢ = u⁻ᵢ₊₁/₂` and `u⁺ᵢ = u⁺ᵢ₊₁/₂` for `i = 0, …, n - 1`: `n` interfaces, the interface `i + 1/2`
being the right end of cell `i`. With `periodic` the interface `n - 1/2` lies between cells `n - 1`
and `0`; otherwise it is the right end of the domain and uses ghost cells. The left end `-1/2` is
not returned. For substencils of width `r = ghostCells` (`2, 3, 2, 3, 3`), `u⁻ᵢ₊₁/₂` reads the
cells `i - (r - 1), …, i + r - 1` and `u⁺ᵢ₊₁/₂` the cells `i - (r - 2), …, i + r`; over
`i = 0, …, n - 1` this needs `r - 1` ghost cells on the left and `r` on the right. A non-periodic
`rhs` also needs the flux at `-1/2`, from the interface values `i = -1` (cells `-r, …, r - 1`
resp. `-(r - 1), …, r`), which `rhs` computes internally from the ghost cells: `r` per side. So
`ghostCells = r` is the number provided on each side, and `Types.lean` says so (it no longer
speaks of `n + 1` interfaces).

### Questions for the review: what the skeleton chose

The answers below are tied to the names and signatures in the topic files. *Recommendation* is
what the skeleton implements; the owner's decision may change it, and Phases 2–7 are then revised.

- **Q1. Stencil representation.** *Skeleton:* (a), `Stencil R k` with `offsets : Vector ℤ k`,
  `weights : R^[k]` (unit spacing), `derivative`, `order`; `Stencil.uniform offsets m` builds the
  Fornberg stencil, the named stencils (`central2`, `central4`, `forward1`, …) are defined from
  it. *Alternatives:* (b) weights only with a centred window, or `Fin k → ℤ` / `Array Int`
  offsets. *Recommendation:* keep (a) with `Vector ℤ k`, which has the length in the type like
  `weights` and `LU.perm`; (b) cannot express boundary closures or upwind stencils.
- **Q2. Uniform grids.** *Skeleton:* explicit `h` on every entry point (`Stencil.apply s bc h u`,
  `laplacian2D bc hx hy u`, `rhs law scheme bc h u`, `Compact.applyPeriodic c h u`;
  `reconstruct`'s data is cell averages and needs no spacing); there is no grid type (the first
  skeleton's `UniformGrid R n` was taken by no entry point and is removed; examples build
  `x₀ + i h` directly). One argument order everywhere: implicit sizes, method, `bc`, `h`, data.
  *Alternative:* a grid record argument everywhere. *Recommendation:* keep; a difference
  operator never needs `x₀` and the record would be one more argument that is never read.
  Anisotropic spacings in 2D are two arguments `hx hy`.
- **Q3. Boundaries.** *Skeleton:* (a), `Boundary R` = `periodic | dirichlet left right |
  neumann left right | oneSided`; the Dirichlet values are those at the ghost nodes `-1` and
  `n`, wider stencils get linear extrapolation of the two nearest nodes; Neumann ghosts are
  `u₋ⱼ = u_j - 2 j h left`; `oneSided` is shifted Fornberg stencils (requires `n ≥ k`).
  *Alternatives:* (b) the caller supplies padded data (`R^[n + 2 g]`); for wide stencils, Dirichlet
  with odd reflection about the boundary value instead of extrapolation. *Recommendation:* (a)
  with the extrapolation as written; it is the weakest rule that keeps the operator affine in
  `u` (which `toMatrix` needs) and it is documented per constructor. If the review prefers no
  hidden rule, the replacement is requiring `k ≤ 3` for Dirichlet and Neumann (one ghost node
  suffices) and sending wide stencils to `oneSided`.
- **Q4. Numerical differentiation result.** *Skeleton:* (a) for `derivative`: `Derivatives.Result`
  with `value`, `error` (distance to the previous Richardson level), `evals`, `levels`, `status`
  (`converged`, `maxLevels`, `stepTooSmall`); `gradient`, `jacobian`, `hessian` return bare
  tensors (`R^[I]`, `R^[J, I]`, `R^[I, I]`) with one formula per entry, no extrapolation.
  `Config`: `step : Option R := none` (automatic: `machinePrec^{1/(p + m)} · max 1 |x|` for the
  stencil of order `p` and derivative `m`: `1/3` for `central2`, `1/2` for `forward1`, `1/4` for
  the second differences of `hessian`), `levels := 4`,
  `factor := 2`, `rtol := 1e-8`, `atol := 1e-12`; `gradient`, `jacobian`, `hessian` take the
  stencil and the step directly (they read nothing else). *Alternatives:* (b) bare value;
  `Result` also for `gradient`; other defaults (SciPy: `order = 8`, `maxiter = 10`,
  `initial_step = 0.5`, `atol = 0`, `rtol = √eps`). *Recommendation:* (a) as written. The
  defaults are choices for the review: `levels = 4` with `factor = 2` gives five rows, enough for
  `O(h⁸)` central quotients; `rtol`/`atol` are `√eps`-scale, near what `Float` can resolve for the
  automatic step.
- **Q5. Operators.** *Skeleton:* all three from one stencil: `Stencil.apply` / `applyInPlace`
  (closures for `cg`, `lanczos`), `Stencil.tridiagonal s bc h n : R^[n] × R^[n] × R^[n]` for
  `solveTridiagonal` / `solveCyclicTridiagonal`, `Stencil.toMatrix s bc h n : R^[n, n]`;
  `apply s bc h u = toMatrix … *ᵥ u + apply s bc h 0` (the matrix is the linear part).
  2D: `Stencil.applyAxis s axis bc h u`, `laplacian2D` is the sum. `poisson1D h f (left right := 0)`
  returns an `Option`. *Alternatives:* operators as structures with a matrix field; a 2D Poisson
  entry point with `cg`. *Recommendation:* as written (an operator is data of the stencil and
  the boundary, which keeps the API able to hold SBP operators later); the 2D Poisson solve stays
  an example.
- **Q6. Reconstruction interface.** *Skeleton:* (a) as the entry point, `reconstruct method bc ū :
  R^[n] × R^[n]` and `reconstructInPlace` (two destination buffers), with the interface
  convention above; the window-level building blocks are not public: they are the Theory
  definitions (`substencilWeights`, `substencilValue`, `smoothnessIndicator`, `wenoWeights`,
  `wenoZWeights`, `enoShift`, `weno5Value`, …) that the Spec statements name; the right-biased
  value is the left-biased one on the mirrored window. The WENO parameters have the
  Jiang–Shu / Borges defaults. *Alternative:* (b) only a biased reconstruction with a direction
  flag. *Recommendation:* (a) with the Theory definitions as the reference.
- **Q7. Conservation laws.** *Skeleton:* (a): `rhs` / `rhsInPlace law scheme bc h u` with the
  equation as one `ConservationLaw` value (`flux`, `speed`), `Scheme.weno rec` (global
  Lax–Friedrichs splitting) and `Scheme.muscl lim flux`, `Flux.eval`,
  `ConservationLaw.globalSpeed`, `Limiter.phi`, `cflStep law u h cfl`, and `sspRK2`, `sspRK3 : ODE.Tableau R _` (used with
  `ODE.Method.custom`); time stepping only through the ODE area. *Alternative:* (b) a
  `solveConservationLaw` with a CFL-based step. *Recommendation:* (a); (b) is a two-line wrapper
  the review can ask for. Rusanov monotonicity is not claimed (see above): the Spec states
  consistency, `rusanov = laxFriedrichs (max |f' a| |f' b|)`, and monotonicity of Lax–Friedrichs.
- **Q8. Proved and measured.** *Skeleton:* as listed in Q8 of the phase text: the Spec files state
  at `ℝ` the Vandermonde system and uniqueness, exactness and Taylor bounds, closed forms,
  Richardson `O(h⁴)`, matrix/band/operator agreement, positive definiteness, convexity and
  bounds of the WENO weights, flux consistency and monotonicity, conservation, Sweby's region,
  the SSP identities, dominance of the compact systems; `Proof: hard`: the eigenvalues,
  `wenoWeights_smooth`, `wenoZWeights_smooth` and the `weno5` / `wenoZ5` fifth-order
  statements; `Proof: planned`: `euler_tvd_laxFriedrichs` (Harten). Measured only: orders at
  `Float`, overshoots, timings. *Recommendation:* as written; the smooth-data statements assume
  fixed `ε > 0` and conservative smoothness (`C⁵`/`C⁶`) and are the ones to relax or drop first
  if proofs stall.
- **Q9. Compact schemes.** *Skeleton:* kept: `Compact R k` (`α`, a right-hand `Stencil R k`,
  `closure`), `Compact.first4`, `first6`, `second4`, closures `Closure.first3`, `second3`
  (a coupling and a one-sided `Stencil R 4`), and `Compact.applyPeriodic c h u : Option`
  (`solveCyclicTridiagonal`) and `Compact.applyClosed c h u : Option` (closure rows at both ends
  and `solveTridiagonal`). *Alternatives:* drop Phase 7; add pentadiagonal
  and spectral-like families. *Recommendation:* keep Phase 7 last and optional, as written;
  Lele's closure `α₀ = 2` is not diagonally dominant, so its solvability is a Phase 7 statement,
  and the first-row closure is third order (the global order of `first6` is limited by it).
- **Q10. Performance targets (N9).** *Skeleton:* none beyond the signatures: in-place variants
  `applyInPlace`, `applyAxisInPlace`, `laplacian1DInPlace`, `laplacian2DInPlace`,
  `reconstructInPlace`, `rhsInPlace` (pure variants defined from them), so that the loops can be
  allocation-free. *Alternative:* a native kernel (gap N9). *Recommendation:* the targets of the
  phase text (`O(n k)`, no allocation in the loop, a small factor of NumPy-vectorized code for
  `n = 10⁴ … 10⁵`, benchmarks `pde.operators` and `pde.conservation`); native kernels stay gap N9.

## Phase 2: Stencils [done]

Implement `Stencils.lean`: `fornberg` (Fornberg's recursion, weights of the `m`-th derivative
at `x₀` on nodes `R^[k]`, `O(k² m)`), `Stencil.uniform offsets m` (Fornberg on the offsets at unit
spacing; the entry points scale by `h^{−m}`), the named stencils, `Stencil.apply` / `applyInPlace` with every `Boundary`
of `Types.lean` (periodic by index arithmetic; `oneSided` by precomputed Fornberg boundary
stencils of the same order; ghost values for Dirichlet/Neumann). Theory: `fornbergWeights` as
the unique solution of the Vandermonde system (Mathlib's `det_vandermonde` for distinct nodes),
exactness on polynomials of degree `< k`, the Taylor bound for uniform offsets. Spec: `fornberg`
at `ℝ` equals the Theory weights (the recursion solves the system: prove the recursion's
invariant, or verify the system against the computed weights by `Fin` sums); `apply` with
periodic boundary is the convolution sum; the named stencils equal their closed forms. Tests:
Fornberg's tables (weights up to order 8 as exact rationals read at `Float`), the NumPy
Vandermonde solve, nonuniform nodes, every boundary on small arrays, order of convergence of
`central2`/`central4` on `sin` (Findings). Comparison row `pde.stencils` to `done`.

**Settled details (as built).**

- The `oneSided` window: the nearest `k` nodes, `0 … k-1` at the left boundary and `n-k … n-1`
  at the right, left first; the Fornberg weights of each boundary node are computed once before
  the loop. An interior node (stencil fits) reads `u` directly for every `bc`. *Decided (b),
  2026-10-16 (Phase 4 step s1):* the window is the nearest `w = min (max k (order + derivative)) n`
  nodes (`Stencil.windowWidth`), so that the boundary rows keep the formal order: row 0 of
  `central2` is `(-3 u₀ + 4 u₁ - u₂) / (2 h)`, `central4` gets 5-node windows and
  `secondCentral2` 4-node ones; `forward1/2`, `backward1/2` and the non-symmetric
  `Stencil.uniform` have `order + derivative = k` and do not change.
- Neumann: the mirrored index is clamped to the nearest node when it falls beyond the grid.
- `n < k` (after (b): `n < max k (order + derivative)`): the window is the whole grid
  (`w = windowWidth s n`), so the result is total with no
  out-of-range read: the derivative of the interpolant of all `n` nodes (`0` if `n ≤ derivative`).
- `m ≥ k`: `fornberg` short-circuits to the zero weights.
- The scale `h ^ derivative` is computed once per call.
- Layout for later phases: `Internal/Impl/Stencils.lean` (`fornberg` with `prodDiff`, `newRow`,
  `oldRow`, `nodeStep`, `table`; `read`, `reach`, `boundaryWeights`, `Stencil.isOneSided`,
  `Stencil.nodeSum`, `applyInPlace`), `Internal/Theory/Stencils.lean` (`fornbergWeights_moments`,
  `_unique`, `_of_le`, `_eq_lagrange`, `truncationError_le_of_moments`) and
  `Internal/Theory/Fornberg.lean` (Mathlib-only mirror `fornbergRec`, proved equal to
  `fornbergWeights`). The Impl and Spec share the named `Stencil.isOneSided` and
  `Stencil.nodeSum`: inline `match`es are distinct matcher constants and do not unify.
- For Phase 4: `Stencil.applyInPlace_get_of_ne_oneSided` (entry = sum of `read` over `i + oⱼ`,
  `bc ≠ .oneSided`) and `Stencil.applyInPlace_get_interior` (nodes whose stencil fits, every
  `bc`) are in `Internal/Spec/Stencils.lean`; `toMatrix` / `tridiagonal` should build on them.
- `applyInPlace` never reads `dst`; entry `i` is `Spec.FinDiff.entry s bc h u i`. For `n < k`
  and `oneSided` the window is the whole grid, so `toMatrix` rows there are not the `k`-node ones.
- The Spec statements `fornberg_moments` / `fornberg_unique` take `m < k` but do not need it.

**Findings.**

- `Float` accuracy of `fornberg` against Fornberg's tables (exact rationals): the largest error
  is 2.2e-15 for the centred tables (weights up to 2.9) and 2.8e-14 for the one-sided ones
  (weights up to 65). Against the NumPy Vandermonde solve on nonuniform nodes (weights up to
  1.5e3) the largest difference is 1.4e-12, which is the ill-conditioning of the Vandermonde
  solve itself, not of the recursion.
- Measured orders on `sin`: `central2` 1.99–2.00 and `central4` 3.98–4.00, on the periodic grid
  (n = 16…512) and with `applyAt` at x = 1 (h = 0.4/2ⁱ); they match NumPy.
- No theorem of `StencilsSpec` is `Proof: hard` (all 15 are proved), and no `GAP` was used.
- **Question for the owner (not a change).** `Boundary.oneSided` says "so that the formal order
  is kept". With `k` window nodes this holds as exactness on polynomials of degree `< k`, but for
  the centred named stencils the boundary rows have order `k − m`, one less than `Stencil.order`.
  Keeping the order would need `order + derivative` nodes and `n ≥ k + 1`, against
  `OperatorsSpec`'s `k ≤ n`. **Decided (b) on 2026-10-16:** the boundary rows keep the formal
  order, with the window of `max k (order + derivative)` nodes (`Stencil.windowWidth`); built in
  Phase 4 step s1, measured boundary orders in `testApply`.

## Phase 3: Numerical differentiation of functions [done]

Implement `Derivatives.lean`: `derivative f x s cfg` (a stencil, central by default, Richardson
table up to `cfg.levels`, exponents from `s.order` and `s.isSymmetric`, stop when the estimate
converges or the step gets below `machinePrec · max 1 |x|` (the clause "stop when the estimate stops
decreasing" is not built, see the question below); `Result` with value, error estimate,
evaluations, status),
`gradient f x s step : R^[I]`, `jacobian f x s step : R^[J, I]`,
`hessian f x step : R^[I, I]` (central second differences, symmetrized), with the automatic step from `machinePrec` and the scale of
`x`. Theory: the Richardson recurrence and its order gain for even expansions (from Taylor),
the coordinate formulas. Spec: `derivative` with an explicit step and `levels = 0` is
`s.applyAt f x h` (the central quotient for `central2`); the Richardson table at `ℝ` is the Theory recurrence; the entries of `gradient` /
`jacobian` / `hessian`. Tests: against `scipy.differentiate.derivative`, `jacobian`, `hessian`
and `optimize.approx_fprime` on the functions of `Examples.lean` (Rosenbrock, `exp`, `sin`, the
Lotka–Volterra right-hand side); the accuracy of the automatic step at `Float` (Findings).
`Examples.lean`: an FD gradient passed to `Optim.minimize` as the `fg` oracle and an FD Jacobian
passed to `Roots.newtonSystem` (examples only; the other areas do not change). Comparison row
`diff.finite` to `done`, benchmark `diff.finite` (a 100-dimensional gradient and a `50 × 50`
Jacobian).

**Findings** (Phase 3, measured by `testSciPy`, `testDerivative` and `testGradient` of
`SciLeanRebornTests/FiniteDifferences.lean`; SciPy 1.16.2, NumPy 2.3.3, `reference/plan_values.py`).

- **Accuracy of the automatic step** of `derivative` (`central2`, default tolerances,
  `h₀ = machinePrec ^ (1/3) · max 1 |x|`, `levels = 0 … 4`), relative error:
  `sin` at `x = 1e-3`: `6e-12` (`levels = 0`), `3e-14` (`levels ≥ 1`); at `x = 1`: `9e-12`; at
  `x = 1e3`: `6e-6` for `levels = 0` (truncation, `maxLevels`), `3e-11` for `levels ≥ 1`;
  `exp` at `1e-3`: `2e-11` and `6e-12`; at `1`: `5e-12` and `1e-11`. Every run with `levels ≥ 1`
  stops with `converged` at level 1 (4 evaluations; `1e3` for `sin` at level 2, 6 evaluations):
  the default `rtol = 1e-8` is far above the rounding level `machinePrec / h ≈ 4e-11`, so with the
  automatic step the Richardson table never goes beyond level 1 or 2. `exp` at `1e3` overflows:
  the quotient is `NaN`, the status `stepTooSmall`, `levels = 0`, `evals = 4`.
- **The estimate is not a bound at the rounding level.** `sin` at `1` with the automatic step has
  `error = 0` (the two quotients agree to the last bit) while the true error is `5e-12`. The
  tests therefore bound the automatic step by `4 machinePrec max 1 |f| / h₀` plus the estimates.
- **`gradient` / `jacobian` / `hessian` with the automatic step**, Rosenbrock at `(-1.2, 1)`
  (absolute error): gradient `2.2e-8` (`central2`), `1.1e-5` (`forward1`), `4.2e-12`
  (`central4`); Hessian `3.5e-6` (entries `≈ 1e3`); Lotka–Volterra Jacobian at `(10, 5)` `4.8e-11`,
  `0`, `1.6e-12` and Hessians of its components `0` (the function is bilinear, so the
  differences are exact up to rounding).
- **Agreement with SciPy.** `optimize.approx_fprime` (forward differences, `ε = 1.49e-8`):
  `gradient` / `jacobian` with `forward1` and `some ε` agree **bitwise** (difference `0`).
  `scipy.differentiate.derivative` (`order = 8`): `derivative` with `step = some 0.5` and
  `levels = 4` agrees to `≤ 1e-14` (SciPy `11` evaluations, ours `10`; ours `|·−exact| ≤ 6e-15`);
  with the automatic step to `≤ 4e-11`. SciPy's `order = 2` reaches `maxiter` (status `-2`, error
  estimate `≈ 4e-7`); ours agrees with it to that estimate. `scipy.differentiate.jacobian` and
  `hessian` agree with `central2` (`h = 1e-5`) and `hessian` (`h = 1e-4`) to the truncation of the
  fixed step (`4.9e-8`, `6.2e-7`); SciPy's own values are within `3e-13` (Rosenbrock Jacobian) and
  `7e-12` (Hessian) of the analytic ones.
- **Increases of the error estimate before `converged`** (the "stop when the estimate stops
  decreasing" clause of the phase text, which the contract does not have). 60 cases (`sin`, `exp`
  at `x = 1e-3, 1, 1e3`; `central2`, `central4`, `forward1`; automatic step and `0.5`, `0.1`,
  `0.01`; `levels = 1 … 4`, `rtol = atol = 0` for the estimates; 12 `exp(1e3)` cases skipped):
  48 converge within 4 levels and **none** has an increase before the level that converges;
  the 12 that do not converge are all `forward1` (order 1, `maxLevels`), and 2 of them, with the
  automatic step (`h ≈ 1.5e-8`, rounding `≈ 1.5e-8` amplified by the combinations
  `2 D(h/2) - D(h)`), have increasing estimates (`1.5e-8, 9.9e-9, 8.8e-8, 8.4e-8` for `sin` at 1).
  Outside the converging prefix the estimate increases in 16 further runs (after convergence, so
  not seen by the loop). The rule is not implemented; `forward1` with the automatic step is the
  only place where it would matter, and there the value is already at the rounding level.
- **`Float` details.** Reuse of points makes `central4` with `factor = 2` cost `12` evaluations
  for `levels = 4` instead of `20`; `hessian` costs `1 + 2 n²` evaluations (19 for `n = 3`).
  `factor = 1` repeats the points (no reuse) and divides by `0` in the table (`NaN` values,
  `maxLevels`).
- **Benchmark `diff.finite`** (`SciLeanRebornTests/bench/problems/diff.finite.json` and
  `diff.finite.jacobian.json`; `lake exe scileanbench`, `python3 SciLeanRebornTests/bench/run_scipy.py`;
  same machine, 100 timed calls each after a warm-up; the machine was shared, so the times vary
  by a factor of about 2 between runs and the ratio is the stable number). `forward1` with
  `step = 1.4901161193847656e-8`, the formula of `optimize.approx_fprime`, `n + 1` evaluations
  in both runners:
  - gradient of the 100-dimensional extended Rosenbrock function: Lean `54–100 µs`, SciPy
    `0.78–2.2 ms` (ratio `14–24`); the checksum (sum of the gradient, reference `-1782`) is off by
    `1.8e-3` in Lean and `6.1e-5` in SciPy: both are rounding, `machinePrec |f| / h` per entry
    with `f ≈ 4700` (the sums in `f` are sequential in Lean and pairwise in NumPy), so `tol`
    is `1e-2`;
  - Jacobian of the 50-dimensional Broyden tridiagonal map: Lean `54–97 µs`, SciPy `0.43–1.3 ms`
    (ratio `8–14`); the sum of the entries (reference `-1`) is off by `1.2e-6` in both (the
    forward-difference truncation `h F'' / 2`).
  - **Overhead of the working copy.** Profiled with the same function: 51 evaluations of `F`
    (50 entries) cost `19 µs`, the whole Jacobian (including the point) `48 µs`, so
    `gradient` / `jacobian` themselves are about `0.4–0.6 µs` per coordinate: `O(n)` besides `f`,
    one set and one restore per call, no copy of `x` (the `xw.set` after `f` returns finds the
    array unshared). The first measurement was `438 µs`, on par with SciPy, and was **not** the
    Jacobian: `Tensor.ofFn` in `F` costs about `80 ns` per entry (`4 µs` per evaluation) and the
    checksum through the product index `J[(j, i)]` `70 ns` per entry; both are in the benchmark
    function, not the library, and the benchmark writes `F` as a `for_all_fast` loop on a zero
    tensor and sums the Jacobian through a flat `reindex`.
- No theorem of `DerivativesSpec` is `Proof: hard` (all 15 are proved); `sorry` and `GAP` were
  not needed.

**Settled details (as built).**

- **Automatic step.** `autoStep s x = machinePrec ^ (1 / (order + derivative)) · max 1 |x|`
  (`1/3` for `central2`, `1/2` for `forward1`, `1/5` for `central4`); `gradient` and `jacobian`
  use it per coordinate, with the scale `max 1 |xᵢ|` of that coordinate; `hessian` uses
  `machinePrec ^ (1/4) · max 1 |xᵢ|` (per coordinate), and the mixed difference divides by
  `4 hᵢ hⱼ`.
- **`stepTooSmall`.** Before each further quotient, `|hⱼ| ≤ machinePrec · max 1 |x|` stops with
  `stepTooSmall`, and so does a quotient that is not finite; at ℝ (`machinePrec = 0`, everything
  finite) this is exactly `hⱼ = 0`. The last diagonal entry, its level and its error are returned.
- **`levels = 0`.** The value is `D₀`; the quotient `D₁` is still computed (with the same checks),
  `error = |D₁ - D₀|`, the status is `converged` if `error ≤ atol + rtol · |D₀|` and `maxLevels`
  otherwise, with `levels = 0`.
- **`error = |value|`** when there is no second quotient (`stepTooSmall` at `D₀`).
- **Point reuse.** A point `(j, l)` with `oₗ ≠ 0` reuses the point `(j - d, l')` with
  `oₗ = oₗ' · factor ^ d`, `1 ≤ d ≤ j`, and only when `1 < factor` (with `factor = ±1` the points
  repeat and the count would be wrong); the value of every nonzero-offset point, reused ones
  included, is stored in the cache. For `central2` no point is reused (`2 (levels + 1)`
  evaluations, `derivative_central2_evals`).
- **Layout.** `Internal/Impl/Derivatives.lean` (`derivative`), `Internal/Impl/Gradient.lean`
  (`gradient`, `jacobian`, `hessian` and their loops), `Internal/Theory/Derivatives.lean`
  (Richardson table, error bounds, mixed difference), `Internal/Spec/Derivatives.lean` (the table
  at ℝ, the run, the bounds), `Internal/Spec/Gradient.lean` (the entry theorems).

**Question for the owner (not a change).** The phase text says to "stop when the estimate stops
decreasing"; this is **not implemented**. The reviewed contract has exactly three stop reasons
(the `derivative` docstring, the three `Status` constructors, the `DerivativesSpec` module doc "At
ℝ the status `stepTooSmall` does not occur for `h ≠ 0`", and `derivative_central2_evals`, which
counts `2 (levels + 1)` evaluations). A fourth stop (say `Status.noImprovement`) is a public
change: a new `Status` constructor, and `derivative_central2_evals` and the status theorems would
change. The Findings measured how often it would matter: of 60 cases none has an increase of the
estimate before the level that converges, 12 do not converge (all `forward1`), and only 2 of
those (the automatic step) have increasing estimates, where the value is already at the rounding
level. Recommendation: leave it as built; add it only if a user needs the early stop.

## Phase 4: Grid operators [done]

Implement `Operators.lean`: `apply` / `applyInPlace` with boundary conditions (reusing
`Stencil.apply`), `applyAxis` on `R^[n, m]`, `laplacian1D`, `laplacian2D` (and in place),
`tridiagonal`, `toMatrix`, `poisson1D h f (left right := 0)` (Dirichlet, by `solveTridiagonal`), and the 2D Poisson
solve as an example with `cg`. Theory: the matrix form, symmetry and positive definiteness of the
Dirichlet negative Laplacian (`Matrix.PosDef`; the eigenvalue theorem stays `Proof: hard` unless
it falls out), the kernel of the Neumann and periodic operators, second-order consistency. Spec:
`toMatrix` and `tridiagonal` against `apply` at `ℝ`; `laplacian2D` as the sum of the axis
operators; `poisson1D` solves the tridiagonal system. Tests: `scipy.sparse.diags` matrices,
`solve_banded`, the exact solutions of `−u'' = f` and `−Δu = f` (convergence order in
Findings), the `cg` iteration counts on the 2D Laplacian (and `Examples.cgLaplacian` /
`ritzValues` may now use the area's operator instead of their local `laplacian1D`: an example
change only). Comparison row `pde.operators` to `done`, benchmark `pde.operators` (2D Laplacian
apply at `512 × 512` and the 2D Poisson solve by `cg` at `128 × 128`).

**Findings.**

- Axis operators (s2): `Internal/Impl/Operators.lean` copies the 1D node sums with a reader
  `get : ℤ → R` in place of `getIn u` (`readBy`, `interiorSumBy`, `ghostSumBy`, `windowSumBy`,
  `nodeSumBy`, all `@[inline]`). `nodeSum s bc h u … = nodeSumBy s bc h n (getIn u) …` is `rfl`.
  `applyAxisInPlace` is `axis0InPlace` / `axis1InPlace`, and `laplacian2DInPlace` is
  `applyAxisSumInPlace` (`axis0Value + axis1Value`). Each writes each entry of `dst` once and never
  reads it; s2 used one flat loop over `p < n * m` (`i = p / m`, `j = p % m`), which s5 replaced by
  nested `i`, `j` loops (see the benchmark bullet).
- The generated C of the `Float` specializations (`.lake/build/ir/SciLeanRebornTests/FiniteDifferences.c`,
  the 45 loop functions of `axis0InPlace`, `axis1InPlace` and `applyAxisSumInPlace`) has no
  `lean_apply_*`, no closure and no `lean_box_float`. The readers are inlined. As in the 1D
  `nodeSum`, each node sum allocates the range object `0...k` of its inner `for_all_fast`.
- Measured (512 × 512, `secondCentral2`, best of 20): `laplacian2D` ≈ 25 ms, the 1D `apply`
  on `512²` nodes ≈ 12 ms (≈ 45 ns per node sum), and a nested `i, j` loop 24 ms (≈ 4 %
  faster; s2 kept the flat loop for the proof, s5 moved to nested loops, which the s10 Spec proof
  handles by `writeLoop2_get`). The cost per node is that of the Phase 2 node sum
  (integer index arithmetic, the range object), not of the 2D layout.
- Benchmark `pde.operators` (s5; `lake exe scileanbench`, `run_scipy.py`; SciPy 1.16.2, NumPy 2.3.3;
  18 cores shared with other jobs, so a clean window was needed: **the quiet numbers are those
  taken at load average 1.1–2.5**, minimum of 50 (20) calls; later rounds at load 10–30 were
  discarded or kept only as ratios):
  - `pde.operators` (`laplacian2D` at `512 × 512`, `.dirichlet 0 0`, sum of the entries, `u` built
    outside the timed call): Lean with the first kernel (reader `get : ℤ → R` and a
    `for_all_fast` over the `k` terms in every node sum, one flat loop with `p / m`, `p % m`)
    **14.05 ms** against NumPy slicing **2.84 ms** (4.9×, above the 3× that asks for tuning).
    The kernel was therefore changed in `Internal/Impl/Operators.lean`: an interior node
    (`L ≤ t`, `t + Rr < len`) is summed by `interiorFlat`, a tail loop (`flatTerms`, structural on
    the fuel, so no range object per node sum, which was an allocation per node and axis) over
    natural-number flat indices `base + shiftⱼ * stride` (`shiftⱼ = (oⱼ + L).toNat`, no `ℤ`
    arithmetic and no `colGet` bounds test), with the same terms in the same order (the checksum
    is bitwise the same, error `8.85e-9`); the boundary nodes still use `nodeSumBy`; the loops are
    nested (`i`, `j`) instead of one loop with `p / m`, `p % m`. Now **7.3 ms** (min of 3 runs
    7.30 / 7.30 / 7.41) against NumPy **2.84 ms**: 2.6× (median 7.6 against 4.35: 1.8×). The
    generated C of the loop has no allocation and no closure. `testAxis` (bitwise agreement with
    `apply` per line, and with the axis sum) and the `toMatrix` / `tridiagonal` tests pass
    unchanged. Rounding: the sum of `2.6e5` entries `(uᵢ₋₁ − 2uᵢ + uᵢ₊₁)/h²` of size up to `1.3e5`
    differs from the closed form `−(8/h²) cos²(π h/2) = −2105332.260852888` by `8.8e-9` (Lean) and
    `2.0e-8` (NumPy): `tol = 1e-6`.
  - `pde.operators.poisson2d` (`Examples.poisson2D 128`, `rtol = 1e-10`): **1 iteration** in both
    (the right-hand side is an eigenvector of the discrete Laplacian), `u_max` equal to the closed
    form of the discrete solution `0.9999011531953346` to `7e-16` (Lean) and `1.8e-15` (SciPy);
    3.55 ms (Lean, includes building `f` by `Tensor.ofFn` and three applications of `A`) against
    3.14 ms (SciPy, includes assembling the CSR matrix): 1.1×.
  - `pde.operators.cg2d` (the same operator, `b = 1`, a real `cg` run): both take **266
    iterations**, as in `testPoisson` (31, 66, 132, 266 for `n = 16 … 128`); `u_max` agrees with
    SciPy to `5e-15`; Lean **158 ms** (0.59 ms per iteration: the matvec `≈ 7.3 ms / 16 = 0.46 ms`
    plus the vector updates of `cgInPlace`, GAP N7) against SciPy **35.5 ms** (0.13 ms per CSR
    matvec): 4.5×. The remaining gap is the matrix-free five-point apply against a CSR
    `spmv`; a further speed-up would be the Laplacian kernel again (per node ≈ 28 ns: two node sums
    of three terms), not `cgInPlace`.
  - Under a loaded machine (load 10–30) the ratios in the same round were 1.9–2.1× for the
    Laplacian (11.75 / 5.80 ms, 12.5 / 6.7 ms) and 0.8× for `cg2d` (236 ms against 286 ms, SciPy's
    median 2.4 s: its BLAS threads suffer most), so absolute times are only meaningful for the
    quiet window above.
- Poisson (s4; `testPoisson`, SciPy 1.16.2, NumPy 2.3.3). `poisson1D` against `solve_banded`
  (equal to `1e-10`): `u = sin π x` (`left = right = 0`), `n = 15, 31, …, 1023`: max errors
  `3.22e-3, 8.04e-4, 2.01e-4, 5.02e-5, 1.25e-5, 3.14e-6, 7.84e-7`, orders `2.002, 2.001, 2.000,
  2.000, 2.000, 2.000`; `u = eˣ` (`left = 1`, `right = e`): `6.88e-5, 1.72e-5, 4.31e-6, 1.08e-6,
  2.69e-7, 6.74e-8, 1.68e-8`, orders `1.998, 2.000, 2.000, 2.000, 2.000, 2.000`: second order, as
  the consistency statement.
- `Examples.poisson2D n` (`−Δu = 2 π² sin π x sin π y`, `cgInPlace`, `rtol = 1e-10`), `n = 16, 32,
  64, 128`: max errors `2.83e-3, 7.54e-4, 1.95e-4, 4.94e-5` (equal to SciPy `cg` on
  `kron(I, T) + kron(T, I)`), orders against `log h` (`h = 1 / (n + 1)`) `1.992, 1.998, 1.999`.
  `converged` in `1` iteration (`matvecs = 3`), as SciPy: the right-hand side is an eigenvector of the
  discrete Laplacian, so this is no test of the counts. The counts are therefore also compared on
  `b = 1`: SciPy `31, 66, 132, 266`, ours `31, 66, 132, 266` (equal), about `2 n`.
- The eigenvalues of `−toMatrix secondCentral2 (.dirichlet 0 0) h 10` by `schur` with
  `tol = 1e-14` (13 QR steps; the default `tol = 0` does not deflate at `Float`) agree with
  `(4 / h²) sin² (k π / (2 (n + 1)))` to `1e-10` relative.
- Allocation: the operator of `poisson2D` is `(-1) •` applied to the result of
  `laplacian2DInPlace` (the generated C passes that buffer straight to `tensorScalImpl`), so the
  operator allocates no grid-sized buffer; the per-iteration grid temporaries are those of `cgInPlace`
  itself (`x + α • p`, `r - α • q`, `z + β • p`, GAP N7).
- `Examples.cgLaplacian` and `ritzValues` keep their local `Examples.laplacian1D`: the
  LinearAlgebra tests read `Examples.laplacian1D` (four places), which may not change, so the
  switch to `-FinDiff.laplacian1D (.dirichlet 0 0) 1` is not made.
- Eigenvalue theorem: `laplacian1D_eigen` fell out (sine eigenvectors by `sin(φ−θ) + sin(φ+θ) =
  2 sin φ cos θ`), so it is `Proof: medium` and proved, with `laplacian1D_neg_posDef`,
  `laplacian1D_consistent` (`h² M / 12`) and `Stencil.apply_const`. Nothing in `OperatorsSpec.lean`
  or `StencilsSpec.lean` depends on `sorry`.
- `oneSided` boundary orders (decision (b), measured in `testApply`): the rows keep the formal
  order; `secondCentral2` at node 0 gives order 3 on `sin` since `sin⁗(0) = 0`.

**Settled details (as built).**

- Files: `Internal/Impl/Operators.lean` (reader-generic node sums, axis kernels, `toMatrix`,
  `tridiagonal`), `Internal/Theory/Operators.lean` (Dirichlet Laplacian matrix, positive
  definiteness, eigenvectors, second-difference bound), `Internal/Spec/Operators.lean` (node-sum
  bridge, `toMatrix` entries, affine split, band = matrix), `Internal/Spec/Axis.lean` (axis operators
  and the 2D Laplacian), `Internal/Spec/Laplacian.lean` (the 1D Laplacian theorems, `apply_const`),
  `Internal/Spec/Poisson.lean` (`poisson1D`). The topic file `Operators.lean` and `OperatorsSpec.lean`
  are one-line delegations.
- `Boundary.homogeneous bc` (namespace `Impl.FinDiff.Boundary`, call it as a function, not by dot
  notation) sets the boundary values of `bc` to 0; `toMatrix` is the operator on the homogeneous
  boundary and `apply bc u = toMatrix *ᵥ u + apply bc 0`.
- Band rules of `tridiagonal`: `periodic` sums the weights by offset class `−1, 0, 1` on every row
  (offsets must lie in `{−1, 0, 1}`; repeated offsets add up; corners wrap); the other boundaries use
  the matrix entries `(i, i−1)`, `(i, i)`, `(i, i+1)` with `lower[0] = 0`, `upper[n−1] = 0`.
- `oneSided` window (decision (b)): `Stencil.windowWidth s n = min (max k (order + derivative)) n`.
- Eigenvalue theorem: proved, `Proof: medium`; no `sorry` left in the Operators topic.
- Spec file sizes: `Internal/Spec/Operators.lean` is 664 lines; it is machine-written, so the 400-line
  limit of the human files does not apply.
- `Examples.poisson2D n` uses `x0 = 0`, `rtol = 1e-10`, `h = 1 / (n + 1)` and the operator
  `fun u dst => (-1 : Float) • laplacian2DInPlace (.dirichlet 0 0) h h u dst`.

## Phase 5: ENO and WENO reconstruction [done]

Implement `Reconstruction.lean`: undivided differences, `eno2` / `eno3` (stencil choice by the
smaller undivided difference, Newton-form reconstruction), `weno3`, `weno5` with the Jiang–Shu
weights (`βₖ` of Jiang–Shu, `αₖ = dₖ / (ε + βₖ)ᵖ`, `ωₖ = αₖ / Σ αⱼ`, `ε` and `p` from
`Reconstruction`), `wenoZ5` (`τ₅ = |β₀ − β₂|`, `αₖ = dₖ (1 + (τ₅ / (ε + βₖ))ᵖ)`), left- and
right-biased, with periodic or ghost-cell boundaries; the entry point returns both interface
values. Theory (Mathlib only): the substencil coefficients `c_{rj}` and their exactness, the
linear-weight identity, convexity and the min/max bound, the smooth-data asymptotics (`Proof:
hard`, stated with explicit constants where possible; as built they are proved for fixed `ε`,
`Proof: medium`). Spec: `weno5` / `wenoZ5` / `eno3` at `ℝ` equal the Theory formulas; the base theorems. Tests: the NumPy reference
(Phase 1's `plan_values.py` section), exact polynomial reconstructions (degree `< r`, `r` the substencil
width `ghostCells`, recovered to rounding; nonlinear weights do not reproduce higher degrees),
measured orders on `sin` (WENO5 fifth order, WENO-Z at critical points better than WENO-JS),
non-oscillation on a step (overshoot measured, in Findings). Comparison row `pde.weno` to
`done`, benchmark `pde.weno` (WENO5 reconstruction at `n = 10⁵`).

**Settled details (as built).**

- `Internal/Impl/Reconstruction.lean` (namespace `Impl.FinDiff`): the window formulas `eno2Window`,
  `eno3Window`, `weno3Window`, `weno5Window`, `wenoZ5Window` (the value at the right interface of the
  centre cell `v2` of the five cells `v0 … v4`; each uses the arithmetic of its Theory definition),
  `windowValue`, `interfaceValues method get i = (u⁻, u⁺)` (generic in the reader `get : ℤ → R`, so
  Phase 6 reuses it on the split fluxes; `u⁺` is the same formula on the mirrored window
  `get (i+3), …, get (i-1)`) and `reconstructInPlace` (one loop over `i < n` that writes both
  buffers once and never reads them; the six cells are read directly from `ū` where `2 ≤ i` and
  `i + 3 < n`, else through `Stencil.read bc 1 ū`). The public `reconstructInPlace` is the one-line
  delegation.
- **Files.** `Internal/Impl/Reconstruction.lean` (above); `Internal/Theory/Substencil.lean`
  (`momentMatrix`, `det_momentMatrix_ne_zero`, `substencilWeights_eq_of_moments`, `substencilWeights_exact`, the
  tables `substencilWeights_two_zero … _five_two`, `substencilValue_eq`, `substencilWeights_linear_combination`);
  `Internal/Theory/Weno.lean` (smoothness indicators, positivity and normalization of the JS, Z and WENO3 weights,
  `convex_bounds`, the ENO shift lemmas `enoShift_lt`, `enoShift_two`, `enoShift_three`, `windowValue` exactness
  `enoValue_poly` … `wenoZ5Value_const`); `Internal/Theory/WenoSmooth.lean` (`abs_window_functional_sub_le`, the
  weight bounds `wenoWeights_sub_le_of_window`, `wenoZWeights_sub_le_of_window`, the fifth order
  `weno5Value_order`, `wenoZ5Value_order`); `Internal/Spec/Reconstruction.lean` (`*Window_real`, `windowValue_real`,
  `interfaceValues_real`, `reconstructInPlace_get_impl`, `reconstructInPlace_get`, `reconstruct_periodic`,
  `reconstructInPlace_eq`). The base theorems in `ReconstructionSpec.lean` are delegations (`windowValue_poly` and
  `windowValue_const` are a `cases method` with one `exact` per method).
- **ENO coefficient form.** `eno3Window` is Shu's ENO procedure in the form of the coefficients
  `c_{rj}`: the stencil is grown from the ENO2 choice and the value is the three-cell
  reconstruction of its shift (`substencilValue`: `(2 v0 - 7 v1 + 11 v2) / 6`, `(-v1 + 5 v2 + 2 v3)
  / 6`, `(2 v2 + 5 v3 - v4) / 6`), not the Newton divided-difference sum; at `ℝ` they are equal
  (both are the polynomial through the stencil).
- **Tie rule.** Ties go left, as in `enoStencil`: the neighbour on the left is added when its `|Δ|`
  (`|Δ²|` for the third cell) is `≤` that of the stencil at the current start. The undivided
  differences are formed as in `undividedDifference` (`Δ² = d_{a+1} - d_a`, `dⱼ = v_{j+1} - vⱼ`).
- **`sq` and `powNat`** (Impl): `x ^ 2` is `sq x = x * x` and `(ε + β) ^ p` is `powNat (ε + β) p`, which is `1`,
  `x`, `x * x` for `p = 0, 1, 2` and `x ^ p` otherwise (the libm `pow` of `x ^ 2` at `Float` was most of the
  time of `pde.weno`, see Findings); the Spec at `ℝ` needs `sq x = x ^ 2` and `powNat x p = x ^ p` (case split on `p`).
- **WENO combination.** `(α₀ q₀ + α₁ q₁ + α₂ q₂) / (α₀ + α₁ + α₂)`, the sums from the left; at `ℝ`
  it equals Theory's `∑ (αₖ / ∑ α) qₖ` also when `∑ α = 0` (both are `0`).
- **Ghost cells of `reconstruct` (a question for the owner, not a change).** `reconstruct` has no
  spacing, so the cells outside `0, …, n - 1` are those of `Stencil.read bc 1`: `periodic` the index
  modulo `n`; `dirichlet left right` the ghost cells `-1` and `n` and linear extrapolation beyond;
  `neumann left right` at **unit spacing**, `ū₋ⱼ = ū_j - 2 j · left` (so `left` and `right` are
  differences per cell, not derivatives, unless the spacing is `1`); `oneSided`, which has no ghost
  values, reads the **nearest cell** (constant extrapolation). The public docstring says only
  "read from the ghost values of `bc`". *Question:* is that the intended meaning for the cell
  averages of a reconstruction? The alternatives are a spacing argument for `neumann`, or a
  higher-order one-sided extrapolation for `oneSided`; either changes the public signature or
  the contract, so it is the owner's decision.
- Tests: `reconstruct_model` in `reference/plan_values.py` (the formulas and ghost rules above in the
  same operation order, cross-checked in the script against the exact cell averages of polynomials
  of degree `< r`); `testReconstruct` compares the 9 method configurations (five methods, default
  and non-default `ε`, `p`) × 4 boundaries × `n = 1, 2, 3, 7` and `Examples.wenoStep` with it to
  `1e-14` (relative to `1 + |value|`), and `reconstructInPlace` into nonzero buffers with `reconstruct`
  bitwise.

**Findings** (Phase 5, measured by `testReconstructAccuracy` and the matching section of
`reference/plan_values.py`, NumPy 2.3.3; the Lean `Float` run and the NumPy model agree to the
printed digits).

- *Exact polynomials.* Cell averages of `∑ cₖ yᵏ` (exact, from the antiderivative; 12 cells of width
  `1/2` from `-1`; `c = 1.5, -2.25, 0.8, 1.2, -0.6, 0.9`), interfaces whose windows lie inside the grid,
  error of `u⁻` and `u⁺` relative to `1 + ∑ |cₖ| |x|ᵏ`: for every method and every degree `d < r`
  (`r = ghostCells`) the error is at most `2.0e-16` (`0` for `d ≤ 1`). At `d = r` it is far above
  rounding: `eno2` `3.5e-2`, `weno3` `3.1e-2` (degree 2); `eno3` `3.3e-2`, `weno5` `2.3e-2`, `wenoZ5`
  `6.7e-3` (degree 3). The linear 5-cell combination `(2 v₀ - 13 v₁ + 47 v₂ + 27 v₃ - 3 v₄) / 60` (the
  substencils with the linear weights) is exact for `d ≤ 4` (`≤ 1.3e-16`) and has `1.4e-2` at `d = 5`:
  the nonlinear weights lose the degrees `r … 4` that the linear weights reproduce.
- *Orders on `sin`* (periodic cell averages, max error of `u⁻` and `u⁺` over all interfaces,
  `n = 16, 32, …, 1024`, observed orders `log₂ (eₙ / e₂ₙ)`):
  - `eno2`: errors `5.06e-2 … 1.25e-5`, orders `1.98, 2.00, 2.00, 2.00, 2.00, 2.00`;
  - `eno3`: `4.92e-3 … 1.93e-8`, orders `2.97, 2.99, 3.00, 3.00, 3.00, 3.00`;
  - `weno3` (`ε = 1e-6`, `p = 2`): `5.06e-2 … 3.14e-7`, orders `1.98, 2.00, 2.09, 3.14, 4.03, 4.06`: the
    scheme is second order while `β ≫ ε` picks a single substencil (as `eno2`) and reaches the
    smooth-data regime only for `n ≥ 128`; at the finest sizes it is better than its formal order 3;
  - `weno5` (`ε = 1e-6`, `p = 2`): `1.05e-3, 3.41e-5, 1.06e-6, 3.32e-8, 1.04e-9, 3.23e-11, 1.01e-12`,
    orders `4.95, 5.00, 5.00, 5.00, 5.01, 5.00`;
  - `wenoZ5` (`ε = 1e-40`, `p = 1`): `1.65e-4, 4.85e-6, 1.52e-7, 4.75e-9, 1.48e-10, 4.64e-12, 1.63e-13`,
    orders `5.08, 5.00, 5.00, 5.00, 5.00, 4.83` (the last pair is at the rounding floor,
    `eps / h ≈ 4e-14`, of the cell averages `(cos a - cos (a + h)) / h`); `wenoZ5` is about `6`–`7` times
    more accurate than `weno5` at the same `n`. The tests assert the bands `[1.9, 2.1]`, `[2.9, 3.1]`,
    `[4.8, 5.3]` for `n ≤ 512` and `≥ 3` for the last two orders of `weno3`.
- *Critical point.* At the interfaces within `3 h` of `x = π/2` (where `sin' = 0`), `n = 16, …, 512`:
  `weno5` JS (`ε = 1e-6`): `1.04e-3, 1.80e-5, 2.77e-7, 4.26e-9, 5.77e-11, 2.02e-13`; `wenoZ5` (`ε = 1e-40`,
  `p = 1`): `1.63e-4, 3.22e-6, 5.10e-8, 7.99e-10, 1.25e-11, 1.42e-13`; the ratio JS / Z is `6.4, 5.6, 5.4,
  5.3, 4.6, 1.4` (the last is the rounding floor). `weno5` with `ε = 1e-12` is nearly the same (`4.30e-9`
  vs `4.26e-9` at `n = 128`, `6.7e-11` vs `5.8e-11` at `n = 256`, `5.6e-13` at `n = 512`); `wenoZ5` with `ε = 1e-6`, `p = 2` is `1.49e-4 … 1.42e-13`. Both keep the
  observed order `≈ 6` (`5.9 … 6.2`; `sin` is odd about `π/2`, so the leading error term vanishes there):
  with `sin` the JS scheme does *not* lose order at the critical point, and the comparison only shows
  WENO-Z's smaller error constant (WENO-Z is not worse in any size and any of the 4 combinations, which
  is asserted). The loss of order of WENO-JS at critical points of Henrick's `sin(π x - sin(π x) / π)`
  was not measured (its cell averages have no closed form).
- *Steps* (`dirichlet 0 1`, `ε`-defaults, all `2 n = 16` interface values; overshoot `max u - 1` and
  undershoot `-min u`): `eno2` and `eno3` `0 / 0`; `weno3` `2.5e-13 / 2.5e-13` (`0 0 0 0 1 1 1 1`) and
  `2.0e-12 / 2.0e-12` (jump cell `1/2`); `weno5` `2.1e-13` and `2.8e-12`; `wenoZ5` `0 / 5e-41` and
  `0 / 1.8e-40`. The nonlinear weights `αₖ ∝ 1 / (ε + βₖ)^p` with `β ≥ 1/4` on the jump stencils give the
  smooth stencil a weight `≈ 1e-12`, so the overshoots are at the size of `ε^p`, not a few percent as
  for unlimited schemes. Large `ε` brings the linear weights back: `weno3` `ε = 1e-2`, `p = 1`
  `2.5e-3` / `4.7e-3`, `weno5` `ε = 1e-2`, `p = 3` `1.4e-7` / `8.9e-6`; `weno5` `ε = 1e-12`, `p = 1`
  `3.3e-13` / `8.3e-13`; `wenoZ5` `ε = 1e-6`, `p = 2` `2.7e-13` / `6.8e-12`. The tests assert
  per-method bounds (`1e-12` for ENO and `wenoZ5` defaults, `1e-10` for the other small-`ε` WENO, `1e-2`
  and `1e-4` for the two large-`ε` ones).
- Test reference tables (`sinErrRef`, `critErrRef`, `stepOverRef`) are full-precision outputs of the
  script; the Lean comparison is `|got - want| ≤ 1e-6 want + 1e-13` for the errors and `1e-14` absolute
  for the step values.
- *Benchmark `pde.weno`* (`SciLeanRebornTests/bench/problems/pde.weno.json`: `FinDiff.reconstruct
  .weno5 .periodic`, `n = 10⁵`, periodic cell averages of `sin(2π x)` built outside the timed call,
  checksum `∑ (u⁻ᵢ + u⁺ᵢ)` against `0`, `tol = 1e-9`, 50 repetitions; NumPy: the same formulas on
  `np.roll` windows, NumPy 2.3.3). The checksum is `1.4e-11` (Lean) and `7.3e-12` (NumPy). The
  cell averages use `sin(w (i + ½)) sin(w/2) / (w/2)`, not `(cos a - cos(a + w)) / w`, whose
  cancellation noise (`≈ 1e-16 / w`) made the checksum `2e-7`.
  - *First version* (the window formulas with `x ^ 2` and `x ^ p`): Lean `min 74 … 82 ms`, median
    `100 ms`, NumPy `min 22 … 28 ms` (3 runs each, load average `10.5 … 13` on 18 logical CPUs, not
    a quiet machine): ratio `≈ 3.3`, above the target. The generated C
    (`.lake/build/ir/SciLeanReborn/Examples.c`, the `Float` specialization of `reconstructInPlace`
    inside `Examples.wenoStep`) had `88` calls of libm `pow` (`x ^ 2` for the `β` and `(ε + β) ^ p`, each
    about `25 ns`), which are most of the time.
  - *Change*: `sq x = x * x` for the squares and `powNat x p` (`1`, `x`, `x * x` for `p = 0, 1, 2`,
    `x ^ p` otherwise) for the weights, in `Internal/Impl/Reconstruction.lean`. At `ℝ` they are
    `x ^ 2` and `x ^ p`; at `Float` the values are unchanged (the benchmark checksum is the same bit
    for bit, `testReconstruct` and `testReconstructAccuracy` agree with the model as before).
  - *After*: Lean `min 2.51 … 2.93 ms` (medians `2.59 … 3.14 ms`; three runs, load average
    `3.9 … 4.7` on 18 logical CPUs), NumPy `min 7.4, 12.6, 11.2 ms` (medians `7.6, 13.6, 12.5 ms`;
    the same three runs, interleaved): Lean is `≈ 2.5 … 4.5` times faster than the vectorized NumPy
    (`25 … 29 ns` per interface for Lean, `74 … 126 ns` for NumPy, which allocates many `n`-sized
    temporaries). The load was not zero, so the numbers are
    indicative; the ratio did not change between the runs.
  - *Generated C of the `Float` loop* (`…reconstructInPlace…spec_5_spec_6___redArg`, 4336 lines for
    the five methods): no `lean_apply_*`, no closure, no `lean_box_float` (the `ε` of the method is
    read with `lean_unbox_float` from the method object); the only allocation is the result pair
    after the loop (`lean_alloc_ctor` once, `lean_box(0)` once); the entries are written with
    `lean_float_array_fset` into the buffers created before the loop; the remaining `pow` calls
    (`32`) are the `p ≥ 3` branch of `powNat`. The literals are `lean_float_once` loads (a
    flag test each), not hoisted; not worth more than a few percent.
- *Weight asymptotics on smooth data* (`Internal/Theory/WenoSmooth.lean`, proved, `Proof: medium`):
  for fixed `ε > 0` and `p`, `0 < h ≤ h₀ = 1`, with `M_q` bounds of `|f⁽ᵠ⁾|` on `[a - 3, a + 3]`,
  `|ωₖ - dₖ| ≤ p (1 + 300 M₁²/ε)^p (300 M₁²/ε) h²` (WENO-JS, from `βⱼ ≤ 300 M₁² h²`) and
  `|ωₖ - dₖ| ≤ ((1053 M₂ M₃ + 405 M₁ M₄)/ε)^p h⁴` (WENO-Z, from `τ ≤ (1053 M₂ M₃ + 405 M₁ M₄) h⁵`;
  `ωₖ = dₖ` for `p = 0`). The route is one generic lemma: a functional `∑ⱼ wⱼ ūⱼ` of the window that
  vanishes on the cell averages of polynomials of degree `< k` (the moment conditions with
  `momentMatrix 5 2`) is at most `(∑ⱼ |wⱼ|) M_k (3h)^k / k!` (Taylor at `a` with
  `abs_taylorRemainder_le` of Phase 2; the polynomial part vanishes by `integral_eval_cell`). The
  constants are crude (the Taylor point is `a`, not the stencil centre) and grow like `ε^{-p}`, so the
  bounds are only informative for `h² ≲ ε`, not in the regime `ε ≪ h²` of the tests; the statements
  only use `C¹` (JS) and `C⁴` (Z) of the `C⁵`/`C⁶` they assume.
- *Fifth order on smooth data* (`weno5Value_order`, `wenoZ5Value_order` in
  `Internal/Theory/WenoSmooth.lean`, proved, `Proof: medium`): for fixed `ε > 0`, `0 < h ≤ 1`,
  `|value - f(a + h)| ≤ (513/100 M₅ + 3 C_ω · 39/2 M₃) h⁵`, with `C_ω` the weight constants above.
  Route: `value - f(a + h) = (∑ dₖ qₖ - f(a + h)) + ∑ (ωₖ - dₖ)(qₖ - f(a + h))` (both weight
  families sum to `1`); the five-cell reconstruction `(2, -13, 47, 27, -3)/60` gives `513/100 M₅ h⁵`
  and each `qₖ` `39/2 M₃ h³`, both from the generic functional bound extended by a `- w' f(a + h)`
  term (`abs_window_functional_sub_le`, moment conditions `∑ⱼ M_{mj} wⱼ = 1`). WENO-Z's nonlinear
  part is `O(h⁷)`, bounded by `h⁵` for `h ≤ 1`, so the stated order hides its better constant. The
  statements assume `C⁶`; the proofs use `C⁵`. `#print axioms` on the base theorems:
  `propext`, `Classical.choice`, `Quot.sound`.
- *Axioms audit* (end of Phase 5): `#print axioms` on all 20 theorems of `ReconstructionSpec.lean` gives
  exactly `propext`, `Classical.choice`, `Quot.sound`. No `sorry` is left in the file, so none outside a
  `Proof: hard` theorem; the tags that changed from `hard` are the weight asymptotics and the fifth order
  (`Proof: medium`, fixed `ε`, explicit constants). The statements are those of the Phase 1 skeleton.
- *Owner question (not a change): ghost cells of `reconstruct`.* `reconstruct` has no spacing argument, so
  `neumann left right` acts at unit spacing (`left`, `right` are differences per cell) and `oneSided`, which has no
  ghost values, reads the nearest cell (constant extrapolation, first order at the boundary cells). Options:
  (a) keep as built and document it; (b) add a spacing `h` to `reconstruct` / `reconstructInPlace` (public
  signature change) so that `neumann` is a derivative; (c) a higher-order one-sided extrapolation for `oneSided`.
  Recommendation: (a) now, since the interior reconstruction and Phase 6 (whose `rhs` has `h` and can pass
  ghost values itself) do not depend on it, and decide (b) together with Phase 6's boundary treatment.
  *Phase 6 update:* `rhs` / `rhsInPlace` have the spacing `h` and read their ghost cells from the node ghosts
  `Stencil.read bc h u` at the real spacing `h` (Neumann is a derivative, Dirichlet linear extrapolation), so the
  question concerns only `reconstruct` / `reconstructInPlace`.

## Phase 6: Scalar conservation laws by the method of lines [done]

Implement `ConservationLaws.lean`: the fluxes (`laxFriedrichs α`, `globalLaxFriedrichs`,
`rusanov`, evaluated against a `ConservationLaw`), the limiters
and the MUSCL reconstruction, flux splitting `f^± = (f(u) ± α u) / 2` with WENO reconstruction
of `f^+` (left-biased) and `f^−` (right-biased), `rhs` / `rhsInPlace` for a `Scheme` (WENO or
MUSCL) and a `Boundary`, `cflStep`, the tableaus `sspRK2 : ODE.Tableau R 2` and
`sspRK3 : ODE.Tableau R 3` (Shu–Osher coefficients in Butcher form). Theory: consistency and
monotonicity of the fluxes, conservation of the semidiscrete scheme, Sweby's region for the four
limiters, the SSP convex-combination identity for the `ODE.step` of the custom tableau, Harten's
lemma (`Proof: planned`: forward Euler with a monotone consistent flux is TVD under CFL; prove it
if it is routine from Mathlib's finite sums, else leave it `sorry` with the reason). Spec: `rhs`
at `ℝ` equals the Theory flux-difference formula; the base theorems. Tests: linear advection
(exact translation; orders for MUSCL-minmod and WENO5 in Findings), Burgers with a shock and
with a rarefaction against the exact solutions, conservation to rounding, total variation of
MUSCL-minmod nonincreasing (a numerical check, not a theorem), all against the NumPy reference.
`Examples.lean`: `advectionWENO`, `burgersMUSCL` (the law `⟨fun u => u * u / 2, id⟩`) through
`ODE.solveFinalInPlace` with `rhsInPlace`. Comparison row `pde.conservation` to `done`, benchmark `pde.conservation` (Burgers
by WENO5 + SSP-RK3 at `n = 10⁴` to `t = 1`).

**Settled details (as built).**

- *Time integrator of the examples.* `Examples.advectionWENO` and `Examples.burgersMUSCL` use the
  fixed-step in-place solver `ODE.solveFixedFinalInPlace` with `.custom FinDiff.sspRK3 3` and
  `⌈t1 / cflStep law u0 h 0.5⌉` steps, not the adaptive `ODE.solveFinalInPlace` that the phase text
  names: the SSP property (Harten's lemma for the Euler stages) and the CFL condition need fixed
  steps `τ ≤ cfl · h / α`, and the adaptive solver's step doubling would triple the cost (and its
  error control has no meaning for a monotone or TVD scheme). The CFL number is `0.5` of the
  *initial* data; for the Burgers examples the maximal speed does not grow.
- *`advection` stays a thin example* (`ODE.solveFixed` with `FinDiff.rhs`, the caller chooses
  `steps`); it is computable now.
- *Initial data.* `advectionWENO`: `sin (2 π xᵢ)`, `xᵢ = i / n`, periodic, so that one period
  (`t1 = 1`) returns the initial data. `burgersMUSCL`: Riemann data `uL` for `x < 0`, `uR` for
  `x ≥ 0` on the cell centres `-1 + (i + 1/2) h`, `h = 2 / n`, with `.oneSided` boundaries.
- *Files and names.* `Internal/Impl/ConservationLaws.lean` (`Limiter.phi`, `ConservationLaw.globalSpeed`,
  `Flux.eval`, `cflStep`, `musclSlope`, `interfaceFlux`, `interfaceFluxAt`, `rhsInPlace`), `Internal/Impl/SSP.lean`
  (`sspRK2`, `sspRK3`); Theory: `Fluxes.lean` (Sweby, consistency, monotonicity, CFL bound), `ConservationLaws.lean`
  (`fluxDifference`, `splitPlus/Minus`, `wenoFlux`, `musclSlope`, `musclStates`, `musclFlux`), `Semidiscrete.lean`
  (conservation, constants), `SSP.lean` (`rkStep_three`, `tv_sspRK3_le`), `Harten.lean` (`tv_euler_laxFriedrichs`);
  Spec: `ConservationLaws.lean`, `Rhs.lean` (`rhsInPlace_get_impl`, `rhsInPlace_get`, `rhsInPlace_eq`, the base
  theorems), `SSP.lean`, `Harten.lean`. Harten's lemma was routine and is proved (`Proof: routine`).
- *Ghost rules of `rhs`.* The flux at `i + 1/2` needs the cells `i - 2 … i + 3`; where `2 ≤ i` and `i + 3 < n`
  they are read directly, elsewhere by `Stencil.read bc h u` at the real spacing `h` (periodic modulo `n`,
  Dirichlet linear extrapolation, Neumann with the derivative at spacing `h`, `oneSided` the nearest node). The loop
  starts from the flux at `-1/2`, and is total for every `n` (also `n < 6`).
- *Zero test of MUSCL.* The ratio `r = (b - a) / (c - b)` of the limiter is guarded by the exact test `c - b = 0`
  (`req`), giving slope `0`; there is no epsilon, so the slope of a constant state is exactly `0`
  (`musclSlope_self`, `musclSlope_zero_phi`).
- *Public statement changed once.* `Limiter.phi_one` is now `lim.phi (1 : ℝ) = 1`: once the Impl and Spec
  modules are imported the bare numeral `1` elaborated at `ℕ` and failed with `RealModelOps ℕ`. It pins the
  type the file docstring already fixes (all statements at `ℝ`); the proof is a one-line delegation. Later
  phases annotate numerals in public statements with `(… : ℝ)` where needed, rather than relying on the default.
- *SSP tableaus.* `sspRK2` is Heun's arrays (`sspRK2_eq_heun` by `rfl`); `sspRK3` is the Butcher form of the
  Shu–Osher scheme (`b = (1/6, 1/6, 2/3)`, `c = (0, 1, 1/2)`). The entries lemma is split as `sspRK3_a10`,
  `sspRK3_a20`, `sspRK3_a21` (in the form of `heun_a`; one lemma over `a[(i, j)]` with literal indices did not
  elaborate). `tv_sspRK3_le` (Theory) is the convex-combination TV bound behind `sspRK3_step_tv`. The tests
  check one `.custom` step against the Shu–Osher forms built from `ODE.step .euler` (`≤ 1e-14`) and the measured
  orders by `ODE.solveFixed`: SSP-RK2 `1.9–2.1` and SSP-RK3 `2.9–3.1` on `y' = -y`, but SSP-RK3 has order `4.0003`
  on `y' = cos t`, because there the method is the quadrature rule `(b, c)` = Simpson's rule, of order 4.
- *Time-stepping model.* `ssprk3_model` of `reference/plan_values.py` steps `rhs_model` with the
  tableau of `sspRK3` in the operation order of `Impl.ODE.step` and `fixedLoop`; the Lean run
  (`advectionWENO 32 0.25`, `burgersMUSCL 32 1 0 0.5`, 16 steps each) agrees with it bit for bit
  (relative difference `0`, asserted `≤ 1e-12`).

**Findings** (Phase 6, measured by `testAdvection` of `SciLeanRebornTests/FiniteDifferences.lean`;
NumPy 2.3.3 for the model, which agrees with the Lean `Float` run to the printed digits).

- *Linear advection of `sin (2 π x)`, one period (`t1 = 1`, the exact solution is the initial data),
  `n = 32, 64, 128, 256, 512`, max error, then `L¹` error, then the observed orders `log₂ (eₙ / e₂ₙ)`.*
  - WENO5 + SSP-RK3 with `τ = 0.5 h` (`advectionWENO`): max `4.77e-4, 3.83e-5, 4.08e-6, 4.90e-7,
    6.06e-8` (orders `3.64, 3.23, 3.06, 3.01`), `L¹` `2.92e-4, 2.40e-5, 2.60e-6, 3.12e-7, 3.86e-8`
    (orders `3.61, 3.21, 3.06, 3.01`): the third-order time error `O(τ³)` dominates the fifth-order
    space error.
  - WENO5 with `τ = (0.5 / 32) (32 / n)^(5/3)` (so `τ³ ∝ h⁵`, steps `64, 204, 646, 2049, 6502`): max
    `4.77e-4, 1.59e-5, 5.01e-7, 1.54e-8, 4.60e-10` (orders `4.91, 4.99, 5.02, 5.07`), `L¹` `2.92e-4,
    9.12e-6, 2.86e-7, 8.96e-9, 2.80e-10` (orders `5.00, 4.99, 5.00, 5.00`): the spatial order 5 of
    WENO5, also at the extrema of `sin` (`ε = 1e-6`, smooth data).
  - MUSCL-minmod with the Rusanov flux, `τ = 0.5 h`: max `1.34e-1, 5.75e-2, 2.39e-2, 9.73e-3,
    3.93e-3` (orders `1.22, 1.27, 1.29, 1.31`), `L¹` `5.95e-2, 1.97e-2, 5.71e-3, 1.56e-3, 4.22e-4`
    (orders `1.60, 1.79, 1.87, 1.89`): second order in `L¹` asymptotically, but only about `1.3` in
    the max norm, because minmod clips the slope at the extrema of `sin`.
- *Conservation.* `∑ uᵢ` after one period at `n = 64`: `|∑ u - ∑ u₀| = 7.3e-15` (WENO5) and
  `7.7e-15` (MUSCL), rounding (asserted `≤ 1e-12`).
- *Burgers' Riemann problems* (measured by `testBurgers`; `L¹` error `h ∑ |uᵢ - u(xᵢ)|` of the cell
  centres against the exact solution, `n = 50, 100, 200, 400, 800` on `[-1, 1]`, SSP-RK3 at the
  Courant number `0.5`, outflow boundaries; the first three sizes also from the NumPy model
  `ssprk3_model`, same digits). Observed orders `log₂ (eₙ / e₂ₙ)`:
  - shock `uL = 1, uR = 0`, `t1 = 0.5`: MUSCL-minmod `2.06e-2, 1.29e-2, 4.42e-3, 2.21e-3, 1.10e-3`
    (orders `0.67, 1.55, 1.00, 1.00`), WENO5 `1.89e-2, 1.23e-2, 4.39e-3, 2.20e-3, 1.10e-3` (`0.63, 1.48,
    1.00, 1.00`); `t1 = 1`: MUSCL `2.59e-2, 8.84e-3, 4.42e-3, 2.21e-3, 1.10e-3` (`1.55, 1.00, 1.00,
    1.00`), WENO5 `2.46e-2, 8.79e-3, 4.39e-3, 2.20e-3, 1.10e-3` (`1.48, 1.00, 1.00, 1.00`). The error
    is first order in `L¹` and the same for both schemes, as expected for a captured shock (a smeared
    shock of a few cells contributes `O(h)` whatever the order away from it); the first steps of the
    sequence depend on where the shock falls relative to the cell centres (not analysed further).
  - rarefaction `uL = 0, uR = 1`, `t1 = 0.5`: MUSCL `2.03e-2, 1.01e-2, 5.05e-3, 2.53e-3, 1.26e-3`
    (`1.01, 1.00, 1.00, 1.00`), WENO5 `1.97e-2, 9.75e-3, 4.89e-3, 2.45e-3, 1.23e-3` (`1.02, 0.995, 0.997,
    0.997`); `t1 = 1` (the fan reaches the right end): MUSCL `1.50e-2, 7.93e-3, 4.14e-3, 2.15e-3,
    1.11e-3` (`0.92, 0.94, 0.95, 0.96`), WENO5 `1.66e-2, 8.75e-3, 4.54e-3, 2.33e-3, 1.19e-3` (`0.93, 0.95,
    0.96, 0.97`). First order too (not analysed further where the error sits).
  - WENO5 is not better than MUSCL-minmod in `L¹` on these problems (equal at the shock, up to 15%
    worse on the rarefaction at `t1 = 1`).
- *Balance.* With outflow boundaries and the waves inside the domain (shock `t1 = 0.5, 1`,
  rarefaction `t1 = 0.5`, `n = 200`), `h ∑ uᵢ(t1) - h ∑ uᵢ(0) - t1 (f uL - f uR)` is at most `8.9e-16`
  for both schemes (asserted `≤ 1e-13`); on periodic data `0.5 + 0.4 sin (2 π x)` (a shock forms at
  `t ≈ 0.4`) the sum is conserved to `1.7e-16` at `t1 = 0.5`.
- *Total variation* (periodic Burgers, `n = 100`, SSP-RK3 at the Courant number `0.5`, `t1 = 1`, the
  largest `TV(xs[k+1]) - TV(xs[k])`): MUSCL-minmod `-6.9e-5` (sin data, 180 steps: TV decreases at
  every step) and `+6.7e-16` (square wave, 200 steps: unchanged up to rounding), so it is
  nonincreasing at every step as asserted (`≤ 1e-12`); WENO5 `+4.8e-4` (sin) and `+1.5e-4` (square):
  WENO5 does not preserve TV, as expected.
- *Overshoot at the shock* (`n = 200`, `t1 = 1`): MUSCL-minmod `0` (monotone, `max u - 1 = 0`, `-min u =
  0`), WENO5 `max u - 1 = 1.1e-4`, `-min u = 3.0e-5`.
- *NumPy agreement* (`n = 32`, `t1 = 0.5`, 16 steps): relative difference `0` (MUSCL, shock and
  rarefaction), `3.4e-21` (WENO5, shock), `3.9e-16` (WENO5, rarefaction); asserted `≤ 1e-12`.
- *Benchmark `pde.conservation`* (`SciLeanRebornTests/bench/problems/pde.conservation.json`, see
  `bench/README.md`): Burgers on the periodic `[0, 2π)`, `n = 10⁴`, `u₀ = sin x`, `.weno` (WENO5-JS)
  + SSP-RK3 to `t1 = 1` with `⌈t1 / cflStep law u₀ h 0.5⌉ = 3184` fixed steps (`9552` right-hand
  sides), checksum `h ∑ |uᵢ|`. NumPy (2.3.3): `3.9999204023267754` (the reference; the exact
  `∫ |u| = 4`, the scheme loses `8.0e-5` at the shock forming at `t = 1`); Lean: `4 - 7.95976724568e-5`,
  `7.7e-13` from NumPy (Butcher against Shu–Osher form of SSP-RK3, sequential against vectorized
  sums), `tol = 1e-10`. The machine was shared (18 cores, load average `2.2–4.8` from other jobs),
  3 timed runs after a warm-up, wall time per run:
  - NumPy (vectorized rhs on `np.roll` windows, about 30 temporary arrays of length `n` per rhs,
    `≈ 1–1.8 ms` per rhs): min `8.98 s` / median `12.3 s` (load `4.8`), min `14.0 s` / median
    `17.1 s` (load `3.7`); the NumPy time varies by `±30 %` with the load, more than Lean's.
  - Lean before tuning: min `21.4 s` / median `21.5 s` (load `2.5`), `2.2 µs` per rhs and
    `225 ns` per interface; `2.4×` slower than the best NumPy run.
  - Lean after tuning (below): min `4.93 s` / median `4.98 s` (load `2.2`), and min `5.67 s` / median
    `6.11 s` (load `4.3`), min `5.94 s` / median `7.11 s` (load `4.0`, the committed problem file,
    error `7.7e-13`), `≈ 0.52 ms` per rhs, `52 ns` per interface: `1.8×` faster than the best
    NumPy run and `2.5×` faster than the NumPy run under the same load. The checksum is unchanged to
    the last printed digit, and `scileantests` (bitwise `rhsInPlace = rhs` and the NumPy-model
    tables of `testRhs`, `testAdvection`, `testBurgers`) still passes.
- *Generated C of the `Float` rhs loop* (`.lake/build/ir/SciLeanReborn/Examples.c`, the copy
  `rhsInPlace___at___…Examples_advection_spec` that every `Float` caller shared before the tuning):
  the compiler specialized `Impl.FinDiff.rhsInPlace` on the `RealModelOps Float` instance only;
  `law` and `scheme` stayed run-time objects. Per interface: six `lean_apply_1` calls of the
  closure `law.flux` (the field of the `ConservationLaw` structure: a structure argument is not
  higher-order, so it is not specialized on by default), each with a `lean_box_float` of the
  argument and a boxed result (`12` small allocations per interface, which explains most of the
  `225 ns`), the dispatch `switch (lean_obj_tag …)` on the `Scheme`, the `Reconstruction` and `p`
  (the `pow` calls are only on the branch `p ≥ 3`; `p = 2` is `x * x`), and the loop body inlined
  for all five reconstructions and both schemes (`6800` lines of C). `globalSpeed` called the
  closure `law.speed` `n` times per rhs the same way. Nothing else allocated in the loop (one
  `lean_alloc_ctor` for the `(dst, Fprev)` pair at the exit), no libm `pow` for the defaults.
- *Tuning (in `Internal/Impl/ConservationLaws.lean` only, no public change):* `@[specialize law]` on
  `rhsInPlace` and `globalSpeed`. A call site whose law is a constructor (a local
  `⟨fun u => u * u / 2, id⟩`, as in `Examples`, or an `@[inline]` constant, as `Bench.burgersLaw`) now
  gets its own copy in which `f u = u * u / 2` is a direct call on unboxed `double`s: the interior
  loop has no `lean_apply_*`, no `lean_box_float` and no allocation (a plain constant `burgersLaw`
  without `@[inline]` still went through the closure). Specializing on `scheme` too
  (`@[specialize law scheme]`) removed the dispatch but was much slower (more than `30 s` per run):
  the copy rebuilt the literal `ε = 1e-6` of `.weno` by `Rat.ofScientific` and `Float.ofRat` on
  every pass of the loop instead of reading it from the `Scheme` object, so the scheme stays a
  run-time argument (its dispatch is a predictable branch). The Spec proofs are unaffected (an
  attribute, the definitions are unchanged). Not done, and not needed at this ratio: evaluating `f`
  once per cell instead of six times per interface (a sliding window of the cell values in the loop
  state, which changes `rhsInPlace_get_impl`'s invariant), and the residual `lean_float_once` loads
  of the constants `2`, `13/12`, `1/4`, … in the loop.
- *Axioms audit* (end of Phase 6): `#print axioms` on all 21 theorems of `ConservationLawsSpec.lean`
  (`Flux.eval_self`, `eval_laxFriedrichs`, `eval_globalLaxFriedrichs`, `eval_rusanov`, `eval_laxFriedrichs_mono_left`,
  `eval_laxFriedrichs_anti_right`, `ConservationLaw.globalSpeed_eq`, `Limiter.phi_nonpos`, `phi_nonneg`, `phi_le`,
  `phi_one`, `phi_none`, `rhs_periodic_sum`, `rhs_weno_const`, `rhs_muscl_const`, `rhsInPlace_eq`, `cflStep_speed_le`,
  `sspRK2_step`, `sspRK3_step`, `sspRK3_step_tv`, `euler_tvd_laxFriedrichs`) gives exactly `propext`,
  `Classical.choice`, `Quot.sound` (all 21). No `sorry` is left in the topic; the tag of Harten's lemma changed from
  `planned` to `routine`.

## Phase 7: Compact (Padé) schemes [done]

**Owner's decision of 2026-10-16 (Phase 7, "let's go with the recommendations").** `Compact.applyClosed_closure` gets the
hypothesis `hoff : ∀ j : Fin 4, 0 ≤ cl.rhs.offsets[j] ∧ cl.rhs.offsets[j] ≤ 3` (the closure reads the nodes `0 … 3`;
without it the statement is false); `Compact.applyClosed` returns `none` for `n < 4` (a guard in front of the body);
the solvability of Lele's closures, which are not diagonally dominant, is stated by `applyClosed_first4_isSome`,
`applyClosed_first6_isSome` (`4 ≤ n`) and `applyClosed_second4_isSome` (`5 ≤ n`: with `Closure.second3` the system on
`n = 4` nodes is singular, `(-11, 1, 1, -11)` is in its kernel), all `Proof: medium`.

Implement `Compact.lean`: the tridiagonal first-derivative schemes of orders 4 (`α = 1/4`,
`a = 3/2`) and 6 (`α = 1/3`, `a = 14/9`, `b = 1/9`) and the fourth-order second derivative
(`α = 1/10`, `a = 6/5`), periodic by `solveCyclicTridiagonal` and non-periodic with Lele's
third-order one-sided closures by `solveTridiagonal`; a `Compact R k` value (coupling and
right-hand stencil) for user-supplied coefficients. Theory: exactness on polynomials of degree `≤ 4` / `≤ 6`, strict diagonal
dominance for `|α| < 1/2`, the Taylor bound of the interior scheme (`Proof: planned`). Spec: the
assembled system at `ℝ` is the Theory system and the solve is its solution (through the
`LinearAlgebra` tridiagonal theorems). Tests: `scipy.linalg.solve_banded` on the same system,
measured orders on `sin` and `exp` (Findings), the modified-wavenumber plot values at a few `k`
(numbers only). Comparison row `pde.compact` to `done`, benchmark `pde.compact` (sixth-order
derivative at `n = 10⁵`).

**Settled details (as built), Impl and tests (step s2).** `m = c.rhs.derivative`; `Impl.FinDiff.Compact.bands` and
`rightSide` in `Internal/Impl/Compact.lean`, generic in `[RealModelOps R Rs]`, no `sorry`; `applyPeriodic` and
`applyClosed` run, and `Examples.compactDerivative` is computable.

- `narrowCoupling c`: `1/4` if `m = 1`, `1/10` if `m = 2`, `c.α` otherwise (the coupling of rows `1` and `n - 2`).
- `bands c true n` (cyclic format): `lower = upper = c.α`, `diag = 1` in every row. `bands c false n`: `diag = 1`; row
  `0` `upper = α₀`; row `n - 1` `lower = α₀`; rows `1` and `n - 2` `lower = upper = narrowCoupling c`; rows `2 … n - 3`
  `lower = upper = c.α`; `lower[0] = upper[n-1] = 0`; `α₀ = cl.α₀` for `c.closure = some cl`, `0` without a closure. The arrays are written by one
  `for_all_fast` loop with `set` (not `Tensor.ofFn` with a lambda: that boxed every entry, see the benchmark Findings).
- `rightSide c true h u` is `Stencil.applyInPlace c.rhs .periodic h u 0` (entries by `Spec.FinDiff.Stencil.apply_periodic`;
  the benchmark step may replace it by a dedicated loop). `rightSide c false h u` is one `for_all_fast` loop over
  `i < n` writing each entry once into a fresh buffer, never reading it; `h ^ m` and `h ^ m₀` (`m₀ = cl.rhs.derivative`)
  are computed once. Row `0`: `(∑ⱼ cl.wⱼ u[cl.oⱼ]) / h ^ m₀`; row `n - 1` (tested first for `i = 0`, then `n - 1`, so
  `n = 1` is row `0`): `(-1) ^ m₀ (∑ⱼ cl.wⱼ u[n - 1 - cl.oⱼ]) / h ^ m₀`; both `0` without a closure. Rows `1` and
  `n - 2`: with literal coefficients, for `m = 1` `3/4 (u[i+1] - u[i-1]) / h` (the right side of `first4`), for `m = 2`
  `(6/5 u[i-1] - 12/5 u[i] + 6/5 u[i+1]) / h²` (that of `second4`), the interior row for any other `m`. Every other row:
  `(∑ⱼ wⱼ u[i + oⱼ]) / h ^ m`. The literal rows are in `Impl` because the public `first4`/`second4` import this file.
- Reads outside `[0, n)` take the nearest node (`Stencil.read .oneSided`), so the function is total; under the Spec
  hypotheses (`n ≥ 4`, closure offsets `0 … 3`, interior offsets `|oⱼ| ≤ 2`) no read leaves the grid.
- Model: `compact_model` in `reference/plan_values.py` assembles the same system in NumPy and solves it with
  `scipy.linalg.solve_banded((1, 1), …)` (closed) and `scipy.linalg.solve_circulant` (periodic, a dense solve for
  `n ≤ 2` where the cyclic neighbours coincide), each cross-checked against `np.linalg.solve` of the full matrix; the
  script prints the SciPy and NumPy versions (1.16.2, 2.3.3). `testCompact` compares `first4`, `first6`, `second4` and the
  user scheme `lele4` (Lele's fourth-order member with `α = 3/10` and the explicit third-order one-sided closure) to
  `1e-12` (relative to `1 + |want|`) on periodic `n = 1, 2, 3, 8, 17` and closed `n = 4, 5, 8, 17` (`second4`
  from `n = 5`); `applyClosed` is `none` for `n < 4` and without a closure; `Examples.compactDerivative 64` against
  `2π cos (2π x)`; the measured orders on `sin (2π x)` (4.02, 4.00 for `first4`; 6.02, 6.00 for `first6`, `n = 16, 32, 64`).

**Findings** (Phase 7, measured by `testCompactAccuracy` of `SciLeanRebornTests/FiniteDifferences.lean`; the model is
`compact_model` of `reference/plan_values.py`, NumPy 2.3.3, SciPy 1.16.2, whose tables the test compares to within
`1e-6` relative plus a rounding floor; observed orders `log₂ (eₙ / e₂ₙ)`).

- *Periodic `sin (2 π x)` on `[0, 1)`, `n = 16, 32, 64, 128, 256, 512`, max error.*
  - `first4`: `8.46e-4, 5.21e-5, 3.25e-6, 2.03e-7, 1.27e-8, 7.92e-10` (orders `4.02, 4.00, 4.00, 4.00, 4.00`).
  - `first6`: `1.12e-5, 1.72e-7, 2.68e-9, 4.19e-11, 7.26e-13, 4.27e-13` (orders `6.02, 6.00, 6.00, 5.85, 0.76`): sixth
    order until the rounding floor of `4e-13` is reached at `n = 256`.
  - `second4` (second derivative): `3.94e-3, 2.45e-4, 1.53e-5, 9.55e-7, 5.97e-8, 3.81e-9` (orders `4.01, 4.00, 4.00,
    4.00, 3.97`).
  - Asserted: orders in `[3.8, 4.3]` (`first4`, `second4`), in `[5.7, 6.3]` for `first6` where the finer error is above
    `2e-11`.
- *Non-periodic (`applyClosed`) on `[0, 1]`, `xᵢ = i / (n - 1)`, `n = 16 … 512`, max error over all nodes, then
  over the nodes `5 ≤ i ≤ n - 6`.* The third-order closures limit the global order to `3` for all three schemes.
  - `first4`, `exp`: all `1.36e-4, 1.59e-5, 1.92e-6, 2.36e-7, 2.93e-8, 3.65e-9` (orders `3.09, 3.05, 3.02, 3.01, 3.01`);
    interior `2.50e-7, 1.93e-8, 1.77e-9, 2.71e-10, 3.69e-11, 5.09e-12` (orders `3.69, 3.45, 2.71, 2.87, 2.86`).
  - `first4`, `sin`: all `4.28e-5, 4.97e-6, 5.98e-7, 7.34e-8, 9.09e-9, 1.13e-9` (`3.11, 3.05, 3.03, 3.01, 3.01`);
    interior `1.09e-7, 6.21e-9, 6.13e-10, 8.91e-11, 1.18e-11, 1.50e-12` (`4.13, 3.34, 2.78, 2.92, 2.97`).
  - `first6`, `exp`: all `1.40e-4, 1.65e-5, 1.99e-6, 2.45e-7, 3.04e-8, 3.79e-9` (`3.09, 3.05, 3.02, 3.01, 3.01`);
    interior `8.18e-7, 9.62e-8, 1.17e-8, 1.44e-9, 1.79e-10, 2.20e-11` (`3.09, 3.04, 3.02, 3.01, 3.02`).
  - `first6`, `sin`: all `4.43e-5, 5.15e-6, 6.20e-7, 7.61e-8, 9.43e-9, 1.17e-9` (`3.11, 3.05, 3.03, 3.01, 3.01`);
    interior `2.59e-7, 3.02e-8, 3.64e-9, 4.48e-10, 5.55e-11, 6.86e-12` (`3.10, 3.05, 3.03, 3.01, 3.02`).
  - `second4`, `exp`: all `5.47e-4, 6.52e-5, 7.95e-6, 9.81e-7, 1.22e-7, 1.25e-8` in the model and `2.39e-8` in the
    Lean `Float` run (orders `3.07, 3.03, 3.02, 3.01` before that); interior `1.55e-7, 1.02e-8, 6.6e-10` (orders `3.92,
    3.95`), then the rounding floor `7e-11 … 4e-10` (`1/h²` amplifies the rounding error).
  - `second4`, `sin`: all `2.21e-4, 2.51e-5, 3.00e-6, 3.66e-7, 4.52e-8, 5.61e-9` (`3.14, 3.07, 3.03, 3.02, 3.01`);
    interior `5.24e-8, 3.51e-9, 2.28e-10` (`3.90, 3.95`), then the floor `1.8e-11 … 1.5e-10`.
  - Even `5` nodes from the ends the error is not of the interior order: the closure error enters the interior
    through the inverse of the tridiagonal matrix, which decays like `rⁱ` with `r = -0.268` for `α = 1/4` (the root of
    `x² + 4x + 1`; `0.268⁵ ≈ 1.4e-3` of the boundary error is still there at `i = 5`) and `r = -0.382` for `α = 1/3`.
    So the interior errors of `first4` fall with order between `2.7` and `3` from `n = 64` on, and those of `first6` are
    third order throughout. Asserted: the
    all-node orders in `[2.8, 3.4]` where the finer error is above `1e-9` (`5e-8` for `second4`). The `second4` errors at
    `n = 512` in the Lean run (`2.39e-8`) and the model (`1.25e-8`) differ by rounding: the test allows `2e-8` absolute
    for `second4`.
- *Modified wavenumbers.* For `sin (k x)` on the periodic grid `xᵢ = i / 16`, `k = 2 π j`, `w = k h = π j / 8`, `j = 1,
  2, 4, 6`, `applyPeriodic` agrees with `(w'/h) cos (k xᵢ)`, `w' = (a sin w + (b/2) sin 2w) / (1 + 2α cos w)` (first
  derivative) and `-(w''²/h²) sin (k xᵢ)`, `w''² = (2a (1 - cos w) + (b/2) (1 - cos 2w)) / (1 + 2α cos w)` (second
  derivative) to `1e-12` relative (asserted); `Stencil.central2`, `central4` and `secondCentral2` agree with `sin w`,
  `4/3 sin w - 1/6 sin 2w` and `2 (1 - cos w)` to the same tolerance. The ratios at `w = π/8, π/4, π/2, 3π/4`:

  | scheme | `π/8` | `π/4` | `π/2` | `3π/4` |
  |---|---|---|---|---|
  | `first4` `w'/w` | 0.999865 | 0.997725 | 0.954930 | 0.696358 |
  | `first6` `w'/w` | 0.999998 | 0.999880 | 0.990297 | 0.838547 |
  | `central2` `w'/w` | 0.974495 | 0.900316 | 0.636620 | 0.300105 |
  | `central4` `w'/w` | 0.999222 | 0.988215 | 0.848826 | 0.470876 |
  | `second4` `w''²/w²` | 0.999900 | 0.998378 | 0.972683 | 0.859547 |
  | `secondCentral2` `w''²/w²` | 0.987215 | 0.949641 | 0.810569 | 0.614991 |

  At `w = π/2` (four points per wavelength) `first6` resolves the derivative to `1%`, `first4` to `4.5%`, `central4`
  only to `15%`.
- *Lele's closures at `Float`* (`applyData n`, `h = 0.1`; the scaled residual of the row `i` is
  `|lᵢ vᵢ₋₁ + dᵢ vᵢ + uᵢ vᵢ₊₁ - bᵢ| / (1 + |bᵢ| + |lᵢ vᵢ₋₁| + |dᵢ vᵢ| + |uᵢ vᵢ₊₁|)`, with `bands` and `rightSide`):
  `applyClosed first4` and `first6` return `some` for every `n = 4 … 64`, `second4` for every `n = 5 … 64`; the largest
  scaled residuals are `1.3e-16`, `1.5e-16` and `1.6e-16` (asserted `≤ 1e-12`), the largest `|v|` is `91`, `92` and
  `3.0e3`. `second4` at `n = 4`, where the matrix is singular at `ℝ`, does not return `none` at `Float`: the Thomas sweep
  ends with a tiny nonzero pivot and answers `some [5717.0, -1112.9, -287.9, 8192.0]` for `applyData 4`, `h = 0.1` and
  `some [14.33, 0.183, 0.741, 16.0]` for `exp (i/3)`, `h = 1/3` (the exact second derivative is at most `2.72`): the
  scaled residual is `5e-17`, so the numbers solve the system and are meaningless (a multiple of the kernel vector
  `(-11, 1, 1, -11)` is added); this is the case the `second4` docstring warns about (`n ≥ 5`). No value is asserted.

- *Benchmark `pde.compact`* (s4; `SciLeanRebornTests/bench/problems/pde.compact.json`, `lake exe scileanbench`,
  `python3 SciLeanRebornTests/bench/run_scipy.py`; SciPy 1.16.2, NumPy 2.3.3). `Compact.applyPeriodic Compact.first6 h u` for
  `sin (2 π xᵢ)` on `n = 100000` periodic nodes against the same system in NumPy (right side by `np.roll`, the cyclic
  system by `solve_banded` with the Sherman–Morrison correction, two banded solves); the data and the weights
  `cos (2 π xᵢ)` are built outside the timed call, the checksum is `cos_dot = h ∑ vᵢ cos (2 π xᵢ)`, exactly `π`
  (`tol = 1e-9`, `evals = n`, 50 repetitions). The checksum error is `2.4e-14` (Lean) and `0` (NumPy). The machine was shared
  (18 logical CPUs, load average `2` for the first measurement, `5 … 25` for the others, from other jobs), so the times
  vary by a factor of 2 between runs; the ratios are the stable part.
  - *First version* (`bands` by three `Tensor.ofFn` with a lambda per entry): Lean `min 33.9 ms`, median `34.5 ms`;
    SciPy `min 12.0 ms`, median `15.0 ms` (load `2.2`): ratio `≈ 2.3 … 2.8`, close to the limit. Split by temporary
    runners (same load): `bands` `11.5 ms`, `rightSide` `5.1 ms` (`51 ns` per node), `bands` + solve `29.6 ms`, so the
    solver `≈ 18 ms`. The generated C (`.lake/build/ir/SciLeanReborn/Examples.c`, the `Float` specialization in
    `Examples.compactDerivative`) showed the cause: `bands` built each array by `Tensor.ofFn` with a closure
    (`…bands…lam_0 … lam_2`, called through `lean_apply` with a boxed `Fin` and a boxed `Float` per entry).
  - *Change* (`Internal/Impl/Compact.lean` only): `bands` writes the three arrays in one `for_all_fast` loop with `set`
    into buffers created before the loop. The result is bit for bit the same (`testCompact`, `testCompactAccuracy`
    agree with the model as before). `bands` then takes `1.3 … 1.8 ms` (measured at load `17 … 20`).
    A dedicated periodic loop for the right side (`k` passes `dst[i] += wⱼ u[i + oⱼ]`, no per-node range object) was
    tried and gave no gain in an A/B run against `Stencil.applyInPlace` in the same process (`14 ms` against `14 ms` at
    load `15`), so it was dropped: `rightSide c true` is still `Stencil.applyInPlace c.rhs .periodic h u 0`.
  - *After* (6 interleaved runs at load `5 … 8`): Lean `min 30.8 … 43.1 ms` (medians `32.1 … 50.1 ms`), SciPy
    `min 20.9 … 26.0 ms` (medians `24.2 … 28.0 ms`); in the same pair of runs `30.8 / 20.9 = 1.5` and `32.1 / 24.2 = 1.3`
    (min / median); over all runs of the session the ratio of the minima is `1.3 … 1.7`. The time is below the 3× limit, so
    nothing more was tuned.
  - `scipy.linalg.solve_circulant` (FFT, the same right side and checksum): `min 31.2 ms`, median `38.0 ms`
    against `24.2 / 27.1 ms` for the `solve_banded` version in the same run (load `8`): slower than the banded
    solves for this system (checksum error `4.4e-16`). The runner of `pde.compact` uses the banded version.
  - *Generated C of the `Float` specialization* (`Examples.c`): the loops of `bands` (`forAllInRcoNatMProd3Loop`),
    of the closed `rightSide` (`forAllInRcoNatLoop`, with `rowSum` and `mirrorSum`) and of the periodic
    `Stencil.applyInPlace` have no `lean_apply_*`, no `lean_box_float`, no closure and no allocation (the only
    `lean_alloc_ctor` are the result tuples after the loops; `h ^ m` is one `pow` call per function). The cyclic solve
    `solveCyclic` (LinearAlgebra, unchanged) allocates five closures for its `Tensor.ofFn` copies of the block (`bl`, `bd`,
    `bu`, `bb`, `r`, with `lean_apply` and boxed entries per element) and a sixth for the result, around the two
    Thomas sweeps, which are specialized without `lean_apply` or boxing (`Tridiagonal.solve`, shared with the
    spline specialization). The solver is therefore the larger part of the time (`≈ 18 ms` of `34 ms` before the
    change); it is not changed here.

**Settled details (as built), Theory and Spec of the exactness (step s6).** `Internal/Theory/Compact.lean`
(`SciLeanReborn.Theory.FinDiff.Compact`, imports only `Theory/Stencils`): `residual α o w m f x h` and
`closureResidual α₀ o w m f x h` on plain data; `iteratedDeriv_poly`, `residual_poly_eq`,
`closureResidual_poly_eq` expand a polynomial of degree `< K` into its monomials, and `residual_poly_of_monomials`,
`closureResidual_poly_of_monomials` reduce the vanishing to the monomials `y ^ i`, `i < K` (the route by monomials, not by
moments); the five instances `first4_residual_poly` (`K = 5`), `first6_residual_poly` (`7`), `second4_residual_poly` (`6`),
`first3_closureResidual_poly` (`4`), `second3_closureResidual_poly` (`4`) are `norm_num` and `field_simp; ring` on the
finitely many monomials. No `sorry`. `Internal/Spec/Compact.lean` proves the five statements of `CompactSpec.lean` with the
residual written out (`Compact.residual` is defined in `CompactSpec.lean`, which imports the Spec file, so the Spec
statement cannot name it); the public theorems are one-line delegations that typecheck by unfolding `residual`.

**Settled details (as built), the Taylor bounds (step s7).** `Internal/Theory/Compact.lean`: the moment equations of an
interior equation are `∑ⱼ wⱼ oⱼ ^ q = q.descFactorial m · (α (-1) ^ (q - m) + [q = m] + α)` for `q < K` (the residual
of `y ^ q` at `x = 0`, `h = 1`); `stencil_taylor_sum` collapses the order-`K` Taylor polynomials of the right side to
`hᵐ` times the left side of the order-`K - m` Taylor polynomials of `f⁽ᵐ⁾` at `x ± h`, and
`abs_residual_le_of_moments` (`m < K`, `f ∈ C ᴷ`, `h > 0`, `|oⱼ| ≤ r`, `1 ≤ r`, `|f⁽ᴷ⁾| ≤ M` on `|y - x| ≤ r h`) gives
`|residual| ≤ (2 |α| / (K - m)! + ∑ⱼ |wⱼ| |oⱼ|^K / K!) h^(K-m) M`, using `iteratedDeriv_iteratedDeriv`
(`iteratedDeriv p (iteratedDeriv m f) = iteratedDeriv (m + p) f`) and `ContDiff.iterate_deriv'`. The constants of the
three instances (Theory `…_residual_bound`, Spec `Compact.…_residual_bound`, which the public statements delegate to):

| scheme | `K` | `r` | `C` |
|---|---|---|---|
| `first4` | 5 | 1 | `2 · (1/4) / 4! + 2 · (3/4) / 5! = 1/30` |
| `first6` | 7 | 2 | `2 · (1/3) / 6! + (2 · (1/36) · 2⁷ + 2 · (7/9)) / 7! = 1/378` |
| `second4` | 6 | 1 | `2 · (1/10) / 4! + 2 · (6/5) / 6! = 7/600` |

The Theory instances assume `C ᴷ` and the derivative bound on `|y - x| ≤ r h`; the public statements (`C ᴷ⁺¹`, bound on
`|y - x| ≤ 2 h`) imply them. No `sorry` in either file.

**Settled details (as built), Spec of the system (step s9).** `Internal/Spec/CompactSystem.lean` (imported by `Internal/Spec/CompactSolve.lean`) proves, at `ℝ` and without `sorry`: `Compact.bands_get` (the entries of `bands`, via
`writeLoop3_get`, a three-array write loop); `Compact.narrowCoupling_abs_lt`; the bridges `Compact.cycApply_bands`
(`cycApply` of the periodic bands is row `i` of `cyclicMatrix c.α n *ᵥ v`, with `finRotate_eq_mod` and
`finRotate_symm_eq_mod`) and `Compact.triApply_bands` (`triApply` of the closed bands is row `i` of `closedMatrix c.α
(narrowCoupling c) cl.α₀ n *ᵥ v`; it holds for every `n`, the entries of `bands` and of `closedLower`/`closedUpper`
being the same); and the entry lemmas of `rightSide`: `rightSide_periodic` (the convolution sum on the periodic
extension), `rightSide_closed_zero` and `_last` (closure offsets in `0 … 3`, `4 ≤ n`), `_interior` (`2 ≤ i`, `i + 3 ≤ n`,
`|oⱼ| ≤ 2`), `_narrow_first` (`m = 1`: `3/4 (w(i+1) - w(i-1)) / h`), `_narrow_second` (`m = 2`) and `_narrow_other`
(any other `m`, when no offset leaves the grid). The closed rows go through `writeLoop_get` and `rightSide_closed_mid`.

**Settled details (as built), Spec of the solve (step s10).** `Internal/Spec/CompactSolve.lean` proves the base statements
`Compact.applyPeriodic_spec`, `applyPeriodic_isSome`, `applyClosed_interior`, `applyClosed_closure` and
`applyClosed_isSome` (the public ones in `CompactSpec.lean` are one-line delegations), from `solveCyclic_spec_real`,
`solve_spec_real` and the two `…_isSome_of_dominant` theorems of `LinearAlgebra.Internal.Spec.Tridiagonal`, with the bands
and right-side lemmas of `CompactSystem.lean`. `applyClosed_eq_some` extracts `4 ≤ n`, the closure and the solver result
from `applyClosed = some v`. The solve is the solution of the Theory system (Internal): `applyPeriodic_mulVec`
(`cyclicMatrix c.α n *ᵥ v = rightSide c true h u`) and `applyClosed_mulVec` (`closedMatrix c.α (narrowCoupling c) cl.α₀ n
*ᵥ v = rightSide c false h u`), and under `|c.α| < 1/2` (and `|cl.α₀| < 1`) `applyPeriodic_unique` and
`applyClosed_unique`: every solution of the Theory system is the result.

**Settled details (as built), solvability of Lele's closures (step s11).** `Internal/Spec/CompactLele.lean` (no `sorry`;
no LinearAlgebra file changed). `fwd_ok_of_invariant` and `solve_isSome_of_invariant`: the Thomas solve is `some` if a
predicate `P k c'ₖ` holds at row `0` (`d₀ ≠ 0`, `P 0 (u₀ / d₀)` when `1 < n`) and for `0 < k < n`, `P (k - 1) c` gives
`dₖ - lₖ c ≠ 0` and, when `k + 1 < n`, `P k (uₖ / (dₖ - lₖ c))`. The proof is that of `Tridiagonal.fwd_ok`, using its `pivot`,
`FwdStep`, `fwd_body` and `forAllIn'_rco_result₃`. The hand-computed intervals hold, in this form:
- `applyClosed_isSome_of_first3` covers every first-derivative scheme (`m = 1`, so the coupling of rows `1` and `n - 2`
  is `1/4`) with the closure `first3` and `0 ≤ α ≤ 1/3`, so both `first4` and `first6`, for `n ≥ 4`. The invariant is
  `c'₀ = 2`, `c'ₖ ∈ [0, 1/2]` for `k ≥ 1`, and `c'ₙ₋₂ ≤ 2/7`. A coupling `a ∈ [0, 1/3]` gives `βₖ = 1 - a c'ₖ₋₁ ≥ 5/6`
  and `c'ₖ ≤ 1/2` (`first3_step`); `a = 1/4` gives `c'ₙ₋₂ ≤ 2/7` (`first3_step_pen`). The last pivot is
  `1 - 2 c'ₙ₋₂ ≥ 3/7`.
- `applyClosed_second4_isSome` (`n ≥ 5`): `c'₀ = 11`, `c'₁ = -1` (`β₁ = -1/10`), `c'₂ = 1/11` (`β₂ = 11/10`), and
  `c'ₖ ∈ [1/10, 1/9]` for `k ≥ 3` (`second3_step`, from `c'ₖ₋₁ ∈ [1/11, 1/9]`). The last pivot is
  `1 - 11 c'ₙ₋₂ ≤ -1/10`, because `n - 2 ≥ 3`.

**Settled details (as built), the files of the phase (step s12).** Public: `Compact.lean`, `CompactSpec.lean`. Internal:
`Impl/Compact.lean` (`narrowCoupling`, `bands`, `rightSide`), `Theory/Compact.lean` (`residual`, `closureResidual`,
exactness by monomials, the Taylor bounds), `Theory/CompactSystem.lean` (`cyclicMatrix`, `triMatrix`, `closedMatrix`,
dominance, solvability), `Spec/Compact.lean` (data and closed forms, exactness and bounds), `Spec/CompactSystem.lean`
(bands and right sides at ℝ), `Spec/CompactSolve.lean` (the solve theorems), `Spec/CompactLele.lean` (the pivot
invariant of the Thomas sweep). Constants: the Taylor constants `1/30` (`first4`, `K = 5`), `1/378` (`first6`, `K = 7`),
`7/600` (`second4`, `K = 6`); tolerances of the tests `1e-12` against the model; the comparison row `pde.compact`
is `done` with `bench: true`. Tests: `testCompact`, `testCompactAccuracy`; benchmark `pde.compact`.

- *Axioms audit* (end of Phase 7): `#print axioms` on all 21 theorems of `CompactSpec.lean` (`first4_rhs_applyAt`,
  `first6_rhs_applyAt`, `second4_rhs_applyAt`, `Closure.first3_rhs_applyAt`, `Closure.second3_rhs_applyAt`,
  `applyPeriodic_spec`, `applyClosed_interior`, `applyClosed_closure`, `applyPeriodic_isSome`, `applyClosed_isSome`,
  `applyClosed_first4_isSome`, `applyClosed_first6_isSome`, `applyClosed_second4_isSome`, the five `…_residual_poly`
  (three schemes, two closures) and the three `…_residual_bound`) gives exactly
  `propext`, `Classical.choice`, `Quot.sound` (all 21). `grep -rn sorry SciLeanReborn/FiniteDifferences` finds
  nothing.
