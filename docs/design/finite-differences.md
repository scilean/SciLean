# Finite differences: design

The area `FiniteDifferences` (namespace `SciLean.FinDiff`): difference stencils, numerical differentiation of functions,
grid operators, ENO/WENO reconstruction, scalar conservation laws by the method of lines and compact (Padé) schemes.
The general design (layout, Theory/Impl/Spec, scalars, states) is in [overview.md](overview.md).

## Scope

In: Fornberg weights on arbitrary nodes and the named stencils; `derivative` with Richardson extrapolation, `gradient`,
`jacobian`, `hessian`, and the Jacobian-vector product `jvp` on general vector spaces; 1D operators on `R^[n]` and
axis operators on `R^[n, m]` with periodic, Dirichlet, Neumann and one-sided boundaries, as functions, dense matrices
and tridiagonal bands; `poisson1D`; ENO2/3, WENO3, WENO5 (Jiang–Shu) and WENO-Z reconstruction; the semidiscrete
right-hand side of `uₜ + f(u)ₓ = 0` (WENO by flux splitting, MUSCL with TVD limiters) and the SSP-RK2/3 tableaus;
Lele's tridiagonal compact schemes with periodic and closed boundaries.

Out: systems of conservation laws (characteristic decomposition), multi-dimensional WENO, Riemann solvers beyond
Rusanov, summation-by-parts operators with SAT boundaries, spectral differentiation, implicit time stepping of PDEs,
nonuniform grids beyond the Fornberg weights, meshes and adaptivity, native kernels.

## Layout

`SciLean/FiniteDifferences.lean` is the umbrella and a "which function do I need" map. `Types.lean` holds the shared
data; six topic pairs follow the `<Topic>.lean` + `<Topic>Spec.lean` convention: `Stencils`, `Derivatives`,
`Operators`, `Reconstruction`, `ConservationLaws`, `Compact`. The public files are one-line delegations to
`Internal/Impl/` (generic in `[RealModelOps R Rs]`, runs at `Float`), `Internal/Theory/` (Mathlib only) and
`Internal/Spec/` (Impl at `ℝ` equals Theory). The module docstrings are the API reference.

The area uses other areas without changing them: `LinearAlgebra.solveTridiagonal`, `solveCyclicTridiagonal` and `cg`,
and `ODE.Tableau` / `ODE.Method.custom` for time stepping.

## Shared abstractions

A type exists only if it abstracts a pattern shared by several entry points or carries a method or result as data,
with only the fields its reader uses. An early draft had a type per topic (a `Derivatives.Kind` next to `Stencil`, a
`UniformGrid` that no function took, a `Flux` holding functions, a `Config` most readers ignored); it was rejected as
structure for its own sake and replaced by the few types below.

- **`Stencil R k`** (`offsets : Vector ℤ k`, `weights : R^[k]`, `derivative`, `order`) is the one object for "a
  difference formula". Weights are for unit spacing and every entry point divides by `h ^ derivative`, so a stencil is
  built once and used on any grid. The difference quotients of `derivative`, `gradient`, `jacobian` and `jvp` are
  stencils applied by `Stencil.applyAt`; the grid operators are `Stencil.apply`, `applyAxis`, `toMatrix`,
  `tridiagonal`; a compact scheme is an implicit stencil. Rejected: weights on a centred window only (cannot express
  one-sided or upwind formulas), `Fin k → ℤ` or `Array Int` offsets (`Vector` keeps the length in the type, like
  `weights` and `LU.perm`).
- **`Boundary R`** (`periodic`, `dirichlet left right`, `neumann left right`, `oneSided`) is the one treatment of the
  grid ends for every operator on grid data. Rejected: caller-padded data `R^[n + 2g]` (every caller would build the
  ghosts).
- **`ConservationLaw R`** (`flux`, `speed`) is the equation as one value, so no entry point takes a separate `f'`.
  `Flux`, `Limiter`, `Scheme` and `Reconstruction` are plain choices without functions.
- **No grid type.** The spacing `h` is an argument (`hx hy` in 2D); a difference never needs `x₀`, so a grid record
  would be an argument that nothing reads.
- **One argument order**: implicit sizes, then method, `bc`, `h`, data (`Stencil.apply s bc h u`, `rhs law scheme bc
  h u`). The exceptions are listed in the docstring of `Types.lean` (`reconstruct` has no `h`, `poisson1D` takes named
  Dirichlet values, `Compact.applyPeriodic` / `applyClosed` have no `bc`, `cflStep`).
- **In-place first.** Operators that run on large grids have destination-passing variants (`applyInPlace`,
  `applyAxisInPlace`, `laplacian1DInPlace`, `laplacian2DInPlace`, `reconstructInPlace`, `rhsInPlace`, `jvpInPlace`),
  and the pure variant is defined from the in-place one, so their equality is definitional (`…InPlace_eq`).
- **Defaults are the standard schemes**: `.weno5` is `ε = 1e-6`, `p = 2`; `.wenoZ5` is `ε = 1e-40`, `p = 1`;
  `Scheme.weno` is WENO5, `Scheme.muscl` is minmod with Rusanov; `derivative` uses `central2`.
- **Machine precision.** Every zero test and automatic step is `machinePrec · scale` (`RCOps.machinePrec`, `0` at
  `ℝ`), with the scale in the docstring; no bare constants. At `ℝ` the tests are exact, so the proofs are unaffected.
- **No panics.** Failures are reported (`Derivatives.Result.status`, `Option` from the linear solves); bad input such
  as `h = 0` gives `NaN` or an infinity.

## Boundaries

Ghost values are read through one function (`Stencil.read`); a node whose stencil stays on the grid reads `u` directly
for every `bc`.

- `periodic`: index modulo `n`.
- `dirichlet left right`: the values at the ghost nodes `-1` and `n`; wider stencils read the linear extrapolation
  through the ghost and the end node. Chosen as the weakest rule that keeps the operator affine in `u`, which `toMatrix`
  needs. Rejected: odd reflection about the boundary value; restricting Dirichlet to `k ≤ 3`.
- `neumann left right`: the end derivatives, ghosts by the central difference about the end node
  (`u₋ⱼ = u_j - 2 j h left`); a mirrored index off the grid is clamped to the nearest node.
- `oneSided`: in `apply` and the grid operators, a boundary node uses the Fornberg stencil on the nearest
  `w = min (max k (order + derivative)) n` nodes (`Stencil.windowWidth`), weights computed once per boundary node.
  Using only `k` nodes was rejected: the centred stencils would lose one order at the boundary rows. With the wider
  window, row `0` of `central2` is `(-3 u₀ + 4 u₁ - u₂) / (2h)`. For `n < w` the window is the whole grid, so the
  function is total. In `reconstruct` and `rhs`, `oneSided` instead repeats the nearest cell (outflow).

## Topics

**Stencils.** `fornberg nodes x₀ m` fills the Lagrange-derivative table node by node, `O(k² m)`, zero weights for
`m ≥ k`. `Stencil.uniform` builds unit-spacing stencils and the named stencils (`forward1`, `backward1`, `forward2`,
`backward2`, `central2`, `central4`, `secondCentral2`, `secondCentral4`) are defined from it, so their closed forms
are theorems, not definitions. Impl and Spec share named helpers (`Stencil.isOneSided`, `Stencil.nodeSum`), because
inline `match`es elaborate to distinct matchers that do not unify.

**Numerical differentiation.** `derivative f x s cfg` keeps one row of the Richardson table; the exponents follow from
the stencil (`s.order`, then `+2` per level if `s.isSymmetric`, else `+1`). The automatic first step is
`machinePrec ^ (1 / (order + derivative)) · max 1 |x|`, divided by `factor` per level. Three stop reasons:
`converged` (`error ≤ atol + rtol |value|`), `maxLevels`, `stepTooSmall` (`|h| ≤ machinePrec · max 1 |x|` or a
non-finite quotient). `error` is the distance to the previous level; it is an estimate, not a bound (with the
automatic step it can be `0` while the true error is at the rounding level). Each point is evaluated once: a point
whose offset is an earlier one times `factor ^ d` is read from a cache (only for `factor > 1`). Theorems take the
step explicitly; the automatic step is tested, never a theorem's subject. `gradient`, `jacobian`, `hessian` return
bare tensors (one formula per entry, no extrapolation, no `Result`); they walk one working copy of `x` (set, call,
restore), so their own cost is `O(n)` besides `f`. `hessian` evaluates each pair `i < j` once and writes both
entries (symmetric bitwise), `1 + 2 n²` calls.

**Jacobian-vector product.** `jvp f x v s step fx` on `f : X → Y` between general vector spaces (the NumLean mixins
`AddGroupOps`, `SMul`, `Axpy`, `RNorm`) is `Stencil.applyAt` along `t ↦ f (x + t v)`; default `forward1`. The
automatic step `machinePrec ^ (1/(order+1)) (1 + ‖x‖) / ‖v‖` moves the argument by the same distance whatever `‖v‖`;
`v = 0` returns `0` without calling `f`; a known `f x` passed as `fx` makes `forward1` cost one call. `jvpInPlace`
takes an in-place `f` and caller-owned buffers (shifted point, `f x`, `f` output, result) and allocates nothing beyond
`f`; `jvp` is `jvpInPlace` with a by-value `CopyInto`. The accumulator starts from the first term, not from
`0 • dst`, so a `NaN` left in `dst` cannot leak in. It is the matrix-free product a Newton–Krylov solver needs.

**Grid operators.** The 1D node sums exist in a reader-generic form (`get : ℤ → R`), so one kernel serves a vector, a
column and a row. `applyAxis` walks the flat row-major view of `R^[n, m]` with strides; `laplacian2D` writes
`axis0 + axis1` per node in one pass with no grid temporary, interior nodes by a tail loop over natural flat indices
(no `ℤ` arithmetic, no range object per node). `toMatrix` is the linear part: `apply bc u = toMatrix *ᵥ u + apply bc
0`, the boundary values going to the right-hand side as in `poisson1D`. `tridiagonal` reads the band from the same
entries as `toMatrix` (bitwise equal), except `periodic`, which sums weights by offset class and wraps into the
corners. Operators are data of a stencil and a boundary, not structures with a matrix field, so SBP operators can be
added later. `poisson1D` (Dirichlet, `solveTridiagonal`) is the one solve entry point; the 2D Poisson solve by `cg`
stays an example (`Examples.poisson2D`). `OperatorsSpec` also has the periodic facts used by the Schrödinger example:
summation by parts, consistency at every node, the ground-state transform and its two form bounds.

**Reconstruction.** `reconstruct method bc ū` returns `(u⁻, u⁺)` at the `n` interfaces `i + 1/2` (the right end of
cell `i`); the left end `-1/2` is not returned. The right-biased value is the left-biased formula on the mirrored
window, and `interfaceValues` is generic in the reader, so `rhs` reuses it on split fluxes. The window-level pieces
(substencil weights, smoothness indicators, WENO and WENO-Z weights, ENO shift) are not public: they are Theory
definitions that the Spec statements name. ENO3 is the coefficient form of Shu's procedure (equal to the Newton form at
`ℝ`), ties go left. At `Float`, `x ^ 2` is `x * x` and `(ε + β) ^ p` is `powNat` (products for `p ≤ 2`): libm `pow`
was most of the run time. Ghost cells use `Stencil.read bc 1`, since there is no spacing.

**Conservation laws.** `rhs law scheme bc h u` computes the global speed `α = maxᵢ |f' uᵢ|` once and one loop over
interfaces carries the previous flux, so each interface flux is computed once and `dst` is never read. `Scheme.weno`
splits `f^± = (f ± α u)/2` (global Lax–Friedrichs) and reconstructs both by `interfaceValues`; `Scheme.muscl` limits
the slope with an exact `c - b = 0` test (no epsilon), so a constant state has slope exactly `0`. Ghost cells are read
at the real spacing `h`. Time stepping is only through the ODE area: `sspRK2` and `sspRK3` are `ODE.Tableau` data
for `ODE.Method.custom` (Butcher form of Shu–Osher), not a new `ODE.Method` constructor and not a
`solveConservationLaw` wrapper. The examples use the fixed-step in-place solver with `⌈t1 / cflStep⌉` steps: the SSP
property and the CFL condition need fixed steps, and the adaptive solver's step doubling would triple the cost while its
error control means nothing for a TVD scheme. Rusanov is not claimed monotone (it is only where the local speed
dominates `|f'|` between the states); monotonicity and Harten's lemma are stated for Lax–Friedrichs. Performance:
`@[specialize law]` on `rhsInPlace` and `globalSpeed` removes the closure calls and float boxing of `law.flux`;
specializing on `scheme` too was rejected, since the copy rebuilt the literal `ε` by `Rat.ofScientific` on every pass
and was several times slower.

**Compact schemes.** `Compact R k` is a coupling `α`, a right-hand `Stencil` and an optional `Closure` (a coupling
`α₀` and a one-sided `Stencil R 4`, mirrored at the right end). `first4`, `first6`, `second4`, `Closure.first3`,
`Closure.second3` are literal data. `applyPeriodic` solves by `solveCyclicTridiagonal`; `applyClosed` uses the closure
at both ends with `solveTridiagonal`, reads no ghosts (so it has no `Boundary`), and returns `none` for `n < 4` or
without a closure. Rows `1` and `n - 2` use the narrow fourth-order scheme. The bands are written by one loop with
`set`; building them by `Tensor.ofFn` with a lambda boxed every entry. Lele's closures (`α₀ = 2`, `α₀ = 11`) are not
diagonally dominant; their solvability is proved by an invariant on the pivots of the Thomas sweep (`second4` needs
`n ≥ 5`: at `n = 4` the system is singular, and at `Float` the sweep then returns meaningless numbers). The third-order
closures limit the global order of all three schemes to 3.

## What is proved and what is tested

Statements are at `ℝ` in exact arithmetic: Impl at `ℝ` equals the Theory formula or recurrence, and the order
statements are Theory theorems with explicit constants. Highlights: the Vandermonde system and uniqueness of Fornberg's
weights, exactness on polynomials and Taylor bounds, the closed forms of the named stencils and compact schemes; the
Richardson table and the `h² M / 6`, `h⁴ M / 288` bounds, the entry formulas of `gradient`/`jacobian`/`hessian`, the
`jvp` formulas and consistency (`jvp_forward1_tendsto`); `toMatrix`/`tridiagonal` against `apply`, positive
definiteness and the sine eigenvectors of the Dirichlet Laplacian, second-order consistency; positivity, normalization
and bounds of the WENO weights, polynomial exactness, and the fifth order of WENO5-JS and WENO-Z for fixed `ε` and
`h ≤ 1` (constants grow like `ε^{-p}`, so they are informative only for `h² ≲ ε`); flux consistency and monotonicity,
Sweby's region, periodic conservation, the SSP convex-combination identities, Harten's lemma; the compact systems'
unique solution and the solvability of Lele's closures.

There is no `sorry` in `SciLean/FiniteDifferences/` (`grep -rn sorry` finds nothing). Rounding, measured orders,
overshoots, the accuracy of automatic steps and timings are tested, not proved: `SciLeanTests/FiniteDifferences.lean`
against SciPy (`differentiate`, `optimize.approx_fprime` bitwise for `forward1`, `sparse.diags`, `solve_banded`,
`cg` iteration counts) and against NumPy models in `SciLeanTests/reference/plan_values.py` for what SciPy lacks
(Fornberg, ENO/WENO, the conservation-law runs, the compact systems). Benchmarks: `diff.finite`, `pde.operators`,
`pde.weno`, `pde.conservation`, `pde.compact` (`lake exe scileanbench`, SciPy runner in `SciLeanTests/bench/`).

## Open

- Ghost cells of `reconstruct`: without a spacing, `neumann` values are differences per cell and `oneSided` is
  constant extrapolation (first order at the boundary cells). Alternatives: a spacing argument, or higher-order
  one-sided extrapolation; both change the public contract. `rhs` is not affected (it has `h`).
- `derivative` has no "estimate stopped decreasing" stop. Measured: it would matter only for `forward1` with the
  automatic step, where the value is already at the rounding level. Adding it is a new `Status` constructor.
- `jvpInPlace` returns a fresh `0`, not `dst`, for a zero direction or an empty stencil.
- `rhs` evaluates `law.flux` six times per interface; a sliding window of cell values would make it once per cell but
  changes the loop invariant of the proof.
- The 2D `cg` solve is about 4.5× SciPy's CSR version: the matrix-free five-point apply is the cost. The cyclic
  tridiagonal solve of `LinearAlgebra` copies its blocks with `Tensor.ofFn` closures and dominates `pde.compact`.
- `Examples.cgLaplacian` and `ritzValues` in `SciLeanExamples/Usage.lean` use a local `Examples.laplacian1D` instead
  of `FinDiff.laplacian1D`.
- Out-of-scope items above (systems, multi-D, SBP-SAT, implicit PDE stepping) are candidates for later plans.
