# SciLeanReborn: basic numerical algorithms with specifications

Workflow-archived: 2026-10-08, superseded by the API-first plans (`scilean_reborn_fill_plan.md`); its run (Phase 1 Core done, Phase 2 LU to step s27) is tagged `archive/scilean-reborn-v1`. Kept as design input.

Workflow-allowed-paths: SciLeanReborn/, SciLeanReborn.lean, SciLeanRebornTests/, SciLeanRebornTests.lean, README.md, ai/notes/

## Status

Written 2026-10-03, no phase started. The project skeleton builds (`lake build`, `lake exe
scileantests`, `lake exe scileanbench`). The architecture, its reasoning, all core signatures, the
open design questions and the NumLean gaps are in **`ai/notes/design.md`: read it first, every
phase implements a section of it.**

## Goal

A library of basic numerical algorithms (dense linear solves as support, root finding,
interpolation, quadrature, ODE solvers, optimization) where every algorithm has

1. a mathematical specification on Mathlib types (L1 target + L2 clean algorithm),
2. a fast implementation on NumLean, generic in the scalar and run at `Float`,
3. proved theorems: implementation at `ℝ` = L2 spec; L2 spec approximates L1 under stated
   hypotheses; generic driver theorems for the engineering (callbacks, stopping, traces),

and where the areas share one set of core abstractions and use each other (design §6).

## Rules for every phase

1. **Paths.** Only the paths in `Workflow-allowed-paths`. Never edit `lakefile.toml`,
   `lean-toolchain`, `lake-manifest.json` (the skeleton is complete: libraries `SciLeanReborn`,
   `SciLeanRebornTests`; executables `scileantests`, `scileanbench`). Never edit `../NumLean` or
   any other repository.
2. **Builds.** `lake build` (default targets: both libraries), `lake exe scileantests` (run-time
   tests), `lake exe scileanbench` (benchmarks, only where a phase asks for it). Never compile
   Mathlib, never run `lake clean`/`lake update`, never touch `.lake`. If a build would compile
   `Mathlib.*`, stop and report.
3. **Proof integrity.** No `sorry`, `admit`, `axiom`, `native_decide`, `maxHeartbeats 0`. A
   theorem that is too hard for the phase is stated as a **named `Prop` definition**
   (`def Foo : Prop := …`, docstring "Stated, not proved.") only where the phase says so;
   otherwise it must be proved. `#print axioms` of headline theorems shows only `propext`,
   `Classical.choice`, `Quot.sound`.
4. **Scalars.** Implementations are generic in `{R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]`
   (or the weakest of `[ROps R]` that suffices); **no universe polymorphism**. They run at `Float`
   and are proved at `ℝ` (with `SciLeanReborn/Core/Real.lean`). States are `Tensor R I` with
   `{I : Type} {nI : ℕ} [IndexType I nI]`; values (integrands, interpolated data) use
   `ValueOps Y R` (design §3).
5. **Layers and files.** Spec files `SciLeanReborn/<Area>/Spec/*.lean` import only Mathlib and
   other `Spec` modules (never NumLean). Implementation files `SciLeanReborn/<Area>/*.lean`.
   Transfer theorems (implementation at `ℝ` = spec) in `SciLeanReborn/<Area>/Transfer/*.lean`.
   Names: implementation `foo`, L2 spec `fooSpec`, transfer `foo_eq_fooSpec`, math theorems
   descriptive. Every public definition and theorem has a docstring.
6. **Module system.** Library files: `module`, `public import …`, `@[expose] public section`
   (NumLean's convention). Test files: ordinary files (no `module`).
7. **Every algorithm is an `Iteration`** (`SciLeanReborn/Core/Iteration.lean`) run by the shared
   driver, reports `Retcode` and `Stats`, takes tolerances as `Tol R`, and is exposed through the
   area's entry point (design §4.5, §5) plus an `Algorithm` instance. Inner solvers add their
   `Stats` to the outer ones.
8. **Performance rules** (design §8, from FMM `PERFORMANCE.md`): hot loops with `for_all_fast`
   (≤ 6 mutable scalars) or tail recursion; no core `for` with mutable tuples in hot code;
   comparisons through `rle`/`rlt`; no product-index tensor access in loops (flat index +
   `Tensor.reindex`); no float literals inside loops (tables built at `init`); keep buffers
   uniquely owned and read sizes before passing a tensor on; vector work through NumLean tensor
   operations and the fused helpers of `Core/VecOps.lean`. Where a phase sets an allocation or
   timing target, check it by reading the specialized function in `.lake/build/ir/**.c`
   (`lean_alloc_ctor`, `lean_box_float`, `Float_ofScientific`, `lean_apply_`).
9. **Tests.** One test module per area, `SciLeanRebornTests/<Area>.lean`, imported by
   `SciLeanRebornTests.lean`; run-time checks are a `run : IO Unit` that throws on failure, called
   from `SciLeanRebornTests/Main.lean`. Every reference value states its source (closed form,
   DLMF/Abramowitz–Stegun, QUADPACK constants, or a script). Reference values computed with
   SciPy (1.16.2 is installed) come from a script in `SciLeanRebornTests/reference/*.py` that the
   test names; values quoted in this plan were computed that way on 2026-10-03. Compare floats
   with a stated tolerance, never `==` (except bitwise tests that say so).
10. **NumLean gaps.** A missing NumLean feature gets a local workaround marked `-- GAP(N<k>)`
    (ids of design §12; new ones continue the numbering) and an entry in **Findings** below with
    what was measured. Never a silent workaround.
11. **API stability.** Signatures of earlier phases are changed only when a phase says so or when
    the change is recorded in the phase's notes (the gate reviews unasked changes of APIs,
    binders, instances and semantics).
12. **Root files.** Each phase adds its modules to `SciLeanReborn.lean` and its tests to
    `SciLeanRebornTests.lean` and `SciLeanRebornTests/Main.lean`.

## Phase 1: Core abstractions

The shared vocabulary of all areas (design §3, §4). No numerical area yet.

1. `SciLeanReborn/Core/Scalar.lean`: `rle`, `rlt` (GAP(N3)), `rabs`, `rmax`, `rmin`, `rsign`,
   `rclamp`, with `@[simp] rle_eq`/`rlt_eq` (`= decide (a ≤ b)`, by `rfl`). Binder `[ROps R]`.
   Literals (GAP(N4)): namespace `SciLeanReborn.Literals` with a scoped low-priority
   `instOfScientific [RatCast R] : OfScientific R` that converts the decimal through `ℚ`, written
   so that 17-digit mantissas are converted with at most one rounding beyond the decimal (split
   the mantissa into two parts below 2⁵³ and add the two quotients); `ofRat (q : ℚ) : R`.
2. `SciLeanReborn/Core/Tol.lean`: `Tol R` (`abs`, `rel`), `Tol.bound`, `Tol.accepts`.
   `SciLeanReborn/Core/Spec/Tol.lean`: `Tol.Accepts` over `ℝ`. `Core/Tol` also proves
   `Tol.accepts_iff` at `R = ℝ` (NumLean's `ROps ℝ` instance).
3. `SciLeanReborn/Core/Retcode.lean`: `Retcode` (constructors of design §4.2), `Retcode.isSuccess`,
   `Stats` with `Add`, `Stats.zero_add`/`add_zero` (`@[simp]`), small helpers (`Stats.addF n` etc.).
4. `SciLeanReborn/Core/Iteration.lean`: `Iteration S`, `Control`, `RunResult S`,
   `Iteration.run` (tail recursive on the fuel), `Iteration.runM` (callback after every step;
   `halt` → `.terminated`; fuel exhausted → `.maxIters`).
   `SciLeanReborn/Core/Spec/Iteration.lean` (may import `Core/Iteration`, which has no NumLean
   dependency): `run_state`, `run_iters_le`, `run_stop`, `run_eq_runM`, `run_invariant`, and
   `runM_spec` as a `Std.Do` triple for any `[WPMonad m ps]` (preferred) or as Batteries
   `SatisfiesM` (acceptable; say which in the docstring).
5. `SciLeanReborn/Core/Trace.lean`: callback combinators `Callback.none`, `every`, `andThen`,
   `record (proj : S → T) : ℕ → S → StateM (Array T) Control`, `print`, `haltWhen`; a lemma that
   `record` never halts.
6. `SciLeanReborn/Core/Algorithm.lean`: `SolveOptions`, class `Algorithm A P O S Sol`
   (design §4.5), `solve`, `solveM`, `solve_eq_solveM`, `solveM_spec` (from `runM_spec`).
7. `SciLeanReborn/Core/Oracle.lean`: `DiffFn`, `VecFn`, `JacFn`, `Objective`, `DiffObjective`,
   `HessObjective` (design §4.3), and the unlawful constructors `DiffFn.ofCentralDiff`,
   `JacFn.ofForwardDiff`, `DiffObjective.ofCentralDiff` (step `h` as an argument). The `Lawful`
   predicates come in Phase 2.
8. `SciLeanReborn/Core/Value.lean`: class `ValueOps Y R` and instances for `R` and `Tensor R J`
   (`axpy` through NumLean's `tensorAxpy`, see Phase 2 item 3 for the shared helper; here a
   direct definition is fine).
9. Remove the skeleton placeholder `SciLeanReborn/Basic.lean` (and its use in
   `SciLeanRebornTests/Smoke.lean`, `Main.lean`); `SciLeanReborn.lean` imports the `Core` modules.
10. Tests `SciLeanRebornTests/Core.lean`: an `Iteration` for the Babylonian square root of 2 with
    a `Tol` stop (converges to `1.4142135623730951`, `Float.sqrt 2`, in ≤ 6 iterations from 1);
    `maxIters` when the fuel is 2; `terminated` from a callback halting at iteration 3; a
    `record` trace of length = `iters`; `Stats` addition; `rabs`/`rmax`/`rmin` at `Float`
    including `-0.0` and equal arguments; literals: `(0.94910791234275852 : R)` at `R = Float`
    within 1 ulp of the native literal (`toBits` difference ≤ 1), `(1e-8 : R)` and `(0.1 : R)`
    bitwise equal to the native literals.

Exit criterion: `lake build` and `lake exe scileantests` succeed with no warnings; all items
exist with docstrings; `run_state`, `run_stop`, `run_invariant`, `run_eq_runM`, `runM_spec`,
`solveM_spec`, `Tol.accepts_iff` are proved; the core modules import no Mathlib analysis beyond
what they use.

## Phase 2: The ℝ model, transfer lemmas, fused vector operations, dense linear solves

Everything needed to prove "implementation at `ℝ` = spec" (design §2), and the linear solves used
by Newton, implicit ODEs and splines (design §5.1).

1. `SciLeanReborn/Core/Real.lean` (GAP(N1)): `noncomputable instance : RealModelOps ℝ (Vector ℝ)
   where` and `noncomputable instance : LawfulRealModel ℝ := {}` (probed: all fields are
   inferred). Diamond checks as `example`s by `rfl`: `+`, `*`, `0`, `1`, `•` on `ℝ` through
   `RealModelOps` agree with Mathlib's; `x + y` on `Tensor ℝ I` through Mathlib's `AddCommGroup`
   is NumLean's `x + y` (probed `rfl`); the same for `•`, `-`, `0`. Document any non-`rfl`
   agreement as a lemma instead.
2. `SciLeanReborn/Core/ForAll.lean` (GAP(N12)): `for_all_fast` loops over `Nat` ranges as left
   folds over `List.range'` (port of `FastMultipoleMethod/FMMImpl/ForAll.lean`,
   `forAllIn'_eq_foldl_range'`, with attribution), plus `ifPos`/`ifNeg` helpers if needed.
3. `SciLeanReborn/Core/VecOps.lean` (GAP(N7), GAP(N8)): fused, in-place-when-unique
   `axpy (a : R) (x y : Tensor R I) : Tensor R I` (`y + a • x`, built on
   `TensorRingOps.tensorAxpy` with `Layout.id` as NumLean's `instAdd`), `axpby`, `scal`,
   `lincomb (c : R^[s]) (K : Tensor R (Fin s × I)) : Tensor R I` (= `c *ᵥ K`), `maxAbs`, `sumSq`,
   `wrmsNorm (t : Tol R) (e u v : Tensor R I) : R` (one `for_all_fast` pass over the flat data),
   `Tensor.mapR`/`zipWithR` (flat `for_all_fast` loops). `Core/Value.lean` switches its tensor
   `axpy` to `VecOps.axpy`.
4. `SciLeanReborn/Core/Transfer.lean` (GAP(N2)): `register_simp_attr scilean_transfer`; at `ℝ`,
   with `toE := Tensor.euclideanEquiv`: lemmas for `toE` of `0`, `+`, `-`, `•`, `axpy`, `axpby`,
   `scal`, `lincomb` (vs `Matrix.vecMul` of `matrixEquiv`), `Tensor.ofFn`, `getElem`;
   `Tensor.dot x y = inner (toE x) (toE y)`; `RNorm.rnorm x = ‖toE x‖` and `= ‖x‖` (Mathlib norm
   on `Tensor ℝ I`); `maxAbs x = ‖toE x‖∞`-style statement via `Finset.sup'`; `wrmsNorm` vs
   `wrmsNormSpec` (the latter added to `Core/Spec/Tol.lean`). Tag them `@[scilean_transfer]`
   (and `@[simp]` only when they are normal-form lemmas, see `NumLean/ai/skills/lean-performance`).
5. `SciLeanReborn/Core/Spec/Oracle.lean`: `DiffFn.Lawful`, `JacFn.Lawful`,
   `DiffObjective.Lawful`, `HessObjective.Lawful` (design §4.3). `SciLeanReborn/Core/Spec/Value.lean`:
   `LawfulValueOps` and its instances for `ℝ` and `Tensor ℝ J`.
6. `SciLeanReborn/LinearAlgebra/Internal/Spec/Dense.lean`: specs on `Matrix (Fin n) (Fin n) ℝ`:
   forward/back substitution `solveLowerSpec`/`solveUpperSpec`, LU with partial pivoting
   `luSpec` (as a function returning permutation, `L`, `U`, or failure), `tridiagSpec`.
7. `SciLeanReborn/LinearAlgebra/Dense/Triangular.lean`, `Dense/LU.lean`, `Tridiagonal.lean`:
   `solveLower`, `solveUpper` (unit/non-unit diagonal), `LU.factor : R^[n, n] → Except Retcode
   (LU R n)` (partial pivoting by `rabs` and `rlt`, `.singular` when the pivot is `0`),
   `LU.solve`, `LU.solveInPlace`, `Tridiag.solve` (Thomas, `.singular` on zero pivot). Flat
   indices, `for_all_fast`, in place.
8. `SciLeanReborn/LinearAlgebra/Transfer/Dense.lean` at `ℝ`: `solveLower_eq_spec`,
   `solveUpper_eq_spec`, `LU.factor_spec` (on `.ok f`: `P A = L U` as matrices),
   `LU.solve_spec` (`matrixEquiv A *ᵥ toE (f.solve b) = toE b`), `LU.factor_ok_of_det_ne_zero`,
   `Tridiag.solve_spec` (under nonzero pivots, e.g. strict diagonal dominance:
   `Tridiag.pivots_ne_zero_of_diagDominant`).
9. Tests `SciLeanRebornTests/LinearAlgebra.lean`: 3×3 system with integer solution
   `(1, -2, 3)` (hand-computed right side); the 5×5 Hilbert matrix with `b = H·1`: solution within
   `1e-10` of `1` (condition ≈ 4.8e5); a deterministic pseudo-random 50×50 system: residual
   `‖Ax − b‖/‖b‖ < 1e-12`; a singular matrix → `.singular`; tridiagonal `(-1, 2, -1)` of size 100
   against the dense LU (`< 1e-12`). Transfer `example`s at `ℝ` with concrete 2×2 matrices.
10. Benchmark `SciLeanRebornTests/Bench.lean`: LU factor + solve for `n = 100, 200` (minimum of 3
    runs); record the times and `numpy.linalg.solve` times on the same machine (script
    `SciLeanRebornTests/reference/linsolve_bench.py`) in Findings.

Exit criterion: builds and tests pass; the ℝ instances exist with diamond checks; the transfer
lemmas of item 4 and the linear-solve theorems of item 8 are proved; the LU inner loop allocates
nothing per element (checked in the C); benchmark numbers recorded.

## Phase 3: Scalar root finding

Design §5.2 (scalar part). Entry point `Roots.findZero`.

1. `SciLeanReborn/RootFinding/Problem.lean`: `ZeroProblem R`, `DiffZeroProblem R`,
   `ZeroOptions R` (extends `SolveOptions`; `xtol`, `ftol : Tol R`, `eps : R`, with a
   `ZeroOptions.default` at `Float` using `MachinePrecision`), `ZeroSolution R`; `Roots.findZero`
   and `Roots.findZeroM` (callback).
2. `SciLeanReborn/RootFinding/Bracketing.lean`: `Bisection` and `Brent` (Brent–Dekker:
   inverse quadratic interpolation / secant / bisection with Brent's acceptance tests, as in
   Brent 1973 ch. 4 / SciPy `brentq`), each as an `Iteration` on a state
   `{a b c fa fb fc d e : R, stats : Stats}` and an `Algorithm` instance; `noBracket` when
   `f a`, `f b` have the same sign; `success` when the bracket width ≤ `xtol.bound |b|` or
   `f b = 0` or `|f b| ≤ ftol`.
3. `SciLeanReborn/RootFinding/Newton.lean`: `Newton`, `Secant`, `SafeNewton` (Newton inside a
   maintained bracket, bisection when the Newton step leaves it or does not halve `|f|`);
   `singular` on a zero derivative (Newton), `stalled` when the step is below `eps·|x|`.
4. `SciLeanReborn/RootFinding/Internal/Spec/Bracketing.lean`: `SignChange f a b`, `bisectStepSpec`,
   `bisect_signChange` (invariant), `bisect_width` (`(b₀ − a₀)/2ᵏ`), `exists_root_mem_bracket`
   (IVT), `bisect_error_le` (`|midpoint − x*| ≤ (b₀ − a₀)/2^{k+1}` for some root `x*`);
   `BrentInvariant` (sign change, `|f b| ≤ |f a|`, nesting) and `brentStepSpec`.
5. `SciLeanReborn/RootFinding/Internal/Spec/Newton.lean`: `newtonStepSpec f f' x := x − f x / f' x`;
   `newton_quadratic`: `f ∈ C²` on a neighbourhood, `f x* = 0`, `|f'| ≥ m > 0` and `|f''| ≤ M`
   there ⇒ `|x_{k+1} − x*| ≤ M/(2m) · |x_k − x*|²` (proved, Taylor with Lagrange remainder);
   corollary: convergence when `M/(2m)·|x₀ − x*| < 1`.
6. `SciLeanReborn/RootFinding/Transfer/Scalar.lean` at `ℝ`: the bisection step is
   `bisectStepSpec`; every Brent step preserves `BrentInvariant` (so `run_invariant` gives it for
   the result) and a `success` result lies in a bracket of width `≤ xtol.bound`; the Newton step is
   `newtonStepSpec` with `F.fdf` (for `F.Lawful`, `f' = deriv f`).
7. Tests `SciLeanRebornTests/RootFinding.lean` (reference: `SciLeanRebornTests/reference/roots.py`,
   SciPy `brentq` with `xtol=1e-15`): `x³ − 2x − 5` on `[2, 3]` → `2.094551481542327` (Wallis);
   `cos x − x` on `[0, 1]` → `0.7390851332151607`; Kepler `E − 0.5 sin E − 1` on `[0, 2]` →
   `1.4987011335178484`; all methods to `1e-14`; Newton on `(x − 1)³` converges linearly
   (check the observed rate ≈ 2/3); `noBracket` on `x² + 1`; `singular` for Newton at a
   stationary start; evaluation counts of `Brent` vs `brentq` (`full_output`) within 1.5×.

Exit criterion: builds and tests pass; the theorems of items 4–6 are proved; `Roots.findZero`
works with each method through the `Algorithm` interface and with a tracing callback.

## Phase 4: Nonlinear systems

Design §5.2 (systems). Entry point `Roots.solveSystem`. Uses Phase 2 (LU) and Phase 3 patterns.

1. `SciLeanReborn/RootFinding/System.lean`: `SystemProblem R I` (`F : JacFn R I I`, `x0`),
   `SystemOptions R` (`tol : Tol R` for `wrmsNorm` of `F x` and of the step, `maxDamping`),
   `SystemSolution R I`; `Roots.solveSystem`, `Roots.solveSystemM`.
2. `Newton` (damped: full step, then halving while `½‖F‖²` does not decrease by the Armijo factor
   `1e-4`, up to `maxDamping`), with `singular` from the LU.
3. `SimplifiedNewton` for use inside implicit ODE steps: takes an existing `LU R nI` (frozen
   Jacobian of a shifted system `M = I − hγJ`), iterates `Δ = M⁻¹ r(x)`, Hairer's rate estimate
   `θₖ = ‖Δₖ‖/‖Δₖ₋₁‖`, stops when `θₖ/(1−θₖ)·‖Δₖ‖ ≤ κ·tol` (κ = 0.1 default) or diverges
   (`θ ≥ 1` → `.stalled`) or exceeds `maxIters` (default 7). API:
   `SimplifiedNewton.solve (lu : LU R nI) (r : Tensor R I → Tensor R I) (x0 : Tensor R I)
   (opts) : SystemSolution R I`.
4. `SciLeanReborn/RootFinding/Internal/Spec/System.lean`: `newtonSystemStepSpec` (on
   `EuclideanSpace ℝ (Fin n)` with `fderiv`/`Matrix` inverse); the contraction theorem for
   simplified Newton: if `x ↦ x − M⁻¹ r(x)` is `ContractingWith θ` on a closed ball that it maps
   into itself, the iteration converges to the unique zero in the ball with
   `‖xₖ − x*‖ ≤ θᵏ/(1−θ)·‖x₁ − x₀‖` (proved from Mathlib's `ContractingWith`); `NewtonKantorovich`
   as a named `Prop` (stated, not proved).
5. `SciLeanReborn/RootFinding/Transfer/System.lean` at `ℝ`: the undamped Newton step is
   `newtonSystemStepSpec` for `F.Lawful` and nonsingular Jacobian (via `LU.solve_spec`); the
   simplified Newton step is the spec map of item 4.
6. Tests `SciLeanRebornTests/System.lean`: `x² + y² = 4, xy = 1` from `(2, 0.5)` →
   `(1.9318516525781366, 0.5176380902050415)` (closed form `((√6+√2)/2, (√6−√2)/2)`); the gradient
   of Rosenbrock = 0 from `(−1.2, 1)` → `(1, 1)`; Broyden tridiagonal `n = 100` (Moré–Garbow–
   Hillstrom 1981 problem 30) residual `< 1e-10`; finite-difference Jacobian (`JacFn.ofForwardDiff`)
   reaches the same solution; singular Jacobian → `.singular`; simplified Newton on a linear system
   converges in one iteration.

Exit criterion: builds and tests pass; theorems of items 4–5 proved (Kantorovich as named
`Prop`); `SimplifiedNewton.solve` reports factorizations/solves in `Stats` and does not
refactorize.

## Phase 5: One-dimensional interpolation

Design §5.3 (1D). The `Interp1D` interface shared with ODE dense output and quadrature.

1. `SciLeanReborn/Interpolation/Interp1D.lean`: class `Interp1D T R Y` (`domain`, `eval`,
   `deriv`, `integral`); `Extrapolation` (`.flat | .linear | .throw` (returns the boundary value
   and is documented), `.periodic`).
2. `SciLeanReborn/Interpolation/Search.lean`: interval lookup on a sorted grid `R^[n+1]` by binary
   search (`rlt`), and on a uniform grid by `ROps.floor` with clamping; spec lemma: the returned
   `i` satisfies `xs[i] ≤ x < xs[i+1]` (or the boundary cases) at `ℝ`.
3. `SciLeanReborn/Interpolation/Linear.lean`: `PiecewiseLinear R Y n` (grid `R^[n+1]` and values
   `Tensor Y (Fin (n+1))`: NumLean packs nested tensors flat, so `Y = R` and `Y = Tensor R J` share
   one representation), `fit`, `eval`, `deriv`, `integral`; `Interp1D` instance.
4. `SciLeanReborn/Interpolation/Hermite.lean`: `CubicHermite R Y n` (values + derivatives), the
   same API; plus `cubicHermiteMin` (minimizer of the cubic through `(a, φa, φ'a)`, `(b, φb, φ'b)`
   inside `[a, b]`, used by line searches in Phase 12).
5. `SciLeanReborn/Interpolation/Spline.lean`: `CubicSpline R n` for scalar data with boundary
   conditions `.natural`, `.clamped d0 dn`, `.notAKnot`, moments by `Tridiag.solve` (not-a-knot via
   the bordered system or the standard reduction), `Interp1D` instance.
6. `SciLeanReborn/Interpolation/Barycentric.lean`: `Barycentric R n` (nodes, values, weights),
   `chebyshevNodes2 n` (Chebyshev points of the 2nd kind on `[-1,1]`, weights `(−1)ʲ`, halved at
   the ends), general weights by the `O(n²)` formula, evaluation by the 2nd barycentric formula
   (exact node hits handled).
7. Specs `SciLeanReborn/Interpolation/Internal/Spec/*.lean`: piecewise-linear and Hermite interpolants as
   functions `ℝ → E`; `cubicSplineSpec` (conditions: interpolation, C², boundary condition);
   Lagrange via Mathlib `Lagrange.interpolate`; `LawfulInterp1D` class (design §5.3).
   Theorems: interpolation conditions for all four; Hermite derivative conditions;
   `piecewiseLinear_error_le` (`|f x − Lf x| ≤ h²/8 · sup|f''|` for `f ∈ C²`, proved);
   `integral` equals the integral (each); `CubicSplineError` (`O(h⁴)`) as named `Prop`.
8. Transfer `SciLeanReborn/Interpolation/Transfer/*.lean` at `ℝ`: each `eval` = spec;
   spline moments solve the spline system (from `Tridiag.solve_spec`), hence `cubicSplineSpec`
   holds; `Barycentric.eval = (Lagrange.interpolate …).eval` off the nodes; `LawfulInterp1D`
   instances.
9. Tests `SciLeanRebornTests/Interpolation.lean` (reference `reference/interp.py`, SciPy
   `CubicSpline`, `BarycentricInterpolator`): natural spline of `sin` on 5 equispaced points of
   `[0, π]`: at `1.0` → `0.8407260352908077`, at `2.5` → `0.5984273341927101`; not-a-knot at `1.0`
   → `0.8391090935100901`; piecewise linear of `x²` on a uniform grid: max error `h²/4`
   (bound attained at midpoints); Hermite reproduces cubics exactly; Chebyshev barycentric
   interpolation of Runge `1/(1+25x²)` with 51 nodes: max error on 10001 points
   `4.621543636396108e-05` (± 1e-9); `integral` of each interpolant vs exact polynomial integrals;
   vector-valued (`Y = R^[3]`) linear and Hermite interpolation.

Exit criterion: builds and tests pass; theorems of items 7–8 proved (spline error as named
`Prop`); every interpolant has `Interp1D` and (at `ℝ`) `LawfulInterp1D` instances; `eval` on a
uniform grid allocates nothing for `Y = R` (checked in the C).

## Phase 6: Domains, maps and tensor-product grids

The vision's two layers (canonical domains + transport), design §5.3.

1. `SciLeanReborn/Domain/IntervalMap.lean`: `IntervalMap R` (`toFun`, `deriv`), `affine a b`
   (from `[-1, 1]` and from `[0, 1]`), `ofGrid xs` (integer coordinates `[0, n]` → the
   nonuniform grid, monotone piecewise linear), `halfInfinite a` (`t ↦ a + t/(1−t)`),
   `infinite` (`t ↦ t/(1−t²)`), `comp`, `inverse` for `affine`/`ofGrid` (by `Search`).
2. `SciLeanReborn/Domain/Spec/IntervalMap.lean`: `IntervalMap.Lawful` (strictly monotone,
   `HasDerivAt`), lawfulness of each map at `ℝ`, and change of variables:
   `∫ x in φ a..φ b, f x = ∫ t in a..b, f (φ t) * φ' t` for lawful `φ` (from
   `intervalIntegral.integral_comp_mul_deriv`), and the improper versions for `halfInfinite`
   and `infinite` (integrable `f`; `MeasureTheory.integral_comp_…` / `integral_Ioi_…` lemmas).
3. `SciLeanReborn/Interpolation/Grid.lean`: `GridLinear2 R` (bilinear) on `R^[n, m]` with an
   `IntervalMap` per axis and per-axis extrapolation (incl. periodic), `eval`, partial derivatives;
   `GridLinear3` (trilinear). The vision example: data on `(θ, φ)` with `φ` periodic.
4. Specs/transfer: bilinear = linear in `x` of linear in `y` (composition of 1D specs);
   interpolation of grid values; reproduction of affine functions; `eval` at `ℝ` = spec.
5. Tests `SciLeanRebornTests/Domain.lean`: affine and `ofGrid` maps round-trip with `inverse`;
   bilinear reproduces `x + 2y + 3` exactly at random points; periodic wrap at `φ = 2π`;
   `ofGrid` + uniform linear interpolation equals nonuniform `PiecewiseLinear` on the same grid.

Exit criterion: builds and tests pass; change-of-variables theorems and the grid interpolation
specs are proved.

## Phase 7: Quadrature rules

Design §5.4 (rules). Entry point `Quad.integrate` with the non-adaptive `FixedRule`.

1. `SciLeanReborn/Quadrature/Rule.lean`: `Rule R n`, `KronrodRule R n`, `Rule.apply`
   (`[ValueOps Y R]`, affine transport from `[-1, 1]`), `Rule.applyBatch` (one call
   `R^[n] → Tensor R (Fin n × J)` or `R^[n] → R^[n]`), `KronrodRule.applyWithError` (Kronrod value,
   `‖K − G‖` estimate).
2. `SciLeanReborn/Quadrature/Rules.lean`: `midpoint`, `trapezoid`, `simpson`, `gauss2`
   (nodes `±1/√3`), `gauss3` (`0, ±√(3/5)`, weights `8/9, 5/9`), built with `ROps.sqrt` at `init`.
3. `SciLeanReborn/Quadrature/GaussLegendre.lean`: `gaussLegendre n : Rule R n` by `SafeNewton`
   (Phase 3) on `Pₙ` evaluated with the three-term recurrence (value and derivative together),
   initial guesses `cos(π(i − 1/4)/(n + 1/2))` and brackets between consecutive guesses;
   symmetric (compute half), weights `2/((1 − x²) Pₙ'(x)²)`.
4. `SciLeanReborn/Quadrature/GaussKronrod.lean`: `gaussKronrod7 : KronrodRule R 7` (G7K15) from
   the QUADPACK `qk15` constants (as in SciPy `scipy.integrate._quad_vec._quadrature_gk15`), at 17
   significant digits via the Phase 1 literals; `FixedRule` composite algorithm (`m` equal
   segments, Gauss–Legendre or Kronrod), `Algorithm` instance, `Quad.integrate` /
   `IntegralProblem` / `QuadOptions` / `QuadSolution` (design §5.4) with `Domain.Icc` only.
5. `SciLeanReborn/Quadrature/Internal/Spec/Rule.lean`: `Rule.applySpec` over normed spaces,
   `Rule.ExactFor r d`, interpolatory weights `wᵢ = ∫ Lagrange.basis s v i`; theorems:
   interpolatory rules on `n` distinct nodes are exact for degree `≤ n − 1`; **Gauss theorem**:
   an interpolatory rule whose nodes are the roots of a degree-`n` polynomial `p` with
   `∫₋₁¹ p q = 0` for all `deg q < n` is exact for degree `≤ 2n − 1` (proved via polynomial
   division `f = q p + r`); `ExactFor` for midpoint (1), trapezoid (1), Simpson (3), `gauss2` (3),
   `gauss3` (5) proved directly; composite trapezoid error from Mathlib's
   `trapezoidal_error_le`; `LegendreOrthogonal n` and `GaussErrorBound n` as named `Prop`s.
6. `SciLeanReborn/Quadrature/Transfer/Rule.lean` at `ℝ`: `Rule.apply = Rule.applySpec`
   (structural); the fixed small rules at `ℝ` equal their spec rules (exact `√`), so they inherit
   `ExactFor`; `FixedRule` result = sum of `applySpec` over the segments.
7. Tests `SciLeanRebornTests/Quadrature.lean` (reference `reference/quad.py`): `gaussLegendre 5`
   nodes `±0.906179845938664, ±0.5384693101056831, 0` and weights `0.23692688505618928,
   0.4786286704993663, 0.5688888888888887` (NumPy `leggauss`) to `1e-15`; `gaussLegendre 20`:
   `∑ wᵢ = 2`, residuals `|P₂₀(xᵢ)| < 1e-13`, exact on `x^k`, `k ≤ 39` (to `1e-14`); G7K15
   weights sum to `2`, Gauss part exact on `x^k`, `k ≤ 13`, Kronrod part on `k ≤ 22`;
   `∫₀¹ eˣ = 1.718281828459045` by G7K15 on one segment (error estimate and true error `< 1e-14`);
   `∫₋₁¹ 1/(1+25x²) = 2·atan(5)/5 = 0.5493603067780064` by composite Gauss–Legendre (100 segments,
   `n = 5`) to `1e-14`; batched and scalar evaluation give identical results.

Exit criterion: builds and tests pass; theorems of items 5–6 proved (the named `Prop`s allowed
there); `gaussLegendre` uses the Phase 3 root finder (not a separate Newton loop).

## Phase 8: Adaptive quadrature

Design §5.4 (adaptive). `QuadGK` becomes the default algorithm of `Quad.integrate`.

1. `SciLeanReborn/Quadrature/Adaptive.lean`: `QuadGK` (order 7 = G7K15): segment store as an
   array-backed binary max-heap on the error estimate (`Array` of small structures), initial
   segments (the domain, or a user-given list of breakpoints), bisect the worst segment, update
   the totals, stop when `errEst ≤ tol.bound (norm value)` (`success`), `maxSegments`/`maxEvals`
   reached, or a segment becomes too small (`stalled`); vector-valued integrands
   (`Y = Tensor R J`, norm of the error vector); batched integrands.
2. Infinite domains: `.Ici a`, `.Iic b`, `.univ` through `IntervalMap.halfInfinite`/`infinite`
   (Phase 6), integrand multiplied by the map's derivative, endpoints never evaluated (Kronrod
   nodes are interior).
3. `Quad.integrateInterp [Interp1D T R Y]` (exact `integral`, no quadrature) and
   `Quad.integrateFn`, so callers can choose; documentation says when each applies.
4. `SciLeanReborn/Quadrature/Internal/Spec/Adaptive.lean`: `Partition a b segs` (sorted, adjacent,
   covering); `adaptiveSpec` result = `∑` of `applySpec` over a partition; theorems:
   `integral_eq_sum_of_partition` (additivity of the interval integral),
   `integral_sub_le_of_reliable` (if `|∫_seg f − K_seg| ≤ est_seg` on every segment then
   `|∫ₐᵇ f − value| ≤ ∑ est = errEst`), transport of `.Ici`/`.univ` integrals (Phase 6).
5. `SciLeanReborn/Quadrature/Transfer/Adaptive.lean` at `ℝ`: every state of `QuadGK` stores a
   partition of the domain and `value = ∑ K_seg`, `errEst = ∑ est_seg` (invariant via
   `run_invariant`; heap operations preserve the multiset of segments).
6. Tests (reference `reference/quad.py`, SciPy `quad`): `∫₀¹ √x = 2/3`, `∫₀¹ log x = −1` (endpoint
   singularities; SciPy `quad` uses 231 evaluations at `1e-12`: record ours), `∫₀^∞ e^{−x²} =
   0.8862269254527579` (`√π/2`), `∫_{−∞}^{∞} 1/(1+x²) = π`, `∫₀^{10} sin(x²)` vs SciPy, a
   vector integrand `(1, x, x²)` on `[0, 1]` → `(1, 1/2, 1/3)`, `∫` of an `Interp1D` both ways;
   `maxSegments` → `.maxIters`-style failure code documented; errors below `tol` in all success
   cases.
7. Benchmark: 10⁴ integrals `∫₀¹ cos(kx) dx` with `rtol = 1e-10`, time per integral and
   evaluations per integral vs SciPy `quad` (script); the inner loop allocates only the integrand
   results (checked in the C).

Exit criterion: builds and tests pass; theorems of items 4–5 proved; benchmark recorded in
Findings.

## Phase 9: ODEs: tableaux, fixed-step explicit methods, convergence theory

Design §5.5 (explicit, fixed step). Entry point `ODE.solve`.

1. `SciLeanReborn/ODE/Problem.lean`: `ODEProblem R I`, `JacODEProblem`, `ODEOptions R`,
   `ODESolution R I` (design §5.5); `ODE.solve`, `ODE.solveM`; `ODESolution.final`.
2. `SciLeanReborn/ODE/Tableau.lean`: `Tableau s` over `ℚ` (design §5.5),
   `Tableau.toR : Tableau s → TableauR R s` (coefficients as `R^[s, s]`, `R^[s]`, built once);
   `euler`, `heun`, `midpoint`, `rk4`, `bs3` (with `bHat`), `dp5` (with `bHat` and the dense-output
   coefficients). `Tableau.HasOrder tab p` (order conditions up to `p = 5` as rational
   identities) with `example`s proving `HasOrder` for each by `decide`/`norm_num` (no
   `native_decide`).
3. `SciLeanReborn/ODE/ExplicitRK.lean`: `rkStep (tab : TableauR R s) (f) (t h : R) (x : Tensor R I)
   (K : Tensor R (Fin s × I)) : Tensor R I × Tensor R (Fin s × I)` (stage buffer reused: stage
   `i` = `f (t + cᵢh) (x + h • (aᵢ *ᵥ K))`, written into row `i`; result `x + h • (b *ᵥ K)`);
   fixed-step algorithms `Euler`, `Heun`, `RK4`, `ExplicitRK tab` as `Iteration`s (`dt` from
   options or `(t1 − t0)/nSteps`; last step hits `t1` exactly), `Algorithm` instances.
4. `SciLeanReborn/ODE/Internal/Spec/OneStep.lean` (over a normed space `E`): `IsODESolution`;
   `rkStageSpec`, `rkStepSpec`; one-step method convergence: `globalError_le` — if the increment
   `Φ` is Lipschitz in `x` with constant `L` (uniformly for `h ≤ h₀`) and the local error
   `‖x(t+h) − (x(t) + hΦ(t, x(t), h))‖ ≤ C h^{p+1}`, then on any mesh with steps `≤ h` in
   `[t₀, t₁]`, `‖xₙ − x(tₙ)‖ ≤ C hᵖ (e^{L(t₁−t₀)} − 1)/L` (proved from Mathlib's
   `discrete_gronwall`); local error `O(h²)` for Euler and `O(h³)` for Heun from Taylor
   (proved, `f ∈ C¹`/`C²` with bounds); `rkStepSpec` Lipschitz for Lipschitz `f` (proved);
   `RKLocalError tab p` as named `Prop` for general tableaux.
5. `SciLeanReborn/ODE/Transfer/ExplicitRK.lean` at `ℝ`: `rkStep_eq_rkStepSpec` (structural, with
   `E := Tensor ℝ I`; `lincomb` lemma), fixed-step solution states are `rkStepSpec` iterates
   (driver theorem), so `globalError_le` applies to `ODE.solve` results.
6. Tests `SciLeanRebornTests/ODE.lean` (reference `reference/ode.py`, SciPy `solve_ivp` DOP853 at
   `rtol = atol = 1e-13`): `x' = −x` vs `e^{−t}`; observed orders on `x' = −x` and the harmonic
   oscillator (error ratio when halving `h` within 10% of `2ᵖ`, `p = 1, 2, 2, 4`); Lotka–Volterra
   `x' = 1.5x − xy, y' = −3y + xy`, `(1, 1)`, `t = 10` → `(1.0263447675750297, 0.9096910781362731)`
   with `RK4`, `h = 1e-3` to `1e-8`; ensembles: 100 harmonic oscillators as one
   `Tensor R (Fin 100 × Fin 2)` state equal to 100 separate solves.
7. Benchmark: Lorenz (`n = 3`) and the 1D heat equation (`n = 1000`, method of lines) with `RK4`
   at fixed steps: time per step; allocations per step (C) = the RHS output only; compare with a
   hand-written `Float` loop for Lorenz (floor) and SciPy (`reference/ode_bench.py`).

Exit criterion: builds and tests pass; `HasOrder` proved for all six tableaux; theorems of items
4–5 proved (general local error as named `Prop`); benchmark recorded; decision Q6 (in-place RHS)
recorded in Findings from the measurements.

## Phase 10: Adaptive explicit ODE solvers, dense output, events

Design §5.5 (adaptive). `DP5` becomes the default explicit method.

1. `SciLeanReborn/ODE/StepControl.lean`: error norm `wrmsNorm opts.tol` (Phase 2), PI controller
   (`β₁ = 0.7/p`, `β₂ = 0.4/p` Hairer–Wanner IV.2), `safety`, `facMin`, `facMax`, `dtMax`,
   initial step selection (Hairer–Nørsett–Wanner II.4 algorithm), step rejection.
2. `SciLeanReborn/ODE/Adaptive.lean`: `BS3`, `DP5` (FSAL) as `Iteration`s whose state holds `t`,
   `x`, `f(t, x)`, `h`, previous error, stage buffer, the growing `ODESolution` and `Stats`;
   `stepTooSmall` when `h < dtMin` (or below `eps·|t|`); `nonFinite` via the GAP(N5) check;
   `saveAt` times filled from dense output.
3. `SciLeanReborn/ODE/DenseOutput.lean`: cubic Hermite dense output from `(tᵢ, xᵢ, fᵢ)`
   (Phase 5 `CubicHermite`), DP5's 4th-order continuous extension from stored stages;
   `instance : Interp1D (ODESolution R I) R (Tensor R I)` (`eval`, `deriv`, `integral`).
4. `SciLeanReborn/ODE/Events.lean`: `ContinuousEvent R I` (`g : R → Tensor R I → R`,
   `terminal : Bool`, direction); after each accepted step, sign change of `g` → locate the time by
   `Roots.findZero` with `Brent` on `t ↦ g t (dense t)`; terminal events end the solve
   (`success`), others are recorded in `ODESolution.events`.
5. Specs/transfer: every accepted step of the result is an `rkStepSpec` step on the actual mesh
   (`ODE.solve_accepted_steps` at `ℝ`, invariant + transfer), hence `globalError_le` with the
   maximal step; dense output interpolates the accepted states and derivatives (Hermite, from
   Phase 5); event times are roots of `g` along the dense output within the root tolerance (from
   Phase 3).
6. Tests (reference `reference/ode.py`): Lorenz `σ = 10, ρ = 28, β = 8/3`, `(1, 1, 1)`, `t = 1` →
   `(−9.378570010925372, −8.357033788427001, 29.362325337363743)` with `tol = ⟨1e-12, 1e-10⟩` to
   `1e-7`; Van der Pol `μ = 1`, `(2, 0)`, `t = 2` → `(0.3233166670461573, −1.8329745679858198)`;
   work–precision: RHS evaluations of `DP5` vs SciPy `RK45` at `rtol ∈ {1e-4, 1e-6, 1e-8}` within
   1.5×; dense output of `x' = −x` at 1000 interior points within `10·tol`; event: harmonic
   oscillator `x(0) = 1, v(0) = 0`, first `x = 0` at `π/2` to `1e-10`; `stepTooSmall` on
   `x' = x²`, `x(0) = 1`, beyond the blow-up at `t = 1`.

Exit criterion: builds and tests pass; the theorems of item 5 are proved; `ODESolution` is an
`Interp1D`; the work–precision comparison is recorded in Findings.

## Phase 11: Implicit and stiff ODE solvers

Design §5.5 (implicit). Uses Phase 4 (`SimplifiedNewton`) and Phase 2 (LU).

1. `SciLeanReborn/ODE/Implicit.lean`: `BackwardEuler NL`, `Trapezoid NL`, `ImplicitMidpoint NL`
   (fixed or adaptive with step-doubling / embedded estimates where cheap), `SDIRK2 NL`
   (L-stable, `γ = 1 − 1/√2`, embedded first-order estimate); Jacobian from `JacODEProblem.jac`
   or finite differences (`JacFn.ofForwardDiff`); one LU of `I − hγJ` per step, reused by all
   stages and all Newton iterations; Jacobian reused across steps while Newton converges fast
   (Hairer's strategy simplified: recompute after a rejected step or slow convergence); Newton
   failure → reject the step and halve `h`.
2. `SciLeanReborn/ODE/Internal/Spec/Implicit.lean`: `backwardEulerStepSpec` (fixed point of
   `y ↦ x + h • f (t+h) y` for `h·L < 1`, via `ContractingWith.fixedPoint`), likewise the
   trapezoid/midpoint/SDIRK stage specs; `implicit_step_near_spec`: a `y` with stage residual
   `≤ r` is within `r/(1 − hL)` of the spec step (proved); stability functions of the four
   methods as rational functions, `SDIRK2` L-stable (`|R(z)| ≤ 1` on the closed left half-plane
   and `R(z) → 0` as `z → −∞`, proved), backward Euler L-stable, trapezoid A-stable (proved).
3. Transfer at `ℝ`: each accepted implicit step satisfies its stage equation up to the Newton
   residual reported in the state (invariant), hence `implicit_step_near_spec` applies; with
   `JacODEProblem` lawful (`∂ₓf`), the Newton matrix is `I − hγ ∂ₓf`.
4. Tests (reference `reference/ode.py`, SciPy `Radau` at `rtol = 1e-12`): Robertson
   (`k₁ = 0.04, k₂ = 3e7, k₃ = 1e4`), `t = 40` → `(0.7158270687199069, 9.185534764578327e-06,
   0.2841637457453279)` with `SDIRK2`, `tol = ⟨1e-10, 1e-6⟩`, relative error `< 1e-4` per component;
   Van der Pol `μ = 1000`, `(2, 0)`, `t = 3000` → `(−1.5106069367439385, 1.17838e-3)` to `1e-3`
   (and the solve finishes in fewer than 10⁴ steps); `x' = −1000(x − cos t)` vs its closed-form
   solution; explicit `DP5` on Robertson needs ≫ more steps (assert ratio > 50); `Stats` report
   Jacobians, factorizations, Newton iterations.

Exit criterion: builds and tests pass; theorems of items 2–3 proved; stiff tests within the
stated tolerances and step counts.

## Phase 12: Line searches and univariate optimization

Design §5.6 (line searches, univariate). Ports the ideas of SciLean's `Optimjl/LinerSearches`.

1. `SciLeanReborn/Optimization/LineSearch.lean`: class `LineSearch LS R`, `LineSearchResult R`;
   `BackTracking` (Armijo with quadratic first then cubic interpolation, safeguards `ρLo/ρHi`,
   as LineSearches.jl `BackTracking`, port of SciLean `BackTracking.lean` without `panic!`),
   `StrongWolfe` (Nocedal–Wright Algorithms 3.5/3.6: bracketing phase and `zoom` with
   `cubicHermiteMin` from Phase 5, bisection safeguard), initial step policies `InitialStatic`,
   `InitialPrevious`.
2. `SciLeanReborn/Optimization/Univariate.lean`: `GoldenSection`, `BrentMin` (Brent 1973 ch. 5:
   golden section + parabolic interpolation, sharing the bracket state and tolerance tests with
   `Roots.Brent`), `Optim.minimize1D (f : R → R) (a b : R) (alg) (opts)`.
3. `SciLeanReborn/Optimization/Internal/Spec/LineSearch.lean`: `Armijo φ c₁ α`, `StrongWolfeCond φ c₁ c₂ α`;
   theorems: `BackTracking` result with `ok = true` satisfies `Armijo` and `StrongWolfe` with
   `ok = true` satisfies `StrongWolfeCond` (at `ℝ`, from the acceptance tests); existence of
   strong-Wolfe steps for `C¹` `φ` bounded below with `φ'(0) < 0` and `0 < c₁ < c₂ < 1` (proved;
   Nocedal–Wright Lemma 3.1); `cubicHermiteMin` returns a minimizer of the Hermite cubic on the
   interval (proved). `BrentMin`: the bracket invariant (`f x ≤ f a, f b`) (proved).
4. Tests `SciLeanRebornTests/LineSearch.lean`: `φ(α) = (α − 2)²` from `α₀ = 1`; the Moré–Thuente
   (1994) test functions 1–3 (`φ(α) = −α/(α² + β)` with `β = 2`; `φ(α) = (α + β)⁵ − 2(α + β)⁴`
   with `β = 0.004`; the wiggly function with `β = 0.01, l = 39`) with `c₁ = 1e-3`, `c₂ = 0.1`:
   result satisfies strong Wolfe, evaluation counts recorded vs the paper's tables;
   `minimize1D (x⁴ − 3x³ + 2) 0 4` → `9/4` (closed form), `BrentMin` on `cos` on `[3, 4]` → `π`
   to `1e-8` (√eps accuracy).

Exit criterion: builds and tests pass; theorems of item 3 proved.

## Phase 13: Multivariate optimization

Design §5.6. Entry point `Optim.minimize`; default `LBFGS StrongWolfe`.

1. `SciLeanReborn/Optimization/Problem.lean`: `OptimProblem R I`, `OptimOptions R`,
   `OptimSolution R I` (design §5.6); convergence assessment shared by all methods
   (`x/f/g` flags, `successiveFTol`, `allowFIncrease`, as Optim.jl `assess_convergence`);
   `Optim.minimize`, `Optim.minimizeM`; state summaries for traces.
2. `SciLeanReborn/Optimization/GradientDescent.lean`, `BFGS.lean` (dense inverse Hessian
   `R^[n, n]`, update skipped when `yᵀs ≤ eps`), `LBFGS.lean` (ring buffers `S, Y : R^[m, n]`,
   two-loop recursion with initial scaling `γ = sᵀy/yᵀy`, reset on failure), `Newton.lean`
   (`HessObjective`, LU, fallback to gradient step when not a descent direction),
   `NelderMead.lean` (Gao–Han adaptive parameters, `Objective` only), each an `Iteration` +
   `Algorithm` instance parameterized by its line search.
3. `SciLeanReborn/Optimization/Internal/Spec/*.lean`: `IsMinOn`/stationarity targets; `gdStepSpec`,
   `bfgsUpdateSpec` (inverse-Hessian form), `lbfgsTwoLoopSpec`; theorems: descent lemma for
   `L`-smooth `f`; gradient descent with Armijo backtracking on `L`-smooth, bounded-below `f`:
   `∑ ‖∇f xₖ‖² < ∞` and `liminf ‖∇f xₖ‖ = 0` (proved); `bfgsUpdateSpec` preserves
   `Matrix.PosDef` when `yᵀs > 0` (proved); strong Wolfe ⇒ `yᵀs > 0` (proved); the two-loop
   recursion equals the recursive `Hₖ g` (proved, or named `Prop` `LBFGSTwoLoopCorrect` if it is
   too long, with a test against the dense BFGS at `m ≥ k`); Newton step `= −(∇²f)⁻¹∇f` (via LU).
4. Transfer at `ℝ`: each method's step = its spec step (structural + coordinate transfer,
   `DiffObjective.Lawful`), so the results are iterates of the specs (driver theorem).
5. Tests `SciLeanRebornTests/Optimization.lean` (reference: closed forms; Optim.jl
   `UnconstrainedProblems` starting points): Rosenbrock from `(−1.2, 1)` → `(1, 1)` (all
   gradient methods, `gtol = 1e-8`; record iterations and evaluations, compare with Optim.jl's
   documented L-BFGS run of ~30–40 iterations); Beale from `(1, 1)` → `(3, 0.5)`; Himmelblau from
   `(0, 0)` → `(3, 2)`; a strictly convex quadratic, `n = 100`, against `LU.solve` of its Hessian;
   `NelderMead` on Rosenbrock to `1e-6`; L-BFGS with `m ≥ iterations` equals BFGS iterates to
   `1e-10`; a callback trace of `f` values is nonincreasing for Armijo methods.
6. Benchmark: extended Rosenbrock `n = 1000` and `n = 10⁵` with L-BFGS: time per iteration and
   allocation per iteration (C): the two-loop recursion allocates no per-element boxes; compare
   with SciPy `L-BFGS-B` (`reference/optim_bench.py`).

Exit criterion: builds and tests pass; theorems of items 3–4 proved (L-BFGS two-loop possibly as
named `Prop` with its test); benchmark recorded.

## Phase 14: Sensitivities and derivative rules for AD

Design §7. Prepares NumLeanAD without depending on it.

1. `SciLeanReborn/ODE/Sensitivity.lean`: `ParamODEProblem R I P` (design §5.5) and
   `ParamODEProblem.forwardSensitivity (p) (θ : Tensor R P) : ODEProblem R (Fin (nP + 1) × I)`
   (row 0 = state, rows `1…nP` = `∂x/∂θⱼ`), RHS `S' = ∂ₓf · S + ∂_θf` with one GEMM;
   `ODESolution.sensitivities` accessor; works with every method (explicit and implicit; the
   augmented Jacobian is block lower triangular, documented).
2. `SciLeanReborn/ODE/Internal/Spec/Sensitivity.lean`: the sensitivity equation spec; theorem: the
   augmented RHS at `ℝ` equals the spec RHS (transfer); `SensitivityEquation` (if the solution
   family is differentiable in `θ`, its derivative solves the sensitivity ODE) proved if Mathlib's
   ODE uniqueness + differentiability under the integral suffice, otherwise named `Prop`.
3. `SciLeanReborn/Core/Spec/SolutionDerivatives.lean`: derivative rules of solution maps, as
   theorems where Mathlib has the tool, named `Prop`s otherwise: implicit differentiation of a
   root (`HasStrictFDerivAt.implicitFunction`), derivative of a parameter integral
   (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`), envelope theorem for minima.
4. `SciLeanReborn/Core/Oracle.lean` docs + `SciLeanReborn/Core/Spec/Oracle.lean`: the bridge
   statements NumLeanAD will use, stated against Mathlib only (e.g. `HasFDerivAt` of the
   value-gradient pair ⇒ `DiffObjective.Lawful`), so NumLeanAD's relations need one lemma each.
5. Tests `SciLeanRebornTests/Sensitivity.lean`: `x' = −θx`, `x(0) = 1`: `∂x/∂θ = −t e^{−θt}`
   (closed form) to `1e-8`; Lotka–Volterra sensitivities w.r.t. `(α, β, γ, δ)` against central
   finite differences of the solution (`h = 1e-6`, relative `1e-6`); a root `x(θ)` of
   `x³ − θ = 0`: implicit derivative `1/(3x²)` matches finite differences.

Exit criterion: builds and tests pass; theorems of items 2–4 proved or stated as named `Prop`s as
allowed there.

## Phase 15: End-to-end example: fitting ODE parameters

Combines ODE solving, dense output, interpolation, quadrature, sensitivities and optimization
(design §6), as a user would write it.

1. `SciLeanReborn/Examples/ParameterFit.lean`: Lotka–Volterra with `θ = (α, β, γ, δ)`, true
   `θ* = (1.5, 1, 3, 1)`, `x(0) = (1, 1)`, `t ∈ [0, 10]`. Data: the solution at `θ*` sampled at 21
   equispaced times (deterministic, optionally perturbed by a fixed pseudo-random noise of size
   `1e-3`), represented by a `CubicSpline` per component (`d(t)`). Loss
   `L(θ) = ∫₀¹⁰ ‖x(t; θ) − d(t)‖² dt` by `QuadGK` over the dense output of `ODE.solve` with
   `DP5`; gradient `∇L(θ) = ∫₀¹⁰ 2 Sᵀ(x − d) dt` with the forward sensitivities (Phase 14) as a
   vector-valued integrand (`Y = R^[4]`); `DiffObjective` from these; minimize with
   `LBFGS StrongWolfe` from `θ₀ = (1.2, 0.8, 2.5, 0.8)`; a tracing callback records `(iter, L, ‖∇L‖)`.
2. A stiff variant (Robertson rate constants fitted in log-space with `SDIRK2`) as a second,
   smaller example, if time allows; otherwise listed as a follow-up in Findings.
3. Spec: `ParameterFitProblem` stating the meaning (`θ*` minimizes `L` over `θ`, with `L`
   defined from the exact ODE solution and the exact integral), and theorems that connect the
   pieces where they exist: the gradient oracle is the gradient of the *spec* loss when the
   sensitivity equation holds (from Phase 14, conditional), the computed loss is the quadrature of
   the dense output (driver + transfer theorems). Any remaining gap between "computed" and
   "exact" is stated explicitly in the module docstring (discretization errors, estimate
   reliability), not hidden.
4. Tests `SciLeanRebornTests/ParameterFit.lean`: noise-free data: recovered `θ` within `1e-4` of
   `θ*`; noisy data: within `1e-2` and equal (to `1e-6`) to the SciPy reference fit
   (`reference/param_fit.py`: `solve_ivp` DOP853 + `scipy.integrate.quad_vec` + `L-BFGS-B` with the
   same loss); the gradient oracle vs central finite differences of `L` (relative `1e-5`).
5. Benchmark: total time and evaluation counts (RHS, sensitivities, integrand, objective) vs the
   SciPy script; recorded in Findings, with the profile (which phase dominates).
6. README: a short "Example" section pointing to the module.

Exit criterion: builds and tests pass; the example recovers the parameters as stated; the spec
module states the meaning and the proved connections; benchmark recorded.

## Findings

(Gaps, measurements and decisions found while executing the plan; move gap entries to
`ai/notes/design.md` §12 at the end of a phase.)
