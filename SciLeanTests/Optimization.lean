/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SciLean
import SciLeanExamples.Usage
import SciLeanTests.Check

/-!
# Optimization tests

Entry points to test: `Optim.minimize`, `Optim.minimizeNewton`, `Optim.nelderMead`,
`Optim.minimize1D`, `Optim.goldenSection`.
References: SciPy `minimize` (`BFGS`, `L-BFGS-B`, `Nelder-Mead`, `Newton-CG`), `minimize_scalar`.

## Golden section

SciPy 1.16.2, NumPy 2.3.3 (`reference/plan_values.py`). The stopping test is
`b - a ≤ xtol + rtol * |x|` with `x` an interior point of the bracket and the minimizer inside the
bracket, so the result is within the final bracket width of the minimizer: `≤ 2e-8` for the
defaults `xtol = rtol = 1e-8` on these problems (the threshold is `1e-8 (1 + |x|) ≤ 2e-8`).
Comparing values of a smooth function cannot resolve `x` better than about `√ε ≈ 1.5e-8` (the
values differ by `f'' δ² / 2`, below `ε |f|` for `δ` below that), so near the minimum the bracket
may drop the minimizer by that much: the
tolerance of the smooth test is `1e-7`. For a kink (`|x - 0.3|`) the values differ linearly and
the tolerance is the bracket width, `2e-8`.

* `(x - 1)² + sin x` on `[0, 3]` (the function of `Examples.oneDim`): the minimizer is the root of
  `2 (x - 1) + cos x`, `0.5824379427697453` (SciPy `brentq`, `xtol = 1e-15`), the value
  `0.7244196258725679`.
* `|x - 0.3|` on `[0, 1]`: the minimizer is `0.3`.
* `x` on `[0, 1]`: monotone, the minimizer is the endpoint `0` (the bracket shrinks toward it).

SciPy `minimize_scalar(method='golden', tol=1e-8)`, started from the bracketing pair `(0, 3)` and
`(0, 1)` (it searches downhill from the pair, so the counts include that search; it fails on a
monotone function): recorded, not asserted.

* `(x - 1)² + sin x`: `x = 0.5824379531280883`, 43 iterations, 48 evaluations (ours: see the
  printed counts; the bracket `[0, 3]` has width `3` and shrinks by `1/φ ≈ 0.618` per iteration).
* `|x - 0.3|`: `x = 0.3000000007908762`, 42 iterations, 47 evaluations.

## Phase 6 record

`iterateRecordTests` is the reference for 'same iterates as before within rounding' (generalization
plan, Phase 6). It asserts the outputs of the implementation before Phase 6 for every first-order
and Newton run of this module (the gradient-descent runs of `descentTests`, the BFGS, L-BFGS and
Newton runs of the following tests, and the runs of `Examples.rosenbrockGD`, `rosenbrockMin` and
`rosenbrockFD`; the Rosenbrock runs use the local `SciLeanTests.Optim.rosen`, not
`Examples.rosenbrock`) at `Float^[n]`: `status`, `iterations` and `evals` exactly, every component of
`x` and `f` within relative `1e-12`. The literals are the full-precision values the unchanged code
produced. Every Phase 6 step keeps these asserts; a step whose rounding changes a literal updates it
and says why.

## Brent's bounded minimizer

SciPy 1.16.2 `minimize_scalar(method='bounded', options={'xatol': 1e-8})`
(`reference/plan_values.py`);
the iterations and evaluations are recorded, not asserted (the stopping tests differ: SciPy's
tolerance is `√ε |x| + xatol / 3`, ours `xtol + rtol |x|`).

* `(x - 1)² + sin x` on `[0, 3]` (`Examples.oneDim`): `x = 0.5824379433557981`, 11 iterations, 11
  evaluations; the reference minimizer is `0.5824379427697453` (SciPy `brentq`).
* `|x - 0.3|` on `[0, 1]`: `x = 0.29999999506774133`, 21 iterations, 21 evaluations.
* `x` on `[0, 1]` (minimizer at the endpoint `0`): `x = 3.737685985848599e-09`, 40 iterations, 40
  evaluations.

The width test is the contract: a converged result is within the final bracket width
`xtol + rtol |x|` of the minimizer, plus the `√ε` slack of comparing values (the golden-section
discussion above): the tolerance of the smooth tests is `1e-7`; for the kink and the endpoint it is
the bracket width, `2e-8`.

## Gradient descent

`Optim.minimize` with `.gradientDescent ls` on the convex quadratic `quad2` (minimizer `(1, 0.5)`,
Hessian `diag(1, 4)`) from `(-3, 4)`: with `‖g‖ ≤ 1e-8` the minimizer is found to `1e-7` for `fixed
0.2`, `backtracking` and `strongWolfe`. `.fixed α` with all tests off is the hand-written loop
`x ↦ x - α • g` bitwise after `maxIter` steps. Every status is reached: the g-test, the f-test
(`fixed 0.2`, as `backtracking` takes `α = 1/2` steps that flip `x₁` between two points of equal `f`
and stops early), the x-test, `.maxIter`, and `.lineSearchFailed` (`-x` with strong Wolfe fails
after 17 trials: 18 evaluations). `result.f` equals `f` at the returned point.
`Examples.rosenbrockGD`
(backtracking, `gtol = 1e-6`, `maxIter = 10000`) is recorded, not asserted: it reaches the iteration
limit.

## BFGS

`Optim.minimizeBFGS f x0 ls`. SciPy 1.16.2 `minimize(rosen, [-1.2, 1], jac=rosen_der,
method='BFGS')` (`reference/plan_values.py`; its `gtol` is the max-norm of the gradient) converges
to `(0.9999999710014011, 0.9999999461190965)` at `gtol = 1e-5` (32 iterations, 39 function and 39
gradient evaluations) and to `(0.999999999999463, 0.9999999999988877)` at `gtol = 1e-8` (34, 41,
41). Ours stops on the Euclidean norm `‖g‖ ≤ gtol` and counts one oracle call per trial (function
and gradient together); for the runs that converge, the distance to `(1, 1)` is asserted to be
below `1e-4` with `gtol = 1e-6`: the Hessian of Rosenbrock at `(1, 1)` has smallest eigenvalue
`≈ 0.4`, so `‖x - x*‖ ≲ gtol / 0.4`, with a wide margin for the quadratic remainder. The iterations
and evaluations of every line search are recorded, not asserted. On the strictly convex
quadratic `f x = ½ Σ (i+1) xᵢ² + ¼ (Σ x)² - b · x` (`n = 5`, `b = (1, ..., 5)`) with the
near-exact line search `.strongWolfe (c₂ := 1e-6)`, BFGS converges in at most `n + 1` iterations
(asserted: the theory is `n` steps for exact line searches); with the default `c₂ = 0.9` the count
is recorded (SciPy BFGS needs 11 iterations and 15 evaluations at `gtol = 1e-8`).

## L-BFGS

`Optim.minimize` with `.lbfgs memory ls` (`Examples.rosenbrockMin` is the default). SciPy 1.16.2
`minimize(method='L-BFGS-B')` without bounds, `maxcor = 10` (`reference/plan_values.py`; `gtol` is
the max-norm of the projected gradient, `ftol = 0`): Rosenbrock from `(-1.2, 1)` reaches
`(1.0000000040039272, 1.0000000081090235)` at `gtol = 1e-5` (37 iterations, 45 function and 45
gradient evaluations) and `(0.9999999999864378, 0.9999999999717799)` at `gtol = 1e-8` (38, 46, 46);
the 5-dimensional quadratic of the BFGS section takes 13 iterations and 31 evaluations at
`gtol = 1e-8`. Ours counts one oracle call per trial. For converged runs the distance to `(1, 1)` is
asserted below `1e-4` at `gtol = 1e-6` (as for BFGS); iterations and evaluations are recorded.
`memory = 0` is steepest descent: the result equals `gradientDescent` with the same line search,
bitwise (asserted). On the quadratic with `memory ≥ n` and the near-exact line search
`.strongWolfe (c₂ := 1e-6)`, L-BFGS reproduces the conjugate-gradient iterates and is asserted to
converge in at most `n + 1` iterations.

## Newton

`Optim.minimizeNewton` with the exact Hessian. SciPy 1.16.2 `minimize(method='Newton-CG', jac,
hess)`
on Rosenbrock from `(-1.2, 1)` (`reference/plan_values.py`; it solves the Newton systems by
conjugate gradients with a line search) reaches `(0.9999826029055044, 0.9999651365136034)` at its
default `xtol = 1e-5` (83 iterations, 105 function and gradient and 83 Hessian evaluations) and
`(0.9999999996374518, 0.9999999992734544)` at `xtol = 1e-8` (85, 107, 107, 85). Ours solves by LU
and counts one `fgh` call per trial; iterations and evaluations are recorded; the distance to
`(1, 1)` of a converged run is asserted below `1e-6` at `gtol = 1e-8` (Hessian eigenvalue `≥ 0.4`
there). A strictly convex quadratic is minimized by one `.fixed 1` step (the Newton step), to
rounding. On the saddle `x₀² - x₁²` from `(0.5, 1)` the Newton step `-H⁻¹g = (-0.5, -1)` reaches the
saddle `(0, 0)` with `.fixed 1` (no fallback), whereas `backtracking` sees `⟪g, d⟫ = 1.5 ≥ 0` and
takes `-g`, so `f` decreases. A singular Hessian (`f x = x₀²`, `H = diag(2, 0)`) gives `.singular`.

## Nelder–Mead

`Optim.nelderMead` with the default tolerances `xtol = ftol = 1e-4` and initial simplex
`x0, x0 + 0.1 eₖ`. SciPy 1.16.2 `minimize(method='Nelder-Mead')` with the same initial simplex,
`xatol = fatol = 1e-4` (`reference/plan_values.py`) gives, for Rosenbrock from `(-1.2, 1)`,
`(0.9999862124414387, 0.9999731337415796)` in 97 iterations and 176 evaluations; for
`|x₀ - 1| + 2 |x₁ + 0.5|` from `(0, 0)`, `(1.0000233128912954, -0.4999553057377524)` in 35
iterations and 68 evaluations; for `(x - 2)² + 1` from `0`, `2.0000000000000004` in 18 iterations
and
36 evaluations. Its stopping test is the same two-part test, but the counts depend on tie-breaking
in
the sort and are recorded, not asserted. The stopping test bounds neither the distance to the
minimizer in general nor the value, so the tolerances of the tests are the observed accuracy with a
margin: `1e-3` for the point, which for the L1 function also follows from `f x ≤ 1e-3` (`‖x - x*‖∞ ≤
‖x - x*‖₁ ≤ f x`). With zero tolerances the iteration limit is reached.

## Line searches

`Impl.Optim.lsBacktracking`, `lsStrongWolfe`, `lsFixed` called directly on `φ α = f (x + α d)`,
with the oracle `x ↦ (f x, ∇f x)`. All tolerances are exact arithmetic up to rounding (`1e-12`).

* `f x = (x - 3)²` from `x = 0` along `-∇f = 6`: `φ α = (6 α - 3)²`, `φ0 = 9`, `dφ0 = -36`. At
  `α = 1` the Armijo test fails (`9 > 9 - 36e-4`). Backtracking tries `1, 0.5` and accepts `0.5`
  (2 calls). Strong Wolfe brackets at `α = 1` (Armijo fails) and zooms on `(0, 1)`: the cubic
  through the ends is exact for a quadratic and its minimizer is `0.5`, where `φ' = 0` (2 calls).
* Rosenbrock from `(-1.2, 1)` along `-∇f = (215.6, 88)`: `φ0 = 24.2`, `dφ0 = -54227.36`; the
  accepted step satisfies Armijo and (strong Wolfe) the curvature condition, and the number of
  calls is within the limits (`≤ 1000`, `≤ 60`); the step is recorded. SciPy 1.16.2
  `optimize.line_search` (MINPACK-2) with the same `c₁ = 1e-4`, `c₂ = 0.9` gives
  `α = 0.00093831027587526` after 11 function evaluations; the zoom interpolation differs, so it is
  recorded here, not asserted.
* An ascent direction gives `ok = false` with 0 calls, for both Armijo searches.
* `f x = -x` along `d = 1` is unbounded below: strong Wolfe doubles `1, 2, …, 65536` (17 trials, the
  curvature condition `|φ'| = 1 ≤ 0.9` never holds) and fails.
-/

open NumLean SciLean SciLeanTests

/-! ## Axiom audit

The proved base theorems of the area depend only on the three standard axioms (no `sorryAx`). -/

/--
info: 'SciLean.Optim.goldenSection_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.goldenSection_error_le

/--
info: 'SciLean.Optim.minimize1D_converged' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.minimize1D_converged

/--
info: 'SciLean.Optim.minimize_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.minimize_f

/--
info: 'SciLean.Optim.minimize_converged' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.minimize_converged

/--
info: 'SciLean.Optim.minimize_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.minimize_antitone

/--
info: 'SciLean.Optim.minimizeBFGS_converged' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.minimizeBFGS_converged

/--
info: 'SciLean.Optim.minimizeBFGS_f' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.minimizeBFGS_f

/--
info: 'SciLean.Optim.minimizeBFGS_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.minimizeBFGS_antitone

/--
info: 'SciLean.Optim.minimize_gradientDescent_fixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.minimize_gradientDescent_fixed_eq

/--
info: 'SciLean.Optim.minimizeNewton_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.minimizeNewton_step

/--
info: 'SciLean.Optim.gdStep_rate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.Optim.gdStep_rate

/-- Golden-section tests against closed forms and SciPy references; throws on failure. -/
def SciLeanTests.Optim.goldenTests : IO Unit := do
  -- `(x - 1)² + sin x` on `[0, 3]`
  let g := fun x : Float => (x - 1) ^ 2 + Float.sin x
  let r := Optim.goldenSection g 0 3
  expectNear "golden oneDim x (SciPy brentq)" r.x 0.5824379427697453 1e-7
  expectNear "golden oneDim f" r.f 0.7244196258725679 1e-12
  expectNear "golden oneDim f = g x" r.f (g r.x) 0
  expect "golden oneDim status" (r.status == .converged)
  expect "golden oneDim evals" (r.evals == r.iterations + 2)
  IO.println s!"golden oneDim: x {r.x}, {r.iterations} iterations, {r.evals} evaluations \
    (SciPy golden: 43, 48)"
  -- the bracket shrinks by `1/φ`: `3 / φ ^ k ≤ 1.7e-8` and `1.5e-8 < 3 / φ ^ (k - 1)` (the
  -- threshold is
  -- `1e-8 (1 + |x|) ≈ 1.58e-8`)
  let phi : Float := (1 + Float.sqrt 5) / 2
  expect "golden oneDim iteration count"
    (3 / phi ^ r.iterations.toFloat ≤ 1.7e-8 && 1.5e-8 < 3 / phi ^ (r.iterations.toFloat - 1))
  -- `|x - 0.3|` on `[0, 1]`
  let a := Optim.goldenSection (fun x : Float => (x - 0.3).abs) 0 1
  expectNear "golden abs x" a.x 0.3 2e-8
  expect "golden abs status" (a.status == .converged)
  expect "golden abs evals" (a.evals == a.iterations + 2)
  IO.println s!"golden |x - 0.3|: x {a.x}, {a.iterations} iterations, {a.evals} evaluations \
    (SciPy golden: 42, 47)"
  -- monotone: the minimizer is the endpoint `0`
  let m := Optim.goldenSection (fun x : Float => x) 0 1
  expectNear "golden monotone x" m.x 0 2e-8
  expect "golden monotone status" (m.status == .converged)
  -- the endpoints are ordered first
  let s := Optim.goldenSection (fun x : Float => (x - 0.3).abs) 1 0
  expectNear "golden swapped endpoints" s.x 0.3 2e-8
  expect "golden swapped endpoints = ordered" (s.x == a.x && s.iterations == a.iterations)
  -- `a = b`: converged at once, no iteration, the two initial evaluations
  let e := Optim.goldenSection g 2 2
  expect "golden a = b" (e.status == .converged && e.iterations == 0 && e.evals == 2 && e.x == 2)
  -- `maxIter = 0`: `.maxIter` with the better interior point
  let z := Optim.goldenSection g 0 3 (maxIter := 0)
  expect "golden maxIter 0 status" (z.status == .maxIter && z.iterations == 0 && z.evals == 2)
  let c : Float := 3 - 3 * ((Float.sqrt 5 - 1) / 2)
  let d : Float := 3 * ((Float.sqrt 5 - 1) / 2)
  expectNear "golden maxIter 0 x" z.x (if g c < g d then c else d) 1e-15
  -- `maxIter = 5`: five steps, then `.maxIter`
  let five := Optim.goldenSection g 0 3 (maxIter := 5)
  expect "golden maxIter 5" (five.status == .maxIter && five.iterations == 5 && five.evals == 7)

/-- Brent minimizer tests against closed forms and SciPy references; throws on failure. -/
def SciLeanTests.Optim.brentTests : IO Unit := do
  -- `Examples.oneDim`: `(x - 1)² + sin x` on `[0, 3]`
  let r := Examples.oneDim
  expectNear "brent oneDim x (SciPy brentq)" r.x 0.5824379427697453 1e-7
  expectNear "brent oneDim x (SciPy bounded)" r.x 0.5824379433557981 1e-7
  expectNear "brent oneDim f" r.f 0.7244196258725679 1e-12
  expect "brent oneDim status" (r.status == .converged)
  expect "brent oneDim evals" (r.evals == r.iterations + 1)
  IO.println s!"brent oneDim: x {r.x}, {r.iterations} iterations, {r.evals} evaluations \
    (SciPy bounded: 11, 11)"
  -- `|x - 0.3|` on `[0, 1]`
  let a := Optim.minimize1D (fun x : Float => (x - 0.3).abs) 0 1
  expectNear "brent abs x" a.x 0.3 2e-8
  expect "brent abs status" (a.status == .converged)
  expect "brent abs evals" (a.evals == a.iterations + 1)
  IO.println s!"brent |x - 0.3|: x {a.x}, {a.iterations} iterations, {a.evals} evaluations \
    (SciPy bounded: 21, 21)"
  -- minimizer at the endpoint `0`
  let m := Optim.minimize1D (fun x : Float => x) 0 1
  expectNear "brent monotone x" m.x 0 2e-8
  expect "brent monotone status" (m.status == .converged)
  IO.println s!"brent x on [0, 1]: x {m.x}, {m.iterations} iterations, {m.evals} evaluations \
    (SciPy bounded: 40, 40)"
  -- minimizer at the right endpoint
  let n := Optim.minimize1D (fun x : Float => -x) 0 1
  expectNear "brent monotone decreasing x" n.x 1 2e-8
  expect "brent monotone decreasing status" (n.status == .converged)
  -- the endpoints are ordered first
  let s := Optim.minimize1D (fun x : Float => (x - 0.3).abs) 1 0
  expect "brent swapped endpoints" (s.x == a.x && s.iterations == a.iterations)
  -- `a = b`: converged at once, the first point is the endpoint
  let e := Optim.minimize1D (fun x : Float => (x - 1) ^ 2) 2 2
  expect "brent a = b" (e.status == .converged && e.iterations == 0 && e.evals == 1 && e.x == 2)
  -- `maxIter = 0`: `.maxIter` with the first point `a + c (b - a)`, `c = (3 - √5) / 2`
  let z := Optim.minimize1D (fun x : Float => (x - 1) ^ 2 + Float.sin x) 0 3 (maxIter := 0)
  expect "brent maxIter 0 status" (z.status == .maxIter && z.iterations == 0 && z.evals == 1)
  expectNear "brent maxIter 0 x" z.x (3 * ((3 - Float.sqrt 5) / 2)) 1e-15
  -- `maxIter = 3`: three iterations, then `.maxIter`
  let t := Optim.minimize1D (fun x : Float => (x - 1) ^ 2 + Float.sin x) 0 3 (maxIter := 3)
  expect "brent maxIter 3" (t.status == .maxIter && t.iterations == 3 && t.evals == 4)
  -- a quadratic is minimized by the parabolic step within a few iterations
  let q := Optim.minimize1D (fun x : Float => (x - 0.7) ^ 2) 0 2
  expectNear "brent quadratic x" q.x 0.7 1e-7
  expect "brent quadratic fast" (q.iterations ≤ 10)

/-- The Rosenbrock function with its gradient, for the line searches and the iterate record. It has
`100 * b * b` where `Examples.rosenbrock` has `100 * b ^ 2` (`100 * (b * b)`). With the other rounding
three first-order runs of the record leave its `1e-12`: `f` of L-BFGS with the strong Wolfe search at
`m = 0` and `m = 1`, and `x` and `f` of `rosenbrockFD`. All iteration and evaluation counts agree. -/
def SciLeanTests.Optim.rosen (x : Float^[2]) : Float × Float^[2] :=
  let a := 1 - x[0]
  let b := x[1] - x[0] ^ 2
  (a ^ 2 + 100 * b * b, ⊞[-2 * a - 400 * x[0] * b, 200 * b])

open SciLean.Impl.Optim in
/-- Line-search tests; throws on failure. -/
def SciLeanTests.Optim.lineSearchTests : IO Unit := do
  let c₁ : Float := 1e-4
  let c₂ : Float := 0.9
  -- `(x - 3)²` from `0` along `6`
  let quad := fun x : Float^[1] => ((x[0] - 3) ^ 2, (⊞[2 * (x[0] - 3)] : Float^[1]))
  let x0 : Float^[1] := ⊞[0.0]
  let d0 : Float^[1] := ⊞[6.0]
  let q0 := quad x0
  let dq0 := Tensor.dot q0.2 d0
  expectNear "ls quad φ0" q0.1 9 1e-12
  expectNear "ls quad dφ0" dq0 (-36) 1e-12
  let bt := lsBacktracking quad Prod.fst c₁ 0.5 x0 d0 q0 q0.1 dq0
  expect "ls quad backtracking" (bt.ok && bt.calls == 2)
  expectNear "ls quad backtracking α" bt.α 0.5 1e-12
  expectNear "ls quad backtracking x'" bt.x'[0] 3 1e-12
  expect "ls quad backtracking Armijo" (armijoOk c₁ q0.1 dq0 bt.α bt.o'.1)
  let sw := lsStrongWolfe quad Prod.fst Prod.snd c₁ c₂ x0 d0 q0 q0.1 dq0
  expect "ls quad strongWolfe" (sw.ok && sw.calls == 2)
  expectNear "ls quad strongWolfe α" sw.α 0.5 1e-12
  let fx := lsFixed quad x0 d0 0.25
  expect "ls fixed" (fx.ok && fx.calls == 1 && fx.α == 0.25)
  expectNear "ls fixed x'" fx.x'[0] 1.5 1e-12
  let dispatch := lineSearch quad Prod.fst Prod.snd (.backtracking c₁ 0.5) x0 d0 q0 q0.1 dq0
  expect "ls dispatch" (dispatch.α == bt.α && dispatch.calls == bt.calls)
  -- Rosenbrock from `(-1.2, 1)` along `-∇f`
  let xr : Float^[2] := ⊞[-1.2, 1.0]
  let r0 := Optim.rosen xr
  let dr : Float^[2] := ⊞[-r0.2[0], -r0.2[1]]
  let drφ := Tensor.dot r0.2 dr
  expectNear "ls rosenbrock φ0" r0.1 24.2 1e-12
  expectNear "ls rosenbrock dφ0" drφ (-54227.36) 1e-8
  let rb := lsBacktracking Optim.rosen Prod.fst c₁ 0.5 xr dr r0 r0.1 drφ
  expect "ls rosenbrock backtracking ok" (rb.ok && rb.calls ≤ 1000)
  expect "ls rosenbrock backtracking Armijo" (armijoOk c₁ r0.1 drφ rb.α rb.o'.1)
  let rw := lsStrongWolfe Optim.rosen Prod.fst Prod.snd c₁ c₂ xr dr r0 r0.1 drφ
  expect "ls rosenbrock strongWolfe ok" (rw.ok && rw.calls ≤ 60)
  expect "ls rosenbrock strongWolfe Armijo" (armijoOk c₁ r0.1 drφ rw.α rw.o'.1)
  expect "ls rosenbrock strongWolfe curvature"
    ((Tensor.dot rw.o'.2 dr).abs ≤ c₂ * drφ.abs)
  expect "ls rosenbrock x'" (rw.x'[0] == xr[0] + rw.α * dr[0] && rw.x'[1] == xr[1] + rw.α * dr[1])
  IO.println s!"line search Rosenbrock: backtracking α {rb.α} ({rb.calls} calls), strong Wolfe α \
    {rw.α} ({rw.calls} calls); SciPy line_search: α 0.00093831027587526 (11 evaluations)"
  -- an ascent direction: no trial
  let up : Float^[2] := ⊞[r0.2[0], r0.2[1]]
  let upφ := Tensor.dot r0.2 up
  let ub := lsBacktracking Optim.rosen Prod.fst c₁ 0.5 xr up r0 r0.1 upφ
  expect "ls ascent backtracking"
    (!ub.ok && ub.calls == 0 && ub.α == 0 && ub.x'[0] == xr[0] && ub.x'[1] == xr[1])
  let uw := lsStrongWolfe Optim.rosen Prod.fst Prod.snd c₁ c₂ xr up r0 r0.1 upφ
  expect "ls ascent strongWolfe" (!uw.ok && uw.calls == 0 && uw.x'[0] == xr[0] && uw.x'[1] == xr[1])
  -- unbounded below: `-x` along `1`
  let lin := fun x : Float^[1] => (-x[0], (⊞[-1.0] : Float^[1]))
  let l0 := lin x0
  let ul := lsStrongWolfe lin Prod.fst Prod.snd c₁ c₂ x0 ⊞[1.0] l0 l0.1 (-1)
  expect "ls unbounded strongWolfe" (!ul.ok && ul.calls == 17 && ul.α == 65536)

/-- A convex quadratic `½ xᵀ diag(1, 4) x - (1, 2) · x` with its gradient; the minimizer is
`(1, 0.5)`, the minimum value `-1`. -/
def SciLeanTests.Optim.quad2 (x : Float^[2]) : Float × Float^[2] :=
  (0.5 * (x[0] ^ 2 + 4 * x[1] ^ 2) - x[0] - 2 * x[1], ⊞[x[0] - 1, 4 * x[1] - 2])

/-- Gradient-descent tests; throws on failure. -/
def SciLeanTests.Optim.descentTests : IO Unit := do
  let x0 : Float^[2] := ⊞[-3.0, 4.0]
  let q := SciLeanTests.Optim.quad2
  let near := fun (name : String) (r : Optim.Result Float (Float^[2])) (tol : Float) => do
    expectNear s!"{name} x0" r.x[0] 1 tol
    expectNear s!"{name} x1" r.x[1] 0.5 tol
    expect s!"{name} f = f x" (r.f == (q r.x).1)
  -- each line search on the quadratic, `‖g‖ ≤ 1e-8`: the minimizer to `1e-7`
  let lss : List (String × Optim.LineSearch Float) :=
    [("fixed", .fixed 0.2), ("backtracking", .backtracking), ("strongWolfe", .strongWolfe)]
  for (name, ls) in lss do
    let r := Optim.minimize q x0 (.gradientDescent ls) { gtol := 1e-8, maxIter := 10000 }
    expect s!"gd {name} status" (r.status == .converged)
    expect s!"gd {name} evals" (r.evals ≥ r.iterations + 1)
    IO.println s!"gradient descent {name}: {r.iterations} iterations, {r.evals} evaluations"
    near s!"gd {name}" r 1e-7
  -- `.fixed α` with the tests off is the loop `x ↦ x - α • g`, bitwise
  let α : Float := 0.1
  let r := Optim.minimize q x0 (.gradientDescent (.fixed α)) { gtol := 0, maxIter := 25 }
  let mut y := x0
  for _ in [0:25] do
    y := y - α • (q y).2
  expect "gd fixed = hand loop" (r.x[0] == y[0] && r.x[1] == y[1])
  expect "gd fixed status" (r.status == .maxIter && r.iterations == 25 && r.evals == 26)
  -- the f-test, the x-test
  -- (backtracking would stop early here: its `α = 1/2` steps flip `x₁` between two points of equal
  -- `f`)
  let rf := Optim.minimize q x0 (.gradientDescent (.fixed 0.2)) { gtol := 0, ftol := 1e-8 }
  IO.println s!"gd f-test: {repr rf.status} {rf.iterations} {rf.evals} {rf.x[0]} {rf.x[1]}"
  expect "gd f-test" (rf.status == .converged && rf.iterations < 1000)
  near "gd f-test" rf 1e-3
  let rx := Optim.minimize q x0 (.gradientDescent (.fixed 0.2)) { gtol := 0, xtol := 1e-9 }
  expect "gd x-test" (rx.status == .converged && rx.iterations < 1000)
  near "gd x-test" rx 1e-6
  -- the iteration limit
  let rm := Optim.minimize q x0 (.gradientDescent .backtracking) { gtol := 0, maxIter := 3 }
  expect "gd maxIter" (rm.status == .maxIter && rm.iterations == 3 && rm.evals ≥ 4)
  -- the starting point is the minimizer: the gradient test at once
  let rz := Optim.minimize q ⊞[1.0, 0.5] (.gradientDescent .backtracking) {}
  expect "gd start at minimizer"
    (rz.status == .converged && rz.iterations == 0 && rz.evals == 1 && rz.f == -1)
  -- unbounded below, strong Wolfe: `-x` along `1` fails after 17 trials
  let lin := fun x : Float^[1] => (-x[0], (⊞[-1.0] : Float^[1]))
  let rl := Optim.minimize lin ⊞[0.0] (.gradientDescent .strongWolfe) {}
  expect "gd lineSearchFailed"
    (rl.status == .lineSearchFailed && rl.iterations == 0 && rl.evals == 18 && rl.x[0] == 0)
  -- Rosenbrock, `Examples.rosenbrockGD`: recorded, not asserted
  let rg := Examples.rosenbrockGD
  IO.println s!"rosenbrockGD: status {repr rg.status}, {rg.iterations} iterations, \
    {rg.evals} evaluations, f {rg.f}, x ({rg.x[0]}, {rg.x[1]})"
  expect "rosenbrockGD f = f x" (rg.f == (Examples.rosenbrock rg.x).1)

/-- A strictly convex quadratic on `ℝ⁵`, `½ Σ (i+1) xᵢ² + ¼ (Σ x)² - b · x` with `b = (1, ..., 5)`,
and its gradient. -/
def SciLeanTests.Optim.quad5 (x : Float^[5]) : Float × Float^[5] :=
  let sum := x[0] + x[1] + x[2] + x[3] + x[4]
  let w : Fin 5 → Float := fun i => (i.1 + 1).toFloat
  let f := 0.5 * (x[0] ^ 2 * 1 + x[1] ^ 2 * 2 + x[2] ^ 2 * 3 + x[3] ^ 2 * 4 +
    x[4] ^ 2 * 5) + 0.25 * sum ^ 2 - (x[0] + 2 * x[1] + 3 * x[2] + 4 * x[3] + 5 * x[4])
  (f, Tensor.ofFn fun i : Fin 5 => w i * x[i] + 0.5 * sum - w i)

/-- BFGS tests; throws on failure. -/
def SciLeanTests.Optim.bfgsTests : IO Unit := do
  let x0 : Float^[2] := ⊞[-1.2, 1.0]
  let cfg : Optim.Config Float := { gtol := 1e-6, maxIter := 1000 }
  let lss : List (String × Optim.LineSearch Float) :=
    [("fixed 1", .fixed 1), ("backtracking", .backtracking), ("strongWolfe", .strongWolfe)]
  for (name, ls) in lss do
    let r := Optim.minimizeBFGS Examples.rosenbrock x0 ls cfg
    IO.println s!"BFGS Rosenbrock {name}: status {repr r.status}, x ({r.x[0]}, {r.x[1]}), \
      {r.iterations} iterations, {r.evals} evaluations \
      (SciPy BFGS: 32 iterations, 39 evaluations at gtol 1e-5)"
    expect s!"bfgs {name} f = f x" (r.f == (Examples.rosenbrock r.x).1)
    expect s!"bfgs {name} evals" (r.evals ≥ r.iterations + 1)
    if r.status == .converged then
      expectNear s!"bfgs {name} x0" r.x[0] 1 1e-4
      expectNear s!"bfgs {name} x1" r.x[1] 1 1e-4
  -- the Armijo searches converge on Rosenbrock
  for (name, ls) in [("backtracking", Optim.LineSearch.backtracking),
      ("strongWolfe", .strongWolfe)] do
    let r := Optim.minimizeBFGS Examples.rosenbrock x0 ls cfg
    expect s!"bfgs {name} converged" (r.status == .converged)
  -- `n = 5` quadratic, near-exact line search: at most `n + 1` iterations
  let q := SciLeanTests.Optim.quad5
  let y0 : Float^[5] := 0
  let exact := Optim.minimizeBFGS q y0 (.strongWolfe (c₂ := 1e-6)) { gtol := 1e-8 }
  expect "bfgs quad5 exact status" (exact.status == .converged)
  expect "bfgs quad5 exact iterations" (exact.iterations ≤ 6)
  let dflt := Optim.minimizeBFGS q y0 .strongWolfe { gtol := 1e-8 }
  expect "bfgs quad5 default status" (dflt.status == .converged)
  IO.println s!"BFGS quadratic n = 5: c₂ = 1e-6: {exact.iterations} iterations, {exact.evals} \
    evaluations; c₂ = 0.9: {dflt.iterations} iterations, {dflt.evals} evaluations \
    (SciPy BFGS: 11, 15)"
  -- both reach the same minimizer (SciPy: `-0.1673151750972762, 0.4163424124513619, ...`)
  let want : List Float := [-0.1673151750972762, 0.4163424124513619, 0.6108949416342411,
    0.7081712062256809, 0.7665369649805447]
  for i in [0:5] do
    expectNear s!"bfgs quad5 x{i}" exact.x[i]! (want[i]!) 1e-7
    expectNear s!"bfgs quad5 default x{i}" dflt.x[i]! (want[i]!) 1e-7

/-- L-BFGS tests; throws on failure. -/
def SciLeanTests.Optim.lbfgsTests : IO Unit := do
  let x0 : Float^[2] := ⊞[-1.2, 1.0]
  let cfg : Optim.Config Float := { gtol := 1e-6, maxIter := 1000 }
  let lss : List (String × Optim.LineSearch Float) :=
    [("fixed 0.001", .fixed 0.001), ("backtracking", .backtracking), ("strongWolfe", .strongWolfe)]
  for memory in [0, 1, 10] do
    for (name, ls) in lss do
      let r := Optim.minimize Examples.rosenbrock x0 (.lbfgs memory ls) cfg
      IO.println s!"L-BFGS Rosenbrock m = {memory} {name}: status {repr r.status}, \
        x ({r.x[0]}, {r.x[1]}), {r.iterations} iterations, {r.evals} evaluations \
        (SciPy L-BFGS-B m = 10: 37 iterations, 45 evaluations at gtol 1e-5)"
      expect s!"lbfgs {memory} {name} f = f x" (r.f == (Examples.rosenbrock r.x).1)
      expect s!"lbfgs {memory} {name} evals" (r.evals ≥ r.iterations + 1)
      if r.status == .converged then
        expectNear s!"lbfgs {memory} {name} x0" r.x[0] 1 1e-4
        expectNear s!"lbfgs {memory} {name} x1" r.x[1] 1 1e-4
      -- memory 0 is gradient descent
      if memory == 0 then
        let g := Optim.minimize Examples.rosenbrock x0 (.gradientDescent ls) cfg
        expect s!"lbfgs 0 {name} = gradient descent"
          (r.x[0] == g.x[0] && r.x[1] == g.x[1] && r.iterations == g.iterations &&
            r.evals == g.evals && r.status == g.status)
  -- the Armijo searches converge with memory 10
  for (name, ls) in [("backtracking", Optim.LineSearch.backtracking),
      ("strongWolfe", .strongWolfe)] do
    let r := Optim.minimize Examples.rosenbrock x0 (.lbfgs 10 ls) cfg
    expect s!"lbfgs 10 {name} converged" (r.status == .converged)
  -- the default method is `Examples.rosenbrockMin`: L-BFGS (memory 10, strong Wolfe)
  let d := Examples.rosenbrockMin
  IO.println s!"rosenbrockMin: status {repr d.status}, x ({d.x[0]}, {d.x[1]}), \
    {d.iterations} iterations, {d.evals} evaluations"
  expect "rosenbrockMin converged" (d.status == .converged)
  expectNear "rosenbrockMin x0" d.x[0] 1 1e-6
  expectNear "rosenbrockMin x1" d.x[1] 1 1e-6
  -- `n = 5` quadratic, `memory ≥ n`, near-exact line search: at most `n + 1` iterations
  let q := SciLeanTests.Optim.quad5
  let y0 : Float^[5] := 0
  let want : List Float := [-0.1673151750972762, 0.4163424124513619, 0.6108949416342411,
    0.7081712062256809, 0.7665369649805447]
  for memory in [5, 10] do
    let e := Optim.minimize q y0 (.lbfgs memory (.strongWolfe (c₂ := 1e-6))) { gtol := 1e-8 }
    IO.println s!"L-BFGS quadratic n = 5, m = {memory}, c₂ = 1e-6: {e.iterations} iterations, \
      {e.evals} evaluations (SciPy L-BFGS-B: 13, 31)"
    expect s!"lbfgs quad5 m = {memory} status" (e.status == .converged)
    expect s!"lbfgs quad5 m = {memory} iterations" (e.iterations ≤ 6)
    for i in [0:5] do
      expectNear s!"lbfgs quad5 m = {memory} x{i}" e.x[i]! (want[i]!) 1e-7
  let dflt := Optim.minimize q y0 (.lbfgs 10 .strongWolfe) { gtol := 1e-8 }
  expect "lbfgs quad5 default status" (dflt.status == .converged)
  IO.println s!"L-BFGS quadratic n = 5, m = 10, c₂ = 0.9: {dflt.iterations} iterations, \
    {dflt.evals} evaluations"

/-- The Rosenbrock function with its gradient and exact Hessian. -/
def SciLeanTests.Optim.rosenH (x : Float^[2]) : Float × Float^[2] × Float^[2, 2] :=
  let a := 1 - x[0]
  let b := x[1] - x[0] ^ 2
  (a ^ 2 + 100 * b * b, ⊞[-2 * a - 400 * x[0] * b, 200 * b],
    ⊞[[2 - 400 * b + 800 * x[0] ^ 2, -400 * x[0]], [-400 * x[0], 200]])

/-- Newton tests; throws on failure. -/
def SciLeanTests.Optim.newtonTests : IO Unit := do
  let x0 : Float^[2] := ⊞[-1.2, 1.0]
  let cfg : Optim.Config Float := { gtol := 1e-8, maxIter := 1000 }
  let lss : List (String × Optim.LineSearch Float) :=
    [("fixed 1", .fixed 1), ("backtracking", .backtracking), ("strongWolfe", .strongWolfe)]
  for (name, ls) in lss do
    let r := Optim.minimizeNewton SciLeanTests.Optim.rosenH x0 ls cfg
    IO.println s!"Newton Rosenbrock {name}: status {repr r.status}, x ({r.x[0]}, {r.x[1]}), \
      {r.iterations} iterations, {r.evals} evaluations \
      (SciPy Newton-CG: 85 iterations, 107 evaluations, 85 Hessians at xtol 1e-8)"
    expect s!"newton {name} f = f x" (r.f == (SciLeanTests.Optim.rosenH r.x).1)
    expect s!"newton {name} evals" (r.evals ≥ r.iterations + 1)
    if r.status == .converged then
      expectNear s!"newton {name} x0" r.x[0] 1 1e-6
      expectNear s!"newton {name} x1" r.x[1] 1 1e-6
  for (name, ls) in [("backtracking", Optim.LineSearch.backtracking),
      ("strongWolfe", .strongWolfe)] do
    let r := Optim.minimizeNewton SciLeanTests.Optim.rosenH x0 ls cfg
    expect s!"newton {name} converged" (r.status == .converged)
  -- a strictly convex quadratic `½ xᵀ A x - b · x`, `A = [[2, 1], [1, 3]]`, `b = (1, 2)`: one step
  let quad := fun (x : Float^[2]) =>
    (0.5 * (2 * x[0] ^ 2 + 2 * x[0] * x[1] + 3 * x[1] ^ 2) - x[0] - 2 * x[1],
      (⊞[2 * x[0] + x[1] - 1, x[0] + 3 * x[1] - 2] : Float^[2]),
      (⊞[[2.0, 1.0], [1.0, 3.0]] : Float^[2, 2]))
  let q := Optim.minimizeNewton quad ⊞[3.0, -2.0] (.fixed 1) {}
  expect "newton quadratic status" (q.status == .converged && q.iterations == 1)
  expectNear "newton quadratic x0" q.x[0] 0.2 1e-14
  expectNear "newton quadratic x1" q.x[1] 0.6 1e-14
  -- the saddle `x₀² - x₁²` from `(0.5, 1)`
  let saddle := fun (x : Float^[2]) =>
    (x[0] ^ 2 - x[1] ^ 2, (⊞[2 * x[0], -2 * x[1]] : Float^[2]),
      (⊞[[2.0, 0.0], [0.0, -2.0]] : Float^[2, 2]))
  let sx : Float^[2] := ⊞[0.5, 1.0]
  let sf := Optim.minimizeNewton saddle sx (.fixed 1) {}
  expect "newton saddle fixed" (sf.status == .converged && sf.iterations == 1)
  expectNear "newton saddle fixed x0" sf.x[0] 0 1e-14
  expectNear "newton saddle fixed x1" sf.x[1] 0 1e-14
  let sb := Optim.minimizeNewton saddle sx .backtracking { maxIter := 5 }
  IO.println s!"Newton saddle backtracking: status {repr sb.status}, f {sb.f}, \
    {sb.iterations} iterations"
  expect "newton saddle backtracking decreases" (sb.f < -0.75 && sb.iterations == 5)
  -- a singular Hessian: `x₀²` in two variables
  let sing := fun (x : Float^[2]) =>
    (x[0] ^ 2, (⊞[2 * x[0], 0] : Float^[2]), (⊞[[2.0, 0.0], [0.0, 0.0]] : Float^[2, 2]))
  let sr := Optim.minimizeNewton sing ⊞[1.0, 1.0] .backtracking {}
  expect "newton singular" (sr.status == .singular && sr.iterations == 0 && sr.evals == 1)

/-- Nelder–Mead tests; throws on failure. -/
def SciLeanTests.Optim.nelderMeadTests : IO Unit := do
  -- `Examples.rosenbrockNM`
  let r := Examples.rosenbrockNM
  IO.println s!"Nelder-Mead Rosenbrock: status {repr r.status}, x ({r.x[0]}, {r.x[1]}), \
    {r.iterations} iterations, {r.evals} evaluations (SciPy: 97 iterations, 176 evaluations)"
  expect "nm rosenbrock status" (r.status == .converged)
  expectNear "nm rosenbrock x0" r.x[0] 1 1e-3
  expectNear "nm rosenbrock x1" r.x[1] 1 1e-3
  expect "nm rosenbrock f = f x" (r.f == (Examples.rosenbrock r.x).1)
  expect "nm rosenbrock evals" (r.evals ≥ r.iterations + 3 && r.evals ≤ 3 + 4 * r.iterations)
  -- the nonsmooth `|x₀ - 1| + 2 |x₁ + 0.5|`
  let l1 := fun x : Float^[2] => (x[0] - 1).abs + 2 * (x[1] + 0.5).abs
  let a := Optim.nelderMead l1 ⊞[0.0, 0.0]
  IO.println s!"Nelder-Mead L1: status {repr a.status}, x ({a.x[0]}, {a.x[1]}), \
    {a.iterations} iterations, {a.evals} evaluations (SciPy: 35 iterations, 68 evaluations)"
  expect "nm l1 status" (a.status == .converged)
  expect "nm l1 f" (a.f ≤ 1e-3 && a.f == l1 a.x)
  expectNear "nm l1 x0" a.x[0] 1 1e-3
  expectNear "nm l1 x1" a.x[1] (-0.5) 1e-3
  -- one variable
  let q := fun x : Float^[1] => (x[0] - 2) ^ 2 + 1
  let o := Optim.nelderMead q ⊞[0.0]
  IO.println s!"Nelder-Mead one variable: status {repr o.status}, x {o.x[0]}, \
    {o.iterations} iterations, {o.evals} evaluations (SciPy: 18 iterations, 36 evaluations)"
  expect "nm 1d status" (o.status == .converged)
  expectNear "nm 1d x" o.x[0] 2 1e-3
  expectNear "nm 1d f" o.f 1 1e-6
  -- zero tolerances: the iteration limit
  let m := Optim.nelderMead l1 ⊞[0.0, 0.0] (cfg := { xtol := 0, ftol := 0, maxIter := 5 })
  expect "nm maxIter" (m.status == .maxIter && m.iterations == 5)
  expect "nm maxIter evals" (m.evals ≥ 3 + 5 && m.evals ≤ 3 + 5 * 4)
  -- a start that is already flat: all vertices equal in value and the simplex tiny
  let c := Optim.nelderMead (fun _ : Float^[2] => 1.0) ⊞[0.0, 0.0] (step := 1e-5)
  expect "nm flat converged at once" (c.status == .converged && c.iterations == 0 && c.evals == 3)

/-- A recorded run: status, iterations, evaluations, the components of `x`, and `f`. -/
abbrev SciLeanTests.Optim.Rec := Optim.Status × Nat × Nat × List Float × Float

/-- The record of a run. -/
def SciLeanTests.Optim.toRec {n : Nat} (r : Optim.Result Float (Float^[n])) :
    SciLeanTests.Optim.Rec :=
  (r.status, r.iterations, r.evals, (List.range n).map fun i => r.x[i]!, r.f)

/-- The runs of the first-order and Newton tests, by name: the current implementation's outputs
are asserted in `iterateRecordTests`. -/
def SciLeanTests.Optim.iterateRuns : List (String × SciLeanTests.Optim.Rec) := Id.run do
  let mut out : List (String × SciLeanTests.Optim.Rec) := []
  -- gradient descent
  let x0 : Float^[2] := ⊞[-3.0, 4.0]
  let y0 : Float^[2] := ⊞[-1.2, 1.0]
  let rosen := SciLeanTests.Optim.rosen
  let q := SciLeanTests.Optim.quad2
  for (name, ls) in [("fixed 0.2", Optim.LineSearch.fixed 0.2), ("backtracking", .backtracking),
      ("strongWolfe", .strongWolfe)] do
    out := out ++ [(s!"gd {name}", SciLeanTests.Optim.toRec
      (Optim.minimize q x0 (.gradientDescent ls) { gtol := 1e-8, maxIter := 10000 }))]
  out := out ++ [("gd fixed 0.1 25", SciLeanTests.Optim.toRec
      (Optim.minimize q x0 (.gradientDescent (.fixed 0.1)) { gtol := 0, maxIter := 25 })),
    ("gd f-test", SciLeanTests.Optim.toRec
      (Optim.minimize q x0 (.gradientDescent (.fixed 0.2)) { gtol := 0, ftol := 1e-8 })),
    ("gd x-test", SciLeanTests.Optim.toRec
      (Optim.minimize q x0 (.gradientDescent (.fixed 0.2)) { gtol := 0, xtol := 1e-9 })),
    ("gd maxIter", SciLeanTests.Optim.toRec
      (Optim.minimize q x0 (.gradientDescent .backtracking) { gtol := 0, maxIter := 3 })),
    ("gd at minimizer", SciLeanTests.Optim.toRec
      (Optim.minimize q ⊞[1.0, 0.5] (.gradientDescent .backtracking) {})),
    ("rosenbrockGD", SciLeanTests.Optim.toRec
      (Optim.minimize rosen y0 (.gradientDescent (.backtracking (c₁ := 1e-4)))
        { gtol := 1e-6, maxIter := 10000 }))]
  -- BFGS
  let cfg : Optim.Config Float := { gtol := 1e-6, maxIter := 1000 }
  for (name, ls) in [("fixed 1", Optim.LineSearch.fixed 1), ("backtracking", .backtracking),
      ("strongWolfe", .strongWolfe)] do
    out := out ++ [(s!"bfgs rosenbrock {name}", SciLeanTests.Optim.toRec
      (Optim.minimizeBFGS rosen y0 ls cfg))]
  let q5 := SciLeanTests.Optim.quad5
  let z0 : Float^[5] := 0
  out := out ++ [("bfgs quad5 c₂ = 1e-6", SciLeanTests.Optim.toRec
      (Optim.minimizeBFGS q5 z0 (.strongWolfe (c₂ := 1e-6)) { gtol := 1e-8 })),
    ("bfgs quad5 default", SciLeanTests.Optim.toRec
      (Optim.minimizeBFGS q5 z0 .strongWolfe { gtol := 1e-8 }))]
  -- L-BFGS
  for memory in [0, 1, 10] do
    for (name, ls) in [("fixed 0.001", Optim.LineSearch.fixed 0.001), ("backtracking", .backtracking),
        ("strongWolfe", .strongWolfe)] do
      out := out ++ [(s!"lbfgs rosenbrock m = {memory} {name}", SciLeanTests.Optim.toRec
        (Optim.minimize rosen y0 (.lbfgs memory ls) cfg))]
  for memory in [5, 10] do
    out := out ++ [(s!"lbfgs quad5 m = {memory} c₂ = 1e-6", SciLeanTests.Optim.toRec
      (Optim.minimize q5 z0 (.lbfgs memory (.strongWolfe (c₂ := 1e-6))) { gtol := 1e-8 }))]
  out := out ++ [("lbfgs quad5 m = 10 default", SciLeanTests.Optim.toRec
      (Optim.minimize q5 z0 (.lbfgs 10 .strongWolfe) { gtol := 1e-8 })),
    ("rosenbrockMin", SciLeanTests.Optim.toRec (Optim.minimize rosen y0)),
    ("rosenbrockFD", SciLeanTests.Optim.toRec
      (Optim.minimize
        (fun x => ((rosen x).1, FinDiff.Derivatives.gradient (fun y => (rosen y).1) x))
        y0 .lbfgs { gtol := 1e-5 }))]
  -- Newton
  for (name, ls) in [("fixed 1", Optim.LineSearch.fixed 1), ("backtracking", .backtracking),
      ("strongWolfe", .strongWolfe)] do
    out := out ++ [(s!"newton rosenH {name}", SciLeanTests.Optim.toRec
      (Optim.minimizeNewton SciLeanTests.Optim.rosenH y0 ls
        { gtol := 1e-8, maxIter := 1000 }))]
  return out

/-- The outputs of the current first-order and Newton implementations at `Float^[n]`, by run name
(`Phase 6 record` in the module docstring): status, iterations, evaluations, the components of
`x`, and `f`, as printed at full precision. -/
def SciLeanTests.Optim.iterateRecord : List (String × SciLeanTests.Optim.Rec) :=
  [
    ("gd fixed 0.2", .converged, 89, 90,
      [0.999999990514312, 0.5],
      (-1.0)),
    ("gd backtracking", .converged, 7, 15,
      [1.0, 0.5],
      (-1.0)),
    ("gd strongWolfe", .converged, 3, 6,
      [1.0, 0.5],
      (-1.0)),
    ("gd fixed 0.1 25", .maxIter, 25, 26,
      [0.7128408049232589, 0.5000099506008104],
      (-0.9587697981434101)),
    ("gd f-test", .converged, 44, 45,
      [0.9997822192851705, 0.5],
      (-0.9999999762857802)),
    ("gd x-test", .converged, 90, 91,
      [0.9999999924114495, 0.5],
      (-1.0)),
    ("gd maxIter", .maxIter, 3, 7,
      [0.5, (-3.0)],
      23.625),
    ("gd at minimizer", .converged, 0, 1,
      [1.0, 0.5],
      (-1.0)),
    ("rosenbrockGD", .maxIter, 10000, 99388,
      [0.9999835725422228, 0.9999670397039467],
      2.7097756888322357e-10),
    ("bfgs rosenbrock fixed 1", .converged, 76, 77,
      [0.9999999999658061, 0.9999999999401138],
      8.39682675645144e-21),
    ("bfgs rosenbrock backtracking", .converged, 37, 55,
      [1.0000000009808052, 1.0000000018469308],
      2.2771199155499112e-18),
    ("bfgs rosenbrock strongWolfe", .converged, 35, 50,
      [1.0000000061941714, 1.0000000124783028],
      3.91770401772757e-17),
    ("bfgs quad5 c₂ = 1e-6", .converged, 5, 19,
      [(-0.16731517509724195), 0.4163424124514241, 0.6108949416342948, 0.7081712062256104, 0.7665369649805378],
      (-4.58171206225681)),
    ("bfgs quad5 default", .converged, 15, 17,
      [(-0.1673151753330757), 0.4163424120579963, 0.6108949417983404, 0.7081712061690656, 0.7665369651390317],
      (-4.581712062256809)),
    ("lbfgs rosenbrock m = 0 fixed 0.001", .maxIter, 1000, 1001,
      [0.32726277475284604, 0.10401280036956499],
      0.45352902482768304),
    ("lbfgs rosenbrock m = 0 backtracking", .maxIter, 1000, 9834,
      [0.9727759362126378, 0.9460232983938567],
      0.000748424735481543),
    ("lbfgs rosenbrock m = 0 strongWolfe", .maxIter, 1000, 7437,
      [0.9156214438391251, 0.8383415981992611],
      0.007119784966804119),
    ("lbfgs rosenbrock m = 1 fixed 0.001", .maxIter, 1000, 1001,
      [(-0.11957079862264491), 0.010119441627697534],
      1.2551841194795543),
    ("lbfgs rosenbrock m = 1 backtracking", .converged, 700, 765,
      [0.9999997366346021, 0.999999472957839],
      6.937103197675694e-14),
    ("lbfgs rosenbrock m = 1 strongWolfe", .converged, 41, 119,
      [0.9999999971472657, 0.9999999940587488],
      1.3697437005578246e-17),
    ("lbfgs rosenbrock m = 10 fixed 0.001", .maxIter, 1000, 1001,
      [0.3330784589332009, 0.10811776939731163],
      0.4455815517473234),
    ("lbfgs rosenbrock m = 10 backtracking", .converged, 672, 699,
      [0.9999999998809025, 0.9999999997934254],
      1.141690155820708e-19),
    ("lbfgs rosenbrock m = 10 strongWolfe", .converged, 33, 50,
      [1.0000000010543069, 1.0000000029823115],
      7.744634417927678e-17),
    ("lbfgs quad5 m = 5 c₂ = 1e-6", .converged, 5, 15,
      [(-0.16731517509725327), 0.4163424124515043, 0.6108949416342182, 0.7081712062256414, 0.7665369649805286],
      (-4.581712062256809)),
    ("lbfgs quad5 m = 10 c₂ = 1e-6", .converged, 5, 15,
      [(-0.16731517509725327), 0.4163424124515043, 0.6108949416342182, 0.7081712062256414, 0.7665369649805286],
      (-4.581712062256809)),
    ("lbfgs quad5 m = 10 default", .converged, 10, 12,
      [(-0.16731517509716878), 0.41634241245151143, 0.6108949416343511, 0.7081712062254778, 0.7665369649805549],
      (-4.581712062256809)),
    ("rosenbrockMin", .converged, 34, 51,
      [1.0000000000629952, 1.0000000001314304],
      6.927851757796163e-21),
    ("rosenbrockFD", .converged, 33, 50,
      [0.9999999921839329, 0.9999999848023609],
      7.996949544624973e-17),
    ("newton rosenH fixed 1", .converged, 6, 7,
      [0.9999999999999999, 0.9999999999814724],
      3.4326461875363225e-20),
    ("newton rosenH backtracking", .converged, 21, 29,
      [0.9999999999400667, 0.9999999998789006],
      3.743975643139474e-21),
    ("newton rosenH strongWolfe", .converged, 22, 29,
      [0.9999999999999998, 0.9999999999999994],
      1.2818989709841442e-30)
  ]

/-- Asserts `iterateRuns` against `iterateRecord`: `status`, `iterations`, `evals` exactly, `x` and
`f` within relative `1e-12`; throws on failure. -/
def SciLeanTests.Optim.iterateRecordTests : IO Unit := do
  let runs := SciLeanTests.Optim.iterateRuns
  expect "iterate record: all runs recorded" (runs.length == SciLeanTests.Optim.iterateRecord.length)
  let close := fun (name : String) (got want : Float) =>
    expect name (if want == 0 then got == 0 else (got - want).abs ≤ 1e-12 * want.abs)
      s!"got {got}, want {want}"
  for (name, (status, iters, evals, xs, f)) in SciLeanTests.Optim.iterateRecord do
    match runs.lookup name with
    | none => throw <| IO.userError s!"test failed: iterate record: no run {name}"
    | some (status', iters', evals', xs', f') =>
      expect s!"{name} status" (status' == status)
      expect s!"{name} iterations" (iters' == iters) s!"got {iters'}, want {iters}"
      expect s!"{name} evals" (evals' == evals) s!"got {evals'}, want {evals}"
      expect s!"{name} dimension" (xs'.length == xs.length)
      for ((x', x), i) in (xs'.zip xs).zipIdx do
        close s!"{name} x{i}" x' x
      close s!"{name} f" f' f

/-- Runs the Optimization tests; throws on failure. -/
def SciLeanTests.Optim.run : IO Unit := do
  SciLeanTests.Optim.goldenTests
  SciLeanTests.Optim.brentTests
  SciLeanTests.Optim.lineSearchTests
  SciLeanTests.Optim.descentTests
  SciLeanTests.Optim.bfgsTests
  SciLeanTests.Optim.lbfgsTests
  SciLeanTests.Optim.newtonTests
  SciLeanTests.Optim.iterateRecordTests
  SciLeanTests.Optim.nelderMeadTests
