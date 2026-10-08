import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check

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
values differ by `f'' δ² / 2`, below `ε |f|` for `δ` below that), so near the minimum the bracket may drop the minimizer by that much: the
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

## Brent's bounded minimizer

SciPy 1.16.2 `minimize_scalar(method='bounded', options={'xatol': 1e-8})` (`reference/plan_values.py`);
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
-/

open NumLean SciLeanReborn SciLeanRebornTests

/-! ## Axiom audit

The proved base theorems of the area depend only on the three standard axioms (no `sorryAx`). -/

/--
info: 'SciLeanReborn.Optim.goldenSection_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Optim.goldenSection_error_le

/--
info: 'SciLeanReborn.Optim.minimize1D_converged' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Optim.minimize1D_converged

/-- Golden-section tests against closed forms and SciPy references; throws on failure. -/
def SciLeanRebornTests.Optim.goldenTests : IO Unit := do
  -- `(x - 1)² + sin x` on `[0, 3]`
  let g := fun x : Float => (x - 1) * (x - 1) + Float.sin x
  let r := Optim.goldenSection g 0 3
  expectNear "golden oneDim x (SciPy brentq)" r.x 0.5824379427697453 1e-7
  expectNear "golden oneDim f" r.f 0.7244196258725679 1e-12
  expectNear "golden oneDim f = g x" r.f (g r.x) 0
  expect "golden oneDim status" (r.status == .converged)
  expect "golden oneDim evals" (r.evals == r.iterations + 2)
  IO.println s!"golden oneDim: x {r.x}, {r.iterations} iterations, {r.evals} evaluations \
    (SciPy golden: 43, 48)"
  -- the bracket shrinks by `1/φ`: `3 / φ ^ k ≤ 1.7e-8` and `1.5e-8 < 3 / φ ^ (k - 1)` (the threshold is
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
def SciLeanRebornTests.Optim.brentTests : IO Unit := do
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
  let e := Optim.minimize1D (fun x : Float => (x - 1) * (x - 1)) 2 2
  expect "brent a = b" (e.status == .converged && e.iterations == 0 && e.evals == 1 && e.x == 2)
  -- `maxIter = 0`: `.maxIter` with the first point `a + c (b - a)`, `c = (3 - √5) / 2`
  let z := Optim.minimize1D (fun x : Float => (x - 1) * (x - 1) + Float.sin x) 0 3 (maxIter := 0)
  expect "brent maxIter 0 status" (z.status == .maxIter && z.iterations == 0 && z.evals == 1)
  expectNear "brent maxIter 0 x" z.x (3 * ((3 - Float.sqrt 5) / 2)) 1e-15
  -- `maxIter = 3`: three iterations, then `.maxIter`
  let t := Optim.minimize1D (fun x : Float => (x - 1) * (x - 1) + Float.sin x) 0 3 (maxIter := 3)
  expect "brent maxIter 3" (t.status == .maxIter && t.iterations == 3 && t.evals == 4)
  -- a quadratic is minimized by the parabolic step within a few iterations
  let q := Optim.minimize1D (fun x : Float => (x - 0.7) * (x - 0.7)) 0 2
  expectNear "brent quadratic x" q.x 0.7 1e-7
  expect "brent quadratic fast" (q.iterations ≤ 10)

/-- Runs the Optimization tests; throws on failure. -/
def SciLeanRebornTests.Optim.run : IO Unit := do
  SciLeanRebornTests.Optim.goldenTests
  SciLeanRebornTests.Optim.brentTests
