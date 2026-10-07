import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check

/-!
# RootFinding tests

Entry points still to test: `Roots.secant`, `Roots.newton`, `Roots.newtonSystem`.
References: SciPy `brentq`, `newton`, `fsolve`.

## Bisection

SciPy 1.16.2, NumPy 2.3.3 (`reference/plan_values.py`). `scipy.optimize.bisect` needs `xtol > 0`,
so its references use `xtol = 1e-15, rtol = 1e-12` against our defaults `xtol = 0, rtol = 1e-12`;
the root is a bracket midpoint, so both are within the final bracket width `≤ 1.5e-12`. Every
root test therefore uses the tolerance `1e-11`.

* `x² - 2` on `[1, 2]`: `√2 = Float.sqrt 2 = 1.4142135623730951`; SciPy `bisect` gives
  `1.4142135623724243` (40 iterations).
* `x³ - 2x - 5` on `[2, 3]`: SciPy `brentq` (`xtol = 1e-15`) gives `2.094551481542327`; SciPy
  `bisect` gives `2.0945514815412025` (39 iterations).
* `x - 1` on `[1, 2]`: the root is the endpoint `a`; SciPy `bisect` gives `1.0`.

## Brent

SciPy `brentq` with `xtol = 1e-15, rtol = 1e-12` (`reference/plan_values.py`; our defaults are
`xtol = 0, rtol = 1e-12`). Both stop with a bracket of width `≤ 1.5e-12`, so the roots agree to
`1e-11`, the tolerance of every root test. SciPy's `function_calls` are 8 for each of the
four smooth problems (7 iterations) and 2 for the endpoint root; they are recorded here, not
asserted, since the stopping tests differ slightly.

* `x² - 2` on `[1, 2]`: `1.4142135623731364`.
* `x³ - 2x - 5` on `[2, 3]`: `2.094551481542327`.
* `cos x - x` on `[0, 1]`: `0.7390851332151559`.
* Kepler `E - 0.5 sin E - 1` on `[0, 2]`: `1.4987011335178484`.
* `x - 1` on `[1, 2]`: `1.0` (1 iteration, 2 calls in SciPy; 0 iterations here).
-/

open SciLeanReborn SciLeanRebornTests

/-- Bisection tests against closed forms and SciPy references; throws on failure. -/
def SciLeanRebornTests.Roots.bisectionTests : IO Unit := do
  let tol : Float := 1e-11
  -- `x² - 2` on `[1, 2]`, default config
  let r := Roots.bisection (fun x : Float => x * x - 2) 1 2
  expectNear "bisection √2 (Float.sqrt)" r.x (Float.sqrt 2) tol
  expectNear "bisection √2 (SciPy bisect)" r.x 1.4142135623724243 tol
  expectNear "bisection √2 residual" r.fx 0 1e-10
  expect "bisection √2 status" (r.status == .converged)
  expect "bisection √2 evals" (r.evals == r.iterations + 3)
  -- `x³ - 2x - 5` on `[2, 3]`
  let c := Roots.bisection (fun x : Float => x * x * x - 2 * x - 5) 2 3
  expectNear "bisection cubic (SciPy brentq)" c.x 2.094551481542327 tol
  expectNear "bisection cubic (SciPy bisect)" c.x 2.0945514815412025 tol
  expect "bisection cubic status" (c.status == .converged)
  expect "bisection cubic evals" (c.evals == c.iterations + 3)
  -- root at an endpoint
  let e := Roots.bisection (fun x : Float => x - 1) 1 2
  expect "bisection endpoint status" (e.status == .converged)
  expectNear "bisection endpoint root" e.x 1 tol
  expect "bisection endpoint evals" (e.evals == e.iterations + 3)
  -- no sign change
  let n := Roots.bisection (fun x : Float => x * x + 1) (-1) 1
  expect "bisection noBracket status" (n.status == .noBracket)
  expect "bisection noBracket iterations" (n.iterations == 0)
  expect "bisection noBracket evals" (n.evals == 2)
  -- iteration limit: five halvings leave the midpoint within `1/2^6` of `√2`
  let m := Roots.bisection (fun x : Float => x * x - 2) 1 2 { maxIter := 5 }
  expect "bisection maxIter status" (m.status == .maxIter)
  expect "bisection maxIter iterations" (m.iterations == 5)
  expect "bisection maxIter evals" (m.evals == 8)
  expect "bisection maxIter evals = iterations + 3" (m.evals == m.iterations + 3)
  expectNear "bisection maxIter error" m.x (Float.sqrt 2) (1 / 64)

/-- Brent tests against closed forms and SciPy `brentq` references; throws on failure. -/
def SciLeanRebornTests.Roots.brentTests : IO Unit := do
  let tol : Float := 1e-11
  -- `√2` on `[1, 2]`, default config; `findZero` is `brent`
  let f2 := fun x : Float => x * x - 2
  let r := Roots.brent f2 1 2
  expectNear "brent √2 (Float.sqrt)" r.x (Float.sqrt 2) tol
  expectNear "brent √2 (SciPy brentq)" r.x 1.4142135623731364 tol
  expectNear "brent √2 residual" r.fx 0 1e-10
  expect "brent √2 status" (r.status == .converged)
  expect "brent √2 evals" (r.evals == r.iterations + 2)
  let z := Roots.findZero f2 1 2
  expect "findZero = brent" (z.x == r.x && z.fx == r.fx && z.iterations == r.iterations &&
    z.evals == r.evals && z.status == r.status)
  -- Brent needs fewer evaluations than bisection (SciPy brentq: 8 function calls)
  let bis := Roots.bisection f2 1 2
  expect "brent evals < bisection evals" (r.evals < bis.evals) s!"{r.evals} vs {bis.evals}"
  -- `x³ - 2x - 5` on `[2, 3]`, `cos x - x` on `[0, 1]`, Kepler on `[0, 2]`
  let c := Roots.brent (fun x : Float => x * x * x - 2 * x - 5) 2 3
  expectNear "brent cubic (SciPy brentq)" c.x 2.094551481542327 tol
  expect "brent cubic status" (c.status == .converged)
  expect "brent cubic evals" (c.evals == c.iterations + 2)
  let k := Roots.brent (fun x : Float => Float.cos x - x) 0 1
  expectNear "brent cos x - x (SciPy brentq)" k.x 0.7390851332151559 tol
  expect "brent cos x - x status" (k.status == .converged)
  expect "brent cos x - x evals" (k.evals == k.iterations + 2)
  let e := Roots.brent (fun x : Float => x - 0.5 * Float.sin x - 1) 0 2
  expectNear "brent Kepler (SciPy brentq)" e.x 1.4987011335178484 tol
  expect "brent Kepler status" (e.status == .converged)
  expect "brent Kepler evals" (e.evals == e.iterations + 2)
  -- root at an endpoint, in either order of the endpoints
  let p := Roots.brent (fun x : Float => x - 1) 1 2
  expect "brent endpoint status" (p.status == .converged)
  expect "brent endpoint x" (p.x == 1)
  expect "brent endpoint iterations" (p.iterations == 0)
  expect "brent endpoint evals" (p.evals == 2)
  let q := Roots.brent (fun x : Float => x - 1) 2 1
  expect "brent endpoint (reversed) x" (q.x == 1 && q.status == .converged)
  -- no sign change
  let n := Roots.brent (fun x : Float => x * x + 1) (-1) 1
  expect "brent noBracket status" (n.status == .noBracket)
  expect "brent noBracket iterations" (n.iterations == 0)
  expect "brent noBracket evals" (n.evals == 2)
  -- `Examples.sqrt2` is `findZero` on `[1, 2]`
  expectNear "Examples.sqrt2" Examples.sqrt2.x (Float.sqrt 2) tol
  expect "Examples.sqrt2 status" (Examples.sqrt2.status == .converged)

/-- Runs the RootFinding tests; throws on failure. -/
def SciLeanRebornTests.Roots.run : IO Unit := do
  SciLeanRebornTests.Roots.bisectionTests
  SciLeanRebornTests.Roots.brentTests
