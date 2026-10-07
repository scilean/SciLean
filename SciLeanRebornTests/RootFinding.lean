import SciLeanReborn
import SciLeanRebornTests.Check

/-!
# RootFinding tests

Entry points still to test: `Roots.findZero`, `Roots.brent`, `Roots.secant`, `Roots.newton`,
`Roots.newtonSystem`. References: SciPy `brentq`, `newton`, `fsolve`.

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

/-- Runs the RootFinding tests; throws on failure. -/
def SciLeanRebornTests.Roots.run : IO Unit := do
  SciLeanRebornTests.Roots.bisectionTests
