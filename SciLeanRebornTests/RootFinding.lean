import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check

/-!
# RootFinding tests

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

## Secant and Newton

SciPy `newton` with `tol = 1e-14` (`reference/plan_values.py`); with `fprime` it is Newton, with
`x1` the secant method. All the roots below are compared to `1e-11`, far above the final step size
of both methods (quadratic and superlinear convergence from these starts, default
`xtol = 0, rtol = 1e-12`).

* `x² - 2`: Newton from `1` gives `1.414213562373095`, secant from `(1, 2)` gives
  `1.4142135623730951` (`Float.sqrt 2 = 1.4142135623730951`).
* `cos x - x`: Newton from `1` and secant from `(0, 1)` both give `0.7390851332151607`.

## Newton for systems

SciPy `fsolve` with `fprime`, `xtol = 1e-14` (`reference/plan_values.py`). Damped Newton and
`fsolve` converge to the same root; the tolerance of the root tests is `1e-11`.

* Circle–line `x² + y² = 1, x = y` from `[1, 0]`: `[0.7071067811865475, 0.7071067811865475]`
  (`1/√2`).
* `x² + y² = 4, xy = 1` from `[2, 0.5]`: `[1.9318516525781366, 0.5176380902050415]`
  (`√(2 + √3)` and its inverse).
-/

open NumLean SciLeanReborn SciLeanRebornTests

/-! ## Axiom audit

The base theorems of the area depend only on the three standard axioms (no `sorryAx`). -/

/--
info: 'SciLeanReborn.Roots.bisection_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.bisection_error_le

/--
info: 'SciLeanReborn.Roots.bisection_converged' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.bisection_converged

/--
info: 'SciLeanReborn.Roots.brent_converged' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.brent_converged

/--
info: 'SciLeanReborn.Roots.brent_noBracket_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.brent_noBracket_iff

/--
info: 'SciLeanReborn.Roots.newton_fx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newton_fx

/--
info: 'SciLeanReborn.Roots.newton_eq_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newton_eq_iterate

/--
info: 'SciLeanReborn.Roots.newton_converged' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newton_converged

/--
info: 'SciLeanReborn.Roots.newtonStep_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newtonStep_quadratic

/--
info: 'SciLeanReborn.Roots.newtonSystem_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newtonSystem_step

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

/-- Secant and Newton tests against closed forms and SciPy `newton`; throws on failure. -/
def SciLeanRebornTests.Roots.openTests : IO Unit := do
  let tol : Float := 1e-11
  let f2 := fun x : Float => x * x - 2
  -- `√2` by secant from `(1, 2)` and by Newton from `1`
  let s := Roots.secant f2 1 2
  expectNear "secant √2" s.x (Float.sqrt 2) tol
  expectNear "secant √2 (SciPy newton)" s.x 1.4142135623730951 tol
  expect "secant √2 status" (s.status == .converged)
  expect "secant √2 evals" (s.evals == s.iterations + 2)
  expect "secant √2 fx" (s.fx == f2 s.x)
  let n := Roots.newton (fun x : Float => (x * x - 2, 2 * x)) 1
  expectNear "newton √2" n.x (Float.sqrt 2) tol
  expectNear "newton √2 (SciPy newton)" n.x 1.414213562373095 tol
  expect "newton √2 status" (n.status == .converged)
  expect "newton √2 evals" (n.evals == n.iterations + 1)
  expect "newton √2 fx" (n.fx == f2 n.x)
  let e := Examples.sqrt2Newton
  expectNear "Examples.sqrt2Newton" e.x (Float.sqrt 2) tol
  expect "Examples.sqrt2Newton status" (e.status == .converged)
  -- `cos x - x`
  let g := fun x : Float => Float.cos x - x
  let gs := Roots.secant g 0 1
  expectNear "secant cos x - x (SciPy newton)" gs.x 0.7390851332151607 tol
  expect "secant cos x - x status" (gs.status == .converged)
  expect "secant cos x - x evals" (gs.evals == gs.iterations + 2)
  let gn := Roots.newton (fun x : Float => (Float.cos x - x, -Float.sin x - 1)) 1
  expectNear "newton cos x - x (SciPy newton)" gn.x 0.7390851332151607 tol
  expect "newton cos x - x status" (gn.status == .converged)
  expect "newton cos x - x evals" (gn.evals == gn.iterations + 1)
  -- Newton from a bad start: `x³ - 2x + 2` from `0` cycles `0 ↔ 1` exactly
  let cyc := Roots.newton (fun x : Float => (x * x * x - 2 * x + 2, 3 * x * x - 2)) 0
  expect "newton cycle status" (cyc.status == .maxIter)
  expect "newton cycle iterations" (cyc.iterations == 100)
  expect "newton cycle evals" (cyc.evals == 101)
  expect "newton cycle x" (cyc.x == 0 || cyc.x == 1) s!"x = {cyc.x}"
  -- singular: zero derivative at the start, and equal values for the secant
  let sg := Roots.newton (fun x : Float => (x * x - 2, 2 * x)) 0
  expect "newton singular status" (sg.status == .singular)
  expect "newton singular iterations" (sg.iterations == 0)
  expect "newton singular evals" (sg.evals == 1)
  expect "newton singular x" (sg.x == 0 && sg.fx == -2)
  let sc := Roots.secant (fun _ : Float => 1) 0 1
  expect "secant singular status" (sc.status == .singular)
  expect "secant singular iterations" (sc.iterations == 0)
  expect "secant singular evals" (sc.evals == 2)
  -- tolerances off, `maxIter = 3`: the third Newton iterate of `x² - 2` from `1`, by hand
  let step := fun x : Float => x - (x * x - 2) / (2 * x)
  let x3 := step (step (step 1))
  let t := Roots.newton (fun x : Float => (x * x - 2, 2 * x)) 1
    { xtol := 0, rtol := 0, ftol := 0, maxIter := 3 }
  expect "newton 3 iterations status" (t.status == .maxIter)
  expect "newton 3 iterations x" (t.x == x3) s!"{t.x} vs {x3}"
  expect "newton 3 iterations fx" (t.fx == x3 * x3 - 2)
  expect "newton 3 iterations count" (t.iterations == 3 && t.evals == 4)

/-- Damped Newton for systems against closed forms and SciPy `fsolve`; throws on failure. -/
def SciLeanRebornTests.Roots.systemTests : IO Unit := do
  let tol : Float := 1e-11
  let circle : Float^[2] → Float^[2] × Float^[2, 2] := fun x =>
    (⊞[x[0] * x[0] + x[1] * x[1] - 1, x[0] - x[1]],
     Tensor.ofFn fun ij : Fin 2 × Fin 2 =>
       match ij with
       | (0, 0) => 2 * x[0] | (0, 1) => 2 * x[1]
       | (1, 0) => 1        | (1, 1) => -1)
  -- circle–line from `[1, 0]`: `(1/√2, 1/√2)`
  let r := Roots.newtonSystem circle ⊞[1.0, 0.0]
  let s2 := 1 / Float.sqrt 2
  expect "newtonSystem circle–line status" (r.status == .converged)
  expectNear "newtonSystem circle–line x" r.x[(0 : Fin 2)] s2 tol
  expectNear "newtonSystem circle–line y" r.x[(1 : Fin 2)] s2 tol
  expectNear "newtonSystem circle–line x (SciPy fsolve)" r.x[(0 : Fin 2)] 0.7071067811865475 tol
  expect "newtonSystem circle–line evals ≥ iterations + 1" (r.evals ≥ r.iterations + 1)
  expect "newtonSystem circle–line fx"
    (r.fx[(0 : Fin 2)] == (circle r.x).1[(0 : Fin 2)] &&
      r.fx[(1 : Fin 2)] == (circle r.x).1[(1 : Fin 2)])
  let e := Examples.circleLine
  expect "Examples.circleLine status" (e.status == .converged)
  expectNear "Examples.circleLine x" e.x[(0 : Fin 2)] s2 tol
  expectNear "Examples.circleLine y" e.x[(1 : Fin 2)] s2 tol
  -- `x² + y² = 4, xy = 1` from `[2, 0.5]`
  let two : Float^[2] → Float^[2] × Float^[2, 2] := fun x =>
    (⊞[x[0] * x[0] + x[1] * x[1] - 4, x[0] * x[1] - 1],
     Tensor.ofFn fun ij : Fin 2 × Fin 2 =>
       match ij with
       | (0, 0) => 2 * x[0] | (0, 1) => 2 * x[1]
       | (1, 0) => x[1]     | (1, 1) => x[0])
  let q := Roots.newtonSystem two ⊞[2.0, 0.5]
  expect "newtonSystem x²+y²=4 status" (q.status == .converged)
  expectNear "newtonSystem x²+y²=4 x (SciPy fsolve)" q.x[(0 : Fin 2)] 1.9318516525781366 tol
  expectNear "newtonSystem x²+y²=4 y (SciPy fsolve)" q.x[(1 : Fin 2)] 0.5176380902050415 tol
  expect "newtonSystem x²+y²=4 evals ≥ iterations + 1" (q.evals ≥ q.iterations + 1)
  -- singular Jacobian at `[0, 0]`
  let sg := Roots.newtonSystem circle ⊞[0.0, 0.0]
  expect "newtonSystem singular status" (sg.status == .singular)
  expect "newtonSystem singular iterations" (sg.iterations == 0)
  expect "newtonSystem singular evals" (sg.evals == 1)
  expect "newtonSystem singular x" (sg.x[(0 : Fin 2)] == 0 && sg.x[(1 : Fin 2)] == 0)
  expect "newtonSystem singular fx" (sg.fx[(0 : Fin 2)] == -1 && sg.fx[(1 : Fin 2)] == 0)
  -- `maxDamping = 0`: every trial is the full step, one `fjac` call each
  let u := Roots.newtonSystem circle ⊞[1.0, 0.0] {} 0
  expect "newtonSystem undamped status" (u.status == .converged)
  expectNear "newtonSystem undamped x" u.x[(0 : Fin 2)] s2 tol
  expectNear "newtonSystem undamped y" u.x[(1 : Fin 2)] s2 tol
  expect "newtonSystem undamped evals" (u.evals == u.iterations + 1)
  -- iteration limit
  let m := Roots.newtonSystem circle ⊞[1.0, 0.0] { maxIter := 1 }
  expect "newtonSystem maxIter status" (m.status == .maxIter)
  expect "newtonSystem maxIter iterations" (m.iterations == 1)

/-! ## Newton–Krylov: call shapes on a general `X`

`newtonKrylov` and `newtonKrylovInPlace` take a general `X` (`AddGroupOps`, `SMul R`, `Axpy`,
`Inner R`, `RNorm`, `CopyInto`); the body of `newtonKrylovInPlace` is `sorry` until the stiff ODE
plan's Phase 2, so there are no run-time tests, only the call shapes at `Float^[n]`,
`Float^[I] × Float^[J]`, `Float^[I, J]` and `Complex64^[I]` over `Float`, and the instances of the
equality `newtonKrylovInPlace_eq`. `Config.ofDim n` is the former default inner limit `10 n`. -/

section NewtonKrylovCalls

open SciLeanReborn.Roots

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

example : (NewtonKrylov.Config.ofDim 20 : NewtonKrylov.Config Float).innerMaxIter = 200 := rfl
example : (({} : NewtonKrylov.Config Float)).innerMaxIter = 100 := rfl

example (F : Float^[20] → Float^[20]) (x0 : Float^[20]) : NewtonKrylov.Result Float (Float^[20]) :=
  newtonKrylov F x0
example (F : Float^[20] → Float^[20]) (J : Float^[20] → Float^[20] → Float^[20])
    (x0 : Float^[20]) : NewtonKrylov.Result Float (Float^[20]) :=
  newtonKrylov F x0 (some J) { ftol := 1e-10, innerMaxIter := 200 }
example (F : Float^[20] → Float^[20]) (M : Float^[20] → Float^[20]) (x0 : Float^[20]) :
    NewtonKrylov.Result Float (Float^[20]) :=
  newtonKrylov F x0 none { NewtonKrylov.Config.ofDim 20 with ftol := 1e-10 } M
example (F : Float^[20] → Float^[20] → Float^[20])
    (jvp : Float^[20] → Float^[20] → Float^[20] → Float^[20]) (x0 : Float^[20]) :
    NewtonKrylov.Result Float (Float^[20]) :=
  newtonKrylovInPlace F x0 (some jvp) { rtol := 1e-8 } (fun r _ => r)
example (n : ℕ) (F : Float^[n] → Float^[n]) (x0 : Float^[n]) :
    NewtonKrylov.Result Float (Float^[n]) :=
  newtonKrylov F x0 none (NewtonKrylov.Config.ofDim n)

example (F : Float^[I] × Float^[J] → Float^[I] × Float^[J]) (x0 : Float^[I] × Float^[J]) :
    NewtonKrylov.Result Float (Float^[I] × Float^[J]) :=
  newtonKrylov F x0 none (NewtonKrylov.Config.ofDim (nI + nJ))
example (F : Float^[I] × Float^[J] → Float^[I] × Float^[J] → Float^[I] × Float^[J])
    (jvp : Float^[I] × Float^[J] → Float^[I] × Float^[J] → Float^[I] × Float^[J] →
      Float^[I] × Float^[J]) (x0 : Float^[I] × Float^[J]) :
    NewtonKrylov.Result Float (Float^[I] × Float^[J]) :=
  newtonKrylovInPlace F x0 (some jvp) (NewtonKrylov.Config.ofDim (nI + nJ))

example (F : Float^[I, J] → Float^[I, J]) (x0 : Float^[I, J]) :
    NewtonKrylov.Result Float (Float^[I, J]) :=
  newtonKrylov F x0 none (NewtonKrylov.Config.ofDim (nI * nJ))
example (F : Complex64^[I] → Complex64^[I]) (x0 : Complex64^[I]) :
    NewtonKrylov.Result Float (Complex64^[I]) :=
  newtonKrylov F x0 none (NewtonKrylov.Config.ofDim nI)

/-- `newtonKrylovInPlace_eq` at `ℝ^[I]`. -/
example (F : ℝ^[I] → ℝ^[I] → ℝ^[I]) (Fp : ℝ^[I] → ℝ^[I]) (hF : ∀ x y, F x y = Fp x)
    (x0 : ℝ^[I]) (cfg : NewtonKrylov.Config ℝ) :
    newtonKrylovInPlace F x0 none cfg = newtonKrylov Fp x0 none cfg :=
  newtonKrylovInPlace_eq F Fp hF none none rfl (fun r _ => r) (fun r => r) (fun _ _ => rfl) x0 cfg

/-- `newtonKrylovInPlace_eq` at the product `ℝ^[I] × ℝ^[J]`. -/
example (F : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (Fp : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J])
    (hF : ∀ x y, F x y = Fp x) (x0 : ℝ^[I] × ℝ^[J]) (cfg : NewtonKrylov.Config ℝ) :
    newtonKrylovInPlace F x0 none cfg = newtonKrylov Fp x0 none cfg :=
  newtonKrylovInPlace_eq F Fp hF none none rfl (fun r _ => r) (fun r => r) (fun _ _ => rfl) x0 cfg

end NewtonKrylovCalls

/-! ## Newton–Krylov: the statements on a general `X`

`newtonKrylov_fx`, `_residualNorm`, `_converged` and `_residual_le` are stated at a general `X` with
the library's mixins and `RNorm.rnorm`; `_first_step` and `_local_convergence` at the Krylov recipe
(`[NormedAddCommGroup X] [NormedSpace ℝ X] [Inner ℝ X] [AdjointSpace ℝ X] [Axpy ℝ X]
[LawfulAxpy ℝ X]`, `[CopyInto X] [LawfulCopyInto X]`, the norm `norm₂ ℝ`) with the agreement
hypothesis `hnorm : ∀ v, RNorm.rnorm v = norm₂ ℝ v`. At `ℝ^[I]`, `rnorm = ‖·‖ = norm₂`
(`rnorm_eq_norm_tensor`, `norm₂_eq_norm`) and `Module.finrank ℝ (ℝ^[I]) = nI`
(`finrank_tensor_real`), so the former statements with `‖·‖` follow; at the product `ℝ^[I] × ℝ^[J]`
`hnorm` is NumLean's `requiv_rnorm_prod_eq_norm₂`. The axioms are checked at the end (`sorryAx` is
expected: the proofs, and the body of `newtonKrylovInPlace` that `newtonKrylovInPlace_eq` mentions, are the stiff plan's Phase 2). -/

section NewtonKrylovSpec

open SciLeanReborn.Roots
open SciLeanReborn.Spec.LinearAlgebra (rnorm_eq_norm_tensor finrank_tensor_real)

variable {I J : Type} {nI nJ : ℕ} [IndexType I nI] [IndexType J nJ]

theorem hnorm_tensor (v : ℝ^[I]) : RNorm.rnorm v = norm₂ ℝ v := by
  rw [rnorm_eq_norm_tensor, norm₂_eq_norm]

theorem rnorm_nonneg_tensor (v : ℝ^[I]) : 0 ≤ RNorm.rnorm v := by
  rw [rnorm_eq_norm_tensor]; exact norm_nonneg v

theorem hnorm_prod (v : ℝ^[I] × ℝ^[J]) : RNorm.rnorm v = norm₂ ℝ v :=
  requiv_rnorm_prod_eq_norm₂ (𝕜 := ℝ)
    (fun a => by
      rw [← norm₂_sq_eq_re_inner, Tensor.requiv_rnorm_eq_norm₂ (K := ℝ)])
    (fun b => by
      rw [← norm₂_sq_eq_re_inner, Tensor.requiv_rnorm_eq_norm₂ (K := ℝ)]) v

theorem rnorm_nonneg_prod (v : ℝ^[I] × ℝ^[J]) : 0 ≤ RNorm.rnorm v := by
  rw [hnorm_prod]; exact norm₂_nonneg v

/-! The former `ℝ^[I]` statements, with `‖·‖`. -/

example (F : ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) (jvp : Option (ℝ^[I] → ℝ^[I] → ℝ^[I]))
    (cfg : NewtonKrylov.Config ℝ) (M : ℝ^[I] → ℝ^[I]) :
    (newtonKrylov F x0 jvp cfg M).fx = F (newtonKrylov F x0 jvp cfg M).x :=
  newtonKrylov_fx F x0 jvp cfg M

example (F : ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) (jvp : Option (ℝ^[I] → ℝ^[I] → ℝ^[I]))
    (cfg : NewtonKrylov.Config ℝ) (M : ℝ^[I] → ℝ^[I]) :
    (newtonKrylov F x0 jvp cfg M).residualNorm = ‖F (newtonKrylov F x0 jvp cfg M).x‖ := by
  rw [← rnorm_eq_norm_tensor]
  exact newtonKrylov_residualNorm F x0 jvp cfg M

example (F : ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) (jvp : Option (ℝ^[I] → ℝ^[I] → ℝ^[I]))
    (cfg : NewtonKrylov.Config ℝ) (M : ℝ^[I] → ℝ^[I]) (hx : cfg.xtol = 0)
    (h : (newtonKrylov F x0 jvp cfg M).status = .converged) :
    ‖F (newtonKrylov F x0 jvp cfg M).x‖ ≤ max cfg.ftol (cfg.rtol * ‖F x0‖) := by
  simp only [← rnorm_eq_norm_tensor]
  exact newtonKrylov_converged F x0 jvp cfg M hx h

example (F : ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) (jvp : Option (ℝ^[I] → ℝ^[I] → ℝ^[I]))
    (cfg : NewtonKrylov.Config ℝ) (M : ℝ^[I] → ℝ^[I]) (h1 : cfg.eta0 ≤ 1) (h2 : cfg.etaMax ≤ 1)
    (h3 : 0 ≤ cfg.decrease) :
    ‖F (newtonKrylov F x0 jvp cfg M).x‖ ≤ ‖F x0‖ := by
  simp only [← rnorm_eq_norm_tensor]
  exact newtonKrylov_residual_le rnorm_nonneg_tensor F x0 jvp cfg M h1 h2 h3

/-- The former `first_step`: the conclusion with `IsInexactNewtonStep`. -/
example (F : ℝ^[I] → ℝ^[I]) (x0 : ℝ^[I]) (cfg : NewtonKrylov.Config ℝ) (hmax : cfg.maxIter = 1)
    (hit : 0 < (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) cfg).iterations)
    (res : LinearAlgebra.Result ℝ (ℝ^[I]))
    (hres : res = LinearAlgebra.gmres (K := ℝ) (fun v => fderiv ℝ F x0 v) (-F x0) 0
      { rtol := cfg.eta0, atol := 0, maxIter := cfg.innerMaxIter } (fun r => r) cfg.restart)
    (hconv : res.converged = true) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) cfg).x = x0 + lam • res.x ∧
      ‖F x0 + fderiv ℝ F x0 res.x‖ ≤ cfg.eta0 * ‖F x0‖ := by
  obtain ⟨lam, h0, h1, hx, h⟩ := newtonKrylov_first_step hnorm_tensor F x0 cfg hmax hit res hres hconv
  rw [norm₂_eq_norm, norm₂_eq_norm] at h
  exact ⟨lam, h0, h1, hx, h⟩

/-- The former `local_convergence`, with `‖·‖` and `nI`. -/
example (F : ℝ^[I] → ℝ^[I]) (hF : ContDiff ℝ 1 F) (xs : ℝ^[I])
    (A : ℝ^[I] ≃L[ℝ] ℝ^[I]) (hA : (A : ℝ^[I] →L[ℝ] ℝ^[I]) = fderiv ℝ F xs) (h0 : F xs = 0)
    (cfg : NewtonKrylov.Config ℝ) (hf : cfg.ftol = 0) (hr : cfg.rtol = 0) (hx : cfg.xtol = 0)
    (he : 0 ≤ cfg.eta0 ∧ cfg.eta0 ≤ cfg.etaMax) (hm : 0 ≤ cfg.etaMax ∧ cfg.etaMax < 1)
    (hg : 0 ≤ cfg.gamma) (hc : 0 ≤ cfg.decrease ∧ cfg.decrease < 1)
    (hre : cfg.restart = 0) (hin : nI ≤ cfg.innerMaxIter) :
    ∃ ε > 0, ∀ x0 : ℝ^[I], ‖x0 - xs‖ < ε →
      Filter.Tendsto (fun N : ℕ =>
        (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) { cfg with maxIter := N }).x)
        Filter.atTop (nhds xs) := by
  obtain ⟨ε, hε, h⟩ := newtonKrylov_local_convergence hnorm_tensor F hF xs A hA h0 cfg hf hr hx he
    hm hg hc hre (by rw [finrank_tensor_real]; exact hin)
  exact ⟨ε, hε, fun x0 hx0 => h x0 (by rwa [norm₂_eq_norm])⟩

/-! The product `ℝ^[I] × ℝ^[J]`: the max norm as topology, the L2 `rnorm` and `norm₂`. -/

example (F : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (x0 : ℝ^[I] × ℝ^[J])
    (jvp : Option (ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]))
    (cfg : NewtonKrylov.Config ℝ) (M : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) :
    (newtonKrylov F x0 jvp cfg M).fx = F (newtonKrylov F x0 jvp cfg M).x :=
  newtonKrylov_fx F x0 jvp cfg M

example (F : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (x0 : ℝ^[I] × ℝ^[J])
    (jvp : Option (ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]))
    (cfg : NewtonKrylov.Config ℝ) (M : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) :
    (newtonKrylov F x0 jvp cfg M).residualNorm =
      RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) :=
  newtonKrylov_residualNorm F x0 jvp cfg M

example (F : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (x0 : ℝ^[I] × ℝ^[J])
    (jvp : Option (ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]))
    (cfg : NewtonKrylov.Config ℝ) (M : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (hx : cfg.xtol = 0)
    (h : (newtonKrylov F x0 jvp cfg M).status = .converged) :
    RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) ≤
      max cfg.ftol (cfg.rtol * RNorm.rnorm (F x0)) :=
  newtonKrylov_converged F x0 jvp cfg M hx h

example (F : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (x0 : ℝ^[I] × ℝ^[J])
    (jvp : Option (ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]))
    (cfg : NewtonKrylov.Config ℝ) (M : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (h1 : cfg.eta0 ≤ 1)
    (h2 : cfg.etaMax ≤ 1) (h3 : 0 ≤ cfg.decrease) :
    RNorm.rnorm (F (newtonKrylov F x0 jvp cfg M).x) ≤ RNorm.rnorm (F x0) :=
  newtonKrylov_residual_le rnorm_nonneg_prod F x0 jvp cfg M h1 h2 h3

example (F : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (x0 : ℝ^[I] × ℝ^[J]) (cfg : NewtonKrylov.Config ℝ)
    (hmax : cfg.maxIter = 1)
    (hit : 0 < (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) cfg).iterations)
    (res : LinearAlgebra.Result ℝ (ℝ^[I] × ℝ^[J]))
    (hres : res = LinearAlgebra.gmres (K := ℝ) (fun v => fderiv ℝ F x0 v) (-F x0) 0
      { rtol := cfg.eta0, atol := 0, maxIter := cfg.innerMaxIter } (fun r => r) cfg.restart)
    (hconv : res.converged = true) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧
      (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) cfg).x = x0 + lam • res.x ∧
      norm₂ ℝ (F x0 + fderiv ℝ F x0 res.x) ≤ cfg.eta0 * norm₂ ℝ (F x0) :=
  newtonKrylov_first_step hnorm_prod F x0 cfg hmax hit res hres hconv

/-- At the product the inner limit is `nI + nJ` (`finrank`). -/
example (F : ℝ^[I] × ℝ^[J] → ℝ^[I] × ℝ^[J]) (hF : ContDiff ℝ 1 F) (xs : ℝ^[I] × ℝ^[J])
    (A : (ℝ^[I] × ℝ^[J]) ≃L[ℝ] (ℝ^[I] × ℝ^[J]))
    (hA : (A : (ℝ^[I] × ℝ^[J]) →L[ℝ] (ℝ^[I] × ℝ^[J])) = fderiv ℝ F xs) (h0 : F xs = 0)
    (cfg : NewtonKrylov.Config ℝ) (hf : cfg.ftol = 0) (hr : cfg.rtol = 0) (hx : cfg.xtol = 0)
    (he : 0 ≤ cfg.eta0 ∧ cfg.eta0 ≤ cfg.etaMax) (hm : 0 ≤ cfg.etaMax ∧ cfg.etaMax < 1)
    (hg : 0 ≤ cfg.gamma) (hc : 0 ≤ cfg.decrease ∧ cfg.decrease < 1)
    (hre : cfg.restart = 0) (hin : nI + nJ ≤ cfg.innerMaxIter) :
    ∃ ε > 0, ∀ x0 : ℝ^[I] × ℝ^[J], norm₂ ℝ (x0 - xs) < ε →
      Filter.Tendsto (fun N : ℕ =>
        (newtonKrylov F x0 (some fun x v => fderiv ℝ F x v) { cfg with maxIter := N }).x)
        Filter.atTop (nhds xs) :=
  newtonKrylov_local_convergence hnorm_prod F hF xs A hA h0 cfg hf hr hx he hm hg hc hre
    (by rw [Module.finrank_prod, finrank_tensor_real, finrank_tensor_real]; exact hin)

/-! The axioms: `sorryAx` for the statements whose proofs are the stiff plan's Phase 2. -/

/--
info: 'SciLeanReborn.Roots.newtonKrylov_fx' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newtonKrylov_fx

/--
info: 'SciLeanReborn.Roots.newtonKrylov_residualNorm' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newtonKrylov_residualNorm

/--
info: 'SciLeanReborn.Roots.newtonKrylov_converged' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newtonKrylov_converged

/--
info: 'SciLeanReborn.Roots.newtonKrylov_residual_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newtonKrylov_residual_le

/--
info: 'SciLeanReborn.Roots.newtonKrylov_first_step' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newtonKrylov_first_step

/--
info: 'SciLeanReborn.Roots.newtonKrylov_local_convergence' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newtonKrylov_local_convergence

/--
info: 'SciLeanReborn.Roots.newtonKrylovInPlace_eq' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.Roots.newtonKrylovInPlace_eq
end NewtonKrylovSpec

/-- Runs the RootFinding tests; throws on failure. -/
def SciLeanRebornTests.Roots.run : IO Unit := do
  SciLeanRebornTests.Roots.bisectionTests
  SciLeanRebornTests.Roots.brentTests
  SciLeanRebornTests.Roots.openTests
  SciLeanRebornTests.Roots.systemTests
