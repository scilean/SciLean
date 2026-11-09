import SciLean
import SciLeanTests.Check

/-! Run-time tests for `NaN` and infinite values at `Float`: a non-finite value must not be reported
as a result it is not, such as an exact root. -/

namespace SciLeanTests.NonFinite

open NumLean SciLean SciLeanTests

/-- `brent` does not take a `NaN` value for an exact root. `sqrt x - 1` is `NaN` for `x < 0`. -/
def testBrent : IO Unit := do
  let sq := fun x : Float => Float.sqrt x - 1
  let r := Roots.brent sq (-1) 4
  expect "brent NaN end" (r.status == .noBracket) s!"x = {r.x}, status = {repr r.status}"
  let b := Roots.bisection sq (-1) 4
  expect "bisection NaN end" (b.status == .noBracket) s!"x = {b.x}, status = {repr b.status}"
  -- `NaN` only inside the bracket: no end is `NaN`, so it must not end with a `NaN` "root".
  let g := fun x : Float => if 1 < x && x < 2 then 0.0 / 0.0 else x - 1.5
  let i := Roots.brent g 0 4
  expect "brent NaN inside" (!(i.status == .converged && i.fx.isNaN))
    s!"x = {i.x}, fx = {i.fx}, status = {repr i.status}"
  -- An exact root is still found at once.
  let z := Roots.brent (fun x : Float => x) 0 1
  expect "brent exact root" (z.status == .converged && z.x == 0) s!"x = {z.x}"

/-- `integrate` does not take a `NaN` end for an empty interval. -/
def testIntegrate : IO Unit := do
  let nan : Float := 0.0 / 0.0
  let r : Quad.Result Float Float := Quad.integrate (fun x => x) nan 1
  expect "integrate NaN end" (r.status != .converged || r.value.isNaN)
    s!"value = {r.value}, subintervals = {r.subintervals}"
  let e : Quad.Result Float Float := Quad.integrate (fun x => x) 1 1
  expect "integrate empty interval" (e.status == .converged && e.value == 0) s!"{e.value}"

/-- A `NaN` point is not a node of a Lagrange interpolant. -/
def testLagrange : IO Unit := do
  let nan : Float := 0.0 / 0.0
  let p := Interp.interp1D .lagrange ⊞[0.0, 1.0, 2.0] ⊞[1.0, 2.0, 3.0]
  expect "lagrange NaN point" (p.eval nan).isNaN s!"{p.eval nan}"
  expectNear "lagrange at a node" (p.eval 1) 2 0

/-- The step factor shrinks for a `NaN` error, and an exact step still grows. -/
def testStepFactor : IO Unit := do
  let nan : Float := 0.0 / 0.0
  let c : Impl.ODE.Controller Float := Impl.ODE.Controller.ofOrder 4
  expectNear "stepFactor NaN" (Impl.ODE.stepFactor c false nan) 0.2 0
  expectNear "stepFactor exact" (Impl.ODE.stepFactor c false 0) 10 0

/-- A first step that leaves the domain of `f` recovers: `y' = -√y` from `1` has the solution
`(1 - t/2)²`, and a first step of `1.9` makes `y` negative at a later stage. -/
def testOdeRecovers : IO Unit := do
  let f := fun (_ : Float) (x : Float^[1]) => (⊞[-Float.sqrt x[0]] : Float^[1])
  let r := ODE.solve f 0 1.9 ⊞[1.0] .dopri5 { rtol := 1e-8, atol := 1e-10, initStep := 1.9 }
  expect "ode recovers status" (r.status == .success) s!"steps = {r.steps}"
  expectNear "ode recovers value" r.x[0] 0.0025 1e-6
  let g := fun (_ : Float) (_ : Float^[1]) => (⊞[0.0 / 0.0] : Float^[1])
  -- `NaN` from the start makes the automatic first step `NaN`, which stops at once.
  let s := ODE.solve g 0 1 ⊞[1.0] .dopri5
  expect "ode always NaN" (s.status == .stepTooSmall && s.evals < 10)
    s!"status = {repr s.status}, evals = {s.evals}"
  -- A given first step shrinks until `minStep`, or else until the budget.
  let m := ODE.solve g 0 1 ⊞[1.0] .dopri5 { initStep := 0.1, minStep := 1e-10 }
  expect "ode NaN minStep" (m.status == .stepTooSmall && m.steps == 0) s!"{repr m.status}"
  let n := ODE.solve g 0 1 ⊞[1.0] .dopri5 { initStep := 0.1, maxSteps := 50 }
  expect "ode NaN budget" (n.status == .maxSteps && n.steps == 0) s!"{repr n.status}"

/-- `Cholesky.factor` returns `none` for a `NaN` pivot, as `LU.factor` does. -/
def testCholesky : IO Unit := do
  let nan : Float := 0.0 / 0.0
  let a : Float^[2, 2] := ⊞[[nan, 0.0], [0.0, 1.0]]
  expect "cholesky NaN" (LinearAlgebra.Cholesky.factor a).isNone
  expect "lu NaN" (LinearAlgebra.LU.factor a).isNone
  let b : Float^[2, 2] := ⊞[[4.0, 0.0], [0.0, 1.0]]
  expect "cholesky regular" (LinearAlgebra.Cholesky.factor b).isSome

/-- `derivative` does not report `converged` for a first quotient that is not finite. -/
def testDerivative : IO Unit := do
  let inf : Float := 1.0 / 0.0
  let r := FinDiff.Derivatives.derivative (fun x : Float => if x > 1 then inf else x) 1
    FinDiff.Stencil.central2
  expect "derivative infinite" (r.status == .stepTooSmall) s!"value = {r.value}"
  let n := FinDiff.Derivatives.derivative (fun _ : Float => 0.0 / 0.0) 1 FinDiff.Stencil.central2
  expect "derivative NaN" (n.status == .stepTooSmall) s!"value = {n.value}"
  let s := FinDiff.Derivatives.derivative Float.sin 1 FinDiff.Stencil.central2
  expect "derivative regular" (s.status == .converged) s!"value = {s.value}"

def run : IO Unit := do
  testBrent
  testIntegrate
  testLagrange
  testStepFactor
  testOdeRecovers
  testCholesky
  testDerivative

end SciLeanTests.NonFinite
