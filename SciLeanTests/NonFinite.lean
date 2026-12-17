/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SciLean
import SciLeanTests.Check

/-! Run-time tests for `NaN` and infinite values at `Float`: a non-finite value must not be reported
as a result it is not, such as an exact root. -/

namespace SciLeanTests.NonFinite

open NumLean SciLean SciLeanTests

/-- The bracketing methods report `NaN` as `nonFinite`, at an end or inside the bracket, and an
infinity at one end does not hide an exact root at the other. -/
def testBracketing : IO Unit := do
  let sq := fun x : Float => Float.sqrt x - 1
  for (name, r) in [("brent", Roots.brent sq (-1) 4), ("bisection", Roots.bisection sq (-1) 4)] do
    expect s!"{name} NaN end" (r.status == .nonFinite && r.x == -1 && r.iterations == 0)
      s!"x = {r.x}, status = {repr r.status}"
  let r := Roots.brent sq 4 (-1)
  expect "brent NaN second end" (r.status == .nonFinite && r.x == -1) s!"x = {r.x}"
  let g := fun x : Float => if 1 < x && x < 2 then 0.0 / 0.0 else x - 1.5
  for (name, r) in [("brent", Roots.brent g 0 4), ("bisection", Roots.bisection g 0 4)] do
    expect s!"{name} NaN inside" (r.status == .nonFinite && r.fx.isNaN)
      s!"x = {r.x}, fx = {r.fx}, status = {repr r.status}"
  let inf : Float := 1.0 / 0.0
  let e := Roots.brent (fun x : Float => if x == 0 then inf else 1 - x) 0 1
  expect "brent infinity and exact root" (e.status == .converged && e.x == 1)
    s!"x = {e.x}, status = {repr e.status}"
  let z := Roots.brent (fun x : Float => x) 0 1
  expect "brent exact root" (z.status == .converged && z.x == 0) s!"x = {z.x}"
  let n := Roots.brent (fun x : Float => x ^ 2 + 1) 0 1
  expect "brent no bracket" (n.status == .noBracket) s!"{repr n.status}"

/-- `integrate` does not take a `NaN` end for an empty interval. -/
def testIntegrate : IO Unit := do
  let nan : Float := 0.0 / 0.0
  let r : Quad.Result Float Float := Quad.integrate (fun x => x) nan 1
  expect "integrate NaN end" (r.status == .maxSubintervals && r.value.isNaN)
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
  expect "ode always NaN" (s.status == .nonFinite && s.evals < 10)
    s!"status = {repr s.status}, evals = {s.evals}"
  -- A given first step shrinks until `minStep`, or until it reaches `0`, or until the budget.
  let z := ODE.solve g 0 1 ⊞[1.0] .dopri5 { initStep := 0.1 }
  expect "ode NaN reaches 0" (z.status == .stepTooSmall && z.steps == 0)
    s!"status = {repr z.status}, steps = {z.steps}"
  -- Finite at the start, but every step leaves the domain: no accepted step at the same time.
  let w := fun (_ : Float) (x : Float^[1]) =>
    (if x[0] < 0 then ⊞[0.0 / 0.0] else ⊞[-1.0] : Float^[1])
  let d := ODE.solve w 0 1 ⊞[0.0] .dopri5 { initStep := 0.1 }
  expect "ode no duplicate nodes" (d.status == .stepTooSmall && d.steps == 0 && d.ts.size == 1)
    s!"status = {repr d.status}, steps = {d.steps}, nodes = {d.ts.size}"
  -- `NaN` times are not an empty interval.
  let nan : Float := 0.0 / 0.0
  let h := fun (_ : Float) (x : Float^[1]) => (⊞[-x[0]] : Float^[1])
  for (name, t0, t1) in [("t0", nan, 1.0), ("t1", 0.0, nan)] do
    let r := ODE.solve h t0 t1 ⊞[1.0] .dopri5
    expect s!"ode NaN {name}" (r.status == .nonFinite) s!"{repr r.status}"
    let i := ODE.solve h t0 t1 ⊞[1.0] .dopri5 { initStep := 0.1 }
    expect s!"ode NaN {name}, given step" (i.status == .nonFinite && i.steps == 0)
      s!"{repr i.status}"
    let f := ODE.solveFinal h t0 t1 ⊞[1.0] .dopri5
    expect s!"ode final NaN {name}" (f.status == .nonFinite) s!"{repr f.status}"
  -- A `NaN` first step.
  let ns := ODE.solve h 0 1 ⊞[1.0] .dopri5 { initStep := nan }
  expect "ode NaN initStep" (ns.status == .nonFinite) s!"{repr ns.status}"
  -- A healthy large state with an empty interval and the `normwise` norm, and tolerances no step
  -- can pass, are not reported as non-finite.
  let e1 := ODE.solve (fun _ (x : Float^[2]) => x) 1 1 ⊞[1e200, 1.0] .dopri5 {}
    ODE.ErrorNorm.normwise
  expect "ode empty interval, large state" (e1.status == .success) s!"{repr e1.status}"
  let e2 := ODE.solve h 0 1 ⊞[1.0] .dopri5 { rtol := 0, atol := 0, initStep := 0.1 }
  expect "ode zero tolerances" (e2.status == .stepTooSmall) s!"{repr e2.status}"
  -- A probe that returns infinity starts small too, as one that returns `NaN` does.
  for (name, bad) in [("NaN", 0.0 / 0.0), ("inf", 1.0 / 0.0)] do
    let b := fun (_ : Float) (x : Float^[1]) =>
      (if x[0] < 0.995 then ⊞[bad] else ⊞[-Float.sqrt (x[0] - 0.995)] : Float^[1])
    let br := ODE.solve b 0 0.1 ⊞[1.0] .dopri5
    expect s!"ode probe returns {name}" (br.status == .success)
      s!"status = {repr br.status}, steps = {br.steps}"
  -- The probe of the automatic first step can leave the domain although `f` is finite at the start.
  let p := fun (_ : Float) (x : Float^[40000]) => (Tensor.ofFn fun i : Fin 40000 =>
    if x[(0 : Fin 40000)] < 0 then 0.0 / 0.0
    else if i.val == 0 then -Float.sqrt x[(0 : Fin 40000)] else 0.0 : Float^[40000])
  let q := ODE.solveFinal p 0 1.9 (Tensor.ofFn fun _ : Fin 40000 => 1.0) .dopri5
  expect "ode probe left the domain" (q.status == .success) s!"status = {repr q.status}"
  let m := ODE.solve g 0 1 ⊞[1.0] .dopri5 { initStep := 0.1, minStep := 1e-10 }
  expect "ode NaN minStep" (m.status == .stepTooSmall && m.steps == 0) s!"{repr m.status}"
  let n := ODE.solve g 0 1 ⊞[1.0] .dopri5 { initStep := 0.1, maxSteps := 50 }
  expect "ode NaN budget" (n.status == .maxSteps && n.steps == 0) s!"{repr n.status}"

/-- The fixed-step solvers report a final state that is not finite, and no steps towards `t1`. -/
def testOdeFixed : IO Unit := do
  let g := fun (_ : Float) (_ : Float^[1]) => (⊞[0.0 / 0.0] : Float^[1])
  let h := fun (_ : Float) (x : Float^[1]) => (⊞[-x[0]] : Float^[1])
  let gIn := fun (_ : Float) (_ _ : Float^[1]) => (⊞[0.0 / 0.0] : Float^[1])
  expect "fixed NaN" ((ODE.solveFixed g 0 1 ⊞[1.0] 10).status == .nonFinite)
  expect "fixed final NaN" ((ODE.solveFixedFinal g 0 1 ⊞[1.0] 10).status == .nonFinite)
  expect "fixed in place NaN" ((ODE.solveFixedFinalInPlace gIn 0 1 ⊞[1.0] 10).status == .nonFinite)
  expect "fixed regular" ((ODE.solveFixed h 0 1 ⊞[1.0] 10).status == .success)
  expect "fixed no steps" ((ODE.solveFixed h 0 1 ⊞[1.0] 0).status == .maxSteps)
  expect "fixed no steps, empty interval" ((ODE.solveFixed h 1 1 ⊞[1.0] 0).status == .success)
  -- With no steps a `NaN` time is not an empty interval, and a `NaN` state is still reported.
  let nan : Float := 0.0 / 0.0
  expect "fixed no steps, NaN t1" ((ODE.solveFixed h 0 nan ⊞[1.0] 0).status == .maxSteps)
  expect "fixed no steps, NaN state" ((ODE.solveFixed h 1 1 ⊞[nan] 0).status == .nonFinite)
  -- A finite state whose norm overflows is healthy.
  let c := fun (_ : Float) (x : Float^[2]) => (⊞[0.0 * x[0], 0.0] : Float^[2])
  let o := ODE.solveFixed c 0 1 ⊞[1e200, 1.0] 10
  expect "fixed large state" (o.status == .success && o.x[0] == 1e200) s!"{repr o.status}"
  -- Blow-up: an unstable step size overflows the state, and the stages then give `NaN`.
  let k := fun (_ : Float) (x : Float^[1]) => (⊞[-1e6 * x[0]] : Float^[1])
  let u := ODE.solveFixed k 0 10000 ⊞[1.0] 100
  expect "fixed blow-up" (u.status == .nonFinite) s!"x = {u.x[0]}, status = {repr u.status}"

/-- An event whose location meets a `NaN` is not reported as an event. -/
def testOdeEvent : IO Unit := do
  let h := fun (_ : Float) (x : Float^[1]) => (⊞[0.0 * x[0]] : Float^[1])
  let g := fun (t : Float) (_ : Float^[1]) => if 1.4 < t && t < 1.6 then 0.0 / 0.0 else t - 1.5
  let r := ODE.solveUntil h 0 2 ⊞[1.0] g .dopri5 { initStep := 2 }
  expect "event at a NaN" (r.status == .nonFinite) s!"t = {r.t}, status = {repr r.status}"
  -- `g` not finite at a step end must not lose the crossing silently.
  let nanEnd := fun (t : Float) (_ : Float^[1]) => if t == 1 then 0.0 / 0.0 else t - 1.5
  let a := ODE.solveUntil h 0 2 ⊞[1.0] nanEnd .dopri5 { initStep := 1 }
  expect "event NaN at a step end" (a.status == .nonFinite) s!"t = {a.t}, status = {repr a.status}"
  let infEnd := fun (t : Float) (_ : Float^[1]) => if t == 2 then 1.0 / 0.0 else -1.0
  let c := ODE.solveUntil h 0 2 ⊞[1.0] infEnd .dopri5 { initStep := 2 }
  expect "event inf at a step end" (c.status == .nonFinite) s!"t = {c.t}, status = {repr c.status}"
  let e := ODE.solveUntil h 0 2 ⊞[1.0] (fun t _ => t - 1.5) .dopri5 { initStep := 2 }
  expect "event regular" (e.status == .event) s!"{repr e.status}"
  expectNear "event regular time" e.t 1.5 1e-9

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
  testBracketing
  testIntegrate
  testLagrange
  testStepFactor
  testOdeRecovers
  testOdeFixed
  testOdeEvent
  testCholesky
  testDerivative

end SciLeanTests.NonFinite
