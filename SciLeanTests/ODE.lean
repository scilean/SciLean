/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SciLean
import SciLeanExamples.Usage
import SciLeanTests.Check

/-!
# ODE tests

Entry points tested: `ODE.step`, `ODE.stepError`, `ODE.errorNorm`, `ODE.solveFixed`,
`ODE.solveFixedFinal` and `ODE.solveFixedFinalInPlace` (behaviour, bitwise agreement of the storing
and final-state solvers, convergence tables of every method, `Examples.lotkaVolterraRK4`),
`ODE.solveFinal` and `ODE.solveFinalInPlace` (bitwise against a reference adaptive loop),
`ODE.solve` (invariants of the arrays, and step counts, `evals` and errors against SciPy
`RK45`/`RK23`/`DOP853`), `ODE.Result.eval` (`testEval`: nodes bitwise, end pieces, exact cubics, the
error bound of `solve_eval_error_le` on known solutions, `Examples.lotkaVolterraAt` against SciPy
`DOP853` dense output), `ODE.solveUntil` and `ODE.solveUntilFinal(InPlace)` (`testSolveUntil`: a
bouncing ball with closed-form impact times, `x' = −x` against `ln 2`, equality with `solve` without
an event, the `evals` rule against a reference loop, backward integration,
`Examples.lotkaVolterraEvent` against SciPy `solve_ivp` events), the method-of-lines heat equation
`heatRhs`, `heatInit`, `heat`, `heatFixed`, `heatUntil` (`testHeat`: in-place right-hand side
against `Tensor.ofFn`, the exact semi-discrete solution, the event root, SciPy `RK45` counts), and
the pure examples `lotkaVolterraFinal`, `lotkaVolterraRK4Final`, `lotkaVolterraEventFinal` (bitwise
against the storing examples' `.final`), `lotkaVolterraStep`, `lotkaVolterraStepError` and
`lotkaVolterraErrorNorm` (`testExamples`, against SciPy `rk_step`), and the memory of the
final-state in-place path (`testHeatMemory`: peak memory independent of the step count and no buffer
allocated per step, measured in child processes through `/proc`). References: SciPy `solve_ivp` with
`RK45`/`DOP853`, `dense_output` and `events` (DOP853 at `rtol = atol = 1e-13` for the Lotka–Volterra
value); the Lotka–Volterra system of `Examples.lotkaVolterra`; the observed convergence orders of
every method on problems with known solutions.
-/

open SciLean SciLeanTests

/-! ## Axiom audit

The proved base theorems of the area depend only on the three standard axioms (no `sorryAx`). -/

/--
info: 'SciLean.ODE.step_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.step_eq

/--
info: 'SciLean.ODE.step_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.step_euler

/--
info: 'SciLean.ODE.step_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.step_midpoint

/--
info: 'SciLean.ODE.step_heun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.step_heun

/--
info: 'SciLean.ODE.step_ralston' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.step_ralston

/--
info: 'SciLean.ODE.step_heunEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.step_heunEuler

/--
info: 'SciLean.ODE.step_polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.step_polynomial

/--
info: 'SciLean.ODE.Method.quadrature_conditions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.Method.quadrature_conditions

/--
info: 'SciLean.ODE.solveFixedFinal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solveFixedFinal_eq

/--
info: 'SciLean.ODE.solveFixedFinalInPlace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solveFixedFinalInPlace_eq

/--
info: 'SciLean.ODE.solveFixed_eq_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solveFixed_eq_iterate

/--
info: 'SciLean.ODE.solveFixed_sizes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solveFixed_sizes

/--
info: 'SciLean.ODE.solveFixed_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solveFixed_error_le

/--
info: 'SciLean.ODE.solveFinal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solveFinal_eq

/--
info: 'SciLean.ODE.solve_sizes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solve_sizes

/--
info: 'SciLean.ODE.solve_success_end' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solve_success_end

/--
info: 'SciLean.ODE.solve_accepted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solve_accepted

/--
info: 'SciLean.ODE.solve_ts_strictMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solve_ts_strictMono

/--
info: 'SciLean.ODE.solve_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solve_error_le

/--
info: 'SciLean.ODE.solveFinalInPlace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solveFinalInPlace_eq

/--
info: 'SciLean.ODE.solve_eval_node' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solve_eval_node

/--
info: 'SciLean.ODE.solve_eval_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solve_eval_error_le

/--
info: 'SciLean.ODE.solveUntilFinal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solveUntilFinal_eq

/--
info: 'SciLean.ODE.solveUntilFinalInPlace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLean.ODE.solveUntilFinalInPlace_eq

namespace SciLeanTests.ODE

/-- Sum of `g i` over `Fin s`. -/
def sumFin (s : ℕ) (g : Fin s → Float) : Float :=
  (List.finRange s).foldl (fun acc i => acc + g i) 0

/-- Structural checks of one tableau of order `p`: `a` is zero on and above the diagonal, row sums
equal `c`, and `∑ᵢ bᵢ cᵢ^(k-1) = 1/k` for `1 ≤ k ≤ p` (for `b̂` up to `p - 1`, when present). -/
def checkTableau (name : String) (s : ℕ) (tab : ODE.Tableau Float s) (p : ℕ) (tol : Float) :
    IO Unit := do
  for i in List.finRange s do
    for j in List.finRange s do
      if i.val ≤ j.val then
        expectNear s!"{name} a[{i},{j}] = 0" tab.a[(i, j)] 0 0
    let rowSum := sumFin s fun j => if j.val < i.val then tab.a[(i, j)] else 0
    expectNear s!"{name} row sum {i} = c" rowSum tab.c[i] tol
  let cond (w : Fin s → Float) (k : ℕ) : Float :=
    sumFin s fun i => w i * (tab.c[i] ^ (k - 1).toFloat)
  for k in [1:p + 1] do
    expectNear s!"{name} b order condition {k}" (cond (fun i => tab.b[i]) k) (1 / k.toFloat) tol
  match tab.bHat with
  | none => pure ()
  | some bh =>
    for k in [1:p] do
      expectNear s!"{name} bHat order condition {k}" (cond (fun i => bh[i]) k) (1 / k.toFloat) tol

/-- First same as last for a 7-stage tableau: last row of `a` equals `b` (with `b₇ = 0`),
`c₇ = 1`. -/
def checkFsal (name : String) (tab : ODE.Tableau Float 7) : IO Unit := do
  for j in List.finRange 7 do
    expectNear s!"{name} last row of a = b [{j}]" tab.a[((6 : Fin 7), j)] tab.b[j] 0
  expectNear s!"{name} c₇ = 1" tab.c[(6 : Fin 7)] 1 0
  expectNear s!"{name} b₇ = 0" tab.b[(6 : Fin 7)] 0 0

/-- Consistency of the coefficient tables of every named method (`Method.tableau`): structure,
row sums, and the quadrature conditions up to the order (`b̂`: one less). The FSAL methods
(`dopri5`, `tsit5`) also have last row of `a` equal to `b`, `c₇ = 1`, `b₇ = 0`. Tolerance `1e-14`.
Measured residuals (largest over rows, `b`, `b̂`): rational tables `≤ 2.3e-16`, `tsit5` row sums
`7.8e-16`, `b` `2.2e-16`, `b̂` `2.2e-16` (the decimals are correctly rounded at `Float`). -/
def testTableaux : IO Unit := do
  let tol := 1e-14
  let methods : List (String × ODE.Method Float) :=
    [("euler", .euler), ("midpoint", .midpoint), ("heun", .heun), ("ralston", .ralston),
     ("heunEuler", .heunEuler), ("rk4", .rk4), ("dopri5", .dopri5)]
  for (name, m) in methods do
    checkTableau name m.stages m.tableau m.order tol
  checkTableau "tsit5" (ODE.Method.tsit5 : ODE.Method Float).stages
    (ODE.Method.tsit5 : ODE.Method Float).tableau 5 tol
  checkFsal "dopri5" (ODE.Method.dopri5 : ODE.Method Float).tableau
  checkFsal "tsit5" (ODE.Method.tsit5 : ODE.Method Float).tableau

/-- The vector kernels of `ODE` at `Float`: `Axpy.axpy a x y` agrees with `y + a • x` (bitwise: the
same products and sums), and `CopyInto.copyInto x dst` is `x` also when `dst` holds `NaN` and `∞` (the old
contents are not read: `0 • dst` would not give `x`). Both are called on fresh (unique) buffers,
where they work in place. -/
def testVec : IO Unit := do
  let nan : Float := 0.0 / 0.0
  let inf : Float := 1.0 / 0.0
  let mk (a b c d : Float) : Float^[Fin 4] := ⊞[a, b, c, d]
  let x := mk 1.5 (-2.0) 0.25 4.0
  let y := mk 0.5 3.0 (-1.0) 0.125
  for a in [0.0, 1.0, -0.75, 3.0] do
    let got := NumLean.Axpy.axpy a (mk 1.5 (-2.0) 0.25 4.0) (mk 0.5 3.0 (-1.0) 0.125)
    let want := y + a • x
    for i in List.finRange 4 do
      expect s!"axpy {a} [{i}]" (got[i] == want[i]) s!"got {got[i]}, want {want[i]}"
  -- `x` and `y` stay as they were (`x` is only read, `y` was shared here)
  let shared := NumLean.Axpy.axpy 2.0 x y
  for i in List.finRange 4 do
    expect s!"axpy shared y [{i}]" (y[i] == (mk 0.5 3.0 (-1.0) 0.125)[i])
    expect s!"axpy shared x [{i}]" (x[i] == (mk 1.5 (-2.0) 0.25 4.0)[i])
    expect s!"axpy shared result [{i}]" (shared[i] == y[i] + 2.0 * x[i])
  for dst in [mk nan nan nan nan, mk inf (-inf) nan 0.0, mk 7.0 8.0 9.0 10.0] do
    let got := NumLean.CopyInto.copyInto (mk 1.5 (-2.0) 0.25 4.0) dst
    for i in List.finRange 4 do
      expect s!"copyInto [{i}]" (got[i] == x[i]) s!"got {got[i]}, want {x[i]}"

/-! ### One step against hand-written formulas -/

/-- A state of the test system as a plain pair, for the reference formulas (independent of
`Tensor`). -/
abbrev V2 := Float × Float

/-- Reference `x + s • y`. -/
def V2.axpy (s : Float) (y x : V2) : V2 := (x.1 + s * y.1, x.2 + s * y.2)

/-- The test system, the forced pendulum `u₀' = u₁`, `u₁' = -sin u₀ + cos t`, on pairs. -/
def fPair (t : Float) (u : V2) : V2 := (u.2, -Float.sin u.1 + Float.cos t)

/-- The same system as an out-of-place right-hand side on `Float^[2]`. -/
def fTensor (t : Float) (u : Float^[2]) : Float^[2] :=
  ⊞[u[(1 : Fin 2)], -Float.sin u[(0 : Fin 2)] + Float.cos t]

/-- Reference explicit Runge–Kutta step by the plain definition, with the coefficients as arrays
of rows (`a[i][j]`, `j < i` read), `b` and `c`. -/
def refRK (a : Array (Array Float)) (b c : Array Float) (t h : Float) (x : V2) : V2 := Id.run do
  let mut ks : Array V2 := #[]
  for i in [0:b.size] do
    let mut arg := x
    for j in [0:i] do
      arg := V2.axpy (h * (a[i]!)[j]!) ks[j]! arg
    ks := ks.push (fPair (t + c[i]! * h) arg)
  let mut res := x
  for i in [0:b.size] do
    res := V2.axpy (h * b[i]!) ks[i]! res
  return res

/-- Euler, midpoint, Heun, Ralston and classical Runge–Kutta 4, as the closed formulas of the
base theorems `step_euler`, `step_midpoint`, `step_heun`, `step_ralston` and the textbook rk4. -/
def closedStep (name : String) (t h : Float) (x : V2) : V2 :=
  let k1 := fPair t x
  match name with
  | "euler" => V2.axpy h k1 x
  | "midpoint" => V2.axpy h (fPair (t + h / 2) (V2.axpy (h / 2) k1 x)) x
  | "heun" | "heunEuler" =>
    V2.axpy (h / 2) (k1.1 + (fPair (t + h) (V2.axpy h k1 x)).1,
      k1.2 + (fPair (t + h) (V2.axpy h k1 x)).2) x
  | "ralston" =>
    let k2 := fPair (t + 2 * h / 3) (V2.axpy (2 * h / 3) k1 x)
    V2.axpy h (0.25 * k1.1 + 0.75 * k2.1, 0.25 * k1.2 + 0.75 * k2.2) x
  | _ =>
    let k2 := fPair (t + h / 2) (V2.axpy (h / 2) k1 x)
    let k3 := fPair (t + h / 2) (V2.axpy (h / 2) k2 x)
    let k4 := fPair (t + h) (V2.axpy h k3 x)
    V2.axpy (h / 6) (k1.1 + 2 * k2.1 + 2 * k3.1 + k4.1, k1.2 + 2 * k2.2 + 2 * k3.2 + k4.2) x

/-- Dormand–Prince 5(4) coefficients, typed from the published table (rational numbers as
quotients), rows of `a`. -/
def dopriA : Array (Array Float) :=
  #[#[], #[1 / 5], #[3 / 40, 9 / 40], #[44 / 45, -56 / 15, 32 / 9],
    #[19372 / 6561, -25360 / 2187, 64448 / 6561, -212 / 729],
    #[9017 / 3168, -355 / 33, 46732 / 5247, 49 / 176, -5103 / 18656],
    #[35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84]]

def dopriB : Array Float := #[35 / 384, 0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84, 0]

def dopriC : Array Float := #[0, 1 / 5, 3 / 10, 4 / 5, 8 / 9, 1, 1]

/-- Tsitouras 5(4) coefficients, typed from the published decimals. -/
def tsitA : Array (Array Float) :=
  #[#[], #[0.161], #[-0.008480655492356989, 0.335480655492357],
    #[2.8971530571054935, -6.359448489975075, 4.3622954328695815],
    #[5.325864828439257, -11.748883564062828, 7.4955393428898365, -0.09249506636175525],
    #[5.86145544294642, -12.92096931784711, 8.159367898576159, -0.071584973281401,
      -0.028269050394068383],
    #[0.09646076681806523, 0.01, 0.4798896504144996, 1.379008574103742, -3.290069515436081,
      2.324710524099774]]

def tsitB : Array Float :=
  #[0.09646076681806523, 0.01, 0.4798896504144996, 1.379008574103742, -3.290069515436081,
    2.324710524099774, 0]

def tsitC : Array Float := #[0, 0.161, 0.327, 0.9, 0.9800255409045097, 1, 1]

/-- Bogacki–Shampine 3(2) coefficients, rows of `a`. -/
def bsA : Array (Array Float) := #[#[], #[1 / 2], #[0, 3 / 4], #[2 / 9, 1 / 3, 4 / 9]]

def bsB : Array Float := #[2 / 9, 1 / 3, 4 / 9, 0]

def bsC : Array Float := #[0, 1 / 2, 3 / 4, 1]

/-- The Bogacki–Shampine 3(2) tableau as a `custom` method (order 3, embedded weights `b̂`). -/
def bsMethod : ODE.Method Float :=
  .custom (s := 4)
    { a := ⊞[[0, 0, 0, 0], [1 / 2, 0, 0, 0], [0, 3 / 4, 0, 0], [2 / 9, 1 / 3, 4 / 9, 0]]
      b := ⊞[2 / 9, 1 / 3, 4 / 9, 0]
      c := ⊞[0, 1 / 2, 3 / 4, 1]
      bHat := some ⊞[7 / 24, 1 / 4, 1 / 3, 1 / 8] } 3

/-- Checks that `ODE.step m fTensor t h x` is the pair `want`, within `tol`. -/
def expectStep (name : String) (m : ODE.Method Float) (t h : Float) (x : V2) (want : V2)
    (tol : Float) : IO Unit := do
  let got := ODE.step m fTensor t h (⊞[x.1, x.2] : Float^[2])
  expectNear s!"step {name} h={h} [0]" got[(0 : Fin 2)] want.1 tol
  expectNear s!"step {name} h={h} [1]" got[(1 : Fin 2)] want.2 tol

/-- One step of every method from `(t, x) = (0.2, (0.5, -0.3))` of the forced pendulum, with
`h = 0.1`, `h = -0.1` (backward) and `h = 0`. `euler`, `midpoint`, `heun`, `heunEuler`, `ralston`
and `rk4` are compared with closed formulas; `dopri5`, `tsit5` and the `custom` Bogacki–Shampine
tableau with a plain explicit Runge–Kutta loop over independently typed coefficient arrays. The
two sides differ only by the order of floating-point operations: the tolerance `1e-14` is 50
times the largest observed difference (`≤ 2e-16`, checked by running with that tolerance), far
below the differences between methods. With `h = 0` the step is exactly `x`. -/
def testStep : IO Unit := do
  let t := 0.2
  let x : V2 := (0.5, -0.3)
  let tol := 1e-14
  let closed : List (String × ODE.Method Float) :=
    [("euler", .euler), ("midpoint", .midpoint), ("heun", .heun), ("ralston", .ralston),
     ("heunEuler", .heunEuler), ("rk4", .rk4)]
  let loops : List (String × ODE.Method Float × Array (Array Float) × Array Float × Array Float) :=
    [("dopri5", .dopri5, dopriA, dopriB, dopriC), ("tsit5", .tsit5, tsitA, tsitB, tsitC),
     ("bs3", bsMethod, bsA, bsB, bsC)]
  for h in [0.1, -0.1] do
    for (name, m) in closed do
      expectStep name m t h x (closedStep name t h x) tol
    for (name, m, a, b, c) in loops do
      expectStep name m t h x (refRK a b c t h x) tol
  for (name, m) in closed ++ loops.map (fun (n, m, _) => (n, m)) do
    expectStep name m t 0 x x 0

/-! ### Error estimates and the error norm -/

/-- Reference embedded error estimate `h ∑ᵢ (bᵢ − b̂ᵢ) kᵢ` by the plain definition, coefficient
arrays as in `refRK`. -/
def refRKErr (a : Array (Array Float)) (b bh c : Array Float) (t h : Float) (x : V2) : V2 :=
  Id.run do
    let mut ks : Array V2 := #[]
    for i in [0:b.size] do
      let mut arg := x
      for j in [0:i] do
        arg := V2.axpy (h * (a[i]!)[j]!) ks[j]! arg
      ks := ks.push (fPair (t + c[i]! * h) arg)
    let mut res : V2 := (0, 0)
    for i in [0:b.size] do
      res := V2.axpy (h * (b[i]! - bh[i]!)) ks[i]! res
    return res

/-- Embedded weights `b̂` of the three 5(4) and 3(2) pairs, typed from the published tables
(dopri5: rationals; tsit5: decimals; Bogacki–Shampine). -/
def dopriBHat : Array Float :=
  #[5179 / 57600, 0, 7571 / 16695, 393 / 640, -92097 / 339200, 187 / 2100, 1 / 40]

def tsitBHat : Array Float :=
  #[0.09468075576583945, 0.009183565540343254, 0.4877705284247616, 1.234297566930479,
    -2.7077123499835256, 1.866628418170587, 0.015151515151515152]

def bsBHat : Array Float := #[7 / 24, 1 / 4, 1 / 3, 1 / 8]

/-- The Bogacki–Shampine 3(2) tableau without the embedded weights (so `stepError` uses step
doubling, order 3). -/
def bsNoHat : ODE.Method Float :=
  .custom (s := 4)
    { a := ⊞[[0, 0, 0, 0], [1 / 2, 0, 0, 0], [0, 3 / 4, 0, 0], [2 / 9, 1 / 3, 4 / 9, 0]]
      b := ⊞[2 / 9, 1 / 3, 4 / 9, 0]
      c := ⊞[0, 1 / 2, 3 / 4, 1]
      bHat := none } 3

/-- Checks that `ODE.stepError m fTensor t h x` is the pair `want`, within `tol`. -/
def expectErr (name : String) (m : ODE.Method Float) (t h : Float) (x : V2) (want : V2)
    (tol : Float) : IO Unit := do
  let got := ODE.stepError m fTensor t h (⊞[x.1, x.2] : Float^[2])
  expectNear s!"stepError {name} h={h} [0]" got[(0 : Fin 2)] want.1 tol
  expectNear s!"stepError {name} h={h} [1]" got[(1 : Fin 2)] want.2 tol

/-- Reference step doubling estimate, `fac · (two steps of h/2 − one step of h)`, built from
`ODE.step` on the pair state. -/
def refDoubling (m : ODE.Method Float) (fac t h : Float) (x : V2) : V2 :=
  let st (t h : Float) (x : V2) : V2 :=
    let r := ODE.step m fTensor t h (⊞[x.1, x.2] : Float^[2])
    (r[(0 : Fin 2)], r[(1 : Fin 2)])
  let half := h / 2
  let two := st (t + half) half (st t half x)
  let one := st t h x
  (fac * (two.1 - one.1), fac * (two.2 - one.2))

/-- `stepError` against references, from `(t, x) = (0.2, (0.5, -0.3))` of the forced pendulum,
`h = 0.1` and `h = -0.1`: heunEuler is `(h/2) • (k₂ − k₁)` (`k₁ = f t x`,
`k₂ = f (t + h) (x + h k₁)`); dopri5, tsit5 and the Bogacki–Shampine 3(2) `custom` tableau equal
`h ∑ (bᵢ − b̂ᵢ) kᵢ` over independently typed arrays; euler, midpoint, heun, ralston, rk4 and the
BS3 tableau without `b̂` equal `2ᵖ/(2ᵖ − 1)` times (two half steps − one step) of `ODE.step`
(`p = 1, 2, 2, 2, 4, 3`). Tolerance `1e-14` (rounding-level; the estimates are `1e-3` to
`1e-8`, so the doubling differences of two nearly equal values are well resolved). -/
def testStepError : IO Unit := do
  let t := 0.2
  let x : V2 := (0.5, -0.3)
  let tol := 1e-14
  for h in [0.1, -0.1] do
    let k1 := fPair t x
    let k2 := fPair (t + h) (V2.axpy h k1 x)
    expectErr "heunEuler" .heunEuler t h x ((h / 2) * (k2.1 - k1.1), (h / 2) * (k2.2 - k1.2)) tol
    expectErr "dopri5" .dopri5 t h x (refRKErr dopriA dopriB dopriBHat dopriC t h x) tol
    expectErr "tsit5" .tsit5 t h x (refRKErr tsitA tsitB tsitBHat tsitC t h x) tol
    expectErr "bs3" bsMethod t h x (refRKErr bsA bsB bsBHat bsC t h x) tol
    for (name, m, p) in [("euler", ODE.Method.euler, 1), ("midpoint", .midpoint, 2),
        ("heun", .heun, 2), ("ralston", .ralston, 2), ("rk4", .rk4, 4), ("bs3NoHat", bsNoHat, 3)] do
      let q : Float := (2 : Float) ^ (p : Float)
      expectErr name m t h x (refDoubling m (q / (q - 1)) t h x) tol

/-- The weighted RMS error norm against a hand computation. Three components with mixed signs,
`atol = 1e-6`, `rtol = 1e-3`: `x = (1, -2, 0.5)`, `x' = (1.5, -1, -0.25)`,
`err = (1e-3, -2e-3, 5e-4)`; the scales are `1e-6 + 1e-3 · (1.5, 2, 0.5)`
`= (1.501e-3, 2.001e-3, 5.01e-4)`, the ratios `(0.66622…, -0.99950…, 0.99800…)` and the norm
`√((0.66622² + 0.99950² + 0.99800²)/3) = 0.90164…` (value of the closed form below, relative
tolerance `1e-13`). Also an empty state gives `0`, and `err = 0` gives `0` exactly. The normwise
norm `ErrorNorm.normwise` on the same data is `‖err‖₂ / (atol + rtol · max ‖x‖₂ ‖x'‖₂)`, against the
L2 value `0.999563754612624` of `reference/ode_error_norm.py` (`UNIT`, mode `l2`). -/
def testErrorNorm : IO Unit := do
  let cfg : ODE.Config Float := { rtol := 1e-3, atol := 1e-6 }
  let x : Float^[3] := ⊞[1.0, -2.0, 0.5]
  let x' : Float^[3] := ⊞[1.5, -1.0, -0.25]
  let err : Float^[3] := ⊞[1e-3, -2e-3, 5e-4]
  let r1 := 1e-3 / (1e-6 + 1e-3 * 1.5)
  let r2 := -2e-3 / (1e-6 + 1e-3 * 2.0)
  let r3 := 5e-4 / (1e-6 + 1e-3 * 0.5)
  let want := Float.sqrt ((r1 ^ 2 + r2 ^ 2 + r3 ^ 2) / 3)
  expectNear "errorNorm 3 components" (ODE.errorNorm cfg x x' err) want 1e-13
  expectNear "errorNorm 3 components (literal)" (ODE.errorNorm cfg x x' err) 0.9016402019834 1e-12
  expectNear "errorNorm zero error" (ODE.errorNorm cfg x x' (0 : Float^[3])) 0 0
  expectNear "errorNorm wrms = Default" (ODE.errorNorm cfg x x' err ODE.ErrorNorm.wrms)
    (ODE.errorNorm cfg x x' err) 0
  let nw := ODE.errorNorm cfg x x' err ODE.ErrorNorm.normwise
  expectNear "errorNorm normwise 3 components" nw 0.999563754612624 1e-12
  expectNear "errorNorm normwise hand computation" nw
    (Float.sqrt (1e-3 * 1e-3 + 2e-3 * 2e-3 + 5e-4 * 5e-4) /
      (1e-6 + 1e-3 * max (Float.sqrt (1 + 4 + 0.25)) (Float.sqrt (2.25 + 1 + 0.0625)))) 1e-13
  expectNear "errorNorm normwise zero error" (ODE.errorNorm cfg x x' (0 : Float^[3])
    ODE.ErrorNorm.normwise) 0 0
  expectNear "errorNorm n = 0" (ODE.errorNorm cfg (0 : Float^[Fin 0]) (0 : Float^[Fin 0])
    (0 : Float^[Fin 0])) 0 0

/-- The scalar test problem `x' = -x`. -/
def fNeg (_ : Float) (u : Float^[1]) : Float^[1] := ⊞[-u[(0 : Fin 1)]]

/-- The local error estimate on `x' = -x`, `x = 1`, as a function of `h`. -/
def errNeg (m : ODE.Method Float) (h : Float) : Float :=
  (ODE.stepError m fNeg 0 h (⊞[1.0] : Float^[1]))[(0 : Fin 1)]

/-- The true local error `e^{-h} - step`. -/
def trueErrNeg (m : ODE.Method Float) (h : Float) : Float :=
  Float.exp (-h) - (ODE.step m fNeg 0 h (⊞[1.0] : Float^[1]))[(0 : Fin 1)]

/-- Scaling of the estimates on `x' = -x`, `x = 1`. The embedded estimates are `O(hᵖ)`:
`log₂ (|err h| / |err (h/2)|)` is within `0.1` of `p` for `h = 0.1`, `0.05` (measured: heunEuler
`2.000` with `p = 2`, dopri5 `5.029` and tsit5 `5.026` with `p = 5`, BS3 `2.922` with `p = 3`).
The doubling estimates approach the true local error `e^{-h} − step` of the full step: the ratio
is within `0.02` of `1` for `h = 0.02` (measured: euler `1.0067`, midpoint, heun and ralston
`1.0025`, rk4 `1.0006`; the deviation is `O(h)`). -/
def testStepErrorScaling : IO Unit := do
  for (name, m, p) in [("heunEuler", ODE.Method.heunEuler, 2), ("dopri5", .dopri5, 5),
      ("tsit5", .tsit5, 5), ("bs3", bsMethod, 3)] do
    let e1 := errNeg m 0.1
    let e2 := errNeg m 0.05
    let rate := Float.log (e1.abs / e2.abs) / Float.log 2
    expectNear s!"stepError rate {name} (err h = {e1}, err h/2 = {e2})" rate (p : Float) 0.1
  for (name, m) in [("euler", ODE.Method.euler), ("midpoint", .midpoint), ("heun", .heun),
      ("ralston", .ralston), ("rk4", .rk4)] do
    let est := errNeg m 0.02
    let tru := trueErrNeg m 0.02
    expectNear s!"stepError doubling {name} / true local error (est {est}, true {tru})"
      (est / tru) 1 0.02

/-- The scalar test problem `x' = cos t`. -/
def fCos (t : Float) (_ : Float^[1]) : Float^[1] := ⊞[Float.cos t]

/-- Final value after `n` equal steps of `m` on `[0, 1]` from `x0`, by iterating `ODE.step`. -/
def fixedSteps (m : ODE.Method Float) (f : Float → Float^[1] → Float^[1]) (x0 : Float) (n : ℕ) :
    Float := Id.run do
  let h : Float := 1 / n.toFloat
  let mut x : Float^[1] := ⊞[x0]
  for k in [0:n] do
    x := ODE.step m f (k.toFloat * h) h x
  return x[(0 : Fin 1)]

/-- Observed order `log₂ (e_N / e_{2N})` of `m` on `f` (exact solution value `want` at `1`),
with `N` steps and `2N` steps, together with the two errors. -/
def observedOrder (m : ODE.Method Float) (f : Float → Float^[1] → Float^[1]) (x0 want : Float)
    (n : ℕ) : Float × Float × Float :=
  let e1 := (fixedSteps m f x0 n - want).abs
  let e2 := (fixedSteps m f x0 (2 * n) - want).abs
  (Float.log (e1 / e2) / Float.log 2, e1, e2)

/-- Observed order `log₂ (e_N / e_{2N})` of every method (iterating `ODE.step` with equal steps) on
`x' = -x`, `x(0) = 1` (exact `e⁻¹` at `1`) and `x' = cos t`, `x(0) = 0` (exact `sin 1`), within
`±0.15` of the expected order.

Expected orders. On `x' = -x`: `Method.order`. On `x' = cos t`, where the method is the quadrature
rule `(b, c)`: the largest `q` with `∑ bᵢ cᵢ^(k-1) = 1/k` for all `k ≤ q` (checked by hand and
by `testTableaux` up to `order`): euler 1; midpoint (`b = (0, 1)`, `c = (0, ½)`) fails at `k = 3`
(`¼ ≠ ⅓`), so 2; heun and heunEuler (`b = (½, ½)`, `c = (0, 1)`) fail at `k = 3` (`½ ≠ ⅓`), so 2;
ralston (`b = (¼, ¾)`, `c = (0, ⅔)`) has `¾ · 4/9 = ⅓` at `k = 3` and fails at `k = 4`
(`2/9 ≠ ¼`), so 3 (the one case where the quadrature order exceeds the method order); rk4 fails
at `k = 5` (`5/24 ≠ ⅕`), so 4; dopri5 and tsit5 5 (tsit5 has no order theorem, this test is its
order check); the BS3 `custom` tableau (`c = (0, ½, ¾, 1)`, `b = (2/9, ⅓, 4/9, 0)`) satisfies
`k ≤ 3` and fails at `k = 4` (`11/48 ≠ ¼`), so 3.

`N` (steps; `2N` is also run) is chosen so that the errors are above rounding but the method is in
its asymptotic regime. Measured `(N; order, e_N, e_2N)`; first on `x' = -x`, then on `x' = cos t`:
- euler: (200; 1.0015, 9.2e-4, 4.6e-4); (200; 0.9989, 1.1e-3, 5.7e-4)
- midpoint: (20; 2.0273, 1.6e-4, 3.9e-5); (20; 2.0001, 8.8e-5, 2.2e-5)
- heun, heunEuler: (20; 2.0273, 1.6e-4, 3.9e-5); (20; 2.0000, 1.8e-4, 4.4e-5)
- ralston: (20; 2.0273, 1.6e-4, 3.9e-5); (20; 2.9979, 2.7e-7, 3.3e-8)
- rk4: (16; 4.0376, 4.9e-8, 3.0e-9); (16; 4.0001, 4.5e-9, 2.8e-10)
- dopri5: (16; 5.0758, 1.1e-10, 3.2e-12); (16; 4.9621, 6.3e-13, 2.0e-14)
- tsit5: (32; 5.0852, 5.6e-13, 1.6e-14); (16; 4.9323, 7.3e-13, 2.4e-14)
- bs3: (10; 3.0578, 1.7e-5, 2.0e-6); (10; 2.9953, 1.6e-6, 2.0e-7)

The high-order methods are pre-asymptotic for small `N` (dopri5 at `N = 8` gives 5.15 and 4.90,
tsit5 at `N = 16` gives 5.21) and reach rounding for large `N` (tsit5 on `cos t` at `N = 32` has
`e_2N = 4e-16`), hence the per-method `N`.
The test is a convergence rate with a tolerance, not a guard of a division. -/
def testObservedOrder : IO Unit := do
  let rows : List (String × ODE.Method Float × ℕ × ℕ × ℕ × ℕ) :=
    [("euler", .euler, 1, 1, 200, 200), ("midpoint", .midpoint, 2, 2, 20, 20), ("heun", .heun, 2, 2, 20, 20),
     ("ralston", .ralston, 2, 3, 20, 20), ("heunEuler", .heunEuler, 2, 2, 20, 20),
     ("rk4", .rk4, 4, 4, 16, 16), ("dopri5", .dopri5, 5, 5, 16, 16), ("tsit5", .tsit5, 5, 5, 32, 16),
     ("bs3", bsMethod, 3, 3, 10, 10)]
  for (name, m, pExp, qExp, n, nc) in rows do
    let (o1, a1, a2) := observedOrder m fNeg 1 (Float.exp (-1)) n
    let (o2, b1, b2) := observedOrder m fCos 0 (Float.sin 1) nc
    expectNear s!"observed order {name} on x' = -x (e_N {a1}, e_2N {a2})" o1 pExp.toFloat 0.15
    expectNear s!"observed order {name} on x' = cos t (e_N {b1}, e_2N {b2})" o2 qExp.toFloat 0.15

/-! ### Fixed-step solvers -/

/-- Bitwise (`==`) equality of two states of `Float^[2]`. -/
def eq2 (a b : Float^[2]) : Bool :=
  a[(0 : Fin 2)] == b[(0 : Fin 2)] && a[(1 : Fin 2)] == b[(1 : Fin 2)]

/-- The `n`-fold iteration of `ODE.step` on the grid `tₙ = t0 + n h`, `h = (t1 - t0) / steps`, as
the list `[x₀, …, x_steps]`. -/
def refIterates (m : ODE.Method Float) (f : Float → Float^[2] → Float^[2]) (t0 t1 : Float)
    (x0 : Float^[2]) (steps : ℕ) : Array (Float^[2]) := Id.run do
  let h := (t1 - t0) / steps.toFloat
  let mut xs : Array (Float^[2]) := #[x0]
  for n in [0:steps] do
    xs := xs.push (ODE.step m f (t0 + n.toFloat * h) h xs[n]!)
  return xs

/-- The checks of `testSolveFixed` (a) for one method and one interval: sizes, counts, status, the
grid `ts`, the nodes `xs` against the reference iteration of `ODE.step`, `x = xs[steps]` and
`dxs[n] = fTensor tₙ xₙ`, all exactly. -/
def checkSolveFixed (name : String) (m : ODE.Method Float) (t0 t1 : Float) (x0 : Float^[2])
    (steps : ℕ) : IO Unit := do
  let r := ODE.solveFixed fTensor t0 t1 x0 steps m
  let h := (t1 - t0) / steps.toFloat
  let ref := refIterates m fTensor t0 t1 x0 steps
  expect s!"solveFixed {name} sizes" (r.ts.size == steps + 1 && r.xs.size == steps + 1 &&
    r.dxs.size == steps + 1)
  expect s!"solveFixed {name} steps" (r.steps == steps)
  expect s!"solveFixed {name} evals" (r.evals == steps * m.stages)
  expect s!"solveFixed {name} status" (r.status == .success)
  expect s!"solveFixed {name} t" (r.t == t1)
  for n in [0:steps] do
    expect s!"solveFixed {name} ts[{n}]" (r.ts[n]! == t0 + n.toFloat * h)
  expect s!"solveFixed {name} ts[{steps}]" (r.ts[steps]! == t1)
  for n in [0:steps + 1] do
    expect s!"solveFixed {name} xs[{n}]" (eq2 r.xs[n]! ref[n]!)
    expect s!"solveFixed {name} dxs[{n}]" (eq2 r.dxs[n]! (fTensor r.ts[n]! r.xs[n]!))
  expect s!"solveFixed {name} x" (eq2 r.x r.xs[steps]!)

/-- A one-stage `custom` tableau `c = (1)`, `b = (1)` (the explicit Euler step at the node
`t + h`): the first stage is `f (tₙ + h) xₙ`, not `f tₙ xₙ`, so `dxs` needs the extra call. -/
def lateEuler : ODE.Method Float :=
  .custom (s := 1) { a := ⊞[[0]], b := ⊞[1], c := ⊞[1], bHat := none } 1

/-- `fTensor` as an in-place right-hand side: `f t x` is written into `dx` (`copyInto`). -/
def fInPlace (t : Float) (x dx : Float^[2]) : Float^[2] :=
  NumLean.CopyInto.copyInto (fTensor t x) dx

/-- `ODE.solveFixed` and `ODE.solveFixedFinal(InPlace)` on the forced pendulum, all checks exact
(`==` on every component, no tolerance).
(a) The eight named methods and `bsMethod` from `t0 = 0.2` to `t1 = 1.4` with 7 steps: sizes,
`evals = 7 * stages`, `ts` the grid and `t1`, `xs` the iteration of `ODE.step`, `dxs = f` at each
node. (b) `steps = 0` returns `x0` at `t0`. (c) Backward integration (`t1 < t0`) is the iteration
with negative `h`. (d) A one-stage tableau with `c = (1)` takes `dxs` from the extra call of `f`,
not from the first stage. (e) `solveFixedFinal` is `(solveFixed …).final` on all five fields, and
`solveFixedFinalInPlace` with an in-place right-hand side gives the same `t`, `x`, `steps`, `evals`. -/
def testSolveFixed : IO Unit := do
  let x0 : Float^[2] := ⊞[0.5, -0.3]
  let methods : List (String × ODE.Method Float) :=
    [("euler", .euler), ("midpoint", .midpoint), ("heun", .heun), ("ralston", .ralston),
     ("heunEuler", .heunEuler), ("rk4", .rk4), ("dopri5", .dopri5), ("tsit5", .tsit5),
     ("bs3", bsMethod)]
  for (name, m) in methods do
    checkSolveFixed name m 0.2 1.4 x0 7
    checkSolveFixed s!"{name} backward" m 1.4 0.2 x0 7
    -- (b)
    let r := ODE.solveFixed fTensor 0.2 1.4 x0 0 m
    expect s!"solveFixed {name} steps = 0: t, x" (r.t == 0.2 && eq2 r.x x0)
    expect s!"solveFixed {name} steps = 0: sizes" (r.ts.size == 1 && r.xs.size == 1 &&
      r.dxs.size == 1)
    expect s!"solveFixed {name} steps = 0: arrays" (r.ts[0]! == 0.2 && eq2 r.xs[0]! x0 &&
      eq2 r.dxs[0]! (fTensor 0.2 x0))
    expect s!"solveFixed {name} steps = 0: counts" (r.steps == 0 && r.evals == 0 &&
      r.status == .maxSteps)
    let rf := ODE.solveFixedFinalInPlace fInPlace 0.2 1.4 x0 0 m
    expect s!"solveFixedFinalInPlace {name} steps = 0" (rf.t == 0.2 && eq2 rf.x x0 &&
      rf.steps == 0 && rf.evals == 0 && rf.status == .maxSteps)
    -- (e)
    let fin := ODE.solveFixedFinal fTensor 0.2 1.4 x0 7 m
    let full := (ODE.solveFixed fTensor 0.2 1.4 x0 7 m).final
    expect s!"solveFixedFinal {name} = final" (fin.t == full.t && eq2 fin.x full.x &&
      fin.status == full.status && fin.steps == full.steps && fin.evals == full.evals)
    let inp := ODE.solveFixedFinalInPlace fInPlace 0.2 1.4 x0 7 m
    expect s!"solveFixedFinalInPlace {name} = final" (inp.t == full.t && eq2 inp.x full.x &&
      inp.steps == full.steps && inp.evals == full.evals && inp.status == .success)
  -- (d)
  let r := ODE.solveFixed fTensor 0.2 1.4 x0 7 lateEuler
  let ref := refIterates lateEuler fTensor 0.2 1.4 x0 7
  let h := (1.4 - 0.2) / (7 : Float)
  expect "solveFixed lateEuler evals" (r.evals == 7 && r.dxs.size == 8)
  for n in [0:8] do
    let tn := if n == 7 then 1.4 else 0.2 + n.toFloat * h
    expect s!"solveFixed lateEuler xs[{n}]" (eq2 r.xs[n]! ref[n]!)
    expect s!"solveFixed lateEuler dxs[{n}]" (eq2 r.dxs[n]! (fTensor tn r.xs[n]!))

/-! ### Convergence tables of the fixed-step solvers -/

/-- `x` in scientific notation with three significant digits (`0` for `0`), for the tables. -/
def sci (x : Float) : String :=
  if x == 0 then "0" else
    let e := Float.floor (Float.log10 x.abs)
    let m := Float.round (x / Float.pow 10 e * 100) / 100
    s!"{m}e{e.toInt64.toInt}"

/-- The largest componentwise error `|xᵢ − wantᵢ|`. -/
def maxAbsErr {k : ℕ} (x : Float^[k]) (want : List Float) : Float :=
  (List.finRange k).foldl (fun m i => max m (x[i] - want[i]!).abs) 0

/-- Bitwise (`==`) equality of two states. -/
def sameState {k : ℕ} (a b : Float^[k]) : Bool := (List.finRange k).all fun i => a[i] == b[i]

/-- The harmonic oscillator `u₀' = u₁`, `u₁' = −u₀`. -/
def fOsc (_ : Float) (u : Float^[2]) : Float^[2] := ⊞[u[(1 : Fin 2)], -u[(0 : Fin 2)]]

/-- The nonlinear, time-dependent problem `x' = −2 t x²` (solution `1/(1 + t²)`). -/
def fRat (t : Float) (u : Float^[1]) : Float^[1] := ⊞[-2 * t * u[(0 : Fin 1)] ^ 2]

/-- One row of a convergence table: the final-state error of `m` with `n, 2n, 4n, 8n` steps on
`[t0, t1]` from `x0` against the exact end state `want`. The `x` of `ODE.solveFixed` is bitwise
that of `ODE.solveFixedFinal` at each count, the errors decrease strictly, and the three observed
orders `log₂ (e_N / e_2N)` are within `tol` of `m.order`. -/
def checkConvergence {k : ℕ} (pname mname : String) (f : Float → Float^[k] → Float^[k])
    (t0 t1 : Float) (x0 : Float^[k]) (want : List Float) (m : ODE.Method Float) (n : ℕ)
    (tol : Float) : IO Unit := do
  let counts := [n, 2 * n, 4 * n, 8 * n]
  let mut errs : Array Float := #[]
  for c in counts do
    let fin := ODE.solveFixedFinal f t0 t1 x0 c m
    let full := ODE.solveFixed f t0 t1 x0 c m
    expect s!"{mname} {pname} N={c}: solveFixed x = solveFixedFinal x" (sameState fin.x full.x)
    errs := errs.push (maxAbsErr fin.x want)
  let mut line := s!"{mname} {pname} N={n}:"
  for i in [0:3] do
    expect s!"{mname} {pname} errors decrease at N={n}" (errs[i + 1]! < errs[i]!)
      s!"{errs[i]!} then {errs[i + 1]!}"
    let o := Float.log (errs[i]! / errs[i + 1]!) / Float.log 2
    expectNear s!"{mname} {pname} observed order at N={n}·2^{i} (errors {sci errs[i]!}, {sci errs[i + 1]!})"
      o m.order.toFloat tol
    line := line ++ s!" {sci errs[i]!} ({Float.round (o * 100) / 100})"
  IO.println (line ++ s!" {sci errs[3]!}")

/-- Convergence tables (error against step count, `N, 2N, 4N, 8N` steps) of every method on three
problems with known solutions: P1 `x' = −x`, `x(0) = 1` on `[0, 1]` (exact `e⁻¹`); P2 the harmonic
oscillator `u(0) = (1, 0)` on `[0, 5]` (exact `(cos 5, −sin 5)`); P3 `x' = −2 t x²`, `x(0) = 1` on
`[0, 2]` (exact `1/(1 + t²)`, `0.2` at the end). Errors are the maximum over components of the
final state of `solveFixedFinal`; at each step count the `x` of `solveFixed` is bitwise that of
`solveFixedFinal`. Each row checks that the errors decrease strictly and that the observed orders
`log₂ (e_N / e_2N)` are within `tol` of `Method.order` (`±0.2`, except the three rows marked
below, where the high-order method is still pre-asymptotic on that problem). `N` is chosen per
method and problem like `testObservedOrder`: errors above rounding, the method in its asymptotic
regime. This tests a convergence rate, not a guard of a division.

Measured (`N`; the errors at `N, 2N, 4N, 8N`; the three observed orders). The tolerance is `0.4` for
`dopri5` on P3 (orders `5.37, 5.20, 5.12`) and `tsit5` on P1 (`5.37, 5.21, 5.09`), and `0.45` for
`tsit5` on P3 (`5.41, 5.24, 5.12`): these are the asymptotic-regime orders approached from above,
and the next step count is already at rounding level (`1e-14`).

- euler P1, N = 128: 1.44e-3, 7.2e-4, 3.6e-4, 1.8e-4; orders 1.00, 1.00, 1.00
- euler P2, N = 128: 9.91e-2, 4.82e-2, 2.37e-2, 1.18e-2; orders 1.04, 1.02, 1.01
- euler P3, N = 128: 9.91e-4, 4.93e-4, 2.46e-4, 1.23e-4; orders 1.01, 1.00, 1.00
- midpoint P1, N = 16: 2.51e-4, 6.13e-5, 1.51e-5, 3.76e-6; orders 2.03, 2.02, 2.01
- midpoint P2, N = 16: 8.16e-2, 2e-2, 4.95e-3, 1.23e-3; orders 2.03, 2.02, 2.01
- midpoint P3, N = 16: 5.83e-4, 1.37e-4, 3.31e-5, 8.13e-6; orders 2.09, 2.05, 2.02
- heun P1, N = 16: 2.51e-4, 6.13e-5, 1.51e-5, 3.76e-6; orders 2.03, 2.02, 2.01
- heun P2, N = 16: 8.16e-2, 2e-2, 4.95e-3, 1.23e-3; orders 2.03, 2.02, 2.01
- heun P3, N = 16: 1.11e-3, 2.64e-4, 6.46e-5, 1.6e-5; orders 2.07, 2.03, 2.02
- ralston P1, N = 16: 2.51e-4, 6.13e-5, 1.51e-5, 3.76e-6; orders 2.03, 2.02, 2.01
- ralston P2, N = 16: 8.16e-2, 2e-2, 4.95e-3, 1.23e-3; orders 2.03, 2.02, 2.01
- ralston P3, N = 16: 7.65e-4, 1.8e-4, 4.37e-5, 1.08e-5; orders 2.09, 2.04, 2.02
- heunEuler P1, N = 16: 2.51e-4, 6.13e-5, 1.51e-5, 3.76e-6; orders 2.03, 2.02, 2.01
- heunEuler P2, N = 16: 8.16e-2, 2e-2, 4.95e-3, 1.23e-3; orders 2.03, 2.02, 2.01
- heunEuler P3, N = 16: 1.11e-3, 2.64e-4, 6.46e-5, 1.6e-5; orders 2.07, 2.03, 2.02
- rk4 P1, N = 8: 8.31e-7, 4.93e-8, 3e-9, 1.85e-10; orders 4.08, 4.04, 4.02
- rk4 P2, N = 16: 3.97e-4, 2.45e-5, 1.51e-6, 9.39e-8; orders 4.02, 4.02, 4.01
- rk4 P3, N = 8: 2.71e-5, 1.62e-6, 9.77e-8, 5.99e-9; orders 4.07, 4.05, 4.03
- dopri5 P1, N = 8: 3.84e-9, 1.08e-10, 3.21e-12, 9.79e-14; orders 5.15, 5.08, 5.04
- dopri5 P2, N = 16: 4.15e-6, 1.3e-7, 4e-9, 1.23e-10; orders 4.99, 5.03, 5.02
- dopri5 P3, N = 32: 6.74e-10, 1.63e-11, 4.42e-13, 1.27e-14; orders 5.37, 5.20, 5.12
- tsit5 P1, N = 8: 8.62e-10, 2.08e-11, 5.6e-13, 1.65e-14; orders 5.37, 5.21, 5.09
- tsit5 P2, N = 32: 2.22e-8, 6.66e-10, 2e-11, 6.09e-13; orders 5.06, 5.06, 5.04
- tsit5 P3, N = 32: 1.86e-10, 4.36e-12, 1.16e-13, 3.33e-15; orders 5.41, 5.24, 5.12
- bs3 P1, N = 16: 3.93e-6, 4.8e-7, 5.92e-8, 7.35e-9; orders 3.04, 3.02, 3.01
- bs3 P2, N = 16: 6.33e-3, 7.84e-4, 9.68e-5, 1.2e-5; orders 3.01, 3.02, 3.01
- bs3 P3, N = 16: 4.06e-5, 4.76e-6, 5.77e-7, 7.09e-8; orders 3.09, 3.05, 3.02 -/
def testFixedConvergence : IO Unit := do
  let rows : List (String × ODE.Method Float × (ℕ × Float) × (ℕ × Float) × (ℕ × Float)) :=
    [("euler", .euler, (128, 0.2), (128, 0.2), (128, 0.2)),
     ("midpoint", .midpoint, (16, 0.2), (16, 0.2), (16, 0.2)),
     ("heun", .heun, (16, 0.2), (16, 0.2), (16, 0.2)),
     ("ralston", .ralston, (16, 0.2), (16, 0.2), (16, 0.2)),
     ("heunEuler", .heunEuler, (16, 0.2), (16, 0.2), (16, 0.2)),
     ("rk4", .rk4, (8, 0.2), (16, 0.2), (8, 0.2)),
     ("dopri5", .dopri5, (8, 0.2), (16, 0.2), (32, 0.4)),
     ("tsit5", .tsit5, (8, 0.4), (32, 0.2), (32, 0.45)),
     ("bs3", bsMethod, (16, 0.2), (16, 0.2), (16, 0.2))]
  for (name, m, (n1, t1'), (n2, t2'), (n3, t3')) in rows do
    checkConvergence "P1" name fNeg 0 1 (⊞[1.0] : Float^[1]) [Float.exp (-1)] m n1 t1'
    checkConvergence "P2" name fOsc 0 5 (⊞[1.0, 0.0] : Float^[2]) [Float.cos 5, -Float.sin 5] m n2 t2'
    checkConvergence "P3" name fRat 0 2 (⊞[1.0] : Float^[1]) [0.2] m n3 t3'

/-- `Examples.lotkaVolterraRK4` (classical RK4, 1500 steps on `[0, 15]` from `(10, 5)`) against
SciPy `solve_ivp`.
SciPy 1.16.2 `solve_ivp(…, method='DOP853', rtol=1e-13, atol=1e-13)` (script
`reference/plan_values.py`) gives `u(15) = (0.7137513780977714, 0.07540779624079567)` with 435 steps
and 5738 evaluations; at `rtol = atol = 1e-14` the first component is `0.7137513780977112`, and
Radau at `1e-13` agrees to `3e-13`, so the reference is good to about `1e-12`. Checked: `t = 15`,
`steps = 1500`, `evals = 6000` (4 stages), `ts`/`xs`/`dxs` have 1501 entries, `x = xs[1500]`, and
the error against the reference is below `1e-6` (measured `3.2e-7`, maximum over components).
Observed order. The error at 1500 steps is still pre-asymptotic (`h = 0.01`; at 750 steps it is
`2.9e-7`, so the error does not yet decrease): measured errors at 1500, 3000, 6000, 12000 steps are
`3.2e-7`, `3.07e-8`, `2.26e-9`, `1.52e-10`, the orders `3.38` (1500 → 3000), `3.77`, `3.90`
(6000 → 12000). So the order between 1500 and 3000 is only checked to lie in `[3.2, 4.2]`, and the
asymptotic order `4` is checked between 6000 and 12000 (`±0.2`). -/
def testLotkaVolterraRK4 : IO Unit := do
  let ref : List Float := [0.7137513780977714, 0.07540779624079567]
  let r := Examples.lotkaVolterraRK4
  expect "LV rk4 t" (r.t == 15)
  expect "LV rk4 steps, evals, status" (r.steps == 1500 && r.evals == 6000 && r.status == .success)
  expect "LV rk4 sizes" (r.ts.size == 1501 && r.xs.size == 1501 && r.dxs.size == 1501)
  let err (n : ℕ) : Float :=
    maxAbsErr (ODE.solveFixedFinal Examples.lotkaVolterraRhs 0 15 (⊞[10.0, 5.0] : Float^[2]) n .rk4).x ref
  expect "LV rk4 x = last node" (sameState r.x r.xs[1500]!)
  expectNear "LV rk4 1500 steps against SciPy DOP853" (maxAbsErr r.x ref) 0 1e-6
  let e1 := err 1500
  let e2 := err 3000
  let e3 := err 6000
  let e4 := err 12000
  let o12 := Float.log (e1 / e2) / Float.log 2
  let o34 := Float.log (e3 / e4) / Float.log 2
  IO.println s!"LV rk4 errors 1500: {sci e1}, 3000: {sci e2}, 6000: {sci e3}, 12000: {sci e4}; orders {o12}, {o34}"
  expect "LV rk4 order 1500 → 3000 is between 3.2 and 4.2" (3.2 ≤ o12 && o12 ≤ 4.2) s!"{o12}"
  expectNear "LV rk4 order 6000 → 12000" o34 4 0.2

/-- The Van der Pol oscillator `u'' = (1 - u²) u' - u` (`μ = 1`) as a first order system. -/
def fVdP (_ : Float) (u : Float^[2]) : Float^[2] :=
  ⊞[u[(1 : Fin 2)], (1 - u[(0 : Fin 2)] ^ 2) * u[(1 : Fin 2)] - u[(0 : Fin 2)]]

/-- `Impl.ODE.initialStep` for the out-of-place `f`, with fresh buffers: the value `|h|`, for the
error norm `errNorm` (default `wrms`). -/
def initialStepOf (f : Float → Float^[2] → Float^[2]) (cfg : ODE.Config Float) (q : ℕ)
    (t0 t1 : Float) (x0 : Float^[2])
    (errNorm : ODE.ErrorNorm Float (Float^[2]) := ODE.ErrorNorm.wrms) : Float :=
  (Impl.ODE.initialStep (fun t x _ => f t x) cfg errNorm q t0 t1 x0 (f t0 x0) (0 : Float^[2])
    (0 : Float^[2])).1

/-- The pieces of the step size control (`Impl/Control.lean`).
`isFsal` is true for `dopri5` and `tsit5` and false for the other named methods and for
`bsMethod`, whose tableau is FSAL-shaped (`fsalReady` is true: `c₀ = 0`, `c₃ = 1`, `b₃ = 0` and the
last row of `a` is `b`); `controlOrder` is 5 for `dopri5`, `tsit5`, `rk4`, 2 for `heunEuler` and 2
for `euler` (step doubling, `1 + 1`). `stepFactor` at `err = 0` is 10 exactly, at `1` it is `0.9`, at
`1e-30` it is clamped to 10, at `1e6` to `0.2`, and after a rejection it is at most `1`. `capStep`
caps by a positive `maxStep` only, and `stepDir` is the sign of `t1 - t0`.

`initialStep` against SciPy 1.16.2 `scipy.integrate._ivp.common.select_initial_step` called
directly (`reference/plan_values.py`, `max_step = inf`, `order = q - 1`):
Lotka–Volterra on `[0, 15]` from `(10, 5)` at `rtol = atol = 1e-8` (`q = 5`)
`0.00570601029626643`; Van der Pol `μ = 1` from `(2, 0)` on `[0, 20]` at the default tolerances
`rtol = 1e-3`, `atol = 1e-6` (`q = 5`) `0.0004997501249375312`; Lotka–Volterra backward on
`[15, 0]` at `1e-8` `0.005670920275557105`. The tolerance is relative `1e-12`; measured: bitwise
agreement for Van der Pol and the backward case, one ulp (`8.7e-19`) for Lotka–Volterra. -/
def testControl : IO Unit := do
  expect "isFsal dopri5, tsit5" (Impl.ODE.isFsal (ODE.Method.dopri5 (R := Float)) &&
    Impl.ODE.isFsal (ODE.Method.tsit5 (R := Float)))
  for (name, m) in [("euler", ODE.Method.euler), ("midpoint", .midpoint), ("heun", .heun),
      ("ralston", .ralston), ("heunEuler", .heunEuler), ("rk4", .rk4), ("bs3", bsMethod)] do
    expect s!"isFsal {name} is false" (!Impl.ODE.isFsal m)
  expect "fsalReady bs3 (FSAL-shaped)" (Impl.ODE.fsalReady bsMethod.tableau)
  expect "fsalReady dopri5, tsit5" (Impl.ODE.fsalReady (ODE.Method.dopri5 (R := Float)).tableau &&
    Impl.ODE.fsalReady (ODE.Method.tsit5 (R := Float)).tableau)
  expect "fsalReady heunEuler, rk4, euler are false"
    (!Impl.ODE.fsalReady (ODE.Method.heunEuler (R := Float)).tableau &&
      !Impl.ODE.fsalReady (ODE.Method.rk4 (R := Float)).tableau &&
      !Impl.ODE.fsalReady (ODE.Method.euler (R := Float)).tableau)
  for (name, m, q) in [("dopri5", ODE.Method.dopri5, 5), ("tsit5", .tsit5, 5), ("rk4", .rk4, 5),
      ("heunEuler", .heunEuler, 2), ("euler", .euler, 2), ("bs3", bsMethod, 3)] do
    expect s!"controlOrder {name}" (Impl.ODE.controlOrder m == q)
  let ctl : Impl.ODE.Controller Float := Impl.ODE.Controller.ofOrder 5
  expect "controller constants" (ctl.safety == 0.9 && ctl.facMin == 0.2 && ctl.facMax == 10 &&
    ctl.expo == -1 / 5)
  expect "stepFactor 0" (Impl.ODE.stepFactor ctl false 0 == 10)
  expectNear "stepFactor 1" (Impl.ODE.stepFactor ctl false 1) 0.9 0
  expect "stepFactor 1e-30" (Impl.ODE.stepFactor ctl false 1e-30 == 10)
  expect "stepFactor 1e6" (Impl.ODE.stepFactor ctl false 1e6 == 0.2)
  expectNear "stepFactor 0.5" (Impl.ODE.stepFactor ctl false 0.5) (0.9 * Float.pow 0.5 (-1 / 5)) 1e-15
  expect "stepFactor rejected 0" (Impl.ODE.stepFactor ctl true 0 == 1)
  expectNear "stepFactor rejected 1" (Impl.ODE.stepFactor ctl true 1) 0.9 0
  expect "stepFactor rejected 1e6" (Impl.ODE.stepFactor ctl true 1e6 == 0.2)
  expectNear "stepFactor rejected 0.5" (Impl.ODE.stepFactor ctl true 0.5) 1 0
  let cap : ODE.Config Float := { maxStep := 0.1 }
  expect "capStep above" (Impl.ODE.capStep cap 0.5 == 0.1)
  expect "capStep below" (Impl.ODE.capStep cap 0.05 == 0.05)
  expect "capStep maxStep = 0 is no cap" (Impl.ODE.capStep ({} : ODE.Config Float) 5 == 5)
  expect "stepDir" (Impl.ODE.stepDir (0 : Float) 1 == 1 && Impl.ODE.stepDir (1 : Float) 0 == -1)
  let tol := 1e-12
  let lv : ODE.Config Float := { rtol := 1e-8, atol := 1e-8 }
  let near (name : String) (got want : Float) : IO Unit :=
    expect s!"initialStep {name}" (Float.abs (got - want) ≤ tol * Float.abs want)
      s!"{got} vs {want}"
  let h1 := initialStepOf Examples.lotkaVolterraRhs lv 5 0 15 ⊞[10.0, 5.0]
  let h2 := initialStepOf fVdP {} 5 0 20 ⊞[2.0, 0.0]
  let h3 := initialStepOf Examples.lotkaVolterraRhs lv 5 15 0 ⊞[10.0, 5.0]
  IO.println s!"initialStep minus SciPy: LV {sci (h1 - 0.00570601029626643)}, VdP {sci (h2 - 0.0004997501249375312)}, LV backward {sci (h3 - 0.005670920275557105)}"
  near "Lotka–Volterra" h1 0.00570601029626643
  near "Van der Pol" h2 0.0004997501249375312
  near "Lotka–Volterra backward" h3 0.005670920275557105
  -- the cap and the interval length
  expect "initialStep maxStep" (initialStepOf Examples.lotkaVolterraRhs { lv with maxStep := 1e-3 } 5
    0 15 ⊞[10.0, 5.0] == 1e-3)
  expect "initialStep interval" (initialStepOf Examples.lotkaVolterraRhs lv 5 0 1e-4 ⊞[10.0, 5.0]
    ≤ 1e-4)

/-- The attempt kernels (`Impl/Attempt.lean`) against `ODE.step` and `ODE.stepError`, every
comparison exact (`==`). The eight named methods and the tableaux `bsMethod` (embedded pair),
`bsNoHat` (step doubling, order 3, `c₀ = 0`) and `lateEuler` (step doubling, `c₀ ≠ 0`, so no reuse
of stage 0) from `(t, x) = (0.2, (0.5, -0.3))` of the forced pendulum, for the steps `0.1`, `0.05`,
`-0.1` (backward), `0.3`, `-0.02`. The buffers (stage buffers, stage argument, error estimate and
for the doubling path `aux`) of one call are passed to the next, and the calls alternate between
`ks[0]` holding `f t x` (`i0 = 1`, `reuse`; only when `c₀ = 0`) and not (`i0 = 0`). Checked:
the candidate against `ODE.step`, the estimate against `ODE.stepError`, `x` untouched, with
`ks[0]` supplied it is `f t x` afterwards, and for the FSAL methods `dopri5`, `tsit5`, `bsMethod`
the last stage `ks[s-1]` is `f (t + h) x'`. -/
def testAttempt : IO Unit := do
  let x0 : Float^[2] := ⊞[0.5, -0.3]
  let t := 0.2
  let steps : List Float := [0.1, 0.05, -0.1, 0.3, -0.02]
  let methods : List (String × ODE.Method Float) :=
    [("euler", .euler), ("midpoint", .midpoint), ("heun", .heun), ("ralston", .ralston),
     ("heunEuler", .heunEuler), ("rk4", .rk4), ("dopri5", .dopri5), ("tsit5", .tsit5),
     ("bs3", bsMethod), ("bs3NoHat", bsNoHat), ("lateEuler", lateEuler)]
  for (name, m) in methods do
    let tab := m.tableau
    let canReuse := Impl.ODE.firstStageIsDerivative tab
    let fsal := Impl.ODE.fsalReady tab
    let mut ks := Vector.replicate m.stages (0 : Float^[2])
    let mut arg : Float^[2] := 0
    let mut err : Float^[2] := 0
    let mut aux : Float^[2] := 0
    let mut n := 0
    for h in steps do
      let reuse := canReuse && n % 2 == 0
      let i0 := if reuse then 1 else 0
      if hs : 0 < m.stages then
        if reuse then ks := ks.set 0 (fTensor t x0) hs
      let wantX := ODE.step m fTensor t h x0
      let wantE := ODE.stepError m fTensor t h x0
      let tag := s!"{name} h={h} reuse={reuse}"
      match tab.bHat with
      | some bHat =>
        let (ks', xn, er) := Impl.ODE.attemptEmbedded tab (tab.b - bHat) fInPlace t h x0 i0 ks arg err
        expect s!"attemptEmbedded {tag} x'" (eq2 xn wantX)
        expect s!"attemptEmbedded {tag} estimate" (eq2 er wantE)
        if hs : 0 < m.stages then
          if reuse then expect s!"attemptEmbedded {tag} ks[0] = f t x" (eq2 ks'[0] (fTensor t x0))
          if fsal then
            let last : Fin m.stages := ⟨m.stages - 1, Nat.sub_lt hs Nat.one_pos⟩
            expect s!"attemptEmbedded {tag} ks[s-1] = f (t + h) x'"
              (eq2 (ks'.get last) (fTensor (t + h) xn))
        ks := ks'; arg := xn; err := er
      | none =>
        let p2 : Float := ((2 ^ m.order : ℕ) : Float)
        let (ks', xn, er, au) :=
          Impl.ODE.attemptDoubling tab (p2 / (p2 - 1)) fInPlace t h x0 reuse ks arg err aux
        expect s!"attemptDoubling {tag} x'" (eq2 xn wantX)
        expect s!"attemptDoubling {tag} estimate" (eq2 er wantE)
        if hs : 0 < m.stages then
          if reuse then expect s!"attemptDoubling {tag} ks[0] = f t x" (eq2 ks'[0] (fTensor t x0))
        ks := ks'; arg := xn; err := er; aux := au
      expect s!"attempt {tag} x untouched" (eq2 x0 ⊞[0.5, -0.3])
      n := n + 1

/-! ### The adaptive solver -/

/-- What the reference adaptive loop reports: the end point, the status, the accepted and rejected
attempts, the points from which an attempt was made, and the start time, start state and step of
every accepted step. -/
structure RefRun (k : ℕ) where
  t : Float
  x : Float^[k]
  status : ODE.Status := .maxSteps
  accepted : ℕ := 0
  rejected : ℕ := 0
  points : ℕ := 0
  ts : Array Float := #[]
  xs : Array (Float^[k]) := #[]
  hs : Array Float := #[]

/-- The step size factor of the `ODE.solve` docstring, written out: `10` for `err = 0`, else
`clamp (0.9 err^(-1/q)) 0.2 10`, at most `1` after a rejection. -/
def refFactor (q : ℕ) (rejected : Bool) (err : Float) : Float :=
  let fac := if err == 0 then 10 else min (max (0.9 * err ^ (-1 / q.toFloat)) 0.2) 10
  if rejected then min 1 fac else fac

/-- `|h|` capped by a positive `cfg.maxStep`. -/
def refCap (cfg : ODE.Config Float) (h : Float) : Float :=
  if 0 < cfg.maxStep then min h cfg.maxStep else h

/-- SciPy's `select_initial_step` (Hairer–Nørsett–Wanner I, §II.4), written out with `ODE.errorNorm`
and the tensor `+`, `-`, `•` (the `ODE.solve` docstring's initial step). -/
def refInitialStep {k : ℕ} (f : Float → Float^[k] → Float^[k]) (cfg : ODE.Config Float) (q : ℕ)
    (t0 t1 : Float) (x0 : Float^[k]) : Float :=
  let f0 := f t0 x0
  let span := (t1 - t0).abs
  let d0 := ODE.errorNorm cfg x0 x0 x0
  let d1 := ODE.errorNorm cfg x0 x0 f0
  let h0 := if d0 < 1e-5 || d1 < 1e-5 then 1e-6 else 0.01 * d0 / d1
  let h0 := min h0 span
  let dh := (if t0 < t1 then 1 else -1) * h0
  let f1 := f (t0 + dh) (x0 + dh • f0)
  let d2 := ODE.errorNorm cfg x0 x0 (f1 - f0) / h0
  let h1 := if max d1 d2 ≤ 2.220446049250313e-16 then max 1e-6 (h0 * 1e-3) else (0.01 / max d1 d2) ^ (1 / q.toFloat)
  refCap cfg (min (min (100 * h0) h1) span)

/-- The reference adaptive loop: plain structural recursion on the attempts left, on `ODE.step`,
`ODE.stepError` and `ODE.errorNorm`, with the rules of the `ODE.solve` docstring (the `|h|` of a
shortened last step is `|t1 − t|`, as in SciPy). `newPoint` says whether the point has had no
attempt yet. -/
def refLoop {k : ℕ} (m : ODE.Method Float) (f : Float → Float^[k] → Float^[k])
    (cfg : ODE.Config Float) (q : ℕ) (t1 dir : Float) :
    ℕ → Float → Float^[k] → Float → Bool → Bool → RefRun k → RefRun k
  | 0, t, x, _, _, _, o => { o with t, x, status := .maxSteps }
  | fuel + 1, t, x, habs, rejected, newPoint, o =>
    if habs < cfg.minStep then { o with t, x, status := .stepTooSmall }
    else
      let h := dir * habs
      let last := 0 ≤ dir * (t + h - t1)
      let h := if last then t1 - t else h
      let o := if newPoint then { o with points := o.points + 1 } else o
      let xNew := ODE.step m f t h x
      let err := ODE.errorNorm cfg x xNew (ODE.stepError m f t h x)
      let habs := refCap cfg (h.abs * refFactor q rejected err)
      if err ≤ 1 then
        let o := { o with
          accepted := o.accepted + 1
          ts := o.ts.push t
          xs := o.xs.push x
          hs := o.hs.push h }
        if last then { o with t := t1, x := xNew, status := .success }
        else refLoop m f cfg q t1 dir fuel (t + h) xNew habs false true o
      else refLoop m f cfg q t1 dir fuel t x habs true false { o with rejected := o.rejected + 1 }

/-- The reference solve from `t0 ≠ t1`: the initial step (`refInitialStep` with
`q = p` for an embedded pair and `p + 1` for step doubling, or `|cfg.initStep|` capped) and
`refLoop` with `cfg.maxSteps` attempts. -/
def refSolve {k : ℕ} (m : ODE.Method Float) (f : Float → Float^[k] → Float^[k]) (t0 t1 : Float)
    (x0 : Float^[k]) (cfg : ODE.Config Float) : RefRun k :=
  let q := if m.tableau.bHat.isSome then m.order else m.order + 1
  let habs := if cfg.initStep == 0 then refInitialStep f cfg q t0 t1 x0 else refCap cfg cfg.initStep.abs
  refLoop m f cfg q t1 (if t0 < t1 then 1 else -1) cfg.maxSteps t0 x0 habs false true
    { t := t0, x := x0 }

/-- How a method counts in the `evals` rule: stages, whether stage 0 is reused (`c₀ = 0`), whether
it is FSAL, whether it has an embedded pair. -/
structure EvalShape where
  s : ℕ
  reuse : Bool
  fsal : Bool
  embedded : Bool

/-- The documented `evals` of a run with the reference counts `o`: 2 for the automatic initial
step; per attempt `s − 1` or `s` (embedded), `3s − 2` or `3s` (doubling), with and without reuse
of stage 0; and with reuse, one call `f tᵢ xᵢ` per point with an attempt that neither FSAL nor the
initial step provided (for FSAL only `t0` with a given initial step). -/
def evalsFormula {k : ℕ} (sh : EvalShape) (auto : Bool) (o : RefRun k) : ℕ :=
  let kernel :=
    if sh.embedded then (if sh.reuse then sh.s - 1 else sh.s)
    else (if sh.reuse then 3 * sh.s - 2 else 3 * sh.s)
  let init := if auto then 2 else 0
  let firsts :=
    if !sh.reuse || o.points = 0 then 0
    else if sh.fsal then (if auto then 0 else 1)
    else if auto then o.points - 1 else o.points
  init + kernel * (o.accepted + o.rejected) + firsts

/-- The checks of `testSolveFinal` for one run: `ODE.solveFinal` against the reference loop, the
same `t` and `x` bitwise, the same status, `steps` the accepted count and `evals` the documented
formula. Returns the reference run. -/
def checkAdaptive {k : ℕ} (tag : String) (m : ODE.Method Float) (sh : EvalShape)
    (f : Float → Float^[k] → Float^[k]) (t0 t1 : Float) (x0 : Float^[k])
    (cfg : ODE.Config Float) : IO (RefRun k) := do
  let r := ODE.solveFinal f t0 t1 x0 m cfg
  let o := refSolve m f t0 t1 x0 cfg
  let want := evalsFormula sh (cfg.initStep == 0) o
  expect s!"solveFinal {tag} t" (r.t == o.t) s!"{r.t} vs {o.t}"
  expect s!"solveFinal {tag} x" (sameState r.x o.x)
  expect s!"solveFinal {tag} status" (r.status == o.status)
  expect s!"solveFinal {tag} steps" (r.steps == o.accepted) s!"{r.steps} vs {o.accepted}"
  expect s!"solveFinal {tag} evals" (r.evals == want)
    s!"{r.evals} vs {want} (accepted {o.accepted}, rejected {o.rejected}, points {o.points})"
  return o

/-- `fNeg` as an in-place right-hand side. -/
def fNegInPlace (t : Float) (x dx : Float^[1]) : Float^[1] :=
  NumLean.CopyInto.copyInto (fNeg t x) dx

/-- A `custom` tableau without stages and with an embedded pair (`x' = x`, estimate `0`). -/
def noStages : ODE.Method Float :=
  .custom (s := 0) { a := 0, b := 0, c := 0, bHat := some 0 } 1

/-- A `custom` tableau without stages and without `b̂` (step doubling). -/
def noStagesDoubling : ODE.Method Float :=
  .custom (s := 0) { a := 0, b := 0, c := 0, bHat := none } 1

/-- `ODE.solveFinal` and `ODE.solveFinalInPlace` (`Impl/Adaptive.lean`).

(a) Against the reference loop `refSolve` (plain recursion on `ODE.step`, `ODE.stepError`,
`ODE.errorNorm`, the docstring's controller rules and the `initialStep` formula written out), for
`dopri5`, `tsit5`, `heunEuler`, `rk4` (step doubling) and `bsMethod` (embedded, FSAL-shaped but not
FSAL), on the forced pendulum on `[0, 10]` from `(0.5, -0.3)` and on `x' = −x` on `[0, 5]` from
`1`. Configurations: the defaults, `rtol = atol = 1e-6`, and `rtol = atol = 1e-6` with the given
`initStep = 1` (several rejections at the start). Agreement: `t` and `x` bitwise (`==`), the same
status, `steps` the accepted count and `evals` the documented formula `evalsFormula` on the
reference counts. So `dopri5` and `tsit5` have `evals = 2 + 6 · (accepted + rejected)` with the
automatic initial step and `1 + 6 · (accepted + rejected)` with a given one (no probe). Measured:
all 30 runs agree bitwise (no tolerance is needed: the attempt kernels give bitwise `ODE.step` and
`ODE.stepError`, and the controller and the initial step make the same operations), with 120
rejected attempts in total, at least one in every `initStep = 1` run; `dopri5` on the pendulum
takes 12 accepted and 4 rejected steps at the defaults, 37 and 3 at `1e-6`, 36 and 4 with
`initStep = 1`, on the decay 7 and 0, 16 and 0, 15 and 1. The tableaux without stages (embedded and doubling) take the
step `x' = x` with estimate `0` and reach `t1` with `evals = 2`.
(b) Status: `t0 = t1` gives `x0`, `.success`, 0 steps, 0 evals; `maxSteps = 0` gives `.maxSteps`
with `x0`, 0 steps and the 2 calls of the initial step; `maxSteps = 3` stops with `.maxSteps`
after 3 attempts; a large `minStep` (`0.5`) stops at once with `.stepTooSmall`, and `minStep =
0.15` with `initStep = 1` and `rtol = atol = 1e-8` after rejections; all as the reference.
(c) `maxStep = 0.05` on `[0, 10]`: every accepted step of the reference has `|h| ≤ 0.05`, the
times seen by an observer of `Impl.ODE.adaptiveSolve` are bitwise the reference's accepted start
times (so the solver takes the same steps), there are at least 200 steps, and at every accepted
step the observer's `ks[0]` is `f tᵢ xᵢ` (the reused or FSAL first stage) and `xᵢ` is the
reference state.
(d) Backward integration from `10` to `-2` ends exactly at `t1 = -2` (`==`), as the reference.
(e) `ODE.solveFinal fTensor` and `ODE.solveFinalInPlace fInPlace` (an in-place right-hand side that
writes into the solver's buffer) agree on all five fields for every method of (a). -/
def testSolveFinal : IO Unit := do
  let methods : List (String × ODE.Method Float × EvalShape) :=
    [("dopri5", .dopri5, ⟨7, true, true, true⟩), ("tsit5", .tsit5, ⟨7, true, true, true⟩),
     ("heunEuler", .heunEuler, ⟨2, true, false, true⟩), ("rk4", .rk4, ⟨4, true, false, false⟩),
     ("bs3", bsMethod, ⟨4, true, false, true⟩)]
  let cfgs : List (String × ODE.Config Float) :=
    [("default", {}), ("1e-6", { rtol := 1e-6, atol := 1e-6 }),
     ("1e-6 initStep 1", { rtol := 1e-6, atol := 1e-6, initStep := 1 })]
  let x0 : Float^[2] := ⊞[0.5, -0.3]
  let mut rejected := 0
  let mut runs := 0
  -- (a)
  for (name, m, sh) in methods do
    for (cname, cfg) in cfgs do
      let o ← checkAdaptive s!"{name} pendulum {cname}" m sh fTensor 0 10 x0 cfg
      expect s!"solveFinal {name} pendulum {cname} success" (o.status == .success)
      let o' ← checkAdaptive s!"{name} decay {cname}" m sh fNeg 0 5 (⊞[1.0] : Float^[1]) cfg
      expect s!"solveFinal {name} decay {cname} success" (o'.status == .success)
      if name == "dopri5" then
        IO.println s!"solveFinal dopri5 {cname}: pendulum accepted {o.accepted}, rejected {o.rejected}; decay accepted {o'.accepted}, rejected {o'.rejected}"
      if cfg.initStep == 1 then
        expect s!"solveFinal {name} {cname} rejects" (0 < o.rejected && 0 < o'.rejected)
      rejected := rejected + o.rejected + o'.rejected
      runs := runs + 2
  for (name, m) in [("noStages", noStages), ("noStagesDoubling", noStagesDoubling)] do
    let o ← checkAdaptive name m ⟨0, false, false, m.tableau.bHat.isSome⟩ fTensor 0 10 x0 {}
    let r := ODE.solveFinal fTensor 0 10 x0 m {}
    expect s!"solveFinal {name}" (r.status == .success && r.t == 10 && sameState r.x x0 &&
      r.evals == 2 && o.status == .success)
  IO.println s!"solveFinal: {runs} runs against the reference loop, {rejected} rejected attempts"
  -- (b)
  for (name, m, sh) in methods do
    let r := ODE.solveFinal fTensor 0.3 0.3 x0 m {}
    expect s!"solveFinal {name} t0 = t1" (r.status == .success && r.t == 0.3 &&
      sameState r.x x0 && r.steps == 0 && r.evals == 0)
    let r := ODE.solveFinal fTensor 0 10 x0 m { maxSteps := 0 }
    expect s!"solveFinal {name} maxSteps = 0" (r.status == .maxSteps && r.t == 0 &&
      sameState r.x x0 && r.steps == 0 && r.evals == 2)
    let o ← checkAdaptive s!"{name} maxSteps = 3" m sh fTensor 0 10 x0 { maxSteps := 3 }
    expect s!"solveFinal {name} maxSteps = 3" (o.status == .maxSteps &&
      o.accepted + o.rejected == 3)
    let o ← checkAdaptive s!"{name} minStep 0.5" m sh fTensor 0 10 x0 { minStep := 0.5 }
    expect s!"solveFinal {name} minStep 0.5" (o.status == .stepTooSmall && o.accepted == 0)
    let o ← checkAdaptive s!"{name} minStep 0.15" m sh fTensor 0 10 x0
      { rtol := 1e-8, atol := 1e-8, initStep := 1, minStep := 0.15 }
    expect s!"solveFinal {name} minStep 0.15" (o.status == .stepTooSmall && 0 < o.rejected)
      s!"{repr o.status}, accepted {o.accepted}, rejected {o.rejected}, steps {o.hs.toList.take 5}"
  -- (c)
  let cfgMax : ODE.Config Float := { maxStep := 0.05 }
  for (name, m, sh) in methods do
    let o ← checkAdaptive s!"{name} maxStep" m sh fTensor 0 10 x0 cfgMax
    expect s!"solveFinal {name} maxStep bounds the reference steps" (o.hs.all (·.abs ≤ 0.05))
    let e := Impl.ODE.adaptiveSolve fInPlace 0 10 x0 m cfgMax ODE.ErrorNorm.wrms
      (fun (acc : Array (Float × Float^[2] × Bool)) t x ks =>
        if hs : 0 < m.stages then acc.push (t, x, eq2 ks[0] (fTensor t x)) else acc)
      #[] Impl.ODE.noEvent ()
    let r := e.result
    let seen := e.acc
    expect s!"adaptiveSolve {name} maxStep steps" (200 ≤ r.steps && r.steps == seen.size &&
      seen.size == o.ts.size)
    for i in [0:seen.size] do
      let (t, x, k0) := seen[i]!
      expect s!"adaptiveSolve {name} observer t [{i}]" (t == o.ts[i]!)
      expect s!"adaptiveSolve {name} observer x [{i}]" (eq2 x o.xs[i]!)
      expect s!"adaptiveSolve {name} observer ks[0] = f t x [{i}]" k0
  -- (d)
  for (name, m, sh) in methods do
    let o ← checkAdaptive s!"{name} backward" m sh fTensor 10 (-2) x0 {}
    let r := ODE.solveFinal fTensor 10 (-2) x0 m {}
    expect s!"solveFinal {name} backward ends at t1" (o.status == .success && r.t == -2)
  -- (e)
  for (name, m, _) in methods do
    for (cname, cfg) in cfgs do
      let a := ODE.solveFinal fTensor 0 10 x0 m cfg
      let b := ODE.solveFinalInPlace fInPlace 0 10 x0 m cfg
      expect s!"solveFinalInPlace {name} {cname}" (a.t == b.t && sameState a.x b.x &&
        a.status == b.status && a.steps == b.steps && a.evals == b.evals)
      let a := ODE.solveFinal fNeg 0 5 (⊞[1.0] : Float^[1]) m cfg
      let b := ODE.solveFinalInPlace fNegInPlace 0 5 (⊞[1.0] : Float^[1]) m cfg
      expect s!"solveFinalInPlace {name} decay {cname}" (a.t == b.t && sameState a.x b.x &&
        a.status == b.status && a.steps == b.steps && a.evals == b.evals)

/-- The five fields of two final results, bitwise (`==`). -/
def sameFinal (a b : ODE.FinalResult Float (Float^[2])) : Bool :=
  a.t == b.t && eq2 a.x b.x && a.status == b.status && a.steps == b.steps && a.evals == b.evals

/-- The checks of `testSolve` for one run of `ODE.solve fTensor t0 t1 x0 m cfg`; returns the result.
* `(solve …).final` equals `solveFinal …` and `solveFinalInPlace fInPlace …` on all five fields,
  bitwise.
* `ts`, `xs`, `dxs` have `steps + 1` entries, start at `(t0, x0)` and end at `(t, x)`; on success
  `t = t1 = ts.back`.
* `ts` moves strictly towards `t1` and stays inside the interval.
* `dxs[i] = f ts[i] xs[i]` bitwise, except the end point of an FSAL method after a step (where the
  derivative is the last stage `f (t + h) x'` at `t + h ≈ t1`, not `f t1 x'`): there to `1e-9`.
* Each accepted step agrees with `ODE.step f ts[i] (ts[i+1] − ts[i]) xs[i]` to `1e-10` in each
  component (the loop's `h` and `ts[i+1] − ts[i]` differ by rounding, a few ulps of `t`, relative
  `1e-14` of `h`) and its `errorNorm` is `≤ 1 + 1e-6` (it is `≤ 1` in the loop, the margin covers the
  same rounding). -/
def checkSolve (tag : String) (m : ODE.Method Float) (t0 t1 : Float) (x0 : Float^[2])
    (cfg : ODE.Config Float) : IO (ODE.Result Float (Float^[2])) := do
  let r := ODE.solve fTensor t0 t1 x0 m cfg
  expect s!"solve {tag} final = solveFinal" (sameFinal r.final (ODE.solveFinal fTensor t0 t1 x0 m cfg))
  expect s!"solve {tag} final = solveFinalInPlace"
    (sameFinal r.final (ODE.solveFinalInPlace fInPlace t0 t1 x0 m cfg))
  expect s!"solve {tag} sizes" (r.ts.size == r.steps + 1 && r.xs.size == r.steps + 1 &&
    r.dxs.size == r.steps + 1) s!"{r.ts.size}, {r.xs.size}, {r.dxs.size}, steps {r.steps}"
  expect s!"solve {tag} start" (r.ts[0]! == t0 && eq2 r.xs[0]! x0)
  expect s!"solve {tag} end" (r.ts[r.steps]! == r.t && eq2 r.xs[r.steps]! r.x)
  if r.status == .success then
    expect s!"solve {tag} success: t = t1" (r.t == t1)
  else
    expect s!"solve {tag} no success: t short of t1" (r.t != t1)
  let dir : Float := if t0 < t1 then 1 else -1
  let fsalEnd := Impl.ODE.isFsal m && 0 < r.steps
  for i in [0:r.steps + 1] do
    expect s!"solve {tag} ts[{i}] inside" (0 ≤ dir * (r.ts[i]! - t0) && 0 ≤ dir * (t1 - r.ts[i]!))
    if i < r.steps then
      expect s!"solve {tag} ts[{i}] strictly monotone" (0 < dir * (r.ts[i+1]! - r.ts[i]!))
        s!"{r.ts[i]!}, {r.ts[i+1]!}"
      let h := r.ts[i+1]! - r.ts[i]!
      let xn := ODE.step m fTensor r.ts[i]! h r.xs[i]!
      let d := xn - r.xs[i+1]!
      expect s!"solve {tag} step {i} agrees with ODE.step"
        (d[(0 : Fin 2)].abs ≤ 1e-10 && d[(1 : Fin 2)].abs ≤ 1e-10) s!"{d[(0 : Fin 2)]}, {d[(1 : Fin 2)]}"
      let err := ODE.errorNorm cfg r.xs[i]! xn (ODE.stepError m fTensor r.ts[i]! h r.xs[i]!)
      expect s!"solve {tag} step {i} accepted" (err ≤ 1 + 1e-6) s!"{err}"
    let want := fTensor r.ts[i]! r.xs[i]!
    if i == r.steps && fsalEnd then
      let d := r.dxs[i]! - want
      expect s!"solve {tag} dxs[{i}] (FSAL end)"
        (d[(0 : Fin 2)].abs ≤ 1e-9 && d[(1 : Fin 2)].abs ≤ 1e-9)
    else
      expect s!"solve {tag} dxs[{i}] = f ts[{i}] xs[{i}]" (eq2 r.dxs[i]! want)
  return r

/-- `ODE.solve` (`Impl/Adaptive.lean`) on the forced pendulum from `(0.5, -0.3)`: forward on
`[0, 10]` and backward on `[10, -2]`, for the eight named methods and the test tableaux `bsMethod`,
`bsNoHat` (embedded `b̂` dropped: step doubling) and `lateEuler` (`c₀ ≠ 0`: no reuse of stage 0, so
the extra calls for `dxs`). The configurations are the defaults, `initStep = 1` (rejections at the
start), `maxSteps = 3` and `maxSteps = 1` with `initStep = 1` (stops with `.maxSteps` after a
rejection or a few steps) and `minStep = 0.5` (`.stepTooSmall` at once). All checks of `checkSolve`
for every run; `t0 = t1` gives the one-point arrays, `.success`, no step and no call. Measured: all
110 runs pass (6389 stored points), the interior `dxs` entries are bitwise `f` at the point (also
for FSAL, whose first stage is the previous last stage at the same `t + h`). -/
def testSolve : IO Unit := do
  let x0 : Float^[2] := ⊞[0.5, -0.3]
  let methods : List (String × ODE.Method Float) :=
    [("euler", .euler), ("midpoint", .midpoint), ("heun", .heun), ("ralston", .ralston),
     ("heunEuler", .heunEuler), ("rk4", .rk4), ("dopri5", .dopri5), ("tsit5", .tsit5),
     ("bs3", bsMethod), ("bsNoHat", bsNoHat), ("lateEuler", lateEuler)]
  let cfgs : List (String × ODE.Config Float) :=
    [("default", {}), ("initStep 1", { initStep := 1 }), ("maxSteps 3", { maxSteps := 3 }),
     ("initStep 1, maxSteps 1", { initStep := 1, maxSteps := 1 }), ("minStep 0.5", { minStep := 0.5 })]
  let mut runs := 0
  let mut points := 0
  for (name, m) in methods do
    for (t0, t1, dname) in [(0.0, 10.0, "forward"), (10.0, -2.0, "backward")] do
      for (cname, cfg) in cfgs do
        let r ← checkSolve s!"{name} {dname} {cname}" m t0 t1 x0 cfg
        runs := runs + 1
        points := points + r.ts.size
        if cname == "default" then
          expect s!"solve {name} {dname} success" (r.status == .success && 0 < r.steps)
        if cname == "maxSteps 3" then
          expect s!"solve {name} {dname} maxSteps" (r.status == .maxSteps)
        if cname == "minStep 0.5" then
          expect s!"solve {name} {dname} minStep" (r.status == .stepTooSmall && r.steps == 0 &&
            r.ts.size == 1)
    -- `t0 = t1`
    let r := ODE.solve fTensor 0.3 0.3 x0 m {}
    expect s!"solve {name} t0 = t1" (r.t == 0.3 && eq2 r.x x0 && r.ts == #[0.3] && r.xs.size == 1 &&
      eq2 r.xs[0]! x0 && r.dxs.size == 1 && eq2 r.dxs[0]! (fTensor 0.3 x0) && r.status == .success &&
      r.steps == 0 && r.evals == 0)
  IO.println s!"solve: {runs} runs, {points} stored points"

/-- The right-hand side `x' = −2 t x²` (solution `1 / (1 + t²)` from `x(0) = 1`). -/
def fQuadDecay (t : Float) (u : Float^[1]) : Float^[1] := ⊞[-2 * t * u[(0 : Fin 1)] ^ 2]

/-- One row of `testSolveSciPy`: the problem (`f`, `[t0, t1]`, `x0`, `cfg`), the reference (DOP853 at
`rtol = atol = 1e-13`, or the exact solution), and SciPy's `solve_ivp` runs of `RK45` and `RK23` at
the same tolerances: final state, accepted steps `len(t) − 1`, rejected steps and `nfev`. -/
structure SciPyRow (k : ℕ) where
  name : String
  f : Float → Float^[k] → Float^[k]
  t0 : Float
  t1 : Float
  x0 : Float^[k]
  cfg : ODE.Config Float
  ref : List Float
  rk45 : List Float
  acc45 : ℕ
  rej45 : ℕ
  nfev45 : ℕ
  rk23 : List Float
  acc23 : ℕ
  rej23 : ℕ
  nfev23 : ℕ

/-- Checks of one `SciPyRow`, with `scale = atol + rtol · max |ref|`: (1) `dopri5` against RK45:
`.success`, `steps` = accepted, rejected `(evals − 2) / 6 − steps` and `evals` = `nfev`, all exactly;
the final state within `stateTol` (componentwise, absolute) of RK45's; the error against the
reference below `mult · scale`. (2) `bsMethod` (the Bogacki–Shampine tableau, not FSAL here) against
RK23: accepted and rejected steps exactly, with `evals = nfev + accepted − 1` (our `custom` tableau
recomputes the first stage `f tᵢ xᵢ` of every step but the first, which RK23's FSAL gets from the
previous step: the `evals` rule of `Impl/Adaptive.lean`), the state within `stateTol`. (3) `tsit5`,
`rk4` (step doubling) and `heunEuler` (with `maxSteps = 500000`) succeed, with the error against the
reference below `mult · scale`. -/
def checkSciPyRow {k : ℕ} (row : SciPyRow k) (stateTol mult : Float) : IO Unit := do
  let n := row.name
  let scale := row.cfg.atol + row.cfg.rtol * (row.ref.foldl (fun m v => max m v.abs) 0)
  -- (1)
  let r := ODE.solveFinal row.f row.t0 row.t1 row.x0 .dopri5 row.cfg
  let rej := (r.evals - 2) / 6 - r.steps
  let dS := maxAbsErr r.x row.rk45
  let eOurs := maxAbsErr r.x row.ref
  IO.println s!"{n}: dopri5 steps {r.steps} (RK45 {row.acc45}), rejected {rej} ({row.rej45}), evals {r.evals} ({row.nfev45}), |x - RK45| {sci dS}, error {sci eOurs}/{sci scale}"
  expect s!"{n} dopri5 success" (r.status == .success && r.t == row.t1)
  expect s!"{n} dopri5 steps" (r.steps == row.acc45) s!"{r.steps} vs {row.acc45}"
  expect s!"{n} dopri5 rejected" (rej == row.rej45) s!"{rej} vs {row.rej45}"
  expect s!"{n} dopri5 evals" (r.evals == row.nfev45) s!"{r.evals} vs {row.nfev45}"
  expect s!"{n} dopri5 state vs RK45" (dS ≤ stateTol) s!"{dS}"
  expect s!"{n} dopri5 error below {mult} tolerances" (eOurs ≤ mult * scale) s!"{eOurs} vs {mult} * {scale}"
  -- (2)
  let r := ODE.solveFinal row.f row.t0 row.t1 row.x0 bsMethod row.cfg
  let nfev := r.evals + 1 - r.steps
  let rej := (nfev - 2) / 3 - r.steps
  let dS := maxAbsErr r.x row.rk23
  IO.println s!"{n}: bs3 steps {r.steps} (RK23 {row.acc23}), rejected {rej} ({row.rej23}), evals {r.evals} (nfev {row.nfev23} + accepted - 1 = {row.nfev23 + row.acc23 - 1}), |x - RK23| {sci dS}"
  expect s!"{n} bs3 success" (r.status == .success)
  expect s!"{n} bs3 steps" (r.steps == row.acc23) s!"{r.steps} vs {row.acc23}"
  expect s!"{n} bs3 rejected" (rej == row.rej23) s!"{rej} vs {row.rej23}"
  expect s!"{n} bs3 evals" (r.evals + 1 == row.nfev23 + row.acc23) s!"{r.evals} vs {row.nfev23} + {row.acc23} - 1"
  expect s!"{n} bs3 state vs RK23" (dS ≤ stateTol) s!"{dS}"
  -- (3)
  for (mname, m) in [("tsit5", ODE.Method.tsit5), ("rk4", .rk4), ("heunEuler", .heunEuler)] do
    let r := ODE.solveFinal row.f row.t0 row.t1 row.x0 m { row.cfg with maxSteps := 500000 }
    let e := maxAbsErr r.x row.ref
    IO.println s!"{n}: {mname} steps {r.steps}, evals {r.evals}, error {sci e} = {sci (e / scale)} tol"
    expect s!"{n} {mname} success" (r.status == .success && r.t == row.t1)
    expect s!"{n} {mname} error" (e ≤ mult * scale) s!"{e} vs {mult} * {scale}"

/-- `ODE.solve` and `ODE.solveFinal` against SciPy 1.16.2 `solve_ivp` (values from the 'ODE Phase 3'
section of `reference/plan_values.py`; RK45 is `dopri5`, RK23 is `bsMethod`, the reference is DOP853
at `rtol = atol = 1e-13` or the exact solution), on seven problems (Lotka–Volterra `Examples.lotkaVolterraRhs`
from `(10, 5)`, Van der Pol `μ = 1` from `(2, 0)`, `x' = −2 t x²`, `x(0) = 1`, exact `x(2) = 1/5`).
Rows `(name: RK45 accepted/rejected/nfev; RK23 accepted/rejected/nfev)`:
* LV `[0,15]` `rtol = atol = 1e-8`: 406/20/2558; 5338/0/16016. State RK45 `(0.7137515225617398,
  0.07540778536723701)`, RK23 `(0.7137477173109702, 0.07540807413832076)`, reference (DOP853, Phase 2)
  `(0.7137513780977714, 0.07540779624079567)`.
* LV `[0,15]` defaults (`1e-3`, `1e-6`): 56/22/470; 170/27/593. RK45 `(0.5820213744817322,
  0.09165411804634419)`, RK23 `(0.6221306849235737, 0.08328439213208733)`.
* LV backward `[15,0]` `1e-8`: 398/18/2498; 5172/0/15518. RK45 `(0.7997678710111579,
  0.06308395849012316)`, RK23 `(0.7997716894198759, 0.06308312214857471)`, DOP853 `(0.7997686339576189,
  0.06308379562255731)`.
* VdP `[0,20]` defaults: 52/20/434; 130/37/503. RK45 `(2.0093526974628224, 0.02919124864433592)`, RK23
  `(2.0069434259138617, -0.04763838613301539)`, DOP853 `(2.0081497621749382, -0.042508875273136626)`.
* VdP `[0,20]` `rtol = 1e-6`, `atol = 1e-9`: 176/63/1436; 1320/41/4085. RK45 `(2.008149233804052,
  -0.04251733298404667)`, RK23 `(2.008148822568585, -0.04251126059201142)`, same DOP853.
* `x' = −2 t x²` `[0,2]` defaults: 8/1/56; 11/1/38. RK45 `0.20075019814252082`, RK23
  `0.19729124846149015`, exact `0.2` (DOP853 `0.19999999999999712`).
* The same at `rtol = 1e-8`, `atol = 1e-10`: 32/3/212; 336/5/1025. RK45 `0.20000000115674751`, RK23
  `0.1999999906295731`.

Measured (no implementation change was needed): every accepted count, rejected count and `evals` of
`dopri5` equal RK45's and those of `bsMethod` equal RK23's (with `evals = nfev + accepted − 1`);
the SciPy and Lean step sequences coincide, including the rejections. Final states differ from SciPy's
by at most `1.5e-11` (VdP defaults; at most `6e-13` elsewhere; the sums of the stages are taken in
different orders), so `stateTol = 1e-9`. Errors against the reference, as multiples of
`atol + rtol · max |ref|`: `dopri5` 0.6 to 185 (185 on LV defaults, 42 on LV backward, 36 on VdP
defaults, 8 on LV `1e-8`: the global error exceeds the local tolerance on the oscillating
problems), `tsit5` 0.4 to 22, `rk4` (step doubling) 1 to 513 (LV backward; its global error grows
with the steps), `heunEuler` 0.6 to 8.4 (at the tight tolerances it takes up to 236274 steps). So
`mult = 600` bounds all of them. `Examples.lotkaVolterra` is computable (`solve` is implemented) and
`ODE.solveFinal` on its data equals `Examples.lotkaVolterra.final` bitwise. -/
def testSolveSciPy : IO Unit := do
  let lv : ODE.Config Float := { rtol := 1e-8, atol := 1e-8 }
  checkSciPyRow ({
    name := "LV 1e-8",
    f := Examples.lotkaVolterraRhs,
    t0 := 0, t1 := 15, x0 := (⊞[10.0, 5.0] : Float^[2]), cfg := lv,
    ref := [0.7137513780977714, 0.07540779624079567],
    rk45 := [0.7137515225617398, 0.07540778536723701], acc45 := 406, rej45 := 20, nfev45 := 2558,
    rk23 := [0.7137477173109702, 0.07540807413832076], acc23 := 5338, rej23 := 0, nfev23 := 16016 } : SciPyRow 2) 1e-9 600
  checkSciPyRow ({
    name := "LV defaults",
    f := Examples.lotkaVolterraRhs,
    t0 := 0, t1 := 15, x0 := (⊞[10.0, 5.0] : Float^[2]), cfg := {},
    ref := [0.7137513780977714, 0.07540779624079567],
    rk45 := [0.5820213744817322, 0.09165411804634419], acc45 := 56, rej45 := 22, nfev45 := 470,
    rk23 := [0.6221306849235737, 0.08328439213208733], acc23 := 170, rej23 := 27, nfev23 := 593 } : SciPyRow 2) 1e-9 600
  checkSciPyRow ({
    name := "LV backward 1e-8",
    f := Examples.lotkaVolterraRhs,
    t0 := 15, t1 := 0, x0 := (⊞[10.0, 5.0] : Float^[2]), cfg := lv,
    ref := [0.7997686339576189, 0.06308379562255731],
    rk45 := [0.7997678710111579, 0.06308395849012316], acc45 := 398, rej45 := 18, nfev45 := 2498,
    rk23 := [0.7997716894198759, 0.06308312214857471], acc23 := 5172, rej23 := 0, nfev23 := 15518 } : SciPyRow 2) 1e-9 600
  checkSciPyRow ({
    name := "VdP defaults",
    f := fVdP,
    t0 := 0, t1 := 20, x0 := (⊞[2.0, 0.0] : Float^[2]), cfg := {},
    ref := [2.0081497621749382, -0.042508875273136626],
    rk45 := [2.0093526974628224, 0.02919124864433592], acc45 := 52, rej45 := 20, nfev45 := 434,
    rk23 := [2.0069434259138617, -0.04763838613301539], acc23 := 130, rej23 := 37, nfev23 := 503 } : SciPyRow 2) 1e-9 600
  checkSciPyRow ({
    name := "VdP 1e-6/1e-9",
    f := fVdP,
    t0 := 0, t1 := 20, x0 := (⊞[2.0, 0.0] : Float^[2]), cfg := { rtol := 1e-6, atol := 1e-9 },
    ref := [2.0081497621749382, -0.042508875273136626],
    rk45 := [2.008149233804052, -0.04251733298404667], acc45 := 176, rej45 := 63, nfev45 := 1436,
    rk23 := [2.008148822568585, -0.04251126059201142], acc23 := 1320, rej23 := 41, nfev23 := 4085 } : SciPyRow 2) 1e-9 600
  checkSciPyRow ({
    name := "quad decay defaults",
    f := fQuadDecay,
    t0 := 0, t1 := 2, x0 := (⊞[1.0] : Float^[1]), cfg := {},
    ref := [0.2],
    rk45 := [0.20075019814252082], acc45 := 8, rej45 := 1, nfev45 := 56,
    rk23 := [0.19729124846149015], acc23 := 11, rej23 := 1, nfev23 := 38 } : SciPyRow 1) 1e-9 600
  checkSciPyRow ({
    name := "quad decay 1e-8/1e-10",
    f := fQuadDecay,
    t0 := 0, t1 := 2, x0 := (⊞[1.0] : Float^[1]), cfg := { rtol := 1e-8, atol := 1e-10 },
    ref := [0.2],
    rk45 := [0.20000000115674751], acc45 := 32, rej45 := 3, nfev45 := 212,
    rk23 := [0.1999999906295731], acc23 := 336, rej23 := 5, nfev23 := 1025 } : SciPyRow 1) 1e-9 600
  let a := ODE.solveFinal Examples.lotkaVolterraRhs 0 15 (⊞[10.0, 5.0] : Float^[2]) .dopri5 { rtol := 1e-8, atol := 1e-8 }
  expect "solveFinal = Examples.lotkaVolterra.final" (sameFinal a Examples.lotkaVolterra.final)

/-- The normwise error test `ErrorNorm.normwise` (`‖e‖₂ / (atol + rtol · max ‖x‖₂
‖x'‖₂)`, the Euclidean `‖·‖₂` of `Float^[2]`) in `ODE.solve` and in the initial step,
against the `l2` column of `reference/ode_error_norm.py` (SciPy 1.16.2 `RK45` with the ratio
replaced; the table of the generalization plan's Q3). `dopri5`, accepted/rejected/`evals`:
Lotka–Volterra `1e-8` 400/25/2552, defaults 51/13/386, backward `1e-8` 388/20/2450; Van der Pol
defaults 47/17/386, `1e-6/1e-9` 148/45/1160; the final states agree to `1e-7` (the script prints
nine digits). The initial steps `select_initial_step` (`rtol = atol = 1e-8` on `[0, 15]`, the
defaults on `[0, 20]` for Van der Pol, `[15, 0]` backward) are `0.005534465915429862`,
`0.07944076516659533` and `0.005502393892376133` to `1e-12` (relative). The storing `ODE.solve`
and `ODE.solveFinal` agree on all of them. -/
def testNormwise : IO Unit := do
  let nw : ODE.ErrorNorm Float (Float^[2]) := ODE.ErrorNorm.normwise
  let lv : ODE.Config Float := { rtol := 1e-8, atol := 1e-8 }
  let near (name : String) (got want : Float) : IO Unit :=
    expect s!"normwise initialStep {name}" (Float.abs (got - want) ≤ 1e-12 * Float.abs want)
      s!"{got} vs {want}"
  near "Lotka–Volterra" (initialStepOf Examples.lotkaVolterraRhs lv 5 0 15 ⊞[10.0, 5.0] nw)
    0.005534465915429862
  near "Van der Pol" (initialStepOf fVdP {} 5 0 20 ⊞[2.0, 0.0] nw) 0.07944076516659533
  near "Lotka–Volterra backward" (initialStepOf Examples.lotkaVolterraRhs lv 5 15 0 ⊞[10.0, 5.0] nw)
    0.005502393892376133
  let rows : List (String × (Float → Float^[2] → Float^[2]) × Float × Float × ODE.Config Float ×
      ℕ × ℕ × ℕ × List Float) := [
    ("LV 1e-8", Examples.lotkaVolterraRhs, 0, 15, lv, 400, 25, 2552, [0.713751812, 0.0754077652]),
    ("LV defaults", Examples.lotkaVolterraRhs, 0, 15, {}, 51, 13, 386, [0.902218537, 0.0650938597]),
    ("LV backward 1e-8", Examples.lotkaVolterraRhs, 15, 0, lv, 388, 20, 2450,
      [0.799767789, 0.0630839771]),
    ("VdP defaults", fVdP, 0, 20, {}, 47, 17, 386, [2.00872125, -0.0301612423]),
    ("VdP 1e-6/1e-9", fVdP, 0, 20, { rtol := 1e-6, atol := 1e-9 }, 148, 45, 1160,
      [2.00814939, -0.0425217009])]
  for (name, f, t0, t1, cfg, acc, rej, nfev, state) in rows do
    let x0 : Float^[2] := if name.startsWith "VdP" then ⊞[2.0, 0.0] else ⊞[10.0, 5.0]
    let r := ODE.solveFinal f t0 t1 x0 .dopri5 cfg nw
    let rejected := (r.evals - 2) / 6 - r.steps
    let d := maxAbsErr r.x state
    IO.println s!"normwise {name}: dopri5 steps {r.steps} ({acc}), rejected {rejected} ({rej}), evals {r.evals} ({nfev}), |x - RK45 l2| {sci d}"
    expect s!"normwise {name} success" (r.status == .success && r.t == t1)
    expect s!"normwise {name} steps" (r.steps == acc) s!"{r.steps} vs {acc}"
    expect s!"normwise {name} rejected" (rejected == rej) s!"{rejected} vs {rej}"
    expect s!"normwise {name} evals" (r.evals == nfev) s!"{r.evals} vs {nfev}"
    expect s!"normwise {name} state" (d ≤ 1e-7) s!"{d}"
    let s := ODE.solve f t0 t1 x0 .dopri5 cfg nw
    expect s!"normwise {name} solve = solveFinal" (sameFinal s.final r)

/-! ## Dense output -/

/-- The Euclidean norm of `x - want`. -/
def euclid {k : ℕ} (x : Float^[k]) (want : List Float) : Float :=
  Float.sqrt ((List.finRange k).foldl (fun m i => m + (x[i] - want[i]!) ^ 2) 0)

/-- The interpolant `Impl.ODE.hermite` of the piece `[ts[i], ts[i+1]]` of `r` at `t`. -/
def pieceAt {k : ℕ} (r : ODE.Result Float (Float^[k])) (i : ℕ) (t : Float) : Float^[k] :=
  Impl.ODE.hermite r.ts[i]! r.ts[i+1]! r.xs[i]! r.xs[i+1]! r.dxs[i]! r.dxs[i+1]! t

/-- `Impl.ODE.findStep` on increasing and decreasing times (including two points and one point),
and `Result.eval` on results with no, one and two points. -/
def testFindStep : IO Unit := do
  let inc : Array Float := #[0, 1, 2, 3]
  for (t, want) in [(-1.0, 0), (0.0, 0), (0.5, 0), (1.0, 1), (1.5, 1), (2.0, 2), (2.5, 2), (3.0, 2),
      (10.0, 2)] do
    expect s!"findStep inc {t}" (Impl.ODE.findStep inc t == want) s!"{Impl.ODE.findStep inc t}"
  let dec : Array Float := #[3, 2, 1, 0]
  for (t, want) in [(4.0, 0), (3.0, 0), (2.5, 0), (2.0, 1), (1.5, 1), (1.0, 2), (0.5, 2), (0.0, 2),
      (-1.0, 2)] do
    expect s!"findStep dec {t}" (Impl.ODE.findStep dec t == want) s!"{Impl.ODE.findStep dec t}"
  for (ts, t, want) in [((#[0, 1] : Array Float), -1.0, 0), (#[0, 1], 0.5, 0), (#[0, 1], 1.0, 0),
      (#[0, 1], 5.0, 0), (#[1, 0], 5.0, 0), (#[1, 0], 0.5, 0), (#[1, 0], -5.0, 0), (#[2], 3.0, 0),
      (#[], 3.0, 0)] do
    expect s!"findStep {ts} {t}" (Impl.ODE.findStep ts t == want) s!"{Impl.ODE.findStep ts t}"
  -- many nodes: the largest index with `ts[i] ≤ t` (capped at `n - 2`), both directions
  let big : Array Float := (Array.range 101).map fun i => 0.25 * i.toFloat + 0.001 * i.toFloat ^ 2
  let bigDec := big.reverse
  for j in [0:3000] do
    let t := -2 + 0.0173 * j.toFloat
    let wantInc := (List.range 100).foldl (fun m i => if big[i]! ≤ t then i else m) 0
    expect s!"findStep big inc {t}" (Impl.ODE.findStep big t == wantInc) s!"{Impl.ODE.findStep big t} vs {wantInc}"
    let wantDec := (List.range 100).foldl (fun m i => if t ≤ bigDec[i]! then i else m) 0
    expect s!"findStep big dec {t}" (Impl.ODE.findStep bigDec t == wantDec)
      s!"{Impl.ODE.findStep bigDec t} vs {wantDec}"
  -- results with 0, 1 and 2 points
  let empty : ODE.Result Float (Float^[2]) :=
    { t := 0, x := ⊞[0.0, 0.0], ts := #[], xs := #[], dxs := #[], status := .success, steps := 0,
      evals := 0 }
  expect "eval: no points" (eq2 (empty.eval 1.5) ⊞[0.0, 0.0])
  let one : ODE.Result Float (Float^[2]) :=
    { t := 0.3, x := ⊞[1.0, 2.0], ts := #[0.3], xs := #[⊞[1.0, 2.0]], dxs := #[⊞[5.0, 6.0]],
      status := .success, steps := 0, evals := 0 }
  for t in [-1.0, 0.3, 0.7, 100.0] do
    expect s!"eval: one point at {t}" (eq2 (one.eval t) ⊞[1.0, 2.0])
  let r0 := ODE.solve fTensor 0.3 0.3 (⊞[0.5, -0.3] : Float^[2]) .dopri5
  expect "eval: solve with t0 = t1" (eq2 (r0.eval 0.3) ⊞[0.5, -0.3] && eq2 (r0.eval 2) ⊞[0.5, -0.3])
  let two : ODE.Result Float (Float^[2]) :=
    { t := 1, x := ⊞[3.0, 4.0], ts := #[0, 1], xs := #[⊞[1.0, 2.0], ⊞[3.0, 4.0]],
      dxs := #[⊞[0.0, 0.0], ⊞[0.0, 0.0]], status := .success, steps := 1, evals := 0 }
  expect "eval: two points, ends" (eq2 (two.eval 0) ⊞[1.0, 2.0] && eq2 (two.eval 1) ⊞[3.0, 4.0])
  -- zero end slopes: the smoothstep `h01`
  let mid := two.eval 0.5
  expect "eval: two points, middle" (eq2 mid ⊞[2.0, 3.0]) s!"{mid[(0 : Fin 2)]}, {mid[(1 : Fin 2)]}"
  IO.println "findStep, eval on 0, 1, 2 points: passed"

/-- The cubic `p` and its derivative on the nodes `ts`: `Result.eval` reproduces it up to rounding
inside and beyond the nodes, for increasing and for decreasing `ts`. -/
def testEvalCubic : IO Unit := do
  let p (t : Float) : Float^[2] := ⊞[1 + 2 * t - 3 * t ^ 2 + 0.5 * t ^ 3, -1 + t + 0.25 * t ^ 3]
  let dp (t : Float) : Float^[2] := ⊞[2 - 6 * t + 1.5 * t ^ 2, 1 + 0.75 * t ^ 2]
  let mk (ts : Array Float) : ODE.Result Float (Float^[2]) :=
    { t := ts.back!, x := p ts.back!, ts := ts, xs := ts.map p, dxs := ts.map dp,
      status := .success, steps := ts.size - 1, evals := 0 }
  let mut worst : Float := 0
  for (name, ts) in [("increasing", (#[0, 0.7, 1.5, 3] : Array Float)), ("decreasing", #[3, 1.5, 0.7, 0])] do
    let r := mk ts
    for j in [0:81] do
      let t := -1 + 0.075 * j.toFloat
      let got := r.eval t
      let want := p t
      let e := max (got[(0 : Fin 2)] - want[(0 : Fin 2)]).abs (got[(1 : Fin 2)] - want[(1 : Fin 2)]).abs
      worst := max worst e
      expect s!"eval cubic {name} t = {t}" (e ≤ 1e-12) s!"error {e}"
  IO.println s!"eval of a cubic: max error {sci worst} (both orders, inside and beyond the nodes)"

/-- `Result.eval` at the nodes of `solve` results (forward and backward, eight methods and the
test tableaux, several configurations) is bitwise the stored state, and outside the nodes it is the
end piece. -/
def testEvalNodes : IO Unit := do
  let x0 : Float^[2] := ⊞[0.5, -0.3]
  let mut runs := 0
  let mut nodes := 0
  for (name, m) in [("heunEuler", ODE.Method.heunEuler), ("rk4", .rk4), ("dopri5", .dopri5),
      ("tsit5", .tsit5), ("bs3", bsMethod), ("lateEuler", lateEuler)] do
    for (t0, t1, dname) in [(0.0, 10.0, "forward"), (10.0, -2.0, "backward")] do
      for (cname, cfg) in [("default", ({} : ODE.Config Float)), ("initStep 1", { initStep := 1 }),
          ("rtol 1e-8", { rtol := 1e-8, atol := 1e-8 })] do
        let tag := s!"{name} {dname} {cname}"
        let r := ODE.solve fTensor t0 t1 x0 m cfg
        runs := runs + 1
        for i in [0:r.ts.size] do
          nodes := nodes + 1
          expect s!"eval node {i} {tag}" (eq2 (r.eval r.ts[i]!) r.xs[i]!)
        if 2 ≤ r.ts.size then
          let n := r.ts.size
          let dir : Float := if t0 < t1 then 1 else -1
          for d in [0.5, 7.0, 1000.0] do
            let tl := r.ts[0]! - dir * d
            expect s!"eval before the start {tag} {d}" (eq2 (r.eval tl) (pieceAt r 0 tl))
            let tr := r.ts[n-1]! + dir * d
            expect s!"eval beyond the end {tag} {d}" (eq2 (r.eval tr) (pieceAt r (n - 2) tr))
          -- inside a piece it is that piece
          for i in [0:n - 1] do
            let tm := 0.5 * (r.ts[i]! + r.ts[i+1]!)
            expect s!"eval mid-piece {i} {tag}" (eq2 (r.eval tm) (pieceAt r i tm))
  IO.println s!"eval: {runs} runs, {nodes} nodes bitwise, end pieces extended"

/-- Dense output against the exact solution `y`: for each accepted step of `solve`, at 11 points
`tᵢ + k/10 (tᵢ₊₁ − tᵢ)`, the Euclidean error is at most the bound of `solve_eval_error_le`,
`max eᵢ eᵢ₊₁ + |h| (4/27) L (eᵢ + eᵢ₊₁) + h⁴/384 M4` (`L = 1`, `M4` a bound of `‖y⁗‖` on the step,
`m4 a b`), computed from the measured node errors `eⱼ`, plus the slack `1e-13` (the rounding of the
data and of `y`). It prints the largest error and the largest ratio error / bound over the points
whose bound is at least `1e-9` (below that, with the first steps of size `10⁻³`, the bound is at the
rounding level and the ratio only measures the rounding; the slack is not in the ratio). -/
def checkDense {k : ℕ} (tag : String) (f : Float → Float^[k] → Float^[k]) (t0 t1 : Float)
    (x0 : Float^[k]) (cfg : ODE.Config Float) (y : Float → List Float) (m4 : Float → Float → Float) :
    IO Unit := do
  let r := ODE.solve f t0 t1 x0 .dopri5 cfg
  expect s!"dense {tag} success" (r.status == .success)
  let mut worst : Float := 0
  let mut ratio : Float := 0
  let mut points := 0
  for i in [0:r.ts.size - 1] do
    let a := r.ts[i]!
    let b := r.ts[i+1]!
    let h := (b - a).abs
    let ea := euclid r.xs[i]! (y a)
    let eb := euclid r.xs[i+1]! (y b)
    let bound := max ea eb + h * (4 / 27) * (ea + eb) + h ^ 4 / 384 * m4 a b
    for j in [0:11] do
      let t := a + j.toFloat / 10 * (b - a)
      let e := euclid (r.eval t) (y t)
      worst := max worst e
      if 1e-9 ≤ bound then ratio := max ratio (e / bound)
      points := points + 1
      expect s!"dense {tag} step {i} t = {t}" (e ≤ bound + 1e-13) s!"error {e} > bound {bound}"
  IO.println s!"dense {tag}: {r.steps} steps, {points} points, max error {sci worst}, max error/bound {ratio}"

/-- `Result.eval` of `solve` (dopri5) against the exact solution of `x' = −x` on `[0, 5]` (and
backward on `[5, 0]`) and of the harmonic oscillator `(cos t, −sin t)` on `[0, 5]`, with the default
configuration and `rtol = atol = 1e-8`, at 11 points per step (`checkDense`). Measured (maximum
error, maximum error / bound over bounds ≥ 1e-9; the bound is nearly attained, as the remainder
term dominates): `x' = -x` default 9.7e-4, 0.95; 1e-8 3.3e-7, 0.95; backward default 4.0e-3, 0.95;
backward 1e-8 2.9e-7, 0.98; oscillator default 2.6e-3, 0.9993; 1e-8 4.3e-7, 0.9993. -/
def testEvalError : IO Unit := do
  let decay (_ : Float) (u : Float^[1]) : Float^[1] := ⊞[-u[(0 : Fin 1)]]
  let m4Decay (a b : Float) : Float := Float.exp (-(min a b))
  let m4Osc (_ _ : Float) : Float := 1
  let tight : ODE.Config Float := { rtol := 1e-8, atol := 1e-8 }
  checkDense "x' = -x default" decay 0 5 ⊞[1.0] {} (fun t => [Float.exp (-t)]) m4Decay
  checkDense "x' = -x 1e-8" decay 0 5 ⊞[1.0] tight (fun t => [Float.exp (-t)]) m4Decay
  checkDense "oscillator default" fOsc 0 5 ⊞[1.0, 0.0] {} (fun t => [Float.cos t, -Float.sin t]) m4Osc
  checkDense "oscillator 1e-8" fOsc 0 5 ⊞[1.0, 0.0] tight (fun t => [Float.cos t, -Float.sin t]) m4Osc
  checkDense "x' = -x backward default" decay 5 0 ⊞[Float.exp (-5)] {} (fun t => [Float.exp (-t)]) m4Decay
  checkDense "x' = -x backward 1e-8" decay 5 0 ⊞[Float.exp (-5)] tight (fun t => [Float.exp (-t)]) m4Decay

/-- `Examples.lotkaVolterraAt` (`Result.eval` of the dopri5 solution at `rtol = atol = 1e-8`, at
`t = 7.5`) against SciPy 1.16.2 DOP853 (`rtol = atol = 1e-13`, `dense_output=True`), from
`reference/plan_values.py` (`Lotka-Volterra dense output t=7.5`). Measured difference `1.3e-7`, the
error of the `rtol = atol = 1e-8` run; the tolerance is `1e-6`. -/
def testEvalLotkaVolterra : IO Unit := do
  let got := Examples.lotkaVolterraAt
  let want : List Float := [3.553506174033078, 0.019462172970013444]
  let d := maxAbsErr got want
  IO.println s!"lotkaVolterraAt = ({got[(0 : Fin 2)]}, {got[(1 : Fin 2)]}), |x - SciPy DOP853| {sci d}"
  expect "lotkaVolterraAt vs SciPy DOP853" (d ≤ 1e-6) s!"{d}"

/-- Runs the dense output tests. -/
def testEval : IO Unit := do
  testFindStep
  testEvalCubic
  testEvalNodes
  testEvalError
  testEvalLotkaVolterra

/-! ## Events -/

/-- Bitwise (`==`) equality of two arrays of states. -/
def sameStates {k : ℕ} (a b : Array (Float^[k])) : Bool :=
  a.size == b.size && (List.range a.size).all fun i => sameState a[i]! b[i]!

/-- All fields of two results, bitwise (`==`). -/
def sameResult {k : ℕ} (a b : ODE.Result Float (Float^[k])) : Bool :=
  a.t == b.t && sameState a.x b.x && a.ts == b.ts && sameStates a.xs b.xs &&
    sameStates a.dxs b.dxs && a.status == b.status && a.steps == b.steps && a.evals == b.evals

/-- The five fields of two final results, bitwise (`==`). -/
def sameFinalK {k : ℕ} (a b : ODE.FinalResult Float (Float^[k])) : Bool :=
  a.t == b.t && sameState a.x b.x && a.status == b.status && a.steps == b.steps &&
    a.evals == b.evals

/-- The bouncing ball `u = (height, velocity)`, `u' = (u₁, −9.81)`. -/
def fBall (_ : Float) (u : Float^[2]) : Float^[2] := ⊞[u[(1 : Fin 2)], -9.81]

/-- The event function `g = u₀` (height) of the bouncing ball. -/
def gHeight (_ : Float) (u : Float^[2]) : Float := u[(0 : Fin 2)]

/-- `fBall` as an in-place right-hand side. -/
def fBallInPlace (t : Float) (x dx : Float^[2]) : Float^[2] := NumLean.CopyInto.copyInto (fBall t x) dx

/-- The reference loop of `refLoop` with an event: after an accepted step to `(tNew, xNew)` it stops
(status `.event`, `t` and `x` the end of that step, not the located point) if `gPrev ≠ 0` and
`gPrev * g tNew xNew ≤ 0`; `gPrev` is `g` at the old point. -/
def refLoopUntil {k : ℕ} (m : ODE.Method Float) (f : Float → Float^[k] → Float^[k])
    (g : Float → Float^[k] → Float) (cfg : ODE.Config Float) (q : ℕ) (t1 dir : Float) :
    ℕ → Float → Float^[k] → Float → Float → Bool → Bool → RefRun k → RefRun k
  | 0, t, x, _, _, _, _, o => { o with t, x, status := .maxSteps }
  | fuel + 1, t, x, habs, gPrev, rejected, newPoint, o =>
    if habs < cfg.minStep then { o with t, x, status := .stepTooSmall }
    else
      let h := dir * habs
      let last := 0 ≤ dir * (t + h - t1)
      let h := if last then t1 - t else h
      let o := if newPoint then { o with points := o.points + 1 } else o
      let xNew := ODE.step m f t h x
      let err := ODE.errorNorm cfg x xNew (ODE.stepError m f t h x)
      let habs := refCap cfg (h.abs * refFactor q rejected err)
      if err ≤ 1 then
        let o := { o with
          accepted := o.accepted + 1
          ts := o.ts.push t
          xs := o.xs.push x
          hs := o.hs.push h }
        let tNew := if last then t1 else t + h
        let gNew := g tNew xNew
        if gPrev != 0 && gPrev * gNew ≤ 0 then { o with t := tNew, x := xNew, status := .event }
        else if last then { o with t := t1, x := xNew, status := .success }
        else refLoopUntil m f g cfg q t1 dir fuel (t + h) xNew habs gNew false true o
      else
        refLoopUntil m f g cfg q t1 dir fuel t x habs gPrev true false
          { o with rejected := o.rejected + 1 }

/-- The reference run of `ODE.solveUntil` up to the event (`refSolve` with `refLoopUntil`). -/
def refUntil {k : ℕ} (m : ODE.Method Float) (f : Float → Float^[k] → Float^[k])
    (g : Float → Float^[k] → Float) (t0 t1 : Float) (x0 : Float^[k]) (cfg : ODE.Config Float) :
    RefRun k :=
  let q := if m.tableau.bHat.isSome then m.order else m.order + 1
  let habs := if cfg.initStep == 0 then refInitialStep f cfg q t0 t1 x0 else refCap cfg cfg.initStep.abs
  refLoopUntil m f g cfg q t1 (if t0 < t1 then 1 else -1) cfg.maxSteps t0 x0 habs (g t0 x0) false
    true { t := t0, x := x0 }

/-- (a) Bouncing ball from height `10` at rest, event `g = height`, three bounces: each run
restarts from the located time with height exactly `0` (so `g = 0` at the start does not stop) and
velocity `−0.9 v`, on `[t, 100]`. The impact times are `T₁ = √(2·10/9.81)`, `T₂ = T₁ + 1.8 T₁`,
`T₃ = T₂ + 1.62 T₁` and the impact velocities `−9.81 T₁`, `−0.9 · 9.81 T₁`, `−0.81 · 9.81 T₁`.
The solution is quadratic, so dopri5 and the cubic Hermite interpolant are exact up to rounding.
Measured: time errors ≤ 1.8e-14, height at the located point ≤ 3.6e-15, velocity errors
≤ 6.4e-14; each run takes 6 steps and 38 evals. The tolerances are `1e-10` (time), `1e-9` (height,
velocity). -/
def testBouncingBall : IO Unit := do
  let t1 := Float.sqrt (2 * 10 / 9.81)
  let times := [t1, t1 + 1.8 * t1, t1 + 1.8 * t1 + 1.62 * t1]
  let vels := [-9.81 * t1, -0.9 * 9.81 * t1, -0.81 * 9.81 * t1]
  let mut t : Float := 0
  let mut x : Float^[2] := ⊞[10.0, 0.0]
  let mut worstT : Float := 0
  let mut worstH : Float := 0
  let mut worstV : Float := 0
  for k in [0:3] do
    let r := ODE.solveUntil fBall t 100 x gHeight .dopri5 {}
    expect s!"bounce {k} status" (r.status == .event)
    let eT := (r.t - times[k]!).abs
    let eH := r.x[(0 : Fin 2)].abs
    let eV := (r.x[(1 : Fin 2)] - vels[k]!).abs
    IO.println s!"bounce {k + 1}: steps {r.steps}, evals {r.evals}, t = {r.t} (exact {times[k]!}), |dt| {sci eT}, height {sci eH}, |dv| {sci eV}"
    expect s!"bounce {k} time" (eT ≤ 1e-10) s!"{eT}"
    expect s!"bounce {k} height" (eH ≤ 1e-9) s!"{eH}"
    expect s!"bounce {k} velocity" (eV ≤ 1e-9) s!"{eV}"
    expect s!"bounce {k} last entry" (r.ts[r.steps]! == r.t && sameState r.xs[r.steps]! r.x)
    worstT := max worstT eT
    worstH := max worstH eH
    worstV := max worstV eV
    t := r.t
    x := ⊞[0.0, -0.9 * r.x[(1 : Fin 2)]]
  IO.println s!"bouncing ball: max time error {sci worstT}, height {sci worstH}, velocity {sci worstV}"

/-- The decay `x' = −x`. -/
def fDecay (t : Float) (u : Float^[1]) : Float^[1] := fNeg t u

/-- The event function `x − c`. -/
def gLevel (c : Float) (_ : Float) (u : Float^[1]) : Float := u[(0 : Fin 1)] - c

/-- (b) `x' = −x` from `1` with the event `x = 1/2`: the located time against `ln 2` and the state
against `1/2`, for dopri5, tsit5, rk4 and heunEuler at the default tolerances (`rtol = 1e-3`,
`atol = 1e-6`) and at `rtol = 1e-8`, `atol = 1e-10`. The state `x(tE)` is `1/2` to `6e-17` by
construction (Brent's residual on the interpolant). The time error comes from the cubic Hermite
interpolant of a step of a few tenths, amplified by `1/|x'| = 2`. Measured `|t − ln 2|` (default,
`1e-8`): dopri5 1.5e-3, 1.4e-7; tsit5 2.4e-3, 3.3e-7; rk4 9.8e-4, 4.2e-8; heunEuler 1.9e-4, 1.9e-9
(steps 2, 9; 2, 8; 3, 13; 19, 5409). The tolerances are `5e-3` at the defaults (`rtol = 1e-3`, so
the event time is as accurate as a few `rtol`) and `1e-6` at `1e-8`. -/
def testUntilDecay : IO Unit := do
  let ln2 := Float.log 2
  for (name, m) in [("dopri5", ODE.Method.dopri5), ("tsit5", .tsit5), ("rk4", .rk4),
      ("heunEuler", .heunEuler)] do
    for (cname, cfg, tol) in [("default", ({} : ODE.Config Float), 5e-3),
        ("1e-8", { rtol := 1e-8, atol := 1e-10 }, 1e-6)] do
      let r := ODE.solveUntil fDecay 0 5 ⊞[1.0] (gLevel 0.5) m cfg
      let eT := (r.t - ln2).abs
      let eX := (r.x[(0 : Fin 1)] - 0.5).abs
      IO.println s!"until x' = -x {name} {cname}: steps {r.steps}, t = {r.t}, |t - ln 2| {sci eT}, |x - 1/2| {sci eX}"
      expect s!"until decay {name} {cname} status" (r.status == .event)
      expect s!"until decay {name} {cname} time" (eT ≤ tol) s!"{eT}"
      expect s!"until decay {name} {cname} state" (eX ≤ tol) s!"{eX}"

/-- (c) No sign change: `solveUntil` is `solve` on all fields, bitwise, with `.success`, for
the event functions `x + 1` (never zero) and `x − 1` (zero at the start only, `x` stays below),
for dopri5, tsit5, rk4, heunEuler and `lateEuler`, and for the pendulum with `u₀ + 5`; the
final-state variants are `solve`'s `final`. -/
def testUntilNoEvent : IO Unit := do
  let mut runs := 0
  for (name, m) in [("dopri5", ODE.Method.dopri5), ("tsit5", .tsit5), ("rk4", .rk4),
      ("heunEuler", .heunEuler), ("lateEuler", lateEuler)] do
    for (gname, c) in [("x + 1", -1.0), ("x - 1", 1.0)] do
      let a := ODE.solveUntil fDecay 0 5 ⊞[1.0] (gLevel c) m {}
      let b := ODE.solve fDecay 0 5 ⊞[1.0] m {}
      expect s!"until no event {name} {gname}" (sameResult a b && a.status == .success)
      expect s!"until final no event {name} {gname}"
        (sameFinalK (ODE.solveUntilFinal fDecay 0 5 ⊞[1.0] (gLevel c) m {}) b.final)
      runs := runs + 1
    let a := ODE.solveUntil fTensor 0 10 (⊞[0.5, -0.3] : Float^[2])
      (fun _ u => u[(0 : Fin 2)] + 5) m {}
    let b := ODE.solve fTensor 0 10 (⊞[0.5, -0.3] : Float^[2]) m {}
    expect s!"until no event {name} pendulum" (sameResult a b && a.status == .success)
    runs := runs + 1
  IO.println s!"until without an event: {runs} runs equal solve bitwise"

/-- (d) At an event (`x' = −x`, `g = x − 1/2`, and the pendulum with `g = u₀ − 0.2`): the located
point is the last entry of `ts`/`xs` and equals `t`/`x`, `ts.size = steps + 1` (also for `xs`,
`dxs`), the status is `.event`, the times are strictly increasing up to the located time, the
last `dxs` entry is `f tE xE` (uncounted); `solveUntilFinal` and `solveUntilFinalInPlace` (with an
in-place `f`) equal `(solveUntil …).final` on all five fields. -/
def testUntilEvent : IO Unit := do
  let mut runs := 0
  for (name, m) in [("dopri5", ODE.Method.dopri5), ("tsit5", .tsit5), ("rk4", .rk4),
      ("heunEuler", .heunEuler), ("bs3", bsMethod), ("lateEuler", lateEuler)] do
    for (cname, cfg) in [("default", ({} : ODE.Config Float)),
        ("1e-6", { rtol := 1e-6, atol := 1e-6 })] do
      let tag := s!"{name} {cname}"
      let r := ODE.solveUntil fDecay 0 5 ⊞[1.0] (gLevel 0.5) m cfg
      expect s!"until event {tag} status" (r.status == .event)
      expect s!"until event {tag} sizes" (r.ts.size == r.steps + 1 && r.xs.size == r.steps + 1 &&
        r.dxs.size == r.steps + 1)
      expect s!"until event {tag} last entry" (r.ts[r.steps]! == r.t && sameState r.xs[r.steps]! r.x)
      expect s!"until event {tag} last dxs" (sameState r.dxs[r.steps]! (fDecay r.t r.x))
      expect s!"until event {tag} increasing"
        ((List.range r.steps).all fun i => r.ts[i]! < r.ts[i + 1]!)
      expect s!"until event {tag} final" (sameFinalK (ODE.solveUntilFinal fDecay 0 5 ⊞[1.0]
        (gLevel 0.5) m cfg) r.final)
      expect s!"until event {tag} final in place" (sameFinalK (ODE.solveUntilFinalInPlace
        fNegInPlace 0 5 ⊞[1.0] (gLevel 0.5) m cfg) r.final)
      let x0 : Float^[2] := ⊞[0.5, -0.3]
      let g (_ : Float) (u : Float^[2]) : Float := u[(0 : Fin 2)] - 0.2
      let r := ODE.solveUntil fTensor 0 10 x0 g m cfg
      expect s!"until event pendulum {tag} status" (r.status == .event)
      expect s!"until event pendulum {tag} last entry"
        (r.ts[r.steps]! == r.t && sameState r.xs[r.steps]! r.x && r.ts.size == r.steps + 1 &&
          sameState r.dxs[r.steps]! (fTensor r.t r.x))
      expect s!"until event pendulum {tag} final" (sameFinalK (ODE.solveUntilFinal fTensor 0 10 x0 g
        m cfg) r.final)
      expect s!"until event pendulum {tag} final in place" (sameFinalK (ODE.solveUntilFinalInPlace
        fInPlace 0 10 x0 g m cfg) r.final)
      expectNear s!"until event pendulum {tag} g at the located point" (g r.t r.x) 0 1e-3
      runs := runs + 2
  let b := ODE.solveUntil fBall 0 100 (⊞[10.0, 0.0] : Float^[2]) gHeight .dopri5 {}
  expect "until event ball final in place" (sameFinalK (ODE.solveUntilFinalInPlace fBallInPlace 0 100
    (⊞[10.0, 0.0] : Float^[2]) gHeight .dopri5 {}) b.final)
  IO.println s!"until at an event: {runs} runs, sizes, last entry, final-state variants checked"

/-- (e) The `evals` rule: for a stop at the accepted step number `steps`, `evals` is `solve`'s count
for the same attempts (the formula `evalsFormula` on the counts of the reference loop `refUntil`)
plus the end-derivative calls: `0` for dopri5 and tsit5 (stage 0 reused, FSAL), `1` for
heunEuler, rk4 and bs3 (the end of the step is not a stage), `2` for `lateEuler` (neither). Also
the steps, rejected attempts and status of the reference; `x' = −x` with `g = x − 1/2` and the
pendulum with `g = u₀ − 0.2`, at the defaults and at `1e-6`. -/
def testUntilEvals : IO Unit := do
  let methods : List (String × ODE.Method Float × EvalShape) :=
    [("dopri5", .dopri5, ⟨7, true, true, true⟩), ("tsit5", .tsit5, ⟨7, true, true, true⟩),
     ("heunEuler", .heunEuler, ⟨2, true, false, true⟩), ("rk4", .rk4, ⟨4, true, false, false⟩),
     ("bs3", bsMethod, ⟨4, true, false, true⟩), ("lateEuler", lateEuler, ⟨1, false, false, false⟩)]
  let mut runs := 0
  for (name, m, sh) in methods do
    let extra := (if sh.reuse then 0 else 1) + (if sh.fsal then 0 else 1)
    for (cname, cfg) in [("default", ({} : ODE.Config Float)),
        ("1e-6", { rtol := 1e-6, atol := 1e-6 })] do
      let tag := s!"{name} {cname}"
      let g1 := gLevel 0.5
      let r := ODE.solveUntil fDecay 0 5 ⊞[1.0] g1 m cfg
      let o := refUntil m fDecay g1 0 5 ⊞[1.0] cfg
      let want := evalsFormula sh (cfg.initStep == 0) o + extra
      expect s!"until evals {tag} decay status" (o.status == .event && r.status == .event)
      expect s!"until evals {tag} decay steps" (r.steps == o.accepted) s!"{r.steps} vs {o.accepted}"
      expect s!"until evals {tag} decay" (r.evals == want)
        s!"{r.evals} vs {want} (accepted {o.accepted}, rejected {o.rejected}, extra {extra})"
      let x0 : Float^[2] := ⊞[0.5, -0.3]
      let g2 (_ : Float) (u : Float^[2]) : Float := u[(0 : Fin 2)] - 0.2
      let r := ODE.solveUntil fTensor 0 10 x0 g2 m cfg
      let o := refUntil m fTensor g2 0 10 x0 cfg
      let want := evalsFormula sh (cfg.initStep == 0) o + extra
      expect s!"until evals {tag} pendulum status" (o.status == .event && r.status == .event)
      expect s!"until evals {tag} pendulum steps" (r.steps == o.accepted)
        s!"{r.steps} vs {o.accepted}"
      expect s!"until evals {tag} pendulum" (r.evals == want)
        s!"{r.evals} vs {want} (accepted {o.accepted}, rejected {o.rejected}, extra {extra})"
      expect s!"until evals {tag} pendulum t" (sameState r.xs[r.steps - 1]! o.xs[o.accepted - 1]!)
      runs := runs + 2
  IO.println s!"until evals: {runs} runs against the reference loop"

/-- (f) Backward integration with an event: `x' = −x` from `1` on `[0, −5]` with `g = x − 3` locates
`−ln 3`; the harmonic oscillator `(cos t, −sin t)` from `(1, 0)` on `[0, −5]` with `g = u₀` locates
`−π/2` with the state `(0, 1)`. At the default tolerances. Measured: dopri5 `|t + ln 3|` 8.8e-5 (3
steps), oscillator `|t + π/2|` 3.5e-4 and state error 4.3e-4 (5 steps); on the decay tsit5 6.8e-5,
rk4 1.2e-3, heunEuler 3.0e-4. Tolerances `1e-3` (dopri5, oscillator) and `3e-3` (the other
methods). -/
def testUntilBackward : IO Unit := do
  let pi : Float := 3.141592653589793
  let r := ODE.solveUntil fDecay 0 (-5) ⊞[1.0] (gLevel 3) .dopri5 {}
  let eT := (r.t + Float.log 3).abs
  IO.println s!"until backward x' = -x: steps {r.steps}, t = {r.t}, |t + ln 3| {sci eT}, |x - 3| {sci (r.x[(0 : Fin 1)] - 3).abs}"
  expect "until backward decay" (r.status == .event && eT ≤ 1e-3 && r.ts[r.steps]! == r.t &&
    (List.range r.steps).all fun i => r.ts[i + 1]! < r.ts[i]!)
  let r := ODE.solveUntil fOsc 0 (-5) ⊞[1.0, 0.0] (fun _ u => u[(0 : Fin 2)]) .dopri5 {}
  let eT := (r.t + pi / 2).abs
  IO.println s!"until backward oscillator: steps {r.steps}, t = {r.t}, |t + pi/2| {sci eT}, |u - (0, 1)| {sci (maxAbsErr r.x [0, 1])}"
  expect "until backward oscillator" (r.status == .event && eT ≤ 1e-3 && maxAbsErr r.x [0, 1] ≤ 1e-3)
  for (name, m) in [("tsit5", ODE.Method.tsit5), ("rk4", .rk4), ("heunEuler", .heunEuler)] do
    let r := ODE.solveUntil fDecay 0 (-5) ⊞[1.0] (gLevel 3) m {}
    let eT := (r.t + Float.log 3).abs
    IO.println s!"until backward x' = -x {name}: steps {r.steps}, |t + ln 3| {sci eT}"
    expect s!"until backward decay {name}" (r.status == .event && eT ≤ 3e-3)

/-- (g) `Examples.lotkaVolterraEvent` (dopri5, default tolerances, `g = u₁ − 9`) against SciPy 1.16.2
`solve_ivp` with a terminal event, DOP853 at `rtol = atol = 1e-13` (`reference/plan_values.py`,
'ODE Phase 4'): event time `0.1399393840096231`, state `(4.458077733105842, 9)`. SciPy's `RK45` at
the default tolerances locates the event (with its own dense output, after the same 2 steps) at
`0.13971068247238316`, state `(4.461630895757456, 9)`. Measured: after 2 steps, `t = 0.142195`, so
`|t − t_DOP853| = 2.3e-3` (SciPy's RK45 is off by 2.3e-4 after the same steps: its dense output is
of order 4, the cubic Hermite interpolant of order 3 is less accurate on the two long first steps)
and the state differs by 4.8e-2, which is the time error times `|u₀'| ≈ 21` (the prey falls
steeply). The tolerances are `5e-3` in time and `1e-1` in the state: a few `rtol` in time, as
for `x' = −x`. -/
def testUntilLotkaVolterra : IO Unit := do
  let r := Examples.lotkaVolterraEvent
  let dT := (r.t - 0.1399393840096231).abs
  let dX := maxAbsErr r.x [4.458077733105842, 9.0]
  IO.println s!"lotkaVolterraEvent: steps {r.steps}, t = {r.t} (SciPy DOP853 0.1399393840096231, RK45 0.13971068247238316), |dt| {sci dT}, state ({r.x[(0 : Fin 2)]}, {r.x[(1 : Fin 2)]}), |dx| {sci dX}"
  expect "lotkaVolterraEvent status" (r.status == .event)
  expect "lotkaVolterraEvent time" (dT ≤ 5e-3) s!"{dT}"
  expect "lotkaVolterraEvent state" (dX ≤ 1e-1) s!"{dX}"
  expect "lotkaVolterraEvent last entry" (r.ts[r.steps]! == r.t && sameState r.xs[r.steps]! r.x)

/-- `ODE.solveUntil`, `ODE.solveUntilFinal` and `ODE.solveUntilFinalInPlace` (`Impl/Event.lean`):
the bouncing ball, `x' = −x` against `ln 2`, no sign change (equal to `solve`), the invariants at an
event, the `evals` rule against the reference loop, backward integration and
`Examples.lotkaVolterraEvent` against SciPy. -/
def testSolveUntil : IO Unit := do
  testBouncingBall
  testUntilDecay
  testUntilNoEvent
  testUntilEvent
  testUntilEvals
  testUntilBackward
  testUntilLotkaVolterra

/-- The pure examples of `SciLeanExamples/Usage.lean`.
* `lotkaVolterraFinal`, `lotkaVolterraRK4Final` and `lotkaVolterraEventFinal` equal the `.final` of
  `lotkaVolterra`, `lotkaVolterraRK4` and `lotkaVolterraEvent` on all five fields, bitwise; their
  states are compared with the DOP853 references of the storing tests (same tolerances).
* `lotkaVolterraStep`, `lotkaVolterraStepError`, `lotkaVolterraErrorNorm` against SciPy 1.16.2
  `rk_step` with the RK45 tableau (= dopri5) from `y = (10, 5)`, `h = 0.01` (`reference/plan_values.py`,
  'ODE Phase 5'): new state `(9.639071142310344, 5.352967608956604)`, error `h K.T @ E =
  (5.389088543195087e-09, -2.0896565267047863e-09)` (SciPy's `E = b̂ − b`, so SciPy's estimate is
  `h ∑ (b̂ᵢ − bᵢ) kᵢ` and ours, `h ∑ (bᵢ − b̂ᵢ) kᵢ`, has the **opposite sign**: the test compares
  with the negated SciPy values), norm `4.7047805490282536e-07` at `rtol = 1e-3`, `atol = 1e-6`.
  The step agrees to relative `1e-13` (measured `4e-16`). The error estimate is a difference of
  terms of size `h·|k| ≈ 0.2` that cancel to `5e-9`, so the summation order shows: measured
  absolute difference `1.2e-17`, relative `2e-9` (also in the norm); tolerance relative `1e-7`. -/
def testExamples : IO Unit := do
  expect "lotkaVolterraFinal = lotkaVolterra.final"
    (sameFinalK Examples.lotkaVolterraFinal Examples.lotkaVolterra.final)
  expect "lotkaVolterraRK4Final = lotkaVolterraRK4.final"
    (sameFinalK Examples.lotkaVolterraRK4Final Examples.lotkaVolterraRK4.final)
  expect "lotkaVolterraEventFinal = lotkaVolterraEvent.final"
    (sameFinalK Examples.lotkaVolterraEventFinal Examples.lotkaVolterraEvent.final)
  let rk4 := Examples.lotkaVolterraRK4Final
  expectNear "lotkaVolterraRK4Final against SciPy DOP853"
    (maxAbsErr rk4.x [0.7137513780977714, 0.07540779624079567]) 0 1e-6
  let ev := Examples.lotkaVolterraEventFinal
  expect "lotkaVolterraEventFinal status" (ev.status == .event)
  expectNear "lotkaVolterraEventFinal time" ev.t 0.1399393840096231 5e-3
  expectNear "lotkaVolterraEventFinal state" (maxAbsErr ev.x [4.458077733105842, 9.0]) 0 1e-1
  let rel (name : String) (got want : Float) : IO Unit :=
    expectNear name got want (1e-13 * want.abs)
  let s := Examples.lotkaVolterraStep
  rel "lotkaVolterraStep [0]" s[(0 : Fin 2)] 9.639071142310344
  rel "lotkaVolterraStep [1]" s[(1 : Fin 2)] 5.352967608956604
  let e := Examples.lotkaVolterraStepError
  let relC (name : String) (got want : Float) : IO Unit :=
    expectNear name got want (1e-7 * want.abs)
  relC "lotkaVolterraStepError [0] (= −SciPy)" e[(0 : Fin 2)] (-5.389088543195087e-09)
  relC "lotkaVolterraStepError [1] (= −SciPy)" e[(1 : Fin 2)] 2.0896565267047863e-09
  relC "lotkaVolterraErrorNorm" Examples.lotkaVolterraErrorNorm 4.7047805490282536e-07

/-! ## The heat equation -/

/-- The out-of-place right-hand side of `Examples.heatRhs`: the same arithmetic, built by
`Tensor.ofFn` (it allocates a new tensor). -/
def heatPure (n : ℕ) (_t : Float) (u : Float^[n]) : Float^[n] :=
  let c := ((n + 1).toFloat) ^ 2
  NumLean.Tensor.ofFn fun i : Fin n =>
    let left := if h : 0 < i.val then u[(⟨i.val - 1, by omega⟩ : Fin n)] else 0
    let right := if h : i.val + 1 < n then u[(⟨i.val + 1, h⟩ : Fin n)] else 0
    (left - 2 * u[i] + right) * c

/-- `λₖ = (4/Δx²) sin²(kπΔx/2)`, `Δx = 1/(n+1)`: the eigenvalue of the discrete Laplacian. -/
def heatLambda (n : ℕ) (k : Float) : Float :=
  let dx := 1 / (n + 1).toFloat
  4 / dx ^ 2 * (Float.sin (k * 3.141592653589793 * dx / 2)) ^ 2

/-- The exact solution of the semi-discrete system at time `t`, node `i`:
`e^{−λ₁ t} sin(π xᵢ) + ½ e^{−λ₃ t} sin(3π xᵢ)`. -/
def heatExact (n : ℕ) (t : Float) (i : Fin n) : Float :=
  let x := (i.val + 1).toFloat / (n + 1).toFloat
  Float.exp (-heatLambda n 1 * t) * Float.sin (3.141592653589793 * x) +
    0.5 * Float.exp (-heatLambda n 3 * t) * Float.sin (3 * 3.141592653589793 * x)

/-- Max-norm distance of `u` from the exact semi-discrete solution at time `t`; `NaN` if any entry
is (`max` would drop it). -/
def heatError {n : ℕ} (t : Float) (u : Float^[n]) : Float :=
  (List.finRange n).foldl (fun m i =>
    let d := (u[i] - heatExact n t i).abs
    if m.isNaN || d.isNaN then 0.0 / 0.0 else max m d) 0

/-- The method-of-lines heat equation (`Examples.heatRhs`, `heatInit`, `heat`, `heatFixed`,
`heatUntil`) with an in-place right-hand side, at `n = 2001` unknowns and `t1 = 1e-5`. The system
is stiff (`4/Δx² = 1.6e7`), so `heat` is limited by stability, `h ≲ 2e-7`, and a step of the
final-state solver costs about `1 ms` at this size: a run to `t1 = 1e-4` takes `465` steps and
`0.5 s`, and this test needs three runs of `heat` and two of `heatFixed`. `t1 = 1e-5` keeps the whole
test at about `0.12 s` (`testHeat: … ms` is printed).
* (a) `heatRhs` equals the out-of-place `heatPure` (`Tensor.ofFn`), bitwise, on `heatInit` and on a
  second vector, also when the scratch `du` holds `NaN`s (the old contents are never read).
* (b) `heat` (dopri5, `rtol = 1e-6`, `atol = 1e-9`): status `.success`, `t = t1`, max-norm error
  against the exact semi-discrete solution at most `3e-7` (measured `1.44e-7`; SciPy's RK45 has `1.33e-7`); on all five fields bitwise equal to `ODE.solveFinal heatPure` and to
  `(ODE.solve heatPure …).final`.
* (c) `heatFixed` with 100 RK4 steps (`h = 1e-7`, `h · 4/Δx² = 1.6 ≤ 2.78`): error at most `1e-12`
  (measured `1.3e-15`: the RK4 error is at rounding level); bitwise equal to `(ODE.solveFixed heatPure …).final`.
  With 20 steps (`h · 4/Δx² = 8 > 2.78`) the roundoff in the high modes grows and the error is
  huge.
* (d) `heatUntil` at `n = 51` (`m = 25`; at `n = 2001` the stability limit would need `7e5` steps to
  reach the event at `t ≈ 0.14`): status `.event`; the event time against the root of
  `e^{−λ₁ t} − ½ e^{−λ₃ t} = 1/4` (`Roots.brent` at `Float`; SciPy `brentq` `0.1405029197909462`)
  within `1e-6` (measured `5.2e-8`: the event is located on the cubic Hermite interpolant of the
  last step); bitwise equal to `ODE.solveUntilFinal heatPure …`.
* (e) SciPy 1.16.2 `solve_ivp(method='RK45')` on the same problem (`reference/plan_values.py`,
  'ODE Phase 5'): accepted 30, rejected 7, `nfev` 224, middle value `0.5003452406764048`. As in
  Phase 3 `heat` reproduces the counts exactly: `steps` 30, rejected `(evals − 2) / 6 − steps = 7`,
  `evals = nfev = 224` (asserted); the middle value agrees within `2e-8` (measured
  `4.0e-9`: the sums of the stages are taken in different orders and the stiff modes amplify the
  rounding). -/
def testHeat : IO Unit := do
  let start ← IO.monoMsNow
  -- (a)
  let n := 2001
  let u0 : Float^[n] := Examples.heatInit n
  let nans : Float^[n] := NumLean.Tensor.ofFn fun _ => 0.0 / 0.0
  expect "heatRhs = heatPure on heatInit" (sameState (Examples.heatRhs n 0 u0 u0) (heatPure n 0 u0))
  expect "heatRhs ignores du" (sameState (Examples.heatRhs n 0 u0 nans) (heatPure n 0 u0))
  let v : Float^[n] := NumLean.Tensor.ofFn fun i : Fin n => Float.sin (i.val.toFloat * 0.37) + i.val.toFloat / 1000
  expect "heatRhs = heatPure on a second vector" (sameState (Examples.heatRhs n 3 v nans) (heatPure n 3 v))
  expect "heatInit exact at t = 0" (heatError 0 u0 ≤ 1e-15) s!"{heatError 0 u0}"
  -- (b)
  let t1 := 1e-5
  let r := Examples.heat n t1
  let e := heatError t1 r.x
  IO.println s!"heat n = {n}: steps {r.steps}, evals {r.evals}, middle {r.x[(⟨1000, by omega⟩ : Fin n)]}, max error {sci e}"
  expect "heat status" (r.status == .success)
  expect "heat t = t1" (r.t == t1)
  expect "heat error" (e ≤ 3e-7) s!"{e}"
  expect "heat = solveFinal heatPure"
    (sameFinalK r (ODE.solveFinal (heatPure n) 0 t1 u0 .dopri5 { rtol := 1e-6, atol := 1e-9 }))
  expect "heat = (solve heatPure).final"
    (sameFinalK r (ODE.solve (heatPure n) 0 t1 u0 .dopri5 { rtol := 1e-6, atol := 1e-9 }).final)
  -- (c)
  let steps := 100
  let rf := Examples.heatFixed n t1 steps
  let ef := heatError t1 rf.x
  IO.println s!"heatFixed n = {n}, {steps} steps: max error {sci ef}"
  expect "heatFixed status" (rf.status == .success)
  expect "heatFixed steps" (rf.steps == steps)
  expect "heatFixed error" (ef ≤ 1e-12) s!"{ef}"
  expect "heatFixed = (solveFixed heatPure).final"
    (sameFinalK rf (ODE.solveFixed (heatPure n) 0 t1 u0 steps .rk4).final)
  let unstable := heatError t1 (Examples.heatFixed n t1 20).x
  expect "heatFixed unstable at 20 steps" (unstable > 1e3 || unstable.isNaN) s!"{unstable}"
  -- (d)
  let m := 25
  let nE := 2 * m + 1
  let ru := Examples.heatUntil m 1
  let want := (Roots.brent (fun t => Float.exp (-heatLambda nE 1 * t) -
    0.5 * Float.exp (-heatLambda nE 3 * t) - 0.25) 0 1).x
  IO.println s!"heatUntil n = {nE}: steps {ru.steps}, t = {ru.t}, brent {want}, |dt| {sci (ru.t - want).abs}"
  expect "heatUntil status" (ru.status == .event)
  expectNear "heatUntil time" ru.t want 1e-6
  expectNear "heatUntil time (SciPy brentq)" ru.t 0.1405029197909462 1e-6
  expectNear "heatUntil middle value" ru.x[(⟨m, by omega⟩ : Fin nE)] 0.25 1e-6
  expect "heatUntil = solveUntilFinal heatPure"
    (sameFinalK ru (ODE.solveUntilFinal (heatPure nE) 0 1 (Examples.heatInit nE)
      (fun _ u => u[(⟨m, by omega⟩ : Fin nE)] - 0.25) .dopri5 { rtol := 1e-6, atol := 1e-9 }))
  -- (e)
  expect "heat steps = SciPy RK45 accepted" (r.steps == 30) s!"{r.steps}"
  expect "heat evals = SciPy RK45 nfev" (r.evals == 224) s!"{r.evals}"
  expect "heat rejected = SciPy RK45 rejected" ((r.evals - 2) / 6 - r.steps == 7)
  let dMid := (r.x[(⟨1000, by omega⟩ : Fin n)] - 0.5003452406764048).abs
  IO.println s!"heat middle value minus SciPy RK45: {sci dMid}"
  expect "heat middle value = SciPy RK45" (dMid ≤ 2e-8) s!"{dMid}"
  let stop ← IO.monoMsNow
  IO.println s!"testHeat: {stop - start} ms"

/-- `Examples.heatRhs` as an out-of-place right-hand side, for the storing controls of
`testHeatMemory`: the result is written into a new zero buffer, so each call allocates one
buffer. -/
def heatOut (n : ℕ) (t : Float) (u : Float^[n]) : Float^[n] := Examples.heatRhs n t u 0

/-- The step of the memory tests, `h = 0.4 Δx²` with `Δx = 1/(n+1)`: `h · 4/Δx² = 1.6`, inside the
stability limits of RK4 (`2.78`) and Dormand–Prince (`3.3`). -/
def heatMemStep (n : ℕ) : Float := 0.4 / ((n + 1).toFloat * (n + 1).toFloat)

/-- The value in kB of the field `key` (`VmRSS`, `VmHWM`) of `/proc/self/status`. -/
def procStatusKB (key : String) : IO ℕ := do
  let txt ← IO.FS.readFile "/proc/self/status"
  for line in txt.splitOn "\n" do
    if line.startsWith (key ++ ":") then
      let num := ((line.drop (key.length + 1)).toString.trimAscii.toString.splitOn " ").head!
      if let some v := num.toNat? then return v
  throw <| IO.userError s!"/proc/self/status has no {key} field"

/-- The minor page faults of this process so far (field 10 of `/proc/self/stat`). -/
def procMinorFaults : IO ℕ := do
  let txt ← IO.FS.readFile "/proc/self/stat"
  -- the fields after the command name, which is in parentheses and may contain spaces
  let rest := (txt.splitOn ")").getLast!
  match ((rest.trimAscii.toString.splitOn " ").drop 7).head? >>= String.toNat? with
  | some v => return v
  | none => throw <| IO.userError "/proc/self/stat has no minflt field"

/-- The command-line flag with which `main` runs `heatMemoryProbe` instead of the tests. -/
def heatMemoryFlag : String := "--ode-heat-memory"

/-- What one run of `heatMemoryRun` measured. -/
structure HeatMemory where
  /-- The growth of the peak resident set during the run, `VmHWM − VmRSS`, in kB. -/
  growthKB : ℕ
  /-- The minor page faults during the run. -/
  faults : ℕ
  /-- The small-object allocations during the run (`IO.getNumHeartbeats`). -/
  smallAllocs : ℕ
  /-- What the run counts (`heatMemorySolve`): steps, attempts or buffers. -/
  units : ℕ
  /-- The accepted steps of the solve. -/
  steps : ℕ
  /-- The `evals` of the solve. -/
  evals : ℕ
deriving Inhabited

/-- The solve of one memory run, from `u0` with `n` unknowns and the size parameter `m`. Returns
`(units, steps, evals)`. The kinds:
* `fixed`: `ODE.solveFixedFinalInPlace (Examples.heatRhs n)`, RK4, `m` steps of `heatMemStep n`;
  the units are the steps.
* `adaptive`: `ODE.solveFinalInPlace (Examples.heatRhs n)`, Dormand–Prince with the tolerances of
  `Examples.heat`, to `t1 = m · heatMemStep n`; the units are the accepted steps.
* `storing`: `ODE.solveFixed heatOut`, RK4, `m` steps; the units are the steps.
* `accepted`: `ODE.solveFinalInPlace (Examples.heatRhs n)`, Dormand–Prince with
  `initStep = maxStep = h` and `rtol = atol = 1`, to `(m + ½) h`. Every attempt is accepted:
  `m + 1` steps, checked by `evals = 1 + 6 · steps` (the first stage at `t0`, then FSAL). The units
  are the attempts.
* `rejected`: the same with `rtol = 0`, `atol = 1e-300`, `initStep = 1e-7` and
  `minStep = 1e-7 · 0.2ᵐ / 2`, to `t1 = 1`. The error norm is huge, so every attempt is rejected and
  shrinks the step by `facMin = 0.2`, and the run stops with `.stepTooSmall` after `m + 1` attempts
  (checked). The units are the attempts.
* `calibrate`: `m` calls of `heatOut n`, each allocating one buffer; the units are the buffers. -/
def heatMemorySolve (kind : String) (n m : ℕ) (u0 : Float^[n]) : IO (ℕ × ℕ × ℕ) := do
  let h := heatMemStep n
  match kind with
  | "fixed" =>
    let r ← IO.lazyPure fun _ =>
      ODE.solveFixedFinalInPlace (Examples.heatRhs n) 0 (m.toFloat * h) u0 m .rk4
    return (r.steps, r.steps, r.evals)
  | "adaptive" =>
    let r ← IO.lazyPure fun _ =>
      ODE.solveFinalInPlace (Examples.heatRhs n) 0 (m.toFloat * h) u0 .dopri5
        { rtol := 1e-6, atol := 1e-9 }
    unless r.status == .success do throw <| IO.userError "adaptive: the solve failed"
    return (r.steps, r.steps, r.evals)
  | "storing" =>
    let r ← IO.lazyPure fun _ => ODE.solveFixed (heatOut n) 0 (m.toFloat * h) u0 m .rk4
    unless r.xs.size == m + 1 && r.dxs.size == m + 1 do
      throw <| IO.userError "storing: wrong array sizes"
    return (r.steps, r.steps, r.evals)
  | "accepted" =>
    let r ← IO.lazyPure fun _ =>
      ODE.solveFinalInPlace (Examples.heatRhs n) 0 ((m.toFloat + 0.5) * h) u0 .dopri5
        { rtol := 1, atol := 1, initStep := h, maxStep := h }
    unless r.status == .success && r.steps == m + 1 && r.evals == 1 + 6 * r.steps do
      throw <| IO.userError s!"accepted: a rejection or a failure ({r.steps} steps, {r.evals} evals)"
    return (r.steps, r.steps, r.evals)
  | "rejected" =>
    let r ← IO.lazyPure fun _ =>
      ODE.solveFinalInPlace (Examples.heatRhs n) 0 1 u0 .dopri5
        { rtol := 0, atol := 1e-300, initStep := 1e-7,
          minStep := 1e-7 * Float.pow 0.2 m.toFloat / 2 }
    unless r.status == .stepTooSmall && r.steps == 0 && r.evals == 1 + 6 * (m + 1) do
      throw <| IO.userError s!"rejected: unexpected run ({r.steps} steps, {r.evals} evals)"
    return (m + 1, r.steps, r.evals)
  | "calibrate" =>
    let sum ← IO.lazyPure fun _ => Id.run do
      let mut acc : Float := 0
      for i in [0:m] do
        let b := heatOut n i.toFloat u0
        acc := acc + (if hn : 0 < n then b.get ⟨0, hn⟩ else 0)
      return acc
    unless sum == sum do throw <| IO.userError "calibrate: NaN"
    return (m, 0, 0)
  | _ => throw <| IO.userError s!"{heatMemoryFlag}: unknown kind {kind}"

/-- One measured run of `heatMemorySolve kind n m` in the current process. It builds
`Examples.heatInit n` first, then resets the peak resident set (`5` written to
`/proc/self/clear_refs`) and reads `VmRSS`, the minor page faults and the heartbeats before the solve,
and `VmHWM`, the faults and the heartbeats after it. -/
def heatMemoryRun (kind : String) (n m : ℕ) : IO HeatMemory := do
  let u0 ← IO.lazyPure fun _ => Examples.heatInit n
  IO.FS.writeFile "/proc/self/clear_refs" "5"
  let rss ← procStatusKB "VmRSS"
  let flt0 ← procMinorFaults
  let hb0 ← IO.getNumHeartbeats
  let (units, steps, evals) ← heatMemorySolve kind n m u0
  let hb1 ← IO.getNumHeartbeats
  let flt1 ← procMinorFaults
  let hwm ← procStatusKB "VmHWM"
  return ⟨hwm - rss, flt1 - flt0, hb1 - hb0, units, steps, evals⟩

/-- The child side of `testHeatMemory`. With the arguments `[heatMemoryFlag, n, kind₁, m₁, kind₂,
m₂, …]` it runs `heatMemoryRun kindᵢ n mᵢ` in order, prints one line with the six fields of each
result and returns the exit code `0` (`1`, with the error on stderr, if `/proc` cannot be used).
For any other arguments it returns `none`, and `main` runs the tests. -/
def heatMemoryProbe (args : List String) : IO (Option UInt32) := do
  match args with
  | flag :: n :: runs =>
    if flag != heatMemoryFlag then return none
    try
      let rec go : List String → IO Unit
        | kind :: m :: rest => do
          let r ← heatMemoryRun kind n.toNat! m.toNat!
          IO.println s!"{r.growthKB} {r.faults} {r.smallAllocs} {r.units} {r.steps} {r.evals}"
          go rest
        | _ => pure ()
      go runs
      return some 0
    catch e =>
      IO.eprintln s!"{heatMemoryFlag}: {e}"
      return some 1
  | _ => return none

/-- The environment of the buffer-allocation runs: mimalloc takes no memory from its arenas, so a
large buffer gets fresh pages from the OS and returns them when it is freed, and every allocation
of one shows up as minor page faults; transparent huge pages are off, so that the faults count
base pages. -/
def osPagesEnv : Array (String × Option String) :=
  #[("MIMALLOC_DISALLOW_ARENA_ALLOC", some "1"), ("MIMALLOC_ALLOW_THP", some "0")]

/-- The environment of the memory-growth runs: transparent huge pages are off, since each one adds `2 MiB`
to the resident set at its first touch, whatever is used of it. -/
def basePagesEnv : Array (String × Option String) := #[("MIMALLOC_ALLOW_THP", some "0")]

/-- Runs `heatMemoryRun kind n m` for each `(kind, m)` of `runs`, in order, in one fresh child
process of the test executable (`IO.appPath` with `heatMemoryFlag`, in the environment `env`), so
that memory freed by the earlier tests cannot hide growth. -/
def heatMemoryChild (n : ℕ) (runs : List (String × ℕ))
    (env : Array (String × Option String) := #[]) : IO (Array HeatMemory) := do
  let app ← IO.appPath
  let args := #[heatMemoryFlag, toString n] ++ (runs.flatMap fun (k, m) => [k, toString m]).toArray
  let out ← IO.Process.output { cmd := app.toString, args, env }
  unless out.exitCode == 0 do
    throw <| IO.userError <| "testHeatMemory needs Linux /proc/self/status (VmRSS, VmHWM), " ++
      s!"/proc/self/stat and /proc/self/clear_refs; the child process failed: {out.stderr}"
  let lines := (out.stdout.splitOn "\n").filter (· ≠ "")
  let rs ← lines.toArray.mapM fun line =>
    match (line.splitOn " ").map String.toNat? with
    | [some growthKB, some faults, some smallAllocs, some units, some steps, some evals] =>
      pure ({ growthKB, faults, smallAllocs, units, steps, evals } : HeatMemory)
    | _ => throw <| IO.userError s!"testHeatMemory: unexpected output of the child: {line}"
  unless rs.size == runs.length do
    throw <| IO.userError s!"testHeatMemory: {rs.size} results for {runs.length} runs"
  return rs

/-- Starts `heatMemoryChild n runs env` as a task on a dedicated thread. -/
def heatMemoryTask (n : ℕ) (runs : List (String × ℕ))
    (env : Array (String × Option String) := #[]) : IO (Task (Except IO.Error (Array HeatMemory))) :=
  IO.asTask (prio := .dedicated) (heatMemoryChild n runs env)

/-- The result of a `heatMemoryTask`. -/
def awaitMemory (t : Task (Except IO.Error (Array HeatMemory))) : IO (Array HeatMemory) := do
  IO.ofExcept (← IO.wait t)

/-- The kinds of the buffer-allocation runs, in the order of `bufferRuns`. -/
def bufferKinds : List String := ["calibrate", "fixed", "accepted", "rejected", "storing"]

/-- The runs of the buffer-allocation child: for each kind, a warm-up run with `m` (code pages and
other first-use costs), then the measured runs with `m` and `2m`. -/
def bufferRuns (m : ℕ) : List (String × ℕ) :=
  bufferKinds.flatMap fun k => [(k, m), (k, m), (k, 2 * m)]

/-- Minor page faults and small allocations per unit (step, attempt or buffer) from the two
measured runs `a` (size `m`) and `b` (size `2m`): their differences divided by the difference of
their units, so that the fixed costs of a run cancel. -/
def perUnit (a b : HeatMemory) : Float × Float :=
  let du := (b.units - a.units).toFloat
  ((b.faults.toFloat - a.faults.toFloat) / du, (b.smallAllocs.toFloat - a.smallAllocs.toFloat) / du)

/-- Memory and buffer allocations of the final-state in-place solvers on the method-of-lines heat
equation (`Examples.heatRhs`, `Examples.heatInit`): `ODE.solveFixedFinalInPlace` (RK4) and
`ODE.solveFinalInPlace` (Dormand–Prince). The plan's rule is "in place means unique buffers": the
buffers are allocated once per solve and no step allocates one. Every measurement runs in a fresh
child process of the test executable (`heatMemoryChild`, Linux `/proc` only; without it the test
fails and names the files it needs). In-process the measurement is masked: after the earlier tests,
and after one storing run, a second storing run of 1000 steps showed `0 kB` of growth, because it
reuses memory the first one freed. The six children run in parallel, and the test takes
`2.4`–`3.7 s`.

* (a) Memory does not grow with the number of steps (asserted), at `n = 4000` unknowns (a state of
  `32 kB`) with the step `h = 0.4 Δx²` (`heatMemStep`). The peak resident set is reset by writing `5`
  to `/proc/self/clear_refs`. The growth is `VmHWM` after the solve minus `VmRSS` before it. The runs
  are RK4 with `1000` and `10⁴` steps (storing `10⁴` states would cost `320 MB`), and Dormand–Prince
  with the tolerances of `Examples.heat` to `1000 h` and `10⁴ h` (`464` and `4812` accepted steps,
  `154 MB` of states, twice that with the derivatives `ODE.solve` keeps). Each growth must be at most
  `8` states plus a slack of `2 MiB`, and the growths for `N` and `10 N` must agree within that slack.
  The slack covers mimalloc's arena commits and what the first kernel launch of the process sets up.
  The children run with `MIMALLOC_ALLOW_THP=0` (`basePagesEnv`): with transparent huge pages the growth
  jumps in units of `2 MiB`. Measured for the four runs, one after the other, all of it in the
  first steps (`1000` steps after
  a `10`-step run in the same process grow by `0 kB`):

  | NumLean | without huge pages | with huge pages |
  |---|---|---|
  | `df10f8e8` | `512`–`588 kB` | `268`–`364 kB` |
  | `1183feef` | `816`–`984 kB` | about `6 MB` (three huge pages) |

  The positive control is the storing `ODE.solveFixed heatOut` (an out-of-place right-hand side),
  RK4, `1000` steps. It must grow
  by at least half of `steps · n · 8 B · 2` (`xs` and `dxs`, `62500 kB`). Measured: `65276 kB`.
* (b) No buffer is allocated per step (asserted). Not as the plan expected: `IO.getNumHeartbeats`
  counts only the small objects that compiled code allocates inline (`lean_alloc_small_object`:
  constructors, closures, boxed scalars). An array or `ByteArray` (a `Buffer`) of any size comes from the
  runtime's `lean_alloc_object`, a plain `mi_malloc` without a heartbeat (checked in the toolchain's
  `libleanshared.so`). So heartbeats do not show whether buffers are allocated. Buffers are counted by
  page faults instead. The child runs with `MIMALLOC_DISALLOW_ARENA_ALLOC=1` and
  `MIMALLOC_ALLOW_THP=0` (`osPagesEnv`): a buffer of `1 MiB` (`n = 2¹⁷`) then gets fresh pages from
  the OS when it is allocated and returns them when it is freed, so each allocation of one costs a
  fixed number of minor page faults (`/proc/self/stat`). The calibration (`m` calls of `heatOut`,
  one buffer each) measured `258.25` faults per buffer (`256` pages and the header). Faults per step
  (per attempt for the adaptive solver) are the difference between runs with `2m` and `m` steps
  (`m = 4`, after a warm-up run), divided by the faults per buffer. The kinds are `fixed`, plus
  `accepted` (`initStep = maxStep = h`, `rtol = atol = 1`: every attempt is accepted) and `rejected`
  (`atol = 1e-300`, `rtol = 0`: every attempt is rejected, then `.stepTooSmall`), which cover both
  branches of `adaptiveLoop`. All three must be below `0.1` buffers per step. Measured: at most `1`
  fault in the whole difference (`±0.25` per step, below `0.001` buffers) in three runs. The positive
  control is the storing `ODE.solveFixed heatOut` in the same measurement. It must show `8` buffers
  per step (within `0.1`): the `4` results of the out-of-place right-hand side, the per-step copy
  of the state (`xs` keeps the old state while `addCombination`
  writes the new one) and `3` stage arguments. The pure `ODE.solveFixed` has no `CopyInto` (settled
  8): it runs the kernels with `CopyInto.byValue`, so the stage argument is the shared `x` after the copy
  and the first `axpy` onto it must copy (stages `2`, `3` and `4`; stage `1` is `x` itself). With
  the `CopyInto` of the state (`copyInto x arg` into the unique `arg`) the count was `5`: measured
  `1291.25` faults per step, `5.00` buffers before the generic kernels, `2066` faults and `8.00`
  buffers after. This is the cost of settled 8, not of the in-place solvers. So
  `axpy`, `copyInto`, the stage kernel `stages`, `combine`, `addCombination`, `embeddedEstimate` and
  the buffer swaps of both loops run in place on unique buffers, which answers the Phase 1 Finding.
  No Impl change was needed.
* Small allocations per step (heartbeats, printed, not asserted). On NumLean `1183feef` they depend on
  `n`:

  | kind | `n = 64` | `n = 4000` | `n = 2¹⁷` | `n = 2¹⁷` on `df10f8e8` |
  |---|---|---|---|---|
  | `fixed` | `6` | `68` | `346` | `380` |
  | `accepted` | `16` | `153` | `989` | `1099` |
  | `rejected` | `13` | `150` | `986` | `1096` |
  | `storing` | `10` | `52` | `242` | `272` |

  At `64` and `4000` `df10f8e8` has the same counts. On `2be7e9c` (the `Buffer` storage) the count was the
  same at the three sizes: RK4 `fixed` `57`, Dormand–Prince `158` per accepted and `155` per rejected
  attempt, storing RK4 `58`. Before the storage switch they were `99`, `286`, `283` and `96`: each
  `axpy`/`copyInto` then made `6` (the `Layout` constructor of `Impl/Vec.lean` and the shape and
  stride vectors that the old `FloatArray`
  kernels `tensorAxpyImpl`/`copySliceImpl` built per call); the generic `ArrayType` kernels build
  none of these vectors. The per-call breakdown has not been re-measured.
  The generated C
  (`.lake/build/ir/SciLeanExamples/Usage.c`, the specializations of `fixedLoop` for
  `Examples.heatFixed` and of `adaptiveLoop` for `Examples.heat`) keeps the observer, the attempt
  kernel and the event check as closures with boxed float arguments. -/
def testHeatMemory : IO Unit := do
  let start ← IO.monoMsNow
  let n := 4000
  let nb := 131072
  let mb := 4
  let tb ← heatMemoryTask nb (bufferRuns mb) osPagesEnv
  let runsA : List (String × ℕ) :=
    [("fixed", 1000), ("fixed", 10000), ("adaptive", 1000), ("adaptive", 10000), ("storing", 1000)]
  let ta ← runsA.mapM fun (k, m) => heatMemoryTask n [(k, m)] basePagesEnv
  let ra ← ta.mapM fun t => return (← awaitMemory t)[0]!
  -- (a)
  let stateKB := n * 8 / 1024
  let slackKB := 2048
  let boundKB := 8 * stateKB + slackKB
  for i in [0:2] do
    let kind := runsA[2 * i]!.1
    let a := ra[2 * i]!
    let b := ra[2 * i + 1]!
    IO.println s!"heat memory {kind} n = {n}: {a.steps} steps +{a.growthKB} kB, {b.steps} steps +{b.growthKB} kB (states {b.steps * n * 8 / 1000000} MB)"
    expect s!"heat memory {kind}: {b.steps} steps are about 10 × {a.steps}"
      (b.steps ≥ 8 * a.steps)
    expect s!"heat memory {kind}: growth for {a.steps} steps ≤ {boundKB} kB" (a.growthKB ≤ boundKB)
      s!"{a.growthKB} kB"
    expect s!"heat memory {kind}: growth for {b.steps} steps ≤ {boundKB} kB" (b.growthKB ≤ boundKB)
      s!"{b.growthKB} kB"
    expect s!"heat memory {kind}: the same growth for {a.steps} and {b.steps} steps"
      (((a.growthKB : Int) - b.growthKB).natAbs ≤ slackKB) s!"{a.growthKB} and {b.growthKB} kB"
  let c := ra[4]!
  let storedKB := c.steps * n * 8 * 2 / 1024
  IO.println s!"heat memory storing control n = {n}: {c.steps} steps +{c.growthKB} kB (xs, dxs {storedKB} kB)"
  expect "heat memory storing control: the stored states are seen" (2 * c.growthKB ≥ storedKB)
    s!"{c.growthKB} kB, stored {storedKB} kB"
  -- (b)
  let rb ← awaitMemory tb
  let per (k : String) : Float × Float :=
    let i := bufferKinds.idxOf k
    perUnit rb[3 * i + 1]! rb[3 * i + 2]!
  let (fBuf, _) := per "calibrate"
  IO.println s!"heat buffers n = {nb}: {fBuf} faults per buffer"
  expect "heat buffers: a buffer is seen as page faults" (fBuf ≥ 64) s!"{fBuf} faults per buffer"
  for (k, want) in [("fixed", 0.0), ("accepted", 0.0), ("rejected", 0.0), ("storing", 8.0)] do
    let (faults, small) := per k
    let buffers := faults / fBuf
    IO.println s!"heat buffers {k}: {faults} faults, {buffers} buffers, {small} small allocations per step"
    expect s!"heat buffers {k}: {want} buffers per step" ((buffers - want).abs < 0.1) s!"{buffers}"
  let stop ← IO.monoMsNow
  IO.println s!"testHeatMemory: {stop - start} ms"

/-- Runs the ODE tests. -/
def run : IO Unit := do
  testTableaux
  testVec
  testStep
  testStepError
  testErrorNorm
  testStepErrorScaling
  testObservedOrder
  testSolveFixed
  testFixedConvergence
  testLotkaVolterraRK4
  testControl
  testAttempt
  testSolveFinal
  testSolve
  testSolveSciPy
  testNormwise
  testEval
  testSolveUntil
  testExamples
  testHeat
  testHeatMemory

end SciLeanTests.ODE
