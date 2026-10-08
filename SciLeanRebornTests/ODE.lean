import SciLeanReborn
import SciLeanReborn.Examples
import SciLeanRebornTests.Check

/-!
# ODE tests

Entry points to test: `ODE.solve`, `ODE.solveFixed`, `ODE.Result.eval`, `ODE.solveUntil`,
`ODE.step`.
References: SciPy `solve_ivp` with `RK45`/`DOP853`, `dense_output` and `events`; the
Lotka–Volterra system of `Examples.lotkaVolterra`; the observed convergence rate of `rk4`.
-/

open SciLeanReborn SciLeanRebornTests

namespace SciLeanRebornTests.ODE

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
(`dopri5`, `tsit5`) also have last row of `a` equal to `b`, `c₇ = 1`, `b₇ = 0`. Tolerance `1e-14`
for the rational tables. The `tsit5` decimals are rounded to 16-17 digits and `RatCast` at `Float`
is up to 1 ulp off (GAP(N4)), so its tolerance is `1e-13`. Measured residuals (largest over rows,
`b`, `b̂`): rational tables `≤ 2.3e-16`, `tsit5` row sums `5.6e-16`, `b` `1.5e-15`, `b̂` `8.9e-16`. -/
def testTableaux : IO Unit := do
  let tol := 1e-14
  let methods : List (String × ODE.Method Float) :=
    [("euler", .euler), ("midpoint", .midpoint), ("heun", .heun), ("ralston", .ralston),
     ("heunEuler", .heunEuler), ("rk4", .rk4), ("dopri5", .dopri5)]
  for (name, m) in methods do
    checkTableau name m.stages m.tableau m.order tol
  checkTableau "tsit5" (ODE.Method.tsit5 : ODE.Method Float).stages
    (ODE.Method.tsit5 : ODE.Method Float).tableau 5 1e-13
  checkFsal "dopri5" (ODE.Method.dopri5 : ODE.Method Float).tableau
  checkFsal "tsit5" (ODE.Method.tsit5 : ODE.Method Float).tableau

/-- `ODE` vector helpers at `Float`: `axpy a x y` agrees with `y + a • x` (bitwise: the same
products and sums), and `copyInto x dst` is `x` also when `dst` holds `NaN` and `∞` (the old
contents are not read: `0 • dst` would not give `x`). Both are called on fresh (unique) buffers,
where they work in place. -/
def testVec : IO Unit := do
  let nan : Float := 0.0 / 0.0
  let inf : Float := 1.0 / 0.0
  let mk (a b c d : Float) : Float^[Fin 4] := ⊞[a, b, c, d]
  let x := mk 1.5 (-2.0) 0.25 4.0
  let y := mk 0.5 3.0 (-1.0) 0.125
  for a in [0.0, 1.0, -0.75, 3.0] do
    let got := Impl.ODE.axpy a (mk 1.5 (-2.0) 0.25 4.0) (mk 0.5 3.0 (-1.0) 0.125)
    let want := y + a • x
    for i in List.finRange 4 do
      expect s!"axpy {a} [{i}]" (got[i] == want[i]) s!"got {got[i]}, want {want[i]}"
  -- `x` and `y` stay as they were (`x` is only read, `y` was shared here)
  let shared := Impl.ODE.axpy 2.0 x y
  for i in List.finRange 4 do
    expect s!"axpy shared y [{i}]" (y[i] == (mk 0.5 3.0 (-1.0) 0.125)[i])
    expect s!"axpy shared x [{i}]" (x[i] == (mk 1.5 (-2.0) 0.25 4.0)[i])
    expect s!"axpy shared result [{i}]" (shared[i] == y[i] + 2.0 * x[i])
  for dst in [mk nan nan nan nan, mk inf (-inf) nan 0.0, mk 7.0 8.0 9.0 10.0] do
    let got := Impl.ODE.copyInto (mk 1.5 (-2.0) 0.25 4.0) dst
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

/-- Runs the ODE tests. -/
def run : IO Unit := do
  testTableaux
  testVec
  testStep

end SciLeanRebornTests.ODE
