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

/-! ## Axiom audit

The proved base theorems of the area depend only on the three standard axioms (no `sorryAx`). -/

/--
info: 'SciLeanReborn.ODE.step_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_eq

/--
info: 'SciLeanReborn.ODE.step_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_euler

/--
info: 'SciLeanReborn.ODE.step_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_midpoint

/--
info: 'SciLeanReborn.ODE.step_heun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_heun

/--
info: 'SciLeanReborn.ODE.step_ralston' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_ralston

/--
info: 'SciLeanReborn.ODE.step_heunEuler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_heunEuler

/--
info: 'SciLeanReborn.ODE.step_polynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.step_polynomial

/--
info: 'SciLeanReborn.ODE.Method.quadrature_conditions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.Method.quadrature_conditions

/--
info: 'SciLeanReborn.ODE.solveFixedFinal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFixedFinal_eq

/--
info: 'SciLeanReborn.ODE.solveFixedFinalInPlace_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFixedFinalInPlace_eq

/--
info: 'SciLeanReborn.ODE.solveFixed_eq_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFixed_eq_iterate

/--
info: 'SciLeanReborn.ODE.solveFixed_sizes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFixed_sizes

/--
info: 'SciLeanReborn.ODE.solveFixed_error_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SciLeanReborn.ODE.solveFixed_error_le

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
tolerance `1e-13`). Also an empty state gives `0`, and `err = 0` gives `0` exactly. -/
def testErrorNorm : IO Unit := do
  let cfg : ODE.Config Float := { rtol := 1e-3, atol := 1e-6 }
  let x : Float^[3] := ⊞[1.0, -2.0, 0.5]
  let x' : Float^[3] := ⊞[1.5, -1.0, -0.25]
  let err : Float^[3] := ⊞[1e-3, -2e-3, 5e-4]
  let r1 := 1e-3 / (1e-6 + 1e-3 * 1.5)
  let r2 := -2e-3 / (1e-6 + 1e-3 * 2.0)
  let r3 := 5e-4 / (1e-6 + 1e-3 * 0.5)
  let want := Float.sqrt ((r1 * r1 + r2 * r2 + r3 * r3) / 3)
  expectNear "errorNorm 3 components" (ODE.errorNorm cfg x x' err) want 1e-13
  expectNear "errorNorm 3 components (literal)" (ODE.errorNorm cfg x x' err) 0.9016402019834 1e-12
  expectNear "errorNorm zero error" (ODE.errorNorm cfg x x' (0 : Float^[3])) 0 0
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
  Impl.ODE.copyInto (fTensor t x) dx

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
      r.status == .success)
    let rf := ODE.solveFixedFinalInPlace fInPlace 0.2 1.4 x0 0 m
    expect s!"solveFixedFinalInPlace {name} steps = 0" (rf.t == 0.2 && eq2 rf.x x0 &&
      rf.steps == 0 && rf.evals == 0)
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

end SciLeanRebornTests.ODE
