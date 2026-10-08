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

/-- Runs the ODE tests. -/
def run : IO Unit := do
  testTableaux
  testVec

end SciLeanRebornTests.ODE
