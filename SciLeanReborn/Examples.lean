module

public import SciLeanReborn.RootFinding
public import SciLeanReborn.Quadrature
public import SciLeanReborn.Interpolation
public import SciLeanReborn.Optimization
public import SciLeanReborn.ODE

/-!
# Examples

What calling the API looks like at `Float`. Every example is implemented and computable,
except the ODE ones that call `solve`, `Result.eval` or `solveUntil`, which are `noncomputable`
until those are implemented (`lotkaVolterraRK4` is computable); `scileantests`
runs the computable ones and checks the results.
-/

@[expose] public section

namespace SciLeanReborn.Examples

open NumLean SciLeanReborn

/-! ## Root finding -/

/-- `√2` by Brent in `[1, 2]`, default tolerances. -/
def sqrt2 : Roots.Result Float :=
  Roots.findZero (fun x => x * x - 2) 1 2

/-- The same by Newton, value and derivative together. -/
def sqrt2Newton : Roots.Result Float :=
  Roots.newton (fun x => (x * x - 2, 2 * x)) 1 { ftol := 1e-14 }

/-- Intersection of the unit circle with the line `y = x`, as a 2×2 system. -/
def circleLine : Roots.Result (Float^[2]) :=
  Roots.newtonSystem
    (fun x =>
      (⊞[x[0] * x[0] + x[1] * x[1] - 1, x[0] - x[1]],
       Tensor.ofFn fun ij : Fin 2 × Fin 2 =>
         match ij with
         | (0, 0) => 2 * x[0] | (0, 1) => 2 * x[1]
         | (1, 0) => 1        | (1, 1) => -1))
    ⊞[1.0, 0.0]

/-! ## Quadrature -/

/-- `∫₋₁¹ exp (-x²)` adaptively, to relative tolerance `1e-10`. -/
def gaussian : Quad.Result Float Float :=
  Quad.integrate (fun x => Float.exp (-x * x)) (-1) 1 { rtol := 1e-10 }

/-- `∫ℝ exp (-x²) = √π` through the whole-line transformation. -/
def gaussianLine : Quad.Result Float Float :=
  Quad.integrateOn (fun x => Float.exp (-x * x)) .univ

/-- A fixed 5-point Gauss–Legendre rule on `[0, 1]`, and its nodes for use elsewhere. -/
def gl5 : Float := (Quad.Rule.gaussLegendre 5 1e-12).rule.apply (fun x => x * x * x) 0 1

/-- A vector-valued integrand: the first two moments at once. -/
def moments : Quad.Result Float (Float^[2]) :=
  Quad.integrate (fun x => ⊞[x, x * x]) 0 1

/-! ## Interpolation -/

/-- Cubic spline through five points, evaluated at `0.3`, with its derivative. -/
def spline : Float × Float :=
  let p := Interp.interp1D (.cubicSpline .natural) ⊞[0.0, 0.25, 0.5, 0.75, 1.0] ⊞[0.0, 1, 0, -1, 0]
  (p.eval 0.3, p.deriv 0.3)

/-- Samples on a uniform grid, linear interpolation, then its integral over `[0, 1]`. -/
def uniformLinear : Float :=
  (Interp.Interp1D.uniform .linear 0 1 ⊞[0.0, 1, 4, 9, 16]).integral 0 1

/-- Polynomial interpolation at Chebyshev nodes. -/
def chebyshev : Float :=
  let xs := Interp.chebyshevNodes 20 (-1) 1
  let ys : Float^[20] := Tensor.ofFn fun i : Fin 20 => 1 / (1 + 25 * xs[i] * xs[i])
  (Interp.interp1D .lagrange xs ys).eval 0.7

/-- A 4×3 grid of vector-valued data. -/
def grid2D (values : (Float^[3])^[4, 3]) : Float^[3] :=
  (Interp.Interp2D.mk .linear ⊞[0.0, 1, 2, 3] ⊞[0.0, 1, 2] values).eval 1.5 0.5

/-! ## Optimization -/

/-- The Rosenbrock function with its gradient. -/
def rosenbrock (x : Float^[2]) : Float × Float^[2] :=
  let a := 1 - x[0]
  let b := x[1] - x[0] * x[0]
  (a * a + 100 * b * b, ⊞[-2 * a - 400 * x[0] * b, 200 * b])

/-- L-BFGS from `(-1.2, 1)`, default (strong Wolfe) line search. -/
def rosenbrockMin : Optim.Result Float (Float^[2]) :=
  Optim.minimize rosenbrock ⊞[-1.2, 1.0]

/-- Gradient descent with backtracking, custom tolerances. -/
def rosenbrockGD : Optim.Result Float (Float^[2]) :=
  Optim.minimize rosenbrock ⊞[-1.2, 1.0] (.gradientDescent (.backtracking (c₁ := 1e-4)))
    { gtol := 1e-6, maxIter := 10000 }

/-- Derivative-free. -/
def rosenbrockNM : Optim.Result Float (Float^[2]) :=
  Optim.nelderMead (fun x => (rosenbrock x).1) ⊞[-1.2, 1.0]

/-- One variable on an interval. -/
def oneDim : Optim.Result Float Float :=
  Optim.minimize1D (fun x => (x - 1) * (x - 1) + Float.sin x) 0 3

/-! ## ODE -/

/-- The Lotka–Volterra predator–prey system of SciPy's `solve_ivp` documentation:
`u = (prey, predators)`. -/
def lotkaVolterraRhs (_t : Float) (u : Float^[2]) : Float^[2] :=
  ⊞[1.5 * u[0] - u[0] * u[1], u[0] * u[1] - 3 * u[1]]

-- `noncomputable` on `lotkaVolterra`, `lotkaVolterraAt` and `lotkaVolterraEvent`: drop it when
-- `solve`, `Result.eval` and `solveUntil` are implemented (Phases 3–4; their bodies are `sorry`,
-- and a closed constant would run at module initialization). `solveFixed` is implemented.
/-- Adaptive Dormand–Prince on `[0, 15]` from `(10, 5)`. -/
noncomputable def lotkaVolterra : ODE.Result Float (Float^[2]) :=
  ODE.solve lotkaVolterraRhs 0 15 ⊞[10.0, 5.0] .dopri5 { rtol := 1e-8, atol := 1e-8 }

/-- Dense output of the solution at `t = 7.5`. -/
noncomputable def lotkaVolterraAt : Float^[2] := lotkaVolterra.eval 7.5

/-- Classical RK4 with 1500 fixed steps. -/
def lotkaVolterraRK4 : ODE.Result Float (Float^[2]) :=
  ODE.solveFixed lotkaVolterraRhs 0 15 ⊞[10.0, 5.0] 1500 .rk4

/-- Stop when the predators reach 10. -/
noncomputable def lotkaVolterraEvent : ODE.Result Float (Float^[2]) :=
  ODE.solveUntil lotkaVolterraRhs 0 15 ⊞[10.0, 5.0] (fun _ u => u[1] - 10)

end SciLeanReborn.Examples
