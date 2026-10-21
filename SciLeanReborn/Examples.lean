module

public import SciLeanReborn.RootFinding
public import SciLeanReborn.Quadrature
public import SciLeanReborn.Interpolation
public import SciLeanReborn.Optimization
public import SciLeanReborn.ODE
public import SciLeanReborn.LinearAlgebra
public import SciLeanReborn.FiniteDifferences

/-!
# Examples

What calling the API looks like at `Float`. Every example is implemented and computable,
except the linear algebra ones whose entry point is still `sorry` (the LU, Cholesky and
tridiagonal solves are computable), which are `noncomputable` until that area is implemented; `scileantests` runs the computable ones and checks the results.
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

/-! ## Linear algebra -/

/-- LU solve of a 3×3 system whose leading entry is zero, so it needs pivoting; the solution is
`(5/3, 2/3, -1/3)`. -/
def luSolve : Option (Float^[3]) :=
  (LinearAlgebra.LU.factor
    (⊞[[0.0, 2.0, 1.0], [1.0, 1.0, 1.0], [2.0, 1.0, 3.0]] : Float^[3, 3])).map
      fun f => LinearAlgebra.LU.solve f ⊞[1.0, 2.0, 3.0]

/-- A tridiagonal system of size 4 (the 1D Laplacian with a doubled diagonal). -/
def tridiagonal : Option (Float^[4]) :=
  LinearAlgebra.solveTridiagonal ⊞[0.0, -1, -1, -1] ⊞[2.0, 2, 2, 2] ⊞[-1.0, -1, -1, 0]
    ⊞[1.0, 0, 0, 1]

-- `noncomputable` on the constants of the ODE section whose entry point is still `sorry`: drop it
-- when that entry point is implemented (a closed constant would run at module initialization).
-- The direct solvers, `qr`, `lineFit`, `lineFitMinNorm`, `schur`, `schurEigenvalues`, `svd`,
-- `ritzValues`, `cgLaplacian` and `gmresConvection` are computable.
/-- Cholesky factorization of a 3×3 symmetric positive definite matrix. -/
def cholesky : Option (LinearAlgebra.Cholesky Float (Fin 3)) :=
  LinearAlgebra.Cholesky.factor
    (⊞[[4.0, 2.0, 2.0], [2.0, 5.0, 3.0], [2.0, 3.0, 6.0]] : Float^[3, 3])

/-- Householder QR of a 4×3 matrix. -/
def qr : LinearAlgebra.QR Float (Fin 4) (Fin 3) :=
  LinearAlgebra.QR.factor
    (⊞[[1.0, 0.0, 1.0], [1.0, 1.0, 0.0], [1.0, 2.0, 1.0], [1.0, 3.0, 3.0]] : Float^[4, 3])

/-- Fit of a line `y = c₀ + c₁ t` through four points by QR: the design matrix has columns
`1` and `t`. -/
def lineFit : Option (Float^[2]) :=
  LinearAlgebra.lstsq
    (⊞[[1.0, 0.0], [1.0, 1.0], [1.0, 2.0], [1.0, 3.0]] : Float^[4, 2]) ⊞[1.0, 2.0, 2.0, 4.0]

/-- The same fit as the minimum-norm minimizer by SVD (`rcond = 0`: every singular value is
kept). -/
def lineFitMinNorm : LinearAlgebra.Result Float (Float^[2]) :=
  LinearAlgebra.lstsqMinNorm
    (⊞[[1.0, 0.0], [1.0, 1.0], [1.0, 2.0], [1.0, 3.0]] : Float^[4, 2]) ⊞[1.0, 2.0, 2.0, 4.0] 0

/-- Real Schur form of a 3×3 matrix with a complex pair of eigenvalues (a rotation by `90°`
in the first two coordinates, and the eigenvalue `2`). The matrix is already upper Hessenberg
with an exact zero at `t[2, 1]`, so even the default `tol = 0` deflates it: `converged` with `0`
QR steps and `T = A` (the block `[[0, -1], [1, 0]]` is already standard). -/
def schur : LinearAlgebra.Schur Float (Fin 3) :=
  LinearAlgebra.schur
    (⊞[[0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 2.0]] : Float^[3, 3])

/-- Its eigenvalues, real and imaginary parts: `±i` and `2`. -/
def schurEigenvalues : Float^[3] × Float^[3] := schur.eigenvalues

/-- SVD of a 3×2 matrix with orthogonal columns: with the default config it is `converged` in one
(rotation-free) sweep, `σ = (3, 2)`, `U = [[1, 0], [0, 1], [0, 0]]` and `V = 1`. -/
def svd : LinearAlgebra.SVD Float (Fin 3) (Fin 2) :=
  LinearAlgebra.svd (⊞[[3.0, 0.0], [0.0, 2.0], [0.0, 0.0]] : Float^[3, 2])

/-- The 1D Laplacian `tridiag(-1, 2, -1)` of size `n`, as an operator. -/
def laplacian1D (n : ℕ) (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i : Fin n =>
    2 * x[i] - (if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin n)] else 0)
      - (if h : i.val + 1 < n then x[(⟨i.val + 1, h⟩ : Fin n)] else 0)

/-- Lanczos Ritz values of the 1D Laplacian of size 20 after 5 steps; the extreme ones
approximate the extreme eigenvalues. -/
def ritzValues : Float^[5] :=
  (LinearAlgebra.lanczos (laplacian1D 20) (Tensor.ofFn fun _ : Fin 20 => 1) 5).ritzValues

/-- Conjugate gradients on the 1D Laplacian given matrix-free. -/
def cgLaplacian : LinearAlgebra.Result Float (Float^[20]) :=
  LinearAlgebra.cg (K := Float) (fun x => laplacian1D 20 x) (Tensor.ofFn fun _ : Fin 20 => 1) 0
    { LinearAlgebra.KrylovConfig.ofDim 20 with rtol := 1e-10 }

/-- GMRES on a small nonsymmetric operator: the 1D convection–diffusion stencil
`tridiag(-1.5, 2, -0.5)`. -/
def gmresConvection : LinearAlgebra.Result Float (Float^[10]) :=
  LinearAlgebra.gmres (K := Float)
    (fun x => Tensor.ofFn fun i : Fin 10 =>
      2 * x[i] - 1.5 * (if h : 0 < i.val then x[(⟨i.val - 1, by omega⟩ : Fin 10)] else 0)
        - 0.5 * (if h : i.val + 1 < 10 then x[(⟨i.val + 1, h⟩ : Fin 10)] else 0))
    (Tensor.ofFn fun _ : Fin 10 => 1) 0 { LinearAlgebra.KrylovConfig.ofDim 10 with rtol := 1e-10 }

/-! ## ODE -/

/-- The Lotka–Volterra predator–prey system of SciPy's `solve_ivp` documentation:
`u = (prey, predators)`. -/
def lotkaVolterraRhs (_t : Float) (u : Float^[2]) : Float^[2] :=
  ⊞[1.5 * u[0] - u[0] * u[1], u[0] * u[1] - 3 * u[1]]

/-- Adaptive Dormand–Prince on `[0, 15]` from `(10, 5)`. -/
def lotkaVolterra : ODE.Result Float (Float^[2]) :=
  ODE.solve lotkaVolterraRhs 0 15 ⊞[10.0, 5.0] .dopri5 { rtol := 1e-8, atol := 1e-8 }

/-- Dense output of the solution at `t = 7.5`. -/
def lotkaVolterraAt : Float^[2] := lotkaVolterra.eval 7.5

/-- Classical RK4 with 1500 fixed steps. -/
def lotkaVolterraRK4 : ODE.Result Float (Float^[2]) :=
  ODE.solveFixed lotkaVolterraRhs 0 15 ⊞[10.0, 5.0] 1500 .rk4

/-- Stop when the predators reach 9 (they peak at 9.32 on `[0, 15]`, so a threshold of 10 would
never fire). -/
def lotkaVolterraEvent : ODE.Result Float (Float^[2]) :=
  ODE.solveUntil lotkaVolterraRhs 0 15 ⊞[10.0, 5.0] (fun _ u => u[1] - 9)

/-- The run of `lotkaVolterra` without the arrays: the final-state solver, `O(state)` memory. -/
def lotkaVolterraFinal : ODE.FinalResult Float (Float^[2]) :=
  ODE.solveFinal lotkaVolterraRhs 0 15 ⊞[10.0, 5.0] .dopri5 { rtol := 1e-8, atol := 1e-8 }

/-- The run of `lotkaVolterraRK4` without the arrays. -/
def lotkaVolterraRK4Final : ODE.FinalResult Float (Float^[2]) :=
  ODE.solveFixedFinal lotkaVolterraRhs 0 15 ⊞[10.0, 5.0] 1500 .rk4

/-- The run of `lotkaVolterraEvent` without the arrays. -/
def lotkaVolterraEventFinal : ODE.FinalResult Float (Float^[2]) :=
  ODE.solveUntilFinal lotkaVolterraRhs 0 15 ⊞[10.0, 5.0] (fun _ u => u[1] - 9)

/-- One Dormand–Prince step of size `0.01` from `(10, 5)`. -/
def lotkaVolterraStep : Float^[2] :=
  ODE.step .dopri5 lotkaVolterraRhs 0 0.01 ⊞[10.0, 5.0]

/-- The embedded error estimate of that step. -/
def lotkaVolterraStepError : Float^[2] :=
  ODE.stepError .dopri5 lotkaVolterraRhs 0 0.01 ⊞[10.0, 5.0]

/-- The scaled error norm of that step at the default tolerances: the step is accepted iff it is
at most `1`. -/
def lotkaVolterraErrorNorm : Float :=
  ODE.errorNorm {} ⊞[10.0, 5.0] lotkaVolterraStep lotkaVolterraStepError

/-- The 1D heat equation `u_t = u_xx` on `(0, 1)` with zero Dirichlet boundary values, by the
method of lines on `n` interior nodes `xᵢ = (i+1) Δx`, `Δx = 1/(n+1)`:
`duᵢ = (uᵢ₋₁ − 2 uᵢ + uᵢ₊₁) / Δx²` with `u₋₁ = uₙ = 0`.

An in-place right-hand side: `du` is the scratch buffer the solver owns and the result is written
into it element by element, `Tensor.set` in a `for_all_fast` loop. It reads only `u` (never the old
contents of `du`) and allocates nothing when `du` is unique. -/
def heatRhs (n : ℕ) (_t : Float) (u du : Float^[n]) : Float^[n] := Id.run do
  let c := ((n + 1).toFloat) ^ 2
  let mut du := du
  for_all_fast hi : i in 0...n do
    have hi' : i < n := (Std.Rco.mem_iff.mp hi).2
    let left := if h : 0 < i then u.get ⟨i - 1, by omega⟩ else 0
    let right := if h : i + 1 < n then u.get ⟨i + 1, h⟩ else 0
    du := du.set ⟨i, hi'⟩ ((left - 2 * u.get ⟨i, hi'⟩ + right) * c)
  return du

/-- The initial value of the heat equation, `uᵢ = sin(π xᵢ) + ½ sin(3π xᵢ)` at `xᵢ = (i+1) Δx`,
`Δx = 1/(n+1)`. These are two eigenvectors of the discrete Laplacian with eigenvalues
`−λₖ`, `λₖ = (4/Δx²) sin²(kπΔx/2)`, so the exact solution of the semi-discrete system
`u' = heatRhs n t u` is `uᵢ(t) = e^{−λ₁ t} sin(π xᵢ) + ½ e^{−λ₃ t} sin(3π xᵢ)`. -/
def heatInit (n : ℕ) : Float^[n] :=
  Tensor.ofFn fun i : Fin n =>
    let x := (i.val + 1).toFloat / (n + 1).toFloat
    Float.sin (3.141592653589793 * x) + 0.5 * Float.sin (3 * 3.141592653589793 * x)

/-- Adaptive Dormand–Prince on the heat equation from `heatInit n` to `t1`, with the in-place
right-hand side `heatRhs n`: the final-state solver, memory `O(n)`. The system is stiff (the
eigenvalues reach `4/Δx²`), so the step is limited by stability, not accuracy. -/
def heat (n : ℕ) (t1 : Float) : ODE.FinalResult Float (Float^[n]) :=
  ODE.solveFinalInPlace (heatRhs n) 0 t1 (heatInit n) .dopri5 { rtol := 1e-6, atol := 1e-9 }

/-- Classical RK4 with `steps` fixed steps on the heat equation, final-state solver with the
in-place right-hand side `heatRhs n`. RK4 is stable for `h · λ ≤ 2.78`, so the step must satisfy
`h · 4/Δx² ≤ 2.78`, `Δx = 1/(n+1)`, i.e. `steps ≥ t1 · 4 (n+1)² / 2.78`. -/
def heatFixed (n : ℕ) (t1 : Float) (steps : ℕ) : ODE.FinalResult Float (Float^[n]) :=
  ODE.solveFixedFinalInPlace (heatRhs n) 0 t1 (heatInit n) steps .rk4

/-- The heat equation on `n = 2m + 1` nodes, stopped when the value at the middle node
(`x = 1/2`, index `m`) drops to `1/4`: the event `u_m − 1/4 = 0`, Dormand–Prince, in-place
right-hand side. By the exact semi-discrete solution the middle value is
`e^{−λ₁ t} − ½ e^{−λ₃ t}`; it starts at `1/2` (the sign change is the first one). -/
def heatUntil (m : ℕ) (t1 : Float) : ODE.FinalResult Float (Float^[2 * m + 1]) :=
  ODE.solveUntilFinalInPlace (heatRhs (2 * m + 1)) 0 t1 (heatInit (2 * m + 1))
    (fun _ u => u.get ⟨m, by omega⟩ - 0.25) .dopri5 { rtol := 1e-6, atol := 1e-9 }

/-! ## Finite differences

Numerical differentiation of functions (`derivative`, `gradient`, `jacobian`, `hessian`), the
grid operators (`applyAxis`, `laplacian2D`, `toMatrix`, `tridiagonal`, `poisson1D`, the 2D Poisson
solve `poisson2D` by `cg`), the ENO/WENO reconstruction (`wenoStep`) and the scalar conservation
laws by the method of lines (`advection`, `advectionWENO`, `burgersMUSCL`) and the compact
schemes (`compactDerivative`) are implemented, so their examples are computable and `scileantests`
runs them. -/

/-- The derivative of `sin` at `1` by Richardson-extrapolated central differences (the stencil
`central2`, the default), with the automatic step; `value` is `cos 1`, `error` the estimate
and `status` the stopping reason. -/
def sinDerivative : FinDiff.Derivatives.Result Float :=
  FinDiff.Derivatives.derivative Float.sin 1 FinDiff.Stencil.central2

/-- The Jacobian of `(x, y) ↦ (x y, x + sin y)` at `(1, 2)`, by central differences. -/
def jacobianExample : Float^[2, 2] :=
  FinDiff.Derivatives.jacobian (fun x : Float^[2] => ⊞[x[0] * x[1], x[0] + Float.sin x[1]])
    ⊞[1.0, 2.0]

/-- L-BFGS on Rosenbrock from `(-1.2, 1)` with the gradient by central differences (the
automatic step) as the `fg` oracle. The finite-difference gradient has an error of about
`1e-9` near the minimum, so the default `gtol = 1e-8` is at the noise level: the tolerance is
`1e-5`, which the noise can reach. -/
def rosenbrockFD : Optim.Result Float (Float^[2]) :=
  Optim.minimize
    (fun x => ((rosenbrock x).1, FinDiff.Derivatives.gradient (fun y => (rosenbrock y).1) x))
    ⊞[-1.2, 1.0] .lbfgs { gtol := 1e-5 }

/-- The circle–line system of `circleLine` by Newton's method, the Jacobian by central
differences (the automatic step). -/
def circleLineFD : Roots.Result (Float^[2]) :=
  let F : Float^[2] → Float^[2] := fun x => ⊞[x[0] * x[0] + x[1] * x[1] - 1, x[0] - x[1]]
  Roots.newtonSystem (fun x => (F x, FinDiff.Derivatives.jacobian F x)) ⊞[1.0, 0.0]

/-- The 1D Poisson problem `-u'' = 1` on `(0, 1)` with `u(0) = u(1) = 0`: 99 interior nodes of
spacing `h = 0.01`, solved through the tridiagonal operator. The exact solution is
`x (1 - x) / 2`. -/
def poisson : Option (Float^[99]) :=
  FinDiff.poisson1D 0.01 (Tensor.ofFn fun _ : Fin 99 => (1 : Float))

/-- The 2D Poisson problem `-Δu = f` on the unit square with `u = 0` on the boundary, `f = 2 π²
sin (π x) sin (π y)`, on `n × n` interior nodes `(xᵢ, yⱼ) = ((i + 1) h, (j + 1) h)` of spacing
`h = 1 / (n + 1)`. The exact solution is `sin (π x) sin (π y)`. Solved matrix-free by
`LinearAlgebra.cgInPlace` with the operator `u ↦ -laplacian2DInPlace (.dirichlet 0 0) h h u` (the
negation is `(-1) •` on the buffer that `laplacian2DInPlace` returns, which is the solver's scratch
buffer, so the operator allocates no grid), `x₀ = 0` and `rtol = 1e-10`. -/
def poisson2D (n : ℕ) : LinearAlgebra.Result Float (Float^[n, n]) :=
  let h : Float := 1 / (n + 1).toFloat
  let pi : Float := 3.141592653589793
  let f : Float^[n, n] := Tensor.ofFn fun ij : Fin n × Fin n =>
    2 * pi * pi * Float.sin (pi * ((ij.1.1 + 1).toFloat * h)) *
      Float.sin (pi * ((ij.2.1 + 1).toFloat * h))
  LinearAlgebra.cgInPlace (K := Float)
    (fun u dst => (-1 : Float) • FinDiff.laplacian2DInPlace (.dirichlet 0 0) h h u dst)
    f 0 { LinearAlgebra.KrylovConfig.ofDim (n * n) with rtol := 1e-10 }

/-- The WENO5 (Jiang–Shu) interface values of a step: the left and right states at the
interfaces `i + 1/2` of eight cells, `0` on the left half and `1` on the right half, with the
step's values as Dirichlet ghosts. -/
def wenoStep : Float^[8] × Float^[8] :=
  FinDiff.reconstruct .weno5 (.dirichlet 0 1) ⊞[0.0, 0, 0, 0, 1, 1, 1, 1]

/-- Linear advection `uₜ + uₓ = 0` of `sin (2 π x)` on the periodic unit interval with `n`
nodes: the law `⟨id, fun _ => 1⟩` (flux `u`, speed `1`), WENO5 with the global Lax–Friedrichs
splitting and SSP-RK3 through `ODE.solveFixed`. -/
def advection (n steps : ℕ) (t1 : Float) : ODE.Result Float (Float^[n]) :=
  let h : Float := 1 / n.toFloat
  let u0 : Float^[n] :=
    Tensor.ofFn fun i : Fin n => Float.sin (6.283185307179586 * i.val.toFloat * h)
  ODE.solveFixed
    (fun _ u => FinDiff.rhs ⟨id, fun _ => 1⟩ .weno .periodic h u)
    0 t1 u0 steps (.custom FinDiff.sspRK3 3)

/-- The final state at `t1` of linear advection `uₜ + uₓ = 0` of `sin (2 π x)` on the periodic unit
interval with `n` nodes `xᵢ = i h`, `h = 1 / n`: the law `⟨id, fun _ => 1⟩`, WENO5 (`.weno`) and
SSP-RK3 by the fixed-step in-place solver, with `⌈t1 / cflStep⌉` steps for the Courant number
`0.5` (the SSP property and the CFL condition need fixed steps, and an adaptive solver would
triple the cost by step doubling). The exact solution is `u0` translated by `t1`: `u0` itself at
integer `t1`. -/
def advectionWENO (n : ℕ) (t1 : Float) : ODE.FinalResult Float (Float^[n]) :=
  let law : FinDiff.ConservationLaw Float := ⟨id, fun _ => 1⟩
  let h : Float := 1 / n.toFloat
  let u0 : Float^[n] :=
    Tensor.ofFn fun i : Fin n => Float.sin (6.283185307179586 * i.val.toFloat * h)
  let steps : ℕ := (t1 / FinDiff.cflStep law u0 h 0.5).ceil.toUInt64.toNat
  ODE.solveFixedFinalInPlace
    (fun _ x dx => FinDiff.rhsInPlace law .weno .periodic h x dx)
    0 t1 u0 steps (.custom FinDiff.sspRK3 3)

/-- The final state at `t1` of Burgers' equation `uₜ + (u² / 2)ₓ = 0` (the law
`⟨fun u => u * u / 2, id⟩`) for the Riemann data `uL` for `x < 0` and `uR` for `x ≥ 0` on
`[-1, 1]` with `n` cells, centres `xᵢ = -1 + (i + 1/2) h`, `h = 2 / n`: MUSCL (`.muscl`: minmod
with the Rusanov flux), the outflow boundaries `.oneSided` (constant extrapolation) and SSP-RK3 by
the fixed-step in-place solver at the Courant number `0.5` of the initial data. For `uL > uR` the
solution is a shock moving at speed `(uL + uR) / 2`, for `uL < uR` a rarefaction fan. -/
def burgersMUSCL (n : ℕ) (uL uR t1 : Float) : ODE.FinalResult Float (Float^[n]) :=
  let law : FinDiff.ConservationLaw Float := ⟨fun u => u * u / 2, id⟩
  let h : Float := 2 / n.toFloat
  let u0 : Float^[n] :=
    Tensor.ofFn fun i : Fin n => if -1 + (i.val.toFloat + 0.5) * h < 0 then uL else uR
  let steps : ℕ := (t1 / FinDiff.cflStep law u0 h 0.5).ceil.toUInt64.toNat
  ODE.solveFixedFinalInPlace
    (fun _ x dx => FinDiff.rhsInPlace law .muscl .oneSided h x dx)
    0 t1 u0 steps (.custom FinDiff.sspRK3 3)

/-- The sixth-order compact (Padé) first derivative of `sin (2 π x)` on a periodic grid of `n`
nodes, through the cyclic tridiagonal solve. -/
def compactDerivative (n : ℕ) : Option (Float^[n]) :=
  let h : Float := 1 / n.toFloat
  FinDiff.Compact.applyPeriodic FinDiff.Compact.first6 h
    (Tensor.ofFn fun i : Fin n => Float.sin (6.283185307179586 * i.val.toFloat * h))

end SciLeanReborn.Examples
