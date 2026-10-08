module

public import SciLeanReborn.Basic
public import Mathlib.Data.Rat.Defs

/-!
# ODE: shared types

`Tableau`, `Method`, `Config`, `Status` and `Result`, imported by the `Impl` and `Spec` modules
and re-exported by `SciLeanReborn.ODE`.

The initial value problem `x' = f t x`, `x t0 = x0` is passed as plain arguments
`(f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])`: there is no problem record, and the
right-hand side is out of place (it returns the derivative).
-/

@[expose] public section

namespace SciLeanReborn.ODE

open NumLean

/-- Butcher tableau of an explicit `s`-stage Runge–Kutta method, with exact rational coefficients.
The stages are `kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ aᵢⱼ • kⱼ)`, the step is `x + h • ∑ᵢ bᵢ • kᵢ` and the
error estimate is `h • ∑ᵢ (bᵢ - b̂ᵢ) • kᵢ`. -/
structure Tableau (s : ℕ) where
  /-- Stage coefficients; strictly lower triangular (`aᵢⱼ = 0` for `j ≥ i`). -/
  a : Fin s → Fin s → ℚ
  /-- Weights of the propagated solution. -/
  b : Fin s → ℚ
  /-- Nodes: the stage times are `t + cᵢ h`. -/
  c : Fin s → ℚ
  /-- Weights `b̂` of the embedded solution, `none` when there is no embedded estimate. -/
  bHat : Option (Fin s → ℚ)

/-- Explicit Runge–Kutta methods for `solve` and `solveFixed`. Implicit methods (backward Euler,
SDIRK, Radau) are an open question for the review, not constructors: they need a Jacobian oracle
and the LU factorization of `LinearAlgebra/Impl`. -/
inductive Method where
  /-- Classical 4th order Runge–Kutta, no embedded pair; `solve` estimates its error by step
  doubling: `16/15` of the difference between two steps of `h/2` and one of `h`, the estimated
  error of the accepted full step. -/
  | rk4
  /-- Dormand–Prince 5(4), first same as last (SciPy `RK45`); the default. -/
  | dopri5
  /-- Tsitouras 5(4) (Julia's recommended default). -/
  | tsit5
  deriving Repr, DecidableEq, Inhabited

/-- Number of stages of a method. -/
def Method.stages : Method → ℕ
  | .rk4 => 4
  | .dopri5 => 7
  | .tsit5 => 7

/-- Order of the propagated solution of a method. -/
def Method.order : Method → ℕ
  | .rk4 => 4
  | .dopri5 => 5
  | .tsit5 => 5

/-- The Butcher tableau of a method (Kutta 1901; Dormand–Prince 1980; Tsitouras 2011). The
coefficients come with the implementation. -/
def Method.tableau : (m : Method) → Tableau m.stages := sorry

/-- Tolerances, step bounds and the step budget of `solve`. A step is accepted when the weighted
RMS error norm (`errorNorm` in the base file) is `≤ 1`; the step size controller has the fixed
safety factor `0.9` and changes `h` by a factor in `[0.2, 10]`. -/
structure Config (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Relative tolerance (SciPy and MATLAB default). -/
  rtol : R := 1e-3
  /-- Absolute tolerance (SciPy and MATLAB default). -/
  atol : R := 1e-6
  /-- Maximum number of steps, accepted plus rejected. -/
  maxSteps : ℕ := 100000
  /-- Initial step size; `0` selects it automatically (Hairer–Nørsett–Wanner II.4). -/
  initStep : R := 0
  /-- Smallest step size the controller may ask for. -/
  minStep : R := 0
  /-- Largest step size; `0` means no limit. -/
  maxStep : R := 0

/-- Why a solver stopped. -/
inductive Status where
  /-- Reached `t1`. -/
  | success
  /-- `solveUntil` stopped at a located root of the event function `g`. -/
  | event
  /-- The step budget `maxSteps` ran out. -/
  | maxSteps
  /-- The controller asked for `|h| < minStep`; that step is not accepted. -/
  | stepTooSmall
  deriving Repr, DecidableEq, Inhabited

/-- The result of an ODE solver. `X` is `R^[I]`. -/
structure Result (R X : Type) where
  /-- Final time. -/
  t : R
  /-- Final state. -/
  x : X
  /-- Accepted times, `t0` first. -/
  ts : Array R
  /-- States at `ts`, `x0` first. -/
  xs : Array X
  /-- `f` at the accepted points; used by the cubic Hermite dense output. -/
  dxs : Array X
  /-- Why the solver stopped. -/
  status : Status
  /-- Number of accepted steps; `ts.size = steps + 1`. -/
  steps : ℕ
  /-- Number of evaluations of `f`. -/
  evals : ℕ

/-- Whether the solver reached `t1`. -/
def Result.succeeded {R X : Type} (r : Result R X) : Bool := r.status = .success

end SciLeanReborn.ODE
