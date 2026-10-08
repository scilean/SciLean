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

/-- Butcher tableau of an `s`-stage Runge–Kutta method, as data in the scalar type `R` (like
`Quad.Rule`): built once per method from literals, so that `step` does no conversion. The stages
are `kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ)`, the step is `x + h • ∑ᵢ bᵢ • kᵢ` and the error
estimate is `h • ∑ᵢ (bᵢ - b̂ᵢ) • kᵢ`. Only the entries `aᵢⱼ` with `j < i` are used, so the method is
explicit whatever the other entries are. Users may build their own tableau (`Method.custom`). The
exact rational coefficients appear only in a Theory statement of the order conditions. -/
structure Tableau (R : Type) (s : ℕ) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Stage coefficients `aᵢⱼ`; only `j < i` is read. -/
  a : R^[s, s]
  /-- Weights of the propagated solution. -/
  b : R^[s]
  /-- Nodes: the stage times are `t + cᵢ h`. -/
  c : R^[s]
  /-- Weights `b̂` of the embedded solution, `none` when there is no embedded estimate. -/
  bHat : Option (R^[s])

/-- Explicit Runge–Kutta methods for `solve` and `solveFixed`. Implicit methods (backward Euler,
SDIRK, Radau) are not constructors: they need a Jacobian oracle and the LU factorization of
`LinearAlgebra/Impl`, so they get a separate entry point later. -/
inductive Method (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Explicit (forward) Euler, order 1, one stage; no embedded pair. -/
  | euler
  /-- Explicit midpoint method, order 2, two stages; no embedded pair. -/
  | midpoint
  /-- Heun's method (explicit trapezoid), order 2, two stages; no embedded pair. -/
  | heun
  /-- Ralston's method (minimal error bound among 2nd order methods), order 2; no embedded
  pair. -/
  | ralston
  /-- Heun–Euler 2(1): propagates Heun's method, the embedded solution is Euler's; the embedded
  pair of the lowest order. -/
  | heunEuler
  /-- Classical 4th order Runge–Kutta, no embedded pair. -/
  | rk4
  /-- Dormand–Prince 5(4), first same as last (SciPy `RK45`); the default of `solve`. -/
  | dopri5
  /-- Tsitouras 5(4) (Julia's recommended default). -/
  | tsit5
  /-- A user-supplied tableau with `s` stages and the given order of the propagated solution; if
  `bHat` is present, the embedded solution has order `order - 1`. -/
  | custom {s : ℕ} (tableau : Tableau R s) (order : ℕ)

section Method

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

/-- Number of stages of a method. -/
def Method.stages : Method R → ℕ
  | .euler => 1
  | .midpoint => 2
  | .heun => 2
  | .ralston => 2
  | .heunEuler => 2
  | .rk4 => 4
  | .dopri5 => 7
  | .tsit5 => 7
  | .custom (s := s) _ _ => s

/-- Order of the propagated solution of a method. -/
def Method.order : Method R → ℕ
  | .euler => 1
  | .midpoint => 2
  | .heun => 2
  | .ralston => 2
  | .heunEuler => 2
  | .rk4 => 4
  | .dopri5 => 5
  | .tsit5 => 5
  | .custom _ p => p

/-- The Butcher tableau of a method (Euler; Runge 1895; Heun 1900; Kutta 1901; Ralston 1962;
Dormand–Prince 1980; Tsitouras 2011); `custom` returns its tableau. The coefficients of the named
methods come with the implementation. `step` reads only the entries `aᵢⱼ` with `j < i`. -/
def Method.tableau : (m : Method R) → Tableau R m.stages := sorry

end Method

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
