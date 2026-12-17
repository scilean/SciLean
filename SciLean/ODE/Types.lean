/-
Copyright (c) 2026 SciLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.ODE.Internal.Impl.Tableau

/-!
# ODE: options and results

The options of the solvers (`Method`, `Tableau`, `Config`) and what they return (`Result`,
`FinalResult`, `Status`). -/

@[expose] public section

namespace SciLean.ODE

open NumLean

/-- The Butcher tableau of an explicit Runge–Kutta method with `s` stages. Build one to run your
own method with `Method.custom`.

A step of size $h$ from time $t$ and state $x$ computes the stages
$k_i = f(t + c_i h, x + h ∑_{j<i} a_{ij} k_j)$ and returns $x + h ∑_i b_i k_i$.
Forward Euler, for example, is `⟨⊞[[0.0]], ⊞[1.0], ⊞[0.0], none⟩ : ODE.Tableau Float 1`. -/
structure Tableau (R : Type) (s : ℕ) {Rs : Type} [RealModelOps R Rs] where
  /-- The coefficients $a_{ij}$. Only the entries below the diagonal are read, so the method is
  explicit whatever the others hold. -/
  a : R^[s, s]
  /-- The weights $b_i$ of the solution. -/
  b : R^[s]
  /-- The nodes: stage $i$ is evaluated at time $t + c_i h$. -/
  c : R^[s]
  /-- The weights $b̂_i$ of the embedded solution; the error estimate is then
  $h ∑_i (b_i - b̂_i) k_i$. With `none`, the adaptive solvers estimate the error by step doubling,
  which costs about three times as many calls per attempt. -/
  bHat : Option (R^[s])

/-- The explicit Runge–Kutta methods of `SciLean.ODE.solve` and `SciLean.ODE.solveFixed`. A
method with an embedded solution (`heunEuler`, `dopri5`, `tsit5`) gets its error estimate from
its own stages. For the others, adaptive solvers use step doubling, which makes $3s - 2$ calls
per attempt for $s$ stages, plus one for each new point. -/
inductive Method (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Forward Euler: order 1, one stage. -/
  | euler
  /-- The explicit midpoint method: order 2, two stages. -/
  | midpoint
  /-- Heun's method (explicit trapezoid): order 2, two stages. -/
  | heun
  /-- Ralston's method, which has the smallest error bound among the two-stage methods of order
  2. -/
  | ralston
  /-- Heun–Euler 2(1): Heun's method with Euler's as the embedded solution. The cheapest method
  with one. -/
  | heunEuler
  /-- The classical Runge–Kutta method: order 4, four stages. The default of
  `SciLean.ODE.solveFixed`. -/
  | rk4
  /-- Dormand–Prince 5(4), the method of SciPy's `RK45`: order 5, seven stages, embedded solution
  of order 4. The last stage of a step is the first of the next, so a step costs six calls. The
  default of `SciLean.ODE.solve`. -/
  | dopri5
  /-- Tsitouras 5(4): order 5, seven stages, embedded solution of order 4. The last stage of a
  step is the first of the next, so a step costs six calls. -/
  | tsit5
  /-- Your own tableau.

  * `tableau`: the coefficients.
  * `order`: the order of the solution. The adaptive solvers need it for their step control and
    step doubling, and it must be at least `1`: with `0` they make no progress and end with
    `Status.maxSteps`. With `Tableau.bHat`, the embedded solution must have order `order - 1`.

  The last stage is not reused in the next step, even if the tableau would allow it. -/
  | custom {s : ℕ} (tableau : Tableau R s) (order : ℕ)

section Method

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-- The number of stages: the calls of the right-hand side per step of `SciLean.ODE.solveFixed`. -/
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

/-- The order $p$ of the solution: on a smooth problem, the global error scales like $h^p$. -/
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

/-- The Butcher tableau of a method; for `custom`, the tableau you gave. -/
def Method.tableau : (m : Method R) → Tableau R m.stages
  | .euler => ⟨Impl.ODE.eulerA, Impl.ODE.eulerB, Impl.ODE.eulerC, none⟩
  | .midpoint => ⟨Impl.ODE.midpointA, Impl.ODE.midpointB, Impl.ODE.midpointC, none⟩
  | .heun => ⟨Impl.ODE.heunA, Impl.ODE.heunB, Impl.ODE.heunC, none⟩
  | .ralston => ⟨Impl.ODE.ralstonA, Impl.ODE.ralstonB, Impl.ODE.ralstonC, none⟩
  | .heunEuler =>
    ⟨Impl.ODE.heunA, Impl.ODE.heunB, Impl.ODE.heunC, some Impl.ODE.heunEulerBHat⟩
  | .rk4 => ⟨Impl.ODE.rk4A, Impl.ODE.rk4B, Impl.ODE.rk4C, none⟩
  | .dopri5 => ⟨Impl.ODE.dopri5A, Impl.ODE.dopri5B, Impl.ODE.dopri5C, some Impl.ODE.dopri5BHat⟩
  | .tsit5 => ⟨Impl.ODE.tsit5A, Impl.ODE.tsit5B, Impl.ODE.tsit5C, some Impl.ODE.tsit5BHat⟩
  | .custom tab _ => tab

end Method

/-- The tolerances, step bounds and step limit of `SciLean.ODE.solve` and the other adaptive
solvers. A step is accepted when its error, scaled by the tolerances (see
`SciLean.ODE.errorNorm`), is at most `1`. The tolerances bound the error of each step, not the
global error.

With `SciLean.ODE.ErrorNorm.wrms`, the default norm, the error allowed in component $i$ is
$atol + rtol · max(|x_i|, |x'_i|)$, for the states $x$, $x'$ before and after the step. If this is
ever `0`, no step passes, so keep `Config.atol` positive when a component can be zero. -/
structure Config (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Relative tolerance: the error allowed per step, as a fraction of the size of the state. -/
  rtol : R := 1e-3
  /-- Absolute tolerance: the error allowed per step when the state is near zero. -/
  atol : R := 1e-6
  /-- The most attempts, accepted plus rejected, before stopping with `Status.maxSteps`. -/
  maxSteps : ℕ := 100000
  /-- The size of the first step to try; its sign is ignored. `0` chooses it from the scale of
  `x0` and of the derivative there, which costs two calls of the right-hand side. -/
  initStep : R := 0
  /-- Stop with `Status.stepTooSmall` when the controller asks for a smaller step. It is tested
  before the last step is shortened to end at `t1`. The default `0` turns the test off. -/
  minStep : R := 0
  /-- The largest step size, also for the first step; `0` means no limit. -/
  maxStep : R := 0

/-- Why a solver stopped. -/
inductive Status where
  /-- It reached `t1`, which includes `t0 = t1`. Fixed-step solvers report this whatever the
  accuracy, and also for a final state that is only infinite, not `NaN`. -/
  | success
  /-- `SciLean.ODE.solveUntil` found a sign change of the event function and stopped there. -/
  | event
  /-- `Config.maxSteps` attempts were used. A fixed-step solver also reports this for no steps with
  `t0 ≠ t1`. -/
  | maxSteps
  /-- A step below `Config.minStep` or of `0` was asked for, usually as the solution blows
  up or the problem is stiff. -/
  | stepTooSmall
  /-- A `NaN` final state (fixed steps), a `NaN` step size or time, or a bad event function. -/
  | nonFinite
  deriving Repr, DecidableEq, Inhabited

/-- What a solver with stored points returns, for a state of type `X`. Check `Result.status`
before using the rest. After a failure, the last stored point is the last accepted one. -/
structure Result (R X : Type) where
  /-- The time reached: `t1`, the event time, or the last accepted time. -/
  t : R
  /-- The state at `Result.t`. -/
  x : X
  /-- The accepted times, `t0` first and `Result.t` last. It has `Result.steps + 1` entries. -/
  ts : Array R
  /-- The states at `Result.ts`, `x0` first. -/
  xs : Array X
  /-- The derivatives at `Result.ts`, which `SciLean.ODE.Result.eval` uses to interpolate. -/
  dxs : Array X
  /-- Why the solver stopped. -/
  status : Status
  /-- The number of accepted steps. Rejected steps are not included. -/
  steps : ℕ
  /-- The calls of the right-hand side the integration needed, with rejected steps and the
  automatic initial step, but not the calls made only to fill `Result.dxs`. -/
  evals : ℕ

/-- Whether `Result.status` is `Status.success`. A stop at an event gives `false`. -/
def Result.succeeded {R X : Type} (r : Result R X) : Bool := r.status = .success

/-- What a final-state solver returns: `Result` without the arrays, so memory does not grow with
the number of steps. Check `FinalResult.status` before using the rest. -/
structure FinalResult (R X : Type) where
  /-- The time reached, as `Result.t`. -/
  t : R
  /-- The state at `FinalResult.t`. -/
  x : X
  /-- Why the solver stopped. -/
  status : Status
  /-- The number of accepted steps. -/
  steps : ℕ
  /-- The calls of the right-hand side the integration needed, as `Result.evals`. -/
  evals : ℕ

/-- Whether `FinalResult.status` is `Status.success`. A stop at an event gives `false`. -/
def FinalResult.succeeded {R X : Type} (r : FinalResult R X) : Bool := r.status = .success

/-- A `Result` without its arrays. -/
def Result.final {R X : Type} (r : Result R X) : FinalResult R X :=
  { t := r.t, x := r.x, status := r.status, steps := r.steps, evals := r.evals }

end SciLean.ODE
