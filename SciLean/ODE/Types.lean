module

public import SciLean.Basic
public import SciLean.LinearAlgebra.Types
public import SciLean.ODE.Internal.Impl.Tableau

/-!
# ODE: options and results

The options of the solvers (`Method`, `Tableau`, `Config`) and what they return (`Result`,
`FinalResult`, `Status`). The second half has the same for the implicit solvers of
`SciLean.ODE.Implicit`, which are not implemented yet: `ImplicitMethod`, `ImplicitTableau`,
`StageSolver`, `ImplicitConfig`, `ImplicitStatus`, `ImplicitResult`, `ImplicitFinalResult`. -/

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
  accuracy, as long as the final state is finite. -/
  | success
  /-- `SciLean.ODE.solveUntil` found a sign change of the event function and stopped there. -/
  | event
  /-- `Config.maxSteps` attempts were used, as when the right-hand side stays `NaN` with no
  `Config.minStep` set. A fixed-step solver also reports this for no steps with `t0 ≠ t1`. -/
  | maxSteps
  /-- The controller asked for a step below `Config.minStep`, usually because the solution blows
  up or the problem is stiff. -/
  | stepTooSmall
  /-- Not finite: the final state of a fixed-step solver, or the step size of an adaptive one. -/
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

/-!
## Implicit methods

For $M x' = f(t, x)$ with a constant, linear, invertible mass operator $M$. The solvers that use
these types are not implemented yet. -/

/-- A diagonally implicit Runge–Kutta tableau with `s` stages, for `ImplicitMethod.customDIRK`.
With $g_i = h f(t + c_i h, x + z_i)$, each stage solves $M z_i = ∑_{j≤i} a_{ij} g_j$ (Hairer–Wanner
IV.8; not yet checked against the book). Only the first stage may have $a_{00} = 0$, which
makes it explicit.

A tableau is **stiffly accurate** when its weights are the last row of its coefficients; the step
then needs no solve with $M$. Otherwise the coefficients should be invertible. -/
structure ImplicitTableau (R : Type) (s : ℕ) {Rs : Type} [RealModelOps R Rs] where
  /-- The coefficients $a_{ij}$, lower triangular with the diagonal. Entries above are not read. -/
  a : R^[s, s]
  /-- The weights of the solution. -/
  b : R^[s]
  /-- The nodes: stage $i$ is evaluated at time $t + c_i h$. -/
  c : R^[s]
  /-- The weights of the embedded solution, or `none` for step doubling. -/
  bHat : Option (R^[s])

/-- The implicit methods of `SciLean.ODE.solveImplicit` and `SciLean.ODE.solveImplicitFixed`,
which are not implemented yet. **A-stable** means it never amplifies a decaying mode, whatever
the step; **L-stable** means it also damps very stiff modes to nothing, and is preferred for
stiff problems. One-step methods without embedded weights will estimate the error by step
doubling. -/
inductive ImplicitMethod (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- The θ-method, $M (x_1 - x_0) = h (θ f(t_1, x_1) + (1 - θ) f(t_0, x_0))$ with θ in $(0, 1]$.
  One implicit stage, stiffly accurate. A-stable for $θ ≥ ½$; L-stable only at $θ = 1$. It is
  second order at $θ = ½$, but `SciLean.ODE.ImplicitMethod.order` reports `1` for every θ, so use
  `crankNicolson` there. -/
  | theta (θ : R)
  /-- Backward Euler ($θ = 1$): order 1, one implicit stage, stiffly accurate, L-stable. -/
  | backwardEuler
  /-- Crank–Nicolson ($θ = ½$): order 2, one implicit stage, stiffly accurate. A-stable but not
  L-stable: stiff modes oscillate without decaying, which `ImplicitConfig.rannacherSteps` is
  meant to damp. -/
  | crankNicolson
  /-- A two-stage SDIRK method with $γ = 1 - 1/√2$ (Alexander 1977; not yet checked against the
  paper): order 2, stiffly accurate, L-stable. Its embedded solution has order 1. -/
  | sdirk2
  /-- Kennedy–Carpenter ESDIRK3(2)4L[2]SA (NASA/TM–2016–219173; not yet checked against the
  paper): order 3, three implicit stages after an explicit one, stage order 2, stiffly accurate,
  L-stable, embedded order 2. Not implemented yet: the coefficients are missing. -/
  | esdirk32
  /-- Kennedy–Carpenter ESDIRK4(3)6L[2]SA (not yet checked against the paper): order 4, five
  implicit stages after an explicit one, stage order 2, stiffly accurate, L-stable, embedded
  order 3. Not implemented yet: the coefficients are missing. -/
  | esdirk43
  /-- Variable-step BDF: one implicit stage per step, reusing earlier states, and L-stable. BDF1
  for the first step, then variable-coefficient BDF2 if `maxOrder ≥ 2`. Only orders 1 and 2
  exist: `0` acts as `1` and values above `2` as `2`. Step ratios must stay below $1 + √2$; see
  `ImplicitConfig.maxStepRatio`. -/
  | bdf (maxOrder : ℕ)
  /-- Your own tableau, with the given order of the solution. With `ImplicitTableau.bHat`, the
  embedded solution must have order `order - 1`. -/
  | customDIRK {s : ℕ} (tableau : ImplicitTableau R s) (order : ℕ)

/-- The linear solver behind the implicit solvers, for systems with $W = M - hγ J$: $M$ is the
mass operator and $J$ the Jacobian of the right-hand side at a frozen time and state. It threads
its own state `σ` (Jacobian, factorization, preconditioner). The mass operator and Jacobian live
here, so the solvers have no mass argument. `SciLean.ODE.StageSolver.dense` and
`SciLean.ODE.StageSolver.krylov` will build one. Neither they nor the solvers that use this are
implemented yet.

**Ownership.** `jacobian` and `factor` consume the state they get, so may update it in place;
`StageSolver.solve` and `applyMass` only read it. State vectors passed in are borrowed. `dst` is
a buffer the solver owns, whose entries on entry must not be read.

**Status** (`SciLean.LinearAlgebra.Status`). `converged`: the tolerance holds. `maxIter`: an
iterative solver stopped early; $δ$ is still used. `breakdown`: $W$ is singular or the solve
failed, which counts as a Newton failure, so the step is retried with a smaller size. -/
structure StageSolver (R : Type) {Rs : Type} [RealModelOps R Rs] (X : Type) (σ : Type) where
  /-- The state before the first call of `jacobian`. -/
  init : σ
  /-- `applyMass v dst` writes $M v$ into `dst` and returns it. $M$ must be linear and
  invertible. It is the only way a solver applies $M$. -/
  applyMass : (v : X) → (dst : X) → X
  /-- Evaluates the Jacobian at the given time and state, or records them for a matrix-free
  solver, which invalidates any factorization in the state. Called at most once per step. -/
  jacobian : (st : σ) → (t : R) → (x : X) → σ
  /-- `factor st hγ` prepares solves with $W = M - hγ J$ for the last Jacobian. The status is
  `converged` or `breakdown`. Called when the Jacobian, step size or diagonal entry changes. -/
  factor : (st : σ) → (hγ : R) → σ × LinearAlgebra.Status
  /-- `solve st r tol dst` returns $δ ≈ W^{-1} r$, written into `dst`, with its status, for the $W$
  of the last `factor`, once per Newton iteration. It must reach $‖r - W δ‖ ≤ tol ‖r‖$, in the
  norm of the state; a direct solver may ignore `tol`. -/
  solve : (st : σ) → (r : X) → (tol : R) → (dst : X) → X × LinearAlgebra.Status

/-- The tolerances, step bounds, Newton limits and options of the implicit solvers, which are not
implemented yet. A step will be accepted when its error in `SciLean.ODE.ErrorNorm` is at most
`1`. -/
structure ImplicitConfig (R : Type) {Rs : Type} [RealModelOps R Rs] where
  /-- Relative tolerance, as `Config.rtol`. -/
  rtol : R := 1e-3
  /-- Absolute tolerance, as `Config.atol`. -/
  atol : R := 1e-6
  /-- The most attempts (accepted, rejected or failed in Newton) before
  `ImplicitStatus.maxSteps`. -/
  maxSteps : ℕ := 100000
  /-- The size of the first step; `0` chooses it automatically, as `Config.initStep`. -/
  initStep : R := 0
  /-- Stop with `ImplicitStatus.stepTooSmall` when the controller asks for a smaller step. -/
  minStep : R := 0
  /-- The largest step size; `0` means no limit. -/
  maxStep : R := 0
  /-- The most simplified Newton iterations per stage. -/
  kmax : ℕ := 7
  /-- The $κ$ of the Newton stopping test $Θ/(1 - Θ) ‖Δ_k‖ ≤ κ$, with the rate
  $Θ = ‖Δ_k‖/‖Δ_{k-1}‖$. -/
  kappa : R := 0.1
  /-- The largest relative tolerance passed to `StageSolver.solve`. -/
  linearRtol : R := 1e-3
  /-- Keep the Jacobian after an accepted step with Newton rate at most this; negative: never. -/
  jacobianRate : R := 1e-3
  /-- Keep the step size when the proposed ratio of new to old lies in `[1, keepStep]`, so that
  the factorization can be reused. `1` disables this. -/
  keepStep : R := 1.2
  /-- The largest ratio of new to old step. With `bdf` it must stay below $1 + √2$, the limit of
  zero stability of BDF2 (Grigorieff); the solver will not clip it. -/
  maxStepRatio : R := 2
  /-- The consecutive Newton failures allowed on one step before `ImplicitStatus.newtonFailed`.
  Each divides the step size by `4`. -/
  maxNewtonFailures : ℕ := 10
  /-- Rannacher startup for `theta`, `backwardEuler` and `crankNicolson`; others ignore it. The
  first `rannacherSteps` steps are each replaced by two backward Euler steps of half the size. -/
  rannacherSteps : ℕ := 0

/-- Why an implicit solver stopped. -/
inductive ImplicitStatus where
  /-- It reached `t1`. -/
  | success
  /-- `ImplicitConfig.maxSteps` attempts were used. -/
  | maxSteps
  /-- The error control, or the division of the step size after a Newton failure, asked for a
  step below `ImplicitConfig.minStep`. -/
  | stepTooSmall
  /-- Newton failed `ImplicitConfig.maxNewtonFailures` times in a row on one step. For
  `SciLean.ODE.solveImplicitFixed`, which cannot reduce the step, one failure is enough, after a
  retry with a fresh Jacobian. -/
  | newtonFailed
  /-- As `newtonFailed`, but the last failure was a `breakdown` of the `StageSolver`. -/
  | oracleFailed
  deriving Repr, DecidableEq, Inhabited

/-- What a final-state implicit solver returns: the final point, the status and the counts,
without arrays, so memory does not grow with the number of steps. -/
structure ImplicitFinalResult (R X : Type) where
  /-- The time reached. -/
  t : R
  /-- The state at `ImplicitFinalResult.t`. -/
  x : X
  /-- Why the solver stopped. -/
  status : ImplicitStatus
  /-- The number of accepted steps. -/
  steps : ℕ
  /-- The number of steps rejected by the error test. -/
  rejected : ℕ
  /-- The number of attempts abandoned because Newton or the stage solver failed. -/
  newtonFailures : ℕ
  /-- The number of simplified Newton iterations, over all stages and attempts. -/
  newtonIters : ℕ
  /-- The number of calls of `StageSolver.jacobian`. -/
  jacobians : ℕ
  /-- The number of calls of `StageSolver.factor`. -/
  factorizations : ℕ
  /-- The number of calls of `StageSolver.solve`. -/
  solves : ℕ
  /-- The calls of the right-hand side by the solver, not those inside the `StageSolver`. -/
  evals : ℕ

/-- What an implicit solver with stored points returns: `ImplicitFinalResult` with the accepted
points. -/
structure ImplicitResult (R X : Type) extends ImplicitFinalResult R X where
  /-- The accepted times, `t0` first. It has `ImplicitFinalResult.steps + 1` entries. -/
  ts : Array R
  /-- The states at `ImplicitResult.ts`, `x0` first. -/
  xs : Array X

/-- Whether the final-state implicit solver reached `t1`. -/
def ImplicitFinalResult.succeeded {R X : Type} (r : ImplicitFinalResult R X) : Bool :=
  r.status = .success

/-- Whether the implicit solver reached `t1`. -/
def ImplicitResult.succeeded {R X : Type} (r : ImplicitResult R X) : Bool :=
  r.status = .success

/-- An `ImplicitResult` without its arrays. -/
def ImplicitResult.final {R X : Type} (r : ImplicitResult R X) : ImplicitFinalResult R X :=
  r.toImplicitFinalResult

end SciLean.ODE
