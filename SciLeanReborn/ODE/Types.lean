module

public import SciLeanReborn.Basic
public import SciLeanReborn.LinearAlgebra.Types
public import SciLeanReborn.ODE.Internal.Impl.Tableau

/-!
# ODE: shared types

`Tableau`, `Method`, `Config`, `Status`, `Result` and `FinalResult` of the explicit solvers, and
`ImplicitTableau`, `ImplicitMethod`, `StageSolver`, `AlgebraicErrorMode`, `ImplicitConfig`,
`ImplicitStatus`, `ImplicitResult` and `ImplicitFinalResult` of the implicit ones
(`SciLeanReborn.ODE.Implicit`); imported by the `Impl` and `Spec` modules and re-exported by
`SciLeanReborn.ODE`.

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

/-- Explicit Runge–Kutta methods for `solve` and `solveFixed`; the family is explicit only.
Implicit methods (θ-method, SDIRK/ESDIRK, BDF) are `ImplicitMethod`, for the entry points of
`SciLeanReborn.ODE.Implicit` with a stage-solver oracle (`StageSolver`). -/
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
  /-- Dormand–Prince 5(4), first same as last; the default of `solve`. -/
  | dopri5
  /-- Tsitouras 5(4), first same as last. -/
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

/-- The Butcher tableau of a method; `custom` returns its tableau. The coefficients of the named
methods come with the implementation. `step` reads only the entries `aᵢⱼ` with `j < i`. -/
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

/-- Tolerances, step bounds and the step budget of `solve`. A step is accepted when the weighted
RMS error norm (`errorNorm` in the base file) is `≤ 1`; the step size controller has the fixed
safety factor `0.9` and changes `h` by a factor in `[0.2, 10]`. -/
structure Config (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Relative tolerance. -/
  rtol : R := 1e-3
  /-- Absolute tolerance. -/
  atol : R := 1e-6
  /-- Maximum number of steps, accepted plus rejected. -/
  maxSteps : ℕ := 100000
  /-- Initial step size; `0` selects it automatically from the
  scale of `x0` and `f t0 x0`. -/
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
  /-- Number of evaluations of `f` that the integration needs (see `solve`). -/
  evals : ℕ

/-- Whether the solver reached `t1`. -/
def Result.succeeded {R X : Type} (r : Result R X) : Bool := r.status = .success

/-- The result of a final-state solver: `Result` without the arrays, so memory is `O(state)`. -/
structure FinalResult (R X : Type) where
  /-- Final time. -/
  t : R
  /-- Final state. -/
  x : X
  /-- Why the solver stopped. -/
  status : Status
  /-- Number of accepted steps. -/
  steps : ℕ
  /-- Number of evaluations of `f` that the integration needs, as in `Result.evals`. -/
  evals : ℕ

/-- Whether the final-state solver reached `t1`. -/
def FinalResult.succeeded {R X : Type} (r : FinalResult R X) : Bool := r.status = .success

/-- A `Result` without its arrays. -/
def Result.final {R X : Type} (r : Result R X) : FinalResult R X :=
  { t := r.t, x := r.x, status := r.status, steps := r.steps, evals := r.evals }

/-! ## Implicit methods, for `M x' = f t x` with a constant linear mass operator `M` -/

/-- A diagonally implicit Runge–Kutta tableau with `s` stages, as data (like `Tableau`). With
`kᵢ = f (t + cᵢ h) (x + zᵢ)`, the stages in the mass-matrix Z-form are `M zᵢ = h ∑ⱼ≤ᵢ aᵢⱼ kⱼ`
(Hairer–Wanner IV.8; unchecked), solved for `i = 0, …, s - 1`: a nonlinear system with matrix
`M - h aᵢᵢ J` if `aᵢᵢ ≠ 0`; only the first stage may have `a₀₀ = 0` (explicit, `z₀ = 0`). The
diagonal is read from `a` (no `γ` field, which would duplicate it): SDIRK has `aᵢᵢ = γ`, ESDIRK
`a₀₀ = 0` and `aᵢᵢ = γ` after; for a general DIRK the solver refactors `W` whenever `aᵢᵢ` changes.
A **stiffly accurate** tableau (`bᵢ = aₛ₋₁,ᵢ`) has the step `x₁ = x + zₛ₋₁`, with no solve with
`M`; any other tableau needs an invertible `a`, and `x₁ = x + ∑ᵢ dᵢ zᵢ` with `dᵀ = bᵀ a⁻¹`. The
evaluation of the embedded estimate `h ∑ᵢ (bᵢ - b̂ᵢ) M⁻¹ kᵢ` is fixed in `solveImplicit`. -/
structure ImplicitTableau (R : Type) (s : ℕ) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Stage coefficients `aᵢⱼ`, lower triangular including the diagonal; the entries above the
  diagonal are not read. -/
  a : R^[s, s]
  /-- Weights of the propagated solution. -/
  b : R^[s]
  /-- Nodes: the stage times are `t + cᵢ h`. -/
  c : R^[s]
  /-- Weights `b̂` of the embedded solution, `none` when there is no embedded estimate (the
  adaptive solver then uses step doubling). -/
  bHat : Option (R^[s])

/-- Implicit methods for `solveImplicit` and `solveImplicitFixed`. "Stages" counts the nonlinear
systems per step. The family is open for variable-order BDF and Radau IIA (a later plan). -/
inductive ImplicitMethod (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- The θ-method `M (x₁ - x₀) = h (θ f t₁ x₁ + (1 - θ) f t₀ x₀)`, `θ ∈ (0, 1]`: one implicit
  stage (an ESDIRK with explicit first stage, stiffly accurate); order 1, 2 at `θ = ½`; A-stable
  for `θ ≥ ½`, `R(∞) = -(1 - θ)/θ`, L-stable only at `θ = 1`; error estimate by step doubling. -/
  | theta (θ : R)
  /-- Backward Euler, `theta 1`: order 1, one implicit stage, stiffly accurate, L-stable
  (`R(∞) = 0`); error estimate by step doubling. -/
  | backwardEuler
  /-- Crank–Nicolson, `theta ½`: order 2, one implicit stage, stiffly accurate, A-stable but not
  L-stable (`|R(∞)| = 1`; see `rannacherSteps`); error estimate by step doubling. -/
  | crankNicolson
  /-- SDIRK with `γ = 1 - 1/√2`, `a = [[γ, 0], [1 - γ, γ]]`, `c = (γ, 1)`: order 2, two implicit
  stages, stiffly accurate, L-stable; embedded order 1 (`b̂` chosen with the coefficients). -/
  | sdirk2
  /-- Kennedy–Carpenter ESDIRK3(2)4L[2]SA (NASA/TM–2016–219173; unchecked): order 3, four stages
  (an explicit first stage and three implicit ones with `γ ≈ 0.4358665215`), stage order 2,
  stiffly accurate, L-stable; embedded order 2. -/
  | esdirk32
  /-- Kennedy–Carpenter ESDIRK4(3)6L[2]SA (unchecked): order 4, six stages (explicit first, five
  implicit with `γ = 1/4`), stage order 2, stiffly accurate, L-stable; embedded order 3. -/
  | esdirk43
  /-- Variable-step BDF of order at most `maxOrder`: BDF1 for the first step, then the
  variable-coefficient BDF2 if `maxOrder ≥ 2`. Multistep, one implicit stage per step; stiff
  accuracy does not apply, but the new value solves the corrector equation, so algebraic
  equations hold at every step; L-stable (`R(∞) = 0`). Error estimate from the difference of
  the corrector and the extrapolation predictor; step ratios below `1 + √2` (`maxStepRatio`).
  Orders 1–2 for now: `0` acts as `1`, values above `2` as `2` (until BDF3–5 are added). -/
  | bdf (maxOrder : ℕ)
  /-- A user-supplied tableau with `s` stages and the given order; the embedded solution, if
  any, has order `order - 1`. Stiffness properties are the tableau's; it must be stiffly
  accurate or have an invertible `a`, and stiffly accurate for singular `M`. -/
  | customDIRK {s : ℕ} (tableau : ImplicitTableau R s) (order : ℕ)

/-- The **stage-solver oracle**: a linear solver for `W = M - hγ J` with `J ≈ ∂f/∂x (t, x)` frozen
at a point `(t, x)`, threading a state `σ` (Jacobian, factorization, preconditioner). `M` and the
Jacobian (or JVP) of `f` are part of the oracle (as matrices for a dense adapter, as operators for
a Krylov one); `M` must be the mass operator given to the solver. The preparation is split in two
so that work is reused (Hairer–Wanner IV.8): `jacobian` at most once per step, kept across steps
while Newton converges fast (`ImplicitConfig.jacobianRate`); `factor` once per step (per
distinct `aᵢᵢ` of a general DIRK) and when `h` changes, so a dense adapter does one LU per
`(hγ, t, x)`, reused across stages and Newton iterations; `solve` once per Newton iteration.

**Ownership.** The state is used linearly: `jacobian` and `factor` consume the state they get
(the solver keeps no other reference), so the oracle may update it in place; `init` is the state
before the first call. `x` and `r` are borrowed (copy `x` to keep it). `dst` is a solver-owned
buffer whose entries on entry are not read (the initial guess is `0`); `solve` writes `δ` into it
and returns it. `solve` only reads the state.

**Tolerance.** `solve st r tol dst` returns `δ` with `‖r - W δ‖₂ ≤ tol * ‖r‖₂`, a relative
residual in the Euclidean norm (a forcing term, as `rtol` of `gmres`); a direct solver may ignore
`tol`. The solver passes `tol ≤ ImplicitConfig.linearRtol`. (An absolute tolerance in the error
test's weighted RMS norm is the alternative, for the review.)

**Status** (`LinearAlgebra.Status`): `converged` when the bound holds; `maxIter` when an
iterative oracle stopped early (`δ` is still used; the Newton rate test catches poor
corrections); `breakdown` when `W` is singular (`factor`) or the solve failed: a Newton failure,
the step is retried with a smaller `h`. -/
structure StageSolver (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] (I : Type) {nI : ℕ}
    [IndexType I nI] (σ : Type) where
  /-- The state before the first `jacobian` call. -/
  init : σ
  /-- `jacobian st t x` evaluates (or records, for a matrix-free oracle) the Jacobian
  `∂f/∂x (t, x)` into the state. A factorization in `st` is invalid afterwards. -/
  jacobian : (st : σ) → (t : R) → (x : R^[I]) → σ
  /-- `factor st hγ` prepares the solves with `W = M - hγ J` for the last Jacobian (dense: assembly
  and LU; Krylov: the preconditioner); status `converged` or `breakdown`. -/
  factor : (st : σ) → (hγ : R) → σ × LinearAlgebra.Status
  /-- `solve st r tol dst` returns `δ ≈ W⁻¹ r`, written into `dst`, and its status, for the
  `W` of the last `factor`. -/
  solve : (st : σ) → (r : R^[I]) → (tol : R) → (dst : R^[I]) → R^[I] × LinearAlgebra.Status

/-- How the error test treats the components of `ImplicitConfig.algebraic`. -/
inductive AlgebraicErrorMode where
  /-- Like the differential components (for index 1 only). -/
  | full
  /-- Their weighted error is multiplied by `|h|` (`radau5`'s index-2 scaling; unit dependent). -/
  | scaleByStep
  /-- They are left out of the error norm (the recommended default: safe for index 1, where the
  algebraic components follow the differential ones, and for the Stokes-type index 2). -/
  | exclude
  deriving Repr, DecidableEq, Inhabited

/-- Tolerances, step bounds, Newton limits and DAE options of the implicit solvers. A step is
accepted when the weighted RMS error norm (`errorNorm`, scale `atol + rtol |xᵢ|`) is `≤ 1`. -/
structure ImplicitConfig (R : Type) {Rs : ℕ → Type} [RealModelOps R Rs] where
  /-- Relative tolerance. -/
  rtol : R := 1e-3
  /-- Absolute tolerance. -/
  atol : R := 1e-6
  /-- Maximum number of step attempts: accepted, rejected and failed in Newton. -/
  maxSteps : ℕ := 100000
  /-- Initial step size; `0` selects it automatically, as in `Config.initStep`. -/
  initStep : R := 0
  /-- Smallest step size the controller may ask for. -/
  minStep : R := 0
  /-- Largest step size; `0` means no limit. -/
  maxStep : R := 0
  /-- Maximum number of simplified Newton iterations per stage (Hairer–Wanner IV.8). -/
  kmax : ℕ := 7
  /-- The `κ` of the Newton stopping test `Θ/(1 - Θ) ‖Δₖ‖ ≤ κ`, in the error norm, with the rate
  `Θ = ‖Δₖ‖/‖Δₖ₋₁‖` (Hairer–Wanner IV.8 recommend `κ` between `10⁻²` and `10⁻¹`). -/
  kappa : R := 0.1
  /-- Largest relative tolerance passed to `StageSolver.solve` (see its tolerance protocol). -/
  linearRtol : R := 1e-3
  /-- Keep the Jacobian for the next step after an accepted step whose Newton rate was
  `Θ ≤ jacobianRate` (as `radau5`); a negative value evaluates it at every step. -/
  jacobianRate : R := 1e-3
  /-- When the proposed step ratio `h_new / h` lies in `[1, keepStep]`, keep `h`, so that the
  factorization can be reused (`radau5`'s `1.2`); `1` disables this. -/
  keepStep : R := 1.2
  /-- Largest step ratio `h_new / h`. BDF2 is zero stable only for ratios `< 1 + √2`
  (Grigorieff), so with `bdf` this must stay below `1 + √2`; the solver does not clip it. -/
  maxStepRatio : R := 2
  /-- Consecutive Newton (or oracle) failures on one step before `newtonFailed`; each failure
  divides `h` by `4`. -/
  maxNewtonFailures : ℕ := 10
  /-- Rannacher startup for `theta`, `backwardEuler` and `crankNicolson` (ignored by the other
  methods): the first `rannacherSteps` steps are each replaced by two backward Euler steps of
  half the size. -/
  rannacherSteps : ℕ := 0
  /-- The algebraic components of a singular `M` (default none), a predicate on flat indices since
  the config has no index type: `i : I` is algebraic iff `algebraic (toFin i).val`. Read by the
  error test (`algebraicError`) and by `consistentInit`. -/
  algebraic : ℕ → Bool := fun _ => false
  /-- How the error test treats the algebraic components; default `exclude`. -/
  algebraicError : AlgebraicErrorMode := .exclude

/-- Why an implicit solver stopped. -/
inductive ImplicitStatus where
  /-- Reached `t1`. -/
  | success
  /-- The attempt budget `maxSteps` ran out. -/
  | maxSteps
  /-- The error controller, or the `h / 4` after a Newton failure, asked for `|h| < minStep`. -/
  | stepTooSmall
  /-- `maxNewtonFailures` consecutive Newton failures on one step (divergence `Θ ≥ 1`, too slow
  convergence, `kmax` iterations), or one in `solveImplicitFixed` (which cannot reduce `h`)
  after its retry with a fresh Jacobian. -/
  | newtonFailed
  /-- As `newtonFailed`, but the last failure was the oracle's `breakdown`. -/
  | oracleFailed
  deriving Repr, DecidableEq, Inhabited

/-- The result of a final-state implicit solver: the final point, the status and the counts,
without arrays (memory `O(state)`). `X` is `R^[I]`. -/
structure ImplicitFinalResult (R X : Type) where
  /-- Final time. -/
  t : R
  /-- Final state. -/
  x : X
  /-- Why the solver stopped. -/
  status : ImplicitStatus
  /-- Number of accepted steps. -/
  steps : ℕ
  /-- Number of steps rejected by the error test. -/
  rejected : ℕ
  /-- Number of step attempts abandoned by a Newton or oracle failure. -/
  newtonFailures : ℕ
  /-- Number of simplified Newton iterations, over all stages and attempts. -/
  newtonIters : ℕ
  /-- Number of `StageSolver.jacobian` calls. -/
  jacobians : ℕ
  /-- Number of `StageSolver.factor` calls. -/
  factorizations : ℕ
  /-- Number of `StageSolver.solve` calls. -/
  solves : ℕ
  /-- Number of evaluations of `f` by the solver (those inside the oracle are not counted). -/
  evals : ℕ

/-- The result of an implicit solver: `ImplicitFinalResult` with the accepted points. -/
structure ImplicitResult (R X : Type) extends ImplicitFinalResult R X where
  /-- Accepted times, `t0` first; `ts.size = steps + 1`. -/
  ts : Array R
  /-- States at `ts`, `x0` first. -/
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

end SciLeanReborn.ODE
