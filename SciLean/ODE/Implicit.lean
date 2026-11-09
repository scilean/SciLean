module

public import SciLean.Basic
public import SciLean.ODE.Types
public import SciLean.ODE.Internal.Impl.ImplicitTableau
public import SciLean.ODE.ErrorNorm

/-!
# ODE: implicit methods

Implicit solvers for stiff problems, where explicit methods need very small steps. They solve
$M x' = f(t, x)$, $x(t_0) = x_0$ with a constant, linear, invertible mass operator $M$: the
identity, an SPD finite-element mass matrix or a lumped diagonal one. A singular $M$
(differential-algebraic equations) is not covered.

**Not implemented yet.** No solver here can run yet, nor can the stage solvers
`SciLean.ODE.StageSolver.dense` and `SciLean.ODE.StageSolver.krylov`. For now, use the explicit
solvers of `SciLean.ODE.Basic`. What already works is the data of the methods:
`ImplicitMethod.order`, `ImplicitMethod.stages`, `ImplicitMethod.hasEmbedded`,
`ImplicitMethod.usesRannacher` and `ImplicitMethod.isBDF`. `ImplicitMethod.tableau?` can be used
in statements, but cannot be evaluated yet for any method, because the coefficients of `esdirk32`
and `esdirk43` are missing.

| Function | What it will do |
|---|---|
| `solveImplicit` | Adaptive steps, storing the accepted points |
| `solveImplicitFixed` | Equal steps, storing the nodes |
| `solveImplicitFinal`, `solveImplicitFixedFinal` | The same, keeping only the final state |
| `solveImplicitFinalInPlace`, `solveImplicitFixedFinalInPlace` | The same, with a right-hand side that writes into a buffer |
| `stepImplicit`, `stepBDF2` | One step |

Every solver takes a stage solver `oracle` (`SciLean.ODE.StageSolver`), which holds the linear
solver, the Jacobian and $M$. So the solvers have no mass argument, and a problem without a mass
operator needs no mention of one. The methods are in `SciLean.ODE.ImplicitMethod`, the options in
`SciLean.ODE.ImplicitConfig`.
-/

@[expose] public section

namespace SciLean.ODE

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

/-! ## Method data -/

section Method

/-- The order of the solution. `theta` reports `1` for every θ, including $θ = ½$;
`crankNicolson` is the order-2 θ-method. `bdf k` reports the order of its highest formula,
`min (max k 1) 2`. `customDIRK` reports the order you gave. -/
def ImplicitMethod.order : ImplicitMethod R → ℕ
  | .theta _ => 1
  | .backwardEuler => 1
  | .crankNicolson => 2
  | .sdirk2 => 2
  | .esdirk32 => 3
  | .esdirk43 => 4
  | .bdf k => min (max k 1) 2
  | .customDIRK _ p => p

/-- The number of tableau stages, including an explicit first stage, so `theta` and
`crankNicolson` have `2`, of which one is implicit. `bdf` has `1`, as it solves one nonlinear
system per step. -/
def ImplicitMethod.stages : ImplicitMethod R → ℕ
  | .theta _ => 2
  | .backwardEuler => 1
  | .crankNicolson => 2
  | .sdirk2 => 2
  | .esdirk32 => 4
  | .esdirk43 => 6
  | .bdf _ => 1
  | .customDIRK (s := s) _ _ => s

/-- The tableau of a one-step method, and `none` for `bdf`, which is multistep. The θ family is
$c = (0, 1)$, $a = [[0, 0], [1 - θ, θ]]$, $b = (1 - θ, θ)$, and backward Euler is the single
stage $a = [[1]]$, $b = c = (1)$; neither has embedded weights. `sdirk2` is $c = (γ, 1)$,
$a = [[γ, 0], [1 - γ, γ]]$, $b = (1 - γ, γ)$ with $γ = 1 - 1/√2$. Its embedded weights
$b̂ = (1, 0)$ were chosen here, not taken from a reference.

Not implemented yet for `esdirk32` and `esdirk43`: their coefficients are missing. Because of
that, it cannot be evaluated yet for any method. -/
def ImplicitMethod.tableau? : (m : ImplicitMethod R) → Option (ImplicitTableau R m.stages)
  | .theta θ => some ⟨Impl.ODE.thetaA θ, Impl.ODE.thetaB θ, Impl.ODE.thetaC, none⟩
  | .backwardEuler =>
    some ⟨Impl.ODE.backwardEulerA, Impl.ODE.backwardEulerB, Impl.ODE.backwardEulerC, none⟩
  | .crankNicolson =>
    some ⟨Impl.ODE.thetaA (1 / 2), Impl.ODE.thetaB (1 / 2), Impl.ODE.thetaC, none⟩
  | .sdirk2 =>
    some ⟨Impl.ODE.sdirk2A, Impl.ODE.sdirk2B, Impl.ODE.sdirk2C, some Impl.ODE.sdirk2BHat⟩
  | .esdirk32 =>
    some ⟨Impl.ODE.esdirk32A, Impl.ODE.esdirk32B, Impl.ODE.esdirk32C, some Impl.ODE.esdirk32BHat⟩
  | .esdirk43 =>
    some ⟨Impl.ODE.esdirk43A, Impl.ODE.esdirk43B, Impl.ODE.esdirk43C, some Impl.ODE.esdirk43BHat⟩
  | .bdf _ => none
  | .customDIRK tab _ => some tab

/-- Whether the adaptive solver will estimate the error from embedded weights: `sdirk2`,
`esdirk32`, `esdirk43`, or a `customDIRK` with `bHat`. Otherwise one-step methods use step
doubling, and `bdf` the difference between corrector and predictor. -/
def ImplicitMethod.hasEmbedded : ImplicitMethod R → Bool
  | .sdirk2 | .esdirk32 | .esdirk43 => true
  | .customDIRK tab _ => tab.bHat.isSome
  | _ => false

/-- Whether `SciLean.ODE.ImplicitConfig.rannacherSteps` applies: `theta`, `backwardEuler`,
`crankNicolson`. -/
def ImplicitMethod.usesRannacher : ImplicitMethod R → Bool
  | .theta _ | .backwardEuler | .crankNicolson => true
  | _ => false

/-- Whether the method is the multistep `bdf`. -/
def ImplicitMethod.isBDF : ImplicitMethod R → Bool
  | .bdf _ => true
  | _ => false

end Method

/-! ## One step -/

section Solvers

-- A `def` includes a section instance variable only if its body uses it, and these bodies are
-- `sorry`: the instance binders stay inline so that the signatures are the contract.
variable {X : Type} {σ : Type}

/-- Will take one step of an implicit method from time `t` and state `x` with step size `h`,
solving the stages by simplified Newton. There is no error test. For `bdf` it takes a BDF1 step,
which is backward Euler, as BDF2 needs the history that the solvers keep; see `stepBDF2`.

* `f`: the right-hand side, `f t x` is $f(t, x)$ of $M x' = f(t, x)$.
* `t`, `h`, `x`: the time, the step size and the state.
* `method`: the method; see `SciLean.ODE.ImplicitMethod`.
* `oracle`: the stage solver, started from `oracle.init`; see `SciLean.ODE.StageSolver`.
* `cfg`: the Newton options; see `SciLean.ODE.ImplicitConfig`.
* `eta`: the Newton rate estimate from the previous step, `1` for a first step.
* `errNorm`: the norm of the Newton iteration (`SciLean.ODE.ErrorNorm`). Its scale must be
  positive, for instance `cfg.atol > 0` with the default norm.

Will return `(res, η)`. `res` is a `SciLean.ODE.ImplicitFinalResult`: on success the new time and
state, status `success` and `steps = 1`. On failure the time and state are unchanged, the status
is `newtonFailed` or `oracleFailed` and `newtonFailures = 1`. `η` is the last rate estimate, to
pass as `eta` to the next step.

Not implemented yet. -/
def stepImplicit [AddGroupOps X] [SMul R X] [Axpy R X] (f : R → X → X)
    (t h : R) (x : X) (method : ImplicitMethod R) (oracle : StageSolver R X σ)
    (cfg : ImplicitConfig R := {}) (eta : R := 1)
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) :
    ImplicitFinalResult R X × R :=
  sorry

/-- Will take one variable-step BDF2 step from `x` at time `t` with step size `h`, by the same
Newton iteration as `stepImplicit`.

* `f`: the right-hand side.
* `t`, `h`: the time and the step size.
* `ω`: the ratio of `h` to the previous step size.
* `xp`: the state at the previous time `t - h / ω`.
* `x`: the current state.
* `xpred`: the predictor, where Newton starts.
* `oracle`, `cfg`, `eta`, `errNorm`: as for `stepImplicit`.

Will return `(res, η)` as `stepImplicit`. The formula is from Hairer–Wanner III.5, not yet
checked against the book.

Not implemented yet. -/
def stepBDF2 [AddGroupOps X] [SMul R X] [Axpy R X] (f : R → X → X)
    (t h ω : R) (xp x xpred : X) (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (eta : R := 1) (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) :
    ImplicitFinalResult R X × R :=
  sorry

/-!
## Solvers

All of them are not implemented yet; see the module description.
-/

/-- Will solve $M x' = f(t, x)$, $x(t_0) = x_0$ from `t0` to `t1` with adaptive steps, keeping only
the final state, with a right-hand side that writes into a buffer. With `t1 < t0` it will
integrate backwards. Memory will be `O(s * n)` for $s$ stages and state size $n$, plus the state
of the `oracle`, whatever the number of steps.

* `f`: `f t x dst` returns the right-hand side at time `t` and state `x`, written into the buffer
  `dst` that the solver owns.
* `t0`, `t1`: the start and end times.
* `x0`: the state at `t0`. It will be consumed, and its buffer becomes the state.
* `method`: the method; see `SciLean.ODE.ImplicitMethod`.
* `oracle`: the stage solver, which also holds $M$; see `SciLean.ODE.StageSolver`.
* `cfg`: the tolerances and options; see `SciLean.ODE.ImplicitConfig`.
* `errNorm`: the norm of the error test, the Newton iteration and the initial step. The default
  exists for states with flat storage; see `SciLean.ODE.ErrorNorm`.

Will return a `SciLean.ODE.ImplicitFinalResult`. The status is one of
`SciLean.ODE.ImplicitStatus`: `success` at `t1` (also for `t0 = t1`, with no step), `maxSteps`,
`stepTooSmall`, `newtonFailed` or `oracleFailed`.

The error will be estimated by step doubling for `theta`, `backwardEuler` and `crankNicolson`, by
a filtered embedded estimate for `sdirk2`, `esdirk32`, `esdirk43` and `customDIRK` with `bHat`,
and by the difference of predictor and corrector for `bdf`. The step control will be that of
`SciLean.ODE.solve`, with the factor also capped by `cfg.maxStepRatio`.

Not implemented yet. -/
def solveImplicitFinalInPlace [AddGroupOps X] [SMul R X] [Axpy R X] [CopyInto X]
    (f : R → X → X → X) (t0 t1 : R) (x0 : X) (method : ImplicitMethod R)
    (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitFinalResult R X :=
  sorry

/-- Will solve the problem with `steps` equal steps of size `(t1 - t0) / steps`, keeping only the
final state. There is no error estimate, so no error test, though the Newton iteration still uses
`errNorm`.

* `f`, `t0`, `t1`, `x0`, `method`, `oracle`, `cfg`, `errNorm`: as for
  `solveImplicitFinalInPlace`.
* `steps`: the number of steps.

`bdf` will use BDF1 for the first step, then BDF2 if `maxOrder ≥ 2`. A Newton or stage solver
failure, after one retry with a fresh Jacobian if that one was reused, will stop at the last node
with `newtonFailed` or `oracleFailed`, as the step cannot shrink. Otherwise the status will be
`success`. `steps = 0` will return `x0` at `t0`.

Not implemented yet. -/
def solveImplicitFixedFinalInPlace [AddGroupOps X] [SMul R X] [Axpy R X]
    [CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : ImplicitMethod R) (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitFinalResult R X :=
  sorry

/-- As `solveImplicitFinalInPlace`, for a right-hand side `f t x` that returns the derivative as
a new value. The other arguments are the same.

Not implemented yet. -/
def solveImplicitFinal [AddGroupOps X] [SMul R X] [Axpy R X] [CopyInto X]
    (f : R → X → X) (t0 t1 : R) (x0 : X) (method : ImplicitMethod R)
    (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitFinalResult R X :=
  solveImplicitFinalInPlace (fun t x _ => f t x) t0 t1 x0 method oracle cfg errNorm

/-- As `solveImplicitFixedFinalInPlace`, for a right-hand side `f t x` that returns the
derivative as a new value. The other arguments are the same.

Not implemented yet. -/
def solveImplicitFixedFinal [AddGroupOps X] [SMul R X] [Axpy R X] [CopyInto X]
    (f : R → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ) (method : ImplicitMethod R)
    (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitFinalResult R X :=
  solveImplicitFixedFinalInPlace (fun t x _ => f t x) t0 t1 x0 steps method oracle cfg errNorm

/-- Will solve the problem with adaptive steps as `solveImplicitFinal` does, the same steps,
status and counts, and also store the accepted points in `ts` and `xs`. The arguments are those
of `solveImplicitFinal`. There will be no dense output, because that would cost one solve with
$M$ per evaluation.

Not implemented yet. -/
def solveImplicit [AddGroupOps X] [SMul R X] [Axpy R X] (f : R → X → X) (t0 t1 : R) (x0 : X)
    (method : ImplicitMethod R) (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitResult R X :=
  sorry

/-- Will solve the problem with equal steps as `solveImplicitFixedFinal` does, and also store
each grid node in `ts` and `xs`, leaving out the half-step points of Rannacher startup. The
arguments are those of `solveImplicitFixedFinal`. There will be no dense output.

Not implemented yet. -/
def solveImplicitFixed [AddGroupOps X] [SMul R X] [Axpy R X]
    (f : R → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ) (method : ImplicitMethod R)
    (oracle : StageSolver R X σ) (cfg : ImplicitConfig R := {})
    (errNorm : ErrorNorm R X := by exact ErrorNorm.Default.norm) : ImplicitResult R X :=
  sorry

end Solvers

end SciLean.ODE
