module

public import SciLeanReborn.Basic
public import SciLeanReborn.ODE.Types
public import SciLeanReborn.ODE.ErrorNorm
public import SciLeanReborn.ODE.Internal.Impl.Adaptive
public import SciLeanReborn.ODE.Internal.Impl.Attempt
public import SciLeanReborn.ODE.Internal.Impl.Control
public import SciLeanReborn.ODE.Internal.Impl.Dense
public import SciLeanReborn.ODE.Internal.Impl.Error
public import SciLeanReborn.ODE.Internal.Impl.Event
public import SciLeanReborn.ODE.Internal.Impl.Fixed
public import SciLeanReborn.ODE.Internal.Impl.Step

/-!
# ODE: entry points

The functions of `SciLeanReborn.ODE`; the statements about them are in
`SciLeanReborn.ODE.Spec`. The bodies delegate to `ODE/Internal/Impl`. The state is a general `X`
with `[AddGroupOps X] [SMul R X] [Axpy R X]`; the in-place solvers and the final-state solvers
defined from them also take `[CopyInto X]`, and the adaptive ones an error norm `errNorm`
(`ErrorNorm`, by default the one of the state type).
-/

@[expose] public section

namespace SciLeanReborn.ODE

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- One step of `method` from `(t, x)` with step `h`, by the Butcher formula of `method.tableau`:
`kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ)` (only `j < i` is read), result `x + h • ∑ᵢ bᵢ • kᵢ`.
The map `solveFixed` iterates and the state `solve` accepts. -/
def step (method : Method R) (f : R → X → X) (t h : R) (x : X) : X :=
  Impl.ODE.step method f t h x

/-- Local error estimate of `step method f t h x`, `p = method.order`. With an embedded solution
(`bHat` of the tableau: `heunEuler`, `dopri5`, `tsit5`, a `custom` tableau with `bHat`) it is
`h • ∑ᵢ (bᵢ - b̂ᵢ) • kᵢ`, which assumes embedded order `p - 1`. Without (`euler`, `midpoint`,
`heun`, `ralston`, `rk4`, a `custom` tableau without `bHat`) it is step doubling,
`2ᵖ/(2ᵖ − 1) · (two steps of h/2 − one step of h)`, `16/15` for `rk4` (extrapolation: the error of
the one full step, which is the accepted state `step`; the two half steps only measure it). -/
def stepError (method : Method R) (f : R → X → X) (t h : R) (x : X) : X :=
  Impl.ODE.stepError method f t h x

/-- The error test of the step size controller: `errNorm.eval cfg.rtol cfg.atol x x' err`, the
scaled norm of the error `err` of a step from `x` to `x'`. A step is accepted iff it is `≤ 1`.
The default norm (`ErrorNorm.Default`, instance search) exists only for a state with flat storage:
at `R^[I]`, on products and nested tensors it is the component-wise weighted RMS norm `ErrorNorm.wrms`,
`√(1/n ∑ᵢ (errᵢ / (atol + rtol * max |xᵢ| |x'ᵢ|))²)`, `n` the number of flat components (`0` if
`n = 0`; `n = nI` at `R^[I]`), so that step counts match SciPy. A state without flat storage (e.g. `Complex64^[I]`) has no default
and must pass `errNorm := ErrorNorm.normwise`, `rnorm err / (atol + rtol * max (rnorm x) (rnorm x'))`
(unscaled L2: `√n` times the RMS norm, so the same tolerances mean something different), or its own
norm. -/
def errorNorm {X : Type} (cfg : Config R) (x x' err : X)
    (errNorm : ErrorNorm R X := by exact SciLeanReborn.ODE.ErrorNorm.Default.norm) : R :=
  errNorm.eval cfg.rtol cfg.atol x x' err

/-- Adaptive solve of `x' = f t x`, `x t0 = x0` from `t0` to `t1`; `t1 < t0` integrates backwards.
Steps have the sign of `t1 - t0`; the bounds below are on `|h|`.
* Initial step `cfg.initStep`, or if it is `0` chosen from the scale of `x0` and `f t0 x0` (one
  extra `f` call), with the error norm `errNorm` in place of the norm of the heuristic.
* A step is accepted iff `errorNorm cfg x x' (stepError …) errNorm ≤ 1`, `x' = step …`; a
  rejected step is retried from the same point. The next `h` is `h * clamp (0.9 * err ^ (-1/q)) 0.2 10`, with
  `q = p` for a method with an embedded solution and `q = p + 1` for step doubling (`-1/5` for
  `dopri5`, `tsit5`, `rk4`), `p = method.order`; `err = 0` (an exact step) gives the factor `10`
  (not `0 ^ (-1/q) = 0` of ℝ); the factor is `≤ 1` right after a rejection; then `h` is capped by
  `cfg.maxStep` if positive.
* A step that would pass `t1` is shortened to end exactly at `t1`.
* The first stage of a step is `f tᵢ xᵢ`, which is also the `dxs` entry of that point.
  `dopri5`, `tsit5` are FSAL: their last stage is `f` at the new point, the next first stage; the
  other methods compute it as the first stage of the next step.
* Status: `.success` at `t1` (also for `t0 = t1`, with no step), `.maxSteps` after `cfg.maxSteps`
  attempted (accepted or rejected) steps, `.stepTooSmall` when `|h| < cfg.minStep` is asked for.
* `evals` counts the calls of `f` the integration needs: the stages (a stage shared with the next
  step or the `dxs` entry counts once), the initial step choice and the rejected steps. The calls
  made only to fill the last `dxs` entry (the end point of a method that is not FSAL, `x0` when no
  step is taken) are not counted, so that `solveFinal` reports the same `evals`.
The error test is `errNorm`, by default `ErrorNorm.Default` (`wrms` at `R^[I]`, products and nested
tensors: states with flat storage). A state without flat storage passes it explicitly,
`errNorm := ErrorNorm.normwise`. -/
def solve (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R := .dopri5)
    (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLeanReborn.ODE.ErrorNorm.Default.norm) :
    Result R X :=
  Impl.ODE.solve f t0 t1 x0 method cfg errNorm

/-- `steps` equal steps of `h = (t1 - t0) / steps`: `xₙ₊₁ = step method f tₙ h xₙ` with
`tₙ = t0 + n * h`. The error estimate is not computed; `ts`, `xs`, `dxs` hold every node and the
status is `.success`. `steps = 0` returns `x0` at `t0`. `evals` counts the stages, as in `solve`. -/
def solveFixed (f : R → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : Method R := .rk4) : Result R X :=
  Impl.ODE.solveFixed f t0 t1 x0 steps method

/-- Dense output: the cubic Hermite interpolant of `(tᵢ, xᵢ, dxsᵢ)` on the accepted interval
containing `t` (at a node either neighbor gives `xᵢ`); outside `[ts[0], ts[last]]` the end
interval is extended. With one point it is `xs[0]`, with none `0`. -/
def Result.eval (r : Result R X) (t : R) : X := Impl.ODE.Result.eval r t

/-- `solve`, checking after each accepted step `(tᵢ, xᵢ) → (tᵢ₊₁, xᵢ₊₁)` for a sign change of the
event function: `g tᵢ xᵢ ≠ 0` and `g tᵢ xᵢ * g tᵢ₊₁ xᵢ₊₁ ≤ 0`. Then it locates the root of
`t ↦ g t (r.eval t)` on that step by Brent and stops with status `.event`, the located point being
the last entry of `ts`/`xs` (and `t`, `x`). `evals` counts as in `solve`, plus the end derivatives
of the Hermite interpolant used for the location; the `dxs` entry of the located point is not
counted. The error test is `errNorm`, as in `solve`. -/
def solveUntil (f : R → X → X) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLeanReborn.ODE.ErrorNorm.Default.norm) :
    Result R X :=
  Impl.ODE.solveUntil f t0 t1 x0 g method cfg errNorm

/-- Final-state `solve`: the same step sequence, but only the final time, state, status and the
counts are returned, in memory `O(state)`. `f t x dx` returns `f t x` written into the scratch
buffer `dx`, which the solver owns: it allocates its buffers once (one per stage, one for the stage
argument, one for the error estimate), and `x0` is consumed, so its buffer becomes the state.
The error test is `errNorm`, as in `solve`. -/
def solveFinalInPlace [CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLeanReborn.ODE.ErrorNorm.Default.norm) :
    FinalResult R X :=
  Impl.ODE.solveFinalInPlace f t0 t1 x0 method cfg errNorm

/-- Final-state `solveFixed` for an in-place right-hand side: `f t x dx` returns `f t x` written
into the scratch buffer `dx`, which the solver owns. The buffers (one per stage, one for the stage
argument) are allocated once and `x0` is consumed, so its buffer becomes the state: memory
`O(state)`, whatever `steps` is. -/
def solveFixedFinalInPlace [CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : Method R := .rk4) : FinalResult R X :=
  Impl.ODE.solveFixedFinalInPlace f t0 t1 x0 steps method

/-- Final-state `solveUntil` for an in-place right-hand side: `f t x dx` returns `f t x` written
into the scratch buffer `dx`, which the solver owns. The buffers (one per stage, one for the stage
argument, one for the error estimate) are allocated once and `x0` is consumed, so its buffer
becomes the state: memory `O(state)`. The error test is `errNorm`, as in `solve`. -/
def solveUntilFinalInPlace [CopyInto X] (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (g : R → X → R) (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLeanReborn.ODE.ErrorNorm.Default.norm) :
    FinalResult R X :=
  Impl.ODE.solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm

/-- Final-state `solve` for a pure right-hand side, defined from `solveFinalInPlace` (which
ignores `dx`): the same step sequence as `solve`, without the arrays. -/
def solveFinal [CopyInto X] (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R := .dopri5)
    (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLeanReborn.ODE.ErrorNorm.Default.norm) :
    FinalResult R X :=
  solveFinalInPlace (fun t x _ => f t x) t0 t1 x0 method cfg errNorm

/-- Final-state `solveFixed`: the same steps as `solveFixed`, without the arrays. -/
def solveFixedFinal [CopyInto X] (f : R → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : Method R := .rk4) : FinalResult R X :=
  solveFixedFinalInPlace (fun t x _ => f t x) t0 t1 x0 steps method

/-- Final-state `solveUntil`: the same steps and event as `solveUntil`, without the arrays. -/
def solveUntilFinal [CopyInto X] (f : R → X → X) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLeanReborn.ODE.ErrorNorm.Default.norm) :
    FinalResult R X :=
  solveUntilFinalInPlace (fun t x _ => f t x) t0 t1 x0 g method cfg errNorm

end SciLeanReborn.ODE
