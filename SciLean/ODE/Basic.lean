module

public import SciLean.Basic
public import SciLean.ODE.Types
public import SciLean.ODE.ErrorNorm
public import SciLean.ODE.Internal.Impl.Adaptive
public import SciLean.ODE.Internal.Impl.Attempt
public import SciLean.ODE.Internal.Impl.Control
public import SciLean.ODE.Internal.Impl.Dense
public import SciLean.ODE.Internal.Impl.Error
public import SciLean.ODE.Internal.Impl.Event
public import SciLean.ODE.Internal.Impl.Fixed
public import SciLean.ODE.Internal.Impl.Step

/-!
# ODE: functions

The solvers. `SciLean.ODE` helps you choose one, `SciLean.ODE.Types` has their options and
results, and `SciLean.ODE.Spec` states what they guarantee.
-/

@[expose] public section

namespace SciLean.ODE

open NumLean

variable {R : Type} {Rs : Type} [RealModelOps R Rs]

variable {X : Type} [AddGroupOps X] [SMul R X] [Axpy R X]

/-- Takes one step of a Runge–Kutta method and returns the new state. With the coefficients of
`SciLean.ODE.Method.tableau`, it computes the stages $k_i = f(t + c_i h, x + h ∑_{j<i} a_{ij} k_j)$
and
returns $x + h ∑_i b_i k_i$. There is no error control, and it cannot fail.

* `method`: the method; see `SciLean.ODE.Method`.
* `f`: the right-hand side, `f t x` is the derivative at time `t` and state `x`.
* `t`, `x`: the current time and state.
* `h`: the step size, negative to go backwards.

```lean
ODE.step .rk4
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 0.1 ⊞[1.0, 0.0]
-- close to (cos 0.1, -sin 0.1)
```
-/
def step (method : Method R) (f : R → X → X) (t h : R) (x : X) : X :=
  Impl.ODE.step method f t h x

/-- Estimates the local error of `step method f t h x`, the difference between that step and the
true solution. The arguments are those of `step`. The result has the type of the state; to get
one number from it, use `errorNorm`.

* With an embedded solution (`heunEuler`, `dopri5`, `tsit5`, or a `custom` tableau with `bHat`),
  it is $h ∑_i (b_i - b̂_i) k_i$. It makes one call of `f` per stage. It assumes the embedded
  solution has order $p - 1$, where $p$ is `method.order`.
* Without one (`euler`, `midpoint`, `heun`, `ralston`, `rk4`, or a `custom` tableau without
  `bHat`), it uses step doubling: $2^p/(2^p - 1)$ times two steps of $h/2$ minus one step of $h$,
  so three times as many steps. The result estimates the error of the one full step: `solve`
  accepts the full step, and the two half steps only measure it.

```lean
ODE.stepError .dopri5
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 0.1 ⊞[1.0, 0.0]
```
-/
def stepError (method : Method R) (f : R → X → X) (t h : R) (x : X) : X :=
  Impl.ODE.stepError method f t h x

/-- Computes the number the adaptive solvers test: `solve` accepts a step when it is at most `1`.

* `cfg`: gives `cfg.rtol` and `cfg.atol`; see `SciLean.ODE.Config`.
* `x`, `x'`: the states before and after the step.
* `err`: the error of the step, from `stepError`.
* `errNorm`: how to measure it; see `SciLean.ODE.ErrorNorm`.

The default norm is `SciLean.ODE.ErrorNorm.wrms`, the weighted root mean square
$√((1/n) ∑_i (err_i / (atol + rtol · max(|x_i|, |x'_i|)))^2)$ over the `n` flat components. A state
without flat storage, such as `Complex64^[I]`, has no default and must pass
`errNorm := ErrorNorm.normwise` or its own norm, or the call does not compile.

```lean
let f := fun (_ : Float) (x : Float^[2]) =>
  (⊞[x[1], -x[0]] : Float^[2])
let x : Float^[2] := ⊞[1.0, 0.0]
ODE.errorNorm ({} : ODE.Config Float) x
  (ODE.step .dopri5 f 0 0.1 x)
  (ODE.stepError .dopri5 f 0 0.1 x)
-- about 5.7e-5, far below 1: this step would be accepted
```
-/
def errorNorm {X : Type} (cfg : Config R) (x x' err : X)
    (errNorm : ErrorNorm R X := by exact SciLean.ODE.ErrorNorm.Default.norm) : R :=
  errNorm.eval cfg.rtol cfg.atol x x' err

/-- Solves $x' = f(t, x)$, $x(t_0) = x_0$ from `t0` to `t1`, choosing the step size to keep the
error of each step within the tolerances. This is the default solver.

* `f`: the right-hand side, `f t x` is the derivative at time `t` and state `x`.
* `t0`, `t1`: the start and end times. With `t1 < t0` it integrates backwards.
* `x0`: the state at `t0`.
* `method`: the method, `.dopri5` by default; see `SciLean.ODE.Method`.
* `cfg`: the tolerances, step bounds and step limit; see `SciLean.ODE.Config`.
* `errNorm`: how the error is measured. The default exists for states with flat storage; for
  `Complex64^[I]`, pass `errNorm := ErrorNorm.normwise`. See `SciLean.ODE.ErrorNorm`.

Returns a `SciLean.ODE.Result` holding every accepted point. Its `status` (`SciLean.ODE.Status`)
is one of:
* `.success`: reached `t1`. For `t0 = t1` it takes no step and makes no counted call.
* `.maxSteps`: `cfg.maxSteps` attempts were used, accepted plus rejected.
* `.stepTooSmall`: the controller asked for a step smaller than `cfg.minStep`, or one of size `0`.
* `.nonFinite`: `t0`, `t1` or `cfg.initStep` is `NaN`, or the step size became `NaN`.

The state is not inspected directly, so a bad input shows up in different ways. A `NaN` `x0` gives
`.success` for `t0 = t1`, `.nonFinite` with the automatic first step, and `.stepTooSmall` with a
given `cfg.initStep`. Tolerances no step can pass, such as `rtol = atol = 0`, end the same way:
`.nonFinite` with the automatic first step and `.stepTooSmall` with a given one.

After a failure, the result holds the last accepted point, which is `x0` if no step was accepted.

**Step control.** A step is accepted when `errorNorm cfg x x' (stepError …) errNorm ≤ 1`. A
rejected step is retried from the same point. After each attempt the step size is multiplied by
$0.9 · err^{-1/q}$, limited to $[0.2, 10]$ and to at most `1` right after a rejection, and then
capped by `cfg.maxStep`. Here $q$ is `method.order` with an embedded solution and one more with
step doubling. A step that would pass `t1` is shortened to end exactly there.

**Cost.** `evals` counts the calls of `f` the integration needs, including rejected steps and two
calls for the automatic initial step. `dopri5` and `tsit5` reuse their last stage as the first
stage of the next step, so they use `2 + 6 * attempts` calls with the automatic initial step.
Calls made only to fill `dxs` are not counted, so `solveFinal` reports the same `evals`.

* The tolerances bound the error of each step, not the global error. The default `rtol` of `1e-3`
  is loose; tighten it if the digits matter.
* If `f` returns `NaN`, the step is rejected and shrunk, so a step that left the domain of `f` can
  recover. If `f` is not finite at the start, the automatic first step is `NaN`, and the run ends at
  once with `.nonFinite`. If it stays `NaN` however small the step gets, the step reaches `0` after
  several hundred attempts and the run ends with `.stepTooSmall`, sooner if you set `cfg.minStep`.
* If `f` reaches infinity later in the run, steps are usually rejected, and the run can spend all of
  `cfg.maxSteps` attempts before ending with `.maxSteps`.
* `.success` does not prove the state is finite: if a finite `f` overflows the state, the error test
  divides by an infinite scale and accepts the step. Check `x` if the solution can grow that large.
* Steps too small to change `t` are still accepted, so `ts` can hold repeated times when the step
  has collapsed, and `steps` then overstates the progress.
* A solution that blows up also ends with `.maxSteps` unless you set `cfg.minStep`.

```lean
-- The harmonic oscillator from 0 to π, with default options.
-- status .success, 7 steps, 44 evals, x close to (-1, 0).
ODE.solve
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 3.141592653589793 ⊞[1.0, 0.0]

-- With tighter tolerances and another method.
ODE.solve
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 3.141592653589793 ⊞[1.0, 0.0]
  .tsit5 { rtol := 1e-8, atol := 1e-10 }
```
-/
def solve (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R := .dopri5)
    (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLean.ODE.ErrorNorm.Default.norm) :
    Result R X :=
  Impl.ODE.solve f t0 t1 x0 method cfg errNorm

/-- Solves $x' = f(t, x)$, $x(t_0) = x_0$ with `steps` equal steps of size `(t1 - t0) / steps`,
without estimating the error. Each step is `step`, and the time of step `n` is `t0 + n * h`, so
rounding does not accumulate in the times.

* `f`: the right-hand side, `f t x` is the derivative at time `t` and state `x`.
* `t0`, `t1`: the start and end times. With `t1 < t0` it integrates backwards.
* `x0`: the state at `t0`.
* `steps`: the number of steps.
* `method`: the method, `.rk4` by default; see `SciLean.ODE.Method`.

Returns a `SciLean.ODE.Result` with all `steps + 1` nodes. `evals` is `steps * method.stages`.

The status is one of:
* `.success`: it reached `t1`. Nothing checks the accuracy.
* `.nonFinite`: the norm of the final state is `NaN`, so the run has broken down, usually because
  the steps are too large for the problem. The state must have an `RNorm` for this test. A state
  that is only infinite is not flagged, so that a large finite state is not reported by mistake.
* `.maxSteps`: `steps = 0` with `t0 ≠ t1`, so `t1` was not reached. It returns `x0` at `t0`.

```lean
-- status .success, 100 steps, 400 evals.
ODE.solveFixed
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 3.141592653589793 ⊞[1.0, 0.0] 100
```
-/
def solveFixed [RNorm X R] (f : R → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : Method R := .rk4) : Result R X :=
  Impl.ODE.solveFixed f t0 t1 x0 steps method

/-- Evaluates the solution at time `t`, between the accepted points of `r`, by cubic Hermite
interpolation of the states and derivatives at the two ends of the step containing `t`. It works
for backward runs too.

* `r`: the result of `solve`, `solveFixed` or `solveUntil`.
* `t`: the time.

It returns the stored state at an accepted time, and adds no calls of `f`. Beyond the first or
last time it extrapolates the end cubic, which quickly becomes wrong. With a single point it
returns that state, and with none (only for a hand-built result) `0`.

The accuracy is limited by the tolerances of the run as well as by the interpolation, so tighten
`rtol` if you need accurate values.

```lean
let r := ODE.solve
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 3.141592653589793 ⊞[1.0, 0.0]
  .dopri5 { rtol := 1e-8, atol := 1e-10 }
r.eval 1.5707963267948966 -- close to (0, -1)
```
-/
def Result.eval (r : Result R X) (t : R) : X := Impl.ODE.Result.eval r t

/-- Runs `solve` until an event function changes sign, and stops there. Use it for conditions
such as "the ball hits the ground".

* `f`, `t0`, `t1`, `x0`, `method`, `cfg`, `errNorm`: as for `solve`.
* `g`: the event function, `g t x`. The event is where its value crosses zero.

Returns a `SciLean.ODE.Result`. Its `status` is `.event` with the located point as `t`, `x` and
the last entry of `ts`, `xs`, `dxs`; otherwise it is as for `solve`, so if there is no event
before `t1` it is `.success`. `SciLean.ODE.Result.succeeded` is `false` at an event, so check
`status` directly.

`g` is tested at the ends of each accepted step. A sign change inside the step is then located by
Brent's method on the cubic Hermite interpolant of the step. `evals` counts as in `solve`, plus
the end derivatives this needs (none for `dopri5` and `tsit5`, one for the other methods with
`c₀ = 0`). Calls of `g` are not counted.

* If `g` is not finite at a step end, or is `NaN` while locating the crossing, the status is
  `.nonFinite` and not `.event`, at the point where it happened. A bad value of `g` at `t0` is not
  detected, and a crossing in the first step is then missed.
* A zero of `g` inside a step that does not change sign, or two crossings within one step, is
  missed. Limit the step with `cfg.maxStep` if crossings can be close together.
* A value of exactly `0` at the end of a step is an event even without a sign change. At `t1` it
  gives `.event`, not `.success`.
* A zero of `g` at the start of a step is not an event. A start value that is tiny compared with
  the value at the end of the step counts as zero too.
* Restarting from a located event may stop again at once at the same time: `g` is only close to
  zero there, and if it still has the sign from before the crossing, the next step crosses again.
  Move the start past the event first.
* The located point lies on the interpolant, so its accuracy follows the tolerances: with the
  default `rtol` the example below finds `t` only to about `4e-4`.

```lean
-- Stop when x₀ crosses zero, at t = π/2.
ODE.solveUntil
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 10 ⊞[1.0, 0.0]
  (fun _ x => x[0])
```
-/
def solveUntil (f : R → X → X) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLean.ODE.ErrorNorm.Default.norm) :
    Result R X :=
  Impl.ODE.solveUntil f t0 t1 x0 g method cfg errNorm

section CopyInto

variable [CopyInto X]

/-- Runs `solve` with a right-hand side that writes into a buffer, keeping only the final state.
It takes the same steps as `solveFinal`, but makes no allocation per step beyond what `f` itself
allocates. Use it for large states and many steps.

* `f`: `f t x dx` returns the derivative at time `t` and state `x`, written into the buffer `dx`.
  The solver owns `dx`, and its entries on entry are stale.
* `t0`, `t1`, `method`, `cfg`, `errNorm`: as for `solve`.
* `x0`: the state at `t0`. It is consumed: its buffer becomes the state.

Returns a `SciLean.ODE.FinalResult`, with `status` and `evals` as for `solve`. The solver
allocates its buffers once: one per stage, one for the stage argument, one for the error
estimate, and one more for a method using step doubling. Memory does not grow with the number of
steps.

```lean
-- x' = -x, scaling a copy of x in the buffer dx.
ODE.solveFinalInPlace
  (fun (_ : Float) (x dx : Float^[3]) =>
    (-1.0 : Float) • CopyInto.copyInto x dx)
  0 1 ⊞[1.0, 2.0, 3.0]
```
-/
def solveFinalInPlace (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLean.ODE.ErrorNorm.Default.norm) :
    FinalResult R X :=
  Impl.ODE.solveFinalInPlace f t0 t1 x0 method cfg errNorm

/-- Runs `solveFixed` with a right-hand side that writes into a buffer, keeping only the final
state. Memory does not grow with `steps`, and the steps make no allocation beyond what `f` itself
allocates.

* `f`: `f t x dx` returns the derivative at time `t` and state `x`, written into the buffer `dx`.
  The solver owns `dx`, and its entries on entry are stale.
* `t0`, `t1`, `steps`, `method`: as for `solveFixed`.
* `x0`: the state at `t0`. It is consumed: its buffer becomes the state.

Returns a `SciLean.ODE.FinalResult`, with `status` and `evals` as for `solveFixed`. The solver
allocates its buffers once: one per stage and one for the stage argument.

```lean
ODE.solveFixedFinalInPlace
  (fun (_ : Float) (x dx : Float^[3]) =>
    (-1.0 : Float) • CopyInto.copyInto x dx)
  0 1 ⊞[1.0, 2.0, 3.0] 100
```
-/
def solveFixedFinalInPlace [RNorm X R] (f : R → X → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : Method R := .rk4) : FinalResult R X :=
  Impl.ODE.solveFixedFinalInPlace f t0 t1 x0 steps method

/-- Runs `solveUntil` with a right-hand side that writes into a buffer, keeping only the final
state. Memory does not grow with the number of steps, and only an event allocates beyond what `f`
itself allocates.

* `f`: `f t x dx` returns the derivative at time `t` and state `x`, written into the buffer `dx`.
  The solver owns `dx`, and its entries on entry are stale.
* `t0`, `t1`, `method`, `cfg`, `errNorm`: as for `solve`.
* `x0`: the state at `t0`. It is consumed: its buffer becomes the state.
* `g`: the event function, as for `solveUntil`, whose limits also apply here.

Returns a `SciLean.ODE.FinalResult`, with `status` and `evals` as for `solveUntil`.

```lean
-- x' = -x with x₀ starting at 1: x₀ reaches 0.5 at t = ln 2.
ODE.solveUntilFinalInPlace
  (fun (_ : Float) (x dx : Float^[3]) =>
    (-1.0 : Float) • CopyInto.copyInto x dx)
  0 10 ⊞[1.0, 2.0, 3.0]
  (fun _ x => x[0] - 0.5)
```
-/
def solveUntilFinalInPlace (f : R → X → X → X) (t0 t1 : R) (x0 : X)
    (g : R → X → R) (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLean.ODE.ErrorNorm.Default.norm) :
    FinalResult R X :=
  Impl.ODE.solveUntilFinalInPlace f t0 t1 x0 g method cfg errNorm

/-- Runs `solve` keeping only the final state, in memory that does not grow with the number of
steps. It takes the same steps as `solve` and reports the same `status`, `steps` and `evals`. Use
it when you do not need the intermediate points.

The arguments are those of `solve`. Returns a `SciLean.ODE.FinalResult`. It needs `[CopyInto X]`.

```lean
ODE.solveFinal
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 3.141592653589793 ⊞[1.0, 0.0]
```
-/
def solveFinal (f : R → X → X) (t0 t1 : R) (x0 : X) (method : Method R := .dopri5)
    (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLean.ODE.ErrorNorm.Default.norm) :
    FinalResult R X :=
  solveFinalInPlace (fun t x _ => f t x) t0 t1 x0 method cfg errNorm

/-- Runs `solveFixed` keeping only the final state, in memory that does not grow with `steps`.
The arguments are those of `solveFixed`. Returns a `SciLean.ODE.FinalResult`. It needs
`[CopyInto X]`.

```lean
ODE.solveFixedFinal
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 3.141592653589793 ⊞[1.0, 0.0] 100
```
-/
def solveFixedFinal [RNorm X R] (f : R → X → X) (t0 t1 : R) (x0 : X) (steps : ℕ)
    (method : Method R := .rk4) : FinalResult R X :=
  solveFixedFinalInPlace (fun t x _ => f t x) t0 t1 x0 steps method

/-- Runs `solveUntil` keeping only the final state, with the same steps and the same event. The
arguments are those of `solveUntil`, whose limits also apply. Returns a
`SciLean.ODE.FinalResult`. It needs `[CopyInto X]`.

```lean
ODE.solveUntilFinal
  (fun (_ : Float) (x : Float^[2]) => ⊞[x[1], -x[0]])
  0 10 ⊞[1.0, 0.0]
  (fun _ x => x[0])
```
-/
def solveUntilFinal (f : R → X → X) (t0 t1 : R) (x0 : X) (g : R → X → R)
    (method : Method R := .dopri5) (cfg : Config R := {})
    (errNorm : ErrorNorm R X := by exact SciLean.ODE.ErrorNorm.Default.norm) :
    FinalResult R X :=
  solveUntilFinalInPlace (fun t x _ => f t x) t0 t1 x0 g method cfg errNorm

end CopyInto

end SciLean.ODE
