module

public import SciLeanReborn.Basic
public import SciLeanReborn.ODE.Basic
public import SciLeanReborn.ODE.Impl.Adaptive
public import SciLeanReborn.ODE.Impl.Attempt
public import SciLeanReborn.ODE.Impl.Control
public import SciLeanReborn.ODE.Impl.Dense
public import SciLeanReborn.ODE.Impl.Error
public import SciLeanReborn.ODE.Impl.Event
public import SciLeanReborn.ODE.Impl.Fixed
public import SciLeanReborn.ODE.Impl.Step
public import SciLeanReborn.ODE.Impl.Vec
public import SciLeanReborn.ODE.Spec.Adaptive
public import SciLeanReborn.ODE.Spec.Attempt
public import SciLeanReborn.ODE.Spec.Control
public import SciLeanReborn.ODE.Spec.Dense
public import SciLeanReborn.ODE.Spec.Event
public import SciLeanReborn.ODE.Spec.Fixed
public import SciLeanReborn.ODE.Spec.Step
public import SciLeanReborn.ODE.Spec.Tableau
public import SciLeanReborn.ODE.Spec.Vec
public import SciLeanReborn.ODE.Theory.Gronwall
public import SciLeanReborn.ODE.Theory.Hermite
public import SciLeanReborn.ODE.Theory.Lipschitz
public import SciLeanReborn.ODE.Theory.Polynomial
public import SciLeanReborn.ODE.Theory.RungeKutta
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# ODE

Initial value problems `x' = f t x`, `x t0 = x0` on `[t0, t1]`, states in `R^[I]`.

* `solve f t0 t1 x0 method cfg`: adaptive explicit Runge–Kutta (`heunEuler`, `dopri5`, `tsit5`,
  a `custom` tableau with `bHat`; the other methods by step doubling), weighted RMS error control
  (`errorNorm`).
* `solveFixed f t0 t1 x0 steps method`: equal steps, no error control.
* `Result.eval r t`: dense output by cubic Hermite interpolation of the accepted points.
* `solveUntil f t0 t1 x0 g`: `solve` stopped at the first sign change of `g t x`.
* `solveFinal`, `solveFixedFinal`, `solveUntilFinal`: the same without the `ts`/`xs`/`dxs`
  arrays, returning a `FinalResult` (memory `O(state)`, for large states and many steps).
* `solveFinalInPlace`, `solveFixedFinalInPlace`, `solveUntilFinalInPlace`: the final-state
  solvers for an in-place right-hand side `f t x dx`; the pure ones are defined from them.
* `step`, `stepError`, `errorNorm`: one step, its error estimate and the acceptance test.

Implemented: `Method.tableau`, `step`, `stepError`, `errorNorm`, the fixed-step solvers
`solveFixed`, `solveFixedFinal` and `solveFixedFinalInPlace`, the adaptive solvers `solve`,
`solveFinal` and `solveFinalInPlace`, the dense output `Result.eval`, and the event solvers `solveUntil` and
`solveUntilFinalInPlace` (`solveUntilFinal` is defined from it). Proved at `ℝ`: the one-step
theorems (`step_eq`, the method formulas `step_euler` … `step_heunEuler`, `step_polynomial`,
`Method.quadrature_conditions`), the fixed-step theorems `solveFixed_eq_iterate`,
`solveFixed_sizes`, `solveFixedFinal_eq`, `solveFixedFinalInPlace_eq` and `solveFixed_error_le`,
and the adaptive ones `solve_sizes`, `solve_success_end`, `solve_accepted`, `solve_ts_strictMono`,
`solve_error_le`, `solveFinal_eq` and `solveFinalInPlace_eq`, the dense output theorems
`solve_eval_node` and `solve_eval_error_le`, and `solveUntilFinal_eq` (`Spec/Event.lean`).
`solve_tendsto` stays `sorry` (`Proof: hard`), the only `sorry` here. `Result.eval` is in
`Impl/Dense.lean` and the event check in `Impl/Event.lean`.
-/

@[expose] public section

namespace SciLeanReborn.ODE

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- One step of `method` from `(t, x)` with step `h`, by the Butcher formula of `method.tableau`:
`kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ)` (only `j < i` is read), result `x + h • ∑ᵢ bᵢ • kᵢ`.
The map `solveFixed` iterates and the state `solve` accepts. -/
def step (method : Method R) (f : R → R^[I] → R^[I]) (t h : R) (x : R^[I]) : R^[I] :=
  Impl.ODE.step method f t h x

/-- Local error estimate of `step method f t h x`, `p = method.order`. With an embedded solution
(`bHat` of the tableau: `heunEuler`, `dopri5`, `tsit5`, a `custom` tableau with `bHat`) it is
`h • ∑ᵢ (bᵢ - b̂ᵢ) • kᵢ`, which assumes embedded order `p - 1`. Without (`euler`, `midpoint`,
`heun`, `ralston`, `rk4`, a `custom` tableau without `bHat`) it is step doubling,
`2ᵖ/(2ᵖ − 1) · (two steps of h/2 − one step of h)`, `16/15` for `rk4` (extrapolation: the error of
the one full step, which is the accepted state `step`; the two half steps only measure it). -/
def stepError (method : Method R) (f : R → R^[I] → R^[I]) (t h : R) (x : R^[I]) : R^[I] :=
  Impl.ODE.stepError method f t h x

/-- Weighted RMS norm of the error `err` of a step from `x` to `x'`:
`√(1/n ∑ᵢ (errᵢ / (atol + rtol * max |xᵢ| |x'ᵢ|))²)`, `n = nI` (`0` if `n = 0`). A step is
accepted iff it is `≤ 1`. -/
def errorNorm (cfg : Config R) (x x' err : R^[I]) : R := Impl.ODE.errorNorm cfg x x' err

/-- Adaptive solve of `x' = f t x`, `x t0 = x0` from `t0` to `t1`; `t1 < t0` integrates backwards.
Steps have the sign of `t1 - t0`; the bounds below are on `|h|`.
* Initial step `cfg.initStep`, or if it is `0` chosen from the scale of `x0` and `f t0 x0` (one
  extra `f` call).
* A step is accepted iff `errorNorm cfg x x' (stepError …) ≤ 1`, `x' = step …`; a rejected step
  is retried from the same point. The next `h` is `h * clamp (0.9 * err ^ (-1/q)) 0.2 10`, with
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
  step is taken) are not counted, so that `solveFinal` reports the same `evals`. -/
def solve (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (method : Method R := .dopri5)
    (cfg : Config R := {}) : Result R (R^[I]) :=
  Impl.ODE.solve f t0 t1 x0 method cfg

/-- `steps` equal steps of `h = (t1 - t0) / steps`: `xₙ₊₁ = step method f tₙ h xₙ` with
`tₙ = t0 + n * h`. The error estimate is not computed; `ts`, `xs`, `dxs` hold every node and the
status is `.success`. `steps = 0` returns `x0` at `t0`. `evals` counts the stages, as in `solve`. -/
def solveFixed (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (steps : ℕ)
    (method : Method R := .rk4) : Result R (R^[I]) :=
  Impl.ODE.solveFixed f t0 t1 x0 steps method

/-- Dense output: the cubic Hermite interpolant of `(tᵢ, xᵢ, dxsᵢ)` on the accepted interval
containing `t` (at a node either neighbor gives `xᵢ`); outside `[ts[0], ts[last]]` the end
interval is extended. With one point it is `xs[0]`, with none `0`. -/
def Result.eval (r : Result R (R^[I])) (t : R) : R^[I] := Impl.ODE.Result.eval r t

/-- `solve`, checking after each accepted step `(tᵢ, xᵢ) → (tᵢ₊₁, xᵢ₊₁)` for a sign change of the
event function: `g tᵢ xᵢ ≠ 0` and `g tᵢ xᵢ * g tᵢ₊₁ xᵢ₊₁ ≤ 0`. Then it locates the root of
`t ↦ g t (r.eval t)` on that step by Brent and stops with status `.event`, the located point being
the last entry of `ts`/`xs` (and `t`, `x`). `evals` counts as in `solve`, plus the end derivatives
of the Hermite interpolant used for the location; the `dxs` entry of the located point is not
counted. -/
def solveUntil (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (g : R → R^[I] → R)
    (method : Method R := .dopri5) (cfg : Config R := {}) : Result R (R^[I]) :=
  Impl.ODE.solveUntil f t0 t1 x0 g method cfg

/-- Final-state `solve`: the same step sequence, but only the final time, state, status and the
counts are returned, in memory `O(state)`. `f t x dx` returns `f t x` written into the scratch
buffer `dx`, which the solver owns: it allocates its buffers once (one per stage, one for the stage
argument, one for the error estimate), and `x0` is consumed, so its buffer becomes the state. -/
def solveFinalInPlace (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (method : Method R := .dopri5) (cfg : Config R := {}) : FinalResult R (R^[I]) :=
  Impl.ODE.solveFinalInPlace f t0 t1 x0 method cfg

/-- Final-state `solveFixed` for an in-place right-hand side: `f t x dx` returns `f t x` written
into the scratch buffer `dx`, which the solver owns. The buffers (one per stage, one for the stage
argument) are allocated once and `x0` is consumed, so its buffer becomes the state: memory
`O(state)`, whatever `steps` is. -/
def solveFixedFinalInPlace (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (steps : ℕ)
    (method : Method R := .rk4) : FinalResult R (R^[I]) :=
  Impl.ODE.solveFixedFinalInPlace f t0 t1 x0 steps method

/-- Final-state `solveUntil` for an in-place right-hand side: `f t x dx` returns `f t x` written
into the scratch buffer `dx`, which the solver owns. The buffers (one per stage, one for the stage
argument, one for the error estimate) are allocated once and `x0` is consumed, so its buffer
becomes the state: memory `O(state)`. -/
def solveUntilFinalInPlace (f : R → R^[I] → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I])
    (g : R → R^[I] → R) (method : Method R := .dopri5) (cfg : Config R := {}) :
    FinalResult R (R^[I]) :=
  Impl.ODE.solveUntilFinalInPlace f t0 t1 x0 g method cfg

/-- Final-state `solve` for a pure right-hand side, defined from `solveFinalInPlace` (which
ignores `dx`): the same step sequence as `solve`, without the arrays. -/
def solveFinal (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (method : Method R := .dopri5)
    (cfg : Config R := {}) : FinalResult R (R^[I]) :=
  solveFinalInPlace (fun t x _ => f t x) t0 t1 x0 method cfg

/-- Final-state `solveFixed`: the same steps as `solveFixed`, without the arrays. -/
def solveFixedFinal (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (steps : ℕ)
    (method : Method R := .rk4) : FinalResult R (R^[I]) :=
  solveFixedFinalInPlace (fun t x _ => f t x) t0 t1 x0 steps method

/-- Final-state `solveUntil`: the same steps and event as `solveUntil`, without the arrays. -/
def solveUntilFinal (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (g : R → R^[I] → R)
    (method : Method R := .dopri5) (cfg : Config R := {}) : FinalResult R (R^[I]) :=
  solveUntilFinalInPlace (fun t x _ => f t x) t0 t1 x0 g method cfg

/-! ## Specification

The statements are at `R := ℝ`, except `solveFinalInPlace_eq`, `solveFixedFinalInPlace_eq` and
`solveUntilFinalInPlace_eq`, which hold at a general `R`. `ℝ^[I]` carries Mathlib's Euclidean
norm. -/

/-- The one-step map is the Butcher formula of `method.tableau`, which `step` reads only for
`j < i` (a `custom` tableau may have other nonzero entries); the stage vector `k` is then unique.
Proof: routine. -/
theorem step_eq (method : Method ℝ) (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    ∃ k : Fin method.stages → ℝ^[I],
      (∀ i, k i = f (t + method.tableau.c[i] * h)
        (x + h • ∑ j ∈ Finset.univ.filter (· < i), method.tableau.a[i, j] • k j)) ∧
      step method f t h x = x + h • ∑ i, method.tableau.b[i] • k i :=
  Spec.ODE.step_eq method f t h x

/-- The one-step formulas of the named methods. Proof: routine. -/
theorem step_euler (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    step (.euler : Method ℝ) f t h x = x + h • f t x :=
  Spec.ODE.step_euler f t h x

theorem step_midpoint (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    step (.midpoint : Method ℝ) f t h x = x + h • f (t + h / 2) (x + (h / 2) • f t x) :=
  Spec.ODE.step_midpoint f t h x

theorem step_heun (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    step (.heun : Method ℝ) f t h x = x + (h / 2) • (f t x + f (t + h) (x + h • f t x)) :=
  Spec.ODE.step_heun f t h x

theorem step_ralston (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    step (.ralston : Method ℝ) f t h x =
      x + h • ((1 / 4 : ℝ) • f t x +
        (3 / 4 : ℝ) • f (t + 2 * h / 3) (x + (2 * h / 3) • f t x)) :=
  Spec.ODE.step_ralston f t h x

theorem step_heunEuler (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    step (.heunEuler : Method ℝ) f t h x = step (.heun : Method ℝ) f t h x :=
  Spec.ODE.step_heunEuler f t h x

/-- A method integrates a polynomial right-hand side `f t x = q t` of degree `< p`,
`p = method.order`, exactly: with `q s = ∑ₖ sᵏ • aₖ` and `y t = ∑ₖ tᵏ⁺¹/(k + 1) • aₖ`,
`step method f t h (y t) = y (t + h)`. It needs the quadrature conditions
`∑ᵢ bᵢ cᵢ^(k-1) = 1/k` for `k ≤ p` (`hord`); this is not exactness for polynomial solutions of
an `x`-dependent `f` (the midpoint method has the error `h³/4` for `y = t²`, `y' = 2t + (y − t²)`).
Proof: routine. -/
theorem step_polynomial (method : Method ℝ)
    (hord : ∀ k : ℕ, 1 ≤ k → k ≤ method.order →
      ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k)
    (a : Fin method.order → ℝ^[I]) (t h : ℝ) :
    step method (fun s _ => ∑ k : Fin method.order, s ^ (k : ℕ) • a k) t h
        (∑ k : Fin method.order, (t ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k) =
      ∑ k : Fin method.order, ((t + h) ^ ((k : ℕ) + 1) / ((k : ℕ) + 1)) • a k :=
  Spec.ODE.step_polynomial method hord a t h

/-- The conditions `hord` of `step_polynomial` hold for the named methods with rational
coefficients (all but `tsit5` and `custom`; `tsit5` has decimal coefficients that satisfy them only
approximately). Proof: routine. -/
theorem Method.quadrature_conditions (method : Method ℝ)
    (hm : method = .euler ∨ method = .midpoint ∨ method = .heun ∨ method = .ralston ∨
      method = .heunEuler ∨ method = .rk4 ∨ method = .dopri5) (k : ℕ) (hk : 1 ≤ k)
    (hkp : k ≤ method.order) :
    ∑ i : Fin method.stages, method.tableau.b[i] * method.tableau.c[i] ^ (k - 1) = 1 / k :=
  Spec.ODE.quadrature_conditions method hm k hk hkp

/-- Lipschitz constant `Λ` of the increment `x ↦ ∑ᵢ bᵢ • kᵢ` of `method` for an `L`-Lipschitz `f`
and `h * L ≤ 1`: `Λ = L * ∑ᵢ |bᵢ| * (1 + α) ^ (s - 1)`, `α = maxᵢ ∑ⱼ<ᵢ |aᵢⱼ|`, `s` the stages.
(Induction: `‖kᵢ − kᵢ'‖ ≤ L (1 + α) ^ i ‖x − x'‖`.) So the step map is `(1 + Λ h)`-Lipschitz. -/
noncomputable def Method.incrementLipschitz (method : Method ℝ) (L : ℝ) : ℝ :=
  L * (∑ i : Fin method.stages, |method.tableau.b[i]|) *
    (1 + ⨆ i : Fin method.stages, ∑ j ∈ Finset.univ.filter (· < i), |method.tableau.a[i, j]|) ^
      (method.stages - 1)

/-- Global error `O(hᵖ)`, `p = method.order`, `h = (t1 - t0) / steps`, of `solveFixed` along the
solution `y` (`hy`) for an `L`-Lipschitz `f`, `h * L ≤ 1` and `Λ = method.incrementLipschitz L > 0`:
`≤ C (e^{Λ (t1 − t0)} − 1) / Λ * hᵖ`. The Grönwall rate is `Λ`, not `L`: the step map is
`(1 + Λ h)`-Lipschitz, and `Λ ≠ L` in general (rk4: `Λ ≈ L (1 + hL/2 + …)`). `hloc`, the local
error `≤ C hᵖ⁺¹` along `y`, is the consistency assumption; deriving it from smoothness and the
order conditions by Butcher series is a later theorem (`Proof: hard`). Proof: planned (discrete
Grönwall: `Λ`-Lipschitz increment by induction over the stages; Mathlib's `discrete_gronwall`). -/
theorem solveFixed_error_le (method : Method ℝ) (f : ℝ → ℝ^[I] → ℝ^[I]) (y : ℝ → ℝ^[I])
    (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (L : NNReal) (hL : ∀ t, LipschitzWith L (f t)) (hΛ : 0 < method.incrementLipschitz L)
    (C : ℝ)
    (hloc : ∀ t h, t0 ≤ t → 0 ≤ h → t + h ≤ t1 →
      ‖y (t + h) - step method f t h (y t)‖ ≤ C * h ^ (method.order + 1))
    (steps : ℕ) (hsteps : 0 < steps) (hh : (t1 - t0) / steps * L ≤ 1) :
    ‖(solveFixed f t0 t1 (y t0) steps method).x - y t1‖ ≤
      C * (Real.exp (method.incrementLipschitz L * (t1 - t0)) - 1) /
        method.incrementLipschitz L * ((t1 - t0) / steps) ^ method.order :=
  Spec.ODE.solveFixed_error_le method f y t0 t1 ht hy L hL hΛ C hloc steps hsteps hh

/-- Global error of `solve` along the solution `y` with `y t0 = x0`, for an `L`-Lipschitz `f`:
if it ends in `.success` and every accepted step `hᵢ = tᵢ₊₁ − tᵢ` has `hᵢ * L ≤ 1`, then
`‖r.x − y t1‖ ≤ ∑ᵢ e^{Λ (t1 − tᵢ₊₁)} * ‖y tᵢ₊₁ − step … tᵢ hᵢ (y tᵢ)‖`, `Λ` as in
`solveFixed_error_le`: the true local errors of the accepted steps, propagated by Grönwall
(`eᵢ₊₁ ≤ (1 + Λ hᵢ) eᵢ + δᵢ`, `∏ⱼ>ᵢ (1 + Λ hⱼ) ≤ e^{Λ (t1 − tᵢ₊₁)}`). Proof: planned (Grönwall). -/
theorem solve_error_le (f : ℝ → ℝ^[I] → ℝ^[I]) (y : ℝ → ℝ^[I]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ) (r : Result ℝ (ℝ^[I]))
    (hr : r = solve f t0 t1 (y t0) method cfg) (hsucc : r.status = .success)
    (L : NNReal) (hL : ∀ t, LipschitzWith L (f t))
    (hh : ∀ i, i < r.steps → (r.ts[i + 1]! - r.ts[i]!) * L ≤ 1) :
    ‖r.x - y t1‖ ≤ ∑ i ∈ Finset.range r.steps,
      Real.exp (method.incrementLipschitz L * (t1 - r.ts[i + 1]!)) *
        ‖y r.ts[i + 1]! - step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) (y r.ts[i]!)‖ :=
  Spec.ODE.solve_error_le f y t0 t1 ht hy method cfg r hr hsucc L hL hh

/-- Convergence of `solve` to the solution `y` (with `y t0 = x0`) of `x' = f t x` as the
tolerances go to `0` with an unlimited step budget (`maxSteps` is a ℕ, so: large enough) and
`minStep = 0`, for a `C^{p+1}` right-hand side, `p = method.order`. Proof: hard (the error
estimator controls the local error, `solve_error_le` sums it; the step count stays finite). -/
theorem solve_tendsto (method : Method ℝ) (f : ℝ → ℝ^[I] → ℝ^[I])
    (hf : ContDiff ℝ (method.order + 1) f.uncurry) (y : ℝ → ℝ^[I]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (cfg : Config ℝ) (hmin : cfg.minStep = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ rtol atol : ℝ, 0 < rtol → rtol < δ → 0 < atol → atol < δ →
      ∃ N : ℕ, ∀ maxSteps ≥ N,
        (solve f t0 t1 (y t0) method { cfg with rtol, atol, maxSteps }).status = .success ∧
        ‖(solve f t0 t1 (y t0) method { cfg with rtol, atol, maxSteps }).x - y t1‖ < ε := sorry

/-- `solveFixed` is the `steps`-fold iterate of `step` on the grid `tₙ = t0 + n h`, `h = (t1 − t0) /
steps`: `ts[n]! = t0 + n h` and `xs[n]!` is the `n`-th iterate from `x0`, for `n ≤ steps`; it ends
at `t1` with `x = xs[steps]!` and status `.success`. Proof: planned (induction on `n`). -/
theorem solveFixed_eq_iterate (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (steps : ℕ)
    (method : Method ℝ) (hsteps : 0 < steps) (r : Result ℝ (ℝ^[I]))
    (hr : r = solveFixed f t0 t1 x0 steps method) :
    (∀ n, n ≤ steps → r.ts[n]! = t0 + n * ((t1 - t0) / steps) ∧
      r.xs[n]! = Nat.rec (motive := fun _ => ℝ^[I]) x0
        (fun k x => step method f (t0 + k * ((t1 - t0) / steps)) ((t1 - t0) / steps) x) n) ∧
    r.t = t1 ∧ r.x = r.xs[steps]! ∧ r.status = .success :=
  Spec.ODE.solveFixed_eq_iterate f t0 t1 x0 steps method hsteps r hr

/-- `ts`, `xs` and `dxs` of `solveFixed` have `steps + 1` entries. Proof: planned. -/
theorem solveFixed_sizes (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (steps : ℕ)
    (method : Method ℝ) (r : Result ℝ (ℝ^[I])) (hr : r = solveFixed f t0 t1 x0 steps method) :
    r.ts.size = steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  Spec.ODE.solveFixed_sizes f t0 t1 x0 steps method r hr

/-- `solve` starts at `(t0, x0)`, and every accepted step is a `step` of the method from the
previous accepted point that passed the error test; for every status. Proof: planned (loop
invariant: a step is appended only after its error test passes). -/
theorem solve_accepted (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ)
    (cfg : Config ℝ) :
    (solve f t0 t1 x0 method cfg).ts[0]! = t0 ∧ (solve f t0 t1 x0 method cfg).xs[0]! = x0 ∧
    ∀ i, i + 1 < (solve f t0 t1 x0 method cfg).ts.size →
      (solve f t0 t1 x0 method cfg).xs[i + 1]! =
        step method f (solve f t0 t1 x0 method cfg).ts[i]!
          ((solve f t0 t1 x0 method cfg).ts[i + 1]! - (solve f t0 t1 x0 method cfg).ts[i]!)
          (solve f t0 t1 x0 method cfg).xs[i]! ∧
      errorNorm cfg (solve f t0 t1 x0 method cfg).xs[i]! (solve f t0 t1 x0 method cfg).xs[i + 1]!
        (stepError method f (solve f t0 t1 x0 method cfg).ts[i]!
          ((solve f t0 t1 x0 method cfg).ts[i + 1]! - (solve f t0 t1 x0 method cfg).ts[i]!)
          (solve f t0 t1 x0 method cfg).xs[i]!) ≤ 1 :=
  Spec.ODE.solve_accepted f t0 t1 x0 method cfg

/-- A `solve` that ends in `.success` ends exactly at `t1`, with the last accepted point. Proof:
planned. -/
theorem solve_success_end (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ)
    (cfg : Config ℝ) (r : Result ℝ (ℝ^[I])) (hr : r = solve f t0 t1 x0 method cfg)
    (hsucc : r.status = .success) : r.t = t1 ∧ r.ts.back! = t1 ∧ r.x = r.xs.back! :=
  Spec.ODE.solve_success_end f t0 t1 x0 method cfg r hr hsucc

/-- The accepted times start at `t0`, lie between `t0` and `t1` and move strictly towards `t1`;
for `t0 = t1` there is only `t0`. Proof: planned. -/
theorem solve_ts_strictMono (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I])
    (method : Method ℝ) (cfg : Config ℝ) (r : Result ℝ (ℝ^[I]))
    (hr : r = solve f t0 t1 x0 method cfg) :
    r.ts[0]! = t0 ∧ (∀ i, i < r.ts.size → r.ts[i]! ∈ Set.uIcc t0 t1) ∧
    (∀ i, i + 1 < r.ts.size → 0 < (t1 - t0) * (r.ts[i + 1]! - r.ts[i]!)) ∧
    (t0 = t1 → r.ts.size = 1) :=
  Spec.ODE.solve_ts_strictMono f t0 t1 x0 method cfg r hr

/-- `ts`, `xs` and `dxs` of `solve` have `steps + 1` entries. Proof: planned. -/
theorem solve_sizes (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ)
    (cfg : Config ℝ) (r : Result ℝ (ℝ^[I])) (hr : r = solve f t0 t1 x0 method cfg) :
    r.ts.size = r.steps + 1 ∧ r.xs.size = r.ts.size ∧ r.dxs.size = r.ts.size :=
  Spec.ODE.solve_sizes f t0 t1 x0 method cfg r hr

/-- Dense output interpolates the accepted states. Proof: routine. -/
theorem solve_eval_node (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ)
    (cfg : Config ℝ) (i : ℕ) (hi : i < (solve f t0 t1 x0 method cfg).ts.size) :
    (solve f t0 t1 x0 method cfg).eval (solve f t0 t1 x0 method cfg).ts[i]! =
      (solve f t0 t1 x0 method cfg).xs[i]! :=
  Spec.ODE.solve_eval_node f t0 t1 x0 method cfg i hi


/-- Error of the dense output on a step `[tᵢ, tᵢ₊₁]`, `hᵢ = tᵢ₊₁ − tᵢ`, `eⱼ = ‖xⱼ − y tⱼ‖`, `M4`
a bound of `‖y⁗‖` there: the node error plus the cubic Hermite remainder,
`‖r.eval t − y t‖ ≤ max eᵢ eᵢ₊₁ + hᵢ (4/27) L (eᵢ + eᵢ₊₁) + hᵢ⁴/384 M4`. (The Hermite basis has
`H₀₀, H₀₁ ≥ 0` with sum `1` and `|H₁₀|, |H₁₁| ≤ 4/27`, `dxsⱼ = f tⱼ xⱼ` is `L eⱼ` away from
`y' tⱼ`, and the remainder is `s²(1 − s)²/24 ≤ 1/384` times `hᵢ⁴ M4`; any norm.)
Proof: planned (Peano kernel of the Hermite remainder). -/
theorem solve_eval_error_le (f : ℝ → ℝ^[I] → ℝ^[I]) (y : ℝ → ℝ^[I]) (t0 t1 : ℝ) (ht : t0 ≤ t1)
    (hy : ∀ t ∈ Set.Icc t0 t1, HasDerivWithinAt y (f t (y t)) (Set.Icc t0 t1) t)
    (method : Method ℝ) (cfg : Config ℝ) (x0 : ℝ^[I]) (r : Result ℝ (ℝ^[I]))
    (hr : r = solve f t0 t1 x0 method cfg) (L : NNReal) (hL : ∀ t, LipschitzWith L (f t))
    (i : ℕ) (hi : i + 1 < r.ts.size) (hy4 : ContDiffOn ℝ 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!))
    (M4 : ℝ) (hM : ∀ s ∈ Set.Icc r.ts[i]! r.ts[i + 1]!,
      ‖iteratedDerivWithin 4 y (Set.Icc r.ts[i]! r.ts[i + 1]!) s‖ ≤ M4)
    (t : ℝ) (htm : t ∈ Set.Icc r.ts[i]! r.ts[i + 1]!) :
    ‖r.eval t - y t‖ ≤
      max ‖r.xs[i]! - y r.ts[i]!‖ ‖r.xs[i + 1]! - y r.ts[i + 1]!‖ +
      (r.ts[i + 1]! - r.ts[i]!) * (4 / 27) * L *
        (‖r.xs[i]! - y r.ts[i]!‖ + ‖r.xs[i + 1]! - y r.ts[i + 1]!‖) +
      (r.ts[i + 1]! - r.ts[i]!) ^ 4 / 384 * M4 :=
  Spec.ODE.solve_eval_error_le f y t0 t1 ht hy method cfg x0 r hr L hL i hi hy4 M4 hM t htm

/-- An in-place right-hand side that ignores `dx` and computes `fp t x` gives `solveFinal fp`.
Proof: routine (`funext`, then `rfl`). -/
theorem solveFinalInPlace_eq (f : R → R^[I] → R^[I] → R^[I]) (fp : R → R^[I] → R^[I])
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : R^[I]) (method : Method R)
    (cfg : Config R) :
    solveFinalInPlace f t0 t1 x0 method cfg = solveFinal fp t0 t1 x0 method cfg := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

/-- As `solveFinalInPlace_eq`, for `solveFixedFinalInPlace`. Proof: routine. -/
theorem solveFixedFinalInPlace_eq (f : R → R^[I] → R^[I] → R^[I]) (fp : R → R^[I] → R^[I])
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : R^[I]) (steps : ℕ)
    (method : Method R) :
    solveFixedFinalInPlace f t0 t1 x0 steps method = solveFixedFinal fp t0 t1 x0 steps method := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

/-- As `solveFinalInPlace_eq`, for `solveUntilFinalInPlace`. Proof: routine. -/
theorem solveUntilFinalInPlace_eq (f : R → R^[I] → R^[I] → R^[I]) (fp : R → R^[I] → R^[I])
    (hf : ∀ t x dx, f t x dx = fp t x) (t0 t1 : R) (x0 : R^[I]) (g : R → R^[I] → R)
    (method : Method R) (cfg : Config R) :
    solveUntilFinalInPlace f t0 t1 x0 g method cfg = solveUntilFinal fp t0 t1 x0 g method cfg := by
  obtain rfl : f = fun t x _ => fp t x := funext fun t => funext fun x => funext (hf t x)
  rfl

/-- `solveFinal` is `solve` without the arrays: the same step sequence, so all five fields agree
(`evals` counts only the calls the integration needs, see `solve`). Proof: planned (the loops
are the same; the storing one appends to the arrays). -/
theorem solveFinal_eq (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ)
    (cfg : Config ℝ) :
    solveFinal f t0 t1 x0 method cfg = (solve f t0 t1 x0 method cfg).final :=
  Spec.ODE.solveFinal_eq f t0 t1 x0 method cfg

/-- `solveFixedFinal` is `solveFixed` without the arrays. Proof: planned. -/
theorem solveFixedFinal_eq (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (steps : ℕ)
    (method : Method ℝ) :
    solveFixedFinal f t0 t1 x0 steps method = (solveFixed f t0 t1 x0 steps method).final :=
  Spec.ODE.solveFixedFinal_eq f t0 t1 x0 steps method

/-- `solveUntilFinal` is `solveUntil` without the arrays. Proof: planned. -/
theorem solveUntilFinal_eq (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I])
    (g : ℝ → ℝ^[I] → ℝ) (method : Method ℝ) (cfg : Config ℝ) :
    solveUntilFinal f t0 t1 x0 g method cfg = (solveUntil f t0 t1 x0 g method cfg).final :=
  Spec.ODE.solveUntilFinal_eq f t0 t1 x0 g method cfg

end SciLeanReborn.ODE
