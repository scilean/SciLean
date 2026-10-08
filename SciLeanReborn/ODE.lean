module

public import SciLeanReborn.Basic
public import SciLeanReborn.ODE.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Rat.Cast.Defs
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
* `step`, `stepError`, `errorNorm`: one step, its error estimate and the acceptance test.

Skeleton for review: every body and proof is `sorry`; there is no `Impl`, `Spec` or `Theory`.
-/

@[expose] public section

namespace SciLeanReborn.ODE

open NumLean

variable {R : Type} {Rs : ℕ → Type} [RealModelOps R Rs]

variable {I : Type} {nI : ℕ} [IndexType I nI]

/-- One step of `method` from `(t, x)` with step `h`, by the Butcher formula of `method.tableau`:
`kᵢ = f (t + cᵢ h) (x + h • ∑ⱼ<ᵢ aᵢⱼ • kⱼ)` (only `j < i` is read), result `x + h • ∑ᵢ bᵢ • kᵢ`.
The map `solveFixed` iterates and the state `solve` accepts. -/
def step (method : Method R) (f : R → R^[I] → R^[I]) (t h : R) (x : R^[I]) : R^[I] := sorry

/-- Local error estimate of `step method f t h x`, `p = method.order`. With an embedded solution
(`bHat` of the tableau: `heunEuler`, `dopri5`, `tsit5`, a `custom` tableau with `bHat`) it is
`h • ∑ᵢ (bᵢ - b̂ᵢ) • kᵢ`, which assumes embedded order `p - 1` (SciPy's
`error_estimator_order + 1`). Without (`euler`, `midpoint`, `heun`, `ralston`, `rk4`, a `custom`
tableau without `bHat`) it is step doubling, `2ᵖ/(2ᵖ − 1) · (two steps of h/2 − one step of h)`,
`16/15` for `rk4` (Richardson: the error of the one full step, which is the accepted state `step`;
the two half steps only measure it). -/
def stepError (method : Method R) (f : R → R^[I] → R^[I]) (t h : R) (x : R^[I]) : R^[I] := sorry

/-- Weighted RMS norm of the error `err` of a step from `x` to `x'`:
`√(1/n ∑ᵢ (errᵢ / (atol + rtol * max |xᵢ| |x'ᵢ|))²)`, `n = nI` (`0` if `n = 0`). A step is
accepted iff it is `≤ 1`. -/
def errorNorm (cfg : Config R) (x x' err : R^[I]) : R := sorry

/-- Adaptive solve of `x' = f t x`, `x t0 = x0` from `t0` to `t1`; `t1 < t0` integrates backwards
(SciPy, Julia). Steps have the sign of `t1 - t0`; the bounds below are on `|h|`.
* Initial step `cfg.initStep`, or if it is `0` Hairer–Nørsett–Wanner II.4 (one extra `f` call).
* A step is accepted iff `errorNorm cfg x x' (stepError …) ≤ 1`, `x' = step …`; a rejected step
  is retried from the same point. The next `h` is `h * clamp (0.9 * err ^ (-1/q)) 0.2 10`, with
  `q = p` for a method with an embedded solution and `q = p + 1` for step doubling (`-1/5` for
  `dopri5`, `tsit5`, `rk4`), `p = method.order`; `err = 0` (an exact step) gives the factor `10`
  as in SciPy (not `0 ^ (-1/q) = 0` of ℝ); the factor is `≤ 1` right after a rejection; then `h`
  is capped by `cfg.maxStep` if positive.
* A step that would pass `t1` is shortened to end exactly at `t1`.
* `dopri5`, `tsit5` are FSAL: the last stage is `f` at the new point, the next first stage and
  the `dxs` entry; the other methods call `f` at each accepted point for `dxs`.
* Status: `.success` at `t1` (also for `t0 = t1`, with no step), `.maxSteps` after `cfg.maxSteps`
  attempted (accepted or rejected) steps, `.stepTooSmall` when `|h| < cfg.minStep` is asked for.
* `evals` counts every call of `f`, in rejected steps and in the initial step choice too. -/
def solve (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (method : Method R := .dopri5)
    (cfg : Config R := {}) : Result R (R^[I]) := sorry

/-- `steps` equal steps of `h = (t1 - t0) / steps`: `xₙ₊₁ = step method f tₙ h xₙ` with
`tₙ = t0 + n * h`. The error estimate is not computed; `ts`, `xs`, `dxs` hold every node and the
status is `.success`. `steps = 0` returns `x0` at `t0`. -/
def solveFixed (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (steps : ℕ)
    (method : Method R := .rk4) : Result R (R^[I]) := sorry

/-- Dense output: the cubic Hermite interpolant of `(tᵢ, xᵢ, dxsᵢ)` on the accepted interval
containing `t` (at a node either neighbor gives `xᵢ`); outside `[ts[0], ts[last]]` the end
interval is extended. With one point it is `xs[0]`, with none `0`. -/
def Result.eval (r : Result R (R^[I])) (t : R) : R^[I] := sorry

/-- `solve`, checking after each accepted step `(tᵢ, xᵢ) → (tᵢ₊₁, xᵢ₊₁)` for a sign change of the
event function: `g tᵢ xᵢ ≠ 0` and `g tᵢ xᵢ * g tᵢ₊₁ xᵢ₊₁ ≤ 0`. Then it locates the root of
`t ↦ g t (r.eval t)` on that step by Brent and stops with status `.event`, the located point being
the last entry of `ts`/`xs` (and `t`, `x`). `evals` counts `f` only. -/
def solveUntil (f : R → R^[I] → R^[I]) (t0 t1 : R) (x0 : R^[I]) (g : R → R^[I] → R)
    (method : Method R := .dopri5) (cfg : Config R := {}) : Result R (R^[I]) := sorry

/-! ## Specification

All statements are at `R := ℝ`; `ℝ^[I]` carries Mathlib's Euclidean norm. -/

/-- The one-step map is the Butcher formula of `method.tableau`, which `step` reads only for
`j < i` (a `custom` tableau may have other nonzero entries); the stage vector `k` is then unique.
Proof: routine. -/
theorem step_eq (method : Method ℝ) (f : ℝ → ℝ^[I] → ℝ^[I]) (t h : ℝ) (x : ℝ^[I]) :
    ∃ k : Fin method.stages → ℝ^[I],
      (∀ i, k i = f (t + method.tableau.c[i] * h)
        (x + h • ∑ j ∈ Finset.univ.filter (· < i), method.tableau.a[i, j] • k j)) ∧
      step method f t h x = x + h • ∑ i, method.tableau.b[i] • k i := sorry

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
        method.incrementLipschitz L * ((t1 - t0) / steps) ^ method.order := sorry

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
        ‖y r.ts[i + 1]! - step method f r.ts[i]! (r.ts[i + 1]! - r.ts[i]!) (y r.ts[i]!)‖ := sorry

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
          (solve f t0 t1 x0 method cfg).xs[i]!) ≤ 1 := sorry

/-- Dense output interpolates the accepted states. Proof: routine. -/
theorem solve_eval_node (f : ℝ → ℝ^[I] → ℝ^[I]) (t0 t1 : ℝ) (x0 : ℝ^[I]) (method : Method ℝ)
    (cfg : Config ℝ) (i : ℕ) (hi : i < (solve f t0 t1 x0 method cfg).ts.size) :
    (solve f t0 t1 x0 method cfg).eval (solve f t0 t1 x0 method cfg).ts[i]! =
      (solve f t0 t1 x0 method cfg).xs[i]! := sorry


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
      (r.ts[i + 1]! - r.ts[i]!) ^ 4 / 384 * M4 := sorry

end SciLeanReborn.ODE
